/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Bounded abelian groups are direct sums of cyclic groups

An abelian group `A` with `N • A = 0` is isomorphic to a direct sum of cyclic groups of prime power
orders dividing `N` (Prüfer, Baer). The direct sum is represented inside `ι →₀ ZMod N`: the group
`K N ι τ` of finitely supported `f` with `τ i * f i = 0` for every `i`, so that coordinate `i` is a
copy of `ZMod (τ i)`.

The proof splits `A` into its primary components. A group `A` with `p ^ (k + 1) • A = 0` is a
`ZMod (p ^ (k + 1))`-module; a maximal linearly independent subset spans a free submodule, which
is injective (Baer's criterion), hence a direct summand, and its complement has exponent `p ^ k`.
-/

@[expose] public section

namespace FODecide.BoundedGroups

/-! ### Arithmetic in `ZMod (p ^ k)` -/

section PrimePow

variable {p k : ℕ} (hp : p.Prime)
include hp

theorem natCast_pow_eq_zero {e : ℕ} : ((p : ZMod (p ^ k)) ^ e) = 0 ↔ k ≤ e := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

theorem exists_pow_mul_unit (a : ZMod (p ^ k)) (ha : a ≠ 0) :
    ∃ i < k, ∃ u : (ZMod (p ^ k))ˣ, a = (p : ZMod (p ^ k)) ^ i * u := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : a.val ≠ 0 := by rwa [ZMod.val_ne_zero]
  obtain ⟨m, hm, hpm⟩ : ∃ m, a.val = p ^ (a.val.factorization p) * m ∧ ¬ p ∣ m :=
    ⟨a.val / p ^ (a.val.factorization p), (Nat.ordProj_mul_ordCompl_eq_self _ _).symm,
      Nat.not_dvd_ordCompl hp hv⟩
  set i := a.val.factorization p
  have hik : i < k := by
    have h1 : p ^ i ≤ a.val := Nat.ordProj_le p hv
    have h2 : a.val < p ^ k := ZMod.val_lt a
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt h1 h2)
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm))
  refine ⟨i, hik, ZMod.unitOfCoprime m hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val a, hm]
  push_cast
  ring

/-- If `p ^ (k - i)` kills `x`, then `p ^ i` divides `x`. -/
theorem exists_eq_pow_mul {i : ℕ} (hi : i ≤ k) {x : ZMod (p ^ k)}
    (h : (p : ZMod (p ^ k)) ^ (k - i) * x = 0) : ∃ w, x = (p : ZMod (p ^ k)) ^ i * w := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨j, hj, u, rfl⟩ := exists_pow_mul_unit hp x hx
  have h2 : (p : ZMod (p ^ k)) ^ (k - i + j) = 0 := by
    have := congrArg (· * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) h
    simp only [zero_mul] at this
    rw [← this, pow_add]
    simp [mul_assoc]
  rw [natCast_pow_eq_zero hp] at h2
  exact ⟨(p : ZMod (p ^ k)) ^ (j - i) * u, by rw [← mul_assoc, ← pow_add]; congr 2; omega⟩

/-- A nonzero element killing `x` forces `p ^ (k - 1)` to kill `x`. -/
theorem pow_smul_eq_zero {A : Type*} [AddCommGroup A] [Module (ZMod (p ^ (k + 1))) A]
    {a : ZMod (p ^ (k + 1))} (ha : a ≠ 0) {x : A} (h : a • x = 0) :
    (p : ZMod (p ^ (k + 1))) ^ k • x = 0 := by
  obtain ⟨i, hi, u, rfl⟩ := exists_pow_mul_unit hp a ha
  have h1 : (p : ZMod (p ^ (k + 1))) ^ i • x = 0 := by
    have := congrArg (((u⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) • ·) h
    simp only [smul_zero, smul_smul] at this
    rwa [mul_comm _ (u : ZMod (p ^ (k + 1))), ← mul_assoc, Units.inv_mul, one_mul] at this
  have e : (p : ZMod (p ^ (k + 1))) ^ k = (p : ZMod (p ^ (k + 1))) ^ (k - i) * (p : ZMod _) ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [e, mul_smul, h1, smul_zero]

/-- Free `ZMod (p ^ k)`-modules satisfy Baer's criterion. -/
theorem baer_finsupp (s : Type*) : Module.Baer (ZMod (p ^ k)) (s →₀ ZMod (p ^ k)) := by
  classical
  intro I g
  by_cases hI : ∃ a ∈ I, a ≠ 0
  · have hex : ∃ i, (p : ZMod (p ^ k)) ^ i ∈ I := by
      obtain ⟨a, haI, ha⟩ := hI
      obtain ⟨j, -, u, rfl⟩ := exists_pow_mul_unit hp a ha
      refine ⟨j, ?_⟩
      have := I.mul_mem_right (((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) haI
      rwa [mul_assoc, Units.mul_inv, mul_one] at this
    set i := Nat.find hex
    have hiI : (p : ZMod (p ^ k)) ^ i ∈ I := Nat.find_spec hex
    have hmem : ∀ x ∈ I, ∃ y, x = (p : ZMod (p ^ k)) ^ i * y := by
      intro x hx
      by_cases hx0 : x = 0
      · exact ⟨0, by simp [hx0]⟩
      obtain ⟨j, -, u, rfl⟩ := exists_pow_mul_unit hp x hx0
      have hjI : (p : ZMod (p ^ k)) ^ j ∈ I := by
        have := I.mul_mem_right (((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) hx
        rwa [mul_assoc, Units.mul_inv, mul_one] at this
      have hij : i ≤ j := Nat.find_min' hex hjI
      exact ⟨(p : ZMod (p ^ k)) ^ (j - i) * u, by rw [← mul_assoc, ← pow_add]; congr 2; omega⟩
    have hik : i ≤ k := by
      by_contra h
      have h0 : (p : ZMod (p ^ k)) ^ k ∈ I := by
        rw [(natCast_pow_eq_zero hp).2 le_rfl]; exact I.zero_mem
      exact h (Nat.find_min' hex h0)
    set v := g ⟨_, hiI⟩
    have hv : ∀ t, (p : ZMod (p ^ k)) ^ (k - i) * v t = 0 := by
      intro t
      have : (p : ZMod (p ^ k)) ^ (k - i) • v = 0 := by
        rw [← g.map_smul]
        have : (p : ZMod (p ^ k)) ^ (k - i) • (⟨_, hiI⟩ : I) = 0 := by
          ext
          simp only [Submodule.coe_smul, smul_eq_mul, ← pow_add, Submodule.coe_zero]
          rw [natCast_pow_eq_zero hp]
          omega
        rw [this, map_zero]
      simpa using congrArg (· t) this
    set m : s →₀ ZMod (p ^ k) := v.mapRange (fun c => if h : (p : ZMod (p ^ k)) ^ (k - i) * c = 0
      then (if c = 0 then 0 else Classical.choose (exists_eq_pow_mul hp hik h)) else 0) (by simp)
    have hm : (p : ZMod (p ^ k)) ^ i • m = v := by
      ext t
      simp only [m, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, dif_pos (hv t)]
      split_ifs with h0
      · rw [h0, mul_zero]
      · exact (Classical.choose_spec (exists_eq_pow_mul hp hik (hv t))).symm
    refine ⟨LinearMap.toSpanSingleton (ZMod (p ^ k)) _ m, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := hmem x hx
    have : (⟨_, hx⟩ : I) = y • (⟨_, hiI⟩ : I) := by
      ext; simp [mul_comm]
    rw [this, g.map_smul, LinearMap.toSpanSingleton_apply]
    change _ = y • v
    rw [← hm, smul_smul, mul_comm]
  · push_neg at hI
    refine ⟨0, fun x hx => ?_⟩
    obtain rfl := hI x hx
    rw [LinearMap.zero_apply]
    exact (g.map_zero).symm.trans (congrArg g (by ext; rfl))

end PrimePow

/-! ### Direct sums of cyclic groups inside `ι →₀ ZMod N` -/

/-- The direct sum of copies of `ZMod (τ i)`, as a subgroup of `ι →₀ ZMod N`. -/
def K (N : ℕ) (ι : Type*) (τ : ι → ℕ) : AddSubgroup (ι →₀ ZMod N) where
  carrier := {f | ∀ i, (τ i : ZMod N) * f i = 0}
  add_mem' {f g} hf hg i := by simp [mul_add, hf i, hg i]
  zero_mem' i := by simp
  neg_mem' {f} hf i := by simp [hf i]

theorem mem_K {N : ℕ} {ι : Type*} {τ : ι → ℕ} {f : ι →₀ ZMod N} :
    f ∈ K N ι τ ↔ ∀ i, (τ i : ZMod N) * f i = 0 := Iff.rfl

/-- The subgroup of `ZMod N` killed by `q`. -/
def ann (N q : ℕ) : AddSubgroup (ZMod N) where
  carrier := {x | (q : ZMod N) * x = 0}
  add_mem' {x y} hx hy := by simp_all [Set.mem_setOf_eq, mul_add]
  zero_mem' := by simp
  neg_mem' {x} hx := by simp_all

theorem natCast_mul_mod {N q c x : ℕ} (hc : c * q = N) :
    ((c * (x % q) : ℕ) : ZMod N) = ((c * x : ℕ) : ZMod N) := by
  have : c * x = c * (x % q) + N * (x / q) := by
    rw [← hc]; conv_lhs => rw [← Nat.mod_add_div x q]
    ring
  rw [this]
  push_cast
  simp

/-- `ZMod q` is the subgroup of `ZMod N` killed by `q`. -/
noncomputable def annEquiv (N q : ℕ) [NeZero N] (hq : q ∣ N) : ZMod q ≃+ ann N q := by
  have hq0 : q ≠ 0 := fun h => NeZero.ne N (by simpa [h] using hq)
  haveI : NeZero q := ⟨hq0⟩
  set c := N / q
  have hc' : c * q = N := Nat.div_mul_cancel hq
  have hc : N = q * c := by rw [mul_comm]; exact hc'.symm
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => NeZero.ne N (by rw [hc, h, mul_zero])
  exact
  { toFun := fun a => ⟨((c * a.val : ℕ) : ZMod N), by
      change (q : ZMod N) * _ = 0
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hc]
      exact ⟨a.val, by ring⟩⟩
    invFun := fun y => ((y.1.val / c : ℕ) : ZMod q)
    left_inv := fun a => by
      simp only
      have hlt : c * a.val < N := by
        rw [← hc']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hcpos
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hcpos, ZMod.natCast_zmod_val]
    right_inv := fun y => by
      obtain ⟨y, hy⟩ := y
      change (q : ZMod N) * y = 0 at hy
      have h1 : N ∣ q * y.val := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; rwa [ZMod.natCast_zmod_val]
      have h2 : c ∣ y.val :=
        Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hq0) ((dvd_of_eq hc.symm).trans h1)
      obtain ⟨t, ht⟩ := h2
      ext
      simp only
      rw [ht, Nat.mul_div_cancel_left _ hcpos, ZMod.val_natCast, natCast_mul_mod hc', ← ht,
        ZMod.natCast_zmod_val]
    map_add' := fun a b => by
      ext
      simp only [AddSubgroup.coe_add, ZMod.val_add]
      rw [natCast_mul_mod hc']
      push_cast
      ring }

/-- The inverse of `annEquiv`, extended by `0`. -/
noncomputable def annInv (N q : ℕ) [NeZero N] (hq : q ∣ N) (y : ZMod N) : ZMod q :=
  if h : (q : ZMod N) * y = 0 then (annEquiv N q hq).symm ⟨y, h⟩ else 0

theorem annInv_zero (N q : ℕ) [NeZero N] (hq : q ∣ N) : annInv N q hq 0 = 0 := by
  rw [annInv, dif_pos (mul_zero _)]
  exact (AddEquiv.map_eq_zero_iff _).2 rfl

theorem annInv_coe (N q : ℕ) [NeZero N] (hq : q ∣ N) (a : ZMod q) :
    annInv N q hq (annEquiv N q hq a : ZMod N) = a := by
  rw [annInv, dif_pos (show (q : ZMod N) * (annEquiv N q hq a : ZMod N) = 0 from
    (annEquiv N q hq a).2)]
  simp

theorem coe_annInv (N q : ℕ) [NeZero N] (hq : q ∣ N) {y : ZMod N} (hy : (q : ZMod N) * y = 0) :
    (annEquiv N q hq (annInv N q hq y) : ZMod N) = y := by
  rw [annInv, dif_pos hy]
  simp

/-- A free `ZMod q`-module as a direct sum of copies of `ZMod q`. -/
noncomputable def finsuppEquivK (N q : ℕ) [NeZero N] (hq : q ∣ N) (s : Type*) :
    (s →₀ ZMod q) ≃+ K N s (fun _ => q) where
  toFun f := ⟨f.mapRange (fun a => ((annEquiv N q hq a : ann N q) : ZMod N)) (by simp),
    fun i => by simp only [Finsupp.mapRange_apply]; exact (annEquiv N q hq (f i)).2⟩
  invFun g := g.1.mapRange (annInv N q hq) (annInv_zero N q hq)
  left_inv f := by
    ext i
    simp only [Finsupp.mapRange_apply]
    exact annInv_coe N q hq (f i)
  right_inv g := by
    ext i
    simp only [Finsupp.mapRange_apply]
    exact coe_annInv N q hq (g.2 i)
  map_add' f g := by
    ext i
    simp

/-- A direct sum over `α ⊕ γ` is the product of the direct sums over `α` and over `γ`. -/
noncomputable def sumEquivK (N : ℕ) {α γ : Type*} (τ : α → ℕ) (σ : γ → ℕ) :
    K N α τ × K N γ σ ≃+ K N (α ⊕ γ) (Sum.elim τ σ) where
  toFun x := ⟨(Finsupp.sumFinsuppAddEquivProdFinsupp).symm (x.1.1, x.2.1), fun i => by
    rcases i with i | i
    · simpa [Finsupp.sumFinsuppAddEquivProdFinsupp] using x.1.2 i
    · simpa [Finsupp.sumFinsuppAddEquivProdFinsupp] using x.2.2 i⟩
  invFun y := (⟨(Finsupp.sumFinsuppAddEquivProdFinsupp y.1).1, fun i => by
      simpa [Finsupp.sumFinsuppAddEquivProdFinsupp] using y.2 (Sum.inl i)⟩,
    ⟨(Finsupp.sumFinsuppAddEquivProdFinsupp y.1).2, fun i => by
      simpa [Finsupp.sumFinsuppAddEquivProdFinsupp] using y.2 (Sum.inr i)⟩)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_add' x y := by ext; simp

/-- A trivial group is the empty direct sum. -/
noncomputable def trivialEquivK (N : ℕ) (A : Type*) [AddCommGroup A] (hA : ∀ a : A, a = 0) :
    A ≃+ K N Empty Empty.elim where
  toFun _ := 0
  invFun _ := 0
  left_inv a := (hA a).symm
  right_inv y := Subsingleton.elim _ _
  map_add' _ _ := by simp

/-! ### Splitting off coprime parts -/

/-- The elements killed by `u`. -/
def tors (A : Type*) [AddCommGroup A] (u : ℕ) : AddSubgroup A where
  carrier := {a | u • a = 0}
  add_mem' {a b} ha hb := by simp_all [Set.mem_setOf_eq, smul_add]
  zero_mem' := by simp
  neg_mem' {a} ha := by simp_all

theorem mem_tors {A : Type*} [AddCommGroup A] {u : ℕ} {a : A} : a ∈ tors A u ↔ u • a = 0 :=
  Iff.rfl

/-- If `u * w` kills `A` with `u` and `w` coprime, `A` is the product of the parts killed by `u`
and by `w`. -/
noncomputable def coprimeEquiv (A : Type*) [AddCommGroup A] {u w : ℕ} (huw : u.Coprime w)
    (hA : ∀ a : A, (u * w) • a = 0) : A ≃+ tors A u × tors A w := by
  have hb : (u : ℤ) * u.gcdA w + w * u.gcdB w = 1 := by
    have := Nat.gcd_eq_gcd_ab u w
    rw [huw.gcd_eq_one] at this
    push_cast at this
    linarith
  set x := u.gcdA w
  set y := u.gcdB w
  have hA' : ∀ a : A, ((u : ℤ) * w) • a = 0 := fun a => by
    rw [show ((u : ℤ) * w) = ((u * w : ℕ) : ℤ) by push_cast; ring, natCast_zsmul]
    exact hA a
  have hkill_u : ∀ b : A, u • b = 0 → ((u : ℤ) * x) • b = 0 := fun b hb' => by
    rw [mul_comm, mul_smul, natCast_zsmul, hb', smul_zero]
  have hkill_w : ∀ c : A, w • c = 0 → ((w : ℤ) * y) • c = 0 := fun c hc' => by
    rw [mul_comm, mul_smul, natCast_zsmul, hc', smul_zero]
  exact
  { toFun := fun a => (⟨((w : ℤ) * y) • a, by
        change u • _ = 0
        rw [← natCast_zsmul, smul_smul, show (u : ℤ) * (w * y) = y * (u * w) by ring,
          mul_smul, hA', smul_zero]⟩,
      ⟨((u : ℤ) * x) • a, by
        change w • _ = 0
        rw [← natCast_zsmul, smul_smul, show (w : ℤ) * (u * x) = x * (u * w) by ring,
          mul_smul, hA', smul_zero]⟩)
    invFun := fun bc => bc.1.1 + bc.2.1
    left_inv := fun a => by
      simp only
      rw [← add_smul, add_comm, hb, one_smul]
    right_inv := fun bc => by
      obtain ⟨⟨b, hb'⟩, ⟨c, hc'⟩⟩ := bc
      change u • b = 0 at hb'
      change w • c = 0 at hc'
      ext
      · simp only [smul_add, hkill_w c hc', add_zero]
        rw [show (w : ℤ) * y = 1 - u * x by linarith, sub_smul, one_smul, hkill_u b hb',
          sub_zero]
      · simp only [smul_add, hkill_u b hb', zero_add]
        rw [show (u : ℤ) * x = 1 - w * y by linarith, sub_smul, one_smul, hkill_w c hc',
          sub_zero]
    map_add' := fun a b => by ext <;> simp [smul_add] }

/-! ### The decomposition -/

/-- A `ZMod (p ^ (k + 1))`-module splits off a free summand, leaving a complement of exponent
dividing `p ^ k`. -/
theorem splitFree (N : ℕ) [NeZero N] {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : p ^ (k + 1) ∣ N)
    (A : Type) [AddCommGroup A] [Module (ZMod (p ^ (k + 1))) A] :
    ∃ (s : Type) (C : Submodule (ZMod (p ^ (k + 1))) A), (∀ c : C, p ^ k • c = 0) ∧
      Nonempty (A ≃+ K N s (fun _ => p ^ (k + 1)) × C) := by
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn (ZMod (p ^ (k + 1))) (id : A → A)
  set b := Module.Basis.span hs
  set F := Submodule.span (ZMod (p ^ (k + 1))) (Set.range fun x : s => id (x : A)) with hF
  have hFs : Submodule.span (ZMod (p ^ (k + 1))) (id '' s) = F := by
    rw [hF, Set.image_id]
    congr 1
    ext x
    simp only [id_eq, Set.mem_range, Subtype.exists, exists_prop, exists_eq_right]
  obtain ⟨h, hh'⟩ := Module.Baer.extension_property (baer_finsupp (k := k + 1) hp s) F.subtype
    (Submodule.injective_subtype F) b.repr.toLinearMap
  have hh : ∀ x : F, h x = b.repr x := fun x => LinearMap.congr_fun hh' x
  set r : A →ₗ[ZMod (p ^ (k + 1))] F := b.repr.symm.toLinearMap ∘ₗ h
  have hr : ∀ x : F, r x = x := fun x => by
    simp only [r, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [show h x = b.repr x from hh x, LinearEquiv.symm_apply_apply]
  have hcompl := LinearMap.isCompl_of_proj hr
  refine ⟨s, LinearMap.ker r, ?_, ⟨(Submodule.prodEquivOfIsCompl F _ hcompl).symm.toAddEquiv.trans
    ((b.repr.toAddEquiv.trans (finsuppEquivK N (p ^ (k + 1)) hk s)).prodCongr (AddEquiv.refl _))⟩⟩
  intro c
  have h0 : ∀ y : A, y ∈ F → y ∈ LinearMap.ker r → y = 0 := fun y h1 h2 => by
    have := hcompl.inf_eq_bot
    rw [Submodule.eq_bot_iff] at this
    exact this y ⟨h1, h2⟩
  ext
  change p ^ k • (c : A) = 0
  by_cases hcs : (c : A) ∈ s
  · rw [h0 c (Submodule.subset_span ⟨⟨c, hcs⟩, rfl⟩) c.2, smul_zero]
  · obtain ⟨a, ha0, hamem⟩ := hmax c hcs
    rw [hFs] at hamem
    have hac : a • (c : A) = 0 := h0 _ hamem ((LinearMap.ker r).smul_mem a c.2)
    have := pow_smul_eq_zero hp ha0 hac
    rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this

/-- A group of exponent dividing `p ^ k` is a direct sum of cyclic groups of orders `p ^ j`. -/
theorem primary (N : ℕ) [NeZero N] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p ^ k ∣ N → ∀ (A : Type) [AddCommGroup A], (∀ a : A, p ^ k • a = 0) →
    ∃ (ι : Type) (τ : ι → ℕ), (∀ i, IsPrimePow (τ i) ∧ τ i ∣ p ^ k) ∧
      Nonempty (A ≃+ K N ι τ) := by
  induction k with
  | zero =>
    intro _ A _ hA
    exact ⟨Empty, Empty.elim, fun i => i.elim,
      ⟨trivialEquivK N A fun a => by simpa using hA a⟩⟩
  | succ k ih =>
    intro hk A _ hA
    haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨s, C, hC, ⟨e⟩⟩ := @splitFree N _ p hp k hk A _ (AddCommGroup.zmodModule hA)
    obtain ⟨ι', τ', hτ', ⟨eC⟩⟩ :=
      ih ((pow_dvd_pow p (Nat.le_succ k)).trans hk) C hC
    refine ⟨s ⊕ ι', Sum.elim (fun _ => p ^ (k + 1)) τ', ?_,
      ⟨e.trans (((AddEquiv.refl _).prodCongr eC).trans (sumEquivK N _ _))⟩⟩
    rintro (i | i)
    · exact ⟨hp.prime.isPrimePow.pow (Nat.succ_ne_zero k), dvd_rfl⟩
    · exact ⟨(hτ' i).1, (hτ' i).2.trans (pow_dvd_pow p (Nat.le_succ k))⟩

/-- **Prüfer–Baer.** A group of exponent dividing `m` (with `m ∣ N`) is a direct sum of cyclic
groups of prime power orders dividing `m`. -/
theorem decomp (N : ℕ) [NeZero N] (m : ℕ) : m ∣ N → ∀ (A : Type) [AddCommGroup A],
    (∀ a : A, m • a = 0) → ∃ (ι : Type) (τ : ι → ℕ),
      (∀ i, IsPrimePow (τ i) ∧ τ i ∣ m) ∧ Nonempty (A ≃+ K N ι τ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm A _ hA
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · interval_cases m
    · exact absurd (Nat.eq_zero_of_zero_dvd hm) (NeZero.ne N)
    · exact ⟨Empty, Empty.elim, fun i => i.elim,
        ⟨trivialEquivK N A fun a => by simpa using hA a⟩⟩
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set e := m.factorization p
  set m' := m / p ^ e
  have hm0 : m ≠ 0 := by omega
  have hmeq : p ^ e * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : (p ^ e).Coprime m' := (Nat.coprime_ordCompl hp hm0).pow_left e
  have he : 0 < e := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
  have hm'lt : m' < m := Nat.div_lt_self (by omega) (Nat.one_lt_pow he.ne' hp.one_lt)
  have hpe : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hm' : m' ∣ m := Nat.ordCompl_dvd m p
  set E := coprimeEquiv A hcop (fun a => by rw [hmeq]; exact hA a)
  obtain ⟨ι₁, τ₁, h₁, ⟨e₁⟩⟩ := primary N hp e (hpe.trans hm) (tors A (p ^ e))
    (fun a => Subtype.ext a.2)
  obtain ⟨ι₂, τ₂, h₂, ⟨e₂⟩⟩ := ih m' hm'lt (hm'.trans hm) (tors A m') (fun a => Subtype.ext a.2)
  refine ⟨ι₁ ⊕ ι₂, Sum.elim τ₁ τ₂, ?_, ⟨E.trans ((e₁.prodCongr e₂).trans (sumEquivK N _ _))⟩⟩
  rintro (i | i)
  · exact ⟨(h₁ i).1, (h₁ i).2.trans hpe⟩
  · exact ⟨(h₂ i).1, (h₂ i).2.trans hm'⟩

end FODecide.BoundedGroups
