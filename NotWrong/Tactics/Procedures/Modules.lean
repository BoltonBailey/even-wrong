/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.EF
public import NotWrong.Tactics.Procedures.BoundedGroups
public import EvenWrong.Tactics.Languages
public import EvenWrong.Tactics.SetDecisionProcedure

/-!
# Modules over `ZMod N`

The sentences true in every `ZMod N`-module are decidable. By `BoundedGroups.decomp`, every
`ZMod N`-module is a direct sum of cyclic groups `ZMod d` with `d` a prime power dividing `N`. Two
such direct sums satisfy the same sentences of quantifier depth `q` when, for each `d`, they have
the same number of summands `ZMod d` or both have at least `q` (`backForth`). So a sentence of
depth `q` holds in every module iff it holds in the finitely many finite modules with at most `q`
summands of each kind, which are checked one by one.

The back-and-forth system keeps a finite set of coordinates on each side, matched by a bijection
preserving the kinds of the summands, such that the tuples are supported on these coordinates and
agree under the matching. A new element is brought into this form by a change of coordinates:
coordinates of the same kind outside the matched set are reduced against one of them by
transvections, since in `ZMod d` with `d` a prime power, divisibility is a total preorder.
-/

@[expose] public section

namespace FODecide.Modules

open FirstOrder FirstOrder.Language Structure FODecide.BoundedGroups FODecide.EF FODecide.Theories

/-! ### Arithmetic -/

/-- In `ZMod N`, `a` divides `b` when `gcd a N` divides `b`. -/
theorem dvd_of_gcd_dvd {N : ℕ} [NeZero N] {a b : ZMod N} (h : Nat.gcd a.val N ∣ b.val) :
    a ∣ b := by
  obtain ⟨t, ht⟩ := h
  have hg : ((Nat.gcd a.val N : ℕ) : ZMod N) = a * (a.val.gcdA N : ZMod N) := by
    have := Nat.gcd_eq_gcd_ab a.val N
    have h2 := congrArg (fun z : ℤ => (z : ZMod N)) this
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero] at h2
    exact h2
  refine ⟨(a.val.gcdA N : ZMod N) * t, ?_⟩
  rw [← ZMod.natCast_zmod_val b, ht, Nat.cast_mul, hg, mul_assoc]

/-- Elements of `ZMod N` killed by a prime power `d`: comparing `gcd · N` by size is comparing it by
divisibility. -/
theorem gcd_dvd_gcd_of_le {N d : ℕ} [NeZero N] (hd : IsPrimePow d) (hdN : d ∣ N) {a b : ZMod N}
    (ha : (d : ZMod N) * a = 0) (hb : (d : ZMod N) * b = 0)
    (hle : Nat.gcd a.val N ≤ Nat.gcd b.val N) : Nat.gcd a.val N ∣ Nat.gcd b.val N := by
  obtain ⟨p, e, hp, he, rfl⟩ := hd
  have hp' : p.Prime := hp.nat_prime
  set c := N / p ^ e
  have hc : c * p ^ e = N := Nat.div_mul_cancel hdN
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => NeZero.ne N (by rw [← hc, h, zero_mul])
  have key : ∀ x : ZMod N, ((p ^ e : ℕ) : ZMod N) * x = 0 →
      ∃ i ≤ e, Nat.gcd x.val N = c * p ^ i := by
    intro x hx
    have h1 : N ∣ p ^ e * x.val := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rwa [ZMod.natCast_zmod_val, ← Nat.cast_pow]
    have h2 : c ∣ x.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp'.pos e)
      ((dvd_of_eq (show p ^ e * c = N by rw [mul_comm]; exact hc)).trans h1)
    obtain ⟨y, hy⟩ := h2
    have h3 : Nat.gcd y (p ^ e) ∣ p ^ e := Nat.gcd_dvd_right _ _
    obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp').1 h3
    refine ⟨i, hi, ?_⟩
    rw [hy, ← hc, mul_comm c (p ^ e), mul_comm (p ^ e) c, Nat.gcd_mul_left, hi']
  obtain ⟨i, hi, hia⟩ := key a ha
  obtain ⟨j, hj, hjb⟩ := key b hb
  rw [hia, hjb] at hle ⊢
  have : p ^ i ≤ p ^ j := Nat.le_of_mul_le_mul_left hle hcpos
  exact Nat.mul_dvd_mul_left c (Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp'.one_lt).1 this))

/-! ### Terms -/

variable {N : ℕ}

/-- Terms commute with additive maps. -/
theorem realize_map {A B : Type*} [AddCommGroup A] [Module (ZMod N) A] [AddCommGroup B]
    [Module (ZMod N) B] (f : A →+ B) {β : Type*} (v : β → A) (t : (moduleLang N).Term β) :
    t.realize (f ∘ v) = f (t.realize v) := by
  induction t with
  | var => rfl
  | func F ts ih =>
    cases F with
    | zero => exact (map_zero f).symm
    | add =>
      change (ts 0).realize (f ∘ v) + (ts 1).realize (f ∘ v) =
        f ((ts 0).realize v + (ts 1).realize v)
      rw [ih 0, ih 1, map_add]
    | neg =>
      change -(ts 0).realize (f ∘ v) = f (-(ts 0).realize v)
      rw [ih 0, map_neg]
    | smul r =>
      change r • (ts 0).realize (f ∘ v) = f (r • (ts 0).realize v)
      rw [ih 0, ZMod.map_smul]

theorem realize_zero {β : Type*} (t : (moduleLang N).Term β) :
    t.realize (fun _ => (0 : ZMod N)) = 0 := by
  have := realize_map (A := ZMod N) (B := ZMod N) (0 : ZMod N →+ ZMod N) (fun _ => 0) t
  rw [AddMonoidHom.zero_apply] at this
  exact this

/-- The `i`-th coordinate. -/
noncomputable def coord {ι : Type*} (τ : ι → ℕ) (i : ι) : K N ι τ →+ ZMod N :=
  (Finsupp.applyAddHom i).comp (K N ι τ).subtype

/-- Equality of values of terms, coordinate by coordinate. -/
theorem realize_eq_iff {A : Type*} [AddCommGroup A] [Module (ZMod N) A] {ι : Type*}
    {τ : ι → ℕ} (α : A ≃+ K N ι τ) {β : Type*} (v : β → A) (t₁ t₂ : (moduleLang N).Term β) :
    t₁.realize v = t₂.realize v ↔
      ∀ i, t₁.realize (fun b => (α (v b)).1 i) = t₂.realize (fun b => (α (v b)).1 i) := by
  have key : ∀ (t : (moduleLang N).Term β) i,
      t.realize (fun b => (α (v b)).1 i) = (α (t.realize v)).1 i := fun t i => by
    have := realize_map ((coord τ i).comp α.toAddMonoidHom) v t
    exact this
  simp only [key]
  constructor
  · intro h i; rw [h]
  · intro h
    apply α.injective
    exact Subtype.ext (Finsupp.ext h)

/-! ### The back-and-forth system -/

/-- A witness that `xs` and `ys` are related at depth `k`: decompositions of `A` and `B` into
cyclic summands, finite sets `U` and `W` of coordinates matched by `g` and `h`, with the tuples
supported on them and agreeing under the matching, and as many unmatched summands of each kind on
both sides, or at least `k`. -/
structure Witness (A B : Type) [AddCommGroup A] [Module (ZMod N) A] [AddCommGroup B]
    [Module (ZMod N) B] (k : ℕ) {m : ℕ} (xs : Fin m → A) (ys : Fin m → B) where
  ι : Type
  κ : Type
  τ : ι → ℕ
  σ : κ → ℕ
  hτ : ∀ i, IsPrimePow (τ i) ∧ τ i ∣ N
  hσ : ∀ j, IsPrimePow (σ j) ∧ σ j ∣ N
  α : A ≃+ K N ι τ
  β : B ≃+ K N κ σ
  U : Finset ι
  W : Finset κ
  g : ι → κ
  h : κ → ι
  hU : ∀ i ∈ U, g i ∈ W ∧ h (g i) = i ∧ σ (g i) = τ i
  hW : ∀ j ∈ W, h j ∈ U ∧ g (h j) = j
  suppA : ∀ l, ∀ i ∉ U, (α (xs l)).1 i = 0
  suppB : ∀ l, ∀ j ∉ W, (β (ys l)).1 j = 0
  agree : ∀ l, ∀ i ∈ U, (β (ys l)).1 (g i) = (α (xs l)).1 i
  count : ∀ d, {i | i ∉ U ∧ τ i = d}.encard = {j | j ∉ W ∧ σ j = d}.encard ∨
    ((k : ℕ∞) ≤ {i | i ∉ U ∧ τ i = d}.encard ∧ (k : ℕ∞) ≤ {j | j ∉ W ∧ σ j = d}.encard)

variable {A B : Type} [AddCommGroup A] [Module (ZMod N) A] [AddCommGroup B] [Module (ZMod N) B]

/-- The relation is symmetric. -/
def Witness.symm {k m : ℕ} {xs : Fin m → A} {ys : Fin m → B} (w : Witness (N := N) A B k xs ys) :
    Witness (N := N) B A k ys xs where
  ι := w.κ
  κ := w.ι
  τ := w.σ
  σ := w.τ
  hτ := w.hσ
  hσ := w.hτ
  α := w.β
  β := w.α
  U := w.W
  W := w.U
  g := w.h
  h := w.g
  hU j hj := ⟨(w.hW j hj).1, (w.hW j hj).2, by
    have := (w.hU _ (w.hW j hj).1).2.2; rw [(w.hW j hj).2] at this; exact this.symm⟩
  hW i hi := ⟨(w.hU i hi).1, (w.hU i hi).2.1⟩
  suppA := w.suppB
  suppB := w.suppA
  agree l j hj := by
    have := w.agree l _ (w.hW j hj).1
    rw [(w.hW j hj).2] at this
    exact this.symm
  count d := by
    rcases w.count d with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩

/-- Related tuples satisfy the same equations. -/
theorem Witness.term {k m : ℕ} {xs : Fin m → A} {ys : Fin m → B}
    (w : Witness (N := N) A B k xs ys) (t₁ t₂ : (moduleLang N).Term (Empty ⊕ Fin m)) :
    t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔
      t₁.realize (Sum.elim Empty.elim ys) = t₂.realize (Sum.elim Empty.elim ys) := by
  rw [realize_eq_iff w.α, realize_eq_iff w.β]
  have vA : ∀ i, (fun b => (w.α (Sum.elim Empty.elim xs b)).1 i) =
      Sum.elim Empty.elim (fun l => (w.α (xs l)).1 i) := fun i => by
    funext b; rcases b with b | b
    · exact b.elim
    · rfl
  have vB : ∀ j, (fun b => (w.β (Sum.elim Empty.elim ys b)).1 j) =
      Sum.elim Empty.elim (fun l => (w.β (ys l)).1 j) := fun j => by
    funext b; rcases b with b | b
    · exact b.elim
    · rfl
  simp only [vA, vB]
  have zA : ∀ i ∉ w.U, (fun l => (w.α (xs l)).1 i) = fun _ => 0 := fun i hi => by
    funext l; exact w.suppA l i hi
  have zB : ∀ j ∉ w.W, (fun l => (w.β (ys l)).1 j) = fun _ => 0 := fun j hj => by
    funext l; exact w.suppB l j hj
  have z0 : ∀ t : (moduleLang N).Term (Empty ⊕ Fin m),
      t.realize (Sum.elim Empty.elim fun _ => (0 : ZMod N)) = 0 := fun t => by
    have : (Sum.elim Empty.elim fun _ => (0 : ZMod N) : Empty ⊕ Fin m → ZMod N) =
        fun _ => 0 := by
      funext b; rcases b with b | b
      · exact b.elim
      · rfl
    rw [this, realize_zero]
  constructor
  · intro hA j
    by_cases hj : j ∈ w.W
    · have := hA (w.h j)
      have e : (fun l => (w.α (xs l)).1 (w.h j)) = fun l => (w.β (ys l)).1 j := by
        funext l
        rw [← w.agree l _ (w.hW j hj).1, (w.hW j hj).2]
      rwa [e] at this
    · rw [zB j hj, z0, z0]
  · intro hB i
    by_cases hi : i ∈ w.U
    · have := hB (w.g i)
      have e : (fun l => (w.β (ys l)).1 (w.g i)) = fun l => (w.α (xs l)).1 i := by
        funext l
        exact w.agree l i hi
      rwa [e] at this
    · rw [zA i hi, z0, z0]

/-! ### Changes of coordinates -/

section Transvection

variable {ι : Type} [DecidableEq ι] {τ : ι → ℕ}

theorem sum_single_apply (S : Finset ι) (v : ι → ZMod N) (j : ι) :
    (∑ i ∈ S, Finsupp.single i (v i)) j = if j ∈ S then v j else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- Subtract `c i` times coordinate `rep i` from each coordinate `i ∈ S`. -/
noncomputable def transv (S : Finset ι) (rep : ι → ι) (c : ι → ZMod N)
    (hS : ∀ i ∈ S, τ (rep i) = τ i ∧ rep i ∉ S) : K N ι τ ≃+ K N ι τ := by
  have hmem : ∀ (f : K N ι τ) (s : ZMod N), (s = 1 ∨ s = -1) →
      f.1 + s • ∑ i ∈ S, Finsupp.single i (c i * f.1 (rep i)) ∈ K N ι τ := by
    intro f s _ j
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_single_apply, mul_add]
    rw [f.2 j]
    split_ifs with hj
    · rw [← (hS j hj).1]
      have := f.2 (rep j)
      linear_combination (s * c j) * this
    · simp
  exact
  { toFun := fun f => ⟨f.1 + (-1 : ZMod N) • ∑ i ∈ S, Finsupp.single i (c i * f.1 (rep i)),
      hmem f _ (Or.inr rfl)⟩
    invFun := fun f => ⟨f.1 + (1 : ZMod N) • ∑ i ∈ S, Finsupp.single i (c i * f.1 (rep i)),
      hmem f _ (Or.inl rfl)⟩
    left_inv := fun f => by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sum_single_apply]
      by_cases hj : j ∈ S
      · simp only [hj, (hS j hj).2, ↓reduceIte]; ring
      · simp only [hj, ↓reduceIte]; ring
    right_inv := fun f => by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sum_single_apply]
      by_cases hj : j ∈ S
      · simp only [hj, (hS j hj).2, ↓reduceIte]; ring
      · simp only [hj, ↓reduceIte]; ring
    map_add' := fun f g => by
      ext j
      simp only [AddSubgroup.coe_add, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, sum_single_apply]
      split_ifs <;> ring }

theorem transv_apply (S : Finset ι) (rep : ι → ι) (c : ι → ZMod N)
    (hS : ∀ i ∈ S, τ (rep i) = τ i ∧ rep i ∉ S) (f : K N ι τ) (j : ι) :
    (transv S rep c hS f).1 j = f.1 j - if j ∈ S then c j * f.1 (rep j) else 0 := by
  change (f.1 + (-1 : ZMod N) • ∑ i ∈ S, Finsupp.single i (c i * f.1 (rep i))) j = _
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_single_apply]
  split_ifs <;> ring

end Transvection

/-! ### Choosing a coordinate of each kind -/

/-- For the unmatched part `T` of the support of `z`, a representative `rep i` of the kind of each
`i ∈ T`, whose value divides the values of all coordinates of that kind. -/
theorem exists_rep {ι : Type} {τ : ι → ℕ} [NeZero N] (hτ : ∀ i, IsPrimePow (τ i) ∧ τ i ∣ N)
    (z : K N ι τ) (T : Finset ι) :
    ∃ (rep : ι → ι) (c : ι → ZMod N), ∀ i ∈ T, rep i ∈ T ∧ τ (rep i) = τ i ∧
      rep (rep i) = rep i ∧ z.1 i = c i * z.1 (rep i) ∧
      ∀ i' ∈ T, τ i' = τ i → rep i' = rep i := by
  classical
  have hex : ∀ d, (∃ i ∈ T, τ i = d) → ∃ i ∈ T.filter (fun i => τ i = d),
      ∀ i' ∈ T.filter (fun i => τ i = d), Nat.gcd (z.1 i).val N ≤ Nat.gcd (z.1 i').val N := by
    intro d ⟨i, hi, hid⟩
    exact Finset.exists_min_image _ _ ⟨i, Finset.mem_filter.2 ⟨hi, hid⟩⟩
  let repD : ∀ d, (∃ i ∈ T, τ i = d) → ι := fun d h => Classical.choose (hex d h)
  have repD_spec : ∀ d h, repD d h ∈ T.filter (fun i => τ i = d) ∧
      ∀ i' ∈ T.filter (fun i => τ i = d), Nat.gcd (z.1 (repD d h)).val N ≤
        Nat.gcd (z.1 i').val N := fun d h => Classical.choose_spec (hex d h)
  let rep : ι → ι := fun i => if h : i ∈ T then repD (τ i) ⟨i, h, rfl⟩ else i
  have hrep : ∀ i (hi : i ∈ T), rep i = repD (τ i) ⟨i, hi, rfl⟩ := fun i hi => dif_pos hi
  have hrepT : ∀ i ∈ T, rep i ∈ T ∧ τ (rep i) = τ i := fun i hi => by
    rw [hrep i hi]
    exact Finset.mem_filter.1 (repD_spec (τ i) ⟨i, hi, rfl⟩).1
  have hrepD : ∀ d d' (_ : d = d') p p', repD d p = repD d' p' := by
    rintro d _ rfl p p'; rfl
  have hsame : ∀ i ∈ T, ∀ i' ∈ T, τ i' = τ i → rep i' = rep i := fun i hi i' hi' h => by
    rw [hrep i hi, hrep i' hi']
    exact hrepD _ _ h ⟨i', hi', rfl⟩ ⟨i, hi, rfl⟩
  have hdiv : ∀ i ∈ T, z.1 (rep i) ∣ z.1 i := fun i hi => by
    apply dvd_of_gcd_dvd
    have hle := (repD_spec (τ i) ⟨i, hi, rfl⟩).2 i (Finset.mem_filter.2 ⟨hi, rfl⟩)
    rw [← hrep i hi] at hle
    refine (gcd_dvd_gcd_of_le (hτ i).1 (hτ i).2 ?_ (z.2 i) hle).trans (Nat.gcd_dvd_left _ _)
    rw [← (hrepT i hi).2]; exact z.2 (rep i)
  choose c hc using fun i : T => hdiv i.1 i.2
  refine ⟨rep, fun i => if h : i ∈ T then c ⟨i, h⟩ else 0, fun i hi => ⟨(hrepT i hi).1,
    (hrepT i hi).2, hsame i hi _ (hrepT i hi).1 (hrepT i hi).2, ?_,
    fun i' hi' h => hsame i hi i' hi' h⟩⟩
  simp only [dif_pos hi]
  rw [hc ⟨i, hi⟩, mul_comm]

/-! ### The forth step -/

/-- After a change of coordinates fixing the tuple, a new element is supported on the matched
coordinates and a set `R` of unmatched coordinates, of pairwise different kinds. -/
theorem Witness.normalize [NeZero N] {k m : ℕ} {xs : Fin m → A} {ys : Fin m → B}
    (w : Witness (N := N) A B k xs ys) (x : A) :
    ∃ (w' : Witness (N := N) A B k xs ys) (R : Finset w'.ι), (∀ r ∈ R, r ∉ w'.U) ∧
      Set.InjOn w'.τ R ∧ ∀ i, i ∉ w'.U → i ∉ R → (w'.α x).1 i = 0 := by
  classical
  set z := w.α x
  let T := (z.1.support).filter (· ∉ w.U)
  obtain ⟨rep, c, hrep⟩ := exists_rep w.hτ z T
  let S := T.filter (fun i => rep i ≠ i)
  let R := T.filter (fun i => rep i = i)
  have hS : ∀ i ∈ S, w.τ (rep i) = w.τ i ∧ rep i ∉ S := fun i hi => by
    have hiT := (Finset.mem_filter.1 hi).1
    refine ⟨(hrep i hiT).2.1, fun h => (Finset.mem_filter.1 h).2 (hrep i hiT).2.2.1⟩
  let γ := transv S rep c hS
  have hfix : ∀ l, (w.α.trans γ) (xs l) = w.α (xs l) := fun l => by
    apply Subtype.ext; apply Finsupp.ext; intro j
    change (γ (w.α (xs l))).1 j = _
    rw [transv_apply]
    split_ifs with hj
    · have hT := (hrep j (Finset.mem_filter.1 hj).1).1
      rw [w.suppA l _ (Finset.mem_filter.1 hT).2, mul_zero, sub_zero]
    · rw [sub_zero]
  refine ⟨{ w with
    α := w.α.trans γ
    suppA := fun l i hi => by rw [hfix]; exact w.suppA l i hi
    agree := fun l i hi => by rw [hfix]; exact w.agree l i hi }, R, ?_, ?_, ?_⟩
  · intro r hr; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2
  · intro r hr r' hr' h
    have h1 := Finset.mem_filter.1 hr
    have h2 := Finset.mem_filter.1 hr'
    have := (hrep r h1.1).2.2.2.2 r' h2.1 h.symm
    rw [h1.2, h2.2] at this
    exact this.symm
  · intro i hiU hiR
    change (γ z).1 i = 0
    rw [transv_apply]
    split_ifs with hiS
    · rw [(hrep i (Finset.mem_filter.1 hiS).1).2.2.2.1, sub_self]
    · rw [sub_zero]
      by_contra hz
      have hiT : i ∈ T := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hz, hiU⟩
      by_cases h : rep i = i
      · exact hiR (Finset.mem_filter.2 ⟨hiT, h⟩)
      · exact hiS (Finset.mem_filter.2 ⟨hiT, h⟩)

/-- Matching the coordinates `R` of a normalized new element with fresh coordinates on the other
side, of the same kinds. -/
theorem Witness.extend {k m : ℕ} {xs : Fin m → A} {ys : Fin m → B}
    (w : Witness (N := N) A B (k + 1) xs ys) (x : A) (R : Finset w.ι)
    (hRU : ∀ r ∈ R, r ∉ w.U) (hinj : Set.InjOn w.τ R)
    (hx : ∀ i, i ∉ w.U → i ∉ R → (w.α x).1 i = 0) :
    ∃ y, Nonempty (Witness (N := N) A B k (Fin.snoc xs x) (Fin.snoc ys y)) := by
  classical
  have hex : ∀ r : R, ∃ j, j ∉ w.W ∧ w.σ j = w.τ r := fun r => by
    have hmem : r.1 ∈ {i | i ∉ w.U ∧ w.τ i = w.τ r} := ⟨hRU r r.2, rfl⟩
    have hpos : (0 : ℕ∞) < {i | i ∉ w.U ∧ w.τ i = w.τ r}.encard := Set.encard_pos.2 ⟨_, hmem⟩
    have : ({j | j ∉ w.W ∧ w.σ j = w.τ r} : Set w.κ).Nonempty := by
      rw [← Set.encard_pos]
      rcases w.count (w.τ r) with h | h
      · rwa [← h]
      · exact lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) h.2
    exact this
  choose jr hjr using hex
  have jr_inj : ∀ r r' : R, jr r = jr r' → r = r' := fun r r' h => by
    have : w.τ r = w.τ r' := by rw [← (hjr r).2, ← (hjr r').2, h]
    exact Subtype.ext (hinj (Finset.mem_coe.2 r.2) (Finset.mem_coe.2 r'.2) this)
  let U' := w.U ∪ R
  let J := R.attach.image jr
  let W' := w.W ∪ J
  let g' : w.ι → w.κ := fun i => if h : i ∈ R then jr ⟨i, h⟩ else w.g i
  let h' : w.κ → w.ι := fun j => if h : ∃ r : R, jr r = j then (Classical.choose h).1 else w.h j
  have hg'R : ∀ r : R, g' r = jr r := fun r => dif_pos r.2
  have hg'U : ∀ i ∈ w.U, g' i = w.g i := fun i hi => dif_neg fun h => hRU i h hi
  have hh'J : ∀ r : R, h' (jr r) = r := fun r => by
    have hr : ∃ r' : R, jr r' = jr r := ⟨r, rfl⟩
    change (if h : ∃ r' : R, jr r' = jr r then (Classical.choose h).1 else w.h (jr r)) = r
    rw [dif_pos hr, jr_inj _ _ (Classical.choose_spec hr)]
  have hh'W : ∀ j ∈ w.W, h' j = w.h j := fun j hj => dif_neg fun ⟨r, hr⟩ => (hjr r).1 (hr ▸ hj)
  have hU' : ∀ i ∈ U', g' i ∈ W' ∧ h' (g' i) = i ∧ w.σ (g' i) = w.τ i := fun i hi => by
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [hg'U i hi]
      have := w.hU i hi
      exact ⟨Finset.mem_union_left _ this.1, by rw [hh'W _ this.1, this.2.1], this.2.2⟩
    · rw [hg'R ⟨i, hi⟩]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_attach _ _, rfl⟩),
        hh'J _, (hjr _).2⟩
  have hW' : ∀ j ∈ W', h' j ∈ U' ∧ g' (h' j) = j := fun j hj => by
    rcases Finset.mem_union.1 hj with hj | hj
    · rw [hh'W j hj]
      have := w.hW j hj
      exact ⟨Finset.mem_union_left _ this.1, by rw [hg'U _ this.1, this.2]⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hj
      rw [hh'J r, hg'R r]
      exact ⟨Finset.mem_union_right _ r.2, rfl⟩
  have hσ' : ∀ j ∈ W', w.σ j = w.τ (h' j) := fun j hj => by
    have := (hU' _ (hW' j hj).1).2.2
    rwa [(hW' j hj).2] at this
  let fY : w.κ → ZMod N := fun j => if j ∈ W' then (w.α x).1 (h' j) else 0
  have hfY : ∀ j, fY j ≠ 0 → j ∈ W' := fun j hj => by
    by_contra h; exact hj (if_neg h)
  let Y : K N w.κ w.σ := ⟨Finsupp.onFinset W' fY hfY, by
    intro j
    rw [Finsupp.onFinset_apply]
    change (w.σ j : ZMod N) * (if j ∈ W' then (w.α x).1 (h' j) else 0) = 0
    split_ifs with hj
    · rw [hσ' j hj]; exact (w.α x).2 _
    · rw [mul_zero]⟩
  have hY : ∀ j, (Y.1 j) = fY j := fun j => Finsupp.onFinset_apply (hf := hfY)
  have hy : w.β (w.β.symm Y) = Y := w.β.apply_symm_apply Y
  refine ⟨w.β.symm Y, ⟨{
    ι := w.ι, κ := w.κ, τ := w.τ, σ := w.σ, hτ := w.hτ, hσ := w.hσ, α := w.α, β := w.β,
    U := U', W := W', g := g', h := h', hU := hU', hW := hW',
    suppA := ?_, suppB := ?_, agree := ?_, count := ?_ }⟩⟩
  · intro l i hi
    have hi' := Finset.mem_union.not.1 hi
    push Not at hi'
    induction l using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hx i hi'.1 hi'.2
    | cast l => rw [Fin.snoc_castSucc]; exact w.suppA l i hi'.1
  · intro l j hj
    induction l using Fin.lastCases with
    | last => rw [Fin.snoc_last, hy, hY]; exact if_neg hj
    | cast l =>
      rw [Fin.snoc_castSucc]; exact w.suppB l j fun h => hj (Finset.mem_union_left _ h)
  · intro l i hi
    induction l using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last, hy, hY]
      change (if g' i ∈ W' then (w.α x).1 (h' (g' i)) else 0) = _
      rw [if_pos (hU' i hi).1, (hU' i hi).2.1]
    | cast l =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rcases Finset.mem_union.1 hi with hi | hi
      · rw [hg'U i hi]; exact w.agree l i hi
      · rw [hg'R ⟨i, hi⟩, w.suppB l _ (hjr _).1, w.suppA l i (hRU i hi)]
  · intro d
    by_cases hd : ∃ r ∈ R, w.τ r = d
    · obtain ⟨r, hr, rfl⟩ := hd
      have hA : {i | i ∉ U' ∧ w.τ i = w.τ r} = {i | i ∉ w.U ∧ w.τ i = w.τ r} \ {r} := by
        ext i
        simp only [U', Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
          Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨hU, hR⟩, hτ⟩; exact ⟨⟨hU, hτ⟩, fun h => hR (h ▸ hr)⟩
        · rintro ⟨⟨hU, hτ⟩, hne⟩
          exact ⟨⟨hU, fun hR => hne (hinj (Finset.mem_coe.2 hR) (Finset.mem_coe.2 hr) hτ)⟩, hτ⟩
      have hB : {j | j ∉ W' ∧ w.σ j = w.τ r} =
          {j | j ∉ w.W ∧ w.σ j = w.τ r} \ {jr ⟨r, hr⟩} := by
        ext j
        simp only [W', Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
          Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨hW, hJ⟩, hσ⟩
          exact ⟨⟨hW, hσ⟩, fun h => hJ (Finset.mem_image.2 ⟨_, Finset.mem_attach _ _, h.symm⟩)⟩
        · rintro ⟨⟨hW, hσ⟩, hne⟩
          refine ⟨⟨hW, fun hJ => ?_⟩, hσ⟩
          obtain ⟨r', _, rfl⟩ := Finset.mem_image.1 hJ
          have : r' = ⟨r, hr⟩ := Subtype.ext
            (hinj (Finset.mem_coe.2 r'.2) (Finset.mem_coe.2 hr) ((hjr r').2.symm.trans hσ))
          exact hne (by rw [this])
      have eA := Set.encard_sdiff_singleton_add_one
        (show r ∈ {i | i ∉ w.U ∧ w.τ i = w.τ r} from ⟨hRU r hr, rfl⟩)
      have eB := Set.encard_sdiff_singleton_add_one
        (show jr ⟨r, hr⟩ ∈ {j | j ∉ w.W ∧ w.σ j = w.τ r} from hjr _)
      rw [hA, hB]
      rcases w.count (w.τ r) with h | h
      · left; rw [← eA, ← eB] at h; exact (WithTop.add_right_inj ENat.one_ne_top).1 h
      · right
        rw [← eA, ← eB] at h
        push_cast at h
        exact ⟨(WithTop.add_le_add_iff_right ENat.one_ne_top).1 h.1,
          (WithTop.add_le_add_iff_right ENat.one_ne_top).1 h.2⟩
    · push Not at hd
      have hA : {i | i ∉ U' ∧ w.τ i = d} = {i | i ∉ w.U ∧ w.τ i = d} := by
        ext i
        simp only [U', Set.mem_ofPred_eq, Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨hU, _⟩, hτ⟩; exact ⟨hU, hτ⟩
        · rintro ⟨hU, hτ⟩; exact ⟨⟨hU, fun hR => hd i hR hτ⟩, hτ⟩
      have hB : {j | j ∉ W' ∧ w.σ j = d} = {j | j ∉ w.W ∧ w.σ j = d} := by
        ext j
        simp only [W', Set.mem_ofPred_eq, Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨hW, _⟩, hσ⟩; exact ⟨hW, hσ⟩
        · rintro ⟨hW, hσ⟩
          refine ⟨⟨hW, fun hJ => ?_⟩, hσ⟩
          obtain ⟨r', _, rfl⟩ := Finset.mem_image.1 hJ
          exact hd r' r'.2 ((hjr r').2.symm.trans hσ)
      rw [hA, hB]
      have hk : (k : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ k
      rcases w.count d with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hk.trans h.1, hk.trans h.2⟩

/-- Witnesses form a back-and-forth system. -/
theorem backForth [NeZero N] :
    BackForth (L := moduleLang N) (fun k _ (xs : Fin _ → A) (ys : Fin _ → B) =>
      Nonempty (Witness (N := N) A B k xs ys)) where
  term := fun ⟨w⟩ t₁ t₂ => w.term t₁ t₂
  rel := by intro _ _ _ _ _ _ r; exact (r : Empty).elim
  forth := fun ⟨w⟩ x => by
    obtain ⟨w', R, h1, h2, h3⟩ := w.normalize x
    exact w'.extend x R h1 h2 h3
  back := fun ⟨w⟩ y => by
    obtain ⟨w', R, h1, h2, h3⟩ := w.symm.normalize y
    obtain ⟨x, ⟨w''⟩⟩ := w'.extend y R h1 h2 h3
    exact ⟨x, ⟨w''.symm⟩⟩

/-! ### Canonical finite models -/

/-- The possible orders of cyclic summands: divisors of `N` above `1`. -/
def kinds (N : ℕ) : List ℕ := (List.range (N + 1)).filter (fun d => 1 < d ∧ d ∣ N)

theorem kinds_nodup : (kinds N).Nodup := List.nodup_range.filter _

theorem mem_kinds [NeZero N] {d : ℕ} : d ∈ kinds N ↔ 1 < d ∧ d ∣ N := by
  simp only [kinds, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h.2), h⟩

/-- Coordinates of the canonical model with `c a` summands of the `a`-th kind. -/
abbrev Idx (N : ℕ) (c : Fin (kinds N).length → ℕ) := Σ a : Fin (kinds N).length, Fin (c a)

/-- The kind of a coordinate. -/
def kind (c : Fin (kinds N).length → ℕ) (x : Idx N c) : ℕ := (kinds N)[x.1]

/-- The canonical model: `c a` copies of `ZMod d` for the `a`-th kind `d`. -/
def canon (N : ℕ) (c : Fin (kinds N).length → ℕ) : Submodule (ZMod N) (Idx N c → ZMod N) where
  carrier := {f | ∀ x, (kind c x : ZMod N) * f x = 0}
  add_mem' {f g} hf hg x := by simp [mul_add, hf x, hg x]
  zero_mem' x := by simp
  smul_mem' r f hf x := by simp [mul_left_comm _ r, hf x]

instance (c : Fin (kinds N).length → ℕ) : DecidablePred (· ∈ canon N c) := fun f =>
  inferInstanceAs (Decidable (∀ x, (kind c x : ZMod N) * f x = 0))

instance [NeZero N] (c : Fin (kinds N).length → ℕ) : Fintype (canon N c) := Subtype.fintype _

instance (M : Type*) [(moduleLang N).Structure M] :
    ∀ l (r : (moduleLang N).Relations l) (xs : Fin l → M),
    Decidable (RelMap r xs) := fun _ r _ => (r : Empty).elim

/-- The canonical model in the form of `BoundedGroups.K`. -/
noncomputable def canonEquiv (c : Fin (kinds N).length → ℕ) :
    canon N c ≃+ K N (Idx N c) (kind c) where
  toFun f := ⟨Finsupp.equivFunOnFinite.symm f.1, fun x => f.2 x⟩
  invFun f := ⟨f.1, fun x => f.2 x⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Finsupp.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (Finsupp.ext fun _ => rfl)

/-- Every module is related, at depth `b ≥ 1`, to the canonical model with as many summands of each
kind, capped at `b`. -/
theorem exists_canon [NeZero N] (b : ℕ) (hb : 1 ≤ b) (A : Type) [AddCommGroup A]
    [Module (ZMod N) A] : ∃ c : Fin (kinds N).length → Fin (b + 1),
      ∀ (xs : Fin 0 → A) (ys : Fin 0 → canon N fun a => c a),
        Nonempty (Witness (N := N) A (canon N fun a => c a) b xs ys) := by
  classical
  have hN : ∀ a : A, N • a = 0 := fun a => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul]
  obtain ⟨ι, τ, hτ, ⟨α⟩⟩ := decomp N N dvd_rfl A hN
  have hτk : ∀ i, τ i ∈ kinds N := fun i => mem_kinds.2 ⟨(hτ i).1.one_lt, (hτ i).2⟩
  let e : Fin (kinds N).length → ℕ∞ := fun a => {i | τ i = (kinds N)[a]}.encard
  let c : Fin (kinds N).length → Fin (b + 1) := fun a =>
    ⟨(min (e a) b).toNat, Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast (min_le_right _ _))⟩
  have hc : ∀ a, ((c a : ℕ) : ℕ∞) = min (e a) b := fun a =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top b) (min_le_right _ _))
  set c' : Fin (kinds N).length → ℕ := fun a => c a
  have hinj : ∀ a a' : Fin (kinds N).length, (kinds N)[a] = (kinds N)[a'] → a = a' :=
    fun a a' h => (List.Nodup.get_inj_iff kinds_nodup).mp h
  have hcnt : ∀ a, {j : Idx N c' | kind c' j = (kinds N)[a]}.encard = min (e a) b := fun a => by
    have : {j : Idx N c' | kind c' j = (kinds N)[a]} =
        Set.range (fun t : Fin (c' a) => ⟨a, t⟩) := by
      ext ⟨a', t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_range, kind]
      constructor
      · intro h; obtain rfl := hinj _ _ h; exact ⟨t, rfl⟩
      · rintro ⟨t', h⟩; cases h; rfl
    rw [this, ← Set.image_univ, Function.Injective.encard_image (fun t t' h => by
      simpa using h), Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, ← hc]
  have he : ∀ a, 0 < e a → ∃ i, τ i = (kinds N)[a] := fun a h => Set.encard_pos.1 h
  have hpos : ∀ a, 0 < c' a → 0 < e a := fun a h => by
    have : (0 : ℕ∞) < min (e a) b := by rw [← hc]; exact_mod_cast h
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hidx : ∀ i, ∃ a : Fin (kinds N).length, (kinds N)[a] = τ i := fun i => by
    obtain ⟨n, hn, h⟩ := List.mem_iff_getElem.1 (hτk i)
    exact ⟨⟨n, hn⟩, h⟩
  have hκ : ∀ i : ι, Nonempty (Idx N c') := fun i => by
    obtain ⟨a, ha⟩ := hidx i
    have h1 : (1 : ℕ∞) ≤ e a := Order.one_le_iff_pos.2 (Set.encard_pos.2 ⟨i, ha.symm⟩)
    have h2 : (1 : ℕ∞) ≤ (c' a : ℕ∞) := by
      rw [hc]; exact le_min h1 (by exact_mod_cast hb)
    exact ⟨⟨a, ⟨0, by exact_mod_cast h2⟩⟩⟩
  have hι : ∀ j : Idx N c', ∃ i, τ i = kind c' j := fun j =>
    he j.1 (hpos j.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2.2))
  refine ⟨c, fun xs ys => ⟨{
    ι := ι, κ := Idx N c', τ := τ, σ := kind c'
    hτ := hτ
    hσ := fun j => by obtain ⟨i, hi⟩ := hι j; rw [← hi]; exact hτ i
    α := α, β := canonEquiv c', U := ∅, W := ∅
    g := fun i => Classical.choice (hκ i)
    h := fun j => Classical.choose (hι j)
    hU := fun i hi => absurd hi (Finset.notMem_empty i)
    hW := fun j hj => absurd hj (Finset.notMem_empty j)
    suppA := fun l => l.elim0
    suppB := fun l => l.elim0
    agree := fun l => l.elim0
    count := fun d => ?_ }⟩⟩
  simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  by_cases hd : d ∈ kinds N
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hd
    have h3 : {j : Idx N c' | kind c' j = (kinds N)[n]}.encard = min (e ⟨n, hn⟩) b :=
      hcnt ⟨n, hn⟩
    change e ⟨n, hn⟩ = _ ∨ _ ≤ e ⟨n, hn⟩ ∧ _
    rw [h3]
    rcases le_total (e ⟨n, hn⟩) b with h | h
    · left; rw [min_eq_left h]
    · right; rw [min_eq_right h]; exact ⟨h, le_rfl⟩
  · left
    have h1 : {i | τ i = d} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => hd (hi ▸ hτk i)
    have h2 : {j : Idx N c' | kind c' j = d} = ∅ := Set.eq_empty_of_forall_notMem fun j hj =>
      hd (hj ▸ List.getElem_mem _)
    rw [h1, h2, Set.encard_empty, Set.encard_empty]

/-! ### The decision procedure -/

/-- Whether a sentence holds in every canonical model with at most `depth φ + 1` summands of each
kind. -/
def check [NeZero N] (φ : (moduleLang N).Sentence) : Bool :=
  decide (∀ c : Fin (kinds N).length → Fin (depth φ + 2),
    evalSentence (canon N fun a => c a) φ = true)

theorem check_iff [NeZero N] (φ : (moduleLang N).Sentence) :
    check φ = true ↔ ∀ (A : Type) [AddCommGroup A] [Module (ZMod N) A], A ⊨ φ := by
  rw [check, decide_eq_true_iff]
  constructor
  · intro h A _ _
    obtain ⟨c, hc⟩ := exists_canon (N := N) (depth φ + 1) (Nat.le_add_left 1 _) A
    exact (backForth.agree_sentence φ (Nat.le_succ _) (hc _ _)).2 ((evalSentence_iff _).1 (h c))
  · intro h c
    exact (evalSentence_iff _).2 (h _)

/-- The decision procedure for the theory of `ZMod N`-modules. -/
def dp (N : ℕ) [NeZero N] : SetDecisionProcedure {φ : (moduleLang N).Sentence |
    ∀ (A : Type) [AddCommGroup A] [Module (ZMod N) A], A ⊨ φ} where
  run φ := some (check φ)
  sound φ b h := by
    cases h
    exact (check_iff φ).symm

theorem dp_isComplete (N : ℕ) [NeZero N] : (dp N).IsComplete := fun _ => rfl

end FODecide.Modules

