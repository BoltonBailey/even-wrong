/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsCharP
public import NotWrong.Tactics.Procedures.FinFieldsEvalProof
public import NotWrong.Tactics.Procedures.FinFieldsPolyModel
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Verification of Finite-Field Arithmetic, Factoring, and Frobenius Splitting Fields

Proves:
1. `fpFieldModel p [Fact p.Prime] : CompFieldModel (fpField p) (ZMod p)`.
2. `allPolysOver_spec` and `allMonicOver_spec` over any finite `CompFieldModel K F`.
3. `factorPolyFin_spec`: soundness & completeness of `factorPolyFin K elems`.
4. `findIrredOver_spec`: `findIrredOver K elems d` returns a monic irreducible of degree `d ≥ 1`.
5. `splitPolyFin_spec`: `splitPolyFin K elems f` computes the splitting field `L = F[X]/(m)`,
   all distinct roots of `f` in `L`, and all `deg m` Frobenius Galois automorphisms `Gal(L / F)`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: `fpFieldModel p` for `ZMod p` -/

lemma powMod_zmod (p : ℕ) [Fact p.Prime] (a e : ℕ) :
    ((powMod a e p : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 := powMod_eq a e p hp
  have h2 : ((powMod a e p : ℕ) : ZMod p) = ((a ^ e % p : ℕ) : ZMod p) := by rw [h1]
  rw [h2, ZMod.natCast_mod, Nat.cast_pow]

lemma fpInv_zmod (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ((fpInv p a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  unfold fpInv
  split_ifs with h0
  · have ha0 : (a : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h0)
    simp [ha0]
  · have ha_ne : (a : ZMod p) ≠ 0 := by
      intro h
      apply h0
      rw [beq_iff_eq]
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [powMod_zmod]
    have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne
    have hp2 : p - 2 + 1 = p - 1 := by have := hp.two_le; omega
    apply mul_left_cancel₀ ha_ne
    rw [mul_inv_cancel₀ ha_ne, mul_comm, ← pow_succ, hp2, hfermat]

/-- `CompFieldModel` for `fpField p` modeling `ZMod p`. -/
def fpFieldModel (p : ℕ) [Fact p.Prime] : CompFieldModel (fpField p) (ZMod p) where
  valid _ := True
  toF a := (a : ZMod p)
  valid_zero := trivial
  toF_zero := by simp [fpField]
  valid_one := trivial
  toF_one := by simp [fpField, ZMod.natCast_mod]
  valid_add _ _ := trivial
  toF_add _ _ := by simp [fpField, ZMod.natCast_mod]
  valid_sub _ _ := trivial
  toF_sub := by
    intro a b _ _
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hlt : b % p ≤ p := le_of_lt (Nat.mod_lt b hp)
    simp only [fpField, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt, ZMod.natCast_self,
      sub_eq_add_neg, zero_add]
  valid_neg _ := trivial
  toF_neg := by
    intro a _
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hlt : a % p ≤ p := le_of_lt (Nat.mod_lt a hp)
    simp only [fpField, ZMod.natCast_mod, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub]
  valid_mul _ _ := trivial
  toF_mul _ _ := by simp [fpField, ZMod.natCast_mod]
  valid_inv _ := trivial
  toF_inv := by intro a _; exact fpInv_zmod p a
  isZero_iff := by
    intro a _
    simp only [fpField, beq_iff_eq, ZMod.natCast_eq_zero_iff]
    exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
  eq_iff := by
    intro a b _ _
    simp only [fpField, beq_iff_eq, ZMod.natCast_eq_natCast_iff']

/-! ## Section 2: `allPolysOver` and `allMonicOver` over any Finite `CompFieldModel` -/

/-- A `FinFieldElems M elems` witnesses that `elems : List α` is a duplicate-free enumeration
of all elements of the finite field `F` modeled by `M : CompFieldModel K F`. -/
structure FinFieldElems {α : Type} {K : CompField α} {F : Type*} [Field F] [Fintype F]
    (M : CompFieldModel K F) (elems : List α) : Prop where
  valid : ∀ a ∈ elems, M.valid a
  surj : ∀ x : F, ∃ a ∈ elems, M.toF a = x
  nodup : (elems.map M.toF).Nodup

lemma FinFieldElems.length_eq {α : Type} {K : CompField α} {F : Type*} [Field F] [Fintype F]
    {M : CompFieldModel K F} {elems : List α} (h : FinFieldElems M elems) :
    elems.length = Fintype.card F := by
  classical
  have h1 : (elems.map M.toF).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_univ, iff_true]
    exact h.surj x
  have h2 : (elems.map M.toF).toFinset.card = (elems.map M.toF).length :=
    List.toFinset_card_of_nodup h.nodup
  rw [h1, Finset.card_univ, List.length_map] at h2
  exact h2.symm

lemma fpFieldElems (p : ℕ) [Fact p.Prime] :
    FinFieldElems (fpFieldModel p) (List.range p) where
  valid _ _ := trivial
  surj x := ⟨x.val, List.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at hij
    have hi : i.val < p := by simpa using i.isLt
    have hj : j.val < p := by simpa using j.isLt
    have heq : (i.val : ZMod p) = (j.val : ZMod p) := hij
    have hval := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext hval

section OverFinField

variable {α : Type} {K : CompField α} {F : Type*} [Field F] [Fintype F]
variable {M : CompFieldModel K F} {elems : List α}

lemma allPolysOver_spec (he : FinFieldElems M elems) (k : ℕ) :
    (∀ g ∈ allPolysOver K elems k, M.PolyValid g ∧ g.length ≤ k ∧
      (M.polyToF g = 0 ∨ (M.polyToF g).natDegree < k)) ∧
    (∀ P : Polynomial F, (P = 0 ∨ P.natDegree < k) →
      ∃ g ∈ allPolysOver K elems k, M.polyToF g = P) ∧
    ((allPolysOver K elems k).map M.polyToF).Nodup := by
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [allPolysOver, List.mem_singleton] at hg
        subst hg
        exact ⟨by intro c hc; simp at hc, le_rfl, Or.inl (by simp [CompFieldModel.polyToF])⟩
      · intro P hP
        rcases hP with rfl | hlt
        · exact ⟨[], by simp [allPolysOver], by simp [CompFieldModel.polyToF]⟩
        · omega
      · simp [allPolysOver]
  | succ k ih =>
      obtain ⟨ih_v, ih_surj, ih_nd⟩ := ih
      have htrim_len : ∀ l : Poly α, (polyTrim K l).length ≤ l.length := by
        intro l
        induction l with
        | nil => simp [polyTrim]
        | cons a as iha =>
            simp only [polyTrim]
            split_ifs
            · simp
            · simp only [List.length_cons]; omega
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [allPolysOver, List.mem_flatMap, List.mem_map] at hg
        obtain ⟨c, hc, g0, hg0, rfl⟩ := hg
        obtain ⟨hg0_v, hg0_len, hg0_deg⟩ := ih_v g0 hg0
        have hcg_v : M.PolyValid (c :: g0) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact he.valid x hc
          · exact hg0_v x hx'
        refine ⟨M.polyValid_trim hcg_v,
          (htrim_len (c :: g0)).trans (by simp only [List.length_cons]; omega), ?_⟩
        rw [M.polyToF_trim hcg_v, CompFieldModel.polyToF_cons]
        by_cases h0 : Polynomial.C (M.toF c) + Polynomial.X * M.polyToF g0 = 0
        · exact Or.inl h0
        · right
          refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · rw [Polynomial.natDegree_C]; omega
          · rcases hg0_deg with hzero | hlt
            · rw [hzero, mul_zero, Polynomial.natDegree_zero]; omega
            · by_cases hgx : M.polyToF g0 = 0
              · rw [hgx, mul_zero, Polynomial.natDegree_zero]; omega
              · rw [Polynomial.natDegree_X_mul hgx]; omega
      · intro P hP
        have hdiv_deg : P.divX = 0 ∨ P.divX.natDegree < k := by
          by_cases h0 : P.divX = 0
          · exact Or.inl h0
          · right
            rcases hP with rfl | hlt
            · simp at h0
            · have h2 : P.natDegree ≥ 1 := by
                by_contra hlt1
                have hd0 : P.natDegree = 0 := by omega
                rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.divX_C] at h0
                exact h0 rfl
              rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
              omega
        obtain ⟨c, hc, hc_eq⟩ := he.surj (P.coeff 0)
        obtain ⟨g0, hg0, hg0_eq⟩ := ih_surj P.divX hdiv_deg
        have hcg_v : M.PolyValid (c :: g0) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact he.valid x hc
          · exact (ih_v g0 hg0).1 x hx'
        refine ⟨polyTrim K (c :: g0), ?_, ?_⟩
        · simp only [allPolysOver, List.mem_flatMap, List.mem_map]
          exact ⟨c, hc, g0, hg0, rfl⟩
        · rw [M.polyToF_trim hcg_v, CompFieldModel.polyToF_cons, hc_eq, hg0_eq,
            add_comm, Polynomial.X_mul_divX_add]
      · -- Nodup: rewrite as flatMap over `elems` with mapped inner lists:
        have hmap_inner : ∀ c ∈ elems,
            ((allPolysOver K elems k).map fun g => polyTrim K (c :: g)).map M.polyToF =
            ((allPolysOver K elems k).map M.polyToF).map fun P =>
              Polynomial.C (M.toF c) + Polynomial.X * P := by
          intro c hc
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun g hg => ?_
          have hcg_v : M.PolyValid (c :: g) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact he.valid x hc
            · exact (ih_v g hg).1 x hx'
          simp only [Function.comp_apply, M.polyToF_trim hcg_v, CompFieldModel.polyToF_cons]
        have hmap_all : (allPolysOver K elems (k + 1)).map M.polyToF =
            elems.flatMap fun c =>
              ((allPolysOver K elems k).map M.polyToF).map fun P =>
                Polynomial.C (M.toF c) + Polynomial.X * P := by
          simp only [allPolysOver, List.map_flatMap]
          refine List.flatMap_congr fun c hc => hmap_inner c hc
        rw [hmap_all, List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro c _
          refine ih_nd.map fun P₁ P₂ h => ?_
          have h1 : Polynomial.X * P₁ = Polynomial.X * P₂ := add_left_cancel h
          exact mul_left_cancel₀ Polynomial.X_ne_zero h1
        · have hpw : elems.Pairwise (fun c₁ c₂ => M.toF c₁ ≠ M.toF c₂) :=
            List.pairwise_map.mp he.nodup
          refine hpw.imp fun {c₁ c₂} hne => ?_
          intro Q hQ1 hQ2
          rcases List.mem_map.mp hQ1 with ⟨P₁, _, rfl⟩
          rcases List.mem_map.mp hQ2 with ⟨P₂, _, hEq⟩
          have hc0 := congr_arg (fun p => p.coeff 0) hEq
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
            add_zero] at hc0
          exact hne hc0.symm

lemma allMonicOver_spec (he : FinFieldElems M elems) (k : ℕ) :
    (∀ g ∈ allMonicOver K elems k, M.PolyValid g ∧ (M.polyToF g).Monic ∧
      (M.polyToF g).natDegree = k) ∧
    (∀ P : Polynomial F, P.Monic → P.natDegree = k →
      ∃ g ∈ allMonicOver K elems k, M.polyToF g = P) := by
  have hpad : ∀ (g : Poly α), M.PolyValid g → g.length ≤ k →
      let pad := g ++ List.replicate (k - g.length) K.zero
      M.PolyValid (pad ++ [K.one]) ∧
      M.polyToF (pad ++ [K.one]) = M.polyToF g + Polynomial.X ^ k := by
    intro g hg hlen
    have hrep_v : M.PolyValid (List.replicate (k - g.length) K.zero) := by
      intro x hx
      rw [List.mem_replicate] at hx
      rw [hx.2]; exact M.valid_zero
    have hrep_0 : M.polyToF (List.replicate (k - g.length) K.zero) = 0 := by
      generalize k - g.length = m
      induction m with
      | zero => simp [CompFieldModel.polyToF]
      | succ m ihm =>
          simp [List.replicate_succ, CompFieldModel.polyToF_cons, M.toF_zero, ihm]
    have hpolyToF_app : ∀ (l₁ l₂ : Poly α),
        M.polyToF (l₁ ++ l₂) = M.polyToF l₁ + M.polyToF l₂ * Polynomial.X ^ l₁.length := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [CompFieldModel.polyToF]
      | cons a as iha =>
          simp only [List.cons_append, CompFieldModel.polyToF_cons, List.length_cons, iha,
            pow_succ']
          ring
    have hpad_v : M.PolyValid (g ++ List.replicate (k - g.length) K.zero) := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hg x h1
      · exact hrep_v x h2
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hpad_v x h1
      · simp only [List.mem_singleton] at h2; rw [h2]; exact M.valid_one
    · rw [hpolyToF_app, hpolyToF_app, hrep_0, zero_mul, add_zero]
      have hlen_pad : (g ++ List.replicate (k - g.length) K.zero).length = k := by
        simp only [List.length_append, List.length_replicate]; omega
      rw [hlen_pad]
      simp [CompFieldModel.polyToF_cons, CompFieldModel.polyToF, M.toF_one]
  obtain ⟨hv, hsurj, _⟩ := allPolysOver_spec he k
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    obtain ⟨hg0_v, hg0_len, hg0_deg⟩ := hv g0 hg0
    obtain ⟨hp_v, hp_eq⟩ := hpad g0 hg0_v hg0_len
    refine ⟨hp_v, ?_, ?_⟩
    · rw [hp_eq]
      rcases hg0_deg with h0 | hlt
      · rw [h0, zero_add]; exact Polynomial.monic_X_pow k
      · by_cases hg0_0 : M.polyToF g0 = 0
        · rw [hg0_0, zero_add]; exact Polynomial.monic_X_pow k
        · exact (Polynomial.monic_X_pow k).add_of_right (by
            rw [Polynomial.degree_eq_natDegree hg0_0, Polynomial.degree_X_pow]
            exact_mod_cast hlt)
    · rw [hp_eq]
      rcases hg0_deg with h0 | hlt
      · rw [h0, zero_add, Polynomial.natDegree_X_pow]
      · rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_X_pow]; exact hlt), Polynomial.natDegree_X_pow]
  · intro P hP_mon hP_deg
    set Q := P - Polynomial.X ^ k
    have hQ_deg : Q = 0 ∨ Q.natDegree < k := by
      by_cases hQ0 : Q = 0
      · exact Or.inl hQ0
      · right
        have hle : Q.natDegree ≤ k := by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          rw [hP_deg, Polynomial.natDegree_X_pow]; exact max_le le_rfl le_rfl
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hlc : Q.coeff k = 0 := by
          simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self]
          rw [← hP_deg, ← Polynomial.leadingCoeff, hP_mon.leadingCoeff, sub_self]
        have hlc_ne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
        rw [heq] at hlc_ne
        exact hlc_ne hlc
    obtain ⟨g0, hg0, hg0_eq⟩ := hsurj Q hQ_deg
    obtain ⟨hg0_v, hg0_len, _⟩ := hv g0 hg0
    obtain ⟨_, hp_eq⟩ := hpad g0 hg0_v hg0_len
    refine ⟨(g0 ++ List.replicate (k - g0.length) K.zero) ++ [K.one],
      List.mem_map.mpr ⟨g0, hg0, rfl⟩, ?_⟩
    rw [hp_eq, hg0_eq]
    simp [Q]

/-! ## Section 3: `factorPolyFin_spec` -/

lemma polyMod_eq_mod {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b)
    (hb_nz : M.polyToF b ≠ 0) :
    M.PolyValid (polyMod K a b) ∧ M.polyToF (polyMod K a b) = M.polyToF a % M.polyToF b := by
  obtain ⟨hr_v, ⟨q, hq⟩, hdeg⟩ := M.polyMod_spec ha hb hb_nz
  refine ⟨hr_v, ?_⟩
  have hlt : (M.polyToF (polyMod K a b)).degree < (M.polyToF b).degree := by
    rcases hdeg with h0 | hlt
    · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hb_nz]
      exact WithBot.bot_lt_coe _
    · by_cases h0 : M.polyToF (polyMod K a b) = 0
      · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hb_nz]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hb_nz]
        exact_mod_cast hlt
  have hmod_r : M.polyToF (polyMod K a b) % M.polyToF b = M.polyToF (polyMod K a b) :=
    (Polynomial.mod_eq_self_iff hb_nz).mpr hlt
  rw [hq, Polynomial.add_mod, Polynomial.mul_mod, EuclideanDomain.mod_self, mul_zero,
    EuclideanDomain.zero_mod, zero_add, hmod_r]

lemma divOutFactor_spec {g f : Poly α} (hg_v : M.PolyValid g) (hg_mon : (M.polyToF g).Monic)
    (hg_deg : 1 ≤ (M.polyToF g).natDegree)
    (hf_v : M.PolyValid f) (hf_mon : (M.polyToF f).Monic) (fuel : ℕ) :
    let res := divOutFactor K g fuel f
    M.PolyValid res ∧ (M.polyToF res).Monic ∧ M.polyToF res ∣ M.polyToF f ∧
    (∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF f →
      u ∣ M.polyToF res ∨ u ∣ M.polyToF g) ∧
    ((M.polyToF f).natDegree < fuel → ¬ M.polyToF g ∣ M.polyToF res) := by
  induction fuel generalizing f with
  | zero =>
      exact ⟨hf_v, hf_mon, dvd_refl _, fun _ _ h => Or.inl h, fun h => by omega⟩
  | succ fuel ih =>
      dsimp only [divOutFactor]
      have hdg_eq : polyDeg K g = (M.polyToF g).natDegree := (M.polyToF_natDegree hg_v).symm
      have hdf_eq : polyDeg K f = (M.polyToF f).natDegree := (M.polyToF_natDegree hf_v).symm
      obtain ⟨hmod_v, hmod_eq⟩ := polyMod_eq_mod hf_v hg_v hg_mon.ne_zero
      split_ifs with hlt hdvd
      · refine ⟨hf_v, hf_mon, dvd_refl _, fun _ _ h => Or.inl h, fun _ hdiv => ?_⟩
        have hle := Polynomial.natDegree_le_of_dvd hdiv hf_mon.ne_zero
        omega
      · have hmod0 : M.polyToF (polyMod K f g) = 0 := (M.polyIsZero_iff hmod_v).mp hdvd
        have hgdvd : M.polyToF g ∣ M.polyToF f := by
          rw [hmod_eq] at hmod0
          exact EuclideanDomain.mod_eq_zero.mp hmod0
        obtain ⟨hq_v, hdiv_eq⟩ := M.polyDiv_exact hf_v hg_v hg_mon.ne_zero hgdvd
        have hq_ne : M.polyToF (polyDiv K f g) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hdiv_eq; exact hf_mon.ne_zero hdiv_eq
        have hq_mon : (M.polyToF (polyDiv K f g)).Monic := by
          have hlc : (M.polyToF f).leadingCoeff =
              (M.polyToF g).leadingCoeff * (M.polyToF (polyDiv K f g)).leadingCoeff := by
            rw [hdiv_eq, Polynomial.leadingCoeff_mul]
          rw [hf_mon.leadingCoeff, hg_mon.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hq_deg : (M.polyToF (polyDiv K f g)).natDegree < (M.polyToF f).natDegree := by
          rw [hdiv_eq, Polynomial.natDegree_mul hg_mon.ne_zero hq_ne]; omega
        obtain ⟨hr_v, hr_mon, hr_dvd, hr_irred, hr_ndvd⟩ := ih hq_v hq_mon
        refine ⟨hr_v, hr_mon, dvd_trans hr_dvd ⟨M.polyToF g, by rw [hdiv_eq, mul_comm]⟩, ?_, ?_⟩
        · intro u hu huf
          rw [hdiv_eq] at huf
          have hp : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu
          rcases hp.dvd_or_dvd huf with hug | huq
          · exact Or.inr hug
          · exact hr_irred u hu huq
        · intro hfuel
          exact hr_ndvd (by omega)
      · refine ⟨hf_v, hf_mon, dvd_refl _, fun _ _ h => Or.inl h, fun _ hdiv => ?_⟩
        apply hdvd
        rw [M.polyIsZero_iff hmod_v, hmod_eq, EuclideanDomain.mod_eq_zero.mpr hdiv]

/-- Complete specification of `factorPolyFin K elems`:
returns a list of valid, monic, irreducible polynomials over `F` that are precisely (up to
associates) the irreducible divisors of `f`, with no duplicates! -/
theorem factorPolyFin_spec (he : FinFieldElems M elems) (f : Poly α) (hf : M.PolyValid f) :
    let facs := factorPolyFin K elems f
    (∀ g ∈ facs, M.PolyValid g ∧ (M.polyToF g).Monic ∧ Irreducible (M.polyToF g)) ∧
    (facs.map M.polyToF).Nodup ∧
    (M.polyToF f ≠ 0 → ∀ u : Polynomial F, Irreducible u →
      (u ∣ M.polyToF f ↔ ∃ g ∈ facs, Associated u (M.polyToF g))) := by
  classical
  -- Helper: trialDivList invariant
  have hlist : ∀ (d : ℕ) (hd : 1 ≤ d) (cands : List (Poly α))
      (hcands : ∀ g ∈ cands, M.PolyValid g ∧ (M.polyToF g).Monic ∧ (M.polyToF g).natDegree = d)
      (cur : Poly α) (hcur_v : M.PolyValid cur) (hcur_mon : (M.polyToF cur).Monic)
      (hcur_min : ∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF cur → d ≤ u.natDegree)
      (acc : List (Poly α))
      (hacc_ok : ∀ h ∈ acc, M.PolyValid h ∧ (M.polyToF h).Monic ∧ Irreducible (M.polyToF h))
      (hacc_nd : (acc.map M.polyToF).Nodup)
      (hacc_disj : ∀ h ∈ acc, ¬ M.polyToF h ∣ M.polyToF cur),
      let (cur', acc') := trialDivList K cands cur acc
      M.PolyValid cur' ∧ (M.polyToF cur').Monic ∧ M.polyToF cur' ∣ M.polyToF cur ∧
      (∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF cur' → d ≤ u.natDegree) ∧
      (∀ g ∈ cands, ¬ M.polyToF g ∣ M.polyToF cur') ∧
      (∀ h ∈ acc', M.PolyValid h ∧ (M.polyToF h).Monic ∧ Irreducible (M.polyToF h)) ∧
      (acc'.map M.polyToF).Nodup ∧
      (∀ h ∈ acc', ¬ M.polyToF h ∣ M.polyToF cur') ∧
      (∀ u : Polynomial F, Irreducible u →
        ((u ∣ M.polyToF cur ∨ ∃ h ∈ acc, Associated u (M.polyToF h)) ↔
         (u ∣ M.polyToF cur' ∨ ∃ h ∈ acc', Associated u (M.polyToF h)))) := by
    intro d hd cands
    induction cands with
    | nil =>
        intro _ cur hcur_v hcur_mon hcur_min acc hacc_ok hacc_nd hacc_disj
        exact ⟨hcur_v, hcur_mon, dvd_refl _, hcur_min, by intro g hg; simp at hg,
          hacc_ok, hacc_nd, hacc_disj, fun _ _ => Iff.rfl⟩
    | cons g gs ih =>
        intro hcands cur hcur_v hcur_mon hcur_min acc hacc_ok hacc_nd hacc_disj
        obtain ⟨hg_v, hg_mon, hg_deg⟩ := hcands g (by simp)
        have hgs : ∀ x ∈ gs, M.PolyValid x ∧ (M.polyToF x).Monic ∧ (M.polyToF x).natDegree = d :=
          fun x hx => hcands x (by simp [hx])
        dsimp only [trialDivList]
        have hdg_eq : polyDeg K g = d := by rw [← M.polyToF_natDegree hg_v, hg_deg]
        have hdcur_eq : polyDeg K cur = (M.polyToF cur).natDegree := (M.polyToF_natDegree hcur_v).symm
        obtain ⟨hmod_v, hmod_eq⟩ := polyMod_eq_mod hcur_v hg_v hg_mon.ne_zero
        split_ifs with hlt hmod
        · refine ⟨hcur_v, hcur_mon, dvd_refl _, hcur_min, ?_, hacc_ok, hacc_nd, hacc_disj,
            fun _ _ => Iff.rfl⟩
          intro g' hg' hdvd
          dsimp only at hdvd
          have hg'_deg : (M.polyToF g').natDegree = d := (hcands g' hg').2.2
          have hle := Polynomial.natDegree_le_of_dvd hdvd hcur_mon.ne_zero
          have hlt' : (M.polyToF cur).natDegree < d := by rw [← hdcur_eq, ← hdg_eq]; exact hlt
          omega
        · -- `g ∣ cur`! Since `cur` has no irreducible divisor of degree `< d`, `g` MUST be irreducible!
          have hg_dvd_cur : M.polyToF g ∣ M.polyToF cur := by
            have h0 := (M.polyIsZero_iff hmod_v).mp hmod
            rw [hmod_eq] at h0
            exact EuclideanDomain.mod_eq_zero.mp h0
          have hg_irred : Irreducible (M.polyToF g) := by
            have hg_not_unit : ¬ IsUnit (M.polyToF g) := by
              intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
            obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_mon.ne_zero
            have hu_ge : d ≤ u.natDegree := hcur_min u hu_irred (dvd_trans hu_dvd hg_dvd_cur)
            have hu_le : u.natDegree ≤ d := by
              rw [← hg_deg]; exact Polynomial.natDegree_le_of_dvd hu_dvd hg_mon.ne_zero
            obtain ⟨w, hw⟩ := hu_dvd
            have hw_ne : w ≠ 0 := fun h0 => hg_mon.ne_zero (by rw [hw, h0, mul_zero])
            have hw_deg : w.natDegree = 0 := by
              have h1 := congr_arg Polynomial.natDegree hw
              rw [Polynomial.natDegree_mul hu_irred.ne_zero hw_ne, hg_deg] at h1
              omega
            have hw_unit : IsUnit w := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg]
              exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
                intro h0; exact hw_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg, h0, map_zero])))
            exact (associated_mul_unit_right u w hw_unit).irreducible hu_irred |> fun h => by rwa [← hw] at h
          have hg_not_acc : M.polyToF g ∉ acc.map M.polyToF := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨h, hh, heq⟩
            exact hacc_disj h hh (by rw [heq]; exact hg_dvd_cur)
          obtain ⟨hcur'_v, hcur'_mon, hcur'_dvd, hcur'_irred, hcur'_ndvd⟩ :=
            divOutFactor_spec hg_v hg_mon (by omega) hcur_v hcur_mon (polyDeg K cur + 1)
          have hg_ndvd_cur' : ¬ M.polyToF g ∣ M.polyToF (divOutFactor K g (polyDeg K cur + 1) cur) :=
            hcur'_ndvd (by omega)
          have hih := ih hgs _ hcur'_v hcur'_mon
            (fun u hu hud => hcur_min u hu (dvd_trans hud hcur'_dvd))
            (g :: acc)
            (fun h hh => by
              rcases List.mem_cons.mp hh with rfl | hh'
              · exact ⟨hg_v, hg_mon, hg_irred⟩
              · exact hacc_ok h hh')
            (by rw [List.map_cons, List.nodup_cons]; exact ⟨hg_not_acc, hacc_nd⟩)
            (fun h hh hdvd => by
              rcases List.mem_cons.mp hh with rfl | hh'
              · exact hg_ndvd_cur' hdvd
              · exact hacc_disj h hh' (dvd_trans hdvd hcur'_dvd))
          obtain ⟨hv', hmon', hdvd', hmin', hndvd_gs, hok', hnd', hdisj', hiff'⟩ := hih
          refine ⟨hv', hmon', dvd_trans hdvd' hcur'_dvd, hmin', ?_, hok', hnd', hdisj', ?_⟩
          · intro g' hg' hdvd_g'
            rcases List.mem_cons.mp hg' with rfl | hg''
            · exact hg_ndvd_cur' (dvd_trans hdvd_g' hdvd')
            · exact hndvd_gs g' hg'' hdvd_g'
          · intro u hu
            rw [← hiff' u hu]
            constructor
            · rintro (huc | ⟨h, hh, hass⟩)
              · rcases hcur'_irred u hu huc with huc' | hug
                · exact Or.inl huc'
                · exact Or.inr ⟨g, by simp, hu.associated_of_dvd hg_irred hug⟩
              · exact Or.inr ⟨h, by simp [hh], hass⟩
            · rintro (huc' | ⟨h, hh, hass⟩)
              · exact Or.inl (dvd_trans huc' hcur'_dvd)
              · rcases List.mem_cons.mp hh with rfl | hh'
                · exact Or.inl (dvd_trans hass.dvd hg_dvd_cur)
                · exact Or.inr ⟨h, hh', hass⟩
        · have hg_ndvd : ¬ M.polyToF g ∣ M.polyToF cur := by
            intro hdiv; apply hmod
            rw [M.polyIsZero_iff hmod_v, hmod_eq]
            exact EuclideanDomain.mod_eq_zero.mpr hdiv
          obtain ⟨hv', hmon', hdvd', hmin', hndvd_gs, hok', hnd', hdisj', hiff'⟩ :=
            ih hgs cur hcur_v hcur_mon hcur_min acc hacc_ok hacc_nd hacc_disj
          refine ⟨hv', hmon', hdvd', hmin', ?_, hok', hnd', hdisj', hiff'⟩
          intro g' hg' hdvd_g'
          rcases List.mem_cons.mp hg' with rfl | hg''
          · exact hg_ndvd (dvd_trans hdvd_g' hdvd')
          · exact hndvd_gs g' hg'' hdvd_g'
  -- Helper: trialDivDegs invariant
  have hdegs : ∀ (fuel d : ℕ) (hd : 1 ≤ d)
      (cur : Poly α) (hcur_v : M.PolyValid cur) (hcur_mon : (M.polyToF cur).Monic)
      (hcur_min : ∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF cur → d ≤ u.natDegree)
      (hfuel : (M.polyToF cur).natDegree < 2 * (d + fuel))
      (acc : List (Poly α))
      (hacc_ok : ∀ h ∈ acc, M.PolyValid h ∧ (M.polyToF h).Monic ∧ Irreducible (M.polyToF h))
      (hacc_nd : (acc.map M.polyToF).Nodup)
      (hacc_disj : ∀ h ∈ acc, ¬ M.polyToF h ∣ M.polyToF cur),
      let res := trialDivDegs K elems fuel d cur acc
      (∀ h ∈ res, M.PolyValid h ∧ (M.polyToF h).Monic ∧ Irreducible (M.polyToF h)) ∧
      (res.map M.polyToF).Nodup ∧
      (∀ u : Polynomial F, Irreducible u →
        ((u ∣ M.polyToF cur ∨ ∃ h ∈ acc, Associated u (M.polyToF h)) ↔
         ∃ h ∈ res, Associated u (M.polyToF h))) := by
    intro fuel
    induction fuel with
    | zero =>
        intro d hd cur hcur_v hcur_mon hcur_min hfuel acc hacc_ok hacc_nd hacc_disj
        dsimp only [trialDivDegs]
        have hdcur_eq : polyDeg K cur = (M.polyToF cur).natDegree := (M.polyToF_natDegree hcur_v).symm
        split_ifs with hge1
        · have hcur_irred : Irreducible (M.polyToF cur) := by
            have hnu : ¬ IsUnit (M.polyToF cur) := by
              intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
            obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hcur_mon.ne_zero
            obtain ⟨w, hw⟩ := hu_dvd
            have hw_ne : w ≠ 0 := fun h0 => hcur_mon.ne_zero (by rw [hw, h0, mul_zero])
            have hu_ge : d ≤ u.natDegree := hcur_min u hu_irred ⟨w, hw⟩
            by_cases hw_deg : w.natDegree = 0
            · have hw_unit : IsUnit w := by
                rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg]
                exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
                  intro h0; exact hw_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg, h0, map_zero])))
              exact (associated_mul_unit_right u w hw_unit).irreducible hu_irred |> fun h => by rwa [← hw] at h
            · have hw_nu : ¬ IsUnit w := by
                intro hu; exact hw_deg (Polynomial.natDegree_eq_zero_of_isUnit hu)
              obtain ⟨v, hv_irred, hv_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hw_nu hw_ne
              have hv_ge : d ≤ v.natDegree := hcur_min v hv_irred (dvd_trans hv_dvd ⟨u, by rw [hw, mul_comm]⟩)
              have hv_le : v.natDegree ≤ w.natDegree := Polynomial.natDegree_le_of_dvd hv_dvd hw_ne
              have hdeg_mul := congr_arg Polynomial.natDegree hw
              rw [Polynomial.natDegree_mul hu_irred.ne_zero hw_ne] at hdeg_mul
              omega
          have ⟨hpm_eq, hpm_mon⟩ := M.polyToF_monic hcur_v hcur_mon.ne_zero
          rw [hcur_mon.leadingCoeff, inv_one, map_one, one_mul] at hpm_eq
          have hnot_mem : M.polyToF (polyMonic K cur) ∉ acc.map M.polyToF := by
            rw [hpm_eq]; intro hm
            rcases List.mem_map.mp hm with ⟨h, hh, heq⟩
            exact hacc_disj h hh (by rw [heq])
          refine ⟨?_, ?_, ?_⟩
          · intro h hh
            rcases List.mem_cons.mp hh with rfl | hh'
            · exact ⟨M.polyValid_monic hcur_v, hpm_mon, by rw [hpm_eq]; exact hcur_irred⟩
            · exact hacc_ok h hh'
          · rw [List.map_cons, List.nodup_cons]; exact ⟨hnot_mem, hacc_nd⟩
          · intro u hu
            constructor
            · rintro (huc | ⟨h, hh, hass⟩)
              · exact ⟨polyMonic K cur, by simp,
                  by rw [hpm_eq]; exact hu.associated_of_dvd hcur_irred huc⟩
              · exact ⟨h, by simp [hh], hass⟩
            · rintro ⟨h, hh, hass⟩
              rcases List.mem_cons.mp hh with rfl | hh'
              · exact Or.inl (by rw [hpm_eq] at hass; exact hass.dvd)
              · exact Or.inr ⟨h, hh', hass⟩
        · have hdeg0 : (M.polyToF cur).natDegree = 0 := by omega
          have hcur1 : M.polyToF cur = 1 := Polynomial.eq_one_of_monic_natDegree_zero hcur_mon hdeg0
          refine ⟨hacc_ok, hacc_nd, fun u hu => ?_⟩
          constructor
          · rintro (huc | hacc)
            · rw [hcur1] at huc; exact absurd (isUnit_of_dvd_one huc) hu.not_isUnit
            · exact hacc
          · exact Or.inr
    | succ fuel ih =>
        intro d hd cur hcur_v hcur_mon hcur_min hfuel acc hacc_ok hacc_nd hacc_disj
        dsimp only [trialDivDegs]
        have hdcur_eq : polyDeg K cur = (M.polyToF cur).natDegree := (M.polyToF_natDegree hcur_v).symm
        split_ifs with hgt hge1
        · have hcur_irred : Irreducible (M.polyToF cur) := by
            have hnu : ¬ IsUnit (M.polyToF cur) := by
              intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
            obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hcur_mon.ne_zero
            obtain ⟨w, hw⟩ := hu_dvd
            have hw_ne : w ≠ 0 := fun h0 => hcur_mon.ne_zero (by rw [hw, h0, mul_zero])
            have hu_ge : d ≤ u.natDegree := hcur_min u hu_irred ⟨w, hw⟩
            by_cases hw_deg : w.natDegree = 0
            · have hw_unit : IsUnit w := by
                rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg]
                exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
                  intro h0; exact hw_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg, h0, map_zero])))
              exact (associated_mul_unit_right u w hw_unit).irreducible hu_irred |> fun h => by rwa [← hw] at h
            · have hw_nu : ¬ IsUnit w := by
                intro hu; exact hw_deg (Polynomial.natDegree_eq_zero_of_isUnit hu)
              obtain ⟨v, hv_irred, hv_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hw_nu hw_ne
              have hv_ge : d ≤ v.natDegree := hcur_min v hv_irred (dvd_trans hv_dvd ⟨u, by rw [hw, mul_comm]⟩)
              have hv_le : v.natDegree ≤ w.natDegree := Polynomial.natDegree_le_of_dvd hv_dvd hw_ne
              have hdeg_mul := congr_arg Polynomial.natDegree hw
              rw [Polynomial.natDegree_mul hu_irred.ne_zero hw_ne] at hdeg_mul
              omega
          have ⟨hpm_eq, hpm_mon⟩ := M.polyToF_monic hcur_v hcur_mon.ne_zero
          rw [hcur_mon.leadingCoeff, inv_one, map_one, one_mul] at hpm_eq
          have hnot_mem : M.polyToF (polyMonic K cur) ∉ acc.map M.polyToF := by
            rw [hpm_eq]; intro hm
            rcases List.mem_map.mp hm with ⟨h, hh, heq⟩
            exact hacc_disj h hh (by rw [heq])
          refine ⟨?_, ?_, ?_⟩
          · intro h hh
            rcases List.mem_cons.mp hh with rfl | hh'
            · exact ⟨M.polyValid_monic hcur_v, hpm_mon, by rw [hpm_eq]; exact hcur_irred⟩
            · exact hacc_ok h hh'
          · rw [List.map_cons, List.nodup_cons]; exact ⟨hnot_mem, hacc_nd⟩
          · intro u hu
            constructor
            · rintro (huc | ⟨h, hh, hass⟩)
              · exact ⟨polyMonic K cur, by simp,
                  by rw [hpm_eq]; exact hu.associated_of_dvd hcur_irred huc⟩
              · exact ⟨h, by simp [hh], hass⟩
            · rintro ⟨h, hh, hass⟩
              rcases List.mem_cons.mp hh with rfl | hh'
              · exact Or.inl (by rw [hpm_eq] at hass; exact hass.dvd)
              · exact Or.inr ⟨h, hh', hass⟩
        · have hdeg0 : (M.polyToF cur).natDegree = 0 := by omega
          have hcur1 : M.polyToF cur = 1 := Polynomial.eq_one_of_monic_natDegree_zero hcur_mon hdeg0
          refine ⟨hacc_ok, hacc_nd, fun u hu => ?_⟩
          constructor
          · rintro (huc | hacc)
            · rw [hcur1] at huc; exact absurd (isUnit_of_dvd_one huc) hu.not_isUnit
            · exact hacc
          · exact Or.inr
        · obtain ⟨hmon_ok, hmon_surj⟩ := allMonicOver_spec he d
          have htd := hlist d hd (allMonicOver K elems d) hmon_ok cur hcur_v hcur_mon hcur_min
            acc hacc_ok hacc_nd hacc_disj
          rcases htd_eq : trialDivList K (allMonicOver K elems d) cur acc with ⟨cur', acc'⟩
          rw [htd_eq] at htd
          obtain ⟨hv', hmon', hdvd', hmin', hndvd_all, hok', hnd', hdisj', hiff'⟩ := htd
          have hmin_next : ∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF cur' → d + 1 ≤ u.natDegree := by
            intro u hu hud
            have hge := hmin' u hu hud
            by_contra hlt_d
            have hu_deg : u.natDegree = d := by omega
            set u_mon := Polynomial.C u.leadingCoeff⁻¹ * u
            have hu_lc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu.ne_zero
            have hu_mon_mon : u_mon.Monic := by
              rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
                inv_mul_cancel₀ hu_lc]
            have hu_mon_deg : u_mon.natDegree = d := by
              rw [Polynomial.natDegree_C_mul (inv_ne_zero hu_lc), hu_deg]
            obtain ⟨g, hg_mem, hg_eq⟩ := hmon_surj u_mon hu_mon_mon hu_mon_deg
            apply hndvd_all g hg_mem
            rw [hg_eq]
            exact dvd_trans (dvd_of_mul_left_eq (Polynomial.C u.leadingCoeff) (by
              simp only [u_mon, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu_lc, map_one, one_mul])) hud
          have hdeg_le : (M.polyToF cur').natDegree ≤ (M.polyToF cur).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd' hcur_mon.ne_zero
          obtain ⟨hres_ok, hres_nd, hres_iff⟩ :=
            ih (d + 1) (by omega) cur' hv' hmon' hmin_next (by omega) acc' hok' hnd' hdisj'
          exact ⟨hres_ok, hres_nd, fun u hu => (hiff' u hu).trans (hres_iff u hu)⟩
  -- Main proof of `factorPolyFin_spec`:
  unfold factorPolyFin
  dsimp only
  by_cases hf0 : M.polyToF f = 0
  · have hfm0 : M.polyToF (polyMonic K f) = 0 := by
      have hv := M.polyValid_monic hf
      unfold polyMonic
      have hfz : polyIsZero K f = true := (M.polyIsZero_iff hf).mpr hf0
      unfold polyIsZero at hfz
      simp only [List.isEmpty_iff] at hfz
      simp [hfz, CompFieldModel.polyToF]
    have hdeg0 : polyDeg K (polyMonic K f) = 0 := by
      rw [← M.polyToF_natDegree (M.polyValid_monic hf), hfm0, Polynomial.natDegree_zero]
    simp [hdeg0, hf0]
  · have ⟨hfm_eq, hfm_mon⟩ := M.polyToF_monic hf hf0
    have hfm_v := M.polyValid_monic hf
    have hdf_eq : polyDeg K (polyMonic K f) = (M.polyToF (polyMonic K f)).natDegree :=
      (M.polyToF_natDegree hfm_v).symm
    have hlc_ne : (M.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hfm_dvd_iff : ∀ u : Polynomial F, u ∣ M.polyToF (polyMonic K f) ↔ u ∣ M.polyToF f := by
      intro u
      rw [hfm_eq]
      exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))).dvd_mul_left
    split_ifs with h0 h1
    · have hd0 : (M.polyToF (polyMonic K f)).natDegree = 0 := by rw [← hdf_eq]; exact beq_iff_eq.mp h0
      have hfm1 : M.polyToF (polyMonic K f) = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfm_mon hd0
      refine ⟨by intro g hg; simp at hg, by simp, fun _ u hu => ?_⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      intro huf
      rw [← hfm_dvd_iff, hfm1] at huf
      exact hu.not_isUnit (isUnit_of_dvd_one huf)
    · have hd1 : (M.polyToF (polyMonic K f)).natDegree = 1 := by rw [← hdf_eq]; exact beq_iff_eq.mp h1
      have hfm_irred : Irreducible (M.polyToF (polyMonic K f)) :=
        Polynomial.irreducible_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hfm_mon.ne_zero, hd1]; rfl)
      refine ⟨fun g hg => by
          simp only [List.mem_singleton] at hg; subst hg; exact ⟨hfm_v, hfm_mon, hfm_irred⟩,
        by simp, fun _ u hu => ?_⟩
      simp only [List.mem_singleton, exists_eq_left]
      rw [← hfm_dvd_iff]
      exact ⟨hu.associated_of_dvd hfm_irred, Associated.dvd⟩
    · have hmin1 : ∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF (polyMonic K f) → 1 ≤ u.natDegree := by
        intro u hu _
        by_contra hlt
        have hd0 : u.natDegree = 0 := by omega
        exact hu.not_isUnit (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc =>
            hu.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero])))
      obtain ⟨hres_ok, hres_nd, hres_iff⟩ :=
        hdegs (polyDeg K (polyMonic K f) / 2 + 1) 1 le_rfl (polyMonic K f) hfm_v hfm_mon hmin1
          (by omega) [] (by intro h hh; simp at hh) (by simp) (by intro h hh; simp at hh)
      refine ⟨hres_ok, hres_nd, fun _ u hu => ?_⟩
      rw [← hfm_dvd_iff]
      have h := hres_iff u hu
      simpa using h

/-! ## Section 4: `findIrredOver_spec` & `splitPolyFin_spec` -/

/-- Existence of a monic irreducible polynomial of any degree `d ≥ 1` over any finite field `F`. -/
lemma exists_monic_irreducible_of_natDegree_fin {F : Type*} [Field F] [Fintype F]
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ m : Polynomial F, m.Monic ∧ Irreducible m ∧ m.natDegree = d := by
  classical
  -- Use `Polynomial.SplittingField` of `X ^ (card F ^ d) - X` over `F`!
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqd_pos : 0 < q ^ d := pow_pos (by omega) d
  set P : Polynomial F := Polynomial.X ^ (q ^ d) - Polynomial.X
  set Ω := P.SplittingField
  have hP_splits : (P.map (algebraMap F Ω)).Splits := Polynomial.SplittingField.splits P
  -- `P` is separable: its derivative is `-1` because `char F ∣ q ^ d`!
  obtain ⟨p, hchar⟩ := CharP.exists F
  haveI : CharP F p := hchar
  have hp_prime : p.Prime := by
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · exact hp
    · exfalso
      haveI : CharZero F := CharP.charP_to_charZero F
      haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
      exact not_finite F
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd_q : p ∣ q := by
    obtain ⟨k, hcard⟩ := FiniteField.card F p
    rw [show q = Fintype.card F from rfl, hcard.2]
    exact dvd_pow_self p (Nat.ne_of_gt k.pos)
  have hp_dvd_qd : p ∣ q ^ d := dvd_pow hp_dvd_q (by omega)
  have hP_deriv : Polynomial.derivative P = -1 := by
    simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have h0 : ((q ^ d : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (q ^ d)).mpr hp_dvd_qd
    rw [h0, map_zero, zero_mul, zero_sub]
  have hP_sep : P.Separable := by
    change IsCoprime P (Polynomial.derivative P)
    rw [hP_deriv]
    exact ⟨0, -1, by ring⟩
  -- The roots of `P` in `Ω` form a subfield `E : IntermediateField F Ω` of cardinality `q ^ d`!
  let E : IntermediateField F Ω := {
    carrier := {x : Ω | x ^ (q ^ d) = x}
    add_mem' := by
      intro a b ha hb
      change (a + b) ^ (q ^ d) = a + b
      haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
      have hcard_p : ∃ k : ℕ, 1 ≤ k ∧ q ^ d = p ^ k := by
        obtain ⟨k₀, hcard⟩ := FiniteField.card F p
        have hk0 : 1 ≤ (k₀ : ℕ) := k₀.pos
        refine ⟨(k₀ : ℕ) * d, by nlinarith, ?_⟩
        rw [show q = Fintype.card F from rfl, hcard.2, ← pow_mul]
      obtain ⟨k, _, hpk⟩ := hcard_p
      rw [hpk, add_pow_char_pow, ← hpk, ha, hb]
    zero_mem' := by change (0 : Ω) ^ (q ^ d) = 0; exact zero_pow (by omega)
    mul_mem' := by
      intro a b ha hb
      change (a * b) ^ (q ^ d) = a * b
      rw [mul_pow, ha, hb]
    one_mem' := by change (1 : Ω) ^ (q ^ d) = 1; exact one_pow _
    inv_mem' := by
      intro a ha
      change a⁻¹ ^ (q ^ d) = a⁻¹
      rw [inv_pow, ha]
    algebraMap_mem' := by
      intro c
      change (algebraMap F Ω c) ^ (q ^ d) = algebraMap F Ω c
      rw [← map_pow]
      congr 1
      have h1 : c ^ q = c := FiniteField.pow_card c
      clear hP_splits hP_deriv hP_sep hp_dvd_qd hp_dvd_q hqd_pos
      induction d with
      | zero => omega
      | succ d' ih =>
          cases d' with
          | zero => simpa using h1
          | succ d'' =>
              rw [pow_succ, pow_mul, ih (by omega), h1]
  }
  -- `E` has exactly `q ^ d` elements (the roots of the separable polynomial `P.map (algebraMap F Ω)`):
  have hP_map_sep : (P.map (algebraMap F Ω)).Separable := hP_sep.map
  have hP_map_deg : (P.map (algebraMap F Ω)).natDegree = q ^ d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F Ω).injective]
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ (q ^ d) : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have : 2 ^ 1 ≤ q ^ d := (Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right (by omega) hd)
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hroots_card : (P.map (algebraMap F Ω)).roots.toFinset.card = q ^ d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_map_sep),
      ← Polynomial.Splits.natDegree_eq_card_roots hP_splits, hP_map_deg]
  have hE_eq_roots : ∀ x : Ω, x ∈ E ↔ x ∈ (P.map (algebraMap F Ω)).roots.toFinset := by
    intro x
    have hP_map_ne : P.map (algebraMap F Ω) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_map_deg; omega
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_map_ne, Polynomial.IsRoot]
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rfl
  let eEquiv : (P.map (algebraMap F Ω)).roots.toFinset ≃ E :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, (hE_eq_roots x).mpr hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, (hE_eq_roots x).mp hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype E := Fintype.ofEquiv _ eEquiv
  have hE_card : Fintype.card E = q ^ d := by
    rw [← Fintype.card_congr eEquiv, Fintype.card_coe, hroots_card]
  have hfinrank : Module.finrank F E = d := by
    have hcard := Module.card_eq_pow_finrank (K := F) (V := E)
    rw [hE_card] at hcard
    exact Nat.pow_right_injective (by omega : 1 < q) hcard.symm
  -- `Eˣ` is cyclic! Let `ζ : E` be a generator of `Eˣ`; then `F(ζ) = E`, so `minpoly F ζ` has degree `d`!
  obtain ⟨ζu, hζu⟩ := IsCyclic.exists_generator (α := Eˣ)
  set ζ : E := (ζu : E)
  have hgen : IntermediateField.adjoin F ({ζ} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    · obtain ⟨k, hk⟩ := hζu (Units.mk0 x hx0)
      have hx_eq : x = ζ ^ k := by
        have := congr_arg (fun u : Eˣ => (u : E)) hk
        simpa [ζ] using this.symm
      rw [hx_eq]
      exact zpow_mem (IntermediateField.subset_adjoin F ({ζ} : Set E) (Set.mem_singleton ζ)) k
  have hζ_int : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have hdeg_min : (minpoly F ζ).natDegree = d := by
    rw [← IntermediateField.adjoin.finrank hζ_int, hgen, IntermediateField.finrank_top', hfinrank]
  exact ⟨minpoly F ζ, minpoly.monic hζ_int, minpoly.irreducible hζ_int, hdeg_min⟩

lemma isIrredOver_iff (he : FinFieldElems M elems) {g : Poly α} (hg : M.PolyValid g)
    (hg_mon : (M.polyToF g).Monic) :
    isIrredOver K elems g = true ↔ Irreducible (M.polyToF g) := by
  unfold isIrredOver
  have ⟨hgm_eq, hgm_mon⟩ := M.polyToF_monic hg hg_mon.ne_zero
  rw [hg_mon.leadingCoeff, inv_one, map_one, one_mul] at hgm_eq
  have hgm_v := M.polyValid_monic hg
  have hd_eq : polyDeg K (polyMonic K g) = (M.polyToF g).natDegree := by
    rw [← M.polyToF_natDegree hgm_v, hgm_eq]
  obtain ⟨hfac_ok, hfac_nd, hfac_iff⟩ := factorPolyFin_spec he (polyMonic K g) hgm_v
  have hgm_ne : M.polyToF (polyMonic K g) ≠ 0 := by rw [hgm_eq]; exact hg_mon.ne_zero
  constructor
  · intro h
    dsimp only at h
    by_cases h0 : (polyDeg K (polyMonic K g) == 0) = true
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hlen, hdeg_hd⟩ := h
      cases hfs : factorPolyFin K elems (polyMonic K g) with
      | nil => rw [hfs] at hlen; simp at hlen
      | cons u us =>
          rw [hfs] at hlen hdeg_hd
          simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen
          subst hlen
          have ⟨hu_v, hu_mon, hu_irred⟩ := hfac_ok u (by rw [hfs]; simp)
          have hu_dvd : M.polyToF u ∣ M.polyToF g := by
            rw [← hgm_eq]
            exact (hfac_iff hgm_ne (M.polyToF u) hu_irred).mpr ⟨u, by rw [hfs]; simp, Associated.refl _⟩
          have hu_deg : (M.polyToF u).natDegree = (M.polyToF g).natDegree := by
            simp only [List.headD_cons] at hdeg_hd
            rw [M.polyToF_natDegree hu_v, hdeg_hd, hd_eq]
          obtain ⟨w, hw⟩ := hu_dvd
          have hw_ne : w ≠ 0 := fun h0 => hg_mon.ne_zero (by rw [hw, h0, mul_zero])
          have hw_deg : w.natDegree = 0 := by
            have h1 := congr_arg Polynomial.natDegree hw
            rw [Polynomial.natDegree_mul hu_irred.ne_zero hw_ne, hu_deg] at h1
            omega
          have hw_lc : w.leadingCoeff = 1 := by
            have h1 := congr_arg Polynomial.leadingCoeff hw
            rw [Polynomial.leadingCoeff_mul, hg_mon.leadingCoeff, hu_mon.leadingCoeff, one_mul] at h1
            exact h1.symm
          have hw1 : w = 1 := Polynomial.eq_one_of_monic_natDegree_zero hw_lc hw_deg
          rw [hw, hw1, mul_one]; exact hu_irred
  · intro hirred
    have hd_pos : 1 ≤ (M.polyToF g).natDegree := by
      by_contra hlt
      have hd0 : (M.polyToF g).natDegree = 0 := by omega
      exact hirred.not_isUnit (by
        rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
    have h0 : (polyDeg K (polyMonic K g) == 0) = false := beq_false_of_ne (by omega)
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    obtain ⟨u, hu_mem, hu_assoc⟩ := (hfac_iff hgm_ne (M.polyToF g) hirred).mp (by rw [hgm_eq])
    have hu_eq : M.polyToF u = M.polyToF g :=
      Polynomial.eq_of_monic_of_associated (hfac_ok u hu_mem).2.1 hg_mon hu_assoc.symm
    have hall_eq : ∀ v ∈ factorPolyFin K elems (polyMonic K g), M.polyToF v = M.polyToF g := by
      intro v hv
      have ⟨_, hv_mon, hv_irred⟩ := hfac_ok v hv
      have hv_dvd : M.polyToF v ∣ M.polyToF g := by
        rw [← hgm_eq]; exact (hfac_iff hgm_ne (M.polyToF v) hv_irred).mpr ⟨v, hv, Associated.refl _⟩
      exact Polynomial.eq_of_monic_of_associated hv_mon hg_mon
        (hv_irred.associated_of_dvd hirred hv_dvd)
    cases hfs : factorPolyFin K elems (polyMonic K g) with
    | nil => rw [hfs] at hu_mem; simp at hu_mem
    | cons a as =>
        have ha_eq := hall_eq a (by rw [hfs]; simp)
        have has_nil : as = [] := by
          cases as with
          | nil => rfl
          | cons b bs =>
              exfalso
              rw [hfs, List.map_cons, List.nodup_cons] at hfac_nd
              have hb_eq := hall_eq b (by rw [hfs]; simp)
              exact hfac_nd.1 (by rw [ha_eq, ← hb_eq]; exact List.mem_map_of_mem (by simp))
        subst has_nil
        refine ⟨rfl, ?_⟩
        simp only [List.headD_cons]
        have ha_v := (hfac_ok a (by rw [hfs]; simp)).1
        rw [← M.polyToF_natDegree ha_v, ha_eq, hd_eq]

lemma findIrredOver_spec (he : FinFieldElems M elems) {d : ℕ} (hd : 1 ≤ d) :
    let m := findIrredOver K elems d
    M.PolyValid m ∧ (M.polyToF m).Monic ∧ Irreducible (M.polyToF m) ∧
      (M.polyToF m).natDegree = d := by
  obtain ⟨P, hP_mon, hP_irred, hP_deg⟩ := exists_monic_irreducible_of_natDegree_fin (F := F) d hd
  obtain ⟨hmon_ok, hmon_surj⟩ := allMonicOver_spec he d
  obtain ⟨g0, hg0_mem, hg0_eq⟩ := hmon_surj P hP_mon hP_deg
  have hg0_ok := hmon_ok g0 hg0_mem
  have hg0_true : isIrredOver K elems g0 = true :=
    (isIrredOver_iff he hg0_ok.1 hg0_ok.2.1).mpr (by rw [hg0_eq]; exact hP_irred)
  unfold findIrredOver
  cases hfind : (allMonicOver K elems d).find? (isIrredOver K elems) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hfind g0 hg0_mem
      exact this hg0_true
  | some m =>
      have hm_mem := List.mem_of_find?_eq_some hfind
      have hm_true := List.find?_some hfind
      have hm_ok := hmon_ok m hm_mem
      exact ⟨hm_ok.1, hm_ok.2.1, (isIrredOver_iff he hm_ok.1 hm_ok.2.1).mp hm_true, hm_ok.2.2⟩

lemma polyPowModFuel_spec {m : Poly α} (hm_v : M.PolyValid m) (hm_ne : M.polyToF m ≠ 0)
    (hm_pos : 0 < (M.polyToF m).natDegree) :
    ∀ (fuel : ℕ) (base : Poly α) (exp : ℕ) (acc : Poly α),
      M.PolyValid base → M.PolyValid acc →
      (M.polyToF acc = 0 ∨ (M.polyToF acc).natDegree < (M.polyToF m).natDegree) →
      exp < 2 ^ fuel →
      M.PolyValid (polyPowModFuel K m fuel base exp acc) ∧
      (M.polyToF (polyPowModFuel K m fuel base exp acc) = 0 ∨
        (M.polyToF (polyPowModFuel K m fuel base exp acc)).natDegree < (M.polyToF m).natDegree) ∧
      M.polyToF (polyPowModFuel K m fuel base exp acc) % M.polyToF m =
        (M.polyToF acc * (M.polyToF base) ^ exp) % M.polyToF m
  | 0, _, exp, _, _, _, hacc_deg, hexp => by
      have : exp = 0 := by simp at hexp; omega
      subst this; exact ⟨‹_›, hacc_deg, by simp [polyPowModFuel]⟩
  | fuel + 1, base, exp, acc, hbv, hav, hacc_deg, hexp => by
      dsimp only [polyPowModFuel]
      have hmod_mod : ∀ p : Polynomial F, (p % M.polyToF m) % M.polyToF m = p % M.polyToF m :=
        fun p => (Polynomial.mod_eq_self_iff hm_ne).mpr (Polynomial.degree_mod_lt p hm_ne)
      split_ifs with he0 hodd
      · have : exp = 0 := beq_iff_eq.mp he0
        subst this; exact ⟨hav, hacc_deg, by simp⟩
      · have ⟨hacc'_v, hacc'_eq⟩ := polyMod_eq_mod (M.polyValid_mul hav hbv) hm_v hm_ne
        have hacc'_deg : M.polyToF (polyMod K (polyMul K acc base) m) = 0 ∨
            (M.polyToF (polyMod K (polyMul K acc base) m)).natDegree < (M.polyToF m).natDegree := by
          rw [hacc'_eq]
          by_cases h0 : M.polyToF (polyMul K acc base) % M.polyToF m = 0
          · exact Or.inl h0
          · exact Or.inr (Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_mod_lt _ hm_ne))
        have ⟨hbase'_v, hbase'_eq⟩ := polyMod_eq_mod (M.polyValid_mul hbv hbv) hm_v hm_ne
        have hlt : exp / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨hv, hdeg, heq⟩ :=
          polyPowModFuel_spec hm_v hm_ne hm_pos fuel _ (exp / 2) _ hbase'_v hacc'_v hacc'_deg hlt
        refine ⟨hv, hdeg, ?_⟩
        rw [heq]
        have hacc'_mod : M.polyToF (polyMod K (polyMul K acc base) m) % M.polyToF m =
            (M.polyToF acc * M.polyToF base) % M.polyToF m := by
          rw [hacc'_eq, M.polyToF_mul hav hbv, hmod_mod]
        have hbase'_mod : M.polyToF (polyMod K (polyMul K base base) m) % M.polyToF m =
            (M.polyToF base * M.polyToF base) % M.polyToF m := by
          rw [hbase'_eq, M.polyToF_mul hbv hbv, hmod_mod]
        have hrem : exp = 2 * (exp / 2) + 1 := by
          have := beq_iff_eq.mp hodd; omega
        have hpow_mod : ∀ (a b : Polynomial F) (k : ℕ),
            a % M.polyToF m = b % M.polyToF m →
            a ^ k % M.polyToF m = b ^ k % M.polyToF m := by
          intro a b k hab
          induction k with
          | zero => simp
          | succ k ihk =>
              rw [pow_succ, pow_succ, Polynomial.mul_mod, ihk, hab, ← Polynomial.mul_mod]
        rw [Polynomial.mul_mod, hacc'_mod,
          hpow_mod _ _ (exp / 2) hbase'_mod, ← Polynomial.mul_mod]
        have hpow_eq : M.polyToF acc * M.polyToF base * (M.polyToF base * M.polyToF base) ^ (exp / 2) =
            M.polyToF acc * M.polyToF base ^ exp := by
          conv_rhs => rw [hrem, pow_add, pow_one, pow_mul, sq]
          ring
        rw [hpow_eq]
      · have ⟨hbase'_v, hbase'_eq⟩ := polyMod_eq_mod (M.polyValid_mul hbv hbv) hm_v hm_ne
        have hlt : exp / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨hv, hdeg, heq⟩ :=
          polyPowModFuel_spec hm_v hm_ne hm_pos fuel _ (exp / 2) acc hbase'_v hav hacc_deg hlt
        refine ⟨hv, hdeg, ?_⟩
        rw [heq]
        have hbase'_mod : M.polyToF (polyMod K (polyMul K base base) m) % M.polyToF m =
            (M.polyToF base * M.polyToF base) % M.polyToF m := by
          rw [hbase'_eq, M.polyToF_mul hbv hbv, hmod_mod]
        have hrem : exp = 2 * (exp / 2) := by
          have : exp % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        have hpow_mod : ∀ (a b : Polynomial F) (k : ℕ),
            a % M.polyToF m = b % M.polyToF m →
            a ^ k % M.polyToF m = b ^ k % M.polyToF m := by
          intro a b k hab
          induction k with
          | zero => simp
          | succ k ihk =>
              rw [pow_succ, pow_succ, Polynomial.mul_mod, ihk, hab, ← Polynomial.mul_mod]
        rw [Polynomial.mul_mod, hpow_mod _ _ (exp / 2) hbase'_mod, ← Polynomial.mul_mod]
        have hpow_eq : M.polyToF acc * (M.polyToF base * M.polyToF base) ^ (exp / 2) =
            M.polyToF acc * M.polyToF base ^ exp := by
          conv_rhs => rw [hrem, pow_mul, sq]
        rw [hpow_eq]

lemma polyPowMod_mk {m a : Poly α} (hm_v : M.PolyValid m) [Fact (Irreducible (M.polyToF m))]
    (hm_pos : 0 < (M.polyToF m).natDegree) (ha_v : M.PolyValid a) (e : ℕ) :
    M.PolyValid (polyPowMod K m a e) ∧
    (M.polyToF (polyPowMod K m a e) = 0 ∨
      (M.polyToF (polyPowMod K m a e)).natDegree < (M.polyToF m).natDegree) ∧
    AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyPowMod K m a e)) =
      (AdjoinRoot.mk (M.polyToF m) (M.polyToF a)) ^ e := by
  have hm_ne : M.polyToF m ≠ 0 := (Fact.out : Irreducible (M.polyToF m)).ne_zero
  have hlt : e < 2 ^ (e + 1) := by
    have : e + 1 ≤ 2 ^ (e + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    omega
  have hone_deg : M.polyToF (polyOne K) = 0 ∨
      (M.polyToF (polyOne K)).natDegree < (M.polyToF m).natDegree :=
    Or.inr (by rw [M.polyToF_one, Polynomial.natDegree_one]; exact hm_pos)
  obtain ⟨ha_mod_v, ha_mod_eq⟩ := polyMod_eq_mod ha_v hm_v hm_ne
  obtain ⟨hv, hdeg, hmod⟩ := polyPowModFuel_spec hm_v hm_ne hm_pos (e + 1) (polyMod K a m) e (polyOne K)
    ha_mod_v M.polyValid_one hone_deg hlt
  refine ⟨hv, hdeg, ?_⟩
  have hmk_mod : ∀ p : Polynomial F,
      AdjoinRoot.mk (M.polyToF m) (p % M.polyToF m) = AdjoinRoot.mk (M.polyToF m) p := by
    intro p
    have hdiv := EuclideanDomain.div_add_mod p (M.polyToF m)
    have h := congr_arg (AdjoinRoot.mk (M.polyToF m)) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at h
    exact h
  unfold polyPowMod
  rw [← hmk_mod, hmod, hmk_mod, M.polyToF_one, one_mul, map_pow, ha_mod_eq, hmk_mod]

/-- Specification of `frobGalElems K m (Fintype.card F) D (polyMod K (polyX K) m)` for an
irreducible monic polynomial `m` of degree `D ≥ 1` over a finite field `F`. -/
lemma frobGalElems_spec {m : Poly α} (hm_v : M.PolyValid m) (hm_mon : (M.polyToF m).Monic)
    (hm_irred : Irreducible (M.polyToF m)) {D : ℕ} (hD_pos : 1 ≤ D)
    (hm_deg : (M.polyToF m).natDegree = D) :
    haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
    let ML := M.extFieldModel m hm_v
    let q := Fintype.card F
    let gals := frobGalElems K m q D (polyMod K (polyX K) m)
    (∀ g ∈ gals, ML.valid g) ∧
    (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) =
      (gals.map fun g =>
        (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) - Polynomial.C (ML.toF g)).prod ∧
    (gals.map ML.toF).Nodup ∧
    gals.length = (M.polyToF m).natDegree := by
  classical
  haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
  let L := AdjoinRoot (M.polyToF m)
  let ML := M.extFieldModel m hm_v
  let ι : F →+* L := AdjoinRoot.of (M.polyToF m)
  set q := Fintype.card F
  have hL_finrank : Module.finrank F L = D := by
    rw [← hm_deg]; exact (AdjoinRoot.powerBasis hm_irred.ne_zero).finrank
  haveI : Module.Finite F L := PowerBasis.finite (AdjoinRoot.powerBasis hm_irred.ne_zero)
  haveI : Fintype L := Module.fintypeOfFintype (AdjoinRoot.powerBasis hm_irred.ne_zero).basis
  have hL_card : Fintype.card L = q ^ D := by
    rw [Module.card_eq_pow_finrank (K := F) (V := L), hL_finrank]
  have hm_pos : 0 < (M.polyToF m).natDegree := by omega
  have hfrob_aux : ∀ (k : ℕ) (cur : Poly α) (j : ℕ),
      ML.valid cur →
      ML.toF cur = (AdjoinRoot.root (M.polyToF m)) ^ (q ^ j) →
      (∀ g ∈ frobGalElems K m q k cur, ML.valid g) ∧
      (frobGalElems K m q k cur).map ML.toF =
        (List.range k).map fun i => (AdjoinRoot.root (M.polyToF m)) ^ (q ^ (j + i)) := by
    intro k
    induction k with
    | zero => intro cur j _ _; exact ⟨by intro g hg; simp [frobGalElems] at hg, by simp [frobGalElems]⟩
    | succ k ih =>
        intro cur j hcur_v hcur_eq
        obtain ⟨hpow_v, hpow_deg, hpow_mk⟩ := polyPowMod_mk hm_v hm_pos hcur_v.1 q
        have hpow_ML_v : ML.valid (polyPowMod K m cur q) := ⟨hpow_v, hpow_deg⟩
        have hpow_eq : ML.toF (polyPowMod K m cur q) =
            (AdjoinRoot.root (M.polyToF m)) ^ (q ^ (j + 1)) := by
          change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyPowMod K m cur q)) = _
          rw [hpow_mk]
          change (ML.toF cur) ^ q = _
          rw [hcur_eq, ← pow_mul, ← pow_succ]
        obtain ⟨ih_v, ih_map⟩ := ih (polyPowMod K m cur q) (j + 1) hpow_ML_v hpow_eq
        refine ⟨?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact hcur_v
          · exact ih_v g hg'
        · simp only [frobGalElems, List.map_cons, List.range_succ_eq_map, List.map_map, ih_map,
            add_zero, hcur_eq]
          congr 1
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply]; congr 2; omega
  obtain ⟨hx_mod_v, hx_mod_eq⟩ := polyMod_eq_mod M.polyValid_X hm_v hm_irred.ne_zero
  have hxmod_v : ML.valid (polyMod K (polyX K) m) := by
    refine ⟨hx_mod_v, ?_⟩
    rw [hx_mod_eq]
    by_cases h0 : M.polyToF (polyX K) % M.polyToF m = 0
    · exact Or.inl h0
    · exact Or.inr (Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_mod_lt _ hm_irred.ne_zero))
  have hxmod_eq : ML.toF (polyMod K (polyX K) m) = (AdjoinRoot.root (M.polyToF m)) ^ (q ^ 0) := by
    change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyMod K (polyX K) m)) = _
    rw [hx_mod_eq, M.polyToF_X, pow_zero, pow_one]
    have hdiv := EuclideanDomain.div_add_mod (Polynomial.X : Polynomial F) (M.polyToF m)
    have h := congr_arg (AdjoinRoot.mk (M.polyToF m)) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, AdjoinRoot.mk_X] at h
    exact h
  obtain ⟨hgal_v, hgal_map⟩ := hfrob_aux D (polyMod K (polyX K) m) 0 hxmod_v hxmod_eq
  obtain ⟨p, hchar⟩ := CharP.exists F
  haveI : CharP F p := hchar
  have hp_prime : p.Prime := by
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · exact hp
    · exfalso
      haveI : CharZero F := CharP.charP_to_charZero F
      haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
      exact not_finite F
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP L p := charP_of_injective_algebraMap ι.injective p
  obtain ⟨k₀, hq_pk⟩ := FiniteField.card F p
  have hq_eq_pk : q = p ^ (k₀ : ℕ) := hq_pk.2
  have hfrob_pow_hom : ∀ (i : ℕ) (a b : L), (a + b) ^ (q ^ i) = a ^ (q ^ i) + b ^ (q ^ i) := by
    intro i a b
    rw [hq_eq_pk, ← pow_mul, add_pow_char_pow]
  have hfrob_pow_F : ∀ (i : ℕ) (c : F), (ι c) ^ (q ^ i) = ι c := by
    intro i c
    rw [← map_pow]
    congr 1
    induction i with
    | zero => simp
    | succ i ihi => rw [pow_succ, pow_mul, ihi, FiniteField.pow_card]
  have hfrob_root : ∀ i : ℕ,
      ((M.polyToF m).map ι).eval ((AdjoinRoot.root (M.polyToF m)) ^ (q ^ i)) = 0 := by
    intro i
    let φi : L →+* L := {
      toFun := fun x => x ^ (q ^ i)
      map_one' := one_pow _
      map_mul' := fun a b => mul_pow a b _
      map_zero' := zero_pow (pow_ne_zero i (by have := Fintype.card_pos (α := F); omega))
      map_add' := hfrob_pow_hom i
    }
    have hcomm : φi.comp ι = ι := RingHom.ext (hfrob_pow_F i)
    have h1 : φi (((M.polyToF m).map ι).eval (AdjoinRoot.root (M.polyToF m))) = 0 := by
      have hroot0 : ((M.polyToF m).map ι).eval (AdjoinRoot.root (M.polyToF m)) = 0 := by
        rw [Polynomial.eval_map]; exact AdjoinRoot.eval₂_root (M.polyToF m)
      rw [hroot0, map_zero]
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hcomm] at h1
    simpa [φi, Polynomial.eval_map] using h1
  have hgal_nd : ((frobGalElems K m q D (polyMod K (polyX K) m)).map ML.toF).Nodup := by
    rw [hgal_map]
    rw [List.nodup_iff_injective_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, zero_add] at hij
    have hi : i.val < D := by simpa using i.isLt
    have hj : j.val < D := by simpa using j.isLt
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm hj hi (Ne.symm hne) (by omega)
    set r := D - (j.val - i.val)
    have hr_pos : 1 ≤ r := by omega
    have hr_lt : r < D := by omega
    have hθ_r : (AdjoinRoot.root (M.polyToF m)) ^ (q ^ r) = AdjoinRoot.root (M.polyToF m) := by
      have h1 := congr_arg (fun x : L => x ^ (q ^ (D - j.val))) hij
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h1
      have hsum1 : i.val + (D - j.val) = r := by omega
      have hsum2 : j.val + (D - j.val) = D := by omega
      rw [hsum1, hsum2, ← hL_card, FiniteField.pow_card] at h1
      exact h1
    have hall_r : ∀ x : L, x ^ (q ^ r) = x := by
      intro x
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      refine Polynomial.induction_on' P (fun a b ha hb => ?_) (fun n c => ?_)
      · rw [map_add, hfrob_pow_hom r, ha, hb]
      · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X,
          mul_pow, hfrob_pow_F r, ← pow_mul, mul_comm n, pow_mul, hθ_r]
    have hP_ne : (Polynomial.X ^ (q ^ r) - Polynomial.X : Polynomial L) ≠ 0 := by
      intro h0
      have hdeg := congr_arg Polynomial.natDegree h0
      have hq2 : 2 ≤ q := Fintype.one_lt_card
      have hqr : 1 < q ^ r := by
        calc 1 < 2 := by omega
          _ ≤ q ^ 1 := by simpa using hq2
          _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr_pos
      have hlt_x : (Polynomial.X : Polynomial L).natDegree <
          (Polynomial.X ^ (q ^ r) : Polynomial L).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqr
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_x, Polynomial.natDegree_X_pow,
        Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : (Finset.univ : Finset L) ⊆ (Polynomial.X ^ (q ^ r) - Polynomial.X : Polynomial L).roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hall_r x, sub_self]
    have hcard_le : Fintype.card L ≤ q ^ r := by
      calc Fintype.card L = (Finset.univ : Finset L).card := (Finset.card_univ).symm
        _ ≤ (Polynomial.X ^ (q ^ r) - Polynomial.X : Polynomial L).roots.toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ (Polynomial.X ^ (q ^ r) - Polynomial.X : Polynomial L).roots.card :=
            Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ (q ^ r) - Polynomial.X : Polynomial L).natDegree :=
            Polynomial.card_roots' _
        _ ≤ q ^ r := by
            refine (Polynomial.natDegree_sub_le _ _).trans ?_
            rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
            have hq2 : 2 ≤ q := Fintype.one_lt_card
            have : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
            omega
    rw [hL_card] at hcard_le
    have hstrict : q ^ r < q ^ D := Nat.pow_lt_pow_right Fintype.one_lt_card hr_lt
    omega
  have hgal_len : (frobGalElems K m q D (polyMod K (polyX K) m)).length = (M.polyToF m).natDegree := by
    have h1 := congr_arg List.length hgal_map
    simp only [List.length_map, List.length_range] at h1
    rw [h1, hm_deg]
  have hgal_split : (M.polyToF m).map ι =
      ((frobGalElems K m q D (polyMod K (polyX K) m)).map fun g =>
        Polynomial.X - Polynomial.C (ML.toF g)).prod := by
    have hprod_eq : ((frobGalElems K m q D (polyMod K (polyX K) m)).map fun g =>
        Polynomial.X - Polynomial.C (ML.toF g)).prod =
        (((frobGalElems K m q D (polyMod K (polyX K) m)).map ML.toF).map fun x =>
          Polynomial.X - Polynomial.C x).prod := by
      rw [List.map_map]; rfl
    have hprod_mon : (((frobGalElems K m q D (polyMod K (polyX K) m)).map ML.toF).map fun x =>
        Polynomial.X - Polynomial.C x).prod.Monic := by
      have : ∀ l : List L, (l.map fun x => Polynomial.X - Polynomial.C x).prod.Monic := by
        intro l; induction l with
        | nil => exact Polynomial.monic_one
        | cons a as ih => rw [List.map_cons, List.prod_cons]; exact (Polynomial.monic_X_sub_C a).mul ih
      exact this _
    have hprod_deg : (((frobGalElems K m q D (polyMod K (polyX K) m)).map ML.toF).map fun x =>
        Polynomial.X - Polynomial.C x).prod.natDegree = D := by
      have hnd_deg : ∀ l : List L, (l.map fun x => Polynomial.X - Polynomial.C x).prod.natDegree = l.length := by
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
            have hmon_as : (as.map fun x => Polynomial.X - Polynomial.C x).prod.Monic := by
              clear ih; induction as with
              | nil => exact Polynomial.monic_one
              | cons b bs ihb => rw [List.map_cons, List.prod_cons]; exact (Polynomial.monic_X_sub_C b).mul ihb
            rw [List.map_cons, List.prod_cons, List.length_cons,
              Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hmon_as.ne_zero,
              Polynomial.natDegree_X_sub_C, ih]; omega
      rw [hnd_deg, List.length_map, hgal_len, hm_deg]
    have hdvd : (((frobGalElems K m q D (polyMod K (polyX K) m)).map ML.toF).map fun x =>
        Polynomial.X - Polynomial.C x).prod ∣ (M.polyToF m).map ι := by
      have hall_dvd : ∀ l : List L, l.Nodup → (∀ x ∈ l, ((M.polyToF m).map ι).eval x = 0) →
          (l.map fun x => Polynomial.X - Polynomial.C x).prod ∣ (M.polyToF m).map ι := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons a as ih =>
            intro hnd hroots
            rw [List.nodup_cons] at hnd
            have ha_dvd : Polynomial.X - Polynomial.C a ∣ (M.polyToF m).map ι :=
              Polynomial.dvd_iff_isRoot.mpr (hroots a (by simp))
            have has_dvd : (as.map fun x => Polynomial.X - Polynomial.C x).prod ∣ (M.polyToF m).map ι :=
              ih hnd.2 (fun x hx => hroots x (by simp [hx]))
            have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
                (as.map fun x => Polynomial.X - Polynomial.C x).prod := by
              refine (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun hd => ?_
              have hev0 : (as.map fun x => Polynomial.X - Polynomial.C x).prod.eval a = 0 :=
                Polynomial.dvd_iff_isRoot.mp hd
              have hmem : ∀ bs : List L, (bs.map fun x => Polynomial.X - Polynomial.C x).prod.eval a = 0 →
                  a ∈ bs := by
                intro bs; induction bs with
                | nil => simp
                | cons b bs' ihb =>
                    simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
                      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, List.mem_cons]
                    rintro (h | h)
                    · exact Or.inl h
                    · exact Or.inr (ihb h)
              exact hnd.1 (hmem as hev0)
            rw [List.map_cons, List.prod_cons]
            exact hcop.mul_dvd ha_dvd has_dvd
      refine hall_dvd _ hgal_nd fun x hx => ?_
      rw [hgal_map] at hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      simpa using hfrob_root i
    rw [hprod_eq]
    obtain ⟨w, hw⟩ := hdvd
    have hm_map_mon : ((M.polyToF m).map ι).Monic := hm_mon.map ι
    have hw_ne : w ≠ 0 := fun h0 => hm_map_mon.ne_zero (by rw [hw, h0, mul_zero])
    have hw_deg : w.natDegree = 0 := by
      have h1 := congr_arg Polynomial.natDegree hw
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hm_deg,
        Polynomial.natDegree_mul hprod_mon.ne_zero hw_ne, hprod_deg] at h1
      omega
    have hw_lc : w.leadingCoeff = 1 := by
      have h1 := congr_arg Polynomial.leadingCoeff hw
      rw [hm_map_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hw1 : w = 1 := Polynomial.eq_one_of_monic_natDegree_zero hw_lc hw_deg
    rw [hw, hw1, mul_one]
  exact ⟨hgal_v, hgal_split, hgal_nd, hgal_len⟩

/-- Helper for `splitPolyFin_spec` with opaque `D` and `m` (prevents `whnf` unfolding `findIrredOver`). -/
private lemma splitPolyFin_roots_aux (he : FinFieldElems M elems) {f m : Poly α}
    (hf : M.PolyValid f) (hf_nz : M.polyToF f ≠ 0)
    {D : ℕ} (hD_pos : 1 ≤ D)
    (hD_dvd : ∀ g ∈ factorPolyFin K elems f, (M.polyToF g).natDegree ∣ D)
    (hm_v : M.PolyValid m) (hm_mon : (M.polyToF m).Monic) (hm_irred : Irreducible (M.polyToF m))
    (hm_deg : (M.polyToF m).natDegree = D) :
    haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
    let ML := M.extFieldModel m hm_v
    let fL := f.map (polyC K)
    let roots := (allPolysOver K elems D).filter fun r =>
      (extField K m).isZero (polyEval (extField K m) fL r)
    (∀ r ∈ roots, ML.valid r) ∧
    (roots.map ML.toF).Nodup ∧
    (∀ x : AdjoinRoot (M.polyToF m),
      x ∈ roots.map ML.toF ↔ ((M.polyToF f).map (AdjoinRoot.of _)).eval x = 0) ∧
    ((M.polyToF f).Separable →
      (M.polyToF f).map (AdjoinRoot.of (M.polyToF m)) =
        Polynomial.C ((AdjoinRoot.of _) (M.polyToF f).leadingCoeff) *
          (roots.map fun r =>
            (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
              Polynomial.C (ML.toF r)).prod) := by
  classical
  obtain ⟨hfac_ok, _, hfac_iff⟩ := factorPolyFin_spec he f hf
  haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
  let L := AdjoinRoot (M.polyToF m)
  let ML := M.extFieldModel m hm_v
  let ι : F →+* L := AdjoinRoot.of (M.polyToF m)
  have hL_finrank : Module.finrank F L = D := by
    rw [← hm_deg]
    exact (AdjoinRoot.powerBasis hm_irred.ne_zero).finrank
  haveI : Module.Finite F L := PowerBasis.finite (AdjoinRoot.powerBasis hm_irred.ne_zero)
  haveI : Fintype L := Module.fintypeOfFintype (AdjoinRoot.powerBasis hm_irred.ne_zero).basis
  set q := Fintype.card F
  have hL_card : Fintype.card L = q ^ D := by
    rw [Module.card_eq_pow_finrank (K := F) (V := L), hL_finrank]
  obtain ⟨hall_v, hall_surj, hall_nd⟩ := allPolysOver_spec he D
  have hall_ML_v : ∀ r ∈ allPolysOver K elems D, ML.valid r := by
    intro r hr
    obtain ⟨rv, _, rdeg⟩ := hall_v r hr
    exact ⟨rv, by rwa [hm_deg]⟩
  have hall_ML_nd : ((allPolysOver K elems D).map ML.toF).Nodup := by
    set L_all := allPolysOver K elems D
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi_lt : i.val < L_all.length := by simpa using i.isLt
    have hj_lt : j.val < L_all.length := by simpa using j.isLt
    have hi_mem : L_all[i.val]'hi_lt ∈ L_all := List.getElem_mem hi_lt
    have hj_mem : L_all[j.val]'hj_lt ∈ L_all := List.getElem_mem hj_lt
    have hi_deg := (hall_v _ hi_mem).2.2
    have hj_deg := (hall_v _ hj_mem).2.2
    have hij' : ML.toF (L_all[i.val]'hi_lt) = ML.toF (L_all[j.val]'hj_lt) := by
      simpa only [List.get_eq_getElem, List.getElem_map] using hij
    have heq_p : M.polyToF (L_all[i.val]'hi_lt) = M.polyToF (L_all[j.val]'hj_lt) := by
      have hsub0 : AdjoinRoot.mk (M.polyToF m)
          (M.polyToF (L_all[i.val]'hi_lt) - M.polyToF (L_all[j.val]'hj_lt)) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hij'
      have hdvd : M.polyToF m ∣
          M.polyToF (L_all[i.val]'hi_lt) - M.polyToF (L_all[j.val]'hj_lt) :=
        (AdjoinRoot.mk_eq_zero).mp hsub0
      by_contra hne
      have hsub_ne : M.polyToF (L_all[i.val]'hi_lt) - M.polyToF (L_all[j.val]'hj_lt) ≠ 0 :=
        sub_ne_zero.mpr hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      have hlt : (M.polyToF (L_all[i.val]'hi_lt) - M.polyToF (L_all[j.val]'hj_lt)).natDegree < D := by
        refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · rcases hi_deg with h0 | h
          · rw [h0, Polynomial.natDegree_zero]; exact hD_pos
          · exact h
        · rcases hj_deg with h0 | h
          · rw [h0, Polynomial.natDegree_zero]; exact hD_pos
          · exact h
      rw [hm_deg] at hle
      omega
    have hinj := List.nodup_iff_injective_get.mp hall_nd
    have hidx : (L_all.map M.polyToF).get ⟨i.val, by simp [hi_lt]⟩ =
        (L_all.map M.polyToF).get ⟨j.val, by simp [hj_lt]⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]; exact heq_p
    have := hinj hidx
    exact Fin.ext (Fin.mk.inj this)
  have hall_ML_surj : ∀ x : L, ∃ r ∈ allPolysOver K elems D, ML.toF r = x := by
    intro x
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    set R := P % M.polyToF m
    have hR_deg : R = 0 ∨ R.natDegree < D := by
      by_cases h0 : R = 0
      · exact Or.inl h0
      · right; rw [← hm_deg]
        exact Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_mod_lt P hm_irred.ne_zero)
    obtain ⟨r, hr_mem, hr_eq⟩ := hall_surj R hR_deg
    refine ⟨r, hr_mem, ?_⟩
    change AdjoinRoot.mk (M.polyToF m) (M.polyToF r) = AdjoinRoot.mk (M.polyToF m) P
    rw [hr_eq]
    have hdiv := EuclideanDomain.div_add_mod P (M.polyToF m)
    have h := congr_arg (AdjoinRoot.mk (M.polyToF m)) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at h
    exact h
  set fL := f.map (polyC K)
  have hfL_v : ML.PolyValid fL := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
    exact ⟨M.polyValid_C (hf a ha),
      Or.inr (by rw [M.polyToF_C (hf a ha), Polynomial.natDegree_C, hm_deg]; omega)⟩
  have hfL_eq : ML.polyToF fL = (M.polyToF f).map ι := by
    have haux : ∀ l : Poly α, M.PolyValid l → ML.polyToF (l.map (polyC K)) = (M.polyToF l).map ι := by
      intro l
      induction l with
      | nil => intro _; simp [CompFieldModel.polyToF]
      | cons a as iha =>
          intro hl
          have ha := hl a (by simp)
          have has := iha (fun x hx => hl x (by simp [hx]))
          simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
            Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, has]
          have hCa : ML.toF (polyC K a) = ι (M.toF a) := by
            change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K a)) = AdjoinRoot.of _ _
            rw [M.polyToF_C ha, AdjoinRoot.mk_C]
          rw [hCa]
    exact haux f hf
  set roots := (allPolysOver K elems D).filter fun r => (extField K m).isZero (polyEval (extField K m) fL r)
  have hroots_v : ∀ r ∈ roots, ML.valid r := fun r hr =>
    hall_ML_v r (List.mem_of_mem_filter hr)
  have hroots_nd : (roots.map ML.toF).Nodup :=
    hall_ML_nd.sublist (List.Sublist.map ML.toF (List.filter_sublist))
  have hroots_mem : ∀ x : L, x ∈ roots.map ML.toF ↔ ((M.polyToF f).map ι).eval x = 0 := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      rw [List.mem_filter] at hr
      have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hfL_v (hall_ML_v r hr.1)
      have h0 := (ML.isZero_iff hev_v).mp hr.2
      rwa [hev_eq, hfL_eq] at h0
    · intro hx
      obtain ⟨r, hr_mem, rfl⟩ := hall_ML_surj x
      refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr_mem, ?_⟩, rfl⟩
      have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hfL_v (hall_ML_v r hr_mem)
      rw [ML.isZero_iff hev_v, hev_eq, hfL_eq]
      exact hx
  have hroots_split : (M.polyToF f).Separable →
      (M.polyToF f).map ι = Polynomial.C (ι (M.polyToF f).leadingCoeff) *
        (roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
    intro hf_sep
    have hsplit_all : ((M.polyToF f).map ι).Splits := by
      have hXqd_eq : (Polynomial.X ^ (q ^ D) - Polynomial.X : Polynomial L) =
          ∏ x : L, (Polynomial.X - Polynomial.C x) := by
        rw [← hL_card]
        have hmon1 : (Polynomial.X ^ Fintype.card L - Polynomial.X : Polynomial L).Monic := by
          have hlt : (Polynomial.X : Polynomial L).degree <
              (Polynomial.X ^ Fintype.card L : Polynomial L).degree := by
            rw [Polynomial.degree_X, Polynomial.degree_X_pow]
            exact_mod_cast Fintype.one_lt_card (α := L)
          exact (Polynomial.monic_X_pow (Fintype.card L)).sub_of_left hlt
        have hmon2 : (∏ x : L, (Polynomial.X - Polynomial.C x)).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
        have hdeg1 : (Polynomial.X ^ Fintype.card L - Polynomial.X : Polynomial L).natDegree =
            Fintype.card L := by
          have hlt : (Polynomial.X : Polynomial L).natDegree <
              (Polynomial.X ^ Fintype.card L : Polynomial L).natDegree := by
            rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
            exact Fintype.one_lt_card (α := L)
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        have hdeg2 : (∏ x : L, (Polynomial.X - Polynomial.C x)).natDegree = Fintype.card L := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]
          simp [Polynomial.natDegree_X_sub_C]
        have hdvd : (∏ x : L, (Polynomial.X - Polynomial.C x)) ∣
            (Polynomial.X ^ Fintype.card L - Polynomial.X : Polynomial L) := by
          refine Finset.prod_dvd_of_coprime ?_ fun x _ => ?_
          · intro x _ y _ hxy
            exact (Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hd =>
              hxy (by
                have h0 := Polynomial.dvd_iff_isRoot.mp hd
                simp [Polynomial.IsRoot] at h0; exact sub_eq_zero.mp h0)
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, FiniteField.pow_card, sub_self]
        obtain ⟨w, hw⟩ := hdvd
        have hw_ne : w ≠ 0 := fun h0 => hmon1.ne_zero (by rw [hw, h0, mul_zero])
        have hw_deg : w.natDegree = 0 := by
          have h1 := congr_arg Polynomial.natDegree hw
          rw [hdeg1, Polynomial.natDegree_mul hmon2.ne_zero hw_ne, hdeg2] at h1; omega
        have hw_lc : w.leadingCoeff = 1 := by
          have h1 := congr_arg Polynomial.leadingCoeff hw
          rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at h1
          exact h1.symm
        rw [hw, Polynomial.eq_one_of_monic_natDegree_zero hw_lc hw_deg, mul_one]
      have hXqd_splits : (Polynomial.X ^ (q ^ D) - Polynomial.X : Polynomial L).Splits := by
        rw [hXqd_eq]
        exact Polynomial.Splits.prod fun x _ => Polynomial.Splits.X_sub_C x
      have hXqd_ne : (Polynomial.X ^ (q ^ D) - Polynomial.X : Polynomial L) ≠ 0 := by
        rw [hXqd_eq]
        exact Finset.prod_ne_zero_iff.mpr fun x _ => (Polynomial.monic_X_sub_C x).ne_zero
      have hu_splits : ∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF f → (u.map ι).Splits := by
        intro u hu hud
        obtain ⟨g, hg_mem, hg_assoc⟩ := (hfac_iff hf_nz u hu).mp hud
        have ⟨_, hg_mon, hg_irred⟩ := hfac_ok g hg_mem
        have hdvd_D : (M.polyToF g).natDegree ∣ D := hD_dvd g hg_mem
        haveI : Fact (Irreducible (M.polyToF g)) := ⟨hg_irred⟩
        let K_g := AdjoinRoot (M.polyToF g)
        haveI : Module.Finite F K_g := PowerBasis.finite (AdjoinRoot.powerBasis hg_irred.ne_zero)
        haveI : Fintype K_g := Module.fintypeOfFintype (AdjoinRoot.powerBasis hg_irred.ne_zero).basis
        have hKg_card : Fintype.card K_g = q ^ (M.polyToF g).natDegree := by
          rw [Module.card_eq_pow_finrank (K := F) (V := K_g),
            (AdjoinRoot.powerBasis hg_irred.ne_zero).finrank,
            AdjoinRoot.powerBasis_dim]
        have hroot_pow : (AdjoinRoot.root (M.polyToF g)) ^ (q ^ D) = AdjoinRoot.root (M.polyToF g) := by
          obtain ⟨k, hk⟩ := hdvd_D
          have h1 : (AdjoinRoot.root (M.polyToF g)) ^ (q ^ (M.polyToF g).natDegree) =
              AdjoinRoot.root (M.polyToF g) := by
            rw [← hKg_card]; exact FiniteField.pow_card _
          rw [hk, pow_mul]
          have hk_pos : 1 ≤ k := by
            by_contra hk0; have : k = 0 := by omega
            rw [this, mul_zero] at hk; omega
          clear hk hroots_mem hroots_nd hroots_v hall_ML_surj hall_ML_nd hall_ML_v
          induction k with
          | zero => omega
          | succ k' ih =>
              cases k' with
              | zero => simpa using h1
              | succ k'' => rw [pow_succ, pow_mul, ih (by omega), h1]
        have hg_dvd_Xqd : M.polyToF g ∣ Polynomial.X ^ (q ^ D) - Polynomial.X := by
          rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hroot_pow, sub_self]
        have hg_map_dvd : (M.polyToF g).map ι ∣ Polynomial.X ^ (q ^ D) - Polynomial.X := by
          simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
            Polynomial.map_dvd ι hg_dvd_Xqd
        have hg_splits : ((M.polyToF g).map ι).Splits :=
          Polynomial.Splits.of_dvd hXqd_splits hXqd_ne hg_map_dvd
        obtain ⟨w, hw⟩ := hg_assoc
        have hu_map_dvd : u.map ι ∣ (M.polyToF g).map ι :=
          Polynomial.map_dvd ι (by rw [← hw]; exact dvd_mul_right u (w : Polynomial F))
        exact Polynomial.Splits.of_dvd hg_splits (Polynomial.map_ne_zero hg_irred.ne_zero) hu_map_dvd
      have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hf_nz
      obtain ⟨w, hw⟩ := hprod_assoc
      have hwf : (UniqueFactorizationMonoid.normalizedFactors (M.polyToF f)).prod * (w : Polynomial F) =
          M.polyToF f := hw
      rw [← hwf, Polynomial.map_mul]
      refine Polynomial.Splits.mul ?_ ?_
      · rw [Polynomial.map_multiset_prod]
        refine Polynomial.Splits.multisetProd fun p hp => ?_
        rcases Multiset.mem_map.mp hp with ⟨u, hu, rfl⟩
        exact hu_splits u (UniqueFactorizationMonoid.irreducible_of_normalized_factor u hu)
          (dvd_trans (Multiset.dvd_prod hu) (UniqueFactorizationMonoid.prod_normalizedFactors hf_nz).dvd)
      · have hw_deg0 : (w : Polynomial F).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit w.isUnit
        rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg0, Polynomial.map_C]
        exact Polynomial.Splits.C _
    have hsepL : ((M.polyToF f).map ι).Separable := hf_sep.map
    have hprod_roots := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := (M.polyToF f).map ι) hsplit_all.natDegree_eq_card_roots.symm
    rw [Polynomial.leadingCoeff_map_of_injective ι.injective] at hprod_roots
    have hms_eq : ((M.polyToF f).map ι).roots = ↑(roots.map ML.toF) := by
      refine (Multiset.Nodup.ext (Polynomial.nodup_roots hsepL)
        (Multiset.coe_nodup.mpr hroots_nd)).mpr fun x => ?_
      rw [Multiset.mem_coe, hroots_mem x, Polynomial.mem_roots (Polynomial.map_ne_zero hf_nz),
        Polynomial.IsRoot]
    rw [← hprod_roots, hms_eq, Multiset.map_coe, Multiset.prod_coe, List.map_map]
    rfl
  exact ⟨hroots_v, hroots_nd, hroots_mem, hroots_split⟩

/-- Complete specification of `splitPolyFin K elems f`. -/
theorem splitPolyFin_spec (he : FinFieldElems M elems) {f : Poly α} (hf : M.PolyValid f)
    (hf_nz : M.polyToF f ≠ 0) :
    let sd := splitPolyFin K elems f
    ∃ (hm_v : M.PolyValid sd.minpoly) (hm_irred : Irreducible (M.polyToF sd.minpoly)),
      haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
      let ML := M.extFieldModel sd.minpoly hm_v
      (M.polyToF sd.minpoly).Monic ∧
      (∀ r ∈ sd.roots, ML.valid r) ∧
      (sd.roots.map ML.toF).Nodup ∧
      (∀ x : AdjoinRoot (M.polyToF sd.minpoly),
        x ∈ sd.roots.map ML.toF ↔ ((M.polyToF f).map (AdjoinRoot.of _)).eval x = 0) ∧
      ((M.polyToF f).Separable →
        (M.polyToF f).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
          Polynomial.C ((AdjoinRoot.of _) (M.polyToF f).leadingCoeff) *
            (sd.roots.map fun r =>
              (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
                Polynomial.C (ML.toF r)).prod) ∧
      (∀ g ∈ sd.galElems, ML.valid g) ∧
      (M.polyToF sd.minpoly).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
        (sd.galElems.map fun g =>
          (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
            Polynomial.C (ML.toF g)).prod ∧
      (sd.galElems.map ML.toF).Nodup ∧
      sd.galElems.length = (M.polyToF sd.minpoly).natDegree := by
  classical
  unfold splitPolyFin
  dsimp only
  set facs := factorPolyFin K elems f
  obtain ⟨hfac_ok, _, _⟩ := factorPolyFin_spec he f hf
  set D := facs.foldl (fun acc g => natLcm acc (polyDeg K g)) 1
  have hD_pos_and_dvd : 1 ≤ D ∧ ∀ g ∈ facs, (M.polyToF g).natDegree ∣ D := by
    have hfold : ∀ (l : List (Poly α)) (init : ℕ), 1 ≤ init →
        (∀ g ∈ l, M.PolyValid g ∧ 1 ≤ (M.polyToF g).natDegree) →
        let res := l.foldl (fun acc g => natLcm acc (polyDeg K g)) init
        1 ≤ res ∧ init ∣ res ∧ ∀ g ∈ l, (M.polyToF g).natDegree ∣ res := by
      intro l
      induction l with
      | nil => intro init hi _; exact ⟨hi, dvd_refl _, by intro g hg; simp at hg⟩
      | cons g gs ih =>
          intro init hi hok
          have ⟨hg_v, hg_pos⟩ := hok g (by simp)
          have hdg : polyDeg K g = (M.polyToF g).natDegree := (M.polyToF_natDegree hg_v).symm
          have hlcm_eq : natLcm init (polyDeg K g) = Nat.lcm init (M.polyToF g).natDegree := by
            unfold natLcm
            have h0 : (init == 0 || polyDeg K g == 0) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              exact ⟨by omega, by omega⟩
            rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, hdg, Nat.lcm]
          have hlcm_pos : 1 ≤ natLcm init (polyDeg K g) := by
            rw [hlcm_eq]
            exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
          obtain ⟨hpos, hdvd_init, hdvd_gs⟩ :=
            ih (natLcm init (polyDeg K g)) hlcm_pos (fun x hx => hok x (by simp [hx]))
          refine ⟨hpos, dvd_trans (by rw [hlcm_eq]; exact Nat.dvd_lcm_left _ _) hdvd_init, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact dvd_trans (by rw [hlcm_eq]; exact Nat.dvd_lcm_right _ _) hdvd_init
          · exact hdvd_gs x hx'
    have hok : ∀ g ∈ facs, M.PolyValid g ∧ 1 ≤ (M.polyToF g).natDegree := by
      intro g hg
      obtain ⟨gv, gmon, girred⟩ := hfac_ok g hg
      refine ⟨gv, ?_⟩
      by_contra hlt
      have hd0 : (M.polyToF g).natDegree = 0 := by omega
      exact girred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero gmon hd0]; exact isUnit_one)
    have h := hfold facs 1 le_rfl hok
    exact ⟨h.1, h.2.2⟩
  obtain ⟨hD_pos, hD_dvd⟩ := hD_pos_and_dvd
  obtain ⟨hm_v, hm_mon, hm_irred, hm_deg⟩ := findIrredOver_spec he hD_pos
  obtain ⟨hroots_v, hroots_nd, hroots_mem, hroots_split⟩ :=
    splitPolyFin_roots_aux he hf hf_nz hD_pos hD_dvd hm_v hm_mon hm_irred hm_deg
  obtain ⟨hgal_v, hgal_split, hgal_nd, hgal_len⟩ :=
    frobGalElems_spec hm_v hm_mon hm_irred hD_pos hm_deg
  rw [← he.length_eq] at hgal_v hgal_split hgal_nd hgal_len
  exact ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_nd, hroots_mem, hroots_split,
    hgal_v, hgal_split, hgal_nd, hgal_len⟩

end OverFinField

end FODecide.FinFields
