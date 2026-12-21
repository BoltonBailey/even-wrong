module

public import NotWrong.Tactics.Procedures.RealExpAx
public import NotWrong.Tactics.Procedures.RealExpValRing
public import NotWrong.Tactics.Procedures.RealExpCalculus
public import NotWrong.Tactics.Procedures.RealExpKhovanskiiRed

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Transcendence Degree, Valuation Rank, and Boundedness for Khovanskii Points

This module proves four foundational results toward `IsPolySysEC mwFullAxioms`:
1. **`khovanskii_trdeg_le`**: For any `M ↪[ringUnaryLang] N` models of `mwAxioms` and any
   Khovanskii point `b* ∈ N^n` over `M` (`Q(b*, e^{b*}) = 0`, `det J_Q(b*) ≠ 0`), every
   `M`-algebraically independent subset of `{b*_0, …, b*_{n-1}, e^{b*_0}, …, e^{b*_{n-1}}}`
   has cardinality at most `n`.
2. **`val_indep_implies_alg_indep`** (Abhyankar's valuation rank bound): Any tuple
   `u : Fin m → N` of nonzero elements whose monomials `∏ (u i)^{a i}` (`a ≠ 0`) never lie
   in the unit group `V^×` of `V = convexHullSubring hM hN ι` is algebraically independent
   over `M`.
3. **`unbounded_val_indep`**: If `v : Fin r → N` (`r ≥ 1`) are `ℚ`-linearly independent modulo
   `V`, then there exists `w ∈ span_ℚ(v) \ V` such that `w, e^{v_0}, …, e^{v_{r-1}}` are
   valuation-independent over `V^×` (hence `M`-algebraically independent of cardinality `r + 1`).
   In particular, a Khovanskii point of dimension `k ≥ 1` cannot have all `k` coordinates
   `ℚ`-linearly independent modulo `V` (so every 1D Khovanskii point is bounded in `V`).
4. **`polySysEC_archimedean_of_bounded`**: If `M` is Archimedean and `P` over `M` has a
   solution `b ∈ V^n` in `N`, then `P` has a solution `c ∈ M^n`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

/-! ## Section 1: Multivariate Chain Rule for `FieldDeriv` -/

section MvChainRule

variable {F : Type*} [Field F] {C : Subfield F}

lemma FieldDeriv.map_mvPoly (D : FieldDeriv C) {m : ℕ} (v : Fin m → F)
    (P : MvPolynomial (Fin m) C) :
    D (aeval v P) = ∑ j : Fin m, aeval v (pderiv j P) * D (v j) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [aeval_C, pderiv_C]
      change D c.1 = ∑ j : Fin m, (0 : F) * D (v j)
      simp only [zero_mul, Finset.sum_const_zero]
      exact D.map_const c.2
  | add p q ihp ihq =>
      rw [_root_.map_add, D.map_add, ihp, ihq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_add, _root_.map_add, add_mul]
  | mul_X p i ihp =>
      rw [_root_.map_mul, aeval_X, D.map_mul, ihp]
      have hsum : ∑ j : Fin m, aeval v (pderiv j (p * X i)) * D (v j) =
          (∑ j : Fin m, aeval v p * aeval v (pderiv j (X i : MvPolynomial (Fin m) C)) * D (v j)) +
          (∑ j : Fin m, aeval v (pderiv j p) * v i * D (v j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, aeval_X]
        ring
      rw [hsum]
      have h1 : ∑ j : Fin m, aeval v p * aeval v (pderiv j (X i : MvPolynomial (Fin m) C)) * D (v j) =
          aeval v p * D (v i) := by
        rw [Finset.sum_eq_single i]
        · rw [pderiv_X_self, _root_.map_one, mul_one]
        · intro j _ hji; rw [pderiv_X_of_ne (Ne.symm hji), _root_.map_zero, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2 : ∑ j : Fin m, aeval v (pderiv j p) * v i * D (v j) =
          v i * ∑ j : Fin m, aeval v (pderiv j p) * D (v j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]

lemma FieldDeriv.map_expPoly (D : FieldDeriv C) {n : ℕ} (x y : Fin n → F)
    (hdiff : ∀ j : Fin n, D (y j) = y j * D (x j))
    (P : MvPolynomial (Fin (n + n)) C) :
    let v : Fin (n + n) → F := fun k =>
      if h : k.1 < n then x ⟨k.1, h⟩ else y ⟨k.1 - n, by omega⟩
    D (aeval v P) = ∑ j : Fin n, aeval v (expPDerivRing n j P) * D (x j) := by
  intro v
  rw [D.map_mvPoly v P]
  have hsplit : ∑ k : Fin (n + n), aeval v (pderiv k P) * D (v k) =
      (∑ j : Fin n, aeval v (pderiv (Fin.castAdd n j) P) * D (v (Fin.castAdd n j))) +
      (∑ j : Fin n, aeval v (pderiv (Fin.natAdd n j) P) * D (v (Fin.natAdd n j))) := by
    exact Fin.sum_univ_add (fun k => aeval v (pderiv k P) * D (v k))
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv1 : v (Fin.castAdd n j) = x j := by simp [v, j.2]
  have hv2 : v (Fin.natAdd n j) = y j := by
    simp only [v, Fin.val_natAdd, show ¬ (n + j.1 < n) by omega, dite_false]
    have hsub : n + j.1 - n = j.1 := by omega
    congr 1; exact Fin.ext hsub
  have haddNat : j.addNat n = Fin.natAdd n j := by ext; simp [Nat.add_comm]
  rw [expPDerivRing, _root_.map_add, _root_.map_mul, aeval_X, hv1, hv2, hdiff j]
  ring

end MvChainRule

/-! ## Section 2: Transcendence Degree Bound for Khovanskii Points -/

section KhovanskiiTrdeg

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- **Transcendence degree bound for Khovanskii points**:
If `b* ∈ N^n` is a Khovanskii point over `M` (`Q(b*, e^{b*}) = 0`, `det J_Q(b*) ≠ 0`), then
no `M`-algebraically independent subset of `{b*_0, …, b*_{n-1}, e^{b*_0}, …, e^{b*_{n-1}}}`
has cardinality `> n`. -/
theorem khovanskii_trdeg_le (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {n : ℕ} (bstar : Fin n → N)
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    let C : Subfield N := (embRingHom hM hN ι).fieldRange
    ∀ s : Finset (Fin n ⊕ Fin n),
      AlgebraicIndependent C (fun p : s => Sum.elim bstar (mExp (M := N) ∘ bstar) p.1) →
      s.card ≤ n := by
  classical
  letI : Field M := mwField hM
  letI : Field N := mwField hN
  letI : LinearOrder N := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  haveI : CharZero N := inferInstance
  intro hQ0 hJdet C s hs_ind
  let emb : M →+* N := embRingHom hM hN ι
  let xy : Fin n ⊕ Fin n → N := Sum.elim bstar (mExp (M := N) ∘ bstar)
  by_contra hgt
  push Not at hgt
  -- Extend `s` to a maximal `C`-algebraically independent subset `s_max` of `Fin n ⊕ Fin n`
  let validS : Finset (Finset (Fin n ⊕ Fin n)) :=
    Finset.univ.filter fun u => AlgebraicIndependent C (fun p : u => xy p.1)
  have hs_mem : s ∈ validS := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ind⟩
  obtain ⟨s_max, hsmax_mem, hsmax_max⟩ := validS.exists_max_image Finset.card ⟨s, hs_mem⟩
  have hsmax_ind : AlgebraicIndependent C (fun p : s_max => xy p.1) :=
    (Finset.mem_filter.mp hsmax_mem).2
  have ht_gt : n < s_max.card := lt_of_lt_of_le hgt (hsmax_max s hs_mem)
  set t := s_max.card
  let e_s : Fin t ≃ s_max := (Fintype.equivFinOfCardEq (Fintype.card_coe s_max)).symm
  let z : Fin t → N := fun k => xy (e_s k).1
  have hz_ind : AlgebraicIndependent C z :=
    hsmax_ind.comp e_s e_s.injective
  let gensF : Finset N := Finset.univ.image xy
  let E_max : Subfield N := Subfield.closure ((C : Set N) ∪ Set.range z)
  let F : Subfield N := Subfield.closure ((C : Set N) ∪ (gensF : Set N))
  haveI : CharZero C := subfield_charZero C
  haveI : CharZero F := subfield_charZero F
  haveI : CharZero E_max := subfield_charZero E_max
  have hCE : C ≤ E_max := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hEF : E_max ≤ F := by
    rw [Subfield.closure_le]
    rintro a (haC | ⟨k, rfl⟩)
    · exact Subfield.subset_closure (Or.inl haC)
    · exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem xy (Finset.mem_univ _))))
  have hCF : C ≤ F := le_trans hCE hEF
  have hxF : ∀ j : Fin n, bstar j ∈ F := fun j =>
    Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨Sum.inl j, Finset.mem_univ _, rfl⟩)))
  have hyF : ∀ j : Fin n, mExp (bstar j) ∈ F := fun j =>
    Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨Sum.inr j, Finset.mem_univ _, rfl⟩)))
  have hz_mem_F : ∀ k : Fin t, z k ∈ F := fun k =>
    hEF (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))
  -- Every generator in `gensF` is algebraic over `E_max`
  have hgens_alg : ∀ α ∈ gensF, IsAlgebraic E_max α := by
    intro α hα
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    by_cases hp : p ∈ s_max
    · exact isAlgebraic_algebraMap (⟨xy p, Subfield.subset_closure
        (Or.inr ⟨e_s.symm ⟨p, hp⟩, by simp [z]⟩)⟩ : E_max)
    · have hnot : ¬ AlgebraicIndependent C (Option.elim' (xy p) (fun q : s_max => xy q.1)) := by
        intro hind
        let s' := insert p s_max
        have hs'_ind : AlgebraicIndependent C (fun q : s' => xy q.1) := by
          let eqv : s' ≃ Option s_max :=
            { toFun := fun ⟨q, hq⟩ => if h : q = p then none else some ⟨q, by
                rcases Finset.mem_insert.mp hq with rfl | hm
                · exact absurd rfl h
                · exact hm⟩
              invFun := Option.elim' ⟨p, Finset.mem_insert_self p s_max⟩
                (fun q => ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
              left_inv := fun ⟨q, hq⟩ => by
                dsimp only; split_ifs with h
                · subst h; rfl
                · rfl
              right_inv := fun o => by
                cases o with
                | none => simp
                | some q =>
                    have hne : q.1 ≠ p := fun h => hp (h ▸ q.2)
                    simp [hne] }
          have hcomp : (fun q : s' => xy q.1) = (Option.elim' (xy p) (fun q : s_max => xy q.1)) ∘ eqv := by
            funext ⟨q, hq⟩
            change xy q = Option.elim' (xy p) (fun q : s_max => xy q.1)
              (if h : q = p then none else some ⟨q, _⟩)
            by_cases h : q = p
            · subst h; simp
            · simp only [dif_neg h, Option.elim'_some]
          rw [hcomp]
          exact hind.comp eqv eqv.injective
        have hs'_mem : s' ∈ validS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_ind⟩
        have hle := hsmax_max s' hs'_mem
        rw [Finset.card_insert_of_notMem hp] at hle
        omega
      have halg := isAlgebraic_of_not_algebraicIndependent_option C (fun q : s_max => xy q.1)
        hsmax_ind (xy p) hnot
      have hsub_eq : Subfield.closure ((C : Set N) ∪ Set.range (fun q : s_max => xy q.1)) = E_max := by
        congr 1; congr 1; ext a
        simp only [Set.mem_range, z]
        exact ⟨fun ⟨q, hq⟩ => ⟨e_s.symm q, by simpa using hq⟩, fun ⟨k, hk⟩ => ⟨e_s k, hk⟩⟩
      rwa [hsub_eq] at halg
  -- Build `t` coordinate derivations `d_coord k : FieldDeriv (C.comap F.subtype)` on `F`
  have hex_coord : ∀ k : Fin t, ∃ d : FieldDeriv (C.comap F.subtype),
      ∀ j : Fin t, (d ⟨z j, hz_mem_F j⟩).1 = if j = k then 1 else 0 := by
    intro k
    let K_k : Subfield N :=
      Subfield.closure ((C : Set N) ∪ (z '' { j : Fin t | j ≠ k }))
    haveI : CharZero K_k := subfield_charZero K_k
    have hCK : C ≤ K_k := fun a ha => Subfield.subset_closure (Or.inl ha)
    have htr : ¬ IsAlgebraic K_k (z k) :=
      not_isAlgebraic_of_algebraicIndependent C z hz_ind k
    let E_k : Subfield N := Subfield.closure ((K_k : Set N) ∪ {z k})
    have hEk_eq : E_k = E_max := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        rintro a (haK | haz)
        · exact (Subfield.closure_le.mpr (by
            rintro b (hbC | ⟨j, _, rfl⟩)
            · exact hCE hbC
            · exact Subfield.subset_closure (Or.inr ⟨j, rfl⟩))) haK
        · rw [Set.mem_singleton_iff] at haz; rw [haz]
          exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
      · rw [Subfield.closure_le]
        rintro a (haC | ⟨j, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (hCK haC))
        · by_cases hjk : j = k
          · subst hjk; exact Subfield.subset_closure (Or.inr rfl)
          · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨j, hjk, rfl⟩)))
    obtain ⟨e, d_Ek_raw, heX, _, hd_zk⟩ := ratFuncEquivOfTranscendental K_k (z k) htr
    let d_Ek : FieldDeriv (C.comap E_k.subtype) :=
      { toFun := d_Ek_raw.toFun
        map_add' := d_Ek_raw.map_add'
        map_mul' := d_Ek_raw.map_mul'
        map_const' := fun a ha => d_Ek_raw.map_const' a (hCK ha) }
    let d_Emax : FieldDeriv (C.comap E_max.subtype) := congrSubfield hEk_eq d_Ek
    have hF_eq : Subfield.closure ((E_max : Set N) ∪ (gensF : Set N)) = F := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        rintro a (haE | hag)
        · exact hEF haE
        · exact Subfield.subset_closure (Or.inr hag)
      · rw [Subfield.closure_le]
        rintro a (haC | hag)
        · exact Subfield.subset_closure (Or.inl (hCE haC))
        · exact Subfield.subset_closure (Or.inr hag)
    obtain ⟨d_ext, hd_ext⟩ := exists_extend_finset C gensF E_max hCE hgens_alg d_Emax
    let d_F : FieldDeriv (C.comap F.subtype) := congrSubfield hF_eq d_ext
    refine ⟨d_F, fun j => ?_⟩
    have hj_Emax : z j ∈ E_max := Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
    have hj_F' : z j ∈ Subfield.closure ((E_max : Set N) ∪ (gensF : Set N)) := hF_eq.symm ▸ hz_mem_F j
    have hval1 : (d_F ⟨z j, hz_mem_F j⟩).1 = (d_Emax ⟨z j, hj_Emax⟩).1 := by
      have h1 : (d_F ⟨z j, hz_mem_F j⟩).1 = (d_ext ⟨z j, hj_F'⟩).1 :=
        congrSubfield_apply hF_eq d_ext ⟨z j, hj_F'⟩
      have h2 := hd_ext ⟨z j, hj_Emax⟩
      exact h1.trans h2
    have hj_Ek : z j ∈ E_k := hEk_eq.symm ▸ hj_Emax
    have hval2 : (d_Emax ⟨z j, hj_Emax⟩).1 = (d_Ek ⟨z j, hj_Ek⟩).1 :=
      congrSubfield_apply hEk_eq d_Ek ⟨z j, hj_Ek⟩
    rw [hval1, hval2]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      exact hd_zk
    · rw [if_neg hjk]
      have hj_K : z j ∈ K_k := Subfield.subset_closure (Or.inr ⟨j, hjk, rfl⟩)
      have h0 : d_Ek_raw ⟨z j, hj_Ek⟩ = 0 := d_Ek_raw.map_const hj_K
      exact congr_arg Subtype.val h0
  choose d_coord hd_coord_z using hex_coord
  -- Consider the `F`-linear map `Φ : (Fin t → F) →ₗ[F] (Fin n → F)` sending `c` to
  -- `j ↦ ∑ k, c k * (d_coord k (y_j) - y_j * d_coord k (x_j))`. Since `t > n`, `ker Φ ≠ ⊥`!
  let xF : Fin n → F := fun j => ⟨bstar j, hxF j⟩
  let yF : Fin n → F := fun j => ⟨mExp (bstar j), hyF j⟩
  let Φ : (Fin t → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun c j => ∑ k : Fin t, c k * (d_coord k (yF j) - yF j * d_coord k (xF j))
      map_add' := fun c₁ c₂ => by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank F (Fin t → F) ≤ Module.finrank F (Fin n → F) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hc_ker
  -- Build `D : FieldDeriv (C.comap F.subtype)` as `∑ k, c k • d_coord k`
  let D : FieldDeriv (C.comap F.subtype) :=
    { toFun := fun a => ∑ k : Fin t, c k * d_coord k a
      map_add' := fun a b => by
        simp only [FieldDeriv.map_add, mul_add, Finset.sum_add_distrib]
      map_mul' := fun a b => by
        simp only [FieldDeriv.map_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      map_const' := fun a ha => by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [(d_coord k).map_const ha, mul_zero] }
  have hD_diff : ∀ j : Fin n, D (yF j) = yF j * D (xF j) := by
    intro j
    have h0 := congr_fun hc_ker j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have hsub : D (yF j) - yF j * D (xF j) = 0 := by
      change (∑ k : Fin t, c k * d_coord k (yF j)) - yF j * (∑ k : Fin t, c k * d_coord k (xF j)) = 0
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← h0]
      refine Finset.sum_congr rfl fun k _ => by ring
    exact sub_eq_zero.mp hsub
  -- Lift `Q i` to `MvPolynomial (Fin (n + n)) (C.comap F.subtype)`
  let toCF : M →+* (C.comap F.subtype) :=
    { toFun := fun a => ⟨⟨emb a, hCF ⟨a, rfl⟩⟩, ⟨a, rfl⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one emb))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul emb a b))
      map_zero' := Subtype.ext (Subtype.ext (map_zero emb))
      map_add' := fun a b => Subtype.ext (Subtype.ext (map_add emb a b)) }
  let vF : Fin (n + n) → F := fun k =>
    if h : k.1 < n then xF ⟨k.1, h⟩ else yF ⟨k.1 - n, by omega⟩
  have hcoe_vF : ∀ k : Fin (n + n), (vF k).1 = expLiftRing (mExp (M := N)) n bstar k := by
    intro k; simp only [vF, expLiftRing]; split_ifs <;> rfl
  have hcoe_aeval : ∀ P : MvPolynomial (Fin (n + n)) M,
      (aeval vF (MvPolynomial.map toCF P)).1 =
        aeval (expLiftRing (mExp (M := N)) n bstar) (MvPolynomial.map emb P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_map]
    change F.subtype (eval₂ ((algebraMap (C.comap F.subtype) F).comp toCF) vF P) =
      eval₂ ((algebraMap N N).comp emb) (expLiftRing (mExp (M := N)) n bstar) P
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · funext k; exact hcoe_vF k
  -- Apply `D` to `Q i (b*, e^{b*}) = 0`: get `J_Q(b*) *ᵥ (fun j => (D (xF j)).1) = 0`
  have hJDx : (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map emb (Q i)) bstar) *ᵥ (fun j => (D (xF j)).1) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, expSysJacRing]
    have hQi0 : aeval vF (MvPolynomial.map toCF (Q i)) = 0 :=
      Subtype.ext (by rw [hcoe_aeval (Q i), hQ0 i]; rfl)
    have hD0 : D (aeval vF (MvPolynomial.map toCF (Q i))) = 0 := by
      rw [hQi0, D.map_zero]
    rw [D.map_expPoly xF yF hD_diff (MvPolynomial.map toCF (Q i))] at hD0
    have hval := congr_arg Subtype.val hD0
    change F.subtype (∑ j : Fin n, aeval vF (expPDerivRing n j (MvPolynomial.map toCF (Q i))) * D (xF j)) = 0 at hval
    rw [map_sum] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    change aeval (expLiftRing (mExp (M := N)) n bstar) (expPDerivRing n j (MvPolynomial.map emb (Q i))) * (D (xF j)).1 =
      (aeval vF (expPDerivRing n j (MvPolynomial.map toCF (Q i)))).1 * (D (xF j)).1
    congr 1
    rw [← map_expPDerivRing toCF n j (Q i), hcoe_aeval, map_expPDerivRing emb n j (Q i)]
  -- Since `det J_Q(b*) ≠ 0`, `D (xF j) = 0` for all `j`!
  have hDx0 : ∀ j : Fin n, D (xF j) = 0 := by
    let J := expSysJacRing (mExp (M := N)) n (fun i => MvPolynomial.map emb (Q i)) bstar
    have hvec0 : (fun j : Fin n => (D (xF j)).1) = 0 := by
      have h1 := congr_arg (J⁻¹ *ᵥ ·) hJDx
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    intro j
    exact Subtype.ext (congr_fun hvec0 j)
  have hDy0 : ∀ j : Fin n, D (yF j) = 0 := fun j => by
    rw [hD_diff j, hDx0 j, mul_zero]
  -- Hence `D (z k) = 0` for all `k : Fin t`, so `c k = 0` for all `k`, contradicting `c ≠ 0`!
  apply hc_ne
  funext k
  have hDzk : D ⟨z k, hz_mem_F k⟩ = c k := by
    change ∑ l : Fin t, c l * d_coord l ⟨z k, hz_mem_F k⟩ = c k
    rw [Finset.sum_eq_single k]
    · have h1 : d_coord k ⟨z k, hz_mem_F k⟩ = 1 := Subtype.ext (by rw [hd_coord_z k k, if_pos rfl]; rfl)
      rw [h1, mul_one]
    · intro l _ hlk
      have h0 : d_coord l ⟨z k, hz_mem_F k⟩ = 0 :=
        Subtype.ext (by rw [hd_coord_z l k, if_neg (Ne.symm hlk)]; rfl)
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [← hDzk]
  cases hp : (e_s k).1 with
  | inl j =>
      have heq : (⟨z k, hz_mem_F k⟩ : F) = xF j := Subtype.ext (by simp [z, xy, hp, xF])
      rw [heq]; exact hDx0 j
  | inr j =>
      have heq : (⟨z k, hz_mem_F k⟩ : F) = yF j := Subtype.ext (by simp [z, xy, hp, yF])
      rw [heq]; exact hDy0 j

end KhovanskiiTrdeg

/-! ## Section 3: Abhyankar Valuation Rank Bound & Unboundedness Obstruction -/

section ValRank

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Helper: `z ∈ V` and `z⁻¹ ∉ V` implies `z ∈ infinitesimalIdeal` (for `z ≠ 0`). -/
lemma mem_infinitesimal_of_inv_not_mem_convexHull (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwField hN
    ∀ {z : N} (hzV : z ∈ convexHullSubring hM hN ι),
      z⁻¹ ∉ convexHullSubring hM hN ι →
      (⟨z, hzV⟩ : convexHullSubring hM hN ι) ∈ infinitesimalIdeal hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro z hzV hinv c hc_pos
  change |z| < ι c
  by_contra hge
  push Not at hge
  apply hinv
  refine ⟨c⁻¹, ?_⟩
  rw [abs_inv]
  have hιc_pos : (0 : N) < ι c := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc_pos
  have hinv_eq : ι c⁻¹ = (ι c)⁻¹ := by
    have hmul : ι c * ι c⁻¹ = 1 := by
      rw [← emb_mul hM hN ι, mul_inv_cancel₀ (ne_of_gt hc_pos), emb_one hM hN ι]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hinv_eq]
  exact (inv_le_inv₀ (lt_of_lt_of_le hιc_pos hge) hιc_pos).mpr hge

/-- **Abhyankar's valuation rank bound**: If `u : Fin m → N` are nonzero elements such that
no nontrivial Laurent monomial `∏ (u i)^{a i}` (`a : Fin m → ℤ`, `a ≠ 0`) lies in the unit
group `V^×` of `V = convexHullSubring hM hN ι`, then `u` is algebraically independent over `M`. -/
theorem val_indep_implies_alg_indep (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {m : ℕ} (u : Fin m → N) :
    letI := mwField hM; letI := mwField hN
    (∀ i, u i ≠ 0) →
    (∀ a : Fin m → ℤ,
      (∏ i : Fin m, (u i) ^ (a i)) ∈ convexHullSubring hM hN ι →
      (∏ i : Fin m, (u i) ^ (a i))⁻¹ ∈ convexHullSubring hM hN ι →
      a = 0) →
    AlgebraicIndependent (embRingHom hM hN ι).fieldRange u := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hu_ne hval_ind
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  let V := convexHullSubring hM hN ι
  let mId := infinitesimalIdeal hM hN ι
  rw [algebraicIndependent_iff]
  intro P hP0
  by_contra hPne
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
  let term : (Fin m →₀ ℕ) → N := fun α => (P.coeff α).1 * ∏ i : Fin m, (u i) ^ (α i)
  have hsum0 : ∑ α ∈ P.support, term α = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP0
    rw [← hP0]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [term]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ α.support)]
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := P.support.exists_max_image (fun α => |term α|) hsupp_ne
  have hc₀_ne : (P.coeff α₀).1 ≠ 0 := fun h =>
    MvPolynomial.mem_support_iff.mp hα₀_mem (Subtype.ext h)
  have hT₀_ne : term α₀ ≠ 0 :=
    mul_ne_zero hc₀_ne (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu_ne i))
  have hT₀_abs_pos : (0 : N) < |term α₀| := abs_pos.mpr hT₀_ne
  -- Divide `hsum0` by `term α₀`: `1 + ∑_{α ≠ α₀} term α / term α₀ = 0`
  have hdiv0 : 1 + ∑ α ∈ P.support.erase α₀, term α / term α₀ = 0 := by
    have h1 := congr_arg (· / term α₀) hsum0
    rw [zero_div, Finset.sum_div, ← Finset.add_sum_erase _ _ hα₀_mem, div_self hT₀_ne] at h1
    exact h1
  -- Show each `term α / term α₀` (`α ≠ α₀`) is in `mId`!
  have hratio_mem : ∀ α ∈ P.support.erase α₀,
      ∃ hV : term α / term α₀ ∈ V, (⟨term α / term α₀, hV⟩ : V) ∈ mId := by
    intro α hα
    have hα_ne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
    have hα_supp : α ∈ P.support := (Finset.mem_erase.mp hα).2
    have hratio_le : |term α / term α₀| ≤ 1 := by
      rw [abs_div, div_le_one hT₀_abs_pos]
      exact hα₀_max α hα_supp
    have hratio_V : term α / term α₀ ∈ V := ⟨1, by rwa [emb_one hM hN ι]⟩
    refine ⟨hratio_V, ?_⟩
    -- Write `term α / term α₀ = c_ratio * ∏ (u i)^(α i - α₀ i)` with `c_ratio ∈ C \ {0}`
    obtain ⟨mα, hmα⟩ := (P.coeff α).2
    obtain ⟨m₀, hm₀⟩ := (P.coeff α₀).2
    have hm₀_ne : m₀ ≠ 0 := by
      intro h0; subst h0; rw [map_zero] at hm₀; exact hc₀_ne hm₀.symm
    have hmα_ne : mα ≠ 0 := by
      intro h0; subst h0; rw [map_zero] at hmα
      exact MvPolynomial.mem_support_iff.mp hα_supp (Subtype.ext hmα.symm)
    let a : Fin m → ℤ := fun i => (α i : ℤ) - (α₀ i : ℤ)
    have ha_ne : a ≠ 0 := by
      intro ha0; apply hα_ne; ext i
      have hi := congr_fun ha0 i
      simp only [a, Pi.zero_apply] at hi; omega
    let mon : N := ∏ i : Fin m, (u i) ^ (a i)
    have hfac : term α / term α₀ = ι (mα / m₀) * mon := by
      have hdiv_emb : (P.coeff α).1 / (P.coeff α₀).1 = ι (mα / m₀) := by
        rw [← hmα, ← hm₀]
        change embRingHom hM hN ι mα / embRingHom hM hN ι m₀ = embRingHom hM hN ι (mα / m₀)
        rw [map_div₀]
      have hmon_eq : (∏ i : Fin m, (u i) ^ (α i)) / (∏ i : Fin m, (u i) ^ (α₀ i)) = mon := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hu_ne i)]
      calc term α / term α₀
          = ((P.coeff α).1 / (P.coeff α₀).1) * ((∏ i : Fin m, (u i) ^ (α i)) / (∏ i : Fin m, (u i) ^ (α₀ i))) := by
              dsimp only [term]; ring
        _ = ι (mα / m₀) * mon := by rw [hdiv_emb, hmon_eq]
    have hmon_eq2 : mon = ι (m₀ / mα) * (term α / term α₀) := by
      rw [hfac, ← mul_assoc, ← emb_mul hM hN ι]
      have h1 : m₀ / mα * (mα / m₀) = 1 := by field_simp [hm₀_ne, hmα_ne]
      rw [h1, emb_one hM hN ι, one_mul]
    have hmon_V : mon ∈ V := by
      rw [hmon_eq2]
      exact V.mul_mem (emb_mem_convexHull hM hN ι (m₀ / mα)) hratio_V
    have hmon_inv_notV : mon⁻¹ ∉ V := fun hinv => ha_ne (hval_ind a hmon_V hinv)
    have hmon_mId : (⟨mon, hmon_V⟩ : V) ∈ mId :=
      mem_infinitesimal_of_inv_not_mem_convexHull hM hN ι hmon_V hmon_inv_notV
    have hmul_mId : (⟨ι (mα / m₀), emb_mem_convexHull hM hN ι (mα / m₀)⟩ : V) * ⟨mon, hmon_V⟩ ∈ mId :=
      mId.mul_mem_left _ hmon_mId
    convert hmul_mId using 1
    exact Subtype.ext hfac
  -- Sum over `α ∈ P.support.erase α₀`: `-1 ∈ mId`, contradiction!
  have hsum_V : (∑ α ∈ P.support.erase α₀, term α / term α₀) ∈ V := by
    have : (∑ α ∈ P.support.erase α₀, term α / term α₀) = (-1 : N) := eq_neg_of_add_eq_zero_right hdiv0
    rw [this]; exact V.neg_mem V.one_mem
  have hsum_mId : (⟨∑ α ∈ P.support.erase α₀, term α / term α₀, hsum_V⟩ : V) ∈ mId := by
    have hsum_eq : (⟨∑ α ∈ P.support.erase α₀, term α / term α₀, hsum_V⟩ : V) =
        ∑ α ∈ (P.support.erase α₀).attach, ⟨term α.1 / term α₀, (hratio_mem α.1 α.2).1⟩ := by
      apply Subtype.ext
      change ∑ α ∈ P.support.erase α₀, term α / term α₀ =
        (V.subtype (∑ α ∈ (P.support.erase α₀).attach, ⟨term α.1 / term α₀, (hratio_mem α.1 α.2).1⟩))
      rw [map_sum]
      exact (Finset.sum_attach (P.support.erase α₀) (fun α => term α / term α₀)).symm
    rw [hsum_eq]
    exact mId.sum_mem fun α _ => (hratio_mem α.1 α.2).2
  have hneg1_mId : (-1 : V) ∈ mId := by
    convert hsum_mId using 1
    exact Subtype.ext (eq_neg_of_add_eq_zero_right hdiv0).symm
  have h1_mId : (1 : V) ∈ mId := by
    have := mId.neg_mem hneg1_mId; simpa using this
  have hlt := h1_mId (1 : M) zero_lt_one
  change |(1 : N)| < ι 1 at hlt
  rw [abs_one, emb_one hM hN ι] at hlt
  exact lt_irrefl 1 hlt

/-- In any `M ⊨ mwAxioms`, `mExp x ≥ (x / (k + 1)) ^ (k + 1)` for `x ≥ 0` and `k : ℕ`. -/
lemma mw_exp_ge_pow (hM : ModelsMW M) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∀ {x : M} (_hx : 0 ≤ x) (k : ℕ), (x / ((k + 1 : ℕ) : M)) ^ (k + 1) ≤ mExp x := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro x hx k
  have hk_pos : (0 : M) < ((k + 1 : ℕ) : M) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hge1 : x / ((k + 1 : ℕ) : M) ≤ mExp (x / ((k + 1 : ℕ) : M)) := by
    have := mw_exp_ge hM (x / ((k + 1 : ℕ) : M)); linarith
  have hnn : 0 ≤ x / ((k + 1 : ℕ) : M) := div_nonneg hx (le_of_lt hk_pos)
  have hpow : (x / ((k + 1 : ℕ) : M)) ^ (k + 1) ≤ (mExp (x / ((k + 1 : ℕ) : M))) ^ (k + 1) :=
    pow_le_pow_left₀ hnn hge1 (k + 1)
  have hexp_pow : ∀ (m : ℕ) (t : M), (mExp t) ^ m = mExp ((m : M) * t) := by
    intro m t
    induction m with
    | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact (m_exp_zero hM).symm
    | succ m ih =>
        rw [pow_succ, ih]
        have ha := m_exp_add hM ((m : M) * t) t
        change mExp ((m : M) * t + t) = mExp ((m : M) * t) * mExp t at ha
        rw [← ha]; congr 1; push_cast; ring
  rw [hexp_pow (k + 1) (x / ((k + 1 : ℕ) : M)), mul_div_cancel₀ _ (ne_of_gt hk_pos)] at hpow
  exact hpow

/-- For `y ∈ N \ V` (`y` infinite over `M`) and any `k : ℕ`, `|y|^k < mExp |y|` (in fact
`ι c * |y|^k < mExp |y|` for every `c ∈ M`, `c > 0`). -/
lemma infinite_pow_lt_mExp (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    ∀ {y : N}, y ∉ convexHullSubring hM hN ι → ∀ (c : M) (k : ℕ),
      ι c * |y| ^ k < mExp |y| := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro y hy c k
  have hge := mw_exp_ge_pow hN (abs_nonneg y) k
  -- `|y| > ι (|c| * (k + 1)^(k + 1) + 1)` since `y ∉ V`
  let B : M := (|c| + 1) * ((k + 1 : ℕ) : M) ^ (k + 1)
  have hy_gt : ι B < |y| := by
    by_contra hle; push Not at hle
    exact hy ⟨B, hle⟩
  have hιB_eq : ι B = (|ι c| + 1) * ((k + 1 : ℕ) : N) ^ (k + 1) := by
    dsimp only [B]
    have hnat : ∀ m : ℕ, ι (m : M) = (m : N) := fun m => by
      change embRingHom hM hN ι (m : M) = (m : N); exact map_natCast _ m
    have habs : ι |c| = |ι c| := by
      by_cases hc : 0 ≤ c
      · rw [abs_of_nonneg hc, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hc)]
      · push Not at hc
        rw [abs_of_neg hc, abs_of_neg (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc),
          emb_neg hM hN ι]
    rw [emb_mul hM hN ι, emb_add hM hN ι, habs, emb_one hM hN ι]
    congr 1
    change embRingHom hM hN ι (((k + 1 : ℕ) : M) ^ (k + 1)) = _
    rw [map_pow, map_natCast]
  rw [hιB_eq] at hy_gt
  have hk_pos : (0 : N) < ((k + 1 : ℕ) : N) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hkp_pos : (0 : N) < ((k + 1 : ℕ) : N) ^ (k + 1) := pow_pos hk_pos (k + 1)
  have hy_pos : (0 : N) < |y| := lt_trans (mul_pos (by linarith [abs_nonneg (ι c)]) hkp_pos) hy_gt
  have h1 : ι c * ((k + 1 : ℕ) : N) ^ (k + 1) < |y| := by
    have hle : ι c ≤ |ι c| := le_abs_self _
    have : ι c * ((k + 1 : ℕ) : N) ^ (k + 1) < (|ι c| + 1) * ((k + 1 : ℕ) : N) ^ (k + 1) :=
      mul_lt_mul_of_pos_right (by linarith) hkp_pos
    exact lt_trans this hy_gt
  have h2 : ι c < |y| / ((k + 1 : ℕ) : N) ^ (k + 1) := (lt_div_iff₀ hkp_pos).mpr h1
  have h3 : ι c * |y| ^ k < (|y| / ((k + 1 : ℕ) : N) ^ (k + 1)) * |y| ^ k :=
    mul_lt_mul_of_pos_right h2 (pow_pos hy_pos k)
  have h4 : (|y| / ((k + 1 : ℕ) : N) ^ (k + 1)) * |y| ^ k = (|y| / ((k + 1 : ℕ) : N)) ^ (k + 1) := by
    rw [div_pow, pow_succ']; ring
  rw [h4] at h3
  exact lt_of_lt_of_le h3 hge

/-- **Unboundedness valuation-rank theorem**: If `v : Fin r → N` (`r ≥ 1`) are `ℚ`-linearly
independent modulo `V = convexHullSubring hM hN ι`, then there exists `w` in the `ℚ`-span of
`v` (with `w ∉ V`) such that `w, mExp (v 0), …, mExp (v (r - 1))` are valuation-independent
over `V^×` (and hence `M`-algebraically independent of cardinality `r + 1`). -/
theorem unbounded_val_indep (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {r : ℕ} (hr : 0 < r) (v : Fin r → N) :
    letI := mwField hM; letI := mwField hN
    (∀ q : Fin r → ℚ, (∑ i : Fin r, (q i : N) * v i) ∈ convexHullSubring hM hN ι → q = 0) →
    ∃ w : N,
      (∃ q : Fin r → ℚ, w = ∑ i : Fin r, (q i : N) * v i) ∧
      w ∉ convexHullSubring hM hN ι ∧
      AlgebraicIndependent (embRingHom hM hN ι).fieldRange
        (Fin.cons w (fun i : Fin r => mExp (v i))) := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hv_ind
  let V := convexHullSubring hM hN ι
  let W : Set N := { x : N | ∃ q : Fin r → ℚ, x = ∑ i : Fin r, (q i : N) * v i }
  -- Define `x ≺ y` for `x, y ∉ V` as `∀ k : ℕ, |x| ^ k < |y|`
  let prec : N → N → Prop := fun x y => ∀ k : ℕ, |x| ^ k < |y|
  -- Step 1: Any strictly descending chain `w_0 ≻ w_1 ≻ ... ≻ w_m` in `W \ V` has `m < r`
  have hchain_ind : ∀ (m : ℕ) (w : Fin m → N),
      (∀ i : Fin m, w i ∈ W ∧ w i ∉ V) →
      (∀ i j : Fin m, i < j → prec (w j) (w i)) →
      m ≤ r := by
    intro m w hw hdesc
    -- Express each `w i = ∑ j, (A i j : N) * v j`
    have hq_ex : ∀ i : Fin m, ∃ q : Fin r → ℚ, w i = ∑ j : Fin r, (q j : N) * v j :=
      fun i => (hw i).1
    choose A hA using hq_ex
    -- Show the rows `A : Fin m → (Fin r → ℚ)` are `ℚ`-linearly independent!
    have hli : LinearIndependent ℚ A := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hcne
      have hex : ∃ i : Fin m, c i ≠ 0 := by
        by_contra hall; push Not at hall; exact hcne hall
      let S : Finset (Fin m) := Finset.univ.filter fun i => c i ≠ 0
      have hS_ne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      -- Pick the SMALLEST index `i₀ ∈ S` (largest `|w i|`)
      let i₀ : Fin m := S.min' hS_ne
      have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS_ne
      have hci₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      -- Note `∑ i, (c i : N) * w i = 0`
      have hsum0 : ∑ i : Fin m, (c i : N) * w i = 0 := by
        have h1 : ∑ i : Fin m, (c i : N) * w i = ∑ j : Fin r, ((∑ i : Fin m, c i * A i j : ℚ) : N) * v j := by
          simp_rw [hA, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul]; ring
        rw [h1]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hcj := congr_fun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
        rw [hcj, Rat.cast_zero, zero_mul]
      -- Divide by `(c i₀ : N) * w i₀`: every other `i ∈ S.erase i₀` has `i₀ < i`, so `|w i| < |w i₀| / ...`!
      have hwi₀_ne : w i₀ ≠ 0 := fun h0 => (hw i₀).2 (h0 ▸ V.zero_mem)
      have hci₀N_ne : (c i₀ : N) ≠ 0 := by exact_mod_cast hci₀_ne
      have hden_ne : (c i₀ : N) * w i₀ ≠ 0 := mul_ne_zero hci₀N_ne hwi₀_ne
      have hsumS : ∑ i ∈ S, (c i : N) * w i = 0 := by
        rw [← hsum0]
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        have hci0 : c i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [hci0, Rat.cast_zero, zero_mul]
      have hdiv0 : 1 + ∑ i ∈ S.erase i₀, ((c i : N) * w i) / ((c i₀ : N) * w i₀) = 0 := by
        have h1 := congr_arg (· / ((c i₀ : N) * w i₀)) hsumS
        rw [zero_div, Finset.sum_div, ← Finset.add_sum_erase _ _ hi₀_mem, div_self hden_ne] at h1
        exact h1
      -- Each term `i ∈ S.erase i₀` has `i₀ < i`, so `prec (w i) (w i₀)`, hence `|w i| < |w i₀| / K` for ANY `K ∈ M`!
      have hsmall : ∀ i ∈ S.erase i₀,
          |((c i : N) * w i) / ((c i₀ : N) * w i₀)| < (1 : N) / ((m + 1 : ℕ) : N) := by
        intro i hi
        have hi_mem : i ∈ S := (Finset.mem_erase.mp hi).2
        have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hi_gt : i₀ < i := lt_of_le_of_ne (Finset.min'_le S i hi_mem) hi_ne.symm
        have hpr : prec (w i) (w i₀) := hdesc i₀ i hi_gt
        have hwi_gt1 : (1 : N) < |w i| := by
          by_contra hle; push Not at hle
          exact (hw i).2 ⟨1, by rwa [emb_one hM hN ι]⟩
        -- `|c i / c i₀| * (m + 1) < |w i|` since `w i ∉ V`!
        let Crat : M := (|c i / c i₀| * (m + 1 : ℚ) : ℚ)
        have hCrat_lt : ι Crat < |w i| := by
          by_contra hle; push Not at hle
          exact (hw i).2 ⟨Crat, hle⟩
        have hιC_eq : ι Crat = |(c i : N) / (c i₀ : N)| * ((m + 1 : ℕ) : N) := by
          dsimp only [Crat]
          have hq : ∀ q : ℚ, ι (q : M) = (q : N) := fun q => by
            change embRingHom hM hN ι (q : M) = (q : N); exact map_ratCast _ q
          rw [hq, Rat.cast_mul, Rat.cast_abs, Rat.cast_div]
          push_cast; rfl
        rw [hιC_eq] at hCrat_lt
        have hsq : |w i| ^ 2 < |w i₀| := hpr 2
        have hm1_pos : (0 : N) < ((m + 1 : ℕ) : N) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hwi₀_pos : (0 : N) < |w i₀| := abs_pos.mpr hwi₀_ne
        have hwi_pos : (0 : N) < |w i| := lt_trans zero_lt_one hwi_gt1
        have h1 : |(c i : N) / (c i₀ : N)| * ((m + 1 : ℕ) : N) * |w i| < |w i₀| := by
          calc |(c i : N) / (c i₀ : N)| * ((m + 1 : ℕ) : N) * |w i|
              < |w i| * |w i| := mul_lt_mul_of_pos_right hCrat_lt hwi_pos
            _ = |w i| ^ 2 := by rw [sq]
            _ < |w i₀| := hsq
        have hrew : |((c i : N) * w i) / ((c i₀ : N) * w i₀)| =
            |(c i : N) / (c i₀ : N)| * |w i| / |w i₀| := by
          rw [show ((c i : N) * w i) / ((c i₀ : N) * w i₀) = ((c i : N) / (c i₀ : N)) * w i / w i₀ by ring,
            abs_div, abs_mul]
        rw [hrew, div_lt_div_iff₀ hwi₀_pos hm1_pos, one_mul]
        linarith
      have hsum_lt1 : |∑ i ∈ S.erase i₀, ((c i : N) * w i) / ((c i₀ : N) * w i₀)| < 1 := by
        calc |∑ i ∈ S.erase i₀, ((c i : N) * w i) / ((c i₀ : N) * w i₀)|
            ≤ ∑ i ∈ S.erase i₀, |((c i : N) * w i) / ((c i₀ : N) * w i₀)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ S.erase i₀, ((1 : N) / ((m + 1 : ℕ) : N)) :=
              Finset.sum_le_sum fun i hi => le_of_lt (hsmall i hi)
          _ = ((S.erase i₀).card : N) * ((1 : N) / ((m + 1 : ℕ) : N)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ((m + 1 : ℕ) : N) * ((1 : N) / ((m + 1 : ℕ) : N)) := by
              have hcard : (S.erase i₀).card < m + 1 := by
                have h1 : (S.erase i₀).card ≤ m := le_trans (Finset.card_le_univ _) (by simp)
                omega
              exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hcard)
                (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos m)))
          _ = 1 := by field_simp [ne_of_gt (Nat.cast_pos.mpr (Nat.succ_pos m) : (0 : N) < ((m + 1 : ℕ) : N))]
      have heq_neg1 : ∑ i ∈ S.erase i₀, ((c i : N) * w i) / ((c i₀ : N) * w i₀) = -1 :=
        eq_neg_of_add_eq_zero_right hdiv0
      rw [heq_neg1, abs_neg, abs_one] at hsum_lt1
      exact lt_irrefl 1 hsum_lt1
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi] at hcard
    exact hcard
  -- Step 2: Find `w ∈ W \ V` with NO `y ∈ W \ V` satisfying `prec y w`!
  have hex_min : ∃ w ∈ W, w ∉ V ∧ ∀ y ∈ W, y ∉ V → ¬ prec y w := by
    -- Pick a descending chain of maximum length `m ≤ r`
    let hasChain (m : ℕ) : Prop :=
      ∃ w : Fin m → N, (∀ i, w i ∈ W ∧ w i ∉ V) ∧ (∀ i j, i < j → prec (w j) (w i))
    have hc1 : hasChain 1 := by
      let i0 : Fin r := ⟨0, hr⟩
      have hv0_W : v i0 ∈ W := ⟨Pi.single i0 1, by
        rw [Finset.sum_eq_single i0]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i0) h⟩
      have hv0_notV : v i0 ∉ V := by
        intro hmem
        have h0 := hv_ind (Pi.single i0 1) (by
          convert hmem using 1
          rw [Finset.sum_eq_single i0]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i0) h)
        have := congr_fun h0 i0; simp [Pi.single_eq_same] at this
      exact ⟨fun _ => v i0, fun _ => ⟨hv0_W, hv0_notV⟩, fun i j hij => by omega⟩
    let S : Finset ℕ := (Finset.range (r + 1)).filter fun m => hasChain m
    have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc1⟩
    obtain ⟨m, hm_mem, hm_max⟩ := S.exists_max_image id ⟨1, h1_mem⟩
    have hm_pos : 0 < m := by
      have := hm_max 1 h1_mem; dsimp only [id] at this; omega
    obtain ⟨w, hw, hdesc⟩ := (Finset.mem_filter.mp hm_mem).2
    let last : Fin m := ⟨m - 1, by omega⟩
    refine ⟨w last, (hw last).1, (hw last).2, fun y hyW hyV hpr => ?_⟩
    -- Extend `w` by `y` to a chain of length `m + 1`, contradicting maximality of `m`!
    let w' : Fin (m + 1) → N := Fin.snoc w y
    have hw' : ∀ i : Fin (m + 1), w' i ∈ W ∧ w' i ∉ V := fun i =>
      Fin.lastCases (by simp only [w', Fin.snoc_last]; exact ⟨hyW, hyV⟩)
        (fun j => by simp only [w', Fin.snoc_castSucc]; exact hw j) i
    have hdesc' : ∀ i j : Fin (m + 1), i < j → prec (w' j) (w' i) := by
      intro i j hij
      refine Fin.lastCases (motive := fun j => i < j → prec (w' j) (w' i)) ?_ (fun j' => ?_) j hij
      · refine Fin.lastCases (motive := fun i => i < Fin.last m → prec (w' (Fin.last m)) (w' i))
          (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i
        simp only [w', Fin.snoc_last, Fin.snoc_castSucc]
        by_cases hil : i' = last
        · subst hil; exact hpr
        · have hlt : i' < last := lt_of_le_of_ne (by change i'.1 ≤ m - 1; omega) hil
          intro k
          have h1 : |y| ^ k < |w last| := hpr k
          have h2 : |w last| ^ 1 < |w i'| := hdesc i' last hlt 1
          rw [pow_one] at h2
          exact lt_trans h1 h2
      · refine Fin.lastCases (motive := fun i => i < j'.castSucc → prec (w' j'.castSucc) (w' i))
          (fun h => by exfalso; exact not_lt.mpr (Fin.le_last _) h) (fun i' h => ?_) i
        simp only [w', Fin.snoc_castSucc]
        exact hdesc i' j' (Fin.castSucc_lt_castSucc_iff.mp h)
    have hchain_succ : hasChain (m + 1) := ⟨w', hw', hdesc'⟩
    have hle_r : m + 1 ≤ r := hchain_ind (m + 1) w' hw' hdesc'
    have hmem_succ : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hchain_succ⟩
    have hmax := hm_max (m + 1) hmem_succ
    dsimp only [id] at hmax; omega
  obtain ⟨w, hwW, hw_notV, hw_min⟩ := hex_min
  -- Step 3: Show `u := Fin.cons w (fun i => mExp (v i))` is valuation-independent over `V^×`!
  refine ⟨w, hwW, hw_notV, ?_⟩
  apply val_indep_implies_alg_indep hM hN ι (Fin.cons w (fun i : Fin r => mExp (v i)))
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h0; simp only [Fin.cons_zero] at h0; exact hw_notV (h0 ▸ V.zero_mem)
    · exact ne_of_gt (mw_exp_pos hN (v j))
  · intro a hprodV hinvV
    have hprod_eq : ∏ i : Fin (r + 1), (Fin.cons w (fun j => mExp (v j)) i) ^ (a i) =
        w ^ (a 0) * mExp (∑ j : Fin r, (a j.succ : N) * v j) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 1
      -- `∏ j, (mExp (v j))^(a j.succ) = mExp (∑ j, a j.succ * v j)`
      have hexp_zpow : ∀ (x : N) (k : ℤ), (mExp x) ^ k = mExp ((k : N) * x) := by
        intro x k
        have hexp_nat : ∀ (m : ℕ) (t : N), (mExp t) ^ m = mExp ((m : N) * t) := by
          intro m t
          induction m with
          | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact (m_exp_zero hN).symm
          | succ m ih =>
              rw [pow_succ, ih]
              have ha := m_exp_add hN ((m : N) * t) t
              change mExp ((m : N) * t + t) = mExp ((m : N) * t) * mExp t at ha
              rw [← ha]; congr 1; push_cast; ring
        cases k with
        | ofNat m => simpa using hexp_nat m x
        | negSucc m =>
            rw [zpow_negSucc, hexp_nat (m + 1) x, ← mw_exp_neg hN]
            congr 1; push_cast; ring
      have hexp_sum : ∀ (s : Finset (Fin r)) (f : Fin r → N),
          ∏ j ∈ s, mExp (f j) = mExp (∑ j ∈ s, f j) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact (m_exp_zero hN).symm
        | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.sum_insert hj, ih]
            exact (m_exp_add hN (f j) (∑ k ∈ s, f k)).symm
      rw [← hexp_sum Finset.univ (fun j => (a j.succ : N) * v j)]
      refine Finset.prod_congr rfl fun j _ => hexp_zpow (v j) (a j.succ)
    rw [hprod_eq] at hprodV hinvV
    let y : N := ∑ j : Fin r, (a j.succ : N) * v j
    have hy_W : y ∈ W := ⟨fun j => (a j.succ : ℚ), by
      dsimp only [y]; refine Finset.sum_congr rfl fun j _ => by push_cast; rfl⟩
    by_cases ha_tail : ∀ j : Fin r, a j.succ = 0
    · have hy0 : y = 0 := Finset.sum_eq_zero fun j _ => by rw [ha_tail j, Int.cast_zero, zero_mul]
      have hexp0 : mExp y = 1 := by rw [hy0]; exact m_exp_zero hN
      change w ^ (a 0) * mExp y ∈ V at hprodV
      change (w ^ (a 0) * mExp y)⁻¹ ∈ V at hinvV
      rw [hexp0, mul_one] at hprodV hinvV
      have ha0 : a 0 = 0 := by
        by_contra hne
        have hw_gt1 : (1 : N) < |w| := by
          by_contra hle; push Not at hle; exact hw_notV ⟨1, by rwa [emb_one hM hN ι]⟩
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hpos' : 0 < -a 0 := by omega
          have hw_le : |w| ≤ |(w ^ (a 0))⁻¹| := by
            rw [← _root_.zpow_neg, abs_zpow]
            have h1 : 1 ≤ (-a 0).toNat := by omega
            have h2 : (-a 0) = (((-a 0).toNat : ℕ) : ℤ) := by omega
            rw [h2, zpow_natCast]
            exact le_self_pow₀ (le_of_lt hw_gt1) (by omega)
          obtain ⟨B, hB⟩ := hinvV
          exact hw_notV ⟨B, le_trans hw_le hB⟩
        · have hw_le : |w| ≤ |w ^ (a 0)| := by
            rw [abs_zpow]
            have h1 : 1 ≤ (a 0).toNat := by omega
            have h2 : a 0 = (((a 0).toNat : ℕ) : ℤ) := by omega
            rw [h2, zpow_natCast]
            exact le_self_pow₀ (le_of_lt hw_gt1) (by omega)
          obtain ⟨B, hB⟩ := hprodV
          exact hw_notV ⟨B, le_trans hw_le hB⟩
      funext i
      exact Fin.cases ha0 ha_tail i
    · -- `a j.succ ≠ 0` for some `j`, so `y ∈ W \ V`!
      exfalso
      have hy_notV : y ∉ V := by
        intro hyV
        have h0 := hv_ind (fun j => (a j.succ : ℚ)) (by
          convert hyV using 1; refine Finset.sum_congr rfl fun j _ => by push_cast; rfl)
        apply ha_tail
        intro j
        have hj := congr_fun h0 j
        exact Int.cast_eq_zero.mp hj
      -- By minimality of `w`, `¬ prec y w`, so `∃ k : ℕ, |w| ≤ |y|^k`!
      have hnot_pr := hw_min y hy_W hy_notV
      dsimp only [prec] at hnot_pr
      push Not at hnot_pr
      obtain ⟨k, hk⟩ := hnot_pr
      -- Now `|w|^{|a 0|} ≤ |y|^{k * |a 0|}`, whereas `mExp |y| > B * |y|^{k * |a 0|}` for every `B ∈ M`!
      have hw_pos : (0 : N) < |w| := abs_pos.mpr (fun h0 => hw_notV (h0 ▸ V.zero_mem))
      have hw_gt1 : (1 : N) < |w| := by
        by_contra hle; push Not at hle; exact hw_notV ⟨1, by rwa [emb_one hM hN ι]⟩
      set m0 : ℕ := (a 0).natAbs
      have hwm0_le : |w| ^ m0 ≤ |y| ^ (k * m0) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (le_of_lt hw_pos) hk m0
      have hwm0_ge : (|w| ^ m0)⁻¹ ≤ |w ^ (a 0)| := by
        rw [abs_zpow]
        rcases Int.natAbs_eq (a 0) with h | h
        · rw [h, zpow_natCast]
          have hge1 : (1 : N) ≤ |w| ^ m0 := one_le_pow₀ (le_of_lt hw_gt1)
          have hle1 : (|w| ^ m0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
          exact le_trans hle1 hge1
        · rw [h, _root_.zpow_neg, zpow_natCast]
      have hwm0_le2 : |w ^ (a 0)| ≤ |w| ^ m0 := by
        rw [abs_zpow]
        rcases Int.natAbs_eq (a 0) with h | h
        · rw [h, zpow_natCast]
        · rw [h, _root_.zpow_neg, zpow_natCast]
          have hge1 : (1 : N) ≤ |w| ^ m0 := one_le_pow₀ (le_of_lt hw_gt1)
          exact le_trans (inv_le_one_of_one_le₀ hge1) hge1
      by_cases hy0 : 0 ≤ y
      · -- `y ≥ 0`: `|w^(a 0) * mExp y| ≥ (|w|^m0)⁻¹ * mExp |y| > ι B` for all `B ∈ M`, contradicting `hprodV`!
        obtain ⟨B, hB⟩ := hprodV
        have hlt := infinite_pow_lt_mExp hM hN ι hy_notV (|B| + 1) (k * m0)
        rw [abs_of_nonneg hy0] at hlt
        have hB_le : |w ^ (a 0) * mExp y| ≤ ι B := hB
        rw [abs_mul, abs_of_pos (mw_exp_pos hN y)] at hB_le
        have h1 : ι (|B| + 1) * |w| ^ m0 < mExp y := by
          have hnn : (0 : N) ≤ ι (|B| + 1) := by
            rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (by linarith [abs_nonneg B])
          have hle_p : ι (|B| + 1) * |w| ^ m0 ≤ ι (|B| + 1) * y ^ (k * m0) :=
            mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg hy0] at hwm0_le) hnn
          exact lt_of_le_of_lt hle_p hlt
        have h2 : ι (|B| + 1) < (|w| ^ m0)⁻¹ * mExp y := by
          have hp : (0 : N) < |w| ^ m0 := pow_pos hw_pos m0
          rw [← div_eq_inv_mul, lt_div_iff₀ hp]; exact h1
        have h3 : (|w| ^ m0)⁻¹ * mExp y ≤ |w ^ (a 0)| * mExp y :=
          mul_le_mul_of_nonneg_right hwm0_ge (le_of_lt (mw_exp_pos hN y))
        have h4 : ι B < ι (|B| + 1) := emb_lt hM hN ι (by linarith [le_abs_self B])
        linarith
      · -- `y < 0`: `|(w^(a 0) * mExp y)⁻¹| = |w^(a 0)|⁻¹ * mExp |y| ≥ (|w|^m0)⁻¹ * mExp |y| > ι B`, contradicting `hinvV`!
        push Not at hy0
        obtain ⟨B, hB⟩ := hinvV
        have hlt := infinite_pow_lt_mExp hM hN ι hy_notV (|B| + 1) (k * m0)
        have hinv_eq : (w ^ (a 0) * mExp y)⁻¹ = (w ^ (a 0))⁻¹ * mExp |y| := by
          rw [abs_of_neg hy0, mw_exp_neg hN y, _root_.mul_inv_rev, mul_comm]
        have hB_le : |(w ^ (a 0) * mExp y)⁻¹| ≤ ι B := hB
        rw [hinv_eq, abs_mul, abs_inv, abs_of_pos (mw_exp_pos hN |y|)] at hB_le
        have h1 : ι (|B| + 1) * |w| ^ m0 < mExp |y| := by
          have hnn : (0 : N) ≤ ι (|B| + 1) := by
            rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (by linarith [abs_nonneg B])
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwm0_le hnn) hlt
        have h2 : ι (|B| + 1) < (|w| ^ m0)⁻¹ * mExp |y| := by
          have hp : (0 : N) < |w| ^ m0 := pow_pos hw_pos m0
          rw [← div_eq_inv_mul, lt_div_iff₀ hp]; exact h1
        have hw0 : w ≠ 0 := fun h0 => hw_notV (h0 ▸ V.zero_mem)
        have h3 : (|w| ^ m0)⁻¹ ≤ |w ^ (a 0)|⁻¹ :=
          (inv_le_inv₀ (pow_pos hw_pos m0) (abs_pos.mpr (zpow_ne_zero (a 0) hw0))).mpr hwm0_le2
        have h4 : (|w| ^ m0)⁻¹ * mExp |y| ≤ |w ^ (a 0)|⁻¹ * mExp |y| :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt (mw_exp_pos hN |y|))
        have h5 : ι B < ι (|B| + 1) := emb_lt hM hN ι (by linarith [le_abs_self B])
        linarith

/-- **Corollary (1D Khovanskii points are bounded)**:
Every 1-dimensional Khovanskii point `b* : Fin 1 → N` over `M` lies in `convexHullSubring hM hN ι`. -/
theorem khovanskii_bounded_dim1 (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    (bstar : Fin 1 → N)
    (Q : letI := mwField hM; Fin 1 → MvPolynomial (Fin (1 + 1)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin 1, aeval (expLiftRing (mExp (M := N)) 1 bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) 1
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    bstar 0 ∈ convexHullSubring hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet
  by_contra hnotV
  -- Since `bstar 0 ∉ V`, `bstar : Fin 1 → N` is `ℚ`-linearly independent mod `V`!
  have hv_ind : ∀ q : Fin 1 → ℚ, (∑ i : Fin 1, (q i : N) * bstar i) ∈ convexHullSubring hM hN ι → q = 0 := by
    intro q hmem
    rw [Fin.sum_univ_one] at hmem
    by_contra hne
    have hq0 : q 0 ≠ 0 := fun h0 => hne (_root_.funext fun i => by fin_cases i; exact h0)
    have hqinv : ((q 0)⁻¹ : N) ∈ convexHullSubring hM hN ι := by
      have heq : ((q 0)⁻¹ : N) = ι (((q 0)⁻¹ : ℚ) : M) := by
        change ((q 0)⁻¹ : N) = embRingHom hM hN ι (((q 0)⁻¹ : ℚ) : M)
        rw [map_ratCast, Rat.cast_inv]
      rw [heq]; exact emb_mem_convexHull hM hN ι _
    have hmul : ((q 0)⁻¹ : N) * ((q 0 : N) * bstar 0) ∈ convexHullSubring hM hN ι :=
      (convexHullSubring hM hN ι).mul_mem hqinv hmem
    have hqN_ne : (q 0 : N) ≠ 0 := by exact_mod_cast hq0
    rw [← mul_assoc, inv_mul_cancel₀ hqN_ne, one_mul] at hmul
    exact hnotV hmul
  obtain ⟨w, ⟨q, hw_eq⟩, hw_notV, hind⟩ := unbounded_val_indep hM hN ι (by omega) bstar hv_ind
  -- `w = q 0 * bstar 0` with `q 0 ≠ 0`, so `{bstar 0, mExp (bstar 0)}` is `M`-alg. indep. of card 2 > 1!
  rw [Fin.sum_univ_one] at hw_eq
  have hq0_ne : q 0 ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero, zero_mul] at hw_eq
    exact hw_notV (hw_eq ▸ (convexHullSubring hM hN ι).zero_mem)
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  have hind2 : AlgebraicIndependent C (fun p : (Finset.univ : Finset (Fin 1 ⊕ Fin 1)) =>
      Sum.elim bstar (mExp (M := N) ∘ bstar) p.1) := by
    -- Transfer `AlgebraicIndependent C ![w, mExp (bstar 0)]` to `![bstar 0, mExp (bstar 0)]`!
    rw [algebraicIndependent_iff] at hind ⊢
    intro P hP
    -- Substitute `X (inl 0) ↦ (q 0)⁻¹ * X 0`, `X (inr 0) ↦ X 1`
    let qinvC : C := ⟨((q 0)⁻¹ : N), ⟨((q 0 : M)⁻¹), by
      change embRingHom hM hN ι ((q 0 : M)⁻¹) = _
      rw [map_inv₀, map_ratCast]⟩⟩
    let φ : MvPolynomial (Finset.univ : Finset (Fin 1 ⊕ Fin 1)) C →ₐ[C] MvPolynomial (Fin 2) C :=
      MvPolynomial.aeval fun p =>
        match p.1 with
        | Sum.inl _ => MvPolynomial.C qinvC * MvPolynomial.X 0
        | Sum.inr _ => MvPolynomial.X 1
    have hφ0 : aeval (Fin.cons w (fun i : Fin 1 => mExp (bstar i))) (φ P) = 0 := by
      rw [← hP]
      have hcomp : (aeval (Fin.cons w (fun i : Fin 1 => mExp (bstar i)))).comp φ =
          aeval (fun p : (Finset.univ : Finset (Fin 1 ⊕ Fin 1)) =>
            Sum.elim bstar (mExp (M := N) ∘ bstar) p.1) := by
        apply MvPolynomial.algHom_ext
        intro ⟨p, hp⟩
        cases p with
        | inl j =>
            fin_cases j
            simp only [AlgHom.comp_apply, φ, aeval_X, map_mul, aeval_C, Fin.cons_zero, Sum.elim_inl]
            change ((q 0)⁻¹ : N) * w = bstar 0
            rw [hw_eq, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hq0_ne), one_mul]
        | inr j =>
            fin_cases j
            simp only [AlgHom.comp_apply, φ, aeval_X, Fin.cons_succ, Sum.elim_inr, Function.comp_apply]
            rfl
      exact congr_arg (fun f => f P) hcomp
    have hφP0 : φ P = 0 := hind (φ P) hφ0
    -- `φ` is injective (invert it by `X 0 ↦ q 0 * X (inl 0)`, `X 1 ↦ X (inr 0)`)!
    let qC : C := ⟨(q 0 : N), ⟨(q 0 : M), by
      change embRingHom hM hN ι ((q 0 : ℚ) : M) = _; exact map_ratCast _ _⟩⟩
    let ψ : MvPolynomial (Fin 2) C →ₐ[C] MvPolynomial (Finset.univ : Finset (Fin 1 ⊕ Fin 1)) C :=
      MvPolynomial.aeval fun i =>
        if i = 0 then MvPolynomial.C qC * MvPolynomial.X ⟨Sum.inl 0, Finset.mem_univ _⟩
        else MvPolynomial.X ⟨Sum.inr 0, Finset.mem_univ _⟩
    have hψφ : ψ.comp φ = AlgHom.id C _ := by
      apply MvPolynomial.algHom_ext
      intro ⟨p, hp⟩
      cases p with
      | inl j =>
          fin_cases j
          simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ]
          rw [aeval_X, map_mul, aeval_C, aeval_X, if_pos rfl]
          change (MvPolynomial.C qinvC) * (MvPolynomial.C qC * MvPolynomial.X _) = _
          rw [← mul_assoc, ← map_mul]
          have h1 : qinvC * qC = 1 := Subtype.ext (inv_mul_cancel₀ (by exact_mod_cast hq0_ne))
          rw [h1, map_one, one_mul]; rfl
      | inr j =>
          fin_cases j
          simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ]
          rw [aeval_X, aeval_X, if_neg (by decide)]; rfl
    have hP_eq : P = ψ (φ P) := (congr_arg (fun f => f P) hψφ).symm
    rw [hP_eq, hφP0, map_zero]
  have hle := khovanskii_trdeg_le hM hN ι bstar Q hQ0 hJdet Finset.univ hind2
  simp at hle

end ValRank

/-! ## Section 4: Bounded Existential Closedness for Archimedean Models -/

section ArchimedeanEC

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- **Archimedean Bounded EC**: If `M ↪[ringUnaryLang] N` are models of `mwAxioms`, `M` is
Archimedean (`∀ x : M, ∃ k : ℕ, |x| ≤ k`), and `P : Fin r → M[X, Y]` has a bounded solution
`b ∈ (convexHullSubring hM hN ι)^n` in `N`, then `P` has a solution `c ∈ M^n`. -/
theorem polySysEC_archimedean_of_bounded (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N)
    (hArch : letI := mwField hM; letI := mwLinearOrder hM; ∀ x : M, ∃ k : ℕ, |x| ≤ (k : M))
    {n r : ℕ} (P : letI := mwField hM; Fin r → MvPolynomial (Fin (n + n)) M)
    (b : Fin n → N) :
    letI := mwField hM; letI := mwField hN
    (∀ j : Fin n, b j ∈ convexHullSubring hM hN ι) →
    (∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) n b)
      (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0) →
    ∃ c : Fin n → M, ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hbV hb0
  -- Find a natural number `K : ℕ` bounding `|b j|` for all `j : Fin n`
  have hK_ex : ∃ K : ℕ, 0 < K ∧ ∀ j : Fin n, |b j| ≤ (K : N) := by
    have h1 : ∀ j : Fin n, ∃ K : ℕ, |b j| ≤ (K : N) := fun j => by
      obtain ⟨B, hB⟩ := hbV j
      obtain ⟨K, hK⟩ := hArch B
      refine ⟨K, le_trans hB ?_⟩
      have hle : ι B ≤ ι (K : M) := emb_le hM hN ι (le_trans (le_abs_self B) hK)
      have hnat : ι (K : M) = (K : N) := by
        change embRingHom hM hN ι (K : M) = (K : N); exact map_natCast _ K
      rwa [hnat] at hle
    choose Kj hKj using h1
    refine ⟨(Finset.univ.sup Kj) + 1, Nat.succ_pos _, fun j => ?_⟩
    exact le_trans (hKj j) (Nat.cast_le.mpr (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ j))))
  obtain ⟨K, hK_pos, hb_le⟩ := hK_ex
  -- Minimize `∑ i, (P i (x, e^x))^2` on `[-K, K]^n` in `M`!
  have hK_M_pos : (0 : M) < (K : M) := Nat.cast_pos.mpr hK_pos
  obtain ⟨c, hc_box, hc_min⟩ := mw_min_sum_sq_on_box hM P (fun _ => -(K : M)) (fun _ => (K : M))
    (fun _ => by linarith)
  -- Show `∑ i, (P i (c, e^c))^2 = 0`!
  suffices hsum0 : ∑ i : Fin r, (aeval (expLiftRing (mExp (M := M)) n c) (P i)) ^ 2 = 0 by
    refine ⟨c, fun i => ?_⟩
    have hnn : ∀ i' ∈ (Finset.univ : Finset (Fin r)),
        (0 : M) ≤ (aeval (expLiftRing (mExp (M := M)) n c) (P i')) ^ 2 := fun _ _ => sq_nonneg _
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi0
  set mVal : M := ∑ i : Fin r, (aeval (expLiftRing (mExp (M := M)) n c) (P i)) ^ 2
  by_contra hmne
  have hm_pos : (0 : M) < mVal :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hmne)
  -- Get a uniform Lipschitz constant `L ∈ M` (`L ≥ 0`) for `x ↦ ∑ i, (P i (x, e^x))^2` on `[-K, K]^n`!
  -- Actually, use `expPoly_taylor_bound` on `G := ∑ i, (P i)^2` in `N`!
  let G : MvPolynomial (Fin (n + n)) M := ∑ i : Fin r, (P i) ^ 2
  have hG_evalM : ∀ x : Fin n → M, aeval (expLiftRing (mExp (M := M)) n x) G =
      ∑ i : Fin r, (aeval (expLiftRing (mExp (M := M)) n x) (P i)) ^ 2 := fun x => by
    simp [G, map_sum, map_pow]
  have hG_evalN : ∀ x : Fin n → N,
      aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map (embRingHom hM hN ι) G) =
      ∑ i : Fin r, (aeval (expLiftRing (mExp (M := N)) n x) (MvPolynomial.map (embRingHom hM hN ι) (P i))) ^ 2 := fun x => by
    simp [G, map_sum, map_pow]
  -- Get Taylor bound for `G` in `M` on `[-K, K]^n`, or even simpler: `expPoly_taylor_bound` in `N`!
  -- Wait: `expPoly_taylor_bound` gives `L_N ∈ N`! To get `L ∈ M`, we can bound `|G(x) - G(y)|`
  -- using `mvPoly_bounds` in `M`... wait: `mvPoly_bounds` only depends on `P`'s coeffs (in `M`)
  -- and the box radius `K` (in `M`), so `L` IS in `M`!
  -- Even simpler: apply `expPoly_taylor_bound` in `M`? No, we need it at `b ∈ N^n` and `q ∈ ℚ^n ⊆ M^n`!
  -- Apply `mvPoly_bounds` to `MvPolynomial.map emb G` in `N` with `B_x = K`, `B_y = mExp K`!
  -- Notice `expPoly_taylor_bound` produces `C_G : N` that is an explicit polynomial in `|coeff|` and `B`!
  -- Even simpler: since `M` is Archimedean, `∀ x : M, ∃ k : ℕ, |x| ≤ k`!
  -- Wait: for `q ∈ ℚ^n` with `|q j - b j| ≤ 1/d`, `|G(q) - G(b)| ≤ C_N * (1/d)`.
  -- We need `C_N * (1/d) < ι mVal` — so we just need `C_N ∈ V` (bounded by some `C_M ∈ M`)!
  -- Let's get `C_M ∈ M` directly from `expPoly_taylor_bound`? No, let's check:
  -- For ANY `x, y ∈ [-K, K]^n` in `N`, `|x j| ≤ K` and `|e^{x j}| ≤ e^K`, and `|e^{x j} - e^{y j}| ≤ 2 e^K |x j - y j|`!
  -- And every `MvPolynomial` `F` with coefficients in `M` is Lipschitz on `[-B, B]^{2n}` with Lipschitz constant `L_F ∈ M`!
  have hpoly_lip : ∀ (F : MvPolynomial (Fin (n + n)) M) (B : M), 0 ≤ B →
      ∃ L : M, 0 ≤ L ∧ ∀ (u v : Fin (n + n) → N),
        (∀ k, |u k| ≤ ι B) → (∀ k, |v k| ≤ ι B) →
        |aeval u (MvPolynomial.map (embRingHom hM hN ι) F) -
         aeval v (MvPolynomial.map (embRingHom hM hN ι) F)| ≤
          ι L * ∑ k : Fin (n + n), |u k - v k| := by
    intro F B hB
    induction F using MvPolynomial.induction_on with
    | C a =>
        refine ⟨0, le_refl 0, fun u v _ _ => ?_⟩
        simp [emb_zero hM hN ι]
    | add p q ihp ihq =>
        obtain ⟨Lp, hLp, hp⟩ := ihp
        obtain ⟨Lq, hLq, hq⟩ := ihq
        refine ⟨Lp + Lq, add_nonneg hLp hLq, fun u v hu hv => ?_⟩
        rw [map_add, map_add, map_add, emb_add hM hN ι, add_mul]
        have htri : |aeval u (MvPolynomial.map (embRingHom hM hN ι) p) +
            aeval u (MvPolynomial.map (embRingHom hM hN ι) q) -
            (aeval v (MvPolynomial.map (embRingHom hM hN ι) p) +
             aeval v (MvPolynomial.map (embRingHom hM hN ι) q))| ≤
          |aeval u (MvPolynomial.map (embRingHom hM hN ι) p) -
           aeval v (MvPolynomial.map (embRingHom hM hN ι) p)| +
          |aeval u (MvPolynomial.map (embRingHom hM hN ι) q) -
           aeval v (MvPolynomial.map (embRingHom hM hN ι) q)| := by
          have : aeval u (MvPolynomial.map (embRingHom hM hN ι) p) +
              aeval u (MvPolynomial.map (embRingHom hM hN ι) q) -
              (aeval v (MvPolynomial.map (embRingHom hM hN ι) p) +
               aeval v (MvPolynomial.map (embRingHom hM hN ι) q)) =
            (aeval u (MvPolynomial.map (embRingHom hM hN ι) p) -
             aeval v (MvPolynomial.map (embRingHom hM hN ι) p)) +
            (aeval u (MvPolynomial.map (embRingHom hM hN ι) q) -
             aeval v (MvPolynomial.map (embRingHom hM hN ι) q)) := by ring
          rw [this]; exact abs_add_le _ _
        linarith [hp u v hu hv, hq u v hu hv]
    | mul_X p k ihp =>
        obtain ⟨Lp, hLp, hp⟩ := ihp
        -- Bound `|aeval u (map emb p)| ≤ ι Mp` on `[-B, B]^{2n}`
        have hMp : ∃ Mp : M, 0 ≤ Mp ∧ ∀ u : Fin (n + n) → N, (∀ j, |u j| ≤ ι B) →
            |aeval u (MvPolynomial.map (embRingHom hM hN ι) p)| ≤ ι Mp := by
          let Mp : M := ∑ α ∈ p.support, |p.coeff α| * B ^ (∑ j : Fin (n + n), α j)
          refine ⟨Mp, Finset.sum_nonneg fun α _ => mul_nonneg (abs_nonneg _) (pow_nonneg hB _), fun u hu => ?_⟩
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq]
          have htri := Finset.abs_sum_le_sum_abs
            (fun α => embRingHom hM hN ι (p.coeff α) * ∏ j ∈ α.support, u j ^ α j) p.support
          refine le_trans htri ?_
          have hMp_emb : ι Mp = ∑ α ∈ p.support, |ι (p.coeff α)| * (ι B) ^ (∑ j : Fin (n + n), α j) := by
            dsimp only [Mp]
            change embRingHom hM hN ι _ = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_mul, map_pow]
            congr 1
            by_cases h0 : 0 ≤ p.coeff α
            · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h0)]; rfl
            · push Not at h0
              rw [abs_of_neg h0, abs_of_neg (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι h0), map_neg]; rfl
          rw [hMp_emb]
          refine Finset.sum_le_sum fun α _ => ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ∏ j ∈ α.support, |u j ^ α j|
              = ∏ j ∈ α.support, |u j| ^ α j := Finset.prod_congr rfl fun j _ => abs_pow _ _
            _ ≤ ∏ j ∈ α.support, (ι B) ^ α j := by
                have hprod_le : ∀ s : Finset (Fin (n + n)),
                    ∏ j ∈ s, |u j| ^ α j ≤ ∏ j ∈ s, (ι B) ^ α j := fun s => by
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert j s hj ih =>
                      rw [Finset.prod_insert hj, Finset.prod_insert hj]
                      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu j) _) ih
                        (Finset.prod_nonneg fun k _ => pow_nonneg (abs_nonneg _) _)
                        (pow_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hB) _)
                exact hprod_le α.support
            _ = (ι B) ^ (∑ j ∈ α.support, α j) := Finset.prod_pow_eq_pow_sum _ _ _
            _ = (ι B) ^ (∑ j : Fin (n + n), α j) := by
                congr 1; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => Finsupp.notMem_support_iff.mp hj
        obtain ⟨Mp, hMp_nn, hMp_le⟩ := hMp
        refine ⟨Lp * B + Mp, add_nonneg (mul_nonneg hLp hB) hMp_nn, fun u v hu hv => ?_⟩
        simp only [map_mul, MvPolynomial.map_X, aeval_X]
        have hident : aeval u (MvPolynomial.map (embRingHom hM hN ι) p) * u k -
            aeval v (MvPolynomial.map (embRingHom hM hN ι) p) * v k =
            (aeval u (MvPolynomial.map (embRingHom hM hN ι) p) -
             aeval v (MvPolynomial.map (embRingHom hM hN ι) p)) * v k +
            aeval u (MvPolynomial.map (embRingHom hM hN ι) p) * (u k - v k) := by ring
        rw [hident]
        have h1 := abs_add_le
          ((aeval u (MvPolynomial.map (embRingHom hM hN ι) p) -
            aeval v (MvPolynomial.map (embRingHom hM hN ι) p)) * v k)
          (aeval u (MvPolynomial.map (embRingHom hM hN ι) p) * (u k - v k))
        rw [abs_mul, abs_mul] at h1
        have h2 : |aeval u (MvPolynomial.map (embRingHom hM hN ι) p) -
            aeval v (MvPolynomial.map (embRingHom hM hN ι) p)| * |v k| ≤
            (ι Lp * ∑ j : Fin (n + n), |u j - v j|) * ι B :=
          mul_le_mul (hp u v hu hv) (hv k) (abs_nonneg _)
            (mul_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hLp)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        have h3 : |aeval u (MvPolynomial.map (embRingHom hM hN ι) p)| * |u k - v k| ≤
            ι Mp * ∑ j : Fin (n + n), |u j - v j| := by
          have hk_le : |u k - v k| ≤ ∑ j : Fin (n + n), |u j - v j| :=
            Finset.single_le_sum (f := fun j => |u j - v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
          exact mul_le_mul (hMp_le u hu) hk_le (abs_nonneg _)
            (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hMp_nn)
        rw [emb_add hM hN ι, emb_mul hM hN ι]
        linarith
  let Bbox : M := (K : M) + mExp (K : M)
  have hBbox_nn : (0 : M) ≤ Bbox := add_nonneg (le_of_lt hK_M_pos) (le_of_lt (mw_exp_pos hM _))
  obtain ⟨LG, hLG_nn, hLG⟩ := hpoly_lip G Bbox hBbox_nn
  -- Choose `d : ℕ` (`d > 0`) large enough that `2 * (n : M) * LG * (1 + 2 * mExp K) / d < mVal`!
  let Ltot : M := (n : M) * LG * (1 + 2 * mExp (K : M)) + 1
  have hLtot_pos : (0 : M) < Ltot := by
    have h1 : 0 ≤ (n : M) * LG * (1 + 2 * mExp (K : M)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hLG_nn) (by linarith [mw_exp_pos hM (K : M)])
    linarith
  obtain ⟨d0, hd0⟩ := hArch (Ltot / mVal)
  let d : ℕ := max d0 2 + 1
  have hd_pos : (0 : M) < (d : M) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : N) ≤ (d : N) := by exact_mod_cast (show 2 ≤ d by omega)
  have hLtot_lt : Ltot / (d : M) < mVal := by
    have h1 : Ltot / mVal < (d : M) := by
      have h2 : |Ltot / mVal| ≤ (d0 : M) := hd0
      have h3 : (d0 : M) < (d : M) := Nat.cast_lt.mpr (by omega)
      exact lt_of_le_of_lt (le_trans (le_abs_self _) h2) h3
    exact (div_lt_iff₀ hd_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hm_pos).mp h1)
  -- For each `j : Fin n`, find a rational `q j ∈ [-K, K]` with `|b j - q j| ≤ 1 / d`!
  have hq_ex : ∀ j : Fin n, ∃ q : ℚ, |((q : ℚ) : M)| ≤ (K : M) ∧ |b j - (q : N)| ≤ (1 : N) / (d : N) := by
    intro j
    -- Since `-K ≤ b j ≤ K`, `-(K * d) ≤ d * b j ≤ K * d`; find integer `z ∈ [-K*d, K*d]` with `|d * b j - z| ≤ 1`!
    have hlo : -((K * d : ℕ) : N) ≤ (d : N) * b j := by
      have h1 := (abs_le.mp (hb_le j)).1
      have hdN_pos : (0 : N) < (d : N) := Nat.cast_pos.mpr (by omega)
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hdN_pos)
      push_cast; linarith
    have hhi : (d : N) * b j ≤ ((K * d : ℕ) : N) := by
      have h1 := (abs_le.mp (hb_le j)).2
      have hdN_pos : (0 : N) < (d : N) := Nat.cast_pos.mpr (by omega)
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hdN_pos)
      push_cast; linarith
    -- Find largest `m : ℕ ≤ 2 * K * d` such that `((m : ℤ) - (K * d : ℤ) : N) ≤ (d : N) * b j`!
    let S : Finset ℕ := (Finset.range (2 * K * d + 1)).filter fun m =>
      (((m : ℤ) - (K * d : ℤ) : ℤ) : N) ≤ (d : N) * b j
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
      push_cast at hlo ⊢; linarith⟩
    obtain ⟨m, hm_mem, hm_max⟩ := S.exists_max_image id ⟨0, h0_mem⟩
    have hm_le : m ≤ 2 * K * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hm_val : (((m : ℤ) - (K * d : ℤ) : ℤ) : N) ≤ (d : N) * b j := (Finset.mem_filter.mp hm_mem).2
    let z : ℤ := (m : ℤ) - (K * d : ℤ)
    have hz_abs : |z| ≤ (K * d : ℤ) := abs_le.mpr ⟨by omega, by
      have hmul : (m : ℤ) ≤ 2 * ((K : ℤ) * (d : ℤ)) := by
        have : m ≤ 2 * (K * d) := by rw [← Nat.mul_assoc]; exact hm_le
        exact_mod_cast this
      dsimp only [z]; linarith⟩
    have hz_diff : (d : N) * b j - (z : N) ≤ 1 := by
      by_cases hm_top : m = 2 * K * d
      · have hz_eq : (z : N) = ((K * d : ℕ) : N) := by
          dsimp only [z]; rw [hm_top]; push_cast; ring
        rw [hz_eq]; linarith
      · have hm1_not : m + 1 ∉ S := fun h => by
          have := hm_max (m + 1) h; dsimp only [id] at this; omega
        have hlt : (d : N) * b j < (((m + 1 : ℕ) - (K * d : ℤ) : ℤ) : N) := by
          by_contra hge; push Not at hge
          exact hm1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
        have h1 : (((m + 1 : ℕ) - (K * d : ℤ) : ℤ) : N) = (z : N) + 1 := by
          dsimp only [z]; push_cast; ring
        linarith
    refine ⟨(z : ℚ) / (d : ℚ), ?_, ?_⟩
    · rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hz_M : |(z : M)| ≤ ((K * d : ℕ) : M) := by
        rw [← Int.cast_abs]; exact_mod_cast hz_abs
      push_cast at hz_M; linarith
    · have hdN_pos : (0 : N) < (d : N) := Nat.cast_pos.mpr (by omega)
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      have hrew : b j - (z : N) / (d : N) = ((d : N) * b j - (z : N)) / (d : N) := by
        field_simp [ne_of_gt hdN_pos]
      rw [hrew, abs_div, abs_of_pos hdN_pos, abs_of_nonneg (sub_nonneg.mpr hm_val)]
      exact (div_le_div_iff_of_pos_right hdN_pos).mpr hz_diff
  choose q hq_box hq_diff using hq_ex
  let qM : Fin n → M := fun j => (q j : M)
  have hqM_box : ∀ j : Fin n, -(K : M) ≤ qM j ∧ qM j ≤ (K : M) := fun j =>
    abs_le.mp (hq_box j)
  -- So `mVal ≤ G(qM)` in `M`, hence `ι mVal ≤ G(ι ∘ qM)` in `N`!
  have hm_le_qM : mVal ≤ aeval (expLiftRing (mExp (M := M)) n qM) G := by
    rw [hG_evalM]; exact hc_min qM hqM_box
  have hm_le_qN : ι mVal ≤ aeval (expLiftRing (mExp (M := N)) n (ι ∘ qM))
      (MvPolynomial.map (embRingHom hM hN ι) G) := by
    have h1 : embRingHom hM hN ι (aeval (expLiftRing (mExp (M := M)) n qM) G) =
        aeval (expLiftRing (mExp (M := N)) n (ι ∘ qM)) (MvPolynomial.map (embRingHom hM hN ι) G) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
      congr 1
      funext k
      simp only [Function.comp_apply, expLiftRing]
      split_ifs with hk
      · rfl
      · exact emb_exp ι (qM ⟨k.1 - n, by omega⟩)
    rw [← h1]
    exact emb_le hM hN ι hm_le_qM
  -- On the other hand, `G(b) = 0`, and `|G(ι ∘ qM) - G(b)| ≤ ι LG * ∑_k |u_k - v_k| < ι mVal`!
  have hGb0 : aeval (expLiftRing (mExp (M := N)) n b) (MvPolynomial.map (embRingHom hM hN ι) G) = 0 := by
    rw [hG_evalN]; exact Finset.sum_eq_zero fun i _ => by rw [hb0 i, zero_pow (by norm_num)]
  have hιq_eq : ∀ j : Fin n, (ι ∘ qM) j = (q j : N) := fun j => by
    change embRingHom hM hN ι (q j : M) = (q j : N); exact map_ratCast _ _
  have hιBbox : ι Bbox = (K : N) + mExp (K : N) := by
    dsimp only [Bbox]
    have hK : ι (K : M) = (K : N) := by change embRingHom hM hN ι (K : M) = _; exact map_natCast _ K
    rw [emb_add hM hN ι, emb_exp ι (K : M), hK]
  have hu_le : ∀ k : Fin (n + n), |expLiftRing (mExp (M := N)) n (ι ∘ qM) k| ≤ ι Bbox := by
    intro k; rw [hιBbox]; simp only [expLiftRing]; split_ifs with hk
    · have h1 : |qM ⟨k.1, hk⟩| ≤ (K : M) := hq_box ⟨k.1, hk⟩
      have h2 : |(ι ∘ qM) ⟨k.1, hk⟩| ≤ (K : N) := by
        have hle := emb_le hM hN ι h1
        have hK : ι (K : M) = (K : N) := by change embRingHom hM hN ι (K : M) = _; exact map_natCast _ K
        have habs : ι |qM ⟨k.1, hk⟩| = |(ι ∘ qM) ⟨k.1, hk⟩| := by
          by_cases h0 : 0 ≤ qM ⟨k.1, hk⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h0)]; rfl
          · push Not at h0
            rw [abs_of_neg h0, abs_of_neg (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι h0),
              emb_neg hM hN ι]; rfl
        rw [habs, hK] at hle; exact hle
      linarith [mw_exp_pos hN (K : N)]
    · rw [abs_of_pos (mw_exp_pos hN _)]
      have h1 : (ι ∘ qM) ⟨k.1 - n, by omega⟩ ≤ (K : N) := by
        have hle := emb_le hM hN ι (abs_le.mp (hq_box ⟨k.1 - n, by omega⟩)).2
        have hK : ι (K : M) = (K : N) := by change embRingHom hM hN ι (K : M) = _; exact map_natCast _ K
        rwa [hK] at hle
      have h3 := mExp_mono hN h1
      have hKn : (0 : N) ≤ (K : N) := Nat.cast_nonneg K
      linarith
  have hv_le : ∀ k : Fin (n + n), |expLiftRing (mExp (M := N)) n b k| ≤ ι Bbox := by
    intro k; rw [hιBbox]; simp only [expLiftRing]; split_ifs with hk
    · linarith [hb_le ⟨k.1, hk⟩, mw_exp_pos hN (K : N)]
    · rw [abs_of_pos (mw_exp_pos hN _)]
      have h3 := mExp_mono hN (abs_le.mp (hb_le ⟨k.1 - n, by omega⟩)).2
      have hKn : (0 : N) ≤ (K : N) := Nat.cast_nonneg K
      linarith
  have hlip := hLG (expLiftRing (mExp (M := N)) n (ι ∘ qM)) (expLiftRing (mExp (M := N)) n b) hu_le hv_le
  rw [hGb0, sub_zero] at hlip
  -- Bound `∑ k, |u k - v k| ≤ n * (1 + 2 * mExp K) / d`!
  have hsum_uv : ∑ k : Fin (n + n),
      |expLiftRing (mExp (M := N)) n (ι ∘ qM) k - expLiftRing (mExp (M := N)) n b k| ≤
      (n : N) * (1 + 2 * mExp (K : N)) / (d : N) := by
    rw [Fin.sum_univ_add]
    have hfirst : ∑ j : Fin n,
        |expLiftRing (mExp (M := N)) n (ι ∘ qM) (Fin.castAdd n j) -
         expLiftRing (mExp (M := N)) n b (Fin.castAdd n j)| ≤ (n : N) / (d : N) := by
      calc ∑ j : Fin n, |expLiftRing (mExp (M := N)) n (ι ∘ qM) (Fin.castAdd n j) -
              expLiftRing (mExp (M := N)) n b (Fin.castAdd n j)|
          = ∑ j : Fin n, |b j - (q j : N)| := Finset.sum_congr rfl fun j _ => by
              simp only [expLiftRing, Fin.val_castAdd, dif_pos j.2, hιq_eq, abs_sub_comm]
        _ ≤ ∑ _j : Fin n, ((1 : N) / (d : N)) := Finset.sum_le_sum fun j _ => hq_diff j
        _ = (n : N) / (d : N) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsecond : ∑ j : Fin n,
        |expLiftRing (mExp (M := N)) n (ι ∘ qM) (Fin.natAdd n j) -
         expLiftRing (mExp (M := N)) n b (Fin.natAdd n j)| ≤ (n : N) * (2 * mExp (K : N)) / (d : N) := by
      calc ∑ j : Fin n, |expLiftRing (mExp (M := N)) n (ι ∘ qM) (Fin.natAdd n j) -
              expLiftRing (mExp (M := N)) n b (Fin.natAdd n j)|
          = ∑ j : Fin n, |mExp ((q j : N)) - mExp (b j)| := Finset.sum_congr rfl fun j _ => by
              simp only [expLiftRing, Fin.val_natAdd, show ¬ (n + j.1 < n) by omega, dite_false]
              have hsub : n + j.1 - n = j.1 := by omega
              simp only [show (⟨n + j.1 - n, _⟩ : Fin n) = j from Fin.ext hsub, hιq_eq]
        _ ≤ ∑ _j : Fin n, (2 * mExp (K : N) / (d : N)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hfac : mExp (q j : N) - mExp (b j) = mExp (b j) * (mExp ((q j : N) - b j) - 1) := by
                have ha := m_exp_add hN (b j) ((q j : N) - b j)
                change mExp (b j + ((q j : N) - b j)) = mExp (b j) * mExp ((q j : N) - b j) at ha
                rw [add_sub_cancel] at ha; rw [ha]; ring
              rw [hfac, abs_mul, abs_of_pos (mw_exp_pos hN (b j))]
              have hhalf : |(q j : N) - b j| ≤ (2 : N)⁻¹ := by
                rw [abs_sub_comm]
                have h1 := hq_diff j
                have h2 : (1 : N) / (d : N) ≤ (2 : N)⁻¹ := by
                  rw [one_div]; exact inv_anti₀ (by norm_num) hd_ge2
                exact le_trans h1 h2
              have hexp1 := abs_mExp_sub_one_le hN hhalf
              have hmb : mExp (b j) ≤ mExp (K : N) := mExp_mono hN (abs_le.mp (hb_le j)).2
              have hdiff_j : |(q j : N) - b j| ≤ (1 : N) / (d : N) := by rw [abs_sub_comm]; exact hq_diff j
              calc mExp (b j) * |mExp ((q j : N) - b j) - 1|
                  ≤ mExp (K : N) * (2 * |(q j : N) - b j|) :=
                      mul_le_mul hmb hexp1 (abs_nonneg _) (le_of_lt (mw_exp_pos hN (K : N)))
                _ ≤ mExp (K : N) * (2 * ((1 : N) / (d : N))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_j (by norm_num))
                        (le_of_lt (mw_exp_pos hN (K : N)))
                _ = 2 * mExp (K : N) / (d : N) := by ring
        _ = (n : N) * (2 * mExp (K : N)) / (d : N) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_eq : (n : N) / (d : N) + (n : N) * (2 * mExp (K : N)) / (d : N) =
        (n : N) * (1 + 2 * mExp (K : N)) / (d : N) := by ring
    linarith
  have hLG_nn_N : (0 : N) ≤ ι LG := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hLG_nn
  have hbound1 : aeval (expLiftRing (mExp (M := N)) n (ι ∘ qM)) (MvPolynomial.map (embRingHom hM hN ι) G) ≤
      ι LG * ((n : N) * (1 + 2 * mExp (K : N)) / (d : N)) :=
    le_trans (le_abs_self _) (le_trans hlip (mul_le_mul_of_nonneg_left hsum_uv hLG_nn_N))
  have hbound2 : ι LG * ((n : N) * (1 + 2 * mExp (K : N)) / (d : N)) < ι (Ltot / (d : M)) := by
    have hιL : ι (Ltot / (d : M)) = ((n : N) * ι LG * (1 + 2 * mExp (K : N)) + 1) / (d : N) := by
      dsimp only [Ltot]
      change embRingHom hM hN ι _ = _
      rw [map_div₀, map_add, map_mul, map_mul, map_add, map_mul, map_natCast, map_natCast,
        map_one, map_ofNat]
      have hK_eq : embRingHom hM hN ι (mExp (K : M)) = mExp (K : N) := by
        change ι (mExp (K : M)) = mExp (K : N)
        rw [emb_exp ι (K : M)]
        congr 1; change embRingHom hM hN ι (K : M) = _; exact map_natCast _ K
      rw [hK_eq]; rfl
    rw [hιL]
    have hdN_pos : (0 : N) < (d : N) := Nat.cast_pos.mpr (by omega)
    have hrew : ι LG * ((n : N) * (1 + 2 * mExp (K : N)) / (d : N)) =
        ((n : N) * ι LG * (1 + 2 * mExp (K : N))) / (d : N) := by ring
    rw [hrew]
    exact (div_lt_div_iff_of_pos_right hdN_pos).mpr (lt_add_one _)
  have hbound3 : ι (Ltot / (d : M)) < ι mVal := emb_lt hM hN ι hLtot_lt
  linarith

end ArchimedeanEC

end FODecide.RealExp
