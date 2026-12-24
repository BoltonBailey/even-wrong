module

public import NotWrong.Tactics.Procedures.RealExpBounded

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Linear-Dependence Dimension Reduction for Khovanskii Points

This module proves `khovanskii_reduce_linDep`: if `b* ∈ N^{n+1}` is a Khovanskii point over `M`
whose coordinates satisfy a nontrivial `ℚ`-linear relation modulo `M`, then eliminating one
coordinate produces a Khovanskii point `z* ∈ N^n` over `M` such that every `b*_i` lies in
`M + span_ℚ(z*)`.

As an immediate corollary (`khovanskii_exists_linIndep`), if an unbounded Khovanskii point over `M`
exists in dimension `n`, then one exists of minimal dimension `m ≤ n` whose coordinates are
`ℚ`-linearly independent modulo `M`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section LinDepRed

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Helper: if an `(n+1) × n` matrix `B` over a field `K` has trivial right kernel
(`∀ v, B *ᵥ v = 0 → v = 0`), then some `n` rows of `B` form an invertible `n × n` matrix. -/
private lemma exists_row_submatrix_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin n) K)
    (hker : ∀ v : Fin n → K, B.mulVec v = 0 → v = 0) :
    ∃ r : Fin n → Fin (n + 1), (B.submatrix r id).det ≠ 0 := by
  classical
  -- The row space of `B` is `⊤ : Submodule K (Fin n → K)` because its orthogonal complement is `0`.
  -- Equivalently, `LinearMap.range (Bᵀ.mulVecLin) = ⊤`.
  have hsurj : Function.Surjective (Matrix.mulVecLin Bᵀ) := by
    rw [← LinearMap.range_eq_top]
    -- Use `Submodule.eq_top_of_finrank_eq` via rank-nullity on `B.mulVecLin`!
    have hinj : Function.Injective (Matrix.mulVecLin B) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      exact hker v hv
    have hrk : B.rank = n := by
      unfold Matrix.rank
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hrkT : Bᵀ.rank = n := by
      rw [Matrix.rank_transpose, hrk]
    unfold Matrix.rank at hrkT
    exact Submodule.eq_top_of_finrank_eq (by rw [hrkT, Module.finrank_fin_fun])
  -- The rows of `B` span `Fin n → K`!
  have hspan : Submodule.span K (Set.range (fun i : Fin (n + 1) => B i)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨u, hu⟩ := hsurj w
    have hw : w = ∑ i : Fin (n + 1), u i • B i := by
      ext j
      have hj := congr_fun hu j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hw]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Extract a basis of `Fin n → K` from the spanning family `fun i => B i`!
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent K (Set.range (fun i : Fin (n + 1) => B i))
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  letI : Fintype s := hs_fin.fintype
  let sFin : Finset (Fin n → K) := hs_fin.toFinset
  have hs_card : sFin.card = n := by
    have h1 := finrank_span_eq_card hs_ind
    rw [Subtype.range_coe, hs_span, hspan, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : Fintype.card { x // x ∈ s } = sFin.card := by
      rw [← Set.toFinset_card s]
      rfl
    omega
  -- Map each element of `sFin` back to an index in `Fin (n + 1)`
  let e : Fin n ≃ sFin := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  have hmem_range : ∀ k : Fin n, (e k).1 ∈ Set.range (fun i : Fin (n + 1) => B i) := fun k =>
    hs_sub (hs_fin.mem_toFinset.mp (e k).2)
  choose r hr using hmem_range
  refine ⟨r, ?_⟩
  -- The rows of `B.submatrix r id` are `fun k => B (r k) = fun k => (e k).1`, which are linearly independent!
  have hrows_ind : LinearIndependent K (fun k : Fin n => (B.submatrix r id) k) := by
    have hfun : (fun k : Fin n => (B.submatrix r id) k) =
        (fun x : s => x.1) ∘ (fun k : Fin n => ⟨(e k).1, hs_fin.mem_toFinset.mp (e k).2⟩) := by
      funext k; exact hr k
    rw [hfun]
    refine hs_ind.comp _ fun k₁ k₂ h => e.injective (Subtype.ext (congr_arg (Subtype.val : s → _) h))
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrows_ind)).ne_zero

private lemma expLiftRing_castAdd {R : Type*} (expR : R → R) (n : ℕ) (x : Fin n → R) (k : Fin n) :
    expLiftRing expR n x (Fin.castAdd n k) = x k := by
  simp [expLiftRing, k.isLt]

private lemma expLiftRing_natAdd {R : Type*} (expR : R → R) (n : ℕ) (x : Fin n → R) (k : Fin n) :
    expLiftRing expR n x (Fin.natAdd n k) = expR (x k) := by
  simp only [expLiftRing, Fin.val_natAdd]
  rw [dif_neg (by omega)]
  congr 2; ext; simp

/-- Algebraic substitution of a `ℚ`-linear relation into an exponential polynomial `P`,
clearing negative powers of `exp(z_k)` by multiplying by `W ^ P.totalDegree`. -/
private noncomputable def substExpPoly {R : Type*} [CommRing R] {n : ℕ}
    (j₀ : Fin (n + 1)) (d : ℕ) (a : Fin n → ℤ) (aPos aNeg : Fin n → ℕ) (c₀ ec₀ : R)
    (P : MvPolynomial (Fin ((n + 1) + (n + 1))) R) : MvPolynomial (Fin (n + n)) R :=
  let D := P.totalDegree
  let W : MvPolynomial (Fin (n + n)) R :=
    ∏ k : Fin n, (MvPolynomial.X (Fin.natAdd n k)) ^ (aNeg k)
  let xLin : MvPolynomial (Fin (n + n)) R :=
    MvPolynomial.C c₀ + ∑ k : Fin n, MvPolynomial.C (a k : R) * MvPolynomial.X (Fin.castAdd n k)
  let yProd : MvPolynomial (Fin (n + n)) R :=
    MvPolynomial.C ec₀ * ∏ k : Fin n, (MvPolynomial.X (Fin.natAdd n k)) ^ (aPos k)
  ∑ α ∈ P.support,
    MvPolynomial.C (P.coeff α) *
      xLin ^ (α (Fin.castAdd (n + 1) j₀)) *
      (∏ k : Fin n, (MvPolynomial.C (d : R) * MvPolynomial.X (Fin.castAdd n k)) ^
        (α (Fin.castAdd (n + 1) (j₀.succAbove k)))) *
      yProd ^ (α (Fin.natAdd (n + 1) j₀)) *
      W ^ (D - α (Fin.natAdd (n + 1) j₀)) *
      (∏ k : Fin n, ((MvPolynomial.X (Fin.natAdd n k)) ^ d) ^
        (α (Fin.natAdd (n + 1) (j₀.succAbove k))))

private lemma map_substExpPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {n : ℕ}
    (j₀ : Fin (n + 1)) (d : ℕ) (a : Fin n → ℤ) (aPos aNeg : Fin n → ℕ) (c₀ ec₀ : R)
    (P : MvPolynomial (Fin ((n + 1) + (n + 1))) R) :
    MvPolynomial.map f (substExpPoly j₀ d a aPos aNeg c₀ ec₀ P) =
      substExpPoly j₀ d a aPos aNeg (f c₀) (f ec₀) (MvPolynomial.map f P) := by
  have hsupp : (MvPolynomial.map f P).support = P.support := by
    ext α
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    constructor
    · intro h h0; exact h (by rw [h0, map_zero])
    · intro h h0; exact h (hf (h0.trans (map_zero f).symm))
  have hdeg : (MvPolynomial.map f P).totalDegree = P.totalDegree := by
    simp only [MvPolynomial.totalDegree, hsupp]
  unfold substExpPoly
  rw [hsupp, hdeg, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [map_mul, map_pow, map_prod, map_add, map_sum, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.coeff_map, map_intCast, map_natCast]

/-- Evaluation identity for `substExpPoly` at ANY `z : Fin n → F`! -/
private lemma aeval_substExpPoly {F : Type*} [Field F]
    (expF : F → F) (hexp_add : ∀ x y, expF (x + y) = expF x * expF y)
    (hexp_zero : expF 0 = 1) (hexp_pos : ∀ x, expF x ≠ 0)
    {n : ℕ} (j₀ : Fin (n + 1)) (d : ℕ) (a : Fin n → ℤ) (aPos aNeg : Fin n → ℕ)
    (ha_eq : ∀ k, a k = (aPos k : ℤ) - (aNeg k : ℤ))
    (c₀ : F) (P : MvPolynomial (Fin ((n + 1) + (n + 1))) F) (z : Fin n → F) :
    let φ : Fin (n + 1) → F := fun i =>
      if h : i = j₀ then c₀ + ∑ k : Fin n, (a k : F) * z k
      else (d : F) * z (Fin.exists_succAbove_eq h).choose
    let wVal : F := ∏ k : Fin n, (expF (z k)) ^ (aNeg k)
    aeval (expLiftRing expF n z) (substExpPoly j₀ d a aPos aNeg c₀ (expF c₀) P) =
      wVal ^ P.totalDegree * aeval (expLiftRing expF (n + 1) φ) P := by
  intro φ wVal
  have hexp_nsmul : ∀ (m : ℕ) (x : F), expF ((m : F) * x) = (expF x) ^ m := by
    intro m x; induction m with
    | zero => simp [hexp_zero]
    | succ m ih =>
        push_cast; rw [add_mul, one_mul, hexp_add, ih, pow_succ]
  have hexp_neg : ∀ x : F, expF (-x) = (expF x)⁻¹ := fun x => by
    have h1 : expF x * expF (-x) = 1 := by rw [← hexp_add, add_neg_cancel, hexp_zero]
    exact eq_inv_of_mul_eq_one_right h1
  have hexp_zsmul : ∀ (m : ℤ) (x : F), expF ((m : F) * x) = (expF x) ^ m := by
    intro m x; cases m with
    | ofNat k => rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]; exact hexp_nsmul k x
    | negSucc k =>
        rw [Int.cast_negSucc, neg_mul, hexp_neg, zpow_negSucc, hexp_nsmul]
  have hexp_sum : ∀ (S : Finset (Fin n)) (g : Fin n → F),
      expF (∑ k ∈ S, g k) = ∏ k ∈ S, expF (g k) := by
    classical
    intro S g; induction S using Finset.induction_on with
    | empty => simp [hexp_zero]
    | @insert k S hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, hexp_add, ih]
  have hφ_j₀ : φ j₀ = c₀ + ∑ k : Fin n, (a k : F) * z k := dif_pos rfl
  have hφ_succ : ∀ k : Fin n, φ (j₀.succAbove k) = (d : F) * z k := fun k => by
    dsimp only [φ]
    rw [dif_neg (Fin.succAbove_ne j₀ k)]
    congr 1
    exact congr_arg z (Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne j₀ k)).choose_spec)
  have hexp_j₀ : expF (φ j₀) * wVal = expF c₀ * ∏ k : Fin n, (expF (z k)) ^ (aPos k) := by
    rw [hφ_j₀, hexp_add, hexp_sum]
    dsimp only [wVal]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hexp_zsmul, ha_eq k, zpow_sub₀ (hexp_pos (z k)), zpow_natCast, zpow_natCast,
      div_mul_cancel₀ _ (pow_ne_zero _ (hexp_pos (z k)))]
  have hexp_succ : ∀ k : Fin n, expF (φ (j₀.succAbove k)) = (expF (z k)) ^ d := fun k => by
    rw [hφ_succ k, hexp_nsmul]
  -- Expand both sides over `α ∈ P.support`!
  unfold substExpPoly
  rw [map_sum]
  conv_rhs => arg 2; rw [MvPolynomial.as_sum P]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg_le' : α (Fin.natAdd (n + 1) j₀) ≤ P.totalDegree := by
    by_cases h0 : α (Fin.natAdd (n + 1) j₀) = 0
    · omega
    · have hmem : Fin.natAdd (n + 1) j₀ ∈ α.support := Finsupp.mem_support_iff.mpr h0
      have h1 : α (Fin.natAdd (n + 1) j₀) ≤ α.sum (fun _ e => e) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      exact le_trans h1 (Finset.le_sup (f := fun s : Fin ((n + 1) + (n + 1)) →₀ ℕ => s.sum fun _ e => e) hα)
  -- Evaluate LHS term
  simp only [map_mul, map_pow, map_prod, map_add, map_sum, aeval_C, aeval_X,
    expLiftRing_castAdd, expLiftRing_natAdd, Algebra.algebraMap_self, RingHom.id_apply]
  -- Evaluate RHS term: `monomial α (P.coeff α)`
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finsupp.prod_of_support_subset α (Finset.subset_univ α.support) _ (fun _ _ => pow_zero _)]
  rw [Fin.prod_univ_add]
  simp only [expLiftRing_castAdd, expLiftRing_natAdd]
  rw [Fin.prod_univ_succAbove _ j₀, Fin.prod_univ_succAbove _ j₀]
  simp only [hφ_succ, hexp_nsmul]
  -- Now compare! Only the `j₀` factors differ by `wVal ^ P.totalDegree`!
  have hpow_w : wVal ^ P.totalDegree = wVal ^ (α (Fin.natAdd (n + 1) j₀)) *
      wVal ^ (P.totalDegree - α (Fin.natAdd (n + 1) j₀)) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg_le']
  have hpow_y : (expF c₀ * ∏ k : Fin n, expF (z k) ^ aPos k) ^ α (Fin.natAdd (n + 1) j₀) =
      expF (φ j₀) ^ α (Fin.natAdd (n + 1) j₀) * wVal ^ α (Fin.natAdd (n + 1) j₀) := by
    rw [← mul_pow, hexp_j₀]
  rw [hpow_y, hpow_w, ← hφ_j₀]
  dsimp only [wVal]
  ring

/-- Derivative identity for `substExpPoly` at a zero `z` of `P(φ z, e^{φ z}) = 0`!
Uses `expPDerivRing` directly by applying `aeval_substExpPoly` to the formal dual-number
extension? Even simpler: differentiate the `substExpPoly` term-by-term via `expPDerivRing`! -/
private lemma aeval_expPDeriv_substExpPoly {F : Type*} [Field F]
    (expF : F → F) (hexp_add : ∀ x y, expF (x + y) = expF x * expF y)
    (hexp_zero : expF 0 = 1) (hexp_pos : ∀ x, expF x ≠ 0)
    {n : ℕ} (j₀ : Fin (n + 1)) (d : ℕ) (a : Fin n → ℤ) (aPos aNeg : Fin n → ℕ)
    (ha_eq : ∀ k, a k = (aPos k : ℤ) - (aNeg k : ℤ))
    (c₀ : F) (P : MvPolynomial (Fin ((n + 1) + (n + 1))) F) (z : Fin n → F) (l : Fin n) :
    let φ : Fin (n + 1) → F := fun i =>
      if h : i = j₀ then c₀ + ∑ k : Fin n, (a k : F) * z k
      else (d : F) * z (Fin.exists_succAbove_eq h).choose
    let wVal : F := ∏ k : Fin n, (expF (z k)) ^ (aNeg k)
    aeval (expLiftRing expF n z) (expPDerivRing n l (substExpPoly j₀ d a aPos aNeg c₀ (expF c₀) P)) =
      (P.totalDegree : F) * (aNeg l : F) * wVal ^ P.totalDegree * aeval (expLiftRing expF (n + 1) φ) P +
      wVal ^ P.totalDegree *
        ((a l : F) * aeval (expLiftRing expF (n + 1) φ) (expPDerivRing (n + 1) j₀ P) +
         (d : F) * aeval (expLiftRing expF (n + 1) φ) (expPDerivRing (n + 1) (j₀.succAbove l) P)) := by
  intro φ wVal
  -- Define the derivation `δ : MvPolynomial (Fin (n + n)) F → F` by `f ↦ aeval (expLiftRing expF n z) (expPDerivRing n l f)`!
  -- Wait: `expPDerivRing n l f = pderiv (castAdd n l) f + X (natAdd n l) * pderiv (natAdd n l) f`,
  -- which satisfies the Leibniz rule!
  let ev : MvPolynomial (Fin (n + n)) F →ₐ[F] F := aeval (expLiftRing expF n z)
  let evφ : MvPolynomial (Fin ((n + 1) + (n + 1))) F →ₐ[F] F := aeval (expLiftRing expF (n + 1) φ)
  let δ : MvPolynomial (Fin (n + n)) F → F := fun f => ev (expPDerivRing n l f)
  have hδ_add : ∀ f g, δ (f + g) = δ f + δ g := fun f g => by
    simp only [δ, expPDerivRing, map_add, mul_add]; ring
  have hδ_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → MvPolynomial (Fin (n + n)) F),
      δ (∑ i ∈ S, g i) = ∑ i ∈ S, δ (g i) := by
    classical
    intro ι S g; induction S using Finset.induction_on with
    | empty => simp [δ, expPDerivRing]
    | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hδ_add, ih]
  have hδ_mul : ∀ f g, δ (f * g) = δ f * ev g + ev f * δ g := fun f g => by
    simp only [δ, expPDerivRing, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hδ_pow : ∀ (f : MvPolynomial (Fin (n + n)) F) (m : ℕ),
      δ (f ^ m) = (m : F) * (ev f) ^ (m - 1) * δ f := by
    intro f m; induction m with
    | zero => simp only [pow_zero, δ, expPDerivRing, pderiv_one, map_zero, mul_zero, add_zero, Nat.cast_zero, zero_mul]
    | succ m ih =>
        rw [pow_succ, hδ_mul, ih, map_pow]
        cases m with
        | zero => simp only [pow_zero, Nat.zero_add, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
            Nat.cast_one, one_mul]
        | succ m =>
            simp only [Nat.add_sub_cancel]
            push_cast
            rw [pow_succ]
            ring
  have hδ_C : ∀ c : F, δ (MvPolynomial.C c) = 0 := fun c => by
    simp [δ, expPDerivRing]
  have hδ_X_cast : ∀ k : Fin n, δ (MvPolynomial.X (Fin.castAdd n k)) = if k = l then 1 else 0 := fun k => by
    simp only [δ, expPDerivRing, map_add, map_mul]
    have h2 : pderiv (Fin.natAdd n l) (MvPolynomial.X (Fin.castAdd n k) : MvPolynomial (Fin (n + n)) F) = 0 := by
      rw [pderiv_X_of_ne]; intro h; have := congr_arg Fin.val h; simp at this; omega
    rw [h2, map_zero, mul_zero, add_zero]
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, pderiv_X_self, map_one]
    · rw [if_neg hkl, pderiv_X_of_ne (fun h => hkl (Fin.ext (by simpa using congr_arg Fin.val h))), map_zero]
  have hδ_X_nat : ∀ k : Fin n, δ (MvPolynomial.X (Fin.natAdd n k)) = if k = l then expF (z l) else 0 := fun k => by
    simp only [δ, expPDerivRing, map_add, map_mul]
    have h1 : pderiv (Fin.castAdd n l) (MvPolynomial.X (Fin.natAdd n k) : MvPolynomial (Fin (n + n)) F) = 0 := by
      rw [pderiv_X_of_ne]; intro h; have := congr_arg Fin.val h; simp at this; omega
    rw [h1, map_zero, zero_add]
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, pderiv_X_self, map_one, mul_one]; dsimp only [ev]; rw [aeval_X, expLiftRing_natAdd]
    · rw [if_neg hkl, pderiv_X_of_ne (fun h => hkl (Fin.ext (by
        have := congr_arg Fin.val h; simp at this; omega))), map_zero, mul_zero]
  have hδ_prod : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (g : ι → MvPolynomial (Fin (n + n)) F),
      δ (∏ i ∈ S, g i) = ∑ i ∈ S, δ (g i) * ∏ j ∈ S.erase i, ev (g j) := by
    intro ι _ S g; induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, δ, expPDerivRing, pderiv_one, map_zero, mul_zero, add_zero]
    | @insert i S hi ih =>
        rw [Finset.prod_insert hi, hδ_mul, ih, Finset.sum_insert hi, Finset.erase_insert hi,
          map_prod, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (by simp [hi])]
        ring
  -- Compute `δ` on the 4 building blocks of `substExpPoly`!
  let W : MvPolynomial (Fin (n + n)) F := ∏ k : Fin n, (MvPolynomial.X (Fin.natAdd n k)) ^ (aNeg k)
  let xLin : MvPolynomial (Fin (n + n)) F :=
    MvPolynomial.C c₀ + ∑ k : Fin n, MvPolynomial.C (a k : F) * MvPolynomial.X (Fin.castAdd n k)
  let yProd : MvPolynomial (Fin (n + n)) F :=
    MvPolynomial.C (expF c₀) * ∏ k : Fin n, (MvPolynomial.X (Fin.natAdd n k)) ^ (aPos k)
  have hev_W : ev W = wVal := by
    dsimp only [ev, W, wVal]
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => by rw [map_pow, aeval_X, expLiftRing_natAdd]
  have hδ_W : δ W = (aNeg l : F) * wVal := by
    dsimp only [W]
    rw [hδ_prod, Finset.sum_eq_single l]
    · rw [hδ_pow, hδ_X_nat, if_pos rfl]
      simp only [ev, aeval_X, expLiftRing_natAdd]
      cases h : aNeg l with
      | zero => simp
      | succ m =>
          have hmul : (expF (z l)) ^ m * expF (z l) = (expF (z l)) ^ (m + 1) := (pow_succ _ _).symm
          have hprod : (expF (z l)) ^ (m + 1) * ∏ j ∈ Finset.univ.erase l, (expF (z j)) ^ aNeg j = wVal := by
            dsimp only [wVal]
            rw [← h, Finset.mul_prod_erase Finset.univ (fun j => (expF (z j)) ^ aNeg j) (Finset.mem_univ l)]
          calc ((m + 1 : ℕ) : F) * expF (z l) ^ (m + 1 - 1) * expF (z l) *
                ∏ j ∈ Finset.univ.erase l, aeval (expLiftRing expF n z) (X (Fin.natAdd n j) ^ aNeg j)
              = ((m + 1 : ℕ) : F) * (expF (z l) ^ m * expF (z l)) *
                ∏ j ∈ Finset.univ.erase l, expF (z j) ^ aNeg j := by
                simp only [map_pow, aeval_X, expLiftRing_natAdd, Nat.add_sub_cancel]; ring
            _ = ((m + 1 : ℕ) : F) * wVal := by rw [hmul, mul_assoc, hprod]
    · intro k _ hkl; rw [hδ_pow, hδ_X_nat, if_neg hkl, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hδ_xLin : δ xLin = (a l : F) := by
    dsimp only [xLin]
    rw [hδ_add, hδ_C, zero_add, hδ_sum, Finset.sum_eq_single l]
    · rw [hδ_mul, hδ_C, zero_mul, zero_add, hδ_X_cast, if_pos rfl]
      simp [ev]
    · intro k _ hkl; rw [hδ_mul, hδ_C, zero_mul, zero_add, hδ_X_cast, if_neg hkl, mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hδ_yProd : δ yProd = (aPos l : F) * ev yProd := by
    dsimp only [yProd]
    rw [hδ_mul, hδ_C, zero_mul, zero_add, hδ_prod, Finset.sum_eq_single l]
    · rw [hδ_pow, hδ_X_nat, if_pos rfl]
      simp only [ev, aeval_C, aeval_X, expLiftRing_natAdd, map_mul, map_prod, map_pow,
        Algebra.algebraMap_self, RingHom.id_apply]
      cases h : aPos l with
      | zero => simp
      | succ m =>
          have hmul : (expF (z l)) ^ m * expF (z l) = (expF (z l)) ^ (m + 1) := (pow_succ _ _).symm
          have hprod : (expF (z l)) ^ (m + 1) * ∏ j ∈ Finset.univ.erase l, (expF (z j)) ^ aPos j =
              ∏ j : Fin n, (expF (z j)) ^ aPos j := by
            rw [← h, Finset.mul_prod_erase Finset.univ (fun j => (expF (z j)) ^ aPos j) (Finset.mem_univ l)]
          calc expF c₀ * (((m + 1 : ℕ) : F) * expF (z l) ^ (m + 1 - 1) * expF (z l) *
                ∏ j ∈ Finset.univ.erase l, expF (z j) ^ aPos j)
              = ((m + 1 : ℕ) : F) * (expF c₀ * ((expF (z l) ^ m * expF (z l)) *
                ∏ j ∈ Finset.univ.erase l, expF (z j) ^ aPos j)) := by simp; ring
            _ = ((m + 1 : ℕ) : F) * (expF c₀ * ∏ j : Fin n, expF (z j) ^ aPos j) := by rw [hmul, hprod]
    · intro k _ hkl; rw [hδ_pow, hδ_X_nat, if_neg hkl, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  -- Auxiliary exponential identities
  have hexp_nsmul : ∀ (m : ℕ) (x : F), expF ((m : F) * x) = (expF x) ^ m := by
    intro m x; induction m with
    | zero => simp [hexp_zero]
    | succ m ih => push_cast; rw [add_mul, one_mul, hexp_add, ih, pow_succ]
  have hexp_neg : ∀ x : F, expF (-x) = (expF x)⁻¹ := fun x =>
    eq_inv_of_mul_eq_one_right (by rw [← hexp_add, add_neg_cancel, hexp_zero])
  have hexp_zsmul : ∀ (m : ℤ) (x : F), expF ((m : F) * x) = (expF x) ^ m := by
    intro m x; cases m with
    | ofNat k => rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]; exact hexp_nsmul k x
    | negSucc k => rw [Int.cast_negSucc, neg_mul, hexp_neg, zpow_negSucc, hexp_nsmul]
  have hexp_sum : ∀ (S : Finset (Fin n)) (g : Fin n → F),
      expF (∑ k ∈ S, g k) = ∏ k ∈ S, expF (g k) := by
    classical
    intro S g; induction S using Finset.induction_on with
    | empty => simp [hexp_zero]
    | @insert k S hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, hexp_add, ih]
  have hφ_j₀ : φ j₀ = c₀ + ∑ k : Fin n, (a k : F) * z k := dif_pos rfl
  have hφ_succ : ∀ k : Fin n, φ (j₀.succAbove k) = (d : F) * z k := fun k => by
    dsimp only [φ]; rw [dif_neg (Fin.succAbove_ne j₀ k)]; congr 1
    exact congr_arg z (Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne j₀ k)).choose_spec)
  have hev_xLin : ev xLin = φ j₀ := by
    rw [hφ_j₀]; simp [ev, xLin, map_add, map_sum, map_mul, expLiftRing_castAdd]
  have hev_yProd : ev yProd = expF (φ j₀) * wVal := by
    rw [hφ_j₀, hexp_add, hexp_sum]
    simp only [ev, yProd, wVal, map_mul, map_prod, map_pow, aeval_C, aeval_X, expLiftRing_natAdd,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hexp_zsmul, ha_eq k, zpow_sub₀ (hexp_pos (z k)), zpow_natCast, zpow_natCast,
      div_mul_cancel₀ _ (pow_ne_zero _ (hexp_pos (z k)))]
  have hexp_succ : ∀ k : Fin n, expF (φ (j₀.succAbove k)) = (expF (z k)) ^ d := fun k => by
    rw [hφ_succ k, hexp_nsmul]
  -- Expand LHS = `δ (substExpPoly ... P)` and RHS over `α ∈ P.support`!
  change δ (substExpPoly j₀ d a aPos aNeg c₀ (expF c₀) P) = _
  unfold substExpPoly
  dsimp only
  rw [hδ_sum]
  -- Expand RHS over `α ∈ P.support` without touching `P.totalDegree`!
  have hRHS : (P.totalDegree : F) * (aNeg l : F) * wVal ^ P.totalDegree * evφ P +
      wVal ^ P.totalDegree *
        ((a l : F) * evφ (expPDerivRing (n + 1) j₀ P) +
         (d : F) * evφ (expPDerivRing (n + 1) (j₀.succAbove l) P)) =
      ∑ α ∈ P.support,
        ((P.totalDegree : F) * (aNeg l : F) * wVal ^ P.totalDegree * evφ (MvPolynomial.monomial α (P.coeff α)) +
         wVal ^ P.totalDegree *
           ((a l : F) * evφ (expPDerivRing (n + 1) j₀ (MvPolynomial.monomial α (P.coeff α))) +
            (d : F) * evφ (expPDerivRing (n + 1) (j₀.succAbove l) (MvPolynomial.monomial α (P.coeff α))))) := by
    have h1 : evφ P = ∑ α ∈ P.support, evφ (MvPolynomial.monomial α (P.coeff α)) := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      rw [map_sum]
    have h2 : evφ (expPDerivRing (n + 1) j₀ P) =
        ∑ α ∈ P.support, evφ (expPDerivRing (n + 1) j₀ (MvPolynomial.monomial α (P.coeff α))) := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      simp only [expPDerivRing, map_sum, map_add, Finset.mul_sum, Finset.sum_add_distrib]
    have h3 : evφ (expPDerivRing (n + 1) (j₀.succAbove l) P) =
        ∑ α ∈ P.support, evφ (expPDerivRing (n + 1) (j₀.succAbove l) (MvPolynomial.monomial α (P.coeff α))) := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      simp only [expPDerivRing, map_sum, map_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [h1, h2, h3]
    simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  change _ = (P.totalDegree : F) * (aNeg l : F) * wVal ^ P.totalDegree * evφ P +
      wVal ^ P.totalDegree *
        ((a l : F) * evφ (expPDerivRing (n + 1) j₀ P) +
         (d : F) * evφ (expPDerivRing (n + 1) (j₀.succAbove l) P))
  rw [hRHS]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp only [expPDerivRing]
  have hdeg_le : α (Fin.natAdd (n + 1) j₀) ≤ P.totalDegree := by
    by_cases h0 : α (Fin.natAdd (n + 1) j₀) = 0
    · omega
    · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0))
        (Finset.le_sup (f := fun s : Fin ((n + 1) + (n + 1)) →₀ ℕ => s.sum fun _ e => e) hα)
  -- Define shorthand for the 5 factors of the `α`-term
  let e_x0 := α (Fin.castAdd (n + 1) j₀)
  let e_y0 := α (Fin.natAdd (n + 1) j₀)
  let e_xl := α (Fin.castAdd (n + 1) (j₀.succAbove l))
  let e_yl := α (Fin.natAdd (n + 1) (j₀.succAbove l))
  let F1 : MvPolynomial (Fin (n + n)) F := MvPolynomial.C (P.coeff α)
  let F2 := xLin ^ e_x0
  let F3 : MvPolynomial (Fin (n + n)) F :=
    ∏ k : Fin n, (MvPolynomial.C (d : F) * MvPolynomial.X (Fin.castAdd n k)) ^
      (α (Fin.castAdd (n + 1) (j₀.succAbove k)))
  let F4 := yProd ^ e_y0
  let F5 := W ^ (P.totalDegree - e_y0)
  let F6 : MvPolynomial (Fin (n + n)) F :=
    ∏ k : Fin n, ((MvPolynomial.X (Fin.natAdd n k)) ^ d) ^
      (α (Fin.natAdd (n + 1) (j₀.succAbove k)))
  change δ (F1 * F2 * F3 * F4 * F5 * F6) = _
  -- Compute `δ` of each factor!
  have hδ1 : δ F1 = 0 := hδ_C _
  have hδ2 : δ F2 = (e_x0 : F) * (φ j₀) ^ (e_x0 - 1) * (a l : F) := by
    dsimp only [F2]; rw [hδ_pow, hev_xLin, hδ_xLin]
  have hδ3 : δ F3 = (e_xl : F) * ((d : F) * z l) ^ (e_xl - 1) * (d : F) *
      ∏ k ∈ Finset.univ.erase l, ((d : F) * z k) ^ (α (Fin.castAdd (n + 1) (j₀.succAbove k))) := by
    dsimp only [F3]
    rw [hδ_prod, Finset.sum_eq_single l]
    · rw [hδ_pow, hδ_mul, hδ_C, zero_mul, zero_add, hδ_X_cast, if_pos rfl]
      simp only [ev, e_xl, map_mul, map_pow, aeval_C, aeval_X, expLiftRing_castAdd,
        Algebra.algebraMap_self, RingHom.id_apply, mul_one]
    · intro k _ hkl; rw [hδ_pow, hδ_mul, hδ_C, zero_mul, zero_add, hδ_X_cast, if_neg hkl, mul_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hδ4 : δ F4 = (e_y0 : F) * (aPos l : F) * (ev yProd) ^ e_y0 := by
    dsimp only [F4]; rw [hδ_pow, hδ_yProd]
    cases e_y0 with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have hδ5 : δ F5 = ((P.totalDegree - e_y0 : ℕ) : F) * (aNeg l : F) * wVal ^ (P.totalDegree - e_y0) := by
    dsimp only [F5]; rw [hδ_pow, hev_W, hδ_W]
    cases h : P.totalDegree - e_y0 with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have hδ6 : δ F6 = (e_yl : F) * (d : F) * ev F6 := by
    dsimp only [F6]
    rw [hδ_prod, Finset.sum_eq_single l]
    · rw [hδ_pow, hδ_pow, hδ_X_nat, if_pos rfl]
      simp only [ev, aeval_X, expLiftRing_natAdd, map_prod, map_pow, e_yl]
      cases h1 : α (Fin.natAdd (n + 1) (j₀.succAbove l)) with
      | zero => simp
      | succ m1 =>
          cases d with
          | zero => simp
          | succ d1 =>
              simp only [Nat.add_sub_cancel]
              have hp1 : expF (z l) ^ d1 * expF (z l) = expF (z l) ^ (d1 + 1) := (pow_succ _ _).symm
              have hp2 : (expF (z l) ^ (d1 + 1)) ^ m1 * expF (z l) ^ (d1 + 1) =
                  (expF (z l) ^ (d1 + 1)) ^ (m1 + 1) := (pow_succ _ _).symm
              have hprod : (expF (z l) ^ (d1 + 1)) ^ (m1 + 1) *
                  ∏ j ∈ Finset.univ.erase l, (expF (z j) ^ (d1 + 1)) ^ α (Fin.natAdd (n + 1) (j₀.succAbove j)) =
                  ∏ j : Fin n, (expF (z j) ^ (d1 + 1)) ^ α (Fin.natAdd (n + 1) (j₀.succAbove j)) := by
                rw [← h1, Finset.mul_prod_erase Finset.univ
                  (fun j => (expF (z j) ^ (d1 + 1)) ^ α (Fin.natAdd (n + 1) (j₀.succAbove j)))
                  (Finset.mem_univ l)]
              calc ((m1 + 1 : ℕ) : F) * (expF (z l) ^ (d1 + 1)) ^ m1 *
                    (((d1 + 1 : ℕ) : F) * expF (z l) ^ d1 * expF (z l)) *
                    ∏ j ∈ Finset.univ.erase l, (expF (z j) ^ (d1 + 1)) ^ α (Fin.natAdd (n + 1) (j₀.succAbove j))
                  = ((m1 + 1 : ℕ) : F) * ((d1 + 1 : ℕ) : F) *
                    (((expF (z l) ^ (d1 + 1)) ^ m1 * (expF (z l) ^ d1 * expF (z l))) *
                    ∏ j ∈ Finset.univ.erase l, (expF (z j) ^ (d1 + 1)) ^ α (Fin.natAdd (n + 1) (j₀.succAbove j))) := by ring
                _ = ((m1 + 1 : ℕ) : F) * ((d1 + 1 : ℕ) : F) *
                    ∏ j : Fin n, (expF (z j) ^ (d1 + 1)) ^ α (Fin.natAdd (n + 1) (j₀.succAbove j)) := by
                    rw [hp1, hp2, hprod]
    · intro k _ hkl; rw [hδ_pow, hδ_pow, hδ_X_nat, if_neg hkl, mul_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  -- Evaluate `ev` of each factor
  have hev1 : ev F1 = P.coeff α := by simp [ev, F1]
  have hev2 : ev F2 = (φ j₀) ^ e_x0 := by rw [show F2 = xLin ^ e_x0 from rfl, map_pow, hev_xLin]
  have hev3 : ev F3 = ∏ k : Fin n, (φ (j₀.succAbove k)) ^ (α (Fin.castAdd (n + 1) (j₀.succAbove k))) := by
    simp only [ev, F3, map_prod, map_pow, map_mul, aeval_C, aeval_X, expLiftRing_castAdd,
      Algebra.algebraMap_self, RingHom.id_apply, hφ_succ]
  have hev4 : ev F4 = (expF (φ j₀)) ^ e_y0 * wVal ^ e_y0 := by
    rw [show F4 = yProd ^ e_y0 from rfl, map_pow, hev_yProd, mul_pow]
  have hev5 : ev F5 = wVal ^ (P.totalDegree - e_y0) := by
    rw [show F5 = W ^ (P.totalDegree - e_y0) from rfl, map_pow, hev_W]
  have hev6 : ev F6 = ∏ k : Fin n, (expF (φ (j₀.succAbove k))) ^ (α (Fin.natAdd (n + 1) (j₀.succAbove k))) := by
    simp only [ev, F6, map_prod, map_pow, aeval_X, expLiftRing_natAdd, hexp_succ]
  -- Now expand `δ (F1 * F2 * F3 * F4 * F5 * F6)` by `hδ_mul`!
  have hδ_all : δ (F1 * F2 * F3 * F4 * F5 * F6) =
      ev F1 * δ F2 * ev F3 * ev F4 * ev F5 * ev F6 +
      ev F1 * ev F2 * δ F3 * ev F4 * ev F5 * ev F6 +
      ev F1 * ev F2 * ev F3 * δ F4 * ev F5 * ev F6 +
      ev F1 * ev F2 * ev F3 * ev F4 * δ F5 * ev F6 +
      ev F1 * ev F2 * ev F3 * ev F4 * ev F5 * δ F6 := by
    simp only [hδ_mul, hδ1, map_mul]
    ring
  rw [hδ_all]
  -- Evaluate RHS terms (`pderiv` of `monomial α (P.coeff α)` at `evφ`)!
  have hev_mon : evφ (MvPolynomial.monomial α (P.coeff α)) =
      P.coeff α * (φ j₀) ^ e_x0 * ev F3 * (expF (φ j₀)) ^ e_y0 * ev F6 := by
    simp only [evφ, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ α.support) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_add]
    simp only [expLiftRing_castAdd, expLiftRing_natAdd]
    rw [Fin.prod_univ_succAbove _ j₀, Fin.prod_univ_succAbove _ j₀, ← hev3, ← hev6]
    ring
  have hpderiv_mon : ∀ idx : Fin ((n + 1) + (n + 1)),
      evφ (pderiv idx (MvPolynomial.monomial α (P.coeff α))) =
      P.coeff α * (α idx : F) * (expLiftRing expF (n + 1) φ idx) ^ (α idx - 1) *
        ∏ j ∈ Finset.univ.erase idx, (expLiftRing expF (n + 1) φ j) ^ (α j) := by
    intro idx
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
      RingHom.id_apply]
    by_cases h0 : α idx = 0
    · simp [h0]
    · rw [Finsupp.prod_of_support_subset (α - Finsupp.single idx 1) (Finset.subset_univ _) _
        (fun _ _ => pow_zero _)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
      have hself : (α - Finsupp.single idx (1 : ℕ)) idx = α idx - 1 := by simp
      have hother : ∀ j ∈ Finset.univ.erase idx, (α - Finsupp.single idx (1 : ℕ)) j = α j := fun j hj => by
        have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne.symm, Nat.sub_zero]
      rw [hself, Finset.prod_congr rfl fun j hj => by rw [hother j hj] ]
      ring
  have hev_dx0 : evφ (pderiv (Fin.castAdd (n + 1) j₀) (MvPolynomial.monomial α (P.coeff α))) =
      P.coeff α * (e_x0 : F) * (φ j₀) ^ (e_x0 - 1) * ev F3 * (expF (φ j₀)) ^ e_y0 * ev F6 := by
    rw [hpderiv_mon, expLiftRing_castAdd]
    have hprod : ∏ j ∈ Finset.univ.erase (Fin.castAdd (n + 1) j₀), (expLiftRing expF (n + 1) φ j) ^ α j =
        ev F3 * (expF (φ j₀)) ^ e_y0 * ev F6 := by
      have hsplit : Finset.univ.erase (Fin.castAdd (n + 1) j₀) =
          (Finset.univ.image (fun k : Fin n => Fin.castAdd (n + 1) (j₀.succAbove k))) ∪
          (Finset.univ.image (Fin.natAdd (n + 1))) := by
        ext idx; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image, true_and]
        constructor
        · intro hne
          by_cases hlt : idx.1 < n + 1
          · left
            have hne' : (⟨idx.1, hlt⟩ : Fin (n + 1)) ≠ j₀ := fun heq => hne (Fin.ext (by simpa using congr_arg Fin.val heq))
            obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne'
            exact ⟨k, Fin.ext (by simp [hk])⟩
          · right
            exact ⟨⟨idx.1 - (n + 1), by omega⟩, Fin.ext (by simp; omega)⟩
        · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
          · intro h; exact Fin.succAbove_ne j₀ k (Fin.ext (by simpa using congr_arg Fin.val h))
          · intro h; have := congr_arg Fin.val h; simp at this; omega
      rw [hsplit, Finset.prod_union (by
        rw [Finset.disjoint_left]; rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k2, _, h⟩
        have := congr_arg Fin.val h; simp at this; omega)]
      rw [Finset.prod_image (fun k1 _ k2 _ h => Fin.succAbove_right_injective (Fin.ext (by simpa using congr_arg Fin.val h)))]
      rw [Finset.prod_image (fun k1 _ k2 _ h => Fin.ext (by have := congr_arg Fin.val h; simp at this; omega))]
      simp only [expLiftRing_castAdd, expLiftRing_natAdd]
      rw [Fin.prod_univ_succAbove _ j₀, ← hev3, ← hev6]; ring
    rw [hprod]; ring
  have hev_dy0 : evφ (MvPolynomial.X (Fin.natAdd (n + 1) j₀) *
      pderiv (Fin.natAdd (n + 1) j₀) (MvPolynomial.monomial α (P.coeff α))) =
      (e_y0 : F) * evφ (MvPolynomial.monomial α (P.coeff α)) := by
    rw [map_mul, aeval_X, expLiftRing_natAdd, hpderiv_mon, expLiftRing_natAdd, hev_mon]
    dsimp only [e_y0]
    cases h0 : α (Fin.natAdd (n + 1) j₀) with
    | zero => simp
    | succ m =>
        have h1 : expF (φ j₀) * (expF (φ j₀)) ^ m = (expF (φ j₀)) ^ (m + 1) := by rw [pow_succ, mul_comm]
        have hprod : (expF (φ j₀)) ^ (m + 1) *
            ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) j₀), (expLiftRing expF (n + 1) φ j) ^ α j =
            (φ j₀) ^ e_x0 * ev F3 * (expF (φ j₀)) ^ (m + 1) * ev F6 := by
          have hmul_e : (expLiftRing expF (n + 1) φ (Fin.natAdd (n + 1) j₀)) ^ α (Fin.natAdd (n + 1) j₀) *
              ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) j₀), (expLiftRing expF (n + 1) φ j) ^ α j =
              ∏ j : Fin ((n + 1) + (n + 1)), (expLiftRing expF (n + 1) φ j) ^ α j :=
            Finset.mul_prod_erase Finset.univ (fun j => expLiftRing expF (n + 1) φ j ^ α j) (Finset.mem_univ _)
          rw [expLiftRing_natAdd, h0] at hmul_e
          rw [hmul_e, Fin.prod_univ_add]
          simp only [expLiftRing_castAdd, expLiftRing_natAdd]
          rw [Fin.prod_univ_succAbove _ j₀, Fin.prod_univ_succAbove _ j₀, ← hev3, ← hev6, h0]; ring
        calc expF (φ j₀) * (P.coeff α * ((m + 1 : ℕ) : F) * expF (φ j₀) ^ (m + 1 - 1) *
              ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) j₀), expLiftRing expF (n + 1) φ j ^ α j)
            = P.coeff α * ((m + 1 : ℕ) : F) * ((expF (φ j₀) * expF (φ j₀) ^ m) *
              ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) j₀), expLiftRing expF (n + 1) φ j ^ α j) := by
              simp only [Nat.add_sub_cancel]; ring
          _ = ((m + 1 : ℕ) : F) * (P.coeff α * φ j₀ ^ e_x0 * ev F3 * expF (φ j₀) ^ (m + 1) * ev F6) := by
              rw [h1, hprod]; ring
  have hev_dxl : evφ (pderiv (Fin.castAdd (n + 1) (j₀.succAbove l)) (MvPolynomial.monomial α (P.coeff α))) =
      P.coeff α * (e_xl : F) * ((d : F) * z l) ^ (e_xl - 1) *
        (∏ k ∈ Finset.univ.erase l, ((d : F) * z k) ^ (α (Fin.castAdd (n + 1) (j₀.succAbove k)))) *
        (φ j₀) ^ e_x0 * (expF (φ j₀)) ^ e_y0 * ev F6 := by
    rw [hpderiv_mon, expLiftRing_castAdd, hφ_succ l]
    have hsplit : Finset.univ.erase (Fin.castAdd (n + 1) (j₀.succAbove l)) =
        insert (Fin.castAdd (n + 1) j₀)
          (((Finset.univ.erase l).image (fun k : Fin n => Fin.castAdd (n + 1) (j₀.succAbove k))) ∪
           (Finset.univ.image (Fin.natAdd (n + 1)))) := by
      ext idx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, true_and]
      constructor
      · intro hne
        by_cases hlt : idx.1 < n + 1
        · by_cases hj : (⟨idx.1, hlt⟩ : Fin (n + 1)) = j₀
          · left; exact Fin.ext (by simpa using congr_arg Fin.val hj)
          · right; left
            obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
            have hk_val : (j₀.succAbove k).1 = idx.1 := congr_arg Fin.val hk
            refine ⟨k, fun hkl => hne (Fin.ext (by subst hkl; exact hk_val.symm)), Fin.ext hk_val⟩
        · right; right
          exact ⟨⟨idx.1 - (n + 1), by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro (rfl | ⟨k, hkl, rfl⟩ | ⟨k, rfl⟩)
        · intro h; exact (Fin.succAbove_ne j₀ l).symm (Fin.ext (by simpa using congr_arg Fin.val h))
        · intro h; exact hkl (Fin.succAbove_right_injective (Fin.ext (by simpa using congr_arg Fin.val h)))
        · intro h; have := congr_arg Fin.val h; simp at this; omega
    rw [hsplit, Finset.prod_insert (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      rintro (⟨k, _, h⟩ | ⟨k, h⟩)
      · exact Fin.succAbove_ne j₀ k (Fin.ext (by simpa using congr_arg Fin.val h))
      · have := congr_arg Fin.val h; simp at this; omega)]
    rw [Finset.prod_union (by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨k2, _, h⟩
      have := congr_arg Fin.val h; simp at this; omega)]
    rw [Finset.prod_image (fun k1 _ k2 _ h => Fin.succAbove_right_injective (Fin.ext (by simpa using congr_arg Fin.val h)))]
    rw [Finset.prod_image (fun k1 _ k2 _ h => Fin.ext (by have := congr_arg Fin.val h; simp at this; omega))]
    simp only [expLiftRing_castAdd, expLiftRing_natAdd]
    rw [Fin.prod_univ_succAbove _ j₀, ← hev6]
    simp_rw [hφ_succ]; ring
  have hev_dyl : evφ (MvPolynomial.X (Fin.natAdd (n + 1) (j₀.succAbove l)) *
      pderiv (Fin.natAdd (n + 1) (j₀.succAbove l)) (MvPolynomial.monomial α (P.coeff α))) =
      (e_yl : F) * evφ (MvPolynomial.monomial α (P.coeff α)) := by
    rw [map_mul, aeval_X, expLiftRing_natAdd, hpderiv_mon, expLiftRing_natAdd, hev_mon]
    dsimp only [e_yl]
    cases h0 : α (Fin.natAdd (n + 1) (j₀.succAbove l)) with
    | zero => simp
    | succ m =>
        have h1 : expF (φ (j₀.succAbove l)) * (expF (φ (j₀.succAbove l))) ^ m =
            (expF (φ (j₀.succAbove l))) ^ (m + 1) := by rw [pow_succ, mul_comm]
        have hprod : (expF (φ (j₀.succAbove l))) ^ (m + 1) *
            ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) (j₀.succAbove l)), (expLiftRing expF (n + 1) φ j) ^ α j =
            (φ j₀) ^ e_x0 * ev F3 * (expF (φ j₀)) ^ e_y0 * ev F6 := by
          have hmul_e : (expLiftRing expF (n + 1) φ (Fin.natAdd (n + 1) (j₀.succAbove l))) ^
                α (Fin.natAdd (n + 1) (j₀.succAbove l)) *
              ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) (j₀.succAbove l)), (expLiftRing expF (n + 1) φ j) ^ α j =
              ∏ j : Fin ((n + 1) + (n + 1)), (expLiftRing expF (n + 1) φ j) ^ α j :=
            Finset.mul_prod_erase Finset.univ (fun j => expLiftRing expF (n + 1) φ j ^ α j) (Finset.mem_univ _)
          rw [expLiftRing_natAdd, h0] at hmul_e
          rw [hmul_e, Fin.prod_univ_add]
          simp only [expLiftRing_castAdd, expLiftRing_natAdd]
          rw [Fin.prod_univ_succAbove _ j₀, Fin.prod_univ_succAbove _ j₀, ← hev3, ← hev6]; ring
        calc expF (φ (j₀.succAbove l)) * (P.coeff α * ((m + 1 : ℕ) : F) * expF (φ (j₀.succAbove l)) ^ (m + 1 - 1) *
              ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) (j₀.succAbove l)), expLiftRing expF (n + 1) φ j ^ α j)
            = P.coeff α * ((m + 1 : ℕ) : F) * ((expF (φ (j₀.succAbove l)) * expF (φ (j₀.succAbove l)) ^ m) *
              ∏ j ∈ Finset.univ.erase (Fin.natAdd (n + 1) (j₀.succAbove l)), expLiftRing expF (n + 1) φ j ^ α j) := by
              simp only [Nat.add_sub_cancel]; ring
          _ = ((m + 1 : ℕ) : F) * (P.coeff α * φ j₀ ^ e_x0 * ev F3 * expF (φ j₀) ^ e_y0 * ev F6) := by
              rw [h1, hprod]; ring
  -- Finally, combine! Use `wVal ^ P.totalDegree = wVal ^ e_y0 * wVal ^ (P.totalDegree - e_y0)`
  -- and `(aPos l : F) - (aNeg l : F) = (a l : F)` and `((P.totalDegree - e_y0 : ℕ) : F) + (e_y0 : F) = (P.totalDegree : F)`!
  have hpow_w : wVal ^ P.totalDegree = wVal ^ e_y0 * wVal ^ (P.totalDegree - e_y0) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg_le]
  have ha_cast : (a l : F) = (aPos l : F) - (aNeg l : F) := by
    have := congr_arg (Int.cast (R := F)) (ha_eq l)
    simpa using this
  have hsub_cast : ((P.totalDegree - e_y0 : ℕ) : F) = (P.totalDegree : F) - (e_y0 : F) := by
    rw [Nat.cast_sub hdeg_le]
  rw [hδ2, hδ3, hδ4, hδ5, hδ6, hev1, hev2, hev4, hev5, hev_yProd, mul_pow,
    map_add, map_add, hev_dx0, hev_dy0, hev_dxl, hev_dyl, hev_mon,
    hpow_w, ha_cast, hsub_cast]
  ring

/-- **Linear-Dependence Reduction for Khovanskii Points**:
If `b* ∈ N^{n+1}` is a Khovanskii point over `M` whose coordinates satisfy a nontrivial `ℚ`-linear
relation modulo `M`, then there exists a Khovanskii point `z* ∈ N^n` over `M` such that every
`b*_i` lies in `M + span_ℚ(z*)`. -/
theorem khovanskii_reduce_linDep (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ}
    (bstar : Fin (n + 1) → N)
    (Q : letI := mwField hM; Fin (n + 1) → MvPolynomial (Fin ((n + 1) + (n + 1))) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin (n + 1), aeval (expLiftRing (mExp (M := N)) (n + 1) bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) (n + 1)
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    (∃ (q : Fin (n + 1) → ℚ) (m₀ : M), q ≠ 0 ∧
      ∑ i : Fin (n + 1), (q i : N) * bstar i = embRingHom hM hN ι m₀) →
    ∃ (zstar : Fin n → N) (Q' : Fin n → MvPolynomial (Fin (n + n)) M),
      (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n zstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) zstar).det ≠ 0 ∧
      (∀ i : Fin (n + 1), ∃ (c : Fin n → ℚ) (m : M),
        bstar i = embRingHom hM hN ι m + ∑ k : Fin n, (c k : N) * zstar k) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet ⟨q, m₀, hq_ne, hrel⟩
  -- Pick `j₀` with `q j₀ ≠ 0`.
  have hex_j₀ : ∃ j₀ : Fin (n + 1), q j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hq_ne (funext hall)
  obtain ⟨j₀, hqj₀⟩ := hex_j₀
  -- Define `r k = -(q (j₀.succAbove k) / q j₀)` and common denominator `d = ∏ k, (r k).den > 0`.
  let r : Fin n → ℚ := fun k => -(q (j₀.succAbove k) / q j₀)
  let d : ℕ := ∏ k : Fin n, (r k).den
  have hd_pos : 0 < d := Finset.prod_pos fun k _ => (r k).pos
  have hd_ne_Q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd_pos)
  have hd_ne_N : (d : N) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd_pos)
  let a : Fin n → ℤ := fun k => (r k).num * ((d / (r k).den : ℕ) : ℤ)
  have ha_rat : ∀ k : Fin n, (a k : ℚ) = (d : ℚ) * r k := fun k => by
    have hdvd : (r k).den ∣ d := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ k)
    have hmul : ((d / (r k).den : ℕ) : ℚ) * ((r k).den : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((r k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r k).den_nz
    dsimp only [a]
    push_cast
    conv_rhs => rw [← Rat.num_div_den (r k)]
    rw [mul_div_assoc', eq_div_iff hden_ne]
    calc ((r k).num : ℚ) * ((d / (r k).den : ℕ) : ℚ) * ((r k).den : ℚ)
        = ((r k).num : ℚ) * (((d / (r k).den : ℕ) : ℚ) * ((r k).den : ℚ)) := by ring
      _ = (d : ℚ) * ((r k).num : ℚ) := by rw [hmul]; ring
  let aPos : Fin n → ℕ := fun k => (a k).toNat
  let aNeg : Fin n → ℕ := fun k => (-a k).toNat
  have ha_eq : ∀ k : Fin n, a k = (aPos k : ℤ) - (aNeg k : ℤ) := fun k => by
    dsimp only [aPos, aNeg]; omega
  let c₀ : M := m₀ / (q j₀ : M)
  let zstar : Fin n → N := fun k => bstar (j₀.succAbove k) / (d : N)
  -- Verify `φ zstar = bstar`!
  let φ : Fin (n + 1) → N := fun i =>
    if h : i = j₀ then embRingHom hM hN ι c₀ + ∑ k : Fin n, (a k : N) * zstar k
    else (d : N) * zstar (Fin.exists_succAbove_eq h).choose
  have hφ_eq : φ = bstar := by
    funext i
    dsimp only [φ]
    split_ifs with hi
    · rw [hi]
      rw [Fin.sum_univ_succAbove _ j₀] at hrel
      have hqj₀_N : (q j₀ : N) ≠ 0 := Rat.cast_ne_zero.mpr hqj₀
      have hbc : bstar j₀ = embRingHom hM hN ι c₀ +
          ∑ k : Fin n, (r k : N) * bstar (j₀.succAbove k) := by
        have h1 : (q j₀ : N) * bstar j₀ =
            embRingHom hM hN ι m₀ - ∑ k : Fin n, (q (j₀.succAbove k) : N) * bstar (j₀.succAbove k) := by
          linarith
        have h2 : bstar j₀ = (embRingHom hM hN ι m₀ -
            ∑ k : Fin n, (q (j₀.succAbove k) : N) * bstar (j₀.succAbove k)) / (q j₀ : N) :=
          eq_div_of_mul_eq hqj₀_N (by rw [mul_comm]; exact h1)
        rw [h2, sub_div, Finset.sum_div]
        have hc₀_emb : embRingHom hM hN ι c₀ = embRingHom hM hN ι m₀ / (q j₀ : N) := by
          dsimp only [c₀]; rw [map_div₀, map_ratCast]
        rw [hc₀_emb, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [r]; push_cast; ring
      rw [hbc]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [zstar]
      have ha_N : (a k : N) = (d : N) * (r k : N) := by
        have := congr_arg (Rat.cast (K := N)) (ha_rat k)
        simpa using this
      rw [ha_N]; field_simp [hd_ne_N]
    · dsimp only [zstar]
      rw [mul_div_cancel₀ _ hd_ne_N, (Fin.exists_succAbove_eq hi).choose_spec]
  -- Define the `(n + 1)` substituted polynomials `Q̃ i := substExpPoly ... (Q i)` over `M`!
  let Qtilde : Fin (n + 1) → MvPolynomial (Fin (n + n)) M := fun i =>
    substExpPoly j₀ d a aPos aNeg c₀ (mExp c₀) (Q i)
  have hQtilde_map : ∀ i, MvPolynomial.map (embRingHom hM hN ι) (Qtilde i) =
      substExpPoly j₀ d a aPos aNeg (embRingHom hM hN ι c₀) (mExp (embRingHom hM hN ι c₀))
        (MvPolynomial.map (embRingHom hM hN ι) (Q i)) := fun i => by
    dsimp only [Qtilde]
    rw [map_substExpPoly _ (embRingHom hM hN ι).injective]
    congr 1
    exact emb_exp ι c₀
  have hQtilde_zero : ∀ i : Fin (n + 1),
      aeval (expLiftRing (mExp (M := N)) n zstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Qtilde i)) = 0 := fun i => by
    rw [hQtilde_map i, aeval_substExpPoly (mExp (M := N)) (m_exp_add hN) (m_exp_zero hN)
      (fun x => ne_of_gt (mw_exp_pos hN x)) j₀ d a aPos aNeg ha_eq (embRingHom hM hN ι c₀)]
    change _ * aeval (expLiftRing (mExp (M := N)) (n + 1) φ)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0
    rw [hφ_eq, hQ0 i, mul_zero]
  -- Compute the `(n + 1) × n` Jacobian matrix `B` of `Qtilde` at `zstar`!
  let B : Matrix (Fin (n + 1)) (Fin n) N :=
    Matrix.of fun i l =>
      aeval (expLiftRing (mExp (M := N)) n zstar)
        (expPDerivRing n l (MvPolynomial.map (embRingHom hM hN ι) (Qtilde i)))
  let wVal : N := ∏ k : Fin n, (mExp (zstar k)) ^ (aNeg k)
  have hwVal_ne : wVal ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ne_of_gt (mw_exp_pos hN (zstar k)))
  let JQ : Matrix (Fin (n + 1)) (Fin (n + 1)) N :=
    expSysJacRing (mExp (M := N)) (n + 1)
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar
  have hB_entry : ∀ i l, B i l =
      wVal ^ (MvPolynomial.map (embRingHom hM hN ι) (Q i)).totalDegree *
        ((a l : N) * JQ i j₀ + (d : N) * JQ i (j₀.succAbove l)) := fun i l => by
    dsimp only [B, Matrix.of_apply]
    rw [hQtilde_map i, aeval_expPDeriv_substExpPoly (mExp (M := N)) (m_exp_add hN) (m_exp_zero hN)
      (fun x => ne_of_gt (mw_exp_pos hN x)) j₀ d a aPos aNeg ha_eq (embRingHom hM hN ι c₀)]
    change _ * aeval (expLiftRing (mExp (M := N)) (n + 1) φ)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) +
      wVal ^ (MvPolynomial.map (embRingHom hM hN ι) (Q i)).totalDegree *
        ((a l : N) * aeval (expLiftRing (mExp (M := N)) (n + 1) φ)
          (expPDerivRing (n + 1) j₀ (MvPolynomial.map (embRingHom hM hN ι) (Q i))) +
         (d : N) * aeval (expLiftRing (mExp (M := N)) (n + 1) φ)
          (expPDerivRing (n + 1) (j₀.succAbove l) (MvPolynomial.map (embRingHom hM hN ι) (Q i)))) = _
    rw [hφ_eq, hQ0 i, mul_zero, zero_add]
    rfl
  -- Show `B` has trivial right kernel!
  have hB_ker : ∀ v : Fin n → N, B.mulVec v = 0 → v = 0 := by
    intro v hv
    -- Define `u : Fin (n + 1) → N` by `u j₀ = ∑ l, a l * v l`, `u (j₀.succAbove l) = d * v l`.
    let u : Fin (n + 1) → N := fun m =>
      if h : m = j₀ then ∑ l : Fin n, (a l : N) * v l
      else (d : N) * v (Fin.exists_succAbove_eq h).choose
    have hJQu : JQ.mulVec u = 0 := by
      ext i
      have hvi : (B.mulVec v) i = 0 := congr_fun hv i
      simp only [Matrix.mulVec, dotProduct] at hvi ⊢
      have hpow_ne : wVal ^ (MvPolynomial.map (embRingHom hM hN ι) (Q i)).totalDegree ≠ 0 :=
        pow_ne_zero _ hwVal_ne
      have hsum : ∑ l : Fin n, B i l * v l =
          wVal ^ (MvPolynomial.map (embRingHom hM hN ι) (Q i)).totalDegree *
            ∑ m : Fin (n + 1), JQ i m * u m := by
        rw [Fin.sum_univ_succAbove _ j₀]
        have hu0 : u j₀ = ∑ l : Fin n, (a l : N) * v l := dif_pos rfl
        have hu_s : ∀ l : Fin n, u (j₀.succAbove l) = (d : N) * v l := fun l => by
          dsimp only [u]; rw [dif_neg (Fin.succAbove_ne j₀ l)]; congr 1
          exact congr_arg v (Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne j₀ l)).choose_spec)
        rw [hu0]
        simp_rw [hu_s, hB_entry]
        rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsum] at hvi
      exact (mul_eq_zero.mp hvi).resolve_left hpow_ne
    -- Since `JQ.det ≠ 0`, `u = 0`, hence `d * v l = 0`, hence `v l = 0`!
    have hu0 : u = 0 := by
      have hmul : JQ⁻¹ *ᵥ (JQ *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul JQ (isUnit_iff_ne_zero.mpr hJdet),
          Matrix.one_mulVec]
      rw [← hmul, hJQu, Matrix.mulVec_zero]
    funext l
    have hl : u (j₀.succAbove l) = 0 := congr_fun hu0 (j₀.succAbove l)
    dsimp only [u] at hl
    rw [dif_neg (Fin.succAbove_ne j₀ l)] at hl
    have hch : (Fin.exists_succAbove_eq (Fin.succAbove_ne j₀ l)).choose = l :=
      Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne j₀ l)).choose_spec
    rw [hch] at hl
    exact (mul_eq_zero.mp hl).resolve_left hd_ne_N
  -- Extract `n` rows of `B` with nonzero determinant!
  obtain ⟨rows, hrows_det⟩ := exists_row_submatrix_det_ne_zero B hB_ker
  refine ⟨zstar, fun i => Qtilde (rows i), fun i => hQtilde_zero (rows i), ?_, ?_⟩
  · -- Jacobian of `fun i => Qtilde (rows i)` at `zstar` is `B.submatrix rows id`!
    have hjac_eq : expSysJacRing (mExp (M := N)) n
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Qtilde (rows i))) zstar =
        B.submatrix rows id := by
      ext i l; rfl
    rw [hjac_eq]; exact hrows_det
  · -- Every `bstar i` lies in `M + span_ℚ(zstar)`!
    intro i
    have hi_eq := congr_fun hφ_eq.symm i
    dsimp only [φ] at hi_eq
    split_ifs at hi_eq with h
    · refine ⟨fun k => (a k : ℚ), c₀, ?_⟩
      simpa using hi_eq
    · let k₀ : Fin n := (Fin.exists_succAbove_eq h).choose
      refine ⟨fun k => if k = k₀ then (d : ℚ) else 0, 0, ?_⟩
      rw [map_zero, zero_add, Finset.sum_eq_single k₀]
      · simpa [k₀] using hi_eq
      · intro k _ hkne; simp [hkne]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot

end LinDepRed

end FODecide.RealExp
