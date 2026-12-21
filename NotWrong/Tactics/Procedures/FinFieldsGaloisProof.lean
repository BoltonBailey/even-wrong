/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsPolyModel
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Correctness of Generic Trager Factorization, Primitive Element, and Splitting Fields

For any `M : CompFieldModel K F` with `[CharZero F]` and any valid factorizer `factorK` for `F[X]`,
proves:
1. `tragerNormGen_spec`: `tragerNormGen K m f` equals the field norm `∏_{α ∈ roots(m)} f^{σ_α}`.
2. `findGoodShiftGenAux_spec`: always finds a shift `s` making the Trager norm squarefree.
3. `factorPolyExtGen_spec`: factors any monic squarefree `f ∈ E[Y]` into monic irreducibles.
4. `adjoinRootPrimGen_spec`: produces an irreducible primitive element polynomial `m'` and
   embeddings `θInL'`, `βInL'` with `m(θInL') = 0`, `g(θInL', βInL') = 0`, `θ' = βInL' + s * θInL'`.
5. `splittingFieldGen_spec`: `splittingFieldGen K factorK f` constructs a finite Galois splitting
   field `L = AdjoinRoot m` of `sf`, with all `deg(sf)` distinct roots and all `[L : F]`
   Galois automorphisms `L ≃ₐ[F] L`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-- A computable factorizer `factorK` for `CompFieldModel K F` returns monic irreducible factors
whose product is the monic squarefree part of any nonzero polynomial. -/
def IsFactorizer {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) (factorK : Poly α → List (Poly α)) : Prop :=
  ∀ p : Poly α, M.PolyValid p →
    (∀ g ∈ factorK p, M.PolyValid g ∧ (M.polyToF g).Monic ∧ Irreducible (M.polyToF g)) ∧
    (M.polyToF p ≠ 0 → ((factorK p).map M.polyToF).prod = M.polyToF (polySqfreePart K p))

lemma ratFieldModel_polyToF (p : Poly RatQ) :
    ratFieldModel.polyToF p = polyToQ p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      simp only [CompFieldModel.polyToF, polyToQ, ih]
      rfl

/-- `factorPolyQ` is a valid factorizer for `ratFieldModel`. -/
theorem isFactorizer_factorPolyQ : IsFactorizer ratFieldModel factorPolyQ := by
  intro p hp
  have hfun : ratFieldModel.polyToF = polyToQ := funext ratFieldModel_polyToF
  rw [hfun]
  exact factorPolyQ_spec hp

namespace CompFieldModel

variable {α : Type} {K : CompField α} {F : Type*} [Field F] [CharZero F] (M : CompFieldModel K F)

/-! ## Section 1: Embedding & Trager Norm Specification -/

/-- Lift a root `r ∈ Ω` of `m` to a ring homomorphism `AdjoinRoot m →+* Ω`. -/
noncomputable def liftRoot {Ω : Type*} [Field Ω] (ι : F →+* Ω) (m : Polynomial F)
    (r : Ω) (hr : (m.map ι).IsRoot r) : AdjoinRoot m →+* Ω :=
  AdjoinRoot.lift ι r (by rwa [← Polynomial.eval_map])

omit [CharZero F] in
lemma liftRoot_mk {Ω : Type*} [Field Ω] (ι : F →+* Ω) (m : Polynomial F)
    (r : Ω) (hr : (m.map ι).IsRoot r) (p : Polynomial F) :
    liftRoot ι m r hr (AdjoinRoot.mk m p) = (p.map ι).eval r := by
  unfold liftRoot
  rw [AdjoinRoot.lift_mk, Polynomial.eval_map]

omit [CharZero F] in
lemma liftRoot_of {Ω : Type*} [Field Ω] (ι : F →+* Ω) (m : Polynomial F)
    (r : Ω) (hr : (m.map ι).IsRoot r) (c : F) :
    liftRoot ι m r hr (AdjoinRoot.of m c) = ι c := by
  unfold liftRoot; exact AdjoinRoot.lift_of _

omit [CharZero F] in
lemma liftRoot_root {Ω : Type*} [Field Ω] (ι : F →+* Ω) (m : Polynomial F)
    (r : Ω) (hr : (m.map ι).IsRoot r) :
    liftRoot ι m r hr (AdjoinRoot.root m) = r := by
  unfold liftRoot; exact AdjoinRoot.lift_root _

/-- Algebraic field norm of a polynomial `f ∈ (AdjoinRoot m)[Y]` over `F`, computed in an
algebraically closed extension `Ω` of `F`: `∏_{r ∈ roots(m)} f^{σ_r}(Y)`. -/
noncomputable def algPolyNorm {Ω : Type*} [Field Ω] (ι : F →+* Ω) (m : Polynomial F)
    (f : Polynomial (AdjoinRoot m)) : Polynomial Ω := by
  classical
  exact ((m.map ι).roots.attach.map fun ⟨r, hr⟩ =>
    f.map (liftRoot ι m r ((Polynomial.mem_roots
      (by intro h0; rw [h0, Polynomial.roots_zero] at hr; exact Multiset.notMem_zero r hr)).mp hr))).prod

/-- Helper: `polyC K c` is valid in `extFieldModel` and maps to `AdjoinRoot.of m (M.toF c)`. -/
lemma extValid_polyC {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] {c : α} (hc : M.valid c) :
    (M.extFieldModel m hm_v).valid (polyC K c) ∧
    (M.extFieldModel m hm_v).toF (polyC K c) = AdjoinRoot.of (M.polyToF m) (M.toF c) := by
  have hm_irred := hm_fact.out
  have hm_deg_pos : 0 < (M.polyToF m).natDegree := by
    by_contra h0; have hdeg0 : (M.polyToF m).natDegree = 0 := by omega
    exact hm_irred.not_isUnit (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact (isUnit_iff_ne_zero.mpr fun h => hm_irred.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h, map_zero])).map Polynomial.C)
  refine ⟨⟨M.polyValid_C hc, Or.inr (by rw [M.polyToF_C hc, Polynomial.natDegree_C]; exact hm_deg_pos)⟩, ?_⟩
  change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K c)) = _
  rw [M.polyToF_C hc, AdjoinRoot.mk_C]

/-- Helper: `p.map (polyC K)` is valid over `extFieldModel` and maps to `(M.polyToF p).map (AdjoinRoot.of m)`. -/
lemma extPolyToF_map_polyC {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] {p : Poly α} (hp : M.PolyValid p) :
    (M.extFieldModel m hm_v).PolyValid (p.map (polyC K)) ∧
    (M.extFieldModel m hm_v).polyToF (p.map (polyC K)) =
      (M.polyToF p).map (AdjoinRoot.of (M.polyToF m)) := by
  induction p with
  | nil => exact ⟨(M.extFieldModel m hm_v).polyValid_nil, by simp [polyToF]⟩
  | cons a rest ih =>
      have ha := hp a (by simp)
      have ⟨hrest_v, hrest_eq⟩ := ih (fun x hx => hp x (by simp [hx]))
      have ⟨ha_v, ha_eq⟩ := M.extValid_polyC hm_v ha
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hr
        · exact ha_v
        · exact hrest_v c hr
      · simp only [List.map_cons, polyToF, Polynomial.map_add, Polynomial.map_C,
          Polynomial.map_mul, Polynomial.map_X]
        rw [ha_eq, hrest_eq]

/-- Helper: `shiftByAlphaGen K m s f` shifts `Y ↦ Y - s * α` in `E[Y]`. -/
lemma shiftByAlphaGen_spec {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))]
    (s : Nat) {f : Poly (Poly α)} (hf : (M.extFieldModel m hm_v).PolyValid f) :
    let ME := M.extFieldModel m hm_v
    ME.PolyValid (shiftByAlphaGen K m s f) ∧
    ME.polyToF (shiftByAlphaGen K m s f) =
      (ME.polyToF f).comp (Polynomial.X - Polynomial.C ((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m))) := by
  set ME := M.extFieldModel m hm_v
  have hm_nz : M.polyToF m ≠ 0 := hm_fact.out.ne_zero
  unfold shiftByAlphaGen
  set negSAlpha := polyMod K [K.zero, K.neg (K.ofNat s)] m
  have hlin_raw_v : M.PolyValid [K.zero, K.neg (K.ofNat s)] := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact M.valid_zero
    · exact M.valid_neg (M.valid_ofNat s)
  have ⟨hnsa_v, ⟨q, hdiv⟩, hnsa_deg⟩ := M.polyMod_spec hlin_raw_v hm_v hm_nz
  have hnsa_ME_v : ME.valid negSAlpha := ⟨hnsa_v, hnsa_deg⟩
  have hnsa_eq : ME.toF negSAlpha = -((s : AdjoinRoot (M.polyToF m)) * AdjoinRoot.root (M.polyToF m)) := by
    change AdjoinRoot.mk (M.polyToF m) (M.polyToF negSAlpha) = _
    have hsub : M.polyToF negSAlpha = M.polyToF [K.zero, K.neg (K.ofNat s)] - q * M.polyToF m := by
      linear_combination -hdiv
    rw [hsub, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
    simp only [polyToF, M.toF_zero, M.toF_neg (M.valid_ofNat s), M.toF_ofNat, map_zero, zero_add,
      mul_zero, add_zero, map_neg, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [mul_comm, map_natCast]
    ring
  have hlin_v : ME.PolyValid [negSAlpha, (extField K m).one] := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hnsa_ME_v
    · exact ME.valid_one
  refine ⟨ME.polyValid_comp hf hlin_v, ?_⟩
  rw [ME.polyToF_comp hf hlin_v]
  congr 1
  simp only [polyToF, hnsa_eq, ME.toF_one, map_one, mul_zero, add_zero, mul_one, map_neg]
  ring

/-- **Main Specification of `tragerNormGen`**:
For monic irreducible `m ∈ F[X]` and monic `f ∈ E[Y]`, `tragerNormGen K m f` is valid, monic,
and maps to `algPolyNorm ι (M.polyToF m) (ME.polyToF f)` in any algebraically closed `Ω`! -/
theorem tragerNormGen_spec {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    {m : Poly α} (hm_v : M.PolyValid m) [hm_fact : Fact (Irreducible (M.polyToF m))]
    (hm_mon : (M.polyToF m).Monic)
    {f : Poly (Poly α)} (hf_v : (M.extFieldModel m hm_v).PolyValid f)
    (hf_mon : ((M.extFieldModel m hm_v).polyToF f).Monic) :
    M.PolyValid (tragerNormGen K m f) ∧
    (M.polyToF (tragerNormGen K m f)).Monic ∧
    (M.polyToF (tragerNormGen K m f)).map ι =
      algPolyNorm ι (M.polyToF m) ((M.extFieldModel m hm_v).polyToF f) := by
  classical
  set ME := M.extFieldModel m hm_v
  set E := AdjoinRoot (M.polyToF m)
  set dm := polyDeg K m
  set df := polyDeg (extField K m) f
  have hdm_eq : dm = (M.polyToF m).natDegree := (M.polyToF_natDegree hm_v).symm
  have hdf_eq : df = (ME.polyToF f).natDegree := (ME.polyToF_natDegree hf_v).symm
  set N_alg : Polynomial Ω := algPolyNorm ι (M.polyToF m) (ME.polyToF f)
  -- `N_alg` is monic of degree `dm * df`:
  have hsplit_m := IsAlgClosed.splits ((M.polyToF m).map ι)
  have hroots_card : ((M.polyToF m).map ι).roots.card = dm := by
    rw [← hsplit_m.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective ι.injective, hdm_eq]
  have hN_mon : N_alg.Monic := by
    unfold N_alg algPolyNorm
    have : ∀ s : Multiset (Polynomial Ω), (∀ p ∈ s, p.Monic) → s.prod.Monic := by
      intro s hs; induction s using Multiset.induction with
      | empty => exact Polynomial.monic_one
      | cons a s ih =>
          rw [Multiset.prod_cons]
          exact (hs a (by simp)).mul (ih fun p hp => hs p (by simp [hp]))
    apply this
    intro p hp
    obtain ⟨⟨r, hr⟩, _, rfl⟩ := Multiset.mem_map.mp hp
    exact hf_mon.map _
  have hN_deg : N_alg.natDegree = dm * df := by
    unfold N_alg algPolyNorm
    rw [Polynomial.natDegree_multiset_prod_of_monic _ (fun p hp => by
      obtain ⟨⟨r, hr⟩, _, rfl⟩ := Multiset.mem_map.mp hp; exact hf_mon.map _)]
    rw [Multiset.map_map]
    have hmap : Multiset.map (Polynomial.natDegree ∘ fun x : {r // r ∈ ((M.polyToF m).map ι).roots} =>
        (ME.polyToF f).map (liftRoot ι (M.polyToF m) x.1
          ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp x.2)))
        ((M.polyToF m).map ι).roots.attach =
        Multiset.map (fun _ => df) ((M.polyToF m).map ι).roots.attach := by
      apply Multiset.map_congr rfl
      intro ⟨r, hr⟩ _
      dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), hdf_eq]
    rw [hmap, Multiset.map_const', Multiset.card_attach, hroots_card, Multiset.sum_replicate,
      smul_eq_mul]
  -- Evaluate `N_alg` at `(k : Ω)` for `k ∈ 0..dm*df`:
  unfold tragerNormGen
  set degN := dm * df
  set pts : List (α × α) := (List.range (degN + 1)).map fun k =>
    let y := K.ofNat k
    let fy := polyEval (extField K m) f (polyC K y)
    (y, polyResultant K m fy)
  have hpts_len : pts.length = degN + 1 := by simp [pts]
  have hpts_v : ∀ pr ∈ pts, M.valid pr.1 ∧ M.valid pr.2 := by
    intro pr hpr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hpr
    have hy_v : M.valid (K.ofNat k) := M.valid_ofNat k
    have hcy_v : ME.valid (polyC K (K.ofNat k)) := (M.extValid_polyC hm_v hy_v).1
    have hfy_v : ME.valid (polyEval (extField K m) f (polyC K (K.ofNat k))) :=
      (ME.polyToF_eval hf_v hcy_v).2
    exact ⟨hy_v, (M.polyResultant_spec ι hm_v hfy_v.1).1⟩
  have hpts_dist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → M.toF (pts[i]).1 ≠ M.toF (pts[j]).1 := by
    intro i j hi hj hij
    simp only [pts, List.getElem_map, List.getElem_range, M.toF_ofNat]
    exact fun h => hij (Nat.cast_injective h)
  have ⟨hlag_v, hlag_deg, hlag_ev⟩ := M.lagrangeInterpGen_spec pts hpts_v hpts_dist (by omega)
  -- Show `(M.polyToF (lagrangeInterpGen K pts)).map ι = N_alg`:
  have hlag_eq : (M.polyToF (lagrangeInterpGen K pts)).map ι = N_alg := by
    set D := (M.polyToF (lagrangeInterpGen K pts)).map ι - N_alg
    suffices hD0 : D = 0 from sub_eq_zero.mp hD0
    by_contra hD_ne
    have hD_deg : D.natDegree < degN + 1 := by
      have h1 : ((M.polyToF (lagrangeInterpGen K pts)).map ι).natDegree < degN + 1 := by
        rw [Polynomial.natDegree_map_eq_of_injective ι.injective]; omega
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 (by omega))
    have hroots_D : ∀ k ∈ Finset.range (degN + 1), (k : Ω) ∈ D.roots := by
      intro k hk
      have hk_lt : k < degN + 1 := Finset.mem_range.mp hk
      rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot, Polynomial.eval_sub]
      -- LHS: `eval (k : Ω) (lagrangeInterpGen pts).map ι = ι (M.toF (pts[k]).2)`
      have hlhs : ((M.polyToF (lagrangeInterpGen K pts)).map ι).eval (k : Ω) =
          ι (M.toF (polyResultant K m (polyEval (extField K m) f (polyC K (K.ofNat k))))) := by
        have hev := hlag_ev k (by omega)
        simp only [pts, List.getElem_map, List.getElem_range, M.toF_ofNat] at hev
        have hmap_ev : ((M.polyToF (lagrangeInterpGen K pts)).map ι).eval (k : Ω) =
            ι ((M.polyToF (lagrangeInterpGen K pts)).eval (k : F)) := by
          rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro j _; simp
        rw [hmap_ev, hev]
      rw [hlhs]
      -- RHS: `N_alg.eval (k : Ω) = algResultant ι (M.polyToF m) (M.polyToF fy)`
      set fy := polyEval (extField K m) f (polyC K (K.ofNat k))
      have hcy := M.extValid_polyC hm_v (M.valid_ofNat k)
      have ⟨hfy_eval, hfy_ME_v⟩ := ME.polyToF_eval hf_v hcy.1
      rw [(M.polyResultant_spec ι hm_v hfy_ME_v.1).2]
      -- Show `algResultant ι (M.polyToF m) (M.polyToF fy) = N_alg.eval (k : Ω)`:
      have hres_eq : algResultant ι (M.polyToF m) (M.polyToF fy) = N_alg.eval (k : Ω) := by
        unfold algResultant N_alg algPolyNorm
        rw [Polynomial.eval_multiset_prod, Multiset.map_map]
        by_cases hfy0 : M.polyToF fy = 0
        · rw [if_pos (Or.inr hfy0)]
          have hfyk0 : (ME.polyToF f).eval (AdjoinRoot.of (M.polyToF m) (k : F)) = 0 := by
            rw [← M.toF_ofNat k, ← hcy.2, ← hfy_eval]
            change AdjoinRoot.mk (M.polyToF m) (M.polyToF fy) = 0
            rw [hfy0, map_zero]
          have hdm_pos : 0 < ((M.polyToF m).map ι).roots.card := by
            rw [hroots_card, hdm_eq]
            by_contra h0; have hdeg0 : (M.polyToF m).natDegree = 0 := by omega
            exact hm_fact.out.not_isUnit (by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
              exact (isUnit_iff_ne_zero.mpr fun h => hm_fact.out.ne_zero
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h, map_zero])).map Polynomial.C)
          obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hdm_pos
          symm; apply Multiset.prod_eq_zero
          refine Multiset.mem_map.mpr ⟨⟨r, hr⟩, Multiset.mem_attach _ _, ?_⟩
          dsimp only [Function.comp_apply]
          have hhr : ((M.polyToF m).map ι).IsRoot r :=
            (Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr
          have hlift := congrArg (liftRoot ι (M.polyToF m) r hhr) hfyk0
          rw [map_zero] at hlift
          have hev_map : ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r hhr)).eval (k : Ω) =
              liftRoot ι (M.polyToF m) r hhr ((ME.polyToF f).eval (AdjoinRoot.of (M.polyToF m) (k : F))) := by
            rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [map_mul, map_pow, liftRoot_of]; simp
          rw [hev_map, hlift]
        · rw [if_neg (not_or.mpr ⟨hm_mon.ne_zero, hfy0⟩), hm_mon.leadingCoeff, map_one, one_pow, one_mul]
          congr 1
          conv_lhs => rw [← Multiset.attach_map_val ((M.polyToF m).map ι).roots, Multiset.map_map]
          apply Multiset.map_congr rfl
          intro ⟨r, hr⟩ _
          dsimp only [Function.comp_apply]
          have hhr : ((M.polyToF m).map ι).IsRoot r :=
            (Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr
          rw [← liftRoot_mk ι (M.polyToF m) r hhr (M.polyToF fy)]
          change liftRoot ι (M.polyToF m) r hhr (ME.toF fy) = _
          rw [hfy_eval, hcy.2, M.toF_ofNat k, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
            Polynomial.eval_eq_sum_range, map_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [map_mul, map_pow, liftRoot_of]; simp
      rw [hres_eq, sub_self]
    have hcard_le : (Finset.range (degN + 1)).card ≤ D.roots.card := by
      haveI : CharZero Ω := charZero_of_injective_ringHom ι.injective
      have hinj : Set.InjOn (fun k : ℕ => (k : Ω)) (Finset.range (degN + 1)) :=
        fun _ _ _ _ h => Nat.cast_injective h
      set img := (Finset.range (degN + 1)).image (fun k : ℕ => (k : Ω))
      have hsub : img.val ⊆ D.roots := by
        intro x hx; rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx; exact hroots_D k hk
      calc (Finset.range (degN + 1)).card = img.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ D.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset img.nodup).mpr hsub)
    have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
    simp only [Finset.card_range] at hcard_le
    omega
  -- Since `lagrangeInterpGen K pts` is already monic, `polyMonic` doesn't change it!
  have hlag_mon : (M.polyToF (lagrangeInterpGen K pts)).Monic := by
    rw [Polynomial.Monic]
    apply ι.injective
    rw [map_one, ← Polynomial.leadingCoeff_map_of_injective ι.injective, hlag_eq, hN_mon.leadingCoeff]
  refine ⟨M.polyValid_monic hlag_v, ?_, ?_⟩
  · exact (M.polyToF_monic hlag_v hlag_mon.ne_zero).2
  · rw [(M.polyToF_monic hlag_v hlag_mon.ne_zero).1, hlag_mon.leadingCoeff, inv_one, map_one, one_mul]
    exact hlag_eq

/-! ## Section 2: Squarefree Shift Search `findGoodShiftGenAux` -/

lemma isSqfreeGen_iff {p : Poly α} (hp : M.PolyValid p) :
    isSqfreeGen K p = true ↔ M.polyToF p ≠ 0 ∧ IsCoprime (M.polyToF p) (Polynomial.derivative (M.polyToF p)) := by
  classical
  unfold isSqfreeGen
  set pt := polyTrim K p
  have hpt_v := M.polyValid_trim hp
  have hpt_eq : M.polyToF pt = M.polyToF p := M.polyToF_trim hp
  by_cases hpte : pt.isEmpty = true
  · simp only [hpte, ↓reduceIte, Bool.false_eq_true, false_iff]
    have hp0 : M.polyToF p = 0 := (M.polyToF_eq_zero_iff hp).mpr (List.isEmpty_iff.mp hpte)
    intro h; exact h.1 hp0
  · simp only [hpte, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    have hp_nz : M.polyToF p ≠ 0 := fun h0 => hpte (List.isEmpty_iff.mpr ((M.polyToF_eq_zero_iff hp).mp h0))
    have ⟨hg_v, hg_p, hg_dp, hg_max, hg_mon_fn⟩ := M.polyGcd_spec hpt_v (M.polyValid_deriv hpt_v)
    rw [M.polyToF_deriv hpt_v, hpt_eq] at hg_dp hg_max hg_mon_fn
    rw [hpt_eq] at hg_p
    have hg_mon := hg_mon_fn (Or.inl hp_nz)
    rw [← M.polyToF_natDegree hg_v]
    constructor
    · intro hdeg0
      have hg1 : M.polyToF (polyGcd K pt (polyDeriv K pt)) = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hg_mon hdeg0
      refine ⟨hp_nz, ?_⟩
      -- By `EuclideanDomain.gcd`, any common divisor divides `g = 1`!
      have hgcd_dvd : EuclideanDomain.gcd (M.polyToF p) (Polynomial.derivative (M.polyToF p)) ∣ 1 := by
        rw [← hg1]
        exact hg_max _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨ug, hug⟩ := isUnit_of_dvd_one hgcd_dvd
      refine ⟨ug.inv * EuclideanDomain.gcdA (M.polyToF p) (Polynomial.derivative (M.polyToF p)),
        ug.inv * EuclideanDomain.gcdB (M.polyToF p) (Polynomial.derivative (M.polyToF p)), ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (M.polyToF p) (Polynomial.derivative (M.polyToF p))
      calc ug.inv * EuclideanDomain.gcdA _ _ * M.polyToF p +
              ug.inv * EuclideanDomain.gcdB _ _ * Polynomial.derivative (M.polyToF p)
          = ug.inv * (M.polyToF p * EuclideanDomain.gcdA _ _ +
              Polynomial.derivative (M.polyToF p) * EuclideanDomain.gcdB _ _) := by ring
        _ = ug.inv * ug := by rw [← hbez, ← hug]
        _ = 1 := ug.inv_val
    · rintro ⟨_, hcop⟩
      have hunit : IsUnit (M.polyToF (polyGcd K pt (polyDeriv K pt))) :=
        isUnit_of_dvd_one (hcop.isUnit_of_dvd' hg_p hg_dp |> IsUnit.dvd)
      exact Polynomial.natDegree_eq_zero_of_isUnit hunit

/-- In characteristic 0, a nonzero polynomial `p ∈ F[X]` is coprime to `p'` iff its roots in an
algebraic closure `Ω` have no duplicates (`Nodup`). -/
lemma isCoprime_deriv_iff_roots_nodup {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    {p : Polynomial F} (hp_nz : p ≠ 0) :
    IsCoprime p (Polynomial.derivative p) ↔ (p.map ι).roots.Nodup := by
  classical
  have h1 : IsCoprime p (Polynomial.derivative p) ↔ p.Separable := Iff.rfl
  rw [h1, ← Polynomial.separable_map ι]
  exact (Polynomial.nodup_roots_iff_of_splits (Polynomial.map_ne_zero hp_nz)
    (IsAlgClosed.splits (p.map ι))).symm

/-- Pigeonhole theorem: for monic irreducible `m ∈ F[X]` and monic squarefree `f ∈ E[Y]`,
there exists `s < dm * df * dm * df + 2` such that `tragerNormGen K m (shiftByAlphaGen K m s f)`
is squarefree! -/
lemma exists_good_trager_shift {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {f : Poly (Poly α)} (hf_v : (M.extFieldModel m hm_v).PolyValid f)
    (hf_mon : ((M.extFieldModel m hm_v).polyToF f).Monic)
    (hf_sep : IsCoprime ((M.extFieldModel m hm_v).polyToF f)
      (Polynomial.derivative ((M.extFieldModel m hm_v).polyToF f))) :
    ∃ s < (M.polyToF m).natDegree * ((M.extFieldModel m hm_v).polyToF f).natDegree *
      (M.polyToF m).natDegree * ((M.extFieldModel m hm_v).polyToF f).natDegree + 2,
      isSqfreeGen K (tragerNormGen K m (shiftByAlphaGen K m s f)) = true := by
  classical
  set ME := M.extFieldModel m hm_v
  set Ω := AlgebraicClosure F
  set ι : F →+* Ω := algebraMap F Ω
  set dm := (M.polyToF m).natDegree
  set df := (ME.polyToF f).natDegree
  -- `m` is irreducible over `CharZero F`, hence separable, so `(m.map ι).roots` is `Nodup`:
  have hm_sep : (M.polyToF m).Separable := hm_fact.out.separable
  have hm_nodup : ((M.polyToF m).map ι).roots.Nodup :=
    (isCoprime_deriv_iff_roots_nodup ι hm_mon.ne_zero).mp hm_sep
  -- Collect all pairs `(α_i, β_{i,j})` where `α_i ∈ roots(m)` and `β_{i,j} ∈ roots(f^{σ_{α_i}})`:
  -- A shift `s : ℕ` is bad iff there exist two distinct pairs `(α₁, β₁) ≠ (α₂, β₂)` with
  -- `β₁ + s * α₁ = β₂ + s * α₂` (forcing `α₁ ≠ α₂` and `s = (β₂ - β₁) / (α₁ - α₂)`).
  set mRoots : Finset Ω := ((M.polyToF m).map ι).roots.toFinset
  have hm_card : mRoots.card = dm := by
    rw [Multiset.toFinset_card_of_nodup hm_nodup,
      ← (IsAlgClosed.splits ((M.polyToF m).map ι)).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective ι.injective]
  -- Define the finite set `S_pairs` of all `(α, β)` with `α ∈ mRoots` and `β ∈ roots(f^{σ_α})`:
  let fAt (r : Ω) : Polynomial Ω :=
    if hr : r ∈ ((M.polyToF m).map ι).roots then
      (ME.polyToF f).map (liftRoot ι (M.polyToF m) r
        ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr))
    else 1
  have hfAt_nodup : ∀ r ∈ mRoots, (fAt r).roots.Nodup := by
    intro r hr
    have hr' : r ∈ ((M.polyToF m).map ι).roots := Multiset.mem_toFinset.mp hr
    have hhr : ((M.polyToF m).map ι).IsRoot r :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr'
    simp only [fAt, dif_pos hr']
    have hsep : ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r hhr)).Separable :=
      (Polynomial.separable_map (liftRoot ι (M.polyToF m) r hhr)).mpr hf_sep
    exact (Polynomial.nodup_roots_iff_of_splits (Polynomial.map_ne_zero hf_mon.ne_zero)
      (IsAlgClosed.splits _)).mpr hsep
  have hfAt_card : ∀ r ∈ mRoots, (fAt r).roots.toFinset.card = df := by
    intro r hr
    have hr' : r ∈ ((M.polyToF m).map ι).roots := Multiset.mem_toFinset.mp hr
    rw [Multiset.toFinset_card_of_nodup (hfAt_nodup r hr)]
    simp only [fAt, dif_pos hr']
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
  set pairs : Finset (Ω × Ω) := mRoots.biUnion fun r => (fAt r).roots.toFinset.map
    ⟨fun b => (r, b), fun _ _ h => (Prod.mk.inj h).2⟩
  have hpairs_card : pairs.card ≤ dm * df := by
    calc pairs.card
        ≤ ∑ r ∈ mRoots, ((fAt r).roots.toFinset.map _).card := Finset.card_biUnion_le
      _ = ∑ r ∈ mRoots, df := Finset.sum_congr rfl fun r hr => by
          rw [Finset.card_map, hfAt_card r hr]
      _ = dm * df := by rw [Finset.sum_const, smul_eq_mul, hm_card]
  -- Set of bad shifts `s ∈ Ω`: `{(b₂ - b₁) / (a₁ - a₂) | (a₁, b₁), (a₂, b₂) ∈ pairs}`
  set badOmega : Finset Ω :=
    (pairs ×ˢ pairs).image fun p => (p.2.2 - p.1.2) / (p.1.1 - p.2.1)
  have hbad_card : badOmega.card ≤ dm * df * dm * df := by
    calc badOmega.card ≤ (pairs ×ˢ pairs).card := Finset.card_image_le
      _ = pairs.card * pairs.card := Finset.card_product _ _
      _ ≤ (dm * df) * (dm * df) := Nat.mul_le_mul hpairs_card hpairs_card
      _ = dm * df * dm * df := by ring
  -- Since `Finset.range (dm * df * dm * df + 2)` has size `> badOmega.card`, pick `s` with `(s : Ω) ∉ badOmega`!
  set bound := dm * df * dm * df + 2
  have hex_s : ∃ s ∈ Finset.range bound, (s : Ω) ∉ badOmega := by
    by_contra hall; push Not at hall
    have hsub : (Finset.range bound).image (fun s : ℕ => (s : Ω)) ⊆ badOmega := by
      intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx; exact hall s hs
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => Nat.cast_injective h), Finset.card_range] at hle
    omega
  obtain ⟨s, hs_mem, hs_good⟩ := hex_s
  refine ⟨s, Finset.mem_range.mp hs_mem, ?_⟩
  have ⟨hfs_v, hfs_eq⟩ := M.shiftByAlphaGen_spec hm_v s hf_v
  have hfs_mon : (ME.polyToF (shiftByAlphaGen K m s f)).Monic := by
    rw [hfs_eq]
    exact hf_mon.comp (Polynomial.monic_X_sub_C _) (by
      rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
  have ⟨hN_v, hN_mon, hN_map⟩ := M.tragerNormGen_spec ι hm_v hm_mon hfs_v hfs_mon
  rw [M.isSqfreeGen_iff hN_v]
  refine ⟨hN_mon.ne_zero, (isCoprime_deriv_iff_roots_nodup ι hN_mon.ne_zero).mpr ?_⟩
  rw [hN_map]
  -- Show `(algPolyNorm ι m (f(Y - s * α))).roots` is `Nodup`!
  unfold algPolyNorm
  have hzero_not_mem : (0 : Polynomial Ω) ∉ (((M.polyToF m).map ι).roots.attach.map fun ⟨r, hr⟩ =>
      (ME.polyToF (shiftByAlphaGen K m s f)).map (liftRoot ι (M.polyToF m) r
        ((Polynomial.mem_roots (by
          intro h0; rw [h0, Polynomial.roots_zero] at hr
          exact Multiset.notMem_zero r hr)).mp hr))) := by
    intro h0
    obtain ⟨⟨r, hr⟩, _, hzero⟩ := Multiset.mem_map.mp h0
    exact Polynomial.map_ne_zero hfs_mon.ne_zero hzero
  rw [Polynomial.roots_multiset_prod _ hzero_not_mem, Multiset.bind_map]
  -- Each factor `(f(Y - s*r))` has roots `(fAt r).roots.map (· + s * r)`, which is `Nodup`,
  -- and for distinct `r₁ ≠ r₂`, their shifted root sets are disjoint by `hs_good`!
  have hroots_shift : ∀ (r : Ω) (hr : r ∈ ((M.polyToF m).map ι).roots),
      ((ME.polyToF (shiftByAlphaGen K m s f)).map (liftRoot ι (M.polyToF m) r
        ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr))).roots =
      (fAt r).roots.map (fun b => b + (s : Ω) * r) := by
    intro r hr
    have hpoly_eq : (ME.polyToF (shiftByAlphaGen K m s f)).map (liftRoot ι (M.polyToF m) r
        ((Polynomial.mem_roots (Polynomial.map_ne_zero hm_mon.ne_zero)).mp hr)) =
        (fAt r).comp (Polynomial.X - Polynomial.C ((s : Ω) * r)) := by
      rw [hfs_eq, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        map_mul, map_natCast, liftRoot_root]
      simp only [fAt, dif_pos hr]
      rfl
    rw [hpoly_eq]
    have hfAt_ne : fAt r ≠ 0 := by
      simp only [fAt, dif_pos hr]; exact Polynomial.map_ne_zero hf_mon.ne_zero
    -- Roots of `P(X - c)` are `(P.roots).map (· + c)`:
    have hsplit_P := IsAlgClosed.splits (fAt r)
    have hcomp_eq : (fAt r).comp (Polynomial.X - Polynomial.C ((s : Ω) * r)) =
        ((fAt r).roots.map fun b => Polynomial.X - Polynomial.C (b + (s : Ω) * r)).prod := by
      have hfAt_mon : (fAt r).Monic := by simp only [fAt, dif_pos hr]; exact hf_mon.map _
      conv_lhs => rw [hsplit_P.eq_prod_roots, hfAt_mon.leadingCoeff, map_one, one_mul]
      rw [Polynomial.multiset_prod_comp, Multiset.map_map]
      congr 1; apply Multiset.map_congr rfl; intro b _
      simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        map_add]
      ring
    rw [hcomp_eq, Polynomial.roots_multiset_prod]
    · rw [Multiset.bind_map]
      have : ∀ x : Ω, (Polynomial.X - Polynomial.C (x + (s : Ω) * r)).roots = {x + (s : Ω) * r} :=
        fun x => Polynomial.roots_X_sub_C _
      simp_rw [this]
      rw [Multiset.bind_singleton]
    · intro h0
      obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h0
      exact Polynomial.X_sub_C_ne_zero _ hb
  -- Prove `Nodup` of `Multiset.bind` over `((M.polyToF m).map ι).roots.attach`:
  rw [Multiset.nodup_bind]
  constructor
  · intro ⟨r, hr⟩ _
    dsimp only
    rw [hroots_shift r hr]
    exact (hfAt_nodup r (Multiset.mem_toFinset.mpr hr)).map (fun _ _ h => add_right_cancel h)
  · refine (Multiset.nodup_attach.mpr hm_nodup).pairwise fun ⟨r₁, hr₁⟩ _ ⟨r₂, hr₂⟩ _ hne => ?_
    dsimp only [Function.onFun]
    rw [hroots_shift r₁ hr₁, hroots_shift r₂ hr₂, Multiset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨b₁, hb₁, rfl⟩ := Multiset.mem_map.mp hx₁
    obtain ⟨b₂, hb₂, heq⟩ := Multiset.mem_map.mp hx₂
    have hr_ne : r₁ ≠ r₂ := fun h => hne (Subtype.ext h)
    apply hs_good
    refine Finset.mem_image.mpr ⟨((r₁, b₁), (r₂, b₂)), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨r₁, Multiset.mem_toFinset.mpr hr₁,
        Finset.mem_map.mpr ⟨b₁, Multiset.mem_toFinset.mpr hb₁, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨r₂, Multiset.mem_toFinset.mpr hr₂,
        Finset.mem_map.mpr ⟨b₂, Multiset.mem_toFinset.mpr hb₂, rfl⟩⟩
    · dsimp only
      have hsub : (s : Ω) * (r₁ - r₂) = b₂ - b₁ := by linear_combination -heq
      rw [← hsub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hr_ne)]

end CompFieldModel

end FODecide.FinFields
