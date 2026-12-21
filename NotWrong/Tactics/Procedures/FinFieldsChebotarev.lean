/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsHasseWeil

/-!
# General Constant-Field Function Field Chebotarev & Effective Ostrowski

Two key theorems for Galois Stratification over finite fields:
1. `function_field_chebotarev_curves_constField`: extends `function_field_chebotarev_curves` to
   the case where `f(X, Y) ∈ k[X][Y]` is NOT geometrically irreducible over `k`, having a
   geometrically irreducible factor `f₁ ∈ K̄[X][Y]` with normal geometric Galois subgroup `H ⊴ G`,
   and target `τ₀ ∈ G` lying in the Frobenius coset `H * τ₀` of the constant field.
2. `effective_ostrowski_hensel`: if a monic `F(X, Z) ∈ R[X][Z]` (over a subring `R` with a
   homomorphism `φ : R →+* K̄` into an algebraically closed field `K̄`) has `n` distinct roots
   `r₁, …, rₙ` at `a₀` whose Hensel lifts `β₁, …, βₙ ∈ R⟦T⟧` modulo `T^{D+1}` have nonzero
   division remainders `R_I = F(T + a₀, Z) %ₘ g_I(T, Z)` for every proper nonempty subset `I`,
   and `φ` keeps the roots distinct and keeps every `R_I` nonzero, then `φ(F)` is **irreducible**
   in `K̄[X][Z]`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial Matrix

noncomputable section

/-- Truncate a power series `p ∈ PowerSeries K` to a polynomial of degree `< m` in `K[X]`. -/
def truncPSPoly {K : Type*} [CommRing K] (m : ℕ) (p : PowerSeries K) : K[X] :=
  ∑ k ∈ Finset.range m, Polynomial.C (PowerSeries.coeff k p) * Polynomial.X ^ k

/-- **Effective Ostrowski via Hensel Lifting**:
Let `K` be a field, `F ∈ K[X][Z]` be monic of `Z`-degree `n ≥ 1` and `X`-degree `≤ D`, and
suppose `F(0, Z) = ∏ i : Fin n, (Z - C (r i))` with `r : Fin n → K` injective. Let
`β : Fin n → PowerSeries K` be the Hensel lifts of `r i` (`(F.map coeToPowerSeries).eval (β i) = 0`,
`constantCoeff (β i) = r i`).
If for EVERY proper nonempty subset `I : Finset (Fin n)` (`1 ≤ I.card < n`), the monic polynomial
`g_I := ∑ j ∈ range (I.card + 1), C (truncPSPoly (D + 1) ((∏ i ∈ I, (Z - C (β i))).coeff j)) * Z^j`
does NOT divide `F` in `K[X][Z]`, then `F` is **irreducible** in `K[X][Z]`! -/
theorem effective_ostrowski_hensel {K : Type*} [Field K] [DecidableEq K]
    (F : K[X][X]) (n D : ℕ) (hn : 1 ≤ n)
    (hF_mon : F.Monic) (hF_deg : F.natDegree = n) (hF_x : hasXDegLe F D)
    (r : Fin n → K) (hr_inj : Function.Injective r)
    (β : Fin n → PowerSeries K)
    (hβ0 : ∀ i, PowerSeries.constantCoeff (β i) = r i)
    (hβ_root : ∀ i, (F.map Polynomial.coeToPowerSeries.ringHom).eval (β i) = 0)
    (hno_div : ∀ I : Finset (Fin n), 1 ≤ I.card → I.card < n →
      ¬ (∑ j ∈ Finset.range (I.card + 1),
          Polynomial.C (truncPSPoly (D + 1) ((∏ i ∈ I, (Polynomial.X - Polynomial.C (β i))).coeff j)) *
          Polynomial.X ^ j) ∣ F) :
    Irreducible F := by
  classical
  -- Pass to `K[X][Z]` irreducibility: since `F` is monic of degree `n ≥ 1`, if `F` is reducible
  -- then `F = G * H` with `G, H` monic of `Z`-degrees `1 ≤ deg G < n`!
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hunit
    have hdeg0 : F.natDegree = 0 := by
      -- A unit in `K[X][Z]` has degree `0` (since `K[X]` is a domain):
      obtain ⟨u, hu⟩ := hunit
      have h1 : F * u.inv = 1 := by rw [← hu]; exact u.val_inv
      have hne1 : F ≠ 0 := hF_mon.ne_zero
      have hne2 : (u.inv : K[X][X]) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
      have hdeg := congr_arg Polynomial.natDegree h1
      rw [Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_one] at hdeg
      omega
    omega
  · intro G H hF_eq
    -- Since `F = G * H` is monic and `K[X]` is a domain, `G.leadingCoeff * H.leadingCoeff = 1`,
    -- so `G.leadingCoeff` and `H.leadingCoeff` are nonzero constants in `K`!
    have hG_ne : G ≠ 0 := fun h0 => hF_mon.ne_zero (by rw [hF_eq, h0, zero_mul])
    have hH_ne : H ≠ 0 := fun h0 => hF_mon.ne_zero (by rw [hF_eq, h0, mul_zero])
    have hlc : G.leadingCoeff * H.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hF_eq, hF_mon.leadingCoeff]
    have hG_lc_unit : IsUnit G.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨H.leadingCoeff, hlc⟩
    have hH_lc_unit : IsUnit H.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨G.leadingCoeff, by rw [mul_comm]; exact hlc⟩
    -- If `G.natDegree = 0`, then `G = C G.leadingCoeff` is a unit!
    by_cases hG0 : G.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hG0, ← hG0, ← Polynomial.leadingCoeff]
      exact hG_lc_unit.map (Polynomial.C : K[X] →+* K[X][X])
    -- If `H.natDegree = 0`, then `H = C H.leadingCoeff` is a unit!
    by_cases hH0 : H.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hH0, ← hH0, ← Polynomial.leadingCoeff]
      exact hH_lc_unit.map (Polynomial.C : K[X] →+* K[X][X])
    -- Otherwise `1 ≤ G.natDegree < n` and `1 ≤ H.natDegree < n`!
    -- Scale `G` and `H` to be monic: `G' = C uG.inv * G`, `H' = C uH.inv * H`, with `F = G' * H'`!
    exfalso
    obtain ⟨uG, huG⟩ := hG_lc_unit
    obtain ⟨uH, huH⟩ := hH_lc_unit
    let G' : K[X][X] := Polynomial.C uG.inv * G
    let H' : K[X][X] := Polynomial.C uH.inv * H
    have huG_inv_ne : uG.inv ≠ 0 := Units.ne_zero uG⁻¹
    have huH_inv_ne : uH.inv ≠ 0 := Units.ne_zero uH⁻¹
    have hG'_mon : G'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← huG]
      exact uG.inv_val
    have hH'_mon : H'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← huH]
      exact uH.inv_val
    have hF_eq' : F = G' * H' := by
      have hu_mul : uG.inv * uH.inv = 1 := by
        apply mul_left_cancel₀ (show (uG : K[X]) * (uH : K[X]) ≠ 0 from by rw [huG, huH, hlc]; exact one_ne_zero)
        calc ((uG : K[X]) * uH) * (uG.inv * uH.inv)
            = ((uG : K[X]) * uG.inv) * ((uH : K[X]) * uH.inv) := by ring
          _ = 1 * 1 := by rw [uG.val_inv, uH.val_inv]
          _ = (uG : K[X]) * uH * 1 := by rw [huG, huH, hlc]
      dsimp only [G', H']
      calc F = G * H := hF_eq
        _ = Polynomial.C (uG.inv * uH.inv) * (G * H) := by rw [hu_mul, map_one, one_mul]
        _ = (Polynomial.C uG.inv * G) * (Polynomial.C uH.inv * H) := by
            rw [map_mul]; ring
    have hG'_deg_pos : 1 ≤ G'.natDegree := by
      have : G'.natDegree = G.natDegree := Polynomial.natDegree_C_mul huG_inv_ne
      omega
    have hH'_deg_pos : 1 ≤ H'.natDegree := by
      have : H'.natDegree = H.natDegree := Polynomial.natDegree_C_mul huH_inv_ne
      omega
    have hdeg_sum : G'.natDegree + H'.natDegree = n := by
      rw [← hG'_mon.natDegree_mul hH'_mon, ← hF_eq', hF_deg]
    -- Step 1: Every coefficient of `G'` has `X`-degree `≤ D` (since `F = G' * H'` has `hasXDegLe F D`
    -- and both `G', H'` are monic in `Z`!).
    -- Proof: let `dG = max_j deg_X(G'.coeff j)`. If `dG > D`, pick the LARGEST `j` with `deg_X(G'.coeff j) = dG`
    -- and the LARGEST `l` with `deg_X(H'.coeff l) = dH := max_l deg_X(H'.coeff l)`; then
    -- `(G' * H').coeff (j + l)` has `X`-degree `dG + dH ≥ dG > D`, contradicting `hasXDegLe F D`!
    have hG'_x : hasXDegLe G' D := by
      by_contra hnot
      simp only [hasXDegLe, not_forall, not_le] at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let dG := (Finset.range (G'.natDegree + 1)).sup fun j => (G'.coeff j).natDegree
      let dH := (Finset.range (H'.natDegree + 1)).sup fun l => (H'.coeff l).natDegree
      have hj₀_le : j₀ ≤ G'.natDegree := by
        by_contra hgt
        have h0 : G'.coeff j₀ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, Polynomial.natDegree_zero] at hj₀; omega
      have hdG_gt : D < dG := lt_of_lt_of_le hj₀
        (Finset.le_sup (f := fun j => (G'.coeff j).natDegree) (Finset.mem_range.mpr (by omega)))
      have hSG_ne : (Finset.range (G'.natDegree + 1) |>.filter fun j => (G'.coeff j).natDegree = dG).Nonempty := by
        obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (G'.natDegree + 1))
          ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j => (G'.coeff j).natDegree)
        exact ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hj_eq.symm⟩⟩
      have hSH_ne : (Finset.range (H'.natDegree + 1) |>.filter fun l => (H'.coeff l).natDegree = dH).Nonempty := by
        obtain ⟨l, hl_mem, hl_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (H'.natDegree + 1))
          ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun l => (H'.coeff l).natDegree)
        exact ⟨l, Finset.mem_filter.mpr ⟨hl_mem, hl_eq.symm⟩⟩
      let jM := (Finset.range (G'.natDegree + 1) |>.filter fun j => (G'.coeff j).natDegree = dG).max' hSG_ne
      let lM := (Finset.range (H'.natDegree + 1) |>.filter fun l => (H'.coeff l).natDegree = dH).max' hSH_ne
      have hjM_eq : (G'.coeff jM).natDegree = dG := (Finset.mem_filter.mp (Finset.max'_mem _ hSG_ne)).2
      have hlM_eq : (H'.coeff lM).natDegree = dH := (Finset.mem_filter.mp (Finset.max'_mem _ hSH_ne)).2
      have hjM_ne : G'.coeff jM ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hjM_eq; omega
      have hlM_ne : H'.coeff lM ≠ 0 := by
        by_cases hdH0 : dH = 0
        · -- `H'` is monic, so `H'.coeff H'.natDegree = 1 ≠ 0` has `natDegree = 0 = dH`, hence `lM = H'.natDegree`!
          have hlM_ge : H'.natDegree ≤ lM := Finset.le_max' _ _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by rw [hH'_mon.coeff_natDegree, Polynomial.natDegree_one, hdH0]⟩)
          have hlM_le : lM ≤ H'.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Finset.mem_filter.mp (Finset.max'_mem _ hSH_ne)).1)
          have hlM_top : lM = H'.natDegree := le_antisymm hlM_le hlM_ge
          rw [hlM_top, hH'_mon.coeff_natDegree]; exact one_ne_zero
        · intro h0; rw [h0, Polynomial.natDegree_zero] at hlM_eq; omega
      -- Compute `((G' * H').coeff (jM + lM)).coeff (dG + dH)`:
      have hcoeff_top : ((G' * H').coeff (jM + lM)).coeff (dG + dH) =
          (G'.coeff jM).coeff dG * (H'.coeff lM).coeff dH := by
        rw [Polynomial.coeff_mul]
        have hcsum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → K[X]),
            (∑ p ∈ s, g p).coeff (dG + dH) = ∑ p ∈ s, (g p).coeff (dG + dH) := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
        rw [hcsum, Finset.sum_eq_single (jM, lM)]
        · rw [← hjM_eq, ← hlM_eq, ← Polynomial.leadingCoeff, ← Polynomial.leadingCoeff,
            ← Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff,
            Polynomial.natDegree_mul hjM_ne hlM_ne]
        · intro pq hpq hne
          have hsum := Finset.mem_antidiagonal.mp hpq
          by_cases hzero : G'.coeff pq.1 = 0 ∨ H'.coeff pq.2 = 0
          · rcases hzero with h0 | h0 <;> simp [h0]
          push Not at hzero
          have hpq1_le : pq.1 ≤ G'.natDegree := by
            by_contra hgt; exact hzero.1 (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
          have hpq2_le : pq.2 ≤ H'.natDegree := by
            by_contra hgt; exact hzero.2 (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
          have hlt : (G'.coeff pq.1 * H'.coeff pq.2).natDegree < dG + dH := by
            have h1 : (G'.coeff pq.1).natDegree ≤ dG :=
              Finset.le_sup (f := fun j => (G'.coeff j).natDegree) (Finset.mem_range.mpr (by omega))
            have h2 : (H'.coeff pq.2).natDegree ≤ dH :=
              Finset.le_sup (f := fun l => (H'.coeff l).natDegree) (Finset.mem_range.mpr (by omega))
            have hstrict : (G'.coeff pq.1).natDegree < dG ∨ (H'.coeff pq.2).natDegree < dH := by
              by_cases hgt1 : jM < pq.1
              · left
                by_contra hge
                have heq : (G'.coeff pq.1).natDegree = dG := le_antisymm h1 (not_lt.mp hge)
                have hleM : pq.1 ≤ jM := Finset.le_max' _ pq.1 (Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), heq⟩)
                omega
              · right
                have hgt2 : lM < pq.2 := by
                  have : pq.1 ≠ jM := fun h1' => hne (Prod.ext h1' (by omega))
                  omega
                by_contra hge
                have heq : (H'.coeff pq.2).natDegree = dH := le_antisymm h2 (not_lt.mp hge)
                have hleM : pq.2 ≤ lM := Finset.le_max' _ pq.2 (Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), heq⟩)
                omega
            exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        · intro habs
          have hmem : (jM, lM) ∈ Finset.antidiagonal (jM + lM) := by
            rw [Finset.mem_antidiagonal]
          exact absurd hmem habs
      have htop_ne : ((G' * H').coeff (jM + lM)).coeff (dG + dH) ≠ 0 := by
        rw [hcoeff_top]
        exact mul_ne_zero (by rw [← hjM_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hjM_ne)
          (by rw [← hlM_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hlM_ne)
      have hle_D : ((G' * H').coeff (jM + lM)).natDegree ≤ D := by
        rw [← hF_eq']; exact hF_x (jM + lM)
      exact htop_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    -- Step 2: Map `F = G' * H'` into `PowerSeries K [Z]` via `toPS : K[X] →+* PowerSeries K`!
    let toPS : K[X] →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
    have hF_ps_prod : F.map toPS = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) := by
      let Q : (PowerSeries K)[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))
      have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hQ_deg : Q.natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]; simp
      have hQ_dvd : Q ∣ F.map toPS := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro i _ j _ hne
          have hu : IsUnit (β j - β i) := by
            rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hβ0, hβ0]
            exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hr_inj h).symm)
          obtain ⟨u, hu'⟩ := hu
          refine ⟨Polynomial.C u.inv, -Polynomial.C u.inv, ?_⟩
          calc Polynomial.C u.inv * (Polynomial.X - Polynomial.C (β i)) +
                  -Polynomial.C u.inv * (Polynomial.X - Polynomial.C (β j))
              = Polynomial.C u.inv * Polynomial.C (β j - β i) := by
                rw [map_sub]; ring
            _ = Polynomial.C (u.inv * u) := by rw [← map_mul, hu']
            _ = 1 := by rw [u.inv_val, map_one]
        · intro i _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          exact hβ_root i
      obtain ⟨rQ, hrQ⟩ := hQ_dvd
      have hFps_mon : (F.map toPS).Monic := hF_mon.map toPS
      have hrQ_mon : rQ.Monic := by
        rw [hrQ] at hFps_mon; exact Polynomial.Monic.of_mul_monic_left hQ_mon hFps_mon
      have hrQ_deg : rQ.natDegree = 0 := by
        have := congr_arg Polynomial.natDegree hrQ
        rw [hF_mon.natDegree_map, hF_deg, hQ_mon.natDegree_mul hrQ_mon, hQ_deg] at this; omega
      rw [hrQ, Polynomial.eq_one_of_monic_natDegree_zero hrQ_mon hrQ_deg, mul_one]
    -- Step 3: Since `(G'.map toPS) * (H'.map toPS) = ∏ i, (Z - C (β i))` and `β i` are pairwise
    -- distinct mod `T`, `G'.map toPS = ∏ i ∈ I, (Z - C (β i))` for `I = {i | (G'.map toPS).eval (β i) = 0}`!
    let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (G'.map toPS).eval (β i) = 0
    have hG'_ps_eq : G'.map toPS = ∏ i ∈ I, (Polynomial.X - Polynomial.C (β i)) := by
      -- For every `i`, `0 = (F.map toPS).eval (β i) = (G'.map toPS).eval (β i) * (H'.map toPS).eval (β i)`.
      -- Since `PowerSeries K` is a domain, either `i ∈ I` or `(H'.map toPS).eval (β i) = 0`!
      let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (H'.map toPS).eval (β i) = 0
      have hcop : ∀ i j : Fin n, i ≠ j →
          IsCoprime (Polynomial.X - Polynomial.C (β i)) (Polynomial.X - Polynomial.C (β j)) := by
        intro i j hne
        have hu : IsUnit (β j - β i) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hβ0, hβ0]
          exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hr_inj h).symm)
        obtain ⟨u, hu'⟩ := hu
        refine ⟨Polynomial.C u.inv, -Polynomial.C u.inv, ?_⟩
        calc Polynomial.C u.inv * (Polynomial.X - Polynomial.C (β i)) +
                -Polynomial.C u.inv * (Polynomial.X - Polynomial.C (β j))
            = Polynomial.C u.inv * Polynomial.C (β j - β i) := by rw [map_sub]; ring
          _ = Polynomial.C (u.inv * u) := by rw [← map_mul, hu']
          _ = 1 := by rw [u.inv_val, map_one]
      have hQI_dvd : (∏ i ∈ I, (Polynomial.X - Polynomial.C (β i))) ∣ G'.map toPS := by
        refine Finset.prod_dvd_of_coprime (fun i _ j _ hne => hcop i j hne) fun i hi => ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp hi).2
      have hQJ_dvd : (∏ i ∈ J, (Polynomial.X - Polynomial.C (β i))) ∣ H'.map toPS := by
        refine Finset.prod_dvd_of_coprime (fun i _ j _ hne => hcop i j hne) fun i hi => ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp hi).2
      have hunion : I ∪ J = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, I, J]
        have h0 : (G'.map toPS).eval (β i) * (H'.map toPS).eval (β i) = 0 := by
          rw [← Polynomial.eval_mul, ← Polynomial.map_mul, ← hF_eq', hF_ps_prod, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        exact mul_eq_zero.mp h0
      have hI_le : I.card ≤ G'.natDegree := by
        have h1 := Polynomial.natDegree_le_of_dvd hQI_dvd (hG'_mon.map toPS).ne_zero
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _),
          hG'_mon.natDegree_map] at h1
        simpa using h1
      have hJ_le : J.card ≤ H'.natDegree := by
        have h1 := Polynomial.natDegree_le_of_dvd hQJ_dvd (hH'_mon.map toPS).ne_zero
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _),
          hH'_mon.natDegree_map] at h1
        simpa using h1
      have hsum_ge : n ≤ I.card + J.card := by
        have h1 : (Finset.univ : Finset (Fin n)).card ≤ (I ∪ J).card := by rw [hunion]
        rw [Finset.card_univ, Fintype.card_fin] at h1
        exact le_trans h1 (Finset.card_union_le I J)
      have hI_eq : I.card = G'.natDegree := by omega
      obtain ⟨rI, hrI⟩ := hQI_dvd
      have hQI_mon : (∏ i ∈ I, (Polynomial.X - Polynomial.C (β i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hrI_mon : rI.Monic := by
        have h1 := hG'_mon.map toPS; rw [hrI] at h1
        exact Polynomial.Monic.of_mul_monic_left hQI_mon h1
      have hrI_deg : rI.natDegree = 0 := by
        have := congr_arg Polynomial.natDegree hrI
        rw [hG'_mon.natDegree_map, hQI_mon.natDegree_mul hrI_mon,
          Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)] at this
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at this
        omega
      rw [hrI, Polynomial.eq_one_of_monic_natDegree_zero hrI_mon hrI_deg, mul_one]
    have hI_card : I.card = G'.natDegree := by
      have := congr_arg Polynomial.natDegree hG'_ps_eq
      rw [hG'_mon.natDegree_map,
        Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)] at this
      simpa using this.symm
    -- Step 4: Since `hasXDegLe G' D`, `truncPS (D + 1) (toPS (G'.coeff j)) = G'.coeff j`,
    -- so `G'` equals `∑ j ∈ range (I.card + 1), C (truncPS (D + 1) ((∏ i ∈ I, ...).coeff j)) * Z^j`,
    -- contradicting `hno_div I`!
    have hG'_eq_trunc : G' = ∑ j ∈ Finset.range (I.card + 1),
        Polynomial.C (truncPSPoly (D + 1) ((∏ i ∈ I, (Polynomial.X - Polynomial.C (β i))).coeff j)) *
        Polynomial.X ^ j := by
      apply Polynomial.ext; intro j
      have hcsum : ∀ (s : Finset ℕ) (g : ℕ → K[X][X]),
          (∑ k ∈ s, g k).coeff j = ∑ k ∈ s, (g k).coeff j := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hcsum]
      by_cases hj : j < I.card + 1
      · rw [Finset.sum_eq_single j]
        · conv_rhs =>
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
              ← hG'_ps_eq, Polynomial.coeff_map]
          -- `truncPSPoly (D + 1) (toPS (G'.coeff j)) = G'.coeff j` since `(G'.coeff j).natDegree ≤ D`!
          apply Polynomial.ext; intro t
          dsimp only [truncPSPoly]
          have hcsum2 : ∀ (s : Finset ℕ) (g : ℕ → K[X]),
              (∑ k ∈ s, g k).coeff t = ∑ k ∈ s, (g k).coeff t := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
          rw [hcsum2]
          by_cases ht : t < D + 1
          · rw [Finset.sum_eq_single t]
            · simp [toPS, Polynomial.coeff_coe]
            · intro k _ hkt; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkt]
            · intro habs; exact absurd (Finset.mem_range.mpr ht) habs
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG'_x j) (by omega))
            · intro k hk
              have hkt : k ≠ t := by have := Finset.mem_range.mp hk; omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkt]
        · intro k _ hkj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
        · intro habs; exact absurd (Finset.mem_range.mpr hj) habs
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro k hk
          have hkj : k ≠ j := by have := Finset.mem_range.mp hk; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
    exact hno_div I (by omega) (by omega) ⟨H', by rw [← hG'_eq_trunc, hF_eq']⟩

/-- **General Constant-Field Function Field Chebotarev for Curves over `𝔽_q`**:
Extends `function_field_chebotarev_curves` to the case where `f(X, Y) ∈ k[X][Y]` is NOT
geometrically irreducible over `k`, having a geometrically irreducible factor `f₁ ∈ K̄[X][Y]`
of `Y`-degree `m_H = |H|` for a normal subgroup `H ⊴ G`, and target `τ₀ ∈ G` lying in the
Frobenius coset `H * τ₀` of the constant field. -/
theorem function_field_chebotarev_curves_constField {k G : Type*} [Field k] [Fintype k]
    [Group G] [Fintype G]
    (f : k[X][X]) (n d W_G : ℕ) (hd : 1 ≤ d)
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n)
    (c D_bad : k[X]) (hc_ne : c ≠ 0) (hD_ne : D_bad ≠ 0)
    (P : G → k[X][X]) (hP_wt : ∀ g : G, hasWtLe d (P g) W_G)
    (hact_root : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      ∀ g : G, evalXY f (algebraMap k _ a)
        (evalXY (P g) (algebraMap k _ a) b / algebraMap k _ (c.eval a)) = 0)
    (hact_one : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      evalXY (P 1) (algebraMap k _ a) b / algebraMap k _ (c.eval a) = b)
    (hact_mul : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      ∀ g h : G,
        evalXY (P (g * h)) (algebraMap k _ a) b / algebraMap k _ (c.eval a) =
        evalXY (P h) (algebraMap k _ a)
          (evalXY (P g) (algebraMap k _ a) b / algebraMap k _ (c.eval a)) /
          algebraMap k _ (c.eval a))
    (hact_inj : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b : AlgebraicClosure k), evalXY f (algebraMap k _ a) b = 0 →
      Function.Injective fun g : G =>
        evalXY (P g) (algebraMap k _ a) b / algebraMap k _ (c.eval a))
    -- Normal geometric subgroup `H ⊴ G` and geometrically irreducible factor `f₁` of degree `m_H = |H|`:
    (H : Subgroup G) [H.Normal] [Fintype H] (m_H : ℕ) (hmH : 1 ≤ m_H)
    (hcardH : Fintype.card H = m_H)
    (f₁ : (AlgebraicClosure k)[X][X])
    (hf1_mon : f₁.Monic) (hf1_deg : f₁.natDegree = m_H) (hf1_x : hasXDegLe f₁ d)
    (hf1_irred : Irreducible f₁)
    (hf1_fiber : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∃ b₁ : AlgebraicClosure k,
        evalXY f (algebraMap k _ a) b₁ = 0 ∧
        f₁.map (Polynomial.evalRingHom (algebraMap k _ a)) =
          ∏ h : H, (Polynomial.X - Polynomial.C
            (evalXY (P h.1) (algebraMap k _ a) b₁ / algebraMap k _ (c.eval a))))
    (τ₀ : G)
    (hcoset : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
      ∀ (b₁ : AlgebraicClosure k),
        evalXY f (algebraMap k _ a) b₁ = 0 →
        (f₁.map (Polynomial.evalRingHom (algebraMap k _ a))).eval b₁ = 0 →
        ∃ h_a : H, b₁ ^ (Fintype.card k) =
          evalXY (P (h_a.1 * τ₀)) (algebraMap k _ a) b₁ / algebraMap k _ (c.eval a))
    (hq : chebotarevCurveThreshold m_H d W_G (D_bad.natDegree + c.natDegree) < Fintype.card k) :
    ∃ (a : k) (b : AlgebraicClosure k),
      D_bad.eval a ≠ 0 ∧ c.eval a ≠ 0 ∧
      evalXY f (algebraMap k _ a) b = 0 ∧
      b ^ (Fintype.card k) =
        evalXY (P τ₀) (algebraMap k _ a) b / algebraMap k _ (c.eval a) := by
  classical
  let q := Fintype.card k
  let K := AlgebraicClosure k
  let iK : k →+* K := algebraMap k K
  let iKX : k[X] →+* K[X] := Polynomial.mapRingHom iK
  let d_bad := D_bad.natDegree + c.natDegree
  let d_tw := m_H * (W_G + (m_H - 1) * d) + 1
  have hq_step : stepanovThreshold m_H d_tw < q :=
    lt_of_le_of_lt (le_max_left _ _) hq
  have hq_n2 : m_H ^ 2 + d_tw + d_bad + 1 < q :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hq_count : 2 * m_H * (d_bad + 2 * m_H ^ 3 * d_tw) + 1 < q :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  obtain ⟨frobQ, _, _, hfrobQ_eq, hfrobQ_k, _, _⟩ := exists_frobQ_and_subfield (k := k) 1 le_rfl
  let act (a : k) (g : G) (b : K) : K :=
    evalXY (P g) (iK a) b / iK (c.eval a)
  have hevalXY_map : ∀ (h : k[X][X]) (a : k) (b : K),
      evalXY h (iK a) b = ((h.map iKX).map (Polynomial.evalRingHom (iK a))).eval b := by
    intro h a b
    dsimp only [evalXY]
    rw [Polynomial.eval_map, Polynomial.eval₂_map]
    congr 1; apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_eval₂RingHom,
      iKX, Polynomial.coe_mapRingHom]
    exact (Polynomial.eval_map (f := iK) (x := iK a) (p := p)).symm
  have hevalXY_frobQ : ∀ (h : k[X][X]) (a : k) (b : K),
      (evalXY h (iK a) b) ^ q = evalXY h (iK a) (b ^ q) := by
    intro h a b
    rw [← hfrobQ_eq, ← hfrobQ_eq]
    dsimp only [evalXY]
    rw [Polynomial.hom_eval₂]
    congr 1; apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext hfrobQ_k
    · exact hfrobQ_k a
  -- Base bad locus `S_bad_base`:
  let S_bad_base : Finset k := Finset.univ.filter fun a : k => D_bad.eval a = 0 ∨ c.eval a = 0
  have hS_bad_base_card : S_bad_base.card ≤ d_bad := by
    have hsub : S_bad_base ⊆ D_bad.roots.toFinset ∪ c.roots.toFinset := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with h1 | h2
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr h1))
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc_ne).mpr h2))
    calc S_bad_base.card
        ≤ (D_bad.roots.toFinset ∪ c.roots.toFinset).card := Finset.card_le_card hsub
      _ ≤ D_bad.roots.toFinset.card + c.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ D_bad.roots.card + c.roots.card :=
          add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
      _ ≤ D_bad.natDegree + c.natDegree :=
          add_le_add (Polynomial.card_roots' _) (Polynomial.card_roots' _)
  have ha0_exists : ∃ a₀ : k, D_bad.eval a₀ ≠ 0 ∧ c.eval a₀ ≠ 0 := by
    have hlt : S_bad_base.card < (Finset.univ : Finset k).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [S_bad_base, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at ha₀
    exact ⟨a₀, ha₀.1, ha₀.2⟩
  obtain ⟨a₀, hDa₀, hca₀⟩ := ha0_exists
  obtain ⟨b₀, hb₀_f, hb₀_prod⟩ := hf1_fiber a₀ hDa₀ hca₀
  -- **CORE CONSTRUCTION**: For each `h : H`, set `τ := h.1 * τ₀` and twist `f₁` (degree `m_H`!)!
  have htwist_exists : ∀ h : H,
      ∃ (g_h0 : k[X][X]) (D_h : k[X]),
        g_h0.Monic ∧ g_h0.natDegree = m_H ∧ hasXDegLe g_h0 d_tw ∧
        Irreducible (g_h0.map iKX) ∧ ¬ g_h0 ∣ Polynomial.derivative g_h0 ∧
        D_h ≠ 0 ∧ D_h.natDegree ≤ 2 * m_H ^ 2 * d_tw ∧
        (∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 → D_h.eval a ≠ 0 →
          ∀ (b₁ : K), evalXY f (iK a) b₁ = 0 →
          f₁.map (Polynomial.evalRingHom (iK a)) =
            ∏ σ : H, (Polynomial.X - Polynomial.C (act a σ.1 b₁)) →
          (Finset.univ.filter fun z : k =>
            evalXY g_h0 a z = 0 ∧ evalXY (Polynomial.derivative g_h0) a z ≠ 0).card =
          (Finset.univ.filter fun σ : H =>
            (act a σ.1 b₁) ^ q = act a (h.1 * τ₀) (act a σ.1 b₁)).card) := by
    intro h
    let τ : G := h.1 * τ₀
    let m := orderOf τ
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (orderOf_pos τ)
    have hτm : τ ^ m = 1 := pow_orderOf_eq_one τ
    obtain ⟨_, k_m, hk_m_fin, _, _, hkm_mem, hkm_card⟩ :=
      exists_frobQ_and_subfield (k := k) m hm_pos
    letI : Fintype k_m := hk_m_fin
    let k_to_km : k →+* k_m :=
      { toFun := fun x => ⟨iK x, (hkm_mem (iK x)).mpr (by
          have hpow : ∀ t : ℕ, (iK x) ^ (q ^ t) = iK x := by
            intro t; induction t with
            | zero => simp
            | succ t ih => rw [pow_succ, pow_mul, ih, ← map_pow, FiniteField.pow_card]
          exact hpow m)⟩
        map_one' := Subtype.ext (map_one iK)
        map_mul' := fun x y => Subtype.ext (map_mul iK x y)
        map_zero' := Subtype.ext (map_zero iK)
        map_add' := fun x y => Subtype.ext (map_add iK x y) }
    letI : Algebra k k_m := k_to_km.toAlgebra
    let Z_of (u : k_m) : K[X][X] :=
      ∑ r : Fin m, Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) * (P (τ ^ r.1)).map iKX
    -- Find `u ∈ k_m` such that `σ ↦ evalXY (Z_of u) (iK a₀) (act a₀ σ.1 b₀)` is INJECTIVE on `H`!
    have hu_exists : ∃ u : k_m,
        Function.Injective fun σ : H => evalXY (Z_of u) (iK a₀) (act a₀ σ.1 b₀) := by
      let bad_pair (p : H × H) : Finset k_m :=
        if p.1 = p.2 then ∅
        else Finset.univ.filter fun u : k_m =>
          evalXY (Z_of u) (iK a₀) (act a₀ p.1.1 b₀) = evalXY (Z_of u) (iK a₀) (act a₀ p.2.1 b₀)
      have hbad_card : ∀ p : H × H, (bad_pair p).card ≤ q ^ (m - 1) := by
        intro ⟨σ₁, σ₂⟩
        dsimp only [bad_pair]
        split_ifs with h12
        · simp
        · let w : Fin m → K := fun r =>
            evalXY (P (τ ^ r.1)) (iK a₀) (act a₀ σ₁.1 b₀) -
              evalXY (P (τ ^ r.1)) (iK a₀) (act a₀ σ₂.1 b₀)
          have hw_ne : w ≠ 0 := by
            intro hw0
            have h0 := congr_fun hw0 ⟨0, hm_pos⟩
            simp only [w, pow_zero, Pi.zero_apply, sub_eq_zero] at h0
            have hdiv : act a₀ 1 (act a₀ σ₁.1 b₀) = act a₀ 1 (act a₀ σ₂.1 b₀) := by
              dsimp only [act]; rw [h0]
            have h1 := hact_one a₀ hDa₀ hca₀ (act a₀ σ₁.1 b₀) (hact_root a₀ hDa₀ hca₀ b₀ hb₀_f σ₁.1)
            have h2 := hact_one a₀ hDa₀ hca₀ (act a₀ σ₂.1 b₀) (hact_root a₀ hDa₀ hca₀ b₀ hb₀_f σ₂.1)
            have hdiv' : act a₀ σ₁.1 b₀ = act a₀ σ₂.1 b₀ := by
              calc act a₀ σ₁.1 b₀ = act a₀ 1 (act a₀ σ₁.1 b₀) := h1.symm
                _ = act a₀ 1 (act a₀ σ₂.1 b₀) := hdiv
                _ = act a₀ σ₂.1 b₀ := h2
            exact h12 (Subtype.ext (hact_inj a₀ hDa₀ hca₀ b₀ hb₀_f hdiv'))
          have hsub : (Finset.univ.filter fun u : k_m =>
              evalXY (Z_of u) (iK a₀) (act a₀ σ₁.1 b₀) =
              evalXY (Z_of u) (iK a₀) (act a₀ σ₂.1 b₀)) ⊆
              (Finset.univ.filter fun u : k_m =>
                ∑ r : Fin m, (algebraMap k_m K u) ^ (q ^ r.1) * w r = 0) := by
            intro u hu
            have heq := (Finset.mem_filter.mp hu).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            have hev_Z : ∀ b' : K, evalXY (Z_of u) (iK a₀) b' =
                ∑ r : Fin m, (u.1 : K) ^ (q ^ r.1) * evalXY (P (τ ^ r.1)) (iK a₀) b' := by
              intro b'
              dsimp only [Z_of, evalXY]
              change Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K K) (iK a₀)) b'
                (∑ r : Fin m, Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) * (P (τ ^ r.1)).map iKX) = _
              rw [map_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
                Polynomial.eval₂_map]
              congr 1; congr 1
              apply RingHom.ext; intro p
              simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, iKX,
                Polynomial.coe_mapRingHom]
              change Polynomial.eval₂ (RingHom.id K) (iK a₀) (p.map iK) = Polynomial.eval₂ iK (iK a₀) p
              rw [Polynomial.eval₂_map]; rfl
            rw [hev_Z, hev_Z] at heq
            simp only [w, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
            exact heq
          exact le_trans (Finset.card_le_card hsub) (card_frobenius_kernel_le m hm_pos w hw_ne)
      let bad_all : Finset k_m := Finset.univ.biUnion bad_pair
      have hbad_all_card : bad_all.card < (Finset.univ : Finset k_m).card := by
        calc bad_all.card
            ≤ ∑ p : H × H, (bad_pair p).card := Finset.card_biUnion_le
          _ ≤ ∑ _p : H × H, q ^ (m - 1) := Finset.sum_le_sum fun p _ => hbad_card p
          _ = m_H ^ 2 * q ^ (m - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcardH, smul_eq_mul, sq]
          _ < q * q ^ (m - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos Fintype.card_pos _)
          _ = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
          _ = (Finset.univ : Finset k_m).card := by rw [Finset.card_univ, hkm_card]
      obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_all_card
      refine ⟨u, fun σ₁ σ₂ heq => ?_⟩
      by_contra hne
      apply hu_not
      rw [Finset.mem_biUnion]
      refine ⟨(σ₁, σ₂), Finset.mem_univ _, ?_⟩
      simp [bad_pair, hne, heq]
    obtain ⟨u, hu_inj⟩ := hu_exists
    -- Define `g_h := (multMatrixR f₁ m_H Z_u).charpoly ∈ K[X][Z]` (degree `m_H`!)
    let Z_u : K[X][X] := Z_of u
    let g_h : K[X][X] := (multMatrixR f₁ m_H Z_u).charpoly
    have hgh_mon : g_h.Monic := Matrix.charpoly_monic _
    have hgh_deg : g_h.natDegree = m_H := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hgh_eval : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
        ∀ (b₁ : K), evalXY f (iK a) b₁ = 0 →
        f₁.map (Polynomial.evalRingHom (iK a)) =
          ∏ σ : H, (Polynomial.X - Polynomial.C (act a σ.1 b₁)) →
        g_h.map (Polynomial.evalRingHom (iK a)) =
          ∏ σ : H, (Polynomial.X - Polynomial.C (evalXY Z_u (iK a) (act a σ.1 b₁))) := by
      intro a hDa hca b₁ hb₁ hprod
      dsimp only [g_h]
      rw [← Matrix.charpoly_map]
      have hM_ev : (multMatrixR f₁ m_H Z_u).map (Polynomial.evalRingHom (iK a)) =
          multMatrixR (f₁.map (Polynomial.evalRingHom (iK a))) m_H
            (Z_u.map (Polynomial.evalRingHom (iK a))) :=
        multMatrix_map_eq (Polynomial.evalRingHom (iK a)) hf1_mon
      rw [hM_ev]
      let eH : Fin m_H ≃ H := (Fintype.equivFinOfCardEq hcardH).symm
      have hprod_fin : f₁.map (Polynomial.evalRingHom (iK a)) =
          ∏ i : Fin m_H, (Polynomial.X - Polynomial.C (act a (eH i).1 b₁)) := by
        rw [hprod]
        exact (Equiv.prod_comp eH fun σ : H => Polynomial.X - Polynomial.C (act a σ.1 b₁)).symm
      rw [charpoly_multMatrixR_eq_prod (hf1_mon.map _)
        (by rw [hf1_mon.natDegree_map, hf1_deg]) (fun i => act a (eH i).1 b₁) hprod_fin]
      rw [Equiv.prod_comp eH fun σ : H =>
        Polynomial.X - Polynomial.C ((Z_u.map (Polynomial.evalRingHom (iK a))).eval (act a σ.1 b₁))]
      refine Finset.prod_congr rfl fun σ _ => ?_
      congr 2; dsimp only [evalXY]; rw [Polynomial.eval_map]; rfl
    -- Frobenius action on `evalXY Z_u (iK a) (act a σ.1 b₁)` when `b₁^q = act a (h_a * τ₀) b₁`:
    -- `(h_a * τ₀) * σ * (h * τ₀)⁻¹ = h_a * (τ₀ * σ * τ₀⁻¹) * h⁻¹ ∈ H` by normality of `H`!
    have hZ_frob : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
        ∀ (b₁ : K), evalXY f (iK a) b₁ = 0 →
        ∀ (h_a : H), b₁ ^ q = act a (h_a.1 * τ₀) b₁ →
        ∀ σ : H, (evalXY Z_u (iK a) (act a σ.1 b₁)) ^ q =
          evalXY Z_u (iK a) (act a ((h_a.1 * τ₀) * σ.1 * τ⁻¹) b₁) := by
      intro a hDa hca b₁ hb₁ h_a hfrob_a σ
      have hev_Z : ∀ b' : K, evalXY Z_u (iK a) b' =
          ∑ r : Fin m, (u.1 : K) ^ (q ^ r.1) * evalXY (P (τ ^ r.1)) (iK a) b' := by
        intro b'
        dsimp only [Z_u, Z_of, evalXY]
        change Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K K) (iK a)) b'
          (∑ r : Fin m, Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) * (P (τ ^ r.1)).map iKX) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_map]
        congr 1; congr 1
        apply RingHom.ext; intro p
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, iKX,
          Polynomial.coe_mapRingHom]
        change Polynomial.eval₂ (RingHom.id K) (iK a) (p.map iK) = Polynomial.eval₂ iK (iK a) p
        rw [Polynomial.eval₂_map]; rfl
      rw [hev_Z, hev_Z, ← hfrobQ_eq, map_sum]
      let shift : Fin m ≃ Fin m :=
        { toFun := fun r => ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun r => ⟨(r.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun r => by
            ext; dsimp
            by_cases h1 : r.1 + 1 < m
            · rw [Nat.mod_eq_of_lt h1, show r.1 + 1 + m - 1 = r.1 + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
            · have hr : r.1 + 1 = m := by omega
              rw [hr, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          right_inv := fun r => by
            ext; dsimp
            by_cases h1 : r.1 = 0
            · rw [h1, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                show m - 1 + 1 = m by omega, Nat.mod_self]
            · have hr_lt : r.1 - 1 < m := by omega
              rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hr_lt, show r.1 - 1 + 1 = r.1 by omega,
                Nat.mod_eq_of_lt r.2] }
      rw [← Equiv.sum_comp shift.symm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, hfrobQ_eq, hfrobQ_eq, ← pow_mul, ← pow_succ, hevalXY_frobQ]
      have hu_pow : (u.1 : K) ^ (q ^ ((shift.symm r).1 + 1)) = (u.1 : K) ^ (q ^ r.1) := by
        by_cases hr0 : r.1 = 0
        · have h1 : (shift.symm r).1 + 1 = m := by
            simp only [shift, Equiv.coe_fn_symm_mk, hr0, zero_add]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, hr0, pow_zero, pow_one, (hkm_mem u.1).mp u.2]
        · have h1 : (shift.symm r).1 + 1 = r.1 := by
            simp only [shift, Equiv.coe_fn_symm_mk]
            rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1]
      have hact_q : (act a σ.1 b₁) ^ q = act a ((h_a.1 * τ₀) * σ.1) b₁ := by
        dsimp only [act]
        rw [div_pow, hevalXY_frobQ, show iK (c.eval a) ^ q = iK (c.eval a) from
          (hfrobQ_eq _).symm.trans (hfrobQ_k _), hfrob_a]
        exact (hact_mul a hDa hca b₁ hb₁ (h_a.1 * τ₀) σ.1).symm
      have hτ_shift : τ ^ (shift.symm r).1 = τ⁻¹ * τ ^ r.1 := by
        by_cases hr0 : r.1 = 0
        · have h1 : (shift.symm r).1 = m - 1 := by
            simp only [shift, Equiv.coe_fn_symm_mk, hr0, zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, hr0, pow_zero, mul_one]
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_add_cancel hm_pos, hτm]
        · have h1 : (shift.symm r).1 + 1 = r.1 := by
            simp only [shift, Equiv.coe_fn_symm_mk]
            rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          rw [← h1, pow_succ', inv_mul_cancel_left]
      have hP_eq_val : evalXY (P (τ ^ (shift.symm r).1)) (iK a) ((act a σ.1 b₁) ^ q) =
          evalXY (P (τ ^ r.1)) (iK a) (act a ((h_a.1 * τ₀) * σ.1 * τ⁻¹) b₁) := by
        have hcaK : iK (c.eval a) ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ iK.injective
          (mem_nonZeroDivisors_of_ne_zero hca)
        rw [hact_q]
        apply mul_right_cancel₀ (inv_ne_zero hcaK)
        rw [← div_eq_mul_inv, ← div_eq_mul_inv]
        have h1 := hact_mul a hDa hca b₁ hb₁ ((h_a.1 * τ₀) * σ.1) (τ ^ (shift.symm r).1)
        have h2 := hact_mul a hDa hca b₁ hb₁ ((h_a.1 * τ₀) * σ.1 * τ⁻¹) (τ ^ r.1)
        dsimp only [act] at h1 h2 ⊢
        rw [← h1, ← h2, hτ_shift]
        simp only [mul_assoc]
      rw [hu_pow, hP_eq_val]
    -- `X`-degree bound on `g_h`:
    have hZ_wt : hasWtLe d Z_u W_G := by
      intro j hj
      have hcsum : ∀ (s : Finset (Fin m)) (g : Fin m → K[X][X]),
          (∑ r ∈ s, g r).coeff j = ∑ r ∈ s, (g r).coeff j := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      dsimp only [Z_u, Z_of]; rw [hcsum]
      by_cases hjd : j * d ≤ W_G
      · have hle : (∑ r : Fin m, (Polynomial.C (Polynomial.C ((u.1 : K) ^ (q ^ r.1))) *
            (P (τ ^ r.1)).map iKX).coeff j).natDegree ≤ W_G - j * d := by
          refine natDegree_sum_le Finset.univ _ _ fun r _ => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
          by_cases hpr : (P (τ ^ r.1)).coeff j = 0
          · simp [hpr]
          · have hwt := hP_wt (τ ^ r.1) j hpr
            dsimp only [iKX, Polynomial.coe_mapRingHom]
            have h1 := le_trans
              (natDegree_C_mul_le ((u.1 : K) ^ (q ^ r.1)) (((P (τ ^ r.1)).coeff j).map iK))
              (Polynomial.natDegree_map_le (f := iK))
            omega
        omega
      · exfalso; apply hj
        dsimp only [Z_u, Z_of]; rw [hcsum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
        have hpr : (P (τ ^ r.1)).coeff j = 0 := by
          by_contra hne; have := hP_wt (τ ^ r.1) j hne; omega
        simp [hpr]
    have hM_deg : ∀ i j : Fin m_H, (multMatrix f₁ m_H Z_u i j).natDegree ≤ W_G + (m_H - 1) * d :=
      multMatrix_natDegree_le hf1_mon hf1_deg hf1_x hZ_wt
    have hgh_x : hasXDegLe g_h (m_H * (W_G + (m_H - 1) * d)) := by
      let B := W_G + (m_H - 1) * d
      have hterm_deg : ∀ (σ : Equiv.Perm (Fin m_H)) (k : ℕ),
          ((∏ i : Fin m_H, (Matrix.charmatrix (multMatrix f₁ m_H Z_u) (σ i) i)).coeff k).natDegree ≤
            m_H * B := by
        intro σ
        have hind : ∀ (s : Finset (Fin m_H)) (k : ℕ),
            ((∏ i ∈ s, (Matrix.charmatrix (multMatrix f₁ m_H Z_u) (σ i) i)).coeff k).natDegree ≤
              s.card * B := by
          intro s; induction s using Finset.induction_on with
          | empty =>
            intro k; simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
            by_cases hk : k = 0
            · subst hk; simp
            · simp [Polynomial.coeff_one, hk]
          | insert a s ha ih =>
            intro k
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
              Polynomial.coeff_mul, add_mul, one_mul]
            refine natDegree_sum_le _ _ _ fun pq _ => ?_
            have hentry : ∀ t : ℕ,
                ((Matrix.charmatrix (multMatrix f₁ m_H Z_u) (σ a) a).coeff t).natDegree ≤ B := by
              intro t
              simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
                Matrix.diagonal_apply, Polynomial.coeff_sub]
              by_cases h1 : σ a = a
              · rw [if_pos h1]
                change ((Polynomial.X : K[X][X]).coeff t -
                  (Polynomial.C (multMatrix f₁ m_H Z_u (σ a) a)).coeff t).natDegree ≤ B
                rw [Polynomial.coeff_C]
                by_cases h2 : t = 0
                · subst h2; simp only [Polynomial.coeff_X_zero, zero_sub, Polynomial.natDegree_neg]
                  exact hM_deg _ _
                · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), sub_zero]
                  by_cases h3 : t = 1
                  · subst h3; simp
                  · rw [Polynomial.coeff_X, ite_eq_right_iff.mpr (fun h => absurd h.symm h3)]; simp
              · rw [if_neg h1]
                change ((0 : K[X][X]).coeff t -
                  (Polynomial.C (multMatrix f₁ m_H Z_u (σ a) a)).coeff t).natDegree ≤ B
                rw [Polynomial.coeff_zero, zero_sub, Polynomial.natDegree_neg, Polynomial.coeff_C]
                split_ifs
                · exact hM_deg _ _
                · simp
            have hle := add_le_add (hentry pq.1) (ih pq.2)
            exact le_trans Polynomial.natDegree_mul_le (by omega)
        intro k; simpa [Finset.card_univ, Fintype.card_fin] using hind Finset.univ k
      intro j
      dsimp only [g_h]; rw [Matrix.charpoly, Matrix.det_apply]
      have hcsum : ∀ (s : Finset (Equiv.Perm (Fin m_H))) (g : Equiv.Perm (Fin m_H) → K[X][X]),
          (∑ σ ∈ s, g σ).coeff j = ∑ σ ∈ s, (g σ).coeff j := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hcsum]
      refine natDegree_sum_le Finset.univ _ _ fun σ _ => ?_
      rw [Polynomial.coeff_smul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1]
      · rw [one_smul]; exact hterm_deg σ j
      · rw [Units.neg_smul, one_smul, Polynomial.natDegree_neg]; exact hterm_deg σ j
    -- **DESCENT**: `frobQ` fixes `g_h` because `σ ↦ (h_a * τ₀) * σ * (h * τ₀)⁻¹` is a bijection `H ≃ H`!
    have hgh_frob : ∀ j : ℕ, (g_h.coeff j).map frobQ = g_h.coeff j := by
      intro j
      have hagree : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
          ((g_h.coeff j).map frobQ - g_h.coeff j).eval (iK a) = 0 := by
        intro a hDa hca
        obtain ⟨b₁, hb₁_f, hb₁_prod⟩ := hf1_fiber a hDa hca
        have hb₁_f1 : (f₁.map (Polynomial.evalRingHom (iK a))).eval b₁ = 0 := by
          rw [hb₁_prod, Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ (1 : H)) ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, OneMemClass.coe_one,
            sub_eq_zero]
          exact (hact_one a hDa hca b₁ hb₁_f).symm
        obtain ⟨h_a, hh_a⟩ := hcoset a hDa hca b₁ hb₁_f hb₁_f1
        -- Define the bijection `perm : H ≃ H`, `σ ↦ (h_a * τ₀) * σ * (h * τ₀)⁻¹`:
        have hmem_perm : ∀ σ : H, (h_a.1 * τ₀) * σ.1 * τ⁻¹ ∈ H := by
          intro σ
          have hconj : τ₀ * σ.1 * τ₀⁻¹ ∈ H := ‹H.Normal›.conj_mem σ.1 σ.2 τ₀
          have heq : (h_a.1 * τ₀) * σ.1 * τ⁻¹ = h_a.1 * (τ₀ * σ.1 * τ₀⁻¹) * h.1⁻¹ := by
            dsimp only [τ]; rw [_root_.mul_inv_rev]; group
          rw [heq]
          exact H.mul_mem (H.mul_mem h_a.2 hconj) (H.inv_mem h.2)
        have hmem_inv : ∀ σ : H, (h_a.1 * τ₀)⁻¹ * σ.1 * τ ∈ H := by
          intro σ
          have hconj : τ₀⁻¹ * (h_a.1⁻¹ * σ.1 * h.1) * τ₀ ∈ H := by
            have := ‹H.Normal›.conj_mem (h_a.1⁻¹ * σ.1 * h.1)
              (H.mul_mem (H.mul_mem (H.inv_mem h_a.2) σ.2) h.2) τ₀⁻¹
            simpa using this
          have heq : (h_a.1 * τ₀)⁻¹ * σ.1 * τ = τ₀⁻¹ * (h_a.1⁻¹ * σ.1 * h.1) * τ₀ := by
            dsimp only [τ]; rw [_root_.mul_inv_rev]; group
          rw [heq]; exact hconj
        let perm : H ≃ H :=
          { toFun := fun σ => ⟨(h_a.1 * τ₀) * σ.1 * τ⁻¹, hmem_perm σ⟩
            invFun := fun σ => ⟨(h_a.1 * τ₀)⁻¹ * σ.1 * τ, hmem_inv σ⟩
            left_inv := fun σ => Subtype.ext (by group)
            right_inv := fun σ => Subtype.ext (by group) }
        have hfix_poly : (g_h.map (Polynomial.evalRingHom (iK a))).map frobQ =
            g_h.map (Polynomial.evalRingHom (iK a)) := by
          rw [hgh_eval a hDa hca b₁ hb₁_f hb₁_prod, Polynomial.map_prod]
          conv_rhs => rw [← Equiv.prod_comp perm]
          refine Finset.prod_congr rfl fun σ _ => ?_
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hfrobQ_eq]
          change Polynomial.X - Polynomial.C ((evalXY Z_u (iK a) (act a σ.1 b₁)) ^ q) =
            Polynomial.X - Polynomial.C (evalXY Z_u (iK a) (act a ((h_a.1 * τ₀) * σ.1 * τ⁻¹) b₁))
          rw [hZ_frob a hDa hca b₁ hb₁_f h_a hh_a σ]
        have hcoeff := congr_arg (fun p => p.coeff j) hfix_poly
        simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hcoeff
        have hev_map : ((g_h.coeff j).map frobQ).eval (iK a) =
            frobQ ((g_h.coeff j).eval (iK a)) := by
          rw [Polynomial.eval_map]
          have h1 := Polynomial.hom_eval₂ (g_h.coeff j) (RingHom.id K) frobQ (iK a)
          rw [RingHom.comp_id, hfrobQ_k] at h1
          exact h1.symm
        rw [Polynomial.eval_sub, hev_map, hcoeff, sub_self]
      by_contra hne
      have hsub_ne : (g_h.coeff j).map frobQ - g_h.coeff j ≠ 0 := sub_ne_zero.mpr hne
      have hsub_deg : ((g_h.coeff j).map frobQ - g_h.coeff j).natDegree ≤ d_tw := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_map_le (f := frobQ)) (le_trans (hgh_x j) (by omega))
        · exact le_trans (hgh_x j) (by omega)
      have hcard_good : q - d_bad ≤ (Finset.univ \ S_bad_base).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
      have hcard_roots : (Finset.univ \ S_bad_base).card ≤
          (((g_h.coeff j).map frobQ - g_h.coeff j).roots.toFinset).card := by
        refine Finset.card_le_card_of_injOn iK ?_ (fun _ _ _ _ h1 => iK.injective h1)
        intro a ha
        have ha' : D_bad.eval a ≠ 0 ∧ c.eval a ≠ 0 := by
          have ha0 := Finset.mem_coe.mp ha
          dsimp only [S_bad_base] at ha0
          rw [Finset.mem_sdiff, Finset.mem_filter] at ha0
          push Not at ha0
          exact ha0.2 (Finset.mem_univ a)
        change iK a ∈ ((g_h.coeff j).map frobQ - g_h.coeff j).roots.toFinset
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def]
        exact hagree a ha'.1 ha'.2
      have hle : q - d_bad ≤ d_tw :=
        le_trans hcard_good (le_trans hcard_roots (le_trans (Multiset.toFinset_card_le _)
          (le_trans (Polynomial.card_roots' _) hsub_deg)))
      omega
    -- Pull `g_h` back to `g_h0 : k[X][X]`:
    have hfixed_in_k : ∀ x : K, frobQ x = x → ∃ c : k, iK c = x := by
      intro x hx
      let Pq : K[X] := Polynomial.X ^ q - Polynomial.X
      have hPq_eq : Pq = ∏ c : k, (Polynomial.X - Polynomial.C (iK c)) := by
        have hPq_mon : Pq.Monic := by
          dsimp only [Pq]
          exact Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow q)
            (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card)
        have hPq_deg : Pq.natDegree = q := by
          dsimp only [Pq]
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow q
          · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact Fintype.one_lt_card
        let Q : K[X] := ∏ c : k, (Polynomial.X - Polynomial.C (iK c))
        have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
        have hQ_deg : Q.natDegree = q := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
          simp [q]
        have hQ_dvd : Q ∣ Pq := by
          refine Finset.prod_dvd_of_coprime ?_ ?_
          · intro c₁ _ c₂ _ hne; exact Polynomial.pairwise_coprime_X_sub_C iK.injective hne
          · intro c _
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [Pq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
            rw [← map_pow, FiniteField.pow_card]
        obtain ⟨r, hr⟩ := hQ_dvd
        have hr_mon : r.Monic := by rw [hr] at hPq_mon; exact Polynomial.Monic.of_mul_monic_left hQ_mon hPq_mon
        have hr_deg : r.natDegree = 0 := by
          have := congr_arg Polynomial.natDegree hr
          rw [hPq_deg, hQ_mon.natDegree_mul hr_mon, hQ_deg] at this; omega
        change Pq = Q
        rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg, mul_one]
      have hx0 : Pq.eval x = 0 := by
        simp only [Pq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact (hfrobQ_eq x).symm.trans hx
      rw [hPq_eq, Polynomial.eval_prod] at hx0
      obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.mp hx0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc
      exact ⟨c, hc.symm⟩
    have hcoeff_descend : ∀ j : ℕ, ∃ p : k[X], p.map iK = g_h.coeff j := by
      intro j
      have hfix := hgh_frob j
      have hcoef : ∀ t : ℕ, ∃ c : k, iK c = (g_h.coeff j).coeff t := fun t =>
        hfixed_in_k _ (by have := congr_arg (fun p => p.coeff t) hfix; simpa using this)
      choose g_c hg_c using hcoef
      refine ⟨∑ t ∈ Finset.range ((g_h.coeff j).natDegree + 1),
        Polynomial.C (g_c t) * Polynomial.X ^ t, ?_⟩
      apply Polynomial.ext; intro t
      rw [Polynomial.coeff_map]
      have hcsum : ∀ (s : Finset ℕ) (g : ℕ → k[X]), (∑ r ∈ s, g r).coeff t = ∑ r ∈ s, (g r).coeff t := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hcsum, map_sum]
      by_cases ht : t < (g_h.coeff j).natDegree + 1
      · rw [Finset.sum_eq_single t]
        · simp [hg_c t]
        · intro r _ hr; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hr]
        · intro habs; exact absurd (Finset.mem_range.mpr ht) habs
      · rw [Finset.sum_eq_zero (fun r hr => by
          have hrt : r ≠ t := by have := Finset.mem_range.mp hr; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hrt])]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    choose c_desc hc_desc using hcoeff_descend
    let g_h0 : k[X][X] := ∑ j ∈ Finset.range (m_H + 1), Polynomial.C (c_desc j) * Polynomial.X ^ j
    have hgh0_map : g_h0.map iKX = g_h := by
      apply Polynomial.ext; intro j
      rw [Polynomial.coeff_map]
      have hcsum : ∀ (s : Finset ℕ) (g : ℕ → k[X][X]), (∑ r ∈ s, g r).coeff j = ∑ r ∈ s, (g r).coeff j := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      dsimp only [g_h0]; rw [hcsum, map_sum]
      by_cases hj : j < m_H + 1
      · rw [Finset.sum_eq_single j]
        · simp [iKX, hc_desc j]
        · intro r _ hr; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hr]
        · intro habs; exact absurd (Finset.mem_range.mpr hj) habs
      · rw [Finset.sum_eq_zero (fun r hr => by
          have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hrj])]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hiKX_inj : Function.Injective iKX := Polynomial.map_injective iK iK.injective
    have hgh0_deg : g_h0.natDegree = m_H := by
      have h1 : (g_h0.map iKX).natDegree = g_h0.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hiKX_inj _
      rw [← h1, hgh0_map, hgh_deg]
    have hgh0_mon : g_h0.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hgh0_deg]
      apply hiKX_inj
      rw [map_one, ← Polynomial.coeff_map, hgh0_map, ← hgh_deg]
      exact hgh_mon.leadingCoeff
    have hgh0_x : hasXDegLe g_h0 d_tw := by
      intro j
      have h1 : ((g_h0.coeff j).map iK).natDegree = (g_h0.coeff j).natDegree :=
        Polynomial.natDegree_map_eq_of_injective iK.injective _
      rw [← h1]; change (iKX (g_h0.coeff j)).natDegree ≤ d_tw
      rw [← Polynomial.coeff_map, hgh0_map]
      exact le_trans (hgh_x j) (by omega)
    have hgh_irred : Irreducible (g_h0.map iKX) := by
      rw [hgh0_map]
      let eH : Fin m_H ≃ H := (Fintype.equivFinOfCardEq hcardH).symm
      refine irreducible_charpoly_of_separable_eval f₁ Z_u m_H hmH hf1_mon hf1_deg hf1_irred
        (iK a₀) (fun i => evalXY Z_u (iK a₀) (act a₀ (eH i).1 b₀))
        (hu_inj.comp eH.injective) ?_
      rw [hgh_eval a₀ hDa₀ hca₀ b₀ hb₀_f hb₀_prod]
      exact (Equiv.prod_comp eH fun σ : H => Polynomial.X - Polynomial.C (evalXY Z_u (iK a₀) (act a₀ σ.1 b₀))).symm
    let D_h : k[X] := (multMatrixR g_h0 m_H (Polynomial.derivative g_h0)).det
    have hDh_eval_ne : ∀ (a : k), D_bad.eval a ≠ 0 → c.eval a ≠ 0 →
        ∀ (b₁ : K), evalXY f (iK a) b₁ = 0 →
        f₁.map (Polynomial.evalRingHom (iK a)) =
          ∏ σ : H, (Polynomial.X - Polynomial.C (act a σ.1 b₁)) →
        (D_h.eval a ≠ 0 ↔ Function.Injective fun σ : H => evalXY Z_u (iK a) (act a σ.1 b₁)) := by
      intro a hDa hca b₁ hb₁ hprod_a
      let eH : Fin m_H ≃ H := (Fintype.equivFinOfCardEq hcardH).symm
      let zs : Fin m_H → K := fun i => evalXY Z_u (iK a) (act a (eH i).1 b₁)
      have hD_val : iK (D_h.eval a) =
          ∏ i : Fin m_H, ((∏ j : Fin m_H, (Polynomial.X - Polynomial.C (zs j))).derivative.eval (zs i)) := by
        have h1 : iK (D_h.eval a) =
            (multMatrixR (g_h.map (Polynomial.evalRingHom (iK a))) m_H
              ((Polynomial.derivative g_h).map (Polynomial.evalRingHom (iK a)))).det := by
          dsimp only [D_h]
          have hev_iK : iK (D_h.eval a) = (D_h.map iK).eval (iK a) := by
            rw [Polynomial.eval_map]
            have h' := Polynomial.hom_eval₂ D_h (RingHom.id k) iK a
            rw [RingHom.comp_id] at h'; exact h'
          rw [hev_iK]
          change (Polynomial.evalRingHom (iK a)) (iKX (multMatrixR g_h0 m_H (Polynomial.derivative g_h0)).det) = _
          rw [RingHom.map_det iKX, RingHom.map_det (Polynomial.evalRingHom (iK a))]
          congr 1
          have h1' : iKX.mapMatrix (multMatrixR g_h0 m_H (Polynomial.derivative g_h0)) =
              multMatrixR (g_h0.map iKX) m_H ((Polynomial.derivative g_h0).map iKX) :=
            multMatrix_map_eq iKX hgh0_mon
          rw [h1']
          have h2' : (Polynomial.evalRingHom (iK a)).mapMatrix
                (multMatrixR (g_h0.map iKX) m_H ((Polynomial.derivative g_h0).map iKX)) =
              multMatrixR ((g_h0.map iKX).map (Polynomial.evalRingHom (iK a))) m_H
                (((Polynomial.derivative g_h0).map iKX).map (Polynomial.evalRingHom (iK a))) :=
            multMatrix_map_eq (Polynomial.evalRingHom (iK a)) (hgh0_mon.map iKX)
          rw [h2', hgh0_map]
          have h3' : (Polynomial.derivative g_h0).map iKX = Polynomial.derivative g_h := by
            rw [← hgh0_map, Polynomial.derivative_map]
          rw [h3']
        rw [h1]
        have hderiv_map : (Polynomial.derivative g_h).map (Polynomial.evalRingHom (iK a)) =
            (g_h.map (Polynomial.evalRingHom (iK a))).derivative :=
          (Polynomial.derivative_map g_h (Polynomial.evalRingHom (iK a))).symm
        rw [hderiv_map]
        have hprod : g_h.map (Polynomial.evalRingHom (iK a)) =
            ∏ j : Fin m_H, (Polynomial.X - Polynomial.C (zs j)) := by
          rw [hgh_eval a hDa hca b₁ hb₁ hprod_a]
          exact (Equiv.prod_comp eH fun σ : H => Polynomial.X - Polynomial.C (evalXY Z_u (iK a) (act a σ.1 b₁))).symm
        rw [hprod]
        exact det_multMatrixR_prod_X_sub_C m_H zs _
      have hderiv_eval : ∀ i : Fin m_H,
          (∏ j : Fin m_H, (Polynomial.X - Polynomial.C (zs j))).derivative.eval (zs i) =
          ∏ j ∈ Finset.univ.erase i, (zs i - zs j) := fun i =>
        eval_derivative_prod_X_sub_C Finset.univ zs i (Finset.mem_univ i)
      have hprod_ne : (iK (D_h.eval a) ≠ 0) ↔ Function.Injective zs := by
        rw [hD_val]
        simp_rw [hderiv_eval, Finset.prod_ne_zero_iff, Finset.mem_erase, Finset.mem_univ,
          true_implies, and_true, sub_ne_zero]
        constructor
        · intro h' i j hij; by_contra hne; exact h' i j (Ne.symm hne) hij
        · intro hinj i j hji heq; exact hji (hinj heq).symm
      have hiff_iK : D_h.eval a ≠ 0 ↔ iK (D_h.eval a) ≠ 0 :=
        ⟨fun h' => map_ne_zero_of_mem_nonZeroDivisors _ iK.injective (mem_nonZeroDivisors_of_ne_zero h'),
         fun h' h0 => h' (by rw [h0, map_zero])⟩
      rw [hiff_iK, hprod_ne]
      exact ⟨fun hinj σ₁ σ₂ h' => by
        have := hinj (show zs (eH.symm σ₁) = zs (eH.symm σ₂) by
          dsimp only [zs]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h')
        exact eH.symm.injective this, fun hinj => hinj.comp eH.injective⟩
    have hDh_ne : D_h ≠ 0 := by
      have hne := (hDh_eval_ne a₀ hDa₀ hca₀ b₀ hb₀_f hb₀_prod).mpr hu_inj
      intro h0; exact hne (by rw [h0, Polynomial.eval_zero])
    have hDh_deg : D_h.natDegree ≤ 2 * m_H ^ 2 * d_tw := by
      have hd_wt : hasWtLe d_tw (Polynomial.derivative g_h0) (m_H * d_tw) := by
        intro j hj
        rw [Polynomial.coeff_derivative] at hj ⊢
        by_cases hj_le : j + 1 ≤ m_H
        · have h1 : (g_h0.coeff (j + 1)).natDegree ≤ d_tw := hgh0_x (j + 1)
          have h2 : (((j + 1 : ℕ) : k[X])).natDegree = 0 := by
            rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
          have hmul : (g_h0.coeff (j + 1) * ((j : k[X]) + 1)).natDegree ≤ d_tw := by
            have hcast : ((j : k[X]) + 1) = ((j + 1 : ℕ) : k[X]) := by push_cast; rfl
            rw [hcast]; refine le_trans Polynomial.natDegree_mul_le ?_; omega
          have hjd : (j + 1) * d_tw ≤ m_H * d_tw := Nat.mul_le_mul_right d_tw hj_le
          rw [add_mul, one_mul] at hjd
          calc (g_h0.coeff (j + 1) * ((j : k[X]) + 1)).natDegree + j * d_tw
              ≤ d_tw + j * d_tw := Nat.add_le_add_right hmul (j * d_tw)
            _ = j * d_tw + d_tw := add_comm _ _
            _ ≤ m_H * d_tw := hjd
        · exfalso; apply hj
          have h0 : g_h0.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h0]
      have hM_d := multMatrix_natDegree_le hgh0_mon hgh0_deg hgh0_x hd_wt
      have hdet := matrix_det_natDegree_le (multMatrix g_h0 m_H (Polynomial.derivative g_h0))
        (m_H * d_tw + (m_H - 1) * d_tw) hM_d
      have hle : m_H * (m_H * d_tw + (m_H - 1) * d_tw) ≤ 2 * m_H ^ 2 * d_tw := by
        have h1 : m_H * d_tw + (m_H - 1) * d_tw ≤ 2 * m_H * d_tw := by
          have : (m_H - 1) * d_tw ≤ m_H * d_tw := Nat.mul_le_mul_right d_tw (Nat.sub_le m_H 1)
          calc m_H * d_tw + (m_H - 1) * d_tw
              ≤ m_H * d_tw + m_H * d_tw := Nat.add_le_add_left this _
            _ = 2 * m_H * d_tw := by ring
        calc m_H * (m_H * d_tw + (m_H - 1) * d_tw)
            ≤ m_H * (2 * m_H * d_tw) := Nat.mul_le_mul_left m_H h1
          _ = 2 * m_H ^ 2 * d_tw := by ring
      exact le_trans hdet hle
    have hgh0_sep : ¬ g_h0 ∣ Polynomial.derivative g_h0 := by
      intro hdvd
      have hM0 : multMatrixR g_h0 m_H (Polynomial.derivative g_h0) = 0 := by
        apply Matrix.ext; intro i j
        simp only [multMatrixR, Matrix.of_apply, Matrix.zero_apply]
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgh0_mon).mpr (dvd_mul_of_dvd_left hdvd _),
          Polynomial.coeff_zero]
      have hdet0 : D_h = 0 := by
        dsimp only [D_h]; rw [hM0]
        have : Nonempty (Fin m_H) := ⟨⟨0, hmH⟩⟩
        exact Matrix.det_zero
      exact hDh_ne hdet0
    refine ⟨g_h0, D_h, hgh0_mon, hgh0_deg, hgh0_x, hgh_irred, hgh0_sep, hDh_ne, hDh_deg, ?_⟩
    intro a hDa hca hDha b₁ hb₁ hprod_a
    have hinj_a := (hDh_eval_ne a hDa hca b₁ hb₁ hprod_a).mp hDha
    have hb₁_f1 : (f₁.map (Polynomial.evalRingHom (iK a))).eval b₁ = 0 := by
      rw [hprod_a, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : H)) ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, OneMemClass.coe_one,
        sub_eq_zero]
      exact (hact_one a hDa hca b₁ hb₁).symm
    obtain ⟨h_a, hh_a⟩ := hcoset a hDa hca b₁ hb₁ hb₁_f1
    let S_z := Finset.univ.filter fun z : k =>
      evalXY g_h0 a z = 0 ∧ evalXY (Polynomial.derivative g_h0) a z ≠ 0
    let S_σ := Finset.univ.filter fun σ : H => (act a σ.1 b₁) ^ q = act a τ (act a σ.1 b₁)
    have himg : S_z.image iK = S_σ.image (fun σ : H => evalXY Z_u (iK a) (act a σ.1 b₁)) := by
      have hiK_evalXY : ∀ (p : k[X][X]) (z : k),
          iK (evalXY p a z) = ((p.map iKX).map (Polynomial.evalRingHom (iK a))).eval (iK z) := by
        intro p z
        rw [← hevalXY_map]; dsimp only [evalXY]; rw [Polynomial.hom_eval₂]
        congr 1; apply RingHom.ext; intro p'
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]; rfl
      have hact_q_fn : ∀ σ : H, (act a σ.1 b₁) ^ q = act a ((h_a.1 * τ₀) * σ.1) b₁ := by
        intro σ; dsimp only [act]
        rw [div_pow, hevalXY_frobQ, show iK (c.eval a) ^ q = iK (c.eval a) from
          (hfrobQ_eq _).symm.trans (hfrobQ_k _), hh_a]
        exact (hact_mul a hDa hca b₁ hb₁ (h_a.1 * τ₀) σ.1).symm
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_z, S_σ]
      constructor
      · rintro ⟨z, ⟨hz0, _⟩, rfl⟩
        have hroot : (g_h.map (Polynomial.evalRingHom (iK a))).eval (iK z) = 0 := by
          rw [← hgh0_map, ← hiK_evalXY g_h0 z, hz0, map_zero]
        rw [hgh_eval a hDa hca b₁ hb₁ hprod_a, Polynomial.eval_prod] at hroot
        obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp hroot
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hσ
        refine ⟨σ, ?_, hσ.symm⟩
        have hfix : (evalXY Z_u (iK a) (act a σ.1 b₁)) ^ q = evalXY Z_u (iK a) (act a σ.1 b₁) := by
          rw [← hσ, ← map_pow, FiniteField.pow_card]
        rw [hZ_frob a hDa hca b₁ hb₁ h_a hh_a σ] at hfix
        have hmem_p : (h_a.1 * τ₀) * σ.1 * τ⁻¹ ∈ H := by
          have hconj : τ₀ * σ.1 * τ₀⁻¹ ∈ H := ‹H.Normal›.conj_mem σ.1 σ.2 τ₀
          have heq : (h_a.1 * τ₀) * σ.1 * τ⁻¹ = h_a.1 * (τ₀ * σ.1 * τ₀⁻¹) * h.1⁻¹ := by
            dsimp only [τ]; rw [_root_.mul_inv_rev]; group
          rw [heq]; exact H.mul_mem (H.mul_mem h_a.2 hconj) (H.inv_mem h.2)
        have hgrp : (h_a.1 * τ₀) * σ.1 * τ⁻¹ = σ.1 :=
          congr_arg Subtype.val (hinj_a (a₁ := ⟨_, hmem_p⟩) (a₂ := σ) hfix)
        have hgrp' : (h_a.1 * τ₀) * σ.1 = σ.1 * τ := eq_mul_of_mul_inv_eq hgrp
        rw [hact_q_fn σ, hgrp']
        exact hact_mul a hDa hca b₁ hb₁ σ.1 τ
      · rintro ⟨σ, hσ, rfl⟩
        rw [hact_q_fn σ] at hσ
        have hσ' : act a ((h_a.1 * τ₀) * σ.1) b₁ = act a (σ.1 * τ) b₁ :=
          hσ.trans (hact_mul a hDa hca b₁ hb₁ σ.1 τ).symm
        have hgrp : (h_a.1 * τ₀) * σ.1 = σ.1 * τ := hact_inj a hDa hca b₁ hb₁ hσ'
        have hgrp' : (h_a.1 * τ₀) * σ.1 * τ⁻¹ = σ.1 := by rw [hgrp, mul_inv_cancel_right]
        have hfix : frobQ (evalXY Z_u (iK a) (act a σ.1 b₁)) = evalXY Z_u (iK a) (act a σ.1 b₁) := by
          rw [hfrobQ_eq, hZ_frob a hDa hca b₁ hb₁ h_a hh_a σ, hgrp']
        obtain ⟨z, hz⟩ := hfixed_in_k _ hfix
        refine ⟨z, ⟨?_, ?_⟩, hz⟩
        · apply iK.injective
          rw [map_zero, hiK_evalXY g_h0 z, hgh0_map, hz, hgh_eval a hDa hca b₁ hb₁ hprod_a,
            Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
        · intro hd0
          have h1 : (g_h.map (Polynomial.evalRingHom (iK a))).derivative.eval (iK z) = 0 := by
            rw [← hgh0_map]
            have hd1 : ((g_h0.map iKX).map (Polynomial.evalRingHom (iK a))).derivative =
                ((Polynomial.derivative g_h0).map iKX).map (Polynomial.evalRingHom (iK a)) := by
              rw [Polynomial.derivative_map, Polynomial.derivative_map]
            rw [hd1, ← hiK_evalXY (Polynomial.derivative g_h0) z, hd0, map_zero]
          rw [hz, hgh_eval a hDa hca b₁ hb₁ hprod_a,
            eval_derivative_prod_X_sub_C Finset.univ (fun σ' : H => evalXY Z_u (iK a) (act a σ'.1 b₁))
              σ (Finset.mem_univ σ)] at h1
          obtain ⟨σ', hσ'_mem, hσ'_eq⟩ := Finset.prod_eq_zero_iff.mp h1
          have hne : σ' ≠ σ := (Finset.mem_erase.mp hσ'_mem).1
          exact hne (hinj_a (sub_eq_zero.mp hσ'_eq).symm)
    rw [← Finset.card_image_of_injective S_z iK.injective,
      ← Finset.card_image_of_injective S_σ hinj_a, himg]
  -- Choose `(g_h0, D_h)` for EVERY `h : H`!
  choose g_tw D_tw hg_tw_mon hg_tw_deg hg_tw_x hg_tw_irred hg_tw_sep hD_tw_ne hD_tw_deg htw_count using
    htwist_exists
  let B : Finset k := S_bad_base ∪ Finset.univ.biUnion fun h : H =>
    Finset.univ.filter fun a : k => (D_tw h).eval a = 0
  have hB_card : B.card ≤ d_bad + 2 * m_H ^ 3 * d_tw := by
    calc B.card
        ≤ S_bad_base.card + (Finset.univ.biUnion fun h : H =>
            Finset.univ.filter fun a : k => (D_tw h).eval a = 0).card := Finset.card_union_le _ _
      _ ≤ d_bad + ∑ h : H, (Finset.univ.filter fun a : k => (D_tw h).eval a = 0).card :=
          add_le_add hS_bad_base_card Finset.card_biUnion_le
      _ ≤ d_bad + ∑ h : H, 2 * m_H ^ 2 * d_tw := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun h _ => ?_) _
          have hsub : (Finset.univ.filter fun a : k => (D_tw h).eval a = 0) ⊆
              (D_tw h).roots.toFinset := fun a ha =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hD_tw_ne h)).mpr (Finset.mem_filter.mp ha).2)
          exact le_trans (Finset.card_le_card hsub)
            (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) (hD_tw_deg h)))
      _ = d_bad + 2 * m_H ^ 3 * d_tw := by
          rw [Finset.sum_const, Finset.card_univ, hcardH, smul_eq_mul]; ring
  let N_a (h : H) (a : k) : ℕ :=
    (Finset.univ.filter fun z : k =>
      evalXY (g_tw h) a z = 0 ∧ evalXY (Polynomial.derivative (g_tw h)) a z ≠ 0).card
  let N_tot (h : H) : ℕ :=
    (Finset.univ.filter fun p : k × k =>
      evalXY (g_tw h) p.1 p.2 = 0 ∧ evalXY (Polynomial.derivative (g_tw h)) p.1 p.2 ≠ 0).card
  have hN_tot_eq : ∀ h : H, N_tot h = ∑ a : k, N_a h a := by
    intro h; dsimp only [N_tot, N_a]; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp_all
    · intro p₁ _ p₂ _ h'; ext <;> [exact congr_arg Sigma.fst h'; exact eq_of_heq (Sigma.ext_iff.mp h').2]
    · intro ⟨a, z⟩ h'; exact ⟨(a, z), by simp_all, rfl⟩
  -- At EVERY `a ∈ k \ B`, `∑ h : H, N_a h a = m_H`!
  have hsum_good : ∀ a ∈ Finset.univ \ B, ∑ h : H, N_a h a = m_H := by
    intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, B, Finset.mem_union, not_or,
      S_bad_base, Finset.mem_filter, Finset.mem_biUnion, not_exists] at ha
    have hDa : D_bad.eval a ≠ 0 := ha.1.1
    have hca : c.eval a ≠ 0 := ha.1.2
    have hDha : ∀ h : H, (D_tw h).eval a ≠ 0 := fun h => ha.2 h
    obtain ⟨b₁, hb₁, hprod_a⟩ := hf1_fiber a hDa hca
    have hb₁_f1 : (f₁.map (Polynomial.evalRingHom (iK a))).eval b₁ = 0 := by
      rw [hprod_a, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : H)) ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, OneMemClass.coe_one,
        sub_eq_zero]
      exact (hact_one a hDa hca b₁ hb₁).symm
    obtain ⟨h_a, hh_a⟩ := hcoset a hDa hca b₁ hb₁ hb₁_f1
    have h1 : ∑ h : H, N_a h a =
        ∑ h : H, (Finset.univ.filter fun σ : H =>
          (act a σ.1 b₁) ^ q = act a (h.1 * τ₀) (act a σ.1 b₁)).card :=
      Finset.sum_congr rfl fun h _ => htw_count h a hDa hca (hDha h) b₁ hb₁ hprod_a
    rw [h1]
    have h2 : ∑ h : H, (Finset.univ.filter fun σ : H =>
          (act a σ.1 b₁) ^ q = act a (h.1 * τ₀) (act a σ.1 b₁)).card =
        ∑ σ : H, (Finset.univ.filter fun h : H =>
          (act a σ.1 b₁) ^ q = act a (h.1 * τ₀) (act a σ.1 b₁)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [h2]
    have h3 : ∀ σ : H,
        (Finset.univ.filter fun h : H =>
          (act a σ.1 b₁) ^ q = act a (h.1 * τ₀) (act a σ.1 b₁)).card = 1 := by
      intro σ
      -- Unique `h ∈ H` with `(h_a * τ₀) * σ = σ * (h * τ₀)`, i.e. `h = σ⁻¹ * h_a * (τ₀ * σ * τ₀⁻¹) ∈ H`!
      have hmem : σ.1⁻¹ * h_a.1 * (τ₀ * σ.1 * τ₀⁻¹) ∈ H :=
        H.mul_mem (H.mul_mem (H.inv_mem σ.2) h_a.2) (‹H.Normal›.conj_mem σ.1 σ.2 τ₀)
      let h_uniq : H := ⟨σ.1⁻¹ * h_a.1 * (τ₀ * σ.1 * τ₀⁻¹), hmem⟩
      have hact_q : (act a σ.1 b₁) ^ q = act a ((h_a.1 * τ₀) * σ.1) b₁ := by
        dsimp only [act]
        rw [div_pow, hevalXY_frobQ, show iK (c.eval a) ^ q = iK (c.eval a) from
          (hfrobQ_eq _).symm.trans (hfrobQ_k _), hh_a]
        exact (hact_mul a hDa hca b₁ hb₁ (h_a.1 * τ₀) σ.1).symm
      rw [Finset.card_eq_one]
      refine ⟨h_uniq, Finset.ext fun h' => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h_eq
        rw [hact_q] at h_eq
        have h_eq' : act a ((h_a.1 * τ₀) * σ.1) b₁ = act a (σ.1 * (h'.1 * τ₀)) b₁ :=
          h_eq.trans (hact_mul a hDa hca b₁ hb₁ σ.1 (h'.1 * τ₀)).symm
        have hgrp : (h_a.1 * τ₀) * σ.1 = σ.1 * (h'.1 * τ₀) := hact_inj a hDa hca b₁ hb₁ h_eq'
        apply Subtype.ext
        have : h'.1 = σ.1⁻¹ * h_a.1 * (τ₀ * σ.1 * τ₀⁻¹) := by
          calc h'.1 = (σ.1⁻¹ * (σ.1 * (h'.1 * τ₀))) * τ₀⁻¹ := by group
            _ = (σ.1⁻¹ * ((h_a.1 * τ₀) * σ.1)) * τ₀⁻¹ := by rw [← hgrp]
            _ = σ.1⁻¹ * h_a.1 * (τ₀ * σ.1 * τ₀⁻¹) := by group
        exact this
      · rintro rfl
        rw [hact_q]
        have hmul := hact_mul a hDa hca b₁ hb₁ σ.1 (h_uniq.1 * τ₀)
        dsimp only [act] at hmul ⊢
        rw [← hmul]
        congr 2; dsimp only [h_uniq]; group
    simp_rw [h3]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcardH]
  -- Contradiction argument: there exists `a ∈ k \ B` with `N_a 1 a ≥ 1`!
  have hexists_good_a : ∃ a ∈ Finset.univ \ B, 1 ≤ N_a (1 : H) a := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ a ∈ Finset.univ \ B, N_a (1 : H) a = 0 := fun a ha => Nat.lt_one_iff.mp (hnone a ha)
    have hsum_erase : ∀ a ∈ Finset.univ \ B, ∑ h ∈ Finset.univ.erase (1 : H), N_a h a = m_H := by
      intro a ha
      have := hsum_good a ha
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H)), hzero a ha, zero_add] at this
      exact this
    have hlb : m_H * (q - B.card) ≤ ∑ h ∈ Finset.univ.erase (1 : H), N_tot h := by
      have h1 : m_H * (Finset.univ \ B).card =
          ∑ a ∈ Finset.univ \ B, ∑ h ∈ Finset.univ.erase (1 : H), N_a h a := by
        rw [Finset.sum_congr rfl hsum_erase, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : (Finset.univ \ B).card = q - B.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rw [← h2, h1, Finset.sum_comm]
      refine Finset.sum_le_sum fun h _ => ?_
      rw [hN_tot_eq h]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hub : ∀ h : H, 2 * m_H * N_tot h ≤ (2 * m_H + 1) * q := fun h =>
      stepanov_curve_upper_bound (g_tw h) m_H d_tw hmH (by omega)
        (hg_tw_mon h) (hg_tw_deg h) (hg_tw_x h) (hg_tw_irred h) (hg_tw_sep h) hq_step
    have hmul := Nat.mul_le_mul_left (2 * m_H) hlb
    rw [Finset.mul_sum] at hmul
    have hchain : 2 * m_H * (m_H * (q - B.card)) ≤ (m_H - 1) * ((2 * m_H + 1) * q) := by
      calc 2 * m_H * (m_H * (q - B.card))
          ≤ ∑ h ∈ Finset.univ.erase (1 : H), 2 * m_H * N_tot h := hmul
        _ ≤ ∑ _h ∈ Finset.univ.erase (1 : H), (2 * m_H + 1) * q := Finset.sum_le_sum fun h _ => hub h
        _ = (m_H - 1) * ((2 * m_H + 1) * q) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hcardH, smul_eq_mul]
    have hB_lt_q : B.card ≤ q := by
      have : d_bad + 2 * m_H ^ 3 * d_tw ≤ 2 * m_H * (d_bad + 2 * m_H ^ 3 * d_tw) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hstep1 : 2 * m_H ^ 2 * q - 2 * m_H ^ 2 * B.card = 2 * m_H * (m_H * (q - B.card)) := by
      rw [Nat.mul_sub, Nat.mul_sub]; ring_nf
    have hstep2 : (m_H - 1) * ((2 * m_H + 1) * q) + (m_H + 1) * q = 2 * m_H ^ 2 * q := by
      zify [hmH]; ring
    have hstep3 : (m_H + 1) * q ≤ 2 * m_H ^ 2 * B.card := by omega
    have hstep4 : m_H * q ≤ 2 * m_H ^ 2 * (d_bad + 2 * m_H ^ 3 * d_tw) := by
      calc m_H * q ≤ (m_H + 1) * q := Nat.mul_le_mul_right q (Nat.le_succ m_H)
        _ ≤ 2 * m_H ^ 2 * B.card := hstep3
        _ ≤ 2 * m_H ^ 2 * (d_bad + 2 * m_H ^ 3 * d_tw) := Nat.mul_le_mul_left _ hB_card
    have hstep5 : q ≤ 2 * m_H * (d_bad + 2 * m_H ^ 3 * d_tw) := by
      have : m_H * q ≤ m_H * (2 * m_H * (d_bad + 2 * m_H ^ 3 * d_tw)) := by
        simpa [show m_H * (2 * m_H * (d_bad + 2 * m_H ^ 3 * d_tw)) = 2 * m_H ^ 2 * (d_bad + 2 * m_H ^ 3 * d_tw) by ring] using hstep4
      exact Nat.le_of_mul_le_mul_left this (by omega)
    omega
  obtain ⟨a, ha, hpos⟩ := hexists_good_a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, B, Finset.mem_union, not_or,
    S_bad_base, Finset.mem_filter, Finset.mem_biUnion, not_exists] at ha
  have hDa : D_bad.eval a ≠ 0 := ha.1.1
  have hca : c.eval a ≠ 0 := ha.1.2
  have hDha : (D_tw (1 : H)).eval a ≠ 0 := ha.2 (1 : H)
  obtain ⟨b₁, hb₁, hprod_a⟩ := hf1_fiber a hDa hca
  have hcard_pos : 0 < (Finset.univ.filter fun σ : H =>
      (act a σ.1 b₁) ^ q = act a ((1 : H).1 * τ₀) (act a σ.1 b₁)).card := by
    rw [← htw_count (1 : H) a hDa hca hDha b₁ hb₁ hprod_a]; exact hpos
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcard_pos
  have hσ_eq := (Finset.mem_filter.mp hσ).2
  simp only [OneMemClass.coe_one, one_mul] at hσ_eq
  exact ⟨a, act a σ.1 b₁, hDa, hca, hact_root a hDa hca b₁ hb₁ σ.1, hσ_eq⟩

end

end FODecide.FinFields
