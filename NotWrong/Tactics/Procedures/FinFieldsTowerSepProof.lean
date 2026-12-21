/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerSem

/-!
# Soundness of `evalPolyInTower`, `evalListInTower`, `varsForSrc`, and `sepDecompTower`

Builds on `FinFieldsTowerSem.lean` to prove:
1. `evalPolyInTower_sound` and `evalListInTower_sound`
2. `varsForSrc_spec`: `B_src.varsForSrc K₀ p B_dst` specializes to `Frob^M(vars(B_src))`
3. `polyFrobPow_spec` and `extractPthCoeffs_spec`
4. `div_gcd_deriv_separable`: over any field of any characteristic, `f / gcd(f, f')` is separable
5. `sepDecompFuel_spec`, `sepDecompTower_spec`, and `sepDecompTower_eval_iff`
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: `evalPolyInTower`, `evalListInTower`, and `varsForSrc` -/

lemma evalPolyInTower_sound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ (p : Poly (s_src.Elem α₀)), M_src.PolyValid p →
      ∀ (pD : Poly (s_dst.Elem α₀)) (dens : List (s_dst.Elem α₀)),
        evalPolyInTower eng.K₀ B_dst vars p = some (pD, dens) →
        M_dst.PolyValid pD ∧ (∀ d ∈ dens, M_dst.valid d) ∧ pD.length = p.length ∧
        ((∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
          (∀ c ∈ p, ElemDefinedAt engM hK B_src a_src c) →
          ∃ (hpD_R : ∀ j, (M_dst.polyToF pD).coeff j ∈ R_dst)
            (hp_R : ∀ j, (M_src.polyToF p).coeff j ∈ R_src),
            polyMapSubring φ_dst (M_dst.polyToF pD) hpD_R =
              polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ_src)
                (M_src.polyToF p) hp_R) := by
  intro p
  induction p with
  | nil =>
      intro _ pD dens hev
      simp only [evalPolyInTower, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, rfl, fun _ _ => ?_⟩
      refine ⟨fun j => by simp [CompFieldModel.polyToF, R_dst.zero_mem],
        fun j => by simp [CompFieldModel.polyToF, R_src.zero_mem], ?_⟩
      simp [CompFieldModel.polyToF, polyMapSubring_zero]
  | cons c cs ih =>
      intro hp_v pD dens hev
      simp only [evalPolyInTower] at hev
      cases hc_ev : evalInTower eng.K₀ B_dst vars c with
      | none => rw [hc_ev] at hev; cases hev
      | some pc =>
          cases hcs_ev : evalPolyInTower eng.K₀ B_dst vars cs with
          | none => rw [hc_ev, hcs_ev] at hev; cases hev
          | some pcs =>
              rw [hc_ev, hcs_ev] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              have hc_v : M_src.valid c := hp_v c (List.mem_cons_self ..)
              have hcs_v : M_src.PolyValid cs := fun x hx => hp_v x (List.mem_cons_of_mem _ hx)
              obtain ⟨hvc_v, hdc_v, hc_spec⟩ :=
                evalInTower_sound hsp_dst M_exp hM_char0 hsp_src vars hlen hvars c hc_v pc.1 pc.2 hc_ev
              obtain ⟨hvcs_v, hdcs_v, hlen_cs, hcs_spec⟩ := ih hcs_v pcs.1 pcs.2 hcs_ev
              refine ⟨fun x hx => ?_, fun d hd => ?_, by simp [hlen_cs], fun hdens_nz hp_def => ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact hvc_v
                · exact hvcs_v x hx
              · rcases List.mem_append.mp hd with hd | hd
                · exact hdc_v d hd
                · exact hdcs_v d hd
              · obtain ⟨hvc_R, hc_R, hvc_eq⟩ := hc_spec
                  (fun d hd => hdens_nz d (List.mem_append_left _ hd))
                  (hp_def c (List.mem_cons_self ..))
                obtain ⟨hpcs_R, hcs_R, hpcs_eq⟩ := hcs_spec
                  (fun d hd => hdens_nz d (List.mem_append_right _ hd))
                  (fun x hx => hp_def x (List.mem_cons_of_mem _ hx))
                have hpD_R : ∀ j, (M_dst.polyToF (pc.1 :: pcs.1)).coeff j ∈ R_dst := by
                  intro j
                  cases j with
                  | zero => simp [CompFieldModel.polyToF_cons, hvc_R]
                  | succ j' => simp [CompFieldModel.polyToF_cons, hpcs_R j']
                have hp_R : ∀ j, (M_src.polyToF (c :: cs)).coeff j ∈ R_src := by
                  intro j
                  cases j with
                  | zero => simp [CompFieldModel.polyToF_cons, hc_R]
                  | succ j' => simp [CompFieldModel.polyToF_cons, hcs_R j']
                refine ⟨hpD_R, hp_R, ?_⟩
                ext j
                change (polyMapSubring φ_dst (M_dst.polyToF (pc.1 :: pcs.1)) hpD_R).coeff j =
                  (polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ_src)
                    (M_src.polyToF (c :: cs)) hp_R).coeff j
                rw [polyMapSubring_coeff, polyMapSubring_coeff]
                cases j with
                | zero =>
                    have h1 : (M_dst.polyToF (pc.1 :: pcs.1)).coeff 0 = M_dst.toF pc.1 := by
                      simp [CompFieldModel.polyToF_cons]
                    have h2 : (M_src.polyToF (c :: cs)).coeff 0 = M_src.toF c := by
                      simp [CompFieldModel.polyToF_cons]
                    rw [show (⟨(M_dst.polyToF (pc.1 :: pcs.1)).coeff 0, hpD_R 0⟩ : R_dst) =
                          ⟨M_dst.toF pc.1, hvc_R⟩ from Subtype.ext h1,
                      show (⟨(M_src.polyToF (c :: cs)).coeff 0, hp_R 0⟩ : R_src) =
                          ⟨M_src.toF c, hc_R⟩ from Subtype.ext h2]
                    exact hvc_eq
                | succ j' =>
                    have h1 : (M_dst.polyToF (pc.1 :: pcs.1)).coeff (j' + 1) =
                        (M_dst.polyToF pcs.1).coeff j' := by
                      simp [CompFieldModel.polyToF_cons]
                    have h2 : (M_src.polyToF (c :: cs)).coeff (j' + 1) =
                        (M_src.polyToF cs).coeff j' := by
                      simp [CompFieldModel.polyToF_cons]
                    rw [show (⟨(M_dst.polyToF (pc.1 :: pcs.1)).coeff (j' + 1), hpD_R (j' + 1)⟩ : R_dst) =
                          ⟨(M_dst.polyToF pcs.1).coeff j', hpcs_R j'⟩ from Subtype.ext h1,
                      show (⟨(M_src.polyToF (c :: cs)).coeff (j' + 1), hp_R (j' + 1)⟩ : R_src) =
                          ⟨(M_src.polyToF cs).coeff j', hcs_R j'⟩ from Subtype.ext h2]
                    have hj := congr_arg (fun q : Polynomial K => q.coeff j') hpcs_eq
                    simpa [polyMapSubring_coeff] using hj

lemma evalListInTower_sound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ (xs : List (s_src.Elem α₀)), (∀ x ∈ xs, M_src.valid x) →
      ∀ (ys : List (s_dst.Elem α₀)) (dens : List (s_dst.Elem α₀)),
        evalListInTower eng.K₀ B_dst vars xs = some (ys, dens) →
        (∀ y ∈ ys, M_dst.valid y) ∧ (∀ d ∈ dens, M_dst.valid d) ∧
        ∃ hlen_y : ys.length = xs.length,
        ((∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
          (∀ x ∈ xs, ElemDefinedAt engM hK B_src a_src x) →
          ∀ (i : ℕ) (hi : i < xs.length),
            ∃ (hy : M_dst.toF (ys[i]'(hlen_y ▸ hi)) ∈ R_dst)
              (hx : M_src.toF xs[i] ∈ R_src),
              φ_dst ⟨M_dst.toF (ys[i]'(hlen_y ▸ hi)), hy⟩ =
                frobPowK eng.charP M_exp (φ_src ⟨M_src.toF xs[i], hx⟩)) := by
  intro xs
  induction xs with
  | nil =>
      intro _ ys dens hev
      simp only [evalListInTower, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, rfl, fun _ _ i hi => by simp at hi⟩
  | cons x xs ih =>
      intro hxs_v ys dens hev
      simp only [evalListInTower] at hev
      cases hx_ev : evalInTower eng.K₀ B_dst vars x with
      | none => rw [hx_ev] at hev; cases hev
      | some px =>
          cases hxs_ev : evalListInTower eng.K₀ B_dst vars xs with
          | none => rw [hx_ev, hxs_ev] at hev; cases hev
          | some pxs =>
              rw [hx_ev, hxs_ev] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              obtain ⟨hvx, hdx, hx_sp⟩ := evalInTower_sound hsp_dst M_exp hM_char0 hsp_src vars hlen
                hvars x (hxs_v x (List.mem_cons_self ..)) px.1 px.2 hx_ev
              obtain ⟨hvxs, hdxs, hlen_xs, hxs_sp⟩ :=
                ih (fun c hc => hxs_v c (List.mem_cons_of_mem _ hc)) pxs.1 pxs.2 hxs_ev
              refine ⟨fun y hy => ?_, fun d hd => ?_, by simp [hlen_xs], fun hdens_nz hdef i hi => ?_⟩
              · rcases List.mem_cons.mp hy with rfl | hy
                · exact hvx
                · exact hvxs y hy
              · rcases List.mem_append.mp hd with hd | hd
                · exact hdx d hd
                · exact hdxs d hd
              · cases i with
                | zero =>
                    exact hx_sp (fun d hd => hdens_nz d (List.mem_append_left _ hd))
                      (hdef x (List.mem_cons_self ..))
                | succ j =>
                    exact hxs_sp (fun d hd => hdens_nz d (List.mem_append_right _ hd))
                      (fun c hc => hdef c (List.mem_cons_of_mem _ hc)) j (by simp at hi; omega)

lemma BaseTower.frobPows_length {α₀ : Type} {n : ℕ} {s : TowerShape n} (B : BaseTower α₀ s) :
    B.frobPows.length = n := by
  induction B with
  | base => rfl
  | free _ ih => simp [BaseTower.frobPows, ih]
  | alg _ _ _ ih => simp [BaseTower.frobPows, ih]

private lemma foldl_max_ge_init : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init
  | [], init => le_refl _
  | x :: xs, init => le_trans (le_max_left init x) (foldl_max_ge_init xs (max init x))

private lemma foldl_max_ge_mem : ∀ (l : List ℕ) (init x : ℕ), x ∈ l → x ≤ l.foldl max init
  | [], _, _, h => by simp at h
  | y :: ys, init, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact le_trans (le_max_right init x) (foldl_max_ge_init ys (max init x))
      · exact foldl_max_ge_mem ys (max init y) x h

lemma BaseTower.frobPows_getD_le_maxFrobPow {α₀ : Type} {n : ℕ} {s : TowerShape n}
    (B : BaseTower α₀ s) (i : ℕ) :
    B.frobPows.getD i 0 ≤ B.maxFrobPow := by
  by_cases hi : i < B.frobPows.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact foldl_max_ge_mem B.frobPows 0 _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

/-- `B_src.varsForSrc eng.K₀ eng.charP B_dst` has length `n` and specializes under `hsp_dst` at `a`
to `frobPowK eng.charP M (frobPowK eng.charP (B_src.frobPows.getD i 0) (a i))` where
`M = if eng.charP == 0 then 0 else B_dst.maxFrobPow`! -/
lemma varsForSrc_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s_src s_dst : TowerShape n}
    (B_src : BaseTower α₀ s_src) {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a : Fin n → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a R_dst φ_dst) :
    let vars := B_src.varsForSrc eng.K₀ eng.charP B_dst
    let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
    ∃ hlen : vars.length = n,
      ∀ (i : Fin n),
        M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
        ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
          φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a i)) := by
  dsimp only [BaseTower.varsForSrc]
  by_cases hp : eng.charP = 0
  · simp only [hp, beq_self_eq_true, ↓reduceIte]
    refine ⟨by simp, fun i => ?_⟩
    obtain ⟨hv, hmem, heq⟩ := hsp_dst.var_spec i
    simp only [hp, frobPowK_zero_char] at heq ⊢
    simpa [List.getElem_map, List.getElem_range] using ⟨hv, hmem, heq⟩
  · have hp_beq : (eng.charP == 0) = false := beq_false_of_ne hp
    simp only [hp_beq, Bool.false_eq_true, ↓reduceIte]
    have hlen : (((List.range n).map (B_dst.var eng.K₀)).zip
        (B_dst.frobPows.zip B_src.frobPows)).length = n := by
      simp [B_dst.frobPows_length, B_src.frobPows_length]
    refine ⟨by simp [hlen], fun i => ?_⟩
    obtain ⟨hv, hmem, heq⟩ := hsp_dst.var_spec i
    set ed := B_dst.frobPows.getD i.val 0
    set es := B_src.frobPows.getD i.val 0
    have hed_le : ed ≤ B_dst.maxFrobPow := B_dst.frobPows_getD_le_maxFrobPow i.val
    have hi_dst : i.val < B_dst.frobPows.length := by rw [B_dst.frobPows_length]; exact i.isLt
    have hi_src : i.val < B_src.frobPows.length := by rw [B_src.frobPows_length]; exact i.isLt
    have hget : ((((List.range n).map (B_dst.var eng.K₀)).zip (B_dst.frobPows.zip B_src.frobPows)).map
        fun (w, (ed', es')) => (B_dst.field eng.K₀).pow w (eng.charP ^ (B_dst.maxFrobPow - ed' + es')))[i.val]'(by simp [hlen]) =
        (B_dst.field eng.K₀).pow (B_dst.var eng.K₀ i.val) (eng.charP ^ (B_dst.maxFrobPow - ed + es)) := by
      simp [ed, es, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_dst,
        List.getElem?_eq_getElem hi_src]
    have hpow_v := M_dst.valid_pow hv (eng.charP ^ (B_dst.maxFrobPow - ed + es))
    have hpow_toF := M_dst.toF_pow hv (eng.charP ^ (B_dst.maxFrobPow - ed + es))
    have hpow_R : M_dst.toF ((B_dst.field eng.K₀).pow (B_dst.var eng.K₀ i.val)
        (eng.charP ^ (B_dst.maxFrobPow - ed + es))) ∈ R_dst := by
      rw [hpow_toF]; exact R_dst.pow_mem hmem _
    refine ⟨hget.symm ▸ hpow_v, hget.symm ▸ hpow_R, ?_⟩
    have hsub1 : (⟨M_dst.toF (((((List.range n).map (B_dst.var eng.K₀)).zip (B_dst.frobPows.zip B_src.frobPows)).map
        fun (w, (ed', es')) => (B_dst.field eng.K₀).pow w (eng.charP ^ (B_dst.maxFrobPow - ed' + es')))[i.val]'(by simp [hlen])),
        hget.symm ▸ hpow_R⟩ : R_dst) =
        ⟨M_dst.toF ((B_dst.field eng.K₀).pow (B_dst.var eng.K₀ i.val)
          (eng.charP ^ (B_dst.maxFrobPow - ed + es))), hpow_R⟩ := Subtype.ext (congr_arg M_dst.toF hget)
    have hsub2 : (⟨M_dst.toF ((B_dst.field eng.K₀).pow (B_dst.var eng.K₀ i.val)
        (eng.charP ^ (B_dst.maxFrobPow - ed + es))), hpow_R⟩ : R_dst) =
        ⟨M_dst.toF (B_dst.var eng.K₀ i.val), hmem⟩ ^ (eng.charP ^ (B_dst.maxFrobPow - ed + es)) :=
      Subtype.ext hpow_toF
    rw [hsub1, hsub2, map_pow, heq]
    simp only [frobPowK, hp, ↓reduceIte]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 2
    omega

/-! ## Section 2: `polyFrobPow`, `extractPthCoeffs`, and `div_gcd_deriv_separable` -/

lemma polyFrobPow_spec {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) (p e : ℕ) {f : Poly α} (hf : M.PolyValid f) :
    M.PolyValid (polyFrobPow K_c p e f) ∧
    ∀ j, (M.polyToF (polyFrobPow K_c p e f)).coeff j =
      if p = 0 ∨ e = 0 then (M.polyToF f).coeff j else ((M.polyToF f).coeff j) ^ (p ^ e) := by
  unfold polyFrobPow
  by_cases hpe : p = 0 ∨ e = 0
  · have hb : (p == 0 || e == 0) = true := by
      rcases hpe with rfl | rfl <;> simp
    rw [if_pos hb]
    exact ⟨hf, fun j => (if_pos hpe).symm⟩
  · push_neg at hpe
    have hb : (p == 0 || e == 0) = false := by
      simp [beq_false_of_ne hpe.1, beq_false_of_ne hpe.2]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hpe' : ¬(p = 0 ∨ e = 0) := by push_neg; exact hpe
    simp only [hpe', ↓reduceIte]
    refine ⟨fun y hy => ?_, fun j => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      exact M.valid_pow (hf c hc) (p ^ e)
    · rw [M.polyToF_coeff, M.polyToF_coeff]
      by_cases hj : j < f.length
      · rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_map,
          List.getElem?_eq_getElem hj]
        exact M.toF_pow (hf _ (List.getElem_mem hj)) (p ^ e)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
        exact (zero_pow (pow_ne_zero e hpe.1)).symm

private lemma extractPthCoeffs_go_spec {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : ℕ} (hp : 2 ≤ p) :
    ∀ (f : Poly α) (i : ℕ), M.PolyValid f →
      M.PolyValid (extractPthCoeffs.go p i f) ∧
      ∀ k : ℕ, (M.polyToF (extractPthCoeffs.go p i f)).coeff k =
        (M.polyToF f).coeff (if i % p = 0 then k * p else (p - i % p) + k * p) := by
  intro f
  induction f with
  | nil =>
      intro i _
      simp [extractPthCoeffs.go, CompFieldModel.polyToF]
      exact fun _ hc => by simp at hc
  | cons c cs ih =>
      intro i hf
      have hc : M.valid c := hf c (List.mem_cons_self ..)
      have hcs : M.PolyValid cs := fun x hx => hf x (List.mem_cons_of_mem _ hx)
      obtain ⟨hv_rec, hcoeff_rec⟩ := ih (i + 1) hcs
      unfold extractPthCoeffs.go
      by_cases hmod : i % p = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte]
        refine ⟨fun x hx => ?_, fun k => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact hv_rec x hx
        · cases k with
          | zero => simp [CompFieldModel.polyToF_cons]
          | succ k' =>
              rw [CompFieldModel.polyToF_cons, Polynomial.coeff_add, Polynomial.coeff_C,
                Polynomial.coeff_X_mul, if_neg (Nat.succ_ne_zero k'), zero_add, hcoeff_rec k']
              have h1mod : (i + 1) % p = 1 := by
                rw [Nat.add_mod, hmod, zero_add, Nat.mod_eq_of_lt (by omega : 1 < p),
                  Nat.mod_eq_of_lt (by omega : 1 < p)]
              have hne : (i + 1) % p ≠ 0 := by omega
              have hidx : (k' + 1) * p = (p - 1 + k' * p) + 1 := by rw [add_mul, one_mul]; omega
              rw [if_neg hne, h1mod, CompFieldModel.polyToF_cons, Polynomial.coeff_add,
                Polynomial.coeff_C, hidx, if_neg (Nat.succ_ne_zero _), zero_add,
                Polynomial.coeff_X_mul]
      · have hb : (i % p == 0) = false := beq_false_of_ne hmod
        simp only [hb, Bool.false_eq_true, hmod, ↓reduceIte]
        refine ⟨hv_rec, fun k => ?_⟩
        rw [hcoeff_rec k]
        have hlt : i % p < p := Nat.mod_lt i (by omega)
        have hpos : 0 < i % p := Nat.pos_of_ne_zero hmod
        by_cases hlast : i % p + 1 = p
        · have h1mod : (i + 1) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), hlast, Nat.mod_self]
          rw [if_pos h1mod, CompFieldModel.polyToF_cons, Polynomial.coeff_add, Polynomial.coeff_C]
          have hidx : p - i % p + k * p = k * p + 1 := by omega
          rw [hidx, if_neg (Nat.succ_ne_zero _), zero_add, Polynomial.coeff_X_mul]
        · have h1mod : (i + 1) % p = i % p + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega)]
          have hne : (i + 1) % p ≠ 0 := by omega
          rw [if_neg hne, h1mod, CompFieldModel.polyToF_cons, Polynomial.coeff_add, Polynomial.coeff_C]
          have hidx : p - i % p + k * p = (p - (i % p + 1) + k * p) + 1 := by omega
          rw [hidx, if_neg (Nat.succ_ne_zero _), zero_add, Polynomial.coeff_X_mul]

lemma extractPthCoeffs_spec {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : ℕ} (hp : p.Prime) [CharP F p]
    {f : Poly α} (hf : M.PolyValid f) (hd0 : (M.polyToF f).derivative = 0) :
    M.PolyValid (extractPthCoeffs K_c p f) ∧
    (M.polyToF (extractPthCoeffs K_c p f)).comp (Polynomial.X ^ p) = M.polyToF f ∧
    ((M.polyToF f).Monic → (M.polyToF (extractPthCoeffs K_c p f)).Monic ∧
      (M.polyToF (extractPthCoeffs K_c p f)).natDegree * p = (M.polyToF f).natDegree) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hnotlt : ¬(p < 2) := by omega
  unfold extractPthCoeffs
  simp only [hnotlt, ↓reduceIte]
  obtain ⟨hv_go, hcoeff_go⟩ := extractPthCoeffs_go_spec M hp2 f 0 hf
  have hv_trim := M.polyValid_trim hv_go
  have hq_coeff : ∀ k, (M.polyToF (polyTrim K_c (extractPthCoeffs.go p 0 f))).coeff k =
      (M.polyToF f).coeff (k * p) := by
    intro k
    rw [M.polyToF_trim hv_go, hcoeff_go k]
    simp
  set q := M.polyToF (polyTrim K_c (extractPthCoeffs.go p 0 f))
  have hcomp : q.comp (Polynomial.X ^ p) = M.polyToF f := by
    ext n
    change (q.comp (Polynomial.X ^ p)).coeff n = (M.polyToF f).coeff n
    have hcomp_coeff : (q.comp (Polynomial.X ^ p)).coeff n =
        if p ∣ n then q.coeff (n / p) else 0 := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
      change (Polynomial.lcoeff F n) (∑ x ∈ q.support, C (q.coeff x) * (X ^ p) ^ x) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
      by_cases hdvd : p ∣ n
      · rw [if_pos hdvd]
        obtain ⟨k, rfl⟩ := hdvd
        have hdiv : p * k / p = k := Nat.mul_div_right k hp.pos
        rw [hdiv]
        by_cases hk : k ∈ q.support
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hne
            have : p * k ≠ p * b := fun h => hne (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)
            simp [this]
          · intro hk'; exact absurd hk hk'
        · rw [Polynomial.notMem_support_iff.mp hk]
          apply Finset.sum_eq_zero
          intro b hb
          have hne : b ≠ k := fun h => hk (h ▸ hb)
          have : p * k ≠ p * b := fun h => hne (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)
          simp [this]
      · rw [if_neg hdvd]
        apply Finset.sum_eq_zero
        intro b _
        have : n ≠ p * b := fun h => hdvd ⟨b, h⟩
        simp [this]
    rw [hcomp_coeff]
    by_cases hdvd : p ∣ n
    · rw [if_pos hdvd, hq_coeff (n / p), Nat.div_mul_cancel hdvd]
    · rw [if_neg hdvd]
      symm
      by_contra hc_ne
      have hnpos : 0 < n := by
        cases n with
        | zero => exact absurd (dvd_zero p) hdvd
        | succ _ => exact Nat.succ_pos _
      have hd_coeff := congr_arg (fun r : Polynomial F => r.coeff (n - 1)) hd0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hd_coeff
      have hsub1 : n - 1 + 1 = n := by omega
      rw [hsub1] at hd_coeff
      have hcast0 : (n : F) = 0 := by
        rcases mul_eq_zero.mp hd_coeff with hc0 | h0
        · exact absurd hc0 hc_ne
        · rw [← Nat.cast_succ] at h0; exact (congrArg (Nat.cast (R := F)) hsub1).symm.trans h0
      exact hdvd ((CharP.cast_eq_zero_iff F p n).mp hcast0)
  refine ⟨hv_trim, hcomp, fun hmon => ?_⟩
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.zero_comp] at hcomp
    exact hmon.ne_zero hcomp.symm
  have hdeg : q.natDegree * p = (M.polyToF f).natDegree := by
    rw [← hcomp, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have hq_mon : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_coeff, hdeg]
    exact hmon.leadingCoeff
  exact ⟨hq_mon, hdeg⟩

/-- Over ANY field `F` (of ANY characteristic), if `f ≠ 0` and `f' ≠ 0`, then `f / gcd(f, f')`
is separable! -/
lemma div_gcd_deriv_separable {F : Type*} [Field F] {f g s : Polynomial F}
    (hf : f ≠ 0) (hg_dvd_f : g ∣ f) (hg_dvd_d : g ∣ f.derivative)
    (hg_max : ∀ u : Polynomial F, u ∣ f → u ∣ f.derivative → u ∣ g)
    (hfs : f = g * s) : s.Separable := by
  classical
  have hs_ne : s ≠ 0 := fun h0 => hf (by rw [hfs, h0, mul_zero])
  have hg_ne : g ≠ 0 := fun h0 => hf (by rw [hfs, h0, zero_mul])
  rw [Polynomial.Separable]
  by_contra hnot
  -- In the PID `F[X]`, `¬ IsCoprime s s'` implies some irreducible `u` divides both `s` and `s'`.
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd s s.derivative) := by
    intro hu
    apply hnot
    refine ⟨EuclideanDomain.gcdA s s.derivative * (↑hu.unit⁻¹ : Polynomial F),
      EuclideanDomain.gcdB s s.derivative * (↑hu.unit⁻¹ : Polynomial F), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab s s.derivative
    calc EuclideanDomain.gcdA s s.derivative * ↑hu.unit⁻¹ * s +
          EuclideanDomain.gcdB s s.derivative * ↑hu.unit⁻¹ * s.derivative
        = (s * EuclideanDomain.gcdA s s.derivative +
            s.derivative * EuclideanDomain.gcdB s s.derivative) * ↑hu.unit⁻¹ := by ring
      _ = EuclideanDomain.gcd s s.derivative * ↑hu.unit⁻¹ := by rw [← hbez]
      _ = 1 := hu.mul_val_inv
  have hgcd_ne : EuclideanDomain.gcd s s.derivative ≠ 0 := fun h0 =>
    hs_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨u, hu_irred, hu_dvd_gcd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne
  have hu_dvd_s : u ∣ s := dvd_trans hu_dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
  have hu_dvd_s' : u ∣ s.derivative := dvd_trans hu_dvd_gcd (EuclideanDomain.gcd_dvd_right _ _)
  have hu_prime : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irred
  -- Let `k` be the multiplicity of `u` in `f`: write `f = u^k * h` with `u ∤ h` and `k ≥ 1`.
  have hfin : ∃ k : ℕ, ¬(u ^ (k + 1) ∣ f) := by
    refine ⟨f.natDegree, fun hdvd => ?_⟩
    have hu_deg : 1 ≤ u.natDegree := by
      by_contra h0
      have hd0 : u.natDegree = 0 := by omega
      have hu_ne : u ≠ 0 := hu_irred.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hu_irred
      exact hu_irred.not_isUnit (Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr (by intro h; apply hu_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf
    rw [Polynomial.natDegree_pow] at hle
    have : f.natDegree + 1 ≤ (f.natDegree + 1) * u.natDegree := Nat.le_mul_of_pos_right _ hu_deg
    omega
  generalize hk_def : Nat.find hfin = k
  have hk_not : ¬(u ^ (k + 1) ∣ f) := hk_def ▸ Nat.find_spec hfin
  have hk_dvd : u ^ k ∣ f := by
    cases hk : k with
    | zero => simp
    | succ k' =>
        by_contra hno
        exact Nat.find_min hfin (by omega : k' < Nat.find hfin) hno
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, zero_add, pow_one] at hk_not
    exact hk_not (dvd_trans hu_dvd_s ⟨g, by rw [hfs, mul_comm]⟩)
  obtain ⟨h, hf_eq⟩ := hk_dvd
  have hu_ndvd_h : ¬(u ∣ h) := fun ⟨h', hh'⟩ =>
    hk_not ⟨h', by rw [hf_eq, hh', pow_succ]; ring⟩
  -- Compute `f'`:
  have hf'_eq : f.derivative = u ^ (k - 1) * ((k : Polynomial F) * u.derivative * h + u * h.derivative) := by
    rw [hf_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    cases k with
    | zero => omega
    | succ k' =>
        simp only [Nat.add_sub_cancel, Nat.cast_succ, map_add, map_one, Polynomial.C_eq_natCast,
          nsmul_eq_mul, pow_succ]
        ring
  -- Show `u^k ∣ g` leads to contradiction with `u ∣ s` and `u^{k+1} ∤ f`:
  have huk_ndvd_g : ¬(u ^ k ∣ g) := fun ⟨g', hg'⟩ => by
    obtain ⟨s', hs'⟩ := hu_dvd_s
    exact hk_not ⟨g' * s', by rw [hfs, hg', hs', pow_succ]; ring⟩
  -- Show `u ∣ (k : F) * u' * h` would imply `u^k ∣ f'` and hence `u^k ∣ g`, contradiction!
  have hu_ndvd_term : ¬(u ∣ (k : Polynomial F) * u.derivative * h) := by
    intro ⟨q, hq⟩
    have huk_dvd_f' : u ^ k ∣ f.derivative := by
      refine ⟨q + h.derivative, ?_⟩
      rw [hf'_eq, hq]
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    exact huk_ndvd_g (hg_max (u ^ k) ⟨h, hf_eq⟩ huk_dvd_f')
  -- Thus `u^{k-1} ∣ g` and `u^k ∤ g`, so `u^{k-1} * u = u^k ∣ f = g * s` with `u ∣ s` means `u^2 ∤ s`!
  have huk1_dvd_g : u ^ (k - 1) ∣ g := by
    apply hg_max (u ^ (k - 1))
    · refine ⟨u * h, ?_⟩
      rw [hf_eq]
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    · exact ⟨_, hf'_eq⟩
  obtain ⟨g₁, hg_eq⟩ := huk1_dvd_g
  have hu_ndvd_g₁ : ¬(u ∣ g₁) := fun ⟨g₂, hg₂⟩ => by
    apply huk_ndvd_g
    refine ⟨g₂, ?_⟩
    rw [hg_eq, hg₂]
    cases k with
    | zero => omega
    | succ k' => simp only [Nat.add_sub_cancel, pow_succ]; ring
  obtain ⟨s₁, hs_eq⟩ := hu_dvd_s
  have hu_ndvd_s₁ : ¬(u ∣ s₁) := fun ⟨s₂, hs₂⟩ => by
    apply hk_not
    refine ⟨g₁ * s₂, ?_⟩
    rw [hfs, hg_eq, hs_eq, hs₂]
    cases k with
    | zero => omega
    | succ k' => simp only [Nat.add_sub_cancel, pow_succ]; ring
  -- Now `s = u * s₁` with `u ∤ s₁` and `u ∣ s' = u' * s₁ + u * s₁'` implies `u ∣ u'`, contradicting `hu_ndvd_term`!
  have hu_dvd_u's₁ : u ∣ u.derivative * s₁ := by
    rw [hs_eq, Polynomial.derivative_mul] at hu_dvd_s'
    exact (dvd_add_left (dvd_mul_right u s₁.derivative)).mp hu_dvd_s'
  have hu_dvd_u' : u ∣ u.derivative := (hu_prime.dvd_or_dvd hu_dvd_u's₁).resolve_right hu_ndvd_s₁
  exact hu_ndvd_term (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu_dvd_u' _) _)

/-! ## Section 3: `sepDecompFuel_spec`, `sepDecompTower_spec`, and `sepDecompTower_eval_iff` -/

private lemma comp_X_pow_dvd {F : Type*} [CommRing F] {a b : Polynomial F} (h : a ∣ b) (m : ℕ) :
    a.comp (Polynomial.X ^ m) ∣ b.comp (Polynomial.X ^ m) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.comp (Polynomial.X ^ m), by rw [Polynomial.mul_comp]⟩

private lemma list_prod_comp {F : Type*} [CommRing F] (l : List (Polynomial F)) (q : Polynomial F) :
    l.prod.comp q = (l.map fun p => p.comp q).prod := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [Polynomial.mul_comp, ih]

lemma sepDecompFuel_spec {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : ℕ} (hp : p.Prime) [CharP F p]
    (factorSep : Poly α → List (Poly α))
    (hfac : ∀ f : Poly α, M.PolyValid f → M.polyToF f ≠ 0 → (M.polyToF f).Separable →
      (∀ g ∈ factorSep f, M.PolyValid g ∧ (M.polyToF g).Monic ∧ Irreducible (M.polyToF g)) ∧
      ((factorSep f).map M.polyToF).prod = Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f) :
    ∀ (fuel e : ℕ) (f : Poly α), M.PolyValid f → M.polyToF f ≠ 0 →
      (M.polyToF f).natDegree < fuel →
      let res := sepDecompFuel K_c p factorSep fuel e f
      (∀ ge ∈ res, M.PolyValid ge.1 ∧ (M.polyToF ge.1).Monic ∧ Irreducible (M.polyToF ge.1) ∧
        (M.polyToF ge.1).Separable ∧ e ≤ ge.2) ∧
      (∀ ge ∈ res, (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e))) ∣ M.polyToF f) ∧
      ∃ k : ℕ, M.polyToF f ∣
        (res.map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e)))).prod ^ k := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
      intro e f hf hf_nz hlt
      unfold sepDecompFuel
      set fm := polyMonic K_c f
      have hfm_v : M.PolyValid fm := M.polyValid_monic hf
      have hfm_spec := M.polyToF_monic hf hf_nz
      have hfm_mon : (M.polyToF fm).Monic := hfm_spec.2
      have hfm_nz : M.polyToF fm ≠ 0 := hfm_mon.ne_zero
      have hlc_ne : (M.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
      have hfm_eq : M.polyToF fm = Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f :=
        hfm_spec.1
      have hfm_dvd_f : M.polyToF fm ∣ M.polyToF f :=
        ⟨Polynomial.C (M.polyToF f).leadingCoeff, by
          rw [hfm_eq]; calc M.polyToF f = 1 * M.polyToF f := (one_mul _).symm
            _ = Polynomial.C ((M.polyToF f).leadingCoeff⁻¹ * (M.polyToF f).leadingCoeff) * M.polyToF f := by
                rw [inv_mul_cancel₀ hlc_ne, map_one]
            _ = Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f *
                Polynomial.C (M.polyToF f).leadingCoeff := by rw [map_mul]; ring⟩
      have hf_dvd_fm : M.polyToF f ∣ M.polyToF fm := ⟨Polynomial.C (M.polyToF f).leadingCoeff⁻¹, by rw [hfm_eq, mul_comm]⟩
      have hfm_deg_eq : (M.polyToF fm).natDegree = (M.polyToF f).natDegree := by
        rw [hfm_eq, Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)]
      have hdeg_fm : polyDeg K_c fm = (M.polyToF fm).natDegree := (M.polyToF_natDegree hfm_v).symm
      dsimp only
      by_cases hdf0 : polyDeg K_c fm = 0
      · have hb : (polyDeg K_c fm == 0) = true := beq_iff_eq.mpr hdf0
        simp only [hb, ↓reduceIte]
        have hfm1 : M.polyToF fm = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero hfm_mon (hdeg_fm ▸ hdf0)
        refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, 0, ?_⟩
        simpa [hfm1] using hf_dvd_fm
      · have hb : (polyDeg K_c fm == 0) = false := beq_false_of_ne hdf0
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        set d := polyDeriv K_c fm
        have hd_v : M.PolyValid d := M.polyValid_deriv hfm_v
        have hd_toF : M.polyToF d = (M.polyToF fm).derivative := M.polyToF_deriv hfm_v
        by_cases hd0 : polyIsZero K_c d = true
        · simp only [hd0, ↓reduceIte]
          have hp_not_lt : ¬(p < 2) := by have := hp.two_le; omega
          simp only [hp_not_lt, ↓reduceIte]
          have hd_zero : (M.polyToF fm).derivative = 0 := hd_toF ▸ (M.polyIsZero_iff hd_v).mp hd0
          set q := extractPthCoeffs K_c p fm
          obtain ⟨hq_v, hq_comp, hq_mon_deg⟩ := extractPthCoeffs_spec M hp hfm_v hd_zero
          obtain ⟨hq_mon, hq_deg⟩ := hq_mon_deg hfm_mon
          have hq_deg_lt : (M.polyToF q).natDegree < fuel := by
            have hp2 : 2 ≤ p := hp.two_le
            have hfm_pos : 0 < (M.polyToF fm).natDegree := by omega
            have hq_pos : 0 < (M.polyToF q).natDegree := by
              by_contra h0; have : (M.polyToF q).natDegree = 0 := by omega
              rw [this, zero_mul] at hq_deg; omega
            have hlt_q : (M.polyToF q).natDegree < (M.polyToF fm).natDegree := by
              rw [← hq_deg]
              calc (M.polyToF q).natDegree = (M.polyToF q).natDegree * 1 := (mul_one _).symm
                _ < (M.polyToF q).natDegree * p := Nat.mul_lt_mul_of_pos_left (by omega) hq_pos
            have hlt_fm : (M.polyToF fm).natDegree < fuel + 1 := hfm_deg_eq ▸ hlt
            omega
          obtain ⟨hrec_wf, hrec_dvd, k, hrec_prod⟩ := ih (e + 1) q hq_v hq_mon.ne_zero hq_deg_lt
          refine ⟨fun ge hge => ?_, fun ge hge => ?_, k, ?_⟩
          · obtain ⟨hv, hmon, hirr, hsep, hle⟩ := hrec_wf ge hge
            exact ⟨hv, hmon, hirr, hsep, by omega⟩
          · obtain ⟨_, _, _, _, hle⟩ := hrec_wf ge hge
            have h1 := comp_X_pow_dvd (hrec_dvd ge hge) p
            have hpow_eq : (Polynomial.X ^ p ^ (ge.2 - (e + 1)) : Polynomial F).comp (Polynomial.X ^ p) =
                Polynomial.X ^ p ^ (ge.2 - e) := by
              rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm, ← pow_succ,
                show ge.2 - (e + 1) + 1 = ge.2 - e by omega]
            rw [hq_comp, Polynomial.comp_assoc, hpow_eq] at h1
            exact dvd_trans h1 hfm_dvd_f
          · have h1 := comp_X_pow_dvd hrec_prod p
            rw [hq_comp, Polynomial.pow_comp, list_prod_comp, List.map_map] at h1
            have hmap_eq : (sepDecompFuel K_c p factorSep fuel (e + 1) q).map
                ((fun r => r.comp (Polynomial.X ^ p)) ∘ fun ge =>
                  (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - (e + 1))))) =
                (sepDecompFuel K_c p factorSep fuel (e + 1) q).map fun ge =>
                  (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e))) := by
              apply List.map_congr_left
              intro ge hge
              obtain ⟨_, _, _, _, hle⟩ := hrec_wf ge hge
              simp only [Function.comp_apply, Polynomial.comp_assoc, Polynomial.pow_comp,
                Polynomial.X_comp, ← pow_mul]
              congr 2; rw [mul_comm, ← pow_succ, show ge.2 - (e + 1) + 1 = ge.2 - e by omega]
            rw [hmap_eq] at h1
            exact dvd_trans hf_dvd_fm h1
        · have hd0_f : polyIsZero K_c d = false := Bool.eq_false_iff.mpr hd0
          simp only [hd0_f, Bool.false_eq_true, ↓reduceIte]
          have hd_nz : (M.polyToF fm).derivative ≠ 0 := fun h0 =>
            hd0 ((M.polyIsZero_iff hd_v).mpr (hd_toF.trans h0))
          set g := polyGcd K_c fm d
          have hg_spec := M.polyGcd_spec hfm_v hd_v
          have hg_v : M.PolyValid g := hg_spec.1
          have hg_dvd_fm : M.polyToF g ∣ M.polyToF fm := hg_spec.2.1
          have hg_dvd_d : M.polyToF g ∣ (M.polyToF fm).derivative := hd_toF ▸ hg_spec.2.2.1
          have hg_max : ∀ u, u ∣ M.polyToF fm → u ∣ (M.polyToF fm).derivative → u ∣ M.polyToF g :=
            fun u hu1 hu2 => hg_spec.2.2.2.1 u hu1 (hd_toF.symm ▸ hu2)
          have hg_nz : M.polyToF g ≠ 0 := fun h0 => hfm_nz (zero_dvd_iff.mp (h0 ▸ hg_dvd_fm))
          set sRaw := polyDiv K_c fm g
          obtain ⟨hsRaw_v, hdiv_eq⟩ := M.polyDiv_exact hfm_v hg_v hg_nz hg_dvd_fm
          have hsRaw_nz : M.polyToF sRaw ≠ 0 := fun h0 => hfm_nz (by rw [hdiv_eq, h0, mul_zero])
          have hsRaw_sep : (M.polyToF sRaw).Separable :=
            div_gcd_deriv_separable hfm_nz hg_dvd_fm hg_dvd_d hg_max hdiv_eq
          set sepPart := polyMonic K_c sRaw
          have hsep_v : M.PolyValid sepPart := M.polyValid_monic hsRaw_v
          have hsep_spec := M.polyToF_monic hsRaw_v hsRaw_nz
          have hsep_mon : (M.polyToF sepPart).Monic := hsep_spec.2
          have hsep_eq : M.polyToF sepPart = Polynomial.C (M.polyToF sRaw).leadingCoeff⁻¹ * M.polyToF sRaw :=
            hsep_spec.1
          have hsep_sep : (M.polyToF sepPart).Separable := by
            rw [hsep_eq]
            have hlc_s : (M.polyToF sRaw).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsRaw_nz
            obtain ⟨u, v, huv⟩ := hsRaw_sep
            refine ⟨Polynomial.C (M.polyToF sRaw).leadingCoeff * u,
              Polynomial.C (M.polyToF sRaw).leadingCoeff * v, ?_⟩
            rw [Polynomial.derivative_C_mul]
            calc Polynomial.C (M.polyToF sRaw).leadingCoeff * u *
                  (Polynomial.C (M.polyToF sRaw).leadingCoeff⁻¹ * M.polyToF sRaw) +
                Polynomial.C (M.polyToF sRaw).leadingCoeff * v *
                  (Polynomial.C (M.polyToF sRaw).leadingCoeff⁻¹ * (M.polyToF sRaw).derivative)
                = (Polynomial.C (M.polyToF sRaw).leadingCoeff *
                    Polynomial.C (M.polyToF sRaw).leadingCoeff⁻¹) *
                    (u * M.polyToF sRaw + v * (M.polyToF sRaw).derivative) := by ring
              _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_s, map_one, huv, mul_one]
          obtain ⟨hfac_wf, hfac_prod⟩ := hfac sepPart hsep_v hsep_mon.ne_zero hsep_sep
          rw [hsep_mon.leadingCoeff, inv_one, map_one, one_mul] at hfac_prod
          have hsepFacs_wf : ∀ ge ∈ (factorSep sepPart).map (·, e),
              M.PolyValid ge.1 ∧ (M.polyToF ge.1).Monic ∧ Irreducible (M.polyToF ge.1) ∧
              (M.polyToF ge.1).Separable ∧ e ≤ ge.2 := by
            intro ge hge
            obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hge
            obtain ⟨hv, hmon, hirr⟩ := hfac_wf h hh
            have hh_dvd_sep : M.polyToF h ∣ M.polyToF sepPart := by
              rw [← hfac_prod]
              exact List.dvd_prod (List.mem_map_of_mem hh)
            exact ⟨hv, hmon, hirr, hsep_sep.of_dvd hh_dvd_sep, le_refl e⟩
          have hsepFacs_dvd : ∀ ge ∈ (factorSep sepPart).map (·, e),
              (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e))) ∣ M.polyToF f := by
            intro ge hge
            obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hge
            simp only [Nat.sub_self, pow_zero, pow_one, Polynomial.comp_X]
            have hh_dvd_sep : M.polyToF h ∣ M.polyToF sepPart := by
              rw [← hfac_prod]; exact List.dvd_prod (List.mem_map_of_mem hh)
            have hsep_dvd_sRaw : M.polyToF sepPart ∣ M.polyToF sRaw := by
              have hlc_s : (M.polyToF sRaw).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsRaw_nz
              refine ⟨Polynomial.C (M.polyToF sRaw).leadingCoeff, ?_⟩
              rw [hsep_eq]
              calc M.polyToF sRaw = 1 * M.polyToF sRaw := (one_mul _).symm
                _ = Polynomial.C ((M.polyToF sRaw).leadingCoeff⁻¹ * (M.polyToF sRaw).leadingCoeff) * M.polyToF sRaw := by
                    rw [inv_mul_cancel₀ hlc_s, map_one]
                _ = _ := by rw [map_mul]; ring
            exact dvd_trans (dvd_trans hh_dvd_sep hsep_dvd_sRaw)
              (dvd_trans ⟨M.polyToF g, by rw [hdiv_eq, mul_comm]⟩ hfm_dvd_f)
          have hsepFacs_prod : (((factorSep sepPart).map (·, e)).map fun ge =>
              (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e)))).prod = M.polyToF sepPart := by
            rw [List.map_map]
            have hcomp_id : ((fun ge : Poly α × ℕ =>
                (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e)))) ∘ (·, e)) = M.polyToF := by
              funext h; simp [Nat.sub_self, pow_zero, pow_one, Polynomial.comp_X]
            rw [hcomp_id]; exact hfac_prod
          have hsRaw_dvd_sep : M.polyToF sRaw ∣ M.polyToF sepPart :=
            ⟨Polynomial.C (M.polyToF sRaw).leadingCoeff⁻¹, by rw [hsep_eq, mul_comm]⟩
          by_cases hdg0 : polyDeg K_c g = 0
          · have hbg : (polyDeg K_c g == 0) = true := beq_iff_eq.mpr hdg0
            simp only [hbg, ↓reduceIte]
            refine ⟨hsepFacs_wf, hsepFacs_dvd, 1, ?_⟩
            rw [pow_one, hsepFacs_prod]
            have hg_deg0 : (M.polyToF g).natDegree = 0 := (M.polyToF_natDegree hg_v).trans hdg0
            have hg_unit : IsUnit (M.polyToF g) := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
              exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hg_nz
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, h0, map_zero]))
            have hfm_dvd_sRaw : M.polyToF fm ∣ M.polyToF sRaw := by
              refine ⟨(↑hg_unit.unit⁻¹ : Polynomial F), ?_⟩
              rw [hdiv_eq]
              calc M.polyToF sRaw = 1 * M.polyToF sRaw := (one_mul _).symm
                _ = (M.polyToF g * ↑hg_unit.unit⁻¹) * M.polyToF sRaw := by rw [hg_unit.mul_val_inv]
                _ = M.polyToF g * M.polyToF sRaw * ↑hg_unit.unit⁻¹ := by ring
            exact dvd_trans (dvd_trans hf_dvd_fm hfm_dvd_sRaw) hsRaw_dvd_sep
          · have hbg : (polyDeg K_c g == 0) = false := beq_false_of_ne hdg0
            simp only [hbg, Bool.false_eq_true, ↓reduceIte]
            have hg_deg_lt : (M.polyToF g).natDegree < fuel := by
              have hle1 := Polynomial.natDegree_le_of_dvd hg_dvd_d hd_nz
              have hlt2 : (M.polyToF fm).derivative.natDegree < (M.polyToF fm).natDegree :=
                Polynomial.natDegree_lt_natDegree hd_nz (Polynomial.degree_derivative_lt hfm_nz)
              omega
            obtain ⟨hrec_wf, hrec_dvd, k, hrec_prod⟩ := ih e g hg_v hg_nz hg_deg_lt
            refine ⟨fun ge hge => ?_, fun ge hge => ?_, k + 1, ?_⟩
            · rcases List.mem_append.mp hge with hge | hge
              · exact hsepFacs_wf ge hge
              · exact hrec_wf ge hge
            · rcases List.mem_append.mp hge with hge | hge
              · exact hsepFacs_dvd ge hge
              · exact dvd_trans (dvd_trans (hrec_dvd ge hge) hg_dvd_fm) hfm_dvd_f
            · rw [List.map_append, List.prod_append, mul_pow, hsepFacs_prod]
              have h1 : M.polyToF fm ∣ M.polyToF sepPart *
                  ((sepDecompFuel K_c p factorSep fuel e g).map fun ge =>
                    (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e)))).prod ^ k := by
                rw [hdiv_eq, mul_comm]
                exact mul_dvd_mul hsRaw_dvd_sep hrec_prod
              have h2 : M.polyToF sepPart *
                  ((sepDecompFuel K_c p factorSep fuel e g).map fun ge =>
                    (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e)))).prod ^ k ∣
                  M.polyToF sepPart ^ (k + 1) *
                  ((sepDecompFuel K_c p factorSep fuel e g).map fun ge =>
                    (M.polyToF ge.1).comp (Polynomial.X ^ (p ^ (ge.2 - e)))).prod ^ (k + 1) := by
                apply mul_dvd_mul
                · exact ⟨M.polyToF sepPart ^ k, by rw [pow_succ']⟩
                · exact ⟨_, by rw [pow_succ]⟩
              exact dvd_trans (dvd_trans hf_dvd_fm h1) h2

lemma TowerWF.charP_inst {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} [CharP F₀ p]
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} (hB : TowerWF M₀ B F M) : CharP F p := by
  induction hB with
  | base => infer_instance
  | @free _ _ _ F' _ _ _ ih =>
      haveI : CharP F' p := ih
      exact charP_of_injective_algebraMap (R := F') (A := RatFunc F')
        (algebraMap F' (RatFunc F')).injective p
  | @alg _ _ _ F' _ M' _ g _ _ hg_irred _ _ ih =>
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      haveI : CharP F' p := ih
      exact charP_of_injective_algebraMap (R := F') (A := AdjoinRoot (M'.polyToF g))
        (AdjoinRoot.of (M'.polyToF g)).injective p

/-- Full specification of `sepDecompTower` for both char 0 and char `p > 0`! -/
lemma sepDecompTower_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} (hB : TowerWF M₀ B F M)
    {f : Poly (s.Elem α₀)} (hf : M.PolyValid f) (hf_nz : M.polyToF f ≠ 0) :
    let res := sepDecompTower eng B f
    let pExp (e : ℕ) : ℕ := if eng.charP = 0 then 1 else eng.charP ^ e
    (∀ ge ∈ res, M.PolyValid ge.1 ∧ (M.polyToF ge.1).Monic ∧ Irreducible (M.polyToF ge.1) ∧
      (M.polyToF ge.1).Separable) ∧
    (∀ ge ∈ res, (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2) ∣ M.polyToF f) ∧
    ∃ k : ℕ, M.polyToF f ∣
      (res.map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod ^ k := by
  unfold sepDecompTower
  rcases engM.charP_spec with ⟨h0, hcz₀⟩ | ⟨hp_pr, hcp₀, _⟩
  · haveI : CharZero F := hB.charZero
    simp only [h0, beq_self_eq_true, ↓reduceIte, pow_one, Polynomial.comp_X]
    set sf := polySqfreePart (B.field eng.K₀) f
    have hsq := M.polySqfreePart_spec hf hf_nz
    obtain ⟨hsf_v, hsf_mon, hsf_deg, hsf_irred_iff, hsf_sep⟩ := hsq
    obtain ⟨hfac_wf, hfac_prod⟩ := engM.factorTower_spec hB sf hsf_v hsf_mon.ne_zero hsf_sep
    rw [hsf_mon.leadingCoeff, inv_one, map_one, one_mul] at hfac_prod
    refine ⟨fun ge hge => ?_, fun ge hge => ?_, (M.polyToF f).natDegree + 1, ?_⟩
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hge
      obtain ⟨hv, hmon, hirr⟩ := hfac_wf h hh
      exact ⟨hv, hmon, hirr, hirr.separable⟩
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hge
      obtain ⟨_, _, hirr⟩ := hfac_wf h hh
      have hh_dvd_sf : M.polyToF h ∣ M.polyToF sf := by
        rw [← hfac_prod]; exact List.dvd_prod (List.mem_map_of_mem hh)
      exact (hsf_irred_iff (M.polyToF h) hirr).mp hh_dvd_sf
    · rw [List.map_map]
      have hprod_eq : ((eng.factorTower B sf).map (fun x => M.polyToF x)).prod = M.polyToF sf := hfac_prod
      have hmap_eq : ((eng.factorTower B sf).map
          ((fun ge : Poly (s.Elem α₀) × ℕ => M.polyToF ge.1) ∘ (·, 0))).prod = M.polyToF sf := by
        have hcomp : ((fun ge : Poly (s.Elem α₀) × ℕ => M.polyToF ge.1) ∘ (·, 0)) = M.polyToF := by
          funext x; rfl
        rw [hcomp]; exact hfac_prod
      rw [hmap_eq]
      -- In any UFD `F[X]`, `f` divides `sqfreePart(f) ^ (deg f + 1)` since every irreducible factor of `f`
      -- divides `sqfreePart(f)` and has multiplicity ≤ `deg f`.
      have hdiv_pow : ∀ (q : Polynomial F), q ≠ 0 →
          (∀ u : Polynomial F, Irreducible u → u ∣ q → u ∣ M.polyToF sf) →
          q ∣ M.polyToF sf ^ (q.natDegree + 1) := by
        intro q
        induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
        | ind d ih =>
            intro hq_nz hq_irr
            by_cases hu : IsUnit q
            · exact hu.dvd
            · obtain ⟨u, hu_irr, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hq_nz
              have hu_dvd_sf : u ∣ M.polyToF sf := hq_irr u hu_irr hu_dvd
              obtain ⟨q', hq_eq⟩ := hu_dvd
              have hq'_nz : q' ≠ 0 := fun h0 => hq_nz (by rw [hq_eq, h0, mul_zero])
              have hu_deg : 1 ≤ u.natDegree := by
                by_contra hlt
                have hd0 : u.natDegree = 0 := by omega
                rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hu_irr
                exact hu_irr.not_isUnit (Polynomial.isUnit_C.mpr
                  (isUnit_iff_ne_zero.mpr fun h => hu_irr.ne_zero (by rw [h, map_zero])))
              have hdeg_eq : q.natDegree = u.natDegree + q'.natDegree := by
                rw [hq_eq, Polynomial.natDegree_mul hu_irr.ne_zero hq'_nz]
              have hq'_lt : q'.natDegree < d := by omega
              have hq'_dvd : q' ∣ M.polyToF sf ^ (q'.natDegree + 1) :=
                ih q'.natDegree hq'_lt q' rfl hq'_nz fun v hv hv_dvd =>
                  hq_irr v hv (dvd_trans hv_dvd ⟨u, by rw [hq_eq, mul_comm]⟩)
              have hmul : u * q' ∣ M.polyToF sf * M.polyToF sf ^ (q'.natDegree + 1) :=
                mul_dvd_mul hu_dvd_sf hq'_dvd
              rw [← hq_eq, ← pow_succ'] at hmul
              exact dvd_trans hmul (pow_dvd_pow _ (by omega))
      exact hdiv_pow (M.polyToF f) hf_nz fun u hu hu_dvd => (hsf_irred_iff u hu).mpr hu_dvd
  · have hb : (eng.charP == 0) = false := beq_false_of_ne hp_pr.ne_zero
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hp_pr.ne_zero]
    haveI : CharP F eng.charP := hB.charP_inst
    have hlt : (M.polyToF f).natDegree < polyDeg (B.field eng.K₀) f + 1 := by
      rw [M.polyToF_natDegree hf]; omega
    obtain ⟨hwf, hdvd, k, hprod⟩ := sepDecompFuel_spec M hp_pr (eng.factorTower B)
      (engM.factorTower_spec hB) (polyDeg (B.field eng.K₀) f + 1) 0 f hf hf_nz hlt
    exact ⟨fun ge hge => ⟨(hwf ge hge).1, (hwf ge hge).2.1, (hwf ge hge).2.2.1, (hwf ge hge).2.2.2.1⟩,
      fun ge hge => by simpa [Nat.sub_zero] using hdvd ge hge,
      k, by simpa [Nat.sub_zero] using hprod⟩

private lemma polyMapSubring_comp_X_pow {F K : Type*} [Field F] [Field K] {R : Subring F}
    (φ : R →+* K) {g : Polynomial F} (hg_R : ∀ j, g.coeff j ∈ R) (m : ℕ)
    (hcomp_R : ∀ j, (g.comp (Polynomial.X ^ m)).coeff j ∈ R) :
    polyMapSubring φ (g.comp (Polynomial.X ^ m)) hcomp_R =
      (polyMapSubring φ g hg_R).comp (Polynomial.X ^ m) := by
  have hlift : polyLiftSubring (g.comp (Polynomial.X ^ m)) hcomp_R =
      (polyLiftSubring g hg_R).comp (Polynomial.X ^ m) := by
    apply Polynomial.map_injective R.subtype Subtype.val_injective
    rw [polyLiftSubring_map_subtype, Polynomial.map_comp, polyLiftSubring_map_subtype,
      Polynomial.map_pow, Polynomial.map_X]
  unfold polyMapSubring
  rw [hlift, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]

private lemma poly_comp_X_pow_monic {F : Type*} [Field F] {g : Polynomial F}
    (hg : g.Monic) {m : ℕ} (hm : 0 < m) : (g.comp (Polynomial.X ^ m)).Monic :=
  hg.comp (Polynomial.monic_X_pow m) (by rw [Polynomial.natDegree_X_pow]; exact hm.ne')

private lemma poly_comp_X_pow_mem_subring {F : Type*} [CommRing F] {R : Subring F}
    {g : Polynomial F} (hg_R : ∀ j, g.coeff j ∈ R) (m : ℕ) :
    ∀ j, (g.comp (Polynomial.X ^ m)).coeff j ∈ R := by
  have heq : g.comp (Polynomial.X ^ m) =
      ((polyLiftSubring g hg_R).comp (Polynomial.X ^ m)).map R.subtype := by
    rw [Polynomial.map_comp, polyLiftSubring_map_subtype, Polynomial.map_pow, Polynomial.map_X]
  intro j
  rw [heq, Polynomial.coeff_map]
  exact (((polyLiftSubring g hg_R).comp (Polynomial.X ^ m)).coeff j).2

/-- Specialization root equivalence for `sepDecompTower`:
whenever `f` and every `(g, e') ∈ sepDecompTower eng B f` lie in `R[X]`, and `lc(f)` maps to `≠ 0`
under `φ : R →+* K` (with `R` local), a point `x : K` is a root of `f^φ` iff there exists
`(g, e') ∈ sepDecompTower eng B f` with `g^φ(frobPowK p e' x) = 0`! -/
lemma sepDecompTower_eval_iff {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ)
    {f : Poly (s.Elem α₀)} (hf : M.PolyValid f) (hf_nz : M.polyToF f ≠ 0)
    (hf_R : ∀ j, (M.polyToF f).coeff j ∈ R)
    (hlc_nz : φ ⟨(M.polyToF f).leadingCoeff, hf_R (M.polyToF f).natDegree⟩ ≠ 0)
    (hfac_R : ∀ ge ∈ sepDecompTower eng B f, ∀ j, (M.polyToF ge.1).coeff j ∈ R) (x : K) :
    (polyMapSubring φ (M.polyToF f) hf_R).eval x = 0 ↔
      ∃ (ge : Poly (s.Elem α₀) × ℕ) (hge : ge ∈ sepDecompTower eng B f),
        (polyMapSubring φ (M.polyToF ge.1) (hfac_R ge hge)).eval
          (frobPowK eng.charP ge.2 x) = 0 := by
  obtain ⟨hwf, hdvd, k, hprod⟩ := sepDecompTower_spec engM hB hf hf_nz
  let pExp (e : ℕ) : ℕ := if eng.charP = 0 then 1 else eng.charP ^ e
  have hpExp_pos : ∀ e, 0 < pExp e := by
    intro e; dsimp only [pExp]
    rcases engM.charP_spec with ⟨h0, _⟩ | ⟨hp_pr, _, _⟩
    · simp [h0]
    · simp [hp_pr.ne_zero, pow_pos hp_pr.pos]
  have hfrob_eq : ∀ e, x ^ pExp e = frobPowK eng.charP e x := by
    intro e; dsimp only [pExp, frobPowK]
    split_ifs <;> simp
  obtain ⟨hlc_inv_R, hlc_inv_eq⟩ := hsp.inv_mem (hf_R (M.polyToF f).natDegree) hlc_nz
  set fm : Polynomial F := Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f
  have hfm_R : ∀ j, fm.coeff j ∈ R := fun j => by
    rw [Polynomial.coeff_C_mul]; exact R.mul_mem hlc_inv_R (hf_R j)
  have hfm_mon : fm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_nz)]
  have hfm_eval : (polyMapSubring φ fm hfm_R).eval x =
      (φ ⟨(M.polyToF f).leadingCoeff, hf_R (M.polyToF f).natDegree⟩)⁻¹ *
        (polyMapSubring φ (M.polyToF f) hf_R).eval x := by
    have hmul := polyMapSubring_mul φ
      (p := Polynomial.C (M.polyToF f).leadingCoeff⁻¹) (q := M.polyToF f)
      (fun j => by rw [Polynomial.coeff_C]; split_ifs; exact hlc_inv_R; exact R.zero_mem) hf_R
    have heq : polyMapSubring φ fm hfm_R =
        Polynomial.C (φ ⟨(M.polyToF f).leadingCoeff⁻¹, hlc_inv_R⟩) *
          polyMapSubring φ (M.polyToF f) hf_R := by
      rw [← polyMapSubring_C φ (M.polyToF f).leadingCoeff⁻¹ hlc_inv_R, ← hmul]
    change φ ⟨(M.polyToF f).leadingCoeff⁻¹, hlc_inv_R⟩ =
      (φ ⟨(M.polyToF f).leadingCoeff, hf_R (M.polyToF f).natDegree⟩)⁻¹ at hlc_inv_eq
    rw [heq, Polynomial.eval_mul, Polynomial.eval_C, hlc_inv_eq]
  constructor
  · intro hf0
    have hfm0 : (polyMapSubring φ fm hfm_R).eval x = 0 := by rw [hfm_eval, hf0, mul_zero]
    set P : Polynomial F :=
      ((sepDecompTower eng B f).map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod ^ k
    have hP_R : ∀ j, P.coeff j ∈ R := by
      have hprod_R : ∀ (l : List (Poly (s.Elem α₀) × ℕ)),
          (∀ ge ∈ l, ∀ j, (M.polyToF ge.1).coeff j ∈ R) →
          ∀ j, (l.map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod.coeff j ∈ R := by
        intro l
        induction l with
        | nil => intro _ j; rw [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem
        | cons ge rest ih =>
            intro hl j
            rw [List.map_cons, List.prod_cons, Polynomial.coeff_mul]
            exact R.sum_mem fun y _ => R.mul_mem
              (poly_comp_X_pow_mem_subring (hl ge (List.mem_cons_self ..)) (pExp ge.2) y.1)
              (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) y.2)
      have hpow_R : ∀ (q : Polynomial F) (m : ℕ), (∀ j, q.coeff j ∈ R) → ∀ j, (q ^ m).coeff j ∈ R := by
        intro q m hq
        induction m with
        | zero => intro j; rw [pow_zero, Polynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem
        | succ m ihm =>
            intro j; rw [pow_succ, Polynomial.coeff_mul]
            exact R.sum_mem fun y _ => R.mul_mem (ihm y.1) (hq y.2)
      exact hpow_R _ k (hprod_R _ hfac_R)
    have hfm_dvd_P : fm ∣ P := dvd_trans ⟨Polynomial.C (M.polyToF f).leadingCoeff, by
      dsimp only [fm]
      calc M.polyToF f = 1 * M.polyToF f := (one_mul _).symm
        _ = Polynomial.C ((M.polyToF f).leadingCoeff⁻¹ * (M.polyToF f).leadingCoeff) * M.polyToF f := by
            rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_nz), map_one]
        _ = _ := by rw [map_mul]; ring⟩ hprod
    obtain ⟨Q, hPQ⟩ := hfm_dvd_P
    have hQ_R : ∀ j, Q.coeff j ∈ R := div_by_monic_mem_subring hfm_mon hfm_R hP_R hPQ
    have hP0 : (polyMapSubring φ P hP_R).eval x = 0 := by
      have heq : polyMapSubring φ P hP_R = polyMapSubring φ fm hfm_R * polyMapSubring φ Q hQ_R := by
        rw [← polyMapSubring_mul φ hfm_R hQ_R]
        ext j; simp [polyMapSubring_coeff, hPQ]
      rw [heq, Polynomial.eval_mul, hfm0, zero_mul]
    have hprod_eval : ∀ (l : List (Poly (s.Elem α₀) × ℕ))
        (hl : ∀ ge ∈ l, ∀ j, (M.polyToF ge.1).coeff j ∈ R)
        (hl_prod_R : ∀ j, (l.map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod.coeff j ∈ R),
        (polyMapSubring φ (l.map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod hl_prod_R).eval x = 0 →
        ∃ (ge : Poly (s.Elem α₀) × ℕ) (hge : ge ∈ l),
          (polyMapSubring φ (M.polyToF ge.1) (hl ge hge)).eval (frobPowK eng.charP ge.2 x) = 0 := by
      intro l
      induction l with
      | nil =>
          intro _ hl_R h0
          have h0' : (polyMapSubring φ 1 hl_R).eval x = 0 := h0
          have h1 : polyMapSubring φ 1 hl_R = 1 :=
            (polyMapSubring_proof_irrel φ _ _ _).trans (polyMapSubring_one φ)
          rw [h1, Polynomial.eval_one] at h0'
          exact absurd h0' one_ne_zero
      | cons ge rest ih =>
          intro hl hl_R h0
          have hge_R := poly_comp_X_pow_mem_subring (hl ge (List.mem_cons_self ..)) (pExp ge.2)
          have hrest_R : ∀ j, (rest.map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod.coeff j ∈ R := by
            have : ∀ (l' : List (Poly (s.Elem α₀) × ℕ)),
                (∀ g' ∈ l', ∀ j, (M.polyToF g'.1).coeff j ∈ R) →
                ∀ j, (l'.map fun g' => (M.polyToF g'.1).comp (Polynomial.X ^ pExp g'.2)).prod.coeff j ∈ R := by
              intro l'; induction l' with
              | nil => intro _ j; rw [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem
              | cons a r ihr =>
                  intro ha j; rw [List.map_cons, List.prod_cons, Polynomial.coeff_mul]
                  exact R.sum_mem fun y _ => R.mul_mem
                    (poly_comp_X_pow_mem_subring (ha a (List.mem_cons_self ..)) (pExp a.2) y.1)
                    (ihr (fun b hb => ha b (List.mem_cons_of_mem _ hb)) y.2)
            exact this rest (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          have hmul : polyMapSubring φ ((ge :: rest).map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod hl_R =
              polyMapSubring φ ((M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)) hge_R *
              polyMapSubring φ (rest.map fun ge => (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod hrest_R := by
            rw [← polyMapSubring_mul φ hge_R hrest_R]
            ext j; simp [polyMapSubring_coeff]
          rw [hmul, Polynomial.eval_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · refine ⟨ge, List.mem_cons_self .., ?_⟩
            rw [polyMapSubring_comp_X_pow φ (hl ge (List.mem_cons_self ..)) (pExp ge.2) hge_R,
              Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hfrob_eq] at h1
            exact h1
          · obtain ⟨g', hg', hev⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hrest_R h2
            exact ⟨g', List.mem_cons_of_mem _ hg', hev⟩
    -- Extract base polynomial evaluation = 0 from `P^φ(x) = (base^φ(x))^k = 0`:
    have hbase_R : ∀ j, ((sepDecompTower eng B f).map fun ge =>
        (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod.coeff j ∈ R := by
      have : ∀ (l' : List (Poly (s.Elem α₀) × ℕ)),
          (∀ g' ∈ l', ∀ j, (M.polyToF g'.1).coeff j ∈ R) →
          ∀ j, (l'.map fun g' => (M.polyToF g'.1).comp (Polynomial.X ^ pExp g'.2)).prod.coeff j ∈ R := by
        intro l'; induction l' with
        | nil => intro _ j; rw [List.map_nil, List.prod_nil, Polynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem
        | cons a r ihr =>
            intro ha j; rw [List.map_cons, List.prod_cons, Polynomial.coeff_mul]
            exact R.sum_mem fun y _ => R.mul_mem
              (poly_comp_X_pow_mem_subring (ha a (List.mem_cons_self ..)) (pExp a.2) y.1)
              (ihr (fun b hb => ha b (List.mem_cons_of_mem _ hb)) y.2)
      exact this _ hfac_R
    have hpow_eval : polyMapSubring φ P hP_R =
        (polyMapSubring φ ((sepDecompTower eng B f).map fun ge =>
          (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod hbase_R) ^ k := by
      unfold polyMapSubring
      have hlift : polyLiftSubring P hP_R =
          (polyLiftSubring ((sepDecompTower eng B f).map fun ge =>
            (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).prod hbase_R) ^ k := by
        apply Polynomial.map_injective R.subtype Subtype.val_injective
        rw [polyLiftSubring_map_subtype, Polynomial.map_pow, polyLiftSubring_map_subtype]
      rw [hlift, Polynomial.map_pow]
    rw [hpow_eval, Polynomial.eval_pow] at hP0
    exact hprod_eval _ hfac_R hbase_R (eq_zero_of_pow_eq_zero hP0)
  · rintro ⟨ge, hge, hge0⟩
    have hge_mon : ((M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)).Monic :=
      poly_comp_X_pow_monic (hwf ge hge).2.1 (hpExp_pos ge.2)
    have hge_comp_R := poly_comp_X_pow_mem_subring (hfac_R ge hge) (pExp ge.2)
    obtain ⟨Q, hQ⟩ := hdvd ge hge
    have hQ_R : ∀ j, Q.coeff j ∈ R := div_by_monic_mem_subring hge_mon hge_comp_R hf_R hQ
    have hmul : polyMapSubring φ (M.polyToF f) hf_R =
        polyMapSubring φ ((M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2)) hge_comp_R *
        polyMapSubring φ Q hQ_R := by
      rw [← polyMapSubring_mul φ hge_comp_R hQ_R]
      have hQ' : M.polyToF f = (M.polyToF ge.1).comp (Polynomial.X ^ pExp ge.2) * Q := hQ
      ext j; simp only [polyMapSubring_coeff]
      congr 1; apply Subtype.ext; exact congr_arg (fun r : Polynomial F => r.coeff j) hQ'
    rw [hmul, Polynomial.eval_mul,
      polyMapSubring_comp_X_pow φ (hfac_R ge hge) (pExp ge.2) hge_comp_R,
      Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hfrob_eq, hge0, zero_mul]

end FODecide.FinFields

