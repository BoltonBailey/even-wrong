module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroups

/-!
# Relative Quantifier Elimination and Decision Procedure for Ordered Abelian Groups

This file completes the computable decision procedure for `Th(OAG)` on top of the algebraic
foundations in `OrderedAbelianGroups.lean` and the colored linear order decision procedure in
`ColoredOrders.lean`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

/-! ## Section 1: Substitution, Coefficient Clearing, and Scaling -/

section SubstAndScale

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Helper: positive natural multiple of a negative element is negative. -/
private theorem nsmul_neg_of_neg {k : ℕ} (hk : 1 ≤ k) {a : G} (ha : a < 0) : k • a < 0 := by
  have h1 : 0 < k • (-a) := nsmul_pos (neg_pos.2 ha) (by omega)
  rw [smul_neg, neg_pos] at h1
  exact h1

/-- Computable `p`-adic valuation of a positive natural number `m` (returns `0` if `p ≤ 1` or `m = 0`). -/
def natValAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m =>
    if m % p = 0 then 1 + natValAux p fuel (m / p) else 0

def natVal (p m : ℕ) : ℕ :=
  if p ≤ 1 ∨ m = 0 then 0 else natValAux p m m

private theorem natValAux_spec {p : ℕ} (hp : 2 ≤ p) :
    ∀ (fuel m : ℕ), 1 ≤ m → m ≤ fuel →
      p ^ (natValAux p fuel m) ∣ m ∧ ¬ (p ∣ (m / p ^ (natValAux p fuel m)))
  | 0, m, hm1, hle => by omega
  | fuel + 1, m, hm1, hle => by
    simp only [natValAux]
    split_ifs with hmod
    · have hdiv_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
      have hdiv_lt : m / p < m := Nat.div_lt_self (by omega) hp
      have ⟨hdvd, hndvd⟩ := natValAux_spec hp fuel (m / p) hdiv_pos (by omega)
      have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      rw [Nat.add_comm 1, pow_succ']
      constructor
      · conv_rhs => rw [hm_eq]
        exact Nat.mul_dvd_mul_left p hdvd
      · have hdiv_eq : m / (p * p ^ natValAux p fuel (m / p)) = (m / p) / p ^ natValAux p fuel (m / p) := by
          rw [← Nat.div_div_eq_div_mul]
        rw [hdiv_eq]
        exact hndvd
    · rw [pow_zero, Nat.div_one]
      exact ⟨one_dvd m, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)⟩

theorem natVal_spec {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    p ^ (natVal p m) ∣ m ∧ Nat.Coprime p (m / p ^ (natVal p m)) := by
  have hcond : ¬ (p ≤ 1 ∨ m = 0) := by have := hp.two_le; omega
  simp only [natVal, hcond, ↓reduceIte]
  obtain ⟨hdvd, hndvd⟩ := natValAux_spec hp.two_le m m hm (le_refl m)
  exact ⟨hdvd, hp.coprime_iff_not_dvd.2 hndvd⟩

/-- Scaling equivalence for convex-subgroup congruences: if `p` is prime, `s ≥ 1`, `v = natVal p s`,
    and `e ≥ 1`, then `s • w ∈ H + p^(e+v) • G ↔ w ∈ H + p^e • G`. -/
theorem nsmul_mem_add_prime_pow_iff {p e s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (H : CSub G) (w : G) :
    (∃ h ∈ H, ∃ g : G, s • w = h + (p ^ (e + natVal p s)) • g) ↔
    (∃ h ∈ H, ∃ g : G, w = h + (p ^ e) • g) := by
  obtain ⟨hdvd, hcop⟩ := natVal_spec hp hs
  set v := natVal p s
  set q := s / p ^ v
  have hs_eq : s = p ^ v * q := (Nat.mul_div_cancel' hdvd).symm
  constructor
  · rintro ⟨h, hh, g, heq⟩
    have hpv_pos : 1 ≤ p ^ v := Nat.one_le_pow v p hp.pos
    have hmem_pv : (p ^ v) • (q • w - (p ^ e) • g) ∈ H := by
      have h1 : (p ^ v) • (q • w - (p ^ e) • g) = h := by
        rw [smul_sub, ← mul_smul, ← hs_eq, ← mul_smul, ← pow_add, Nat.add_comm v e, heq]; abel
      rwa [h1]
    have hqw : q • w - (p ^ e) • g ∈ H := H.mem_of_nsmul_mem' hpv_pos hmem_pv
    have hcop_pe : Nat.Coprime q (p ^ e) := (hcop.symm).pow_right e
    let u : ℤ := Nat.gcdA q (p ^ e)
    let r : ℤ := Nat.gcdB q (p ^ e)
    have hbez := Nat.gcd_eq_gcd_ab q (p ^ e)
    rw [hcop_pe.gcd_eq_one, Nat.cast_one] at hbez
    have huv : (q : ℤ) * u + ((p ^ e : ℕ) : ℤ) * r = 1 := hbez.symm
    refine ⟨u • (q • w - (p ^ e) • g), H.zsmul_mem hqw u, u • g + r • w, ?_⟩
    have h1 : w = ((q : ℤ) * u + ((p ^ e : ℕ) : ℤ) * r) • w := by rw [huv, one_zsmul]
    conv_lhs => rw [h1]
    have hcomm : u • ((p ^ e) • g) = (p ^ e) • (u • g) := by
      rw [← natCast_zsmul g (p ^ e), ← mul_zsmul, mul_comm u _, mul_zsmul, natCast_zsmul]
    have hcomm2 : r • ((p ^ e) • w) = (p ^ e) • (r • w) := by
      rw [← natCast_zsmul w (p ^ e), ← mul_zsmul, mul_comm r _, mul_zsmul, natCast_zsmul]
    rw [add_zsmul, mul_comm (q : ℤ) u, mul_zsmul, natCast_zsmul,
        mul_comm ((p ^ e : ℕ) : ℤ) r, mul_zsmul, natCast_zsmul, smul_add, smul_sub, hcomm, hcomm2]
    abel
  · rintro ⟨h, hh, g, rfl⟩
    refine ⟨s • h, H.nsmul_mem hh s, q • g, ?_⟩
    have h1 : s • ((p ^ e) • g) = (p ^ (e + v)) • (q • g) := by
      rw [hs_eq, ← mul_smul, ← mul_smul]
      congr 1
      rw [mul_assoc, mul_comm q (p ^ e), ← mul_assoc, ← pow_add, Nat.add_comm v e]
    rw [smul_add, h1]

/-- Substitute a `LinTerm n` for group variable `0` in an `OAGAtom (n + 1) m`. -/
def OAGAtom.substG0 {n m : ℕ} (u : LinTerm n) : OAGAtom (n + 1) m → OAGAtom n m
  | .eq0 t => .eq0 (t.subst0 u)
  | .lt0 t => .lt0 (t.subst0 u)
  | .congr t s k p e => .congr (t.subst0 u) s k p e
  | .congrPlus t s p e => .congrPlus (t.subst0 u) s p e
  | .congrPlusMod t s p k e => .congrPlusMod (t.subst0 u) s p k e
  | .discPos t s k => .discPos (t.subst0 u) s k
  | .subLt s1 s2 => .subLt s1 s2
  | .subEq s1 s2 => .subEq s1 s2
  | .isDisc s => .isDisc s
  | .hasDim p s1 s2 r => .hasDim p s1 s2 r
  | .hasJumpDim p s r => .hasJumpDim p s r
  | .hasQuotDim p s k1 k2 r => .hasQuotDim p s k1 k2 r

@[simp] theorem OAGAtom.realize_substG0 {n m : ℕ} (xs : Fin n → G) (Hs : Fin m → CSub G)
    (u : LinTerm n) (a : OAGAtom (n + 1) m) :
    (a.substG0 u).Realize xs Hs ↔ a.Realize (Fin.cons (u.eval xs) xs) Hs := by
  cases a <;> simp [substG0, Realize]

/-- Substitute a `LinTerm n` for group variable `0` in a group-quantifier-free `OAGForm (n + 1) m`. -/
def OAGForm.substG0 {n m : ℕ} (u : LinTerm n) (φ : OAGForm (n + 1) m) : OAGForm n m :=
  match φ with
  | .atom a => .atom (a.substG0 u)
  | .falsum => .falsum
  | .imp φ ψ => .imp (φ.substG0 u) (ψ.substG0 u)
  | .exG φ => .exG (φ.substG0 u.shift)
  | .exS p φ => .exS p (φ.substG0 u)
  | .exJ φ => .exJ (φ.substG0 u)

theorem OAGForm.isGroupQF_substG0 {n m : ℕ} (u : LinTerm n) (φ : OAGForm (n + 1) m) :
    (φ.substG0 u).isGroupQF = φ.isGroupQF := by
  match φ with
  | .atom _ => simp [substG0, isGroupQF]
  | .falsum => simp [substG0, isGroupQF]
  | .imp φ ψ => simp [substG0, isGroupQF, isGroupQF_substG0 u φ, isGroupQF_substG0 u ψ]
  | .exG _ => simp [substG0, isGroupQF]
  | .exS _ φ => simp only [substG0, isGroupQF]; exact isGroupQF_substG0 u φ
  | .exJ φ => simp only [substG0, isGroupQF]; exact isGroupQF_substG0 u φ

theorem OAGForm.realize_substG0 {n m : ℕ} (u : LinTerm n) (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (xs : Fin n → G) (Hs : Fin m → CSub G) :
    (φ.substG0 u).Realize xs Hs ↔ φ.Realize (Fin.cons (u.eval xs) xs) Hs := by
  match φ with
  | .atom a => simp only [substG0, Realize]; exact a.realize_substG0 xs Hs u
  | .falsum => simp [substG0, Realize]
  | .imp φ ψ =>
    simp only [isGroupQF, Bool.and_eq_true] at hqf
    simp only [substG0, Realize, realize_substG0 u φ hqf.1 xs Hs, realize_substG0 u ψ hqf.2 xs Hs]
  | .exG _ => simp [isGroupQF] at hqf
  | .exS p φ =>
    simp only [substG0, Realize]
    exact exists_congr fun H => and_congr_right fun _ => realize_substG0 u φ hqf xs (Fin.cons H Hs)
  | .exJ φ =>
    simp only [substG0, Realize]
    exact exists_congr fun H => and_congr_right fun _ => realize_substG0 u φ hqf xs (Fin.cons H Hs)

/-- Compute the positive LCM of `|t 0|` over all atoms of `φ` with `t 0 ≠ 0`. -/
def OAGAtom.coeff0 {n m : ℕ} : OAGAtom (n + 1) m → ℕ
  | .eq0 t => if t 0 = 0 then 1 else (t 0).natAbs
  | .lt0 t => if t 0 = 0 then 1 else (t 0).natAbs
  | .congr t _ _ _ _ => if t 0 = 0 then 1 else (t 0).natAbs
  | .congrPlus t _ _ _ => if t 0 = 0 then 1 else (t 0).natAbs
  | .congrPlusMod t _ _ _ _ => if t 0 = 0 then 1 else (t 0).natAbs
  | .discPos t _ _ => if t 0 = 0 then 1 else (t 0).natAbs
  | _ => 1

theorem OAGAtom.coeff0_pos {n m : ℕ} (a : OAGAtom (n + 1) m) : 1 ≤ a.coeff0 := by
  cases a <;> simp only [coeff0] <;> (try split_ifs) <;> omega

def OAGForm.lcmCoeff0 {n m : ℕ} (φ : OAGForm (n + 1) m) : ℕ :=
  match φ with
  | .atom a => a.coeff0
  | .falsum => 1
  | .imp φ ψ => Nat.lcm φ.lcmCoeff0 ψ.lcmCoeff0
  | .exG _ => 1
  | .exS _ φ => φ.lcmCoeff0
  | .exJ φ => φ.lcmCoeff0

theorem OAGForm.lcmCoeff0_pos {n m : ℕ} (φ : OAGForm (n + 1) m) : 1 ≤ φ.lcmCoeff0 := by
  match φ with
  | .atom a => simp only [lcmCoeff0]; exact a.coeff0_pos
  | .falsum => simp only [lcmCoeff0]; exact le_refl 1
  | .imp φ ψ =>
    simp only [lcmCoeff0]
    have h1 := lcmCoeff0_pos φ
    have h2 := lcmCoeff0_pos ψ
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  | .exG _ => simp only [lcmCoeff0]; exact le_refl 1
  | .exS _ φ => simp only [lcmCoeff0]; exact lcmCoeff0_pos φ
  | .exJ φ => simp only [lcmCoeff0]; exact lcmCoeff0_pos φ

/-- Replace `t(x)` with `y + (M / |c|) • tail(t)` (when `c > 0`) or `y - (M / |c|) • tail(t)`
    (when `c < 0`, negating `t` so the coefficient of `y` is `+1`). -/
def LinTerm.scaleHead {n : ℕ} (M : ℕ) (t : LinTerm (n + 1)) : LinTerm (n + 1) :=
  if t 0 = 0 then t
  else
    let s : ℤ := (M / (t 0).natAbs : ℕ)
    let sg : ℤ := if 0 < t 0 then s else -s
    Fin.cases 1 (fun i => sg * t i.succ)

theorem LinTerm.eval_scaleHead {n : ℕ} {M : ℕ} {t : LinTerm (n + 1)}
    (hdvd : t 0 ≠ 0 → (t 0).natAbs ∣ M) (x : G) (xs : Fin n → G) :
    let s := M / (t 0).natAbs
    if t 0 = 0 then (t.scaleHead M).eval (Fin.cons (M • x) xs) = t.eval (Fin.cons x xs)
    else if 0 < t 0 then (t.scaleHead M).eval (Fin.cons (M • x) xs) = s • t.eval (Fin.cons x xs)
    else (t.scaleHead M).eval (Fin.cons (M • x) xs) = -(s • t.eval (Fin.cons x xs)) := by
  dsimp only
  split_ifs with h0 hpos
  · simp [scaleHead, h0, eval_cons]
  · simp only [scaleHead, h0, hpos, ↓reduceIte, eval_cons, Fin.cases_zero, one_zsmul]
    have htail : LinTerm.tail (fun i => Fin.cases (motive := fun _ => ℤ) (1 : ℤ)
        (fun i : Fin n => ((M / (t 0).natAbs : ℕ) : ℤ) * t i.succ) i) =
        LinTerm.smul ((M / (t 0).natAbs : ℕ) : ℤ) t.tail := rfl
    rw [htail, eval_smul, smul_add, natCast_zsmul]
    have hM : M = (M / (t 0).natAbs) * (t 0).natAbs := (Nat.div_mul_cancel (hdvd h0)).symm
    have ht0 : ((t 0).natAbs : ℤ) = t 0 := Int.natAbs_of_nonneg (le_of_lt hpos)
    have h1 : M • x = (M / (t 0).natAbs) • (t 0 • x) := by
      conv_lhs => rw [hM]
      rw [mul_smul, ← natCast_zsmul x (t 0).natAbs, ht0]
    rw [h1]
  · simp only [scaleHead, h0, hpos, ↓reduceIte, eval_cons, Fin.cases_zero, one_zsmul]
    have htail : LinTerm.tail (fun i => Fin.cases (motive := fun _ => ℤ) (1 : ℤ)
        (fun i : Fin n => -((M / (t 0).natAbs : ℕ) : ℤ) * t i.succ) i) =
        LinTerm.smul (-((M / (t 0).natAbs : ℕ) : ℤ)) t.tail := rfl
    rw [htail, eval_smul, smul_add, neg_zsmul, natCast_zsmul]
    have hM : M = (M / (t 0).natAbs) * (t 0).natAbs := (Nat.div_mul_cancel (hdvd h0)).symm
    have hneg : t 0 < 0 := lt_of_le_of_ne (not_lt.1 hpos) h0
    have ht0 : -((t 0).natAbs : ℤ) = t 0 := by omega
    have h1 : M • x = -((M / (t 0).natAbs) • (t 0 • x)) := by
      have hneg_smul : (t 0) • x = -(((t 0).natAbs : ℤ) • x) := by
        conv_lhs => rw [← ht0]
        rw [neg_zsmul]
      conv_lhs => rw [hM]
      rw [mul_smul, ← natCast_zsmul x (t 0).natAbs, hneg_smul, smul_neg, neg_neg]
    rw [h1]; abel

/-- Scale an atom so that `t 0 ∈ {0, 1}` when `y = M • x` (for `M` a multiple of `a.coeff0`).
    Assumes every `congr` / `congrPlus` with `e ≥ 1` has `p.Prime`. -/
def OAGAtom.scale0 {n m : ℕ} (M : ℕ) : OAGAtom (n + 1) m → OAGForm (n + 1) m
  | .eq0 t => .atom (.eq0 (t.scaleHead M))
  | .lt0 t =>
    if t 0 = 0 ∨ 0 < t 0 then .atom (.lt0 (t.scaleHead M))
    else .and (.not (.atom (.lt0 (t.scaleHead M)))) (.not (.atom (.eq0 (t.scaleHead M))))
  | .congr t s k p e =>
    if t 0 = 0 then .atom (.congr t s k p e)
    else
      let fac := M / (t 0).natAbs
      let k' : ℤ := if 0 < t 0 then (fac : ℤ) * k else -((fac : ℤ) * k)
      let e' := if e = 0 then 0 else e + natVal p fac
      .atom (.congr (t.scaleHead M) s k' p e')
  | .congrPlus t s p e =>
    if t 0 = 0 then .atom (.congrPlus t s p e)
    else
      let fac := M / (t 0).natAbs
      let e' := if e = 0 then 0 else e + natVal p fac
      .atom (.congrPlus (t.scaleHead M) s p e')
  | .congrPlusMod t s p k e =>
    if t 0 = 0 then .atom (.congrPlusMod t s p k e)
    else
      let fac := M / (t 0).natAbs
      let v := natVal p fac
      let k' := if k = 0 then 0 else k + v
      let e' := if e = 0 then 0 else e + v
      .atom (.congrPlusMod (t.scaleHead M) s p k' e')
  | .discPos t s k =>
    if t 0 = 0 then .atom (.discPos t s k)
    else
      let fac := M / (t 0).natAbs
      let k' : ℤ := if 0 < t 0 then (fac : ℤ) * k else -((fac : ℤ) * k)
      if 0 < t 0 then .atom (.discPos (t.scaleHead M) s k')
      else if k = 0 then
        .and (.not (.atom (.discPos (t.scaleHead M) s 0)))
             (.not (.atom (.congr (t.scaleHead M) s 0 0 0)))
      else
        .and (.atom (.isDisc s))
          (.and (.not (.atom (.discPos (t.scaleHead M) s k')))
                (.not (.atom (.congr (t.scaleHead M) s k' 0 0))))
  | a => .atom a

/-- Well-formedness of prime moduli in atoms (`e ≥ 1 → p.Prime`). -/
def OAGAtom.primesValid {n m : ℕ} : OAGAtom n m → Prop
  | .congr _ _ _ p e => e ≠ 0 → p.Prime
  | .congrPlus _ _ p e => e ≠ 0 → p.Prime
  | .congrPlusMod _ _ p _ e => e ≠ 0 → p.Prime
  | .hasDim p _ _ _ => p.Prime
  | .hasJumpDim p _ _ => p.Prime
  | .hasQuotDim p _ _ _ _ => p.Prime
  | _ => True

def OAGForm.primesValid : ∀ {n m : ℕ}, OAGForm n m → Prop
  | _, _, .atom a => a.primesValid
  | _, _, .falsum => True
  | _, _, .imp φ ψ => φ.primesValid ∧ ψ.primesValid
  | _, _, .exG φ => φ.primesValid
  | _, _, .exS p φ => p.Prime ∧ φ.primesValid
  | _, _, .exJ φ => φ.primesValid

theorem OAGAtom.realize_scale0 {n m : ℕ} {M : ℕ} (hM : 1 ≤ M) (a : OAGAtom (n + 1) m)
    (hdvd : a.coeff0 ∣ M) (hpv : a.primesValid) (x : G) (xs : Fin n → G) (Hs : Fin m → CSub G) :
    (a.scale0 M).Realize (Fin.cons (M • x) xs) Hs ↔ a.Realize (Fin.cons x xs) Hs := by
  cases a with
  | eq0 t =>
    simp only [scale0, OAGForm.Realize, OAGAtom.Realize]
    by_cases h0 : t 0 = 0
    · have := LinTerm.eval_scaleHead (M := M) (t := t) (fun h => absurd h0 h) x xs
      simp only [h0, ↓reduceIte] at this; rw [this]
    · have hdvd' : (t 0).natAbs ∣ M := by simpa [coeff0, h0] using hdvd
      have hfac_pos : 1 ≤ M / (t 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (Int.natAbs_pos.2 h0)
      have hsc := LinTerm.eval_scaleHead (fun _ => hdvd') x xs
      simp only [h0, ↓reduceIte] at hsc
      split_ifs at hsc with hpos
      · rw [hsc]; exact ⟨fun h => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (nsmul_neg_of_neg hfac_pos hlt) h
          · exact ne_of_gt (nsmul_pos hgt (by omega)) h, fun h => by rw [h, smul_zero]⟩
      · rw [hsc, neg_eq_zero]; exact ⟨fun h => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (nsmul_neg_of_neg hfac_pos hlt) h
          · exact ne_of_gt (nsmul_pos hgt (by omega)) h, fun h => by rw [h, smul_zero]⟩
  | lt0 t =>
    simp only [scale0]
    by_cases h0 : t 0 = 0
    · have hsc := LinTerm.eval_scaleHead (M := M) (t := t) (fun h => absurd h0 h) x xs
      simp only [h0, true_or, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize] at hsc ⊢
      rw [hsc]
    · have hdvd' : (t 0).natAbs ∣ M := by simpa [coeff0, h0] using hdvd
      have hfac_pos : 1 ≤ M / (t 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (Int.natAbs_pos.2 h0)
      have hsc := LinTerm.eval_scaleHead (fun _ => hdvd') x xs
      simp only [h0, ↓reduceIte] at hsc
      by_cases hpos : 0 < t 0
      · simp only [h0, hpos, or_true, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize] at hsc ⊢
        rw [hsc]
        constructor
        · intro hlt
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt'
          · rw [heq, smul_zero] at hlt; exact lt_irrefl 0 hlt
          · exact lt_asymm hlt (nsmul_neg_of_neg hfac_pos hlt')
        · intro hlt; exact nsmul_pos hlt (by omega)
      · simp only [h0, hpos, or_self, ↓reduceIte, OAGForm.realize_and, OAGForm.realize_not,
          OAGForm.Realize, OAGAtom.Realize] at hsc ⊢
        rw [hsc]
        constructor
        · rintro ⟨hnotpos, hne0⟩
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt'
          · exact hne0 (by rw [heq, smul_zero, neg_zero])
          · exact hnotpos (neg_pos.2 (nsmul_neg_of_neg hfac_pos hlt'))
        · intro hlt
          have hp := nsmul_pos hlt (Nat.ne_of_gt hfac_pos)
          exact ⟨not_lt.2 (le_of_lt (neg_neg_of_pos hp)), ne_of_lt (neg_neg_of_pos hp)⟩
  | congr t s k p e =>
    simp only [scale0]
    by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      simp only [LinTerm.eval_cons, h0, zero_zsmul, zero_add]
    · have hdvd' : (t 0).natAbs ∣ M := by simpa [coeff0, h0] using hdvd
      have hfac_pos : 1 ≤ M / (t 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (Int.natAbs_pos.2 h0)
      have hsc := LinTerm.eval_scaleHead (fun _ => hdvd') x xs
      simp only [h0, ↓reduceIte] at hsc
      simp only [h0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      set fac := M / (t 0).natAbs
      set H := s.eval Hs
      set v := t.eval (Fin.cons x xs)
      -- Helper for scaling membership in `H` or `H + p^e • G`
      have hmem_iff : ∀ w : G,
          (if (if e = 0 then 0 else e + natVal p fac) = 0 then fac • w ∈ H
           else ∃ h ∈ H, ∃ g : G, fac • w = h + (p ^ (if e = 0 then 0 else e + natVal p fac)) • g) ↔
          (if e = 0 then w ∈ H else ∃ h ∈ H, ∃ g : G, w = h + (p ^ e) • g) := by
        intro w
        by_cases he : e = 0
        · simp only [he, ↓reduceIte]
          exact ⟨H.mem_of_nsmul_mem' hfac_pos, fun hw => H.nsmul_mem hw fac⟩
        · have he' : e + natVal p fac ≠ 0 := by omega
          simp only [he, he', ↓reduceIte]
          exact nsmul_mem_add_prime_pow_iff (hpv he) hfac_pos H w
      have hneg_iff : ∀ w : G,
          (if (if e = 0 then 0 else e + natVal p fac) = 0 then -(fac • w) ∈ H
           else ∃ h ∈ H, ∃ g : G, -(fac • w) = h + (p ^ (if e = 0 then 0 else e + natVal p fac)) • g) ↔
          (if e = 0 then w ∈ H else ∃ h ∈ H, ∃ g : G, w = h + (p ^ e) • g) := by
        intro w
        rw [← hmem_iff w]
        by_cases he : e = 0
        · simp only [he, ↓reduceIte]
          exact ⟨fun h => by simpa using H.neg_mem h, H.neg_mem⟩
        · have he' : e + natVal p fac ≠ 0 := by omega
          simp only [he, he', ↓reduceIte]
          constructor
          · rintro ⟨h, hh, g, heq⟩
            refine ⟨-h, H.neg_mem hh, -g, ?_⟩
            have h1 := congrArg Neg.neg heq
            rw [neg_neg] at h1; rw [h1, smul_neg]; abel
          · rintro ⟨h, hh, g, heq⟩
            refine ⟨-h, H.neg_mem hh, -g, ?_⟩
            rw [heq, smul_neg]; abel
      by_cases hpos : 0 < t 0
      · simp only [hpos, ↓reduceIte] at hsc ⊢
        rw [hsc]
        by_cases hk : k = 0
        · simp only [hk, mul_zero, ↓reduceIte]; exact hmem_iff v
        · have hk' : (fac : ℤ) * k ≠ 0 := mul_ne_zero (by omega) hk
          simp only [hk, hk', ↓reduceIte]
          refine exists_congr fun step => and_congr_right fun _ => ?_
          have heq : fac • v - ((fac : ℤ) * k) • step = fac • (v - k • step) := by
            rw [smul_sub, mul_zsmul, natCast_zsmul]
          rw [heq]; exact hmem_iff (v - k • step)
      · simp only [hpos, ↓reduceIte] at hsc ⊢
        rw [hsc]
        by_cases hk : k = 0
        · simp only [hk, mul_zero, neg_zero, ↓reduceIte]; exact hneg_iff v
        · have hk' : -((fac : ℤ) * k) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by omega) hk)
          simp only [hk, hk', ↓reduceIte]
          refine exists_congr fun step => and_congr_right fun _ => ?_
          have heq : -(fac • v) - (-((fac : ℤ) * k)) • step = -(fac • (v - k • step)) := by
            rw [smul_sub, neg_zsmul, mul_zsmul, natCast_zsmul]; abel
          rw [heq]; exact hneg_iff (v - k • step)
  | congrPlus t s p e =>
    simp only [scale0]
    by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      simp only [LinTerm.eval_cons, h0, zero_zsmul, zero_add]
    · have hdvd' : (t 0).natAbs ∣ M := by simpa [coeff0, h0] using hdvd
      have hfac_pos : 1 ≤ M / (t 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (Int.natAbs_pos.2 h0)
      have hsc := LinTerm.eval_scaleHead (fun _ => hdvd') x xs
      simp only [h0, ↓reduceIte] at hsc
      simp only [h0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      set fac := M / (t 0).natAbs
      refine forall_congr' fun H' => imp_congr_right fun _ => ?_
      by_cases hpos : 0 < t 0
      · simp only [hpos, ↓reduceIte] at hsc
        rw [hsc]
        by_cases he : e = 0
        · simp only [he, ↓reduceIte]
          exact ⟨H'.mem_of_nsmul_mem' hfac_pos, fun hw => H'.nsmul_mem hw fac⟩
        · have he' : e + natVal p fac ≠ 0 := by omega
          simp only [he, he', ↓reduceIte]
          exact nsmul_mem_add_prime_pow_iff (hpv he) hfac_pos H' _
      · simp only [hpos, ↓reduceIte] at hsc
        rw [hsc]
        by_cases he : e = 0
        · simp only [he, ↓reduceIte]
          exact ⟨fun hw => H'.mem_of_nsmul_mem' hfac_pos (by simpa using H'.neg_mem hw),
                 fun hw => H'.neg_mem (H'.nsmul_mem hw fac)⟩
        · have he' : e + natVal p fac ≠ 0 := by omega
          simp only [he, he', ↓reduceIte]
          trans (∃ h ∈ H', ∃ g : G, fac • t.eval (Fin.cons x xs) = h + (p ^ (e + natVal p fac)) • g)
          · constructor
            · rintro ⟨h, hh, g, heq⟩
              refine ⟨-h, H'.neg_mem hh, -g, ?_⟩
              have h1 := congrArg Neg.neg heq
              rw [neg_neg] at h1; rw [h1, smul_neg]; abel
            · rintro ⟨h, hh, g, heq⟩
              refine ⟨-h, H'.neg_mem hh, -g, ?_⟩
              rw [heq, smul_neg]; abel
          · exact nsmul_mem_add_prime_pow_iff (hpv he) hfac_pos H' _
  | congrPlusMod t s p k e =>
    simp only [scale0]
    by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      simp only [LinTerm.eval_cons, h0, zero_zsmul, zero_add]
    · have hdvd' : (t 0).natAbs ∣ M := by simpa [coeff0, h0] using hdvd
      have hfac_pos : 1 ≤ M / (t 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (Int.natAbs_pos.2 h0)
      have hsc := LinTerm.eval_scaleHead (fun _ => hdvd') x xs
      simp only [h0, ↓reduceIte] at hsc
      simp only [h0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      set fac := M / (t 0).natAbs
      set v := natVal p fac
      set val := t.eval (Fin.cons x xs)
      by_cases he : e = 0
      · simp [he]
      · have hp : p.Prime := hpv he
        have he' : e + v ≠ 0 := by omega
        simp only [he, he', ↓reduceIte]
        -- Helper: `fac • val` vs `val` (and `- (fac • val)` has same membership since subgroups are neg-closed)
        have hmain : (if (if k = 0 then 0 else k + v) = 0 then
              ∃ h ∈ s.eval Hs, ∃ g : G, fac • val = h + (p ^ (e + v)) • g
            else
              ∃ w : G, (∀ H' : CSub G, s.eval Hs < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ (if k = 0 then 0 else k + v)) • g) ∧
                ∃ g : G, fac • val = w + (p ^ (e + v)) • g) ↔
            (if k = 0 then
              ∃ h ∈ s.eval Hs, ∃ g : G, val = h + (p ^ e) • g
            else
              ∃ w : G, (∀ H' : CSub G, s.eval Hs < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ k) • g) ∧
                ∃ g : G, val = w + (p ^ e) • g) := by
          by_cases hk : k = 0
          · simp only [hk, ↓reduceIte]
            exact nsmul_mem_add_prime_pow_iff hp hfac_pos (s.eval Hs) val
          · have hk' : k + v ≠ 0 := by omega
            simp only [hk, hk', ↓reduceIte]
            obtain ⟨hdvd_v, hcop_p⟩ := natVal_spec hp hfac_pos
            let u := fac / p ^ v
            have hfac_eq : p ^ v * u = fac := Nat.mul_div_cancel' hdvd_v
            constructor
            · rintro ⟨w, hw, g, heq⟩
              have hcop : Nat.Coprime u (p ^ e) := hcop_p.symm.pow_right e
              have hbez := Nat.gcd_eq_gcd_ab u (p ^ e)
              rw [hcop.gcd_eq_one] at hbez
              let a : ℤ := Nat.gcdA u (p ^ e)
              let b : ℤ := Nat.gcdB u (p ^ e)
              have hab : (u : ℤ) * a + ((p ^ e : ℕ) : ℤ) * b = 1 := hbez.symm
              let z : G := u • val - (p ^ e) • g
              have hpv_z : (p ^ v) • z = w := by
                have h1 : (p ^ v) • z = fac • val - (p ^ (e + v)) • g := by
                  dsimp only [z]
                  rw [smul_sub, ← mul_smul, ← mul_smul, hfac_eq, pow_add, mul_comm (p ^ e) (p ^ v)]
                rw [h1, heq]; abel
              refine ⟨a • z, fun H' hH' => ?_, b • val + a • g, ?_⟩
              · have hzH' : ∃ h ∈ H', ∃ g' : G, z = h + (p ^ k) • g' := by
                  have hpv_pos : 1 ≤ p ^ v := Nat.one_le_pow v p hp.pos
                  have hnv : natVal p (p ^ v) = v := by
                    obtain ⟨hdvd', hcop'⟩ := natVal_spec hp hpv_pos
                    have hle1 : natVal p (p ^ v) ≤ v := by
                      by_contra hgt; push Not at hgt
                      have h1 : p ^ (v + 1) ∣ p ^ v := dvd_trans (Nat.pow_dvd_pow p hgt) hdvd'
                      have h2 : p ^ (v + 1) ≤ p ^ v := Nat.le_of_dvd (Nat.pow_pos hp.pos) h1
                      have h3 : p ^ v < p ^ (v + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self v)
                      omega
                    have hge1 : v ≤ natVal p (p ^ v) := by
                      by_contra hlt; push Not at hlt
                      have heq' : p ^ natVal p (p ^ v) * (p ^ v / p ^ natVal p (p ^ v)) = p ^ v :=
                        Nat.mul_div_cancel' hdvd'
                      have hdiv : p ^ (v - natVal p (p ^ v)) = p ^ v / p ^ natVal p (p ^ v) := by
                        have h1 : p ^ natVal p (p ^ v) * p ^ (v - natVal p (p ^ v)) =
                            p ^ natVal p (p ^ v) * (p ^ v / p ^ natVal p (p ^ v)) := by
                          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq']
                        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1
                      have hdvd_p : p ∣ p ^ v / p ^ natVal p (p ^ v) := by
                        rw [← hdiv]
                        exact dvd_pow_self p (by omega)
                      exact (hp.coprime_iff_not_dvd.1 hcop') hdvd_p
                    omega
                  have hiff := nsmul_mem_add_prime_pow_iff (p := p) (e := k) (s := p ^ v) hp hpv_pos H' z
                  rw [hnv] at hiff
                  exact hiff.1 (hpv_z ▸ hw H' hH')
                obtain ⟨h, hh, g', hz_eq⟩ := hzH'
                refine ⟨a • h, H'.zsmul_mem hh a, a • g', ?_⟩
                rw [hz_eq, smul_add, smul_comm]
              · have h1 : val = ((u : ℤ) * a + ((p ^ e : ℕ) : ℤ) * b) • val := by rw [hab, one_zsmul]
                conv_lhs => rw [h1]
                rw [add_zsmul, mul_comm (u : ℤ) a, mul_zsmul, mul_comm ((p ^ e : ℕ) : ℤ) b, mul_zsmul,
                  natCast_zsmul, natCast_zsmul, smul_add, smul_comm b (p ^ e) val]
                dsimp only [z]
                rw [smul_sub, smul_comm a (p ^ e) g]
                abel
            · rintro ⟨w, hw, g, heq⟩
              refine ⟨fac • w, fun H' hH' => ?_, u • g, ?_⟩
              · obtain ⟨h, hh, g', hw_eq⟩ := hw H' hH'
                refine ⟨fac • h, H'.nsmul_mem hh fac, u • g', ?_⟩
                rw [hw_eq, smul_add, ← mul_smul, ← hfac_eq, pow_add, mul_right_comm, mul_comm (p ^ k), mul_smul, mul_smul]
              · rw [heq, smul_add, ← mul_smul, ← hfac_eq, pow_add, mul_right_comm, mul_comm (p ^ e), mul_smul, mul_smul]
        by_cases hpos : 0 < t 0
        · simp only [hpos, ↓reduceIte] at hsc; rw [hsc]; exact hmain
        · simp only [hpos, ↓reduceIte] at hsc; rw [hsc]
          trans (if (if k = 0 then 0 else k + v) = 0 then
              ∃ h ∈ s.eval Hs, ∃ g : G, fac • val = h + (p ^ (e + v)) • g
            else
              ∃ w : G, (∀ H' : CSub G, s.eval Hs < H' → ∃ h ∈ H', ∃ g : G, w = h + (p ^ (if k = 0 then 0 else k + v)) • g) ∧
                ∃ g : G, fac • val = w + (p ^ (e + v)) • g)
          · by_cases hk : k = 0
            · simp only [hk, ↓reduceIte]
              constructor <;> rintro ⟨h, hh, g, heq⟩
              · refine ⟨-h, (s.eval Hs).neg_mem hh, -g, ?_⟩
                have h1 := congrArg Neg.neg heq; rw [neg_neg] at h1; rw [h1, smul_neg]; abel
              · refine ⟨-h, (s.eval Hs).neg_mem hh, -g, ?_⟩
                rw [heq, smul_neg]; abel
            · have hk' : k + v ≠ 0 := by omega
              simp only [hk, hk', ↓reduceIte]
              constructor <;> rintro ⟨w, hw, g, heq⟩
              · refine ⟨-w, fun H' hH' => ?_, -g, ?_⟩
                · obtain ⟨h, hh, g', hw_eq⟩ := hw H' hH'
                  exact ⟨-h, H'.neg_mem hh, -g', by rw [hw_eq, smul_neg]; abel⟩
                · have h1 := congrArg Neg.neg heq; rw [neg_neg] at h1; rw [h1, smul_neg]; abel
              · refine ⟨-w, fun H' hH' => ?_, -g, ?_⟩
                · obtain ⟨h, hh, g', hw_eq⟩ := hw H' hH'
                  exact ⟨-h, H'.neg_mem hh, -g', by rw [hw_eq, smul_neg]; abel⟩
                · rw [heq, smul_neg]; abel
          · exact hmain
  | discPos t s k =>
    simp only [scale0]
    by_cases h0 : t 0 = 0
    · simp only [h0, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize]
      simp only [LinTerm.eval_cons, h0, zero_zsmul, zero_add]
    · have hdvd' : (t 0).natAbs ∣ M := by simpa [coeff0, h0] using hdvd
      have hfac_pos : 1 ≤ M / (t 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (Int.natAbs_pos.2 h0)
      have hsc := LinTerm.eval_scaleHead (fun _ => hdvd') x xs
      simp only [h0, ↓reduceIte] at hsc
      set fac := M / (t 0).natAbs
      set H := s.eval Hs
      set v := t.eval (Fin.cons x xs)
      have hpos_iff : ∀ w : G, (0 < fac • w ∧ fac • w ∉ H) ↔ (0 < w ∧ w ∉ H) := by
        intro w
        constructor
        · rintro ⟨hgt, hnot⟩
          refine ⟨?_, fun hw => hnot (H.nsmul_mem hw fac)⟩
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [smul_zero] at hgt; exact lt_irrefl 0 hgt
          · exact lt_asymm hgt (nsmul_neg_of_neg hfac_pos hlt)
        · rintro ⟨hgt, hnot⟩
          exact ⟨nsmul_pos hgt (by omega), fun hw => hnot (H.mem_of_nsmul_mem' hfac_pos hw)⟩
      have hneg_pos_iff : ∀ w : G,
          (¬ (0 < -(fac • w) ∧ -(fac • w) ∉ H) ∧ -(fac • w) ∉ H) ↔ (0 < w ∧ w ∉ H) := by
        intro w
        constructor
        · rintro ⟨hnot, hnotH⟩
          have hwH : w ∉ H := fun hw => hnotH (H.neg_mem (H.nsmul_mem hw fac))
          refine ⟨?_, hwH⟩
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hwH H.zero_mem
          · exact hnot ⟨neg_pos.2 (nsmul_neg_of_neg hfac_pos hlt), hnotH⟩
        · rintro ⟨hgt, hwH⟩
          have hnotH : -(fac • w) ∉ H := fun hw =>
            hwH (H.mem_of_nsmul_mem' hfac_pos (by simpa using H.neg_mem hw))
          exact ⟨fun ⟨h1, _⟩ => lt_asymm h1 (neg_neg_of_pos (nsmul_pos hgt (by omega))), hnotH⟩
      by_cases hpos : 0 < t 0
      · simp only [h0, hpos, ↓reduceIte, OAGForm.Realize, OAGAtom.Realize] at hsc ⊢
        rw [hsc]
        by_cases hk : k = 0
        · simp only [hk, mul_zero, ↓reduceIte]; exact hpos_iff v
        · have hk' : (fac : ℤ) * k ≠ 0 := mul_ne_zero (by omega) hk
          simp only [hk, hk', ↓reduceIte]
          refine exists_congr fun step => and_congr_right fun _ => ?_
          have heq : fac • v - ((fac : ℤ) * k) • step = fac • (v - k • step) := by
            rw [smul_sub, mul_zsmul, natCast_zsmul]
          rw [heq]; exact hpos_iff (v - k • step)
      · simp only [h0, hpos, ↓reduceIte] at hsc ⊢
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, OAGForm.realize_and, OAGForm.realize_not,
            OAGForm.Realize, OAGAtom.Realize]
          rw [hsc]; exact hneg_pos_iff v
        · have hk' : -((fac : ℤ) * k) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by omega) hk)
          simp only [hk, hk', ↓reduceIte, OAGForm.realize_and, OAGForm.realize_not,
            OAGForm.Realize, OAGAtom.Realize]
          rw [hsc]
          -- Note: `IsStep H step` is unique mod `H`, so `∃ step, IsStep H step ∧ P step`
          -- behaves functionally once `IsDiscreteAt H` holds!
          constructor
          · rintro ⟨⟨step, hstep⟩, hnot1, hnot2⟩
            refine ⟨step, hstep, ?_⟩
            have heq : -(fac • v) - (-((fac : ℤ) * k)) • step = -(fac • (v - k • step)) := by
              rw [smul_sub, neg_zsmul, mul_zsmul, natCast_zsmul]; abel
            have h1 : ¬ (0 < -(fac • (v - k • step)) ∧ -(fac • (v - k • step)) ∉ H) :=
              fun h => hnot1 ⟨step, hstep, by rwa [heq]⟩
            have h2 : -(fac • (v - k • step)) ∉ H :=
              fun h => hnot2 ⟨step, hstep, by rwa [heq]⟩
            exact (hneg_pos_iff (v - k • step)).1 ⟨h1, h2⟩
          · rintro ⟨step, hstep, hgt, hnotH⟩
            have heq : ∀ step', IsStep H step' →
                (-(fac • v) - (-((fac : ℤ) * k)) • step' ∈ H ↔ -(fac • (v - k • step)) ∈ H) ∧
                ((0 < -(fac • v) - (-((fac : ℤ) * k)) • step' ∧
                  -(fac • v) - (-((fac : ℤ) * k)) • step' ∉ H) ↔
                 (0 < -(fac • (v - k • step)) ∧ -(fac • (v - k • step)) ∉ H)) := by
              intro step' hstep'
              have hdiff : step' - step ∈ H := isDiscreteAt_unique_step hstep' hstep
              have hsub : (-(fac • v) - (-((fac : ℤ) * k)) • step') - (-(fac • (v - k • step))) ∈ H := by
                have h1 : (-(fac • v) - (-((fac : ℤ) * k)) • step') - (-(fac • (v - k • step))) =
                    ((fac : ℤ) * k) • (step' - step) := by
                  rw [smul_sub, smul_sub, neg_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]; abel
                rw [h1]; exact H.zsmul_mem hdiff _
              refine ⟨⟨fun h => by
                have := H.sub_mem h hsub; simpa using this,
                fun h => by have := H.add_mem hsub h; simpa using this⟩, ?_⟩
              have hiff_mem : -(fac • v) - (-((fac : ℤ) * k)) • step' ∈ H ↔ -(fac • (v - k • step)) ∈ H :=
                ⟨fun h => by have := H.sub_mem h hsub; simpa using this,
                 fun h => by have := H.add_mem hsub h; simpa using this⟩
              constructor
              · rintro ⟨hgt', hnot'⟩
                have hnot0 : -(fac • (v - k • step)) ∉ H := fun h => hnot' (hiff_mem.2 h)
                refine ⟨?_, hnot0⟩
                by_contra hle; push Not at hle
                have hle' : -(fac • v) - (-((fac : ℤ) * k)) • step' ≤
                    (-(fac • v) - (-((fac : ℤ) * k)) • step') - (-(fac • (v - k • step))) :=
                  le_sub_iff_add_le.2 (add_le_of_nonpos_right hle)
                exact hnot' (H.convex' (le_of_lt hgt') hle' hsub)
              · rintro ⟨hgt0, hnot0⟩
                have hnot' : -(fac • v) - (-((fac : ℤ) * k)) • step' ∉ H := fun h => hnot0 (hiff_mem.1 h)
                refine ⟨?_, hnot'⟩
                by_contra hle; push Not at hle
                have hle' : -(fac • (v - k • step)) ≤
                    -((-(fac • v) - (-((fac : ℤ) * k)) • step') - (-(fac • (v - k • step)))) := by
                  have h1 : -((-(fac • v) - (-((fac : ℤ) * k)) • step') - (-(fac • (v - k • step)))) =
                      (-(fac • (v - k • step))) - (-(fac • v) - (-((fac : ℤ) * k)) • step') := by abel
                  rw [h1]; exact le_sub_iff_add_le.2 (add_le_of_nonpos_right hle)
                exact hnot0 (H.convex' (le_of_lt hgt0) hle' (H.neg_mem hsub))
            have ⟨h1, h2⟩ := (hneg_pos_iff (v - k • step)).2 ⟨hgt, hnotH⟩
            refine ⟨⟨step, hstep⟩, ?_, ?_⟩
            · rintro ⟨step', hstep', h⟩
              exact h1 ((heq step' hstep').2.1 h)
            · rintro ⟨step', hstep', h⟩
              exact h2 ((heq step' hstep').1.1 h)
  | subLt _ _ => simp [scale0, OAGForm.Realize, OAGAtom.Realize]
  | subEq _ _ => simp [scale0, OAGForm.Realize, OAGAtom.Realize]
  | isDisc _ => simp [scale0, OAGForm.Realize, OAGAtom.Realize]
  | hasDim _ _ _ _ => simp [scale0, OAGForm.Realize, OAGAtom.Realize]
  | hasJumpDim _ _ _ => simp [scale0, OAGForm.Realize, OAGAtom.Realize]
  | hasQuotDim _ _ _ _ _ => simp [scale0, OAGForm.Realize, OAGAtom.Realize]

/-- Scale all `x_0`-coefficients in a group-QF formula `φ` to `1` (or `0`) via `y = M • x`. -/
def OAGForm.scale0 {n m : ℕ} (M : ℕ) (φ : OAGForm (n + 1) m) : OAGForm (n + 1) m :=
  match φ with
  | .atom a => a.scale0 M
  | .falsum => .falsum
  | .imp φ ψ => .imp (φ.scale0 M) (ψ.scale0 M)
  | .exG φ => .exG φ
  | .exS p φ => .exS p (φ.scale0 M)
  | .exJ φ => .exJ (φ.scale0 M)

theorem OAGForm.realize_scale0 {n m : ℕ} {M : ℕ} (hM : 1 ≤ M)
    (φ : OAGForm (n + 1) m) (hqf : φ.isGroupQF = true) (hdvd : φ.lcmCoeff0 ∣ M)
    (hpv : φ.primesValid) (x : G) (xs : Fin n → G) (Hs : Fin m → CSub G) :
    (φ.scale0 M).Realize (Fin.cons (M • x) xs) Hs ↔ φ.Realize (Fin.cons x xs) Hs := by
  match φ with
  | .atom a =>
    simp only [lcmCoeff0] at hdvd
    simp only [scale0]
    exact a.realize_scale0 hM hdvd hpv x xs Hs
  | .falsum => simp [scale0, Realize]
  | .imp φ ψ =>
    simp only [isGroupQF, Bool.and_eq_true] at hqf
    simp only [lcmCoeff0] at hdvd
    simp only [scale0, Realize]
    have hdvd1 : φ.lcmCoeff0 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) hdvd
    have hdvd2 : ψ.lcmCoeff0 ∣ M := dvd_trans (Nat.dvd_lcm_right _ _) hdvd
    rw [realize_scale0 hM φ hqf.1 hdvd1 hpv.1 x xs Hs,
        realize_scale0 hM ψ hqf.2 hdvd2 hpv.2 x xs Hs]
  | .exG _ => simp [isGroupQF] at hqf
  | .exS p φ =>
    simp only [lcmCoeff0] at hdvd
    simp only [scale0, Realize]
    exact exists_congr fun H => and_congr_right fun _ =>
      realize_scale0 hM φ hqf hdvd hpv.2 x xs (Fin.cons H Hs)
  | .exJ φ =>
    simp only [lcmCoeff0] at hdvd
    simp only [scale0, Realize]
    exact exists_congr fun H => and_congr_right fun _ =>
      realize_scale0 hM φ hqf hdvd hpv x xs (Fin.cons H Hs)

end SubstAndScale

/-! ## Section 2: Computable Syntactic Congruence-System Elimination (`congrSysForm`) -/

section CongrSysSyntax

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- List of all strictly increasing length-`k` sublists of `xs` (computable, structural). -/
def sublistsOfLen {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (sublistsOfLen k xs).map (x :: ·) ++ sublistsOfLen (k + 1) xs

theorem mem_sublistsOfLen_iff_len {α : Type*} :
    ∀ (k : ℕ) (xs l : List α), l ∈ sublistsOfLen k xs → l.length = k ∧ l.Sublist xs
  | 0, _, l, hl => by
    simp only [sublistsOfLen, List.mem_singleton] at hl
    subst hl; exact ⟨rfl, List.nil_sublist _⟩
  | _ + 1, [], _, hl => by simp [sublistsOfLen] at hl
  | k + 1, x :: xs, l, hl => by
    simp only [sublistsOfLen, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨l', hl', rfl⟩ | hl'
    · obtain ⟨hlen, hsub⟩ := mem_sublistsOfLen_iff_len k xs l' hl'
      exact ⟨by simp [hlen], List.Sublist.cons_cons x hsub⟩
    · obtain ⟨hlen, hsub⟩ := mem_sublistsOfLen_iff_len (k + 1) xs l hl'
      exact ⟨hlen, List.Sublist.cons x hsub⟩

theorem sublist_mem_sublistsOfLen {α : Type*} :
    ∀ {xs l : List α}, l.Sublist xs → l ∈ sublistsOfLen l.length xs
  | _, _, .slnil => by simp [sublistsOfLen]
  | _, l, .cons x hsub => by
    cases l with
    | nil => simp [sublistsOfLen]
    | cons a as =>
      simp only [List.length_cons, sublistsOfLen, List.mem_append]
      right; exact sublist_mem_sublistsOfLen hsub
  | _, _, .cons_cons x hsub => by
    simp only [List.length_cons, sublistsOfLen, List.mem_append, List.mem_map]
    left; exact ⟨_, sublist_mem_sublistsOfLen hsub, rfl⟩

/-- Formula asserting that a list `l` of elements has every pair incongruent mod `L + p^e • G`. -/
def pairwiseIncongrForm {n m : ℕ} (p e : ℕ) (L : SubTerm m) : List (LinTerm n) → OAGForm n m
  | [] => .tru
  | x :: xs =>
    .and (.bigAnd (xs.map fun y => .not (.atom (.congr (x.sub y) L 0 p e))))
         (pairwiseIncongrForm p e L xs)

theorem realize_pairwiseIncongrForm {n m : ℕ} (p e : ℕ) (he : e ≠ 0) (L : SubTerm m)
    (xs : Fin n → G) (Hs : Fin m → CSub G) :
    ∀ l : List (LinTerm n),
      (pairwiseIncongrForm p e L l).Realize xs Hs ↔
      l.Pairwise (fun a b => ¬ ∃ h ∈ L.eval Hs, ∃ g : G, a.eval xs - b.eval xs = h + (p ^ e) • g)
  | [] => by simp [pairwiseIncongrForm]
  | a :: rest => by
    simp only [pairwiseIncongrForm, OAGForm.realize_and, OAGForm.realize_bigAnd,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      OAGForm.realize_not, OAGForm.Realize, OAGAtom.Realize, ↓reduceIte, he,
      LinTerm.eval_sub, List.pairwise_cons, realize_pairwiseIncongrForm p e he L xs Hs rest]

/-- Formula asserting that `candC` has NO `K + 1` active elements pairwise incongruent mod
    `Lprev + p^{e+1} • G`. -/
def atMostKCosetsForm {n m : ℕ} {α : Type} (p e : ℕ) (Lprev : SubTerm m)
    (active : (LinTerm n × α) → OAGForm n m) (candC : List (LinTerm n × α)) (K : ℕ) :
    OAGForm n m :=
  .bigAnd ((sublistsOfLen (K + 1) candC).map fun sub =>
    .not (.and (.bigAnd (sub.map active))
               (pairwiseIncongrForm p (e + 1) Lprev (sub.map Prod.fst))))

/-- Formula asserting `HasDimAtLeast p Lprev Ltop (minDimFor p 1 (# active distinct cosets))`. -/
def hasDimForCosetsForm {n m : ℕ} {α : Type} (p e : ℕ) (Lprev Ltop : SubTerm m)
    (active : (LinTerm n × α) → OAGForm n m) (candC : List (LinTerm n × α)) :
    OAGForm n m :=
  .bigOr ((List.range (candC.length + 1)).map fun K =>
    .and (atMostKCosetsForm p e Lprev active candC K)
         (.atom (.hasDim p Lprev Ltop (minDimFor p 1 K))))

/-- Active-coset predicate for `congrLevelForm`. -/
def congrActiveForm {n m t : ℕ} (p e : ℕ) (Ltop Lprev : SubTerm m) (r0 : LinTerm n) (k0 : ℤ)
    (r1 : Option (LinTerm n)) (x : LinTerm n × Fin (t + 1) × ℕ) : OAGForm n m :=
  .and (.atom (.congr (r0.sub x.1) Ltop k0 p x.2.2))
       (match r1 with
        | none => .tru
        | some c => .atom (.congr (c.sub x.1) Lprev 0 p e))

/-- Computable syntactic mirror of `CongrLevelSat`. -/
def congrLevelForm {n m t : ℕ} (p E : ℕ) (L : Fin (t + 2) → SubTerm m)
    (recPrev : LinTerm n → List (LinTerm n × Fin (t + 1) × ℕ) →
      List (LinTerm n × Fin (t + 1) × ℕ) → OAGForm n m) :
    ℕ → ℕ → LinTerm n → ℤ → Option (LinTerm n) →
    List (LinTerm n × Fin (t + 1) × ℕ) → List (LinTerm n × Fin (t + 1) × ℕ) → OAGForm n m
  | rem, e, r0, k0, r1, pos, forb =>
    let Ltop := L (Fin.last (t + 1))
    let Lprev := L (Fin.last t).castSucc
    let typeB := forb.filter (fun x => decide (x.2.2 ≤ e))
    let candC := forb.filter (fun x => decide (e < x.2.2))
    let activeC := congrActiveForm p e Ltop Lprev r0 k0 r1
    let dropDown : OAGForm n m :=
      match r1 with
      | none => .tru
      | some c => .and (.atom (.congr (r0.sub c) Ltop k0 p e)) (recPrev c pos typeB)
    match rem with
    | 0 => dropDown
    | rem' + 1 =>
      .or (.and (hasDimForCosetsForm p e Lprev Ltop activeC candC) dropDown)
          (.bigOr (candC.map fun r =>
            .and (activeC r)
                 (congrLevelForm p E L recPrev rem' (e + 1) r0 k0 (some r.1) pos forb)))

/-- Find maximum exponent element in a syntactic list `pos`. -/
def maxExpTerm {n : ℕ} {α : Type} : List (LinTerm n × α × ℕ) → Option (LinTerm n × α × ℕ)
  | [] => none
  | x :: xs =>
    match maxExpTerm xs with
    | none => some x
    | some y => if y.2.2 ≤ x.2.2 then some x else some y

/-- Computable syntactic mirror of `CongrSysSat` for a chain `L : Fin (t + 1) → SubTerm m`
    and basepoint `r0 + k0 • e_{L (Fin.last t)}`. -/
def congrSysForm {n m : ℕ} (p E : ℕ) :
    ∀ {t : ℕ}, (Fin (t + 1) → SubTerm m) → LinTerm n → ℤ →
      List (LinTerm n × Fin (t + 1) × ℕ) → List (LinTerm n × Fin (t + 1) × ℕ) → OAGForm n m
  | 0, L, r0, k0, pos, forb =>
    .and (.bigAnd (pos.map fun x => .atom (.congr (r0.sub x.1) (L 0) k0 p x.2.2)))
         (.bigAnd (forb.map fun x => .not (.atom (.congr (r0.sub x.1) (L 0) k0 p x.2.2))))
  | t + 1, L, r0, k0, pos, forb =>
    let Ltop := L (Fin.last (t + 1))
    let posTop := pos.filter (fun x => decide (x.2.1 = Fin.last (t + 1)))
    let forbTop := forb.filter (fun x => decide (x.2.1 = Fin.last (t + 1)))
    let posLow : List (LinTerm n × Fin (t + 1) × ℕ) := pos.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    let forbLow : List (LinTerm n × Fin (t + 1) × ℕ) := forb.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    let recPrev := fun c => congrSysForm p E (fun i : Fin (t + 1) => L i.castSucc) c 0
    .and (.bigAnd (posTop.map fun x => .atom (.congr (r0.sub x.1) Ltop k0 p x.2.2)))
      (.and (.bigAnd (forbTop.map fun x => .not (.atom (.congr (r0.sub x.1) Ltop k0 p x.2.2))))
        (match maxExpTerm posLow with
         | none => congrLevelForm p E L recPrev E 0 r0 k0 none posLow forbLow
         | some m => congrLevelForm p E L recPrev (E - m.2.2) m.2.2 r0 k0 (some m.1) posLow forbLow))

/-- Monotonicity of `minDimFor` in `K`. -/
theorem minDimFor_mono {p E K1 K2 : ℕ} (hp : 2 ≤ p) (hE : 1 ≤ E) (hle : K1 ≤ K2) :
    minDimFor p E K1 ≤ minDimFor p E K2 := by
  by_contra hgt; push Not at hgt
  have h1 := (minDimFor_spec hp hE (K := K2)).1
  have h2 := (minDimFor_spec hp hE (K := K1)).2 (minDimFor p E K2) hgt
  omega

/-- Monotonicity of `HasDimAtLeast` in the dimension bound `r`. -/
theorem hasDimAtLeast_mono {p r1 r2 : ℕ} {L1 L2 : CSub G} (hle : r1 ≤ r2)
    (h : HasDimAtLeast p L1 L2 r2) : HasDimAtLeast p L1 L2 r1 := by
  obtain ⟨u, huL, hind⟩ := h
  refine ⟨fun i => u ⟨i.val, by omega⟩, fun i => huL _, fun c hcp ⟨j, hj⟩ => ?_⟩
  let c' : Fin r2 → ℕ := fun i => if hlt : i.val < r1 then c ⟨i.val, hlt⟩ else 0
  have hc'p : ∀ i, c' i < p := fun i => by
    dsimp only [c']; split_ifs with hlt
    · exact hcp _
    · have : 0 < p := by
        have := hcp j; omega
      exact this
  have hsum : (Finset.univ : Finset (Fin r2)).sum (fun i => c' i • u i) =
      (Finset.univ : Finset (Fin r1)).sum (fun i => c i • u ⟨i.val, by omega⟩) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun i : Fin r1 => (⟨i.val, by omega⟩ : Fin r2))))]
    · rw [Finset.sum_image (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c', i.isLt]
    · intro i _ hi
      have hnot : ¬ (i.val < r1) := fun hlt =>
        hi (Finset.mem_image.2 ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [c', hnot]
  rw [← hsum]
  exact hind c' hc'p ⟨⟨j.val, by omega⟩, by simp [c', j.isLt, hj]⟩

/-- Helper: lift a sublist of `l.map f` back to a sublist of `l` of the same length. -/
private theorem sublist_map_lift {α β : Type*} (f : α → β) :
    ∀ {l : List α} {s : List β}, s.Sublist (l.map f) →
      ∃ s' : List α, s'.Sublist l ∧ s'.map f = s
  | [], _, hs => by
    simp only [List.map_nil, List.sublist_nil] at hs
    exact ⟨[], List.Sublist.slnil, by simp [hs]⟩
  | a :: as, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: as, b :: bs, hs => by
    simp only [List.map_cons] at hs
    cases hs with
    | cons _ h' =>
      obtain ⟨s', hs', heq⟩ := sublist_map_lift f h'
      exact ⟨s', List.Sublist.cons a hs', heq⟩
    | cons_cons _ h' =>
      obtain ⟨s', hs', heq⟩ := sublist_map_lift f h'
      exact ⟨a :: s', List.Sublist.cons_cons a hs', by simp [heq]⟩

private lemma exists_ne_map_eq_of_card_lt' {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (h : Fintype.card β < Fintype.card α) :
    ∃ x y : α, x ≠ y ∧ f x = f y := by
  obtain ⟨x, _, y, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := Finset.univ) (f := f)
      (by simpa using h) (fun _ _ => Finset.mem_univ _)
  exact ⟨x, y, hne, heq⟩

/-- Bridge lemma: `hasDimForCosetsForm` holds iff `HasDimAtLeast p Lprev Ltop (minDimFor p 1 reps.length)`. -/
theorem realize_hasDimForCosetsForm {n m : ℕ} {α : Type} {p e : ℕ} (hp : p.Prime)
    (Lprev Ltop : SubTerm m) (active : (LinTerm n × α) → OAGForm n m)
    (candC : List (LinTerm n × α)) (xs : Fin n → G) (Hs : Fin m → CSub G) :
    (hasDimForCosetsForm p e Lprev Ltop active candC).Realize xs Hs ↔
    HasDimAtLeast p (Lprev.eval Hs) (Ltop.eval Hs)
      (minDimFor p 1 (dedupCosets p (e + 1) (Lprev.eval Hs)
        ((candC.filter (fun x => (Classical.propDecidable ((active x).Realize xs Hs)).decide)).map
          fun x => (x.1.eval xs, x.2))).length) := by
  set actList := candC.filter (fun x => (Classical.propDecidable ((active x).Realize xs Hs)).decide)
  set reps := dedupCosets p (e + 1) (Lprev.eval Hs) (actList.map fun x => (x.1.eval xs, x.2))
  simp only [hasDimForCosetsForm, OAGForm.realize_bigOr, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨K, hKlt, rfl⟩, hK⟩
    simp only [OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize] at hK
    obtain ⟨hatMost, hdimK⟩ := hK
    have hreps_le : reps.length ≤ K := by
      by_contra hgt; push Not at hgt
      -- Take first `K + 1` elements of `reps`, lift back to `actList`, then to `candC`!
      have hsub_take : (reps.take (K + 1)).Sublist (actList.map fun x => (x.1.eval xs, x.2)) :=
        (List.take_sublist (K + 1) reps).trans (dedupCosets_sublist p (e + 1) (Lprev.eval Hs) _)
      obtain ⟨sub, hsub_act, hsub_map⟩ := sublist_map_lift (fun x : LinTerm n × α => (x.1.eval xs, x.2)) hsub_take
      have hsub_cand : sub.Sublist candC := hsub_act.trans List.filter_sublist
      have hsub_len : sub.length = K + 1 := by
        have h1 : (sub.map fun x => (x.1.eval xs, x.2)).length = (reps.take (K + 1)).length :=
          congrArg List.length hsub_map
        simp only [List.length_map, List.length_take] at h1
        omega
      have hmem_sub : sub ∈ sublistsOfLen (K + 1) candC := by
        rw [← hsub_len]; exact sublist_mem_sublistsOfLen hsub_cand
      simp only [atMostKCosetsForm, OAGForm.realize_bigAnd, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        OAGForm.realize_not, OAGForm.realize_and] at hatMost
      apply hatMost sub hmem_sub
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx_act := hsub_act.subset hx
        simp only [actList, List.mem_filter, decide_eq_true_eq] at hx_act
        exact hx_act.2
      · rw [realize_pairwiseIncongrForm p (e + 1) (by omega) Lprev xs Hs]
        have hpw_reps := (dedupCosets_pairwise p (e + 1) (Lprev.eval Hs)
          (actList.map fun x => (x.1.eval xs, x.2))).sublist (List.take_sublist (K + 1) reps)
        rw [← hsub_map, List.pairwise_map] at hpw_reps
        rw [List.pairwise_map]
        refine hpw_reps.imp ?_
        intro a b hab ⟨h, hh, g, heq⟩
        exact hab ⟨-h, (Lprev.eval Hs).neg_mem hh, -g, by
          rw [smul_neg]
          have : b.1.eval xs - a.1.eval xs = -(a.1.eval xs - b.1.eval xs) := by abel
          rw [this, heq]; abel⟩
    exact hasDimAtLeast_mono (minDimFor_mono hp.two_le (le_refl 1) hreps_le) hdimK
  · intro hdim
    have hlen_le : reps.length ≤ candC.length := by
      have h1 := (dedupCosets_sublist p (e + 1) (Lprev.eval Hs)
        (actList.map fun x => (x.1.eval xs, x.2))).length_le
      simp only [List.length_map] at h1
      exact le_trans h1 (List.length_filter_le _ _)
    refine ⟨_, ⟨reps.length, by omega, rfl⟩, ?_⟩
    simp only [OAGForm.realize_and, OAGForm.Realize, OAGAtom.Realize]
    refine ⟨?_, hdim⟩
    simp only [atMostKCosetsForm, OAGForm.realize_bigAnd, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      OAGForm.realize_not, OAGForm.realize_and]
    intro sub hsub ⟨hact_sub, hpw_sub⟩
    obtain ⟨hlen_sub, hsub_cand⟩ := mem_sublistsOfLen_iff_len (reps.length + 1) candC sub hsub
    rw [realize_pairwiseIncongrForm p (e + 1) (by omega) Lprev xs Hs, List.pairwise_map] at hpw_sub
    -- Every element of `sub` is covered by some `r ∈ reps`!
    have hcov : ∀ i : Fin sub.length,
        ∃ j : Fin reps.length, ∃ h ∈ Lprev.eval Hs, ∃ g : G,
          sub[i.val].1.eval xs - reps[j.val].1 = h + (p ^ (e + 1)) • g := by
      intro i
      have hmem_cand : sub[i.val] ∈ candC := hsub_cand.subset (List.getElem_mem i.isLt)
      have hmem_act : sub[i.val] ∈ actList := by
        simp only [actList, List.mem_filter, decide_eq_true_eq]
        exact ⟨hmem_cand, hact_sub _ (List.getElem_mem i.isLt)⟩
      have hmem_map : (sub[i.val].1.eval xs, sub[i.val].2) ∈ actList.map fun x => (x.1.eval xs, x.2) :=
        List.mem_map.2 ⟨sub[i.val], hmem_act, rfl⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := dedupCosets_covers p (e + 1) (Lprev.eval Hs) _ _ hmem_map
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hr_mem
      exact ⟨⟨j, hj_lt⟩, hr_eq⟩
    choose idx hidx using hcov
    have hcard : Fintype.card (Fin reps.length) < Fintype.card (Fin sub.length) := by
      simp [hlen_sub]
    obtain ⟨i1, i2, hne, heq_idx⟩ := exists_ne_map_eq_of_card_lt' idx hcard
    obtain ⟨h1, hh1, g1, heq1⟩ := hidx i1
    obtain ⟨h2, hh2, g2, heq2⟩ := hidx i2
    rw [heq_idx] at heq1
    have hpw_get := List.pairwise_iff_getElem.1 hpw_sub
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw_get i1.val i2.val i1.isLt i2.isLt hlt
        ⟨h1 - h2, (Lprev.eval Hs).sub_mem hh1 hh2, g1 - g2, by
          have : sub[i1.val].1.eval xs - sub[i2.val].1.eval xs =
              (sub[i1.val].1.eval xs - reps[(idx i2).val].1) -
              (sub[i2.val].1.eval xs - reps[(idx i2).val].1) := by abel
          rw [this, heq1, heq2, smul_sub]; abel⟩
    · exact hpw_get i2.val i1.val i2.isLt i1.isLt hgt
        ⟨h2 - h1, (Lprev.eval Hs).sub_mem hh2 hh1, g2 - g1, by
          have : sub[i2.val].1.eval xs - sub[i1.val].1.eval xs =
              (sub[i2.val].1.eval xs - reps[(idx i2).val].1) -
              (sub[i1.val].1.eval xs - reps[(idx i2).val].1) := by abel
          rw [this, heq1, heq2, smul_sub]; abel⟩

/-- Helper: when `k0 = 0` or `IsStep (Ltop) step`, `congr (r0 - x) Ltop k0 p e` means
    `(r0 - k0 • step) - x ∈ Ltop + p^e • G` (note sign convention: `k0` is subtracted in `OAGAtom.congr`!). -/
theorem realize_congr_step_iff {n m : ℕ} {p e : ℕ} (he : e ≠ 0) (s : SubTerm m)
    (t : LinTerm n) (k0 : ℤ) (xs : Fin n → G) (Hs : Fin m → CSub G)
    (step : G) (hstep : k0 ≠ 0 → IsStep (s.eval Hs) step) :
    (OAGAtom.congr t s k0 p e).Realize xs Hs ↔
    ∃ h ∈ s.eval Hs, ∃ g : G, (t.eval xs - k0 • step) = h + (p ^ e) • g := by
  simp only [OAGAtom.Realize, he, ↓reduceIte]
  by_cases hk : k0 = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    constructor
    · rintro ⟨step', hstep', h, hh, g, heq⟩
      have hdiff : step' - step ∈ s.eval Hs := isDiscreteAt_unique_step hstep' (hstep hk)
      refine ⟨h + k0 • (step' - step), (s.eval Hs).add_mem hh ((s.eval Hs).zsmul_mem hdiff k0), g, ?_⟩
      have h1 : t.eval xs - k0 • step = (t.eval xs - k0 • step') + k0 • (step' - step) := by
        rw [smul_sub]; abel
      rw [h1, heq]; abel
    · intro h
      exact ⟨step, hstep hk, h⟩

/-- Main equivalence for `congrLevelForm`: characterizes existence of `y` in
    `(r0 - k0 • step) + Ltop` satisfying `r1`, `pos`, and avoiding `forb`. -/
theorem realize_congrLevelForm {n m t : ℕ} {p E : ℕ} (hp : p.Prime)
    {L : Fin (t + 2) → SubTerm m} {xs : Fin n → G} {Hs : Fin m → CSub G}
    (hLmono : Monotone fun i => (L i).eval Hs)
    (recPrev : LinTerm n → List (LinTerm n × Fin (t + 1) × ℕ) →
      List (LinTerm n × Fin (t + 1) × ℕ) → OAGForm n m)
    (hrec : ∀ r0' pos' forb',
      (∀ x ∈ pos', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      (∀ x ∈ forb', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      ((recPrev r0' pos' forb').Realize xs Hs ↔
        ∃ y : G, y - r0'.eval xs ∈ (L (Fin.last t).castSucc).eval Hs ∧
          (∀ x ∈ pos', ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ∧
          (∀ x ∈ forb', ¬ ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g)))
    (step : G) (k0 : ℤ) (hstep : k0 ≠ 0 → IsStep ((L (Fin.last (t + 1))).eval Hs) step) :
    ∀ (rem e : ℕ) (_he : e + rem = E) (r0 : LinTerm n) (r1 : Option (LinTerm n))
      (_hr1 : r1 = none → e = 0) (_hr1s : ∀ c, r1 = some c → 1 ≤ e)
      (pos forb : List (LinTerm n × Fin (t + 1) × ℕ)),
      (∀ x ∈ pos, 1 ≤ x.2.2 ∧ x.2.2 ≤ e) →
      (∀ x ∈ forb, 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      ((congrLevelForm p E L recPrev rem e r0 k0 r1 pos forb).Realize xs Hs ↔
        ∃ y : G, y - (r0.eval xs - k0 • step) ∈ (L (Fin.last (t + 1))).eval Hs ∧
          (∀ c, r1 = some c → ∃ h ∈ (L (Fin.last t).castSucc).eval Hs, ∃ g : G, y - c.eval xs = h + (p ^ e) • g) ∧
          (∀ x ∈ pos, ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ∧
          (∀ x ∈ forb, ¬ ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g)) := by
  set Ltop := (L (Fin.last (t + 1))).eval Hs
  set Lprev := (L (Fin.last t).castSucc).eval Hs
  have hLle : Lprev ≤ Ltop := hLmono (Fin.le_last _)
  have hLcast_le : ∀ k : Fin (t + 1), (L k.castSucc).eval Hs ≤ Lprev :=
    fun k => hLmono (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last k))
  let semPrev : G → List (G × Fin (t + 1) × ℕ) → List (G × Fin (t + 1) × ℕ) → Prop :=
    fun r0' pos' forb' =>
      ∃ y : G, y - r0' ∈ Lprev ∧
        (∀ x ∈ pos', ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g) ∧
        (∀ x ∈ forb', ¬ ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1 = h + (p ^ x.2.2) • g)
  intro rem
  induction rem with
  | zero =>
    intro e he r0 r1 hr1 hr1s pos forb hpos_b hforb_b
    simp only [congrLevelForm]
    have htypeB : forb.filter (fun x => decide (x.2.2 ≤ e)) = forb :=
      List.filter_eq_self.2 (fun x hx => decide_eq_true (by have := (hforb_b x hx).2; omega))
    rw [htypeB]
    -- Use `CongrLevelSat_iff` at `rem = 0`!
    have hiff := CongrLevelSat_iff (L := fun i => (L i).eval Hs) hp hLmono semPrev
      (fun _ _ _ _ _ => Iff.rfl) 0 e he (r0.eval xs - k0 • step) (r1.map fun c => c.eval xs)
      (fun h => hr1 (by cases r1 <;> simp at h ⊢))
      (pos.map fun x => (x.1.eval xs, x.2)) (forb.map fun x => (x.1.eval xs, x.2))
      (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact hpos_b)
      (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact hforb_b)
    -- Match LHS of `hiff` with our RHS!
    have hrhs_eq :
        (∃ y : G, y - (r0.eval xs - k0 • step) ∈ Ltop ∧
          (∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, y - c.eval xs = h + (p ^ e) • g) ∧
          (∀ x ∈ pos, ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ∧
          (∀ x ∈ forb, ¬ ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g)) ↔
        CongrLevelSat p E Lprev Ltop semPrev 0 e (r0.eval xs - k0 • step) (r1.map fun c => c.eval xs)
          (pos.map fun x => (x.1.eval xs, x.2)) (forb.map fun x => (x.1.eval xs, x.2)) := by
      rw [← hiff]
      refine exists_congr fun y => and_congr_right fun _ => ?_
      refine and_congr ?_ (and_congr ?_ ?_)
      · cases r1 with
        | none => simp
        | some c => simp only [Option.map_some, Option.some.injEq, forall_eq']; rfl
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [hrhs_eq]
    simp only [CongrLevelSat]
    cases r1 with
    | none => simp
    | some c =>
      have he1 : e ≠ 0 := by have := hr1s c rfl; omega
      have hfilt : (forb.map fun x => (x.1.eval xs, x.2)).filter (fun x => decide (x.2.2 ≤ e)) =
          forb.map fun x => (x.1.eval xs, x.2) :=
        List.filter_eq_self.2 (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          exact decide_eq_true (by dsimp only; have := (hforb_b z hz).2; omega))
      rw [hfilt]
      simp only [Option.map_some, Option.some.injEq, forall_eq', OAGForm.realize_and, OAGForm.Realize,
        realize_congr_step_iff he1 (L (Fin.last (t + 1))) (r0.sub c) k0 xs Hs step hstep,
        LinTerm.eval_sub, show r0.eval xs - c.eval xs - k0 • step = (r0.eval xs - k0 • step) - c.eval xs by abel]
      refine and_congr_right fun _ => ?_
      rw [hrec c pos forb (fun x hx => ⟨(hpos_b x hx).1, by have := (hpos_b x hx).2; omega⟩) hforb_b]
      simp only [semPrev, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  | succ rem' ih =>
    intro e he r0 r1 hr1 hr1s pos forb hpos_b hforb_b
    simp only [congrLevelForm, OAGForm.realize_or, OAGForm.realize_and, OAGForm.realize_bigOr,
      List.mem_map]
    set typeB := forb.filter (fun x => decide (x.2.2 ≤ e))
    set candC := forb.filter (fun x => decide (e < x.2.2))
    set activeC := congrActiveForm p e (L (Fin.last (t + 1))) (L (Fin.last t).castSucc) r0 k0 r1
    have hact_iff : ∀ x ∈ candC, (activeC x).Realize xs Hs ↔
        (∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - x.1.eval xs = h + (p ^ x.2.2) • g) ∧
        (∀ c, r1 = some c → ∃ h ∈ Lprev, ∃ g : G, c.eval xs - x.1.eval xs = h + (p ^ e) • g) := by
      intro x hx
      have hx_gt : e < x.2.2 := by simp [candC] at hx; exact hx.2
      have hxe0 : x.2.2 ≠ 0 := by omega
      simp only [activeC, congrActiveForm, OAGForm.realize_and, OAGForm.Realize,
        realize_congr_step_iff hxe0 (L (Fin.last (t + 1))) (r0.sub x.1) k0 xs Hs step hstep,
        LinTerm.eval_sub, show r0.eval xs - x.1.eval xs - k0 • step = (r0.eval xs - k0 • step) - x.1.eval xs by abel]
      refine and_congr_right fun _ => ?_
      cases r1 with
      | none => simp
      | some c =>
        have he0 : e ≠ 0 := by have := hr1s c rfl; omega
        simp only [OAGForm.Realize, OAGAtom.Realize, ↓reduceIte, he0, LinTerm.eval_sub,
          Option.some.injEq, forall_eq']; rfl
    have hdrop_iff : (match r1 with
        | none => (OAGForm.tru (n := n) (m := m))
        | some c => .and (.atom (.congr (r0.sub c) (L (Fin.last (t + 1))) k0 p e)) (recPrev c pos typeB)).Realize xs Hs ↔
        (∀ c, r1 = some c →
          (∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - c.eval xs = h + (p ^ e) • g) ∧
          semPrev (c.eval xs) (pos.map fun x => (x.1.eval xs, x.2)) (typeB.map fun x => (x.1.eval xs, x.2))) := by
      cases r1 with
      | none => simp
      | some c =>
        have he0 : e ≠ 0 := by have := hr1s c rfl; omega
        simp only [Option.some.injEq, forall_eq', OAGForm.realize_and, OAGForm.Realize,
          realize_congr_step_iff he0 (L (Fin.last (t + 1))) (r0.sub c) k0 xs Hs step hstep,
          LinTerm.eval_sub, show r0.eval xs - c.eval xs - k0 • step = (r0.eval xs - k0 • step) - c.eval xs by abel]
        refine and_congr_right fun _ => ?_
        rw [hrec c pos typeB
          (fun x hx => ⟨(hpos_b x hx).1, by have := (hpos_b x hx).2; omega⟩)
          (fun x hx => hforb_b x (List.mem_filter.1 hx).1)]
        simp only [semPrev, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    -- Apply `CongrLevelSat_iff` on `rem' + 1`!
    have hsem_iff := CongrLevelSat_iff (L := fun i => (L i).eval Hs) hp hLmono semPrev
      (fun _ _ _ _ _ => Iff.rfl) (rem' + 1) e he (r0.eval xs - k0 • step) (r1.map fun c => c.eval xs)
      (fun h => hr1 (by cases r1 <;> simp at h ⊢))
      (pos.map fun x => (x.1.eval xs, x.2)) (forb.map fun x => (x.1.eval xs, x.2))
      (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact hpos_b)
      (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact hforb_b)
    -- Show `typeC_sem` in `CongrLevelSat` equals `actList.map ...`!
    set actList := candC.filter (fun x => (Classical.propDecidable ((activeC x).Realize xs Hs)).decide)
    set reps := dedupCosets p (e + 1) Lprev (actList.map fun x => (x.1.eval xs, x.2))
    have htypeC_eq :
        (forb.map fun x => (x.1.eval xs, x.2)).filter (fun x =>
          decide (e < x.2.2) &&
          (Classical.propDecidable (∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - x.1 = h + (p ^ x.2.2) • g)).decide &&
          (match r1.map fun c => c.eval xs with
           | none => true
           | some c => (Classical.propDecidable (∃ h ∈ Lprev, ∃ g : G, c - x.1 = h + (p ^ e) • g)).decide)) =
        actList.map fun x => (x.1.eval xs, x.2) := by
      simp only [actList, candC, List.filter_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun x hx => ?_
      by_cases hgt : e < x.2.2
      · have hxC : x ∈ candC := List.mem_filter.2 ⟨hx, decide_eq_true hgt⟩
        have hact := hact_iff x hxC
        simp only [hgt, decide_true, Bool.true_and, Bool.and_true]
        cases r1 with
        | none =>
          simp only [Option.map_none, Bool.and_true]
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          simpa [hgt] using hact.symm
        | some c =>
          simp only [Option.map_some]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          simpa [hgt, Option.some.injEq, forall_eq'] using hact.symm
      · simp [hgt]
    constructor
    · rintro (⟨hdim, hdrop⟩ | ⟨_, ⟨r, hrC, rfl⟩, hr⟩)
      · -- Branch 1: `hasDimForCosetsForm` + `dropDown`!
        rw [realize_hasDimForCosetsForm hp] at hdim
        rw [hdrop_iff] at hdrop
        have hsat : CongrLevelSat p E Lprev Ltop semPrev (rem' + 1) e (r0.eval xs - k0 • step)
            (r1.map fun c => c.eval xs) (pos.map fun x => (x.1.eval xs, x.2))
            (forb.map fun x => (x.1.eval xs, x.2)) := by
          simp only [CongrLevelSat]
          erw [htypeC_eq]
          have htypeB_eq : (forb.map fun x => (x.1.eval xs, x.2)).filter (fun x => decide (x.2.2 ≤ e)) =
              typeB.map fun x => (x.1.eval xs, x.2) := by simp [typeB, List.filter_map, Function.comp_def]
          rw [htypeB_eq]
          have hdrop' : ∀ c, r1.map (fun c => c.eval xs) = some c →
              (∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - c = h + (p ^ e) • g) ∧
              semPrev c (pos.map fun x => (x.1.eval xs, x.2)) (typeB.map fun x => (x.1.eval xs, x.2)) := by
            intro c hc; cases r1 with
            | none => simp at hc
            | some c0 => simp at hc; subst hc; exact hdrop c0 rfl
          split_ifs
          · exact hdrop'
          · left; exact ⟨hdim, hdrop'⟩
        obtain ⟨y, hy0, hy1, hpos, hforb⟩ := hsem_iff.2 hsat
        exact ⟨y, hy0, fun c hc => hy1 (c.eval xs) (by simp [hc]),
          fun x hx => hpos _ (List.mem_map.2 ⟨x, hx, rfl⟩),
          fun x hx => hforb _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
      · -- Branch 2: `∃ r ∈ candC, activeC r ∧ rec`!
        rw [OAGForm.realize_and] at hr
        obtain ⟨hact_r, hrec_r⟩ := hr
        have hact_r' : (activeC r).Realize xs Hs := by
          cases r1 <;> exact hact_r
        rw [ih (e + 1) (by omega) r0 (some r.1) (by simp) (fun _ _ => by omega) pos forb
          (fun x hx => ⟨(hpos_b x hx).1, by have := (hpos_b x hx).2; omega⟩) hforb_b] at hrec_r
        obtain ⟨y, hy0, hyr, hpos, hforb⟩ := hrec_r
        obtain ⟨_, hr1_hit⟩ := (hact_iff r hrC).1 hact_r'
        refine ⟨y, hy0, fun c hc => ?_, hpos, hforb⟩
        obtain ⟨hl1, hhl1, gl1, heq1⟩ := hyr r.1 rfl
        obtain ⟨hl2, hhl2, gl2, heq2⟩ := hr1_hit c hc
        refine ⟨hl1 - hl2, Lprev.sub_mem hhl1 hhl2, p • gl1 - gl2, ?_⟩
        have : y - c.eval xs = (y - r.1.eval xs) - (c.eval xs - r.1.eval xs) := by abel
        rw [this, heq1, heq2, pow_succ, mul_smul, smul_sub]; abel
    · rintro ⟨y, hy0, hy1, hpos, hforb⟩
      have hsat := hsem_iff.1 ⟨y, hy0,
        fun c hc => by cases r1 with | none => simp at hc | some c0 => simp at hc; subst hc; exact hy1 c0 rfl,
        by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact hpos,
        by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact hforb⟩
      simp only [CongrLevelSat] at hsat
      erw [htypeC_eq] at hsat
      have htypeB_eq : (forb.map fun x => (x.1.eval xs, x.2)).filter (fun x => decide (x.2.2 ≤ e)) =
          typeB.map fun x => (x.1.eval xs, x.2) := by simp [typeB, List.filter_map, Function.comp_def]
      rw [htypeB_eq] at hsat
      split_ifs at hsat with hempty
      · left
        have hact_nil : actList = [] :=
          List.map_eq_nil_iff.1 (List.isEmpty_iff.1 hempty)
        have hreps0 : reps.length = 0 := by simp [reps, hact_nil, dedupCosets, dedupCosetsGo]
        refine ⟨?_, ?_⟩
        · rw [realize_hasDimForCosetsForm hp]
          change HasDimAtLeast p Lprev Ltop (minDimFor p 1 reps.length)
          rw [hreps0]
          have hmd0 : minDimFor p 1 0 = 0 := by
            have hnot : ¬ (p ≤ 1 ∨ 1 = 0) := by have := hp.two_le; omega
            simp [minDimFor, hnot, minDimFor.go]
          rw [hmd0]
          exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
        · rw [hdrop_iff]; intro c hc; exact hsat (c.eval xs) (by simp [hc])
      · rcases hsat with ⟨hdim, hdrop⟩ | ⟨r, hr_rep, hrec_sat⟩
        · left
          refine ⟨?_, ?_⟩
          · rw [realize_hasDimForCosetsForm hp]
            exact hdim
          · rw [hdrop_iff]; intro c hc; exact hdrop (c.eval xs) (by simp [hc])
        · right
          have hr_in := (dedupCosets_sublist p (e + 1) Lprev _).subset hr_rep
          rw [List.mem_map] at hr_in
          obtain ⟨r0', hr0'_act, hr0'_eq⟩ := hr_in
          have hr0'_cand : r0' ∈ candC := (List.mem_filter.1 hr0'_act).1
          have hr0'_act' : (activeC r0').Realize xs Hs := by
            simpa using (List.mem_filter.1 hr0'_act).2
          refine ⟨_, ⟨r0', hr0'_cand, rfl⟩, ?_⟩
          rw [OAGForm.realize_and]
          refine ⟨(by cases r1 <;> exact hr0'_act'), ?_⟩
          rw [ih (e + 1) (by omega) r0 (some r0'.1) (by simp) (fun _ _ => by omega) pos forb
            (fun x hx => ⟨(hpos_b x hx).1, by have := (hpos_b x hx).2; omega⟩) hforb_b]
          -- Extract a witness `y'` from `hrec_sat` via `CongrLevelSat_iff`!
          let forbNext := (typeB.map fun x => (x.1.eval xs, x.2)) ++
            (actList.map fun x => (x.1.eval xs, x.2)).filter (fun x =>
              (Classical.propDecidable (∃ h ∈ Lprev, ∃ g : G, x.1 - r.1 = h + (p ^ (e + 1)) • g)).decide)
          have hforbN_b : ∀ x ∈ forbNext, 1 ≤ x.2.2 ∧ x.2.2 ≤ E := by
            intro x hx
            simp only [forbNext, List.mem_append, List.mem_map, List.mem_filter] at hx
            rcases hx with ⟨z, hz, rfl⟩ | ⟨⟨z, hz, rfl⟩, _⟩
            · exact hforb_b z (List.mem_filter.1 hz).1
            · exact hforb_b z (List.mem_filter.1 (List.mem_filter.1 hz).1).1
          have hsem_next := CongrLevelSat_iff (L := fun i => (L i).eval Hs) hp hLmono semPrev
            (fun _ _ _ _ _ => Iff.rfl) rem' (e + 1) (by omega) (r0.eval xs - k0 • step) (some r.1)
            (by simp) (pos.map fun x => (x.1.eval xs, x.2)) forbNext
            (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
                exact fun x hx => ⟨(hpos_b x hx).1, by have := (hpos_b x hx).2; omega⟩)
            hforbN_b
          obtain ⟨y', hy'0, hy'r, hy'pos, hy'forbN⟩ := hsem_next.2 hrec_sat
          have hr1_eq : r.1 = r0'.1.eval xs := congrArg Prod.fst hr0'_eq.symm
          refine ⟨y', hy'0, fun c hc => by
              injection hc with hcr; subst hcr; rw [← hr1_eq]; exact hy'r r.1 rfl,
            fun x hx => hy'pos _ (List.mem_map.2 ⟨x, hx, rfl⟩), fun x hx hhit => ?_⟩
          by_cases hle : x.2.2 ≤ e
          · exact hy'forbN _ (List.mem_append_left _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true hle⟩, rfl⟩)) hhit
          · have hgt : e < x.2.2 := by omega
            have hxC : x ∈ candC := List.mem_filter.2 ⟨hx, decide_eq_true hgt⟩
            obtain ⟨hxL, hhx, gx, heqx⟩ := hhit
            have htop : ∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - x.1.eval xs = h + (p ^ x.2.2) • g := by
              refine ⟨hxL - (y' - (r0.eval xs - k0 • step)), Ltop.sub_mem (hLle _ (hLcast_le x.2.1 _ hhx)) hy'0, gx, ?_⟩
              have : (r0.eval xs - k0 • step) - x.1.eval xs = (y' - x.1.eval xs) - (y' - (r0.eval xs - k0 • step)) := by abel
              rw [this, heqx]; abel
            have hsame : ∃ h ∈ Lprev, ∃ g : G, x.1.eval xs - r.1 = h + (p ^ (e + 1)) • g := by
              obtain ⟨hl1, hhl1, gl1, heq1⟩ := hy'r r.1 rfl
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
              have hpe : (p ^ x.2.2) • gx = (p ^ (e + 1)) • ((p ^ k) • gx) := by
                rw [← mul_smul, ← pow_add, ← hk]
              refine ⟨hl1 - hxL, Lprev.sub_mem hhl1 (hLcast_le x.2.1 _ hhx), gl1 - (p ^ k) • gx, ?_⟩
              have : x.1.eval xs - r.1 = (y' - r.1) - (y' - x.1.eval xs) := by abel
              rw [this, heq1, heqx, hpe, smul_sub]; abel
            have hx_act : (activeC x).Realize xs Hs := by
              rw [hact_iff x hxC]
              refine ⟨htop, fun c hc => ?_⟩
              obtain ⟨_, hr0'_r1⟩ := (hact_iff r0' hr0'_cand).1 hr0'_act'
              obtain ⟨hl1, hhl1, gl1, heq1⟩ := hr0'_r1 c hc
              obtain ⟨hl2, hhl2, gl2, heq2⟩ := hsame
              rw [hr1_eq] at heq2
              refine ⟨hl1 - hl2, Lprev.sub_mem hhl1 hhl2, gl1 - p • gl2, ?_⟩
              have : c.eval xs - x.1.eval xs = (c.eval xs - r0'.1.eval xs) - (x.1.eval xs - r0'.1.eval xs) := by abel
              rw [this, heq1, heq2, pow_succ, mul_smul, smul_sub]; abel
            have hx_in_act : x ∈ actList := List.mem_filter.2 ⟨hxC, @decide_eq_true _ (Classical.propDecidable _) hx_act⟩
            exact hy'forbN _ (List.mem_append_right _ (List.mem_filter.2
              ⟨List.mem_map.2 ⟨x, hx_in_act, rfl⟩, @decide_eq_true _ (Classical.propDecidable _) hsame⟩))
              ⟨hxL, hhx, gx, heqx⟩

/-- Helper for `maxExpTerm`. -/
theorem maxExpTerm_none_iff {n : ℕ} {α : Type} :
    ∀ xs : List (LinTerm n × α × ℕ), maxExpTerm xs = none ↔ xs = []
  | [] => by simp [maxExpTerm]
  | x :: xs => by
    simp only [maxExpTerm, reduceCtorEq, iff_false]
    cases maxExpTerm xs with
    | none => simp
    | some y => dsimp only; split_ifs <;> simp

theorem maxExpTerm_some_mem_and_max {n : ℕ} {α : Type} :
    ∀ (xs : List (LinTerm n × α × ℕ)) (m : LinTerm n × α × ℕ), maxExpTerm xs = some m →
      m ∈ xs ∧ ∀ x ∈ xs, x.2.2 ≤ m.2.2
  | [], _, h => by simp [maxExpTerm] at h
  | x :: xs, m, h => by
    simp only [maxExpTerm] at h
    cases hrec : maxExpTerm xs with
    | none =>
      rw [hrec] at h; dsimp only at h
      injection h with hxm; subst hxm
      have hnil := (maxExpTerm_none_iff xs).1 hrec
      subst hnil
      exact ⟨by simp, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact le_refl _⟩
    | some y =>
      rw [hrec] at h; dsimp only at h
      obtain ⟨hy_mem, hy_max⟩ := maxExpTerm_some_mem_and_max xs y hrec
      split_ifs at h with hle
      · injection h with hxm; subst hxm
        refine ⟨by simp, fun z hz => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_refl _
        · exact le_trans (hy_max z hz') hle
      · injection h with hym; subst hym
        refine ⟨by simp [hy_mem], fun z hz => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · omega
        · exact hy_max z hz'

/-- Main Syntactic Congruence-System Equivalence Theorem:
    `(congrSysForm p E L r0 k0 pos forb).Realize xs Hs` iff there exists `y` in
    `(r0 - k0 • step) + L (Fin.last t)` satisfying all `pos` and avoiding all `forb`. -/
theorem realize_congrSysForm {n m : ℕ} {p E : ℕ} (hp : p.Prime)
    {xs : Fin n → G} {Hs : Fin m → CSub G} :
    ∀ {t : ℕ} (L : Fin (t + 1) → SubTerm m) (_ : Monotone fun i => (L i).eval Hs)
      (r0 : LinTerm n) (k0 : ℤ) (step : G) (_ : k0 ≠ 0 → IsStep ((L (Fin.last t)).eval Hs) step)
      (pos forb : List (LinTerm n × Fin (t + 1) × ℕ)),
      (∀ x ∈ pos, 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      (∀ x ∈ forb, 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
      ((congrSysForm p E L r0 k0 pos forb).Realize xs Hs ↔
        ∃ y : G, y - (r0.eval xs - k0 • step) ∈ (L (Fin.last t)).eval Hs ∧
          (∀ x ∈ pos, ∃ h ∈ (L x.2.1).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ∧
          (∀ x ∈ forb, ¬ ∃ h ∈ (L x.2.1).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g))
  | 0, L, _, r0, k0, step, hstep, pos, forb, hpos_b, hforb_b => by
    simp only [congrSysForm, OAGForm.realize_and, OAGForm.realize_bigAnd, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OAGForm.realize_not, OAGForm.Realize]
    constructor
    · rintro ⟨hpos, hforb⟩
      refine ⟨r0.eval xs - k0 • step, by rw [sub_self]; exact ((L 0).eval Hs).zero_mem,
        fun x hx => ?_, fun x hx => ?_⟩
      · have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        have he0 : x.2.2 ≠ 0 := by have := (hpos_b x hx).1; omega
        have h := (realize_congr_step_iff he0 (L 0) (r0.sub x.1) k0 xs Hs step hstep).1 (hpos x hx)
        rw [hx0]; simpa [LinTerm.eval_sub, sub_sub, add_comm] using h
      · have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        have he0 : x.2.2 ≠ 0 := by have := (hforb_b x hx).1; omega
        have h := mt (realize_congr_step_iff he0 (L 0) (r0.sub x.1) k0 xs Hs step hstep).2 (hforb x hx)
        rw [hx0]; simpa [LinTerm.eval_sub, sub_sub, add_comm] using h
    · rintro ⟨y, hy0, hpos, hforb⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        have he0 : x.2.2 ≠ 0 := by have := (hpos_b x hx).1; omega
        rw [realize_congr_step_iff he0 (L 0) (r0.sub x.1) k0 xs Hs step hstep]
        obtain ⟨h, hh, g, heq⟩ := hpos x hx
        rw [hx0] at hh
        exact ⟨h - (y - (r0.eval xs - k0 • step)), ((L 0).eval Hs).sub_mem hh hy0, g, by
          rw [LinTerm.eval_sub]
          have : r0.eval xs - x.1.eval xs - k0 • step = (y - x.1.eval xs) - (y - (r0.eval xs - k0 • step)) := by abel
          rw [this, heq]; abel⟩
      · have hx0 : x.2.1 = 0 := Fin.ext (by omega)
        have he0 : x.2.2 ≠ 0 := by have := (hforb_b x hx).1; omega
        rw [realize_congr_step_iff he0 (L 0) (r0.sub x.1) k0 xs Hs step hstep]
        rintro ⟨h, hh, g, heq⟩
        exact hforb x hx ⟨h + (y - (r0.eval xs - k0 • step)), hx0 ▸ ((L 0).eval Hs).add_mem hh hy0, g, by
          rw [LinTerm.eval_sub] at heq
          have : y - x.1.eval xs = (r0.eval xs - x.1.eval xs - k0 • step) + (y - (r0.eval xs - k0 • step)) := by abel
          rw [this, heq]; abel⟩
  | t + 1, L, hLmono, r0, k0, step, hstep, pos, forb, hpos_b, hforb_b => by
    simp only [congrSysForm, OAGForm.realize_and, OAGForm.realize_bigAnd, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OAGForm.realize_not, OAGForm.Realize]
    set Ltop := (L (Fin.last (t + 1))).eval Hs
    set posTop := pos.filter (fun x => decide (x.2.1 = Fin.last (t + 1)))
    set forbTop := forb.filter (fun x => decide (x.2.1 = Fin.last (t + 1)))
    set posLow : List (LinTerm n × Fin (t + 1) × ℕ) := pos.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    set forbLow : List (LinTerm n × Fin (t + 1) × ℕ) := forb.filterMap fun x =>
      if h : x.2.1.val < t + 1 then some (x.1, ⟨x.2.1.val, h⟩, x.2.2) else none
    have hrec_prev : ∀ r0' pos' forb',
        (∀ x ∈ pos', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
        (∀ x ∈ forb', 1 ≤ x.2.2 ∧ x.2.2 ≤ E) →
        ((congrSysForm p E (fun i : Fin (t + 1) => L i.castSucc) r0' 0 pos' forb').Realize xs Hs ↔
          ∃ y : G, y - r0'.eval xs ∈ (L (Fin.last t).castSucc).eval Hs ∧
            (∀ x ∈ pos', ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ∧
            (∀ x ∈ forb', ¬ ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g)) := by
      intro r0' pos' forb' hp' hf'
      simpa using realize_congrSysForm hp (fun i : Fin (t + 1) => L i.castSucc)
        (fun i j hij => hLmono (Fin.castSucc_le_castSucc_iff.2 hij)) r0' 0 0 (fun h => absurd rfl h)
        pos' forb' hp' hf'
    have hposLow_b : ∀ x ∈ posLow, 1 ≤ x.2.2 ∧ x.2.2 ≤ E := by
      intro x hx; rw [List.mem_filterMap] at hx
      obtain ⟨z, hz, hopt⟩ := hx; split_ifs at hopt with hlt
      injection hopt with hxz; subst hxz; exact hpos_b z hz
    have hforbLow_b : ∀ x ∈ forbLow, 1 ≤ x.2.2 ∧ x.2.2 ≤ E := by
      intro x hx; rw [List.mem_filterMap] at hx
      obtain ⟨z, hz, hopt⟩ := hx; split_ifs at hopt with hlt
      injection hopt with hxz; subst hxz; exact hforb_b z hz
    have htop_pos : (∀ x ∈ posTop, (OAGAtom.congr (r0.sub x.1) (L (Fin.last (t + 1))) k0 p x.2.2).Realize xs Hs) ↔
        (∀ x ∈ pos, x.2.1 = Fin.last (t + 1) →
          ∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - x.1.eval xs = h + (p ^ x.2.2) • g) := by
      constructor
      · intro h x hx hlast
        have he0 : x.2.2 ≠ 0 := by have := (hpos_b x hx).1; omega
        have hx' := (realize_congr_step_iff he0 (L (Fin.last (t + 1))) (r0.sub x.1) k0 xs Hs step hstep).1
          (h x (List.mem_filter.2 ⟨hx, decide_eq_true hlast⟩))
        simpa [LinTerm.eval_sub, sub_sub, add_comm] using hx'
      · intro h x hx
        have ⟨hxp, hlast⟩ := List.mem_filter.1 hx
        have he0 : x.2.2 ≠ 0 := by have := (hpos_b x hxp).1; omega
        rw [realize_congr_step_iff he0 (L (Fin.last (t + 1))) (r0.sub x.1) k0 xs Hs step hstep]
        simpa [LinTerm.eval_sub, sub_sub, add_comm] using h x hxp (of_decide_eq_true hlast)
    have htop_forb : (∀ x ∈ forbTop, ¬ (OAGAtom.congr (r0.sub x.1) (L (Fin.last (t + 1))) k0 p x.2.2).Realize xs Hs) ↔
        (∀ x ∈ forb, x.2.1 = Fin.last (t + 1) →
          ¬ ∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - x.1.eval xs = h + (p ^ x.2.2) • g) := by
      constructor
      · intro h x hx hlast
        have he0 : x.2.2 ≠ 0 := by have := (hforb_b x hx).1; omega
        have hx' := mt (realize_congr_step_iff he0 (L (Fin.last (t + 1))) (r0.sub x.1) k0 xs Hs step hstep).2
          (h x (List.mem_filter.2 ⟨hx, decide_eq_true hlast⟩))
        simpa [LinTerm.eval_sub, sub_sub, add_comm] using hx'
      · intro h x hx
        have ⟨hxf, hlast⟩ := List.mem_filter.1 hx
        have he0 : x.2.2 ≠ 0 := by have := (hforb_b x hxf).1; omega
        rw [realize_congr_step_iff he0 (L (Fin.last (t + 1))) (r0.sub x.1) k0 xs Hs step hstep]
        simpa [LinTerm.eval_sub, sub_sub, add_comm] using h x hxf (of_decide_eq_true hlast)
    have hlow_pos : ∀ y : G,
        (∀ x ∈ pos, x.2.1 ≠ Fin.last (t + 1) → ∃ h ∈ (L x.2.1).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ↔
        (∀ x ∈ posLow, ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) := by
      intro y; constructor
      · intro h x hx; rw [List.mem_filterMap] at hx
        obtain ⟨z, hz, hopt⟩ := hx; split_ifs at hopt with hlt
        injection hopt with hxz; subst hxz
        have hne : z.2.1 ≠ Fin.last (t + 1) := fun heq => by rw [heq] at hlt; simp at hlt
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        rw [hcast]; exact h z hz hne
      · intro h z hz hne
        have hlt : z.2.1.val < t + 1 := by
          have := z.2.1.isLt; have hval : z.2.1.val ≠ t + 1 := fun heq => hne (Fin.ext heq); omega
        have hmem : (z.1, (⟨z.2.1.val, hlt⟩ : Fin (t + 1)), z.2.2) ∈ posLow :=
          List.mem_filterMap.2 ⟨z, hz, by simp [hlt]⟩
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        simpa [hcast] using h _ hmem
    have hlow_forb : ∀ y : G,
        (∀ x ∈ forb, x.2.1 ≠ Fin.last (t + 1) → ¬ ∃ h ∈ (L x.2.1).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ↔
        (∀ x ∈ forbLow, ¬ ∃ h ∈ (L x.2.1.castSucc).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) := by
      intro y; constructor
      · intro h x hx; rw [List.mem_filterMap] at hx
        obtain ⟨z, hz, hopt⟩ := hx; split_ifs at hopt with hlt
        injection hopt with hxz; subst hxz
        have hne : z.2.1 ≠ Fin.last (t + 1) := fun heq => by rw [heq] at hlt; simp at hlt
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        rw [hcast]; exact h z hz hne
      · intro h z hz hne
        have hlt : z.2.1.val < t + 1 := by
          have := z.2.1.isLt; have hval : z.2.1.val ≠ t + 1 := fun heq => hne (Fin.ext heq); omega
        have hmem : (z.1, (⟨z.2.1.val, hlt⟩ : Fin (t + 1)), z.2.2) ∈ forbLow :=
          List.mem_filterMap.2 ⟨z, hz, by simp [hlt]⟩
        have hcast : (⟨z.2.1.val, hlt⟩ : Fin (t + 1)).castSucc = z.2.1 := Fin.ext rfl
        simpa [hcast] using h _ hmem
    have htop_iff : ∀ y : G, y - (r0.eval xs - k0 • step) ∈ Ltop →
        ((∀ x ∈ pos, x.2.1 = Fin.last (t + 1) → ∃ h ∈ (L x.2.1).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ↔
         (∀ x ∈ pos, x.2.1 = Fin.last (t + 1) → ∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - x.1.eval xs = h + (p ^ x.2.2) • g)) ∧
        ((∀ x ∈ forb, x.2.1 = Fin.last (t + 1) → ¬ ∃ h ∈ (L x.2.1).eval Hs, ∃ g : G, y - x.1.eval xs = h + (p ^ x.2.2) • g) ↔
         (∀ x ∈ forb, x.2.1 = Fin.last (t + 1) → ¬ ∃ h ∈ Ltop, ∃ g : G, (r0.eval xs - k0 • step) - x.1.eval xs = h + (p ^ x.2.2) • g)) := by
      intro y hy0
      refine ⟨⟨fun h x hx hlast => ?_, fun h x hx hlast => ?_⟩,
              ⟨fun h x hx hlast hhit => ?_, fun h x hx hlast hhit => ?_⟩⟩
      · obtain ⟨hl, hhl, g, heq⟩ := h x hx hlast; rw [hlast] at hhl
        exact ⟨hl - (y - (r0.eval xs - k0 • step)), Ltop.sub_mem hhl hy0, g, by
          have : (r0.eval xs - k0 • step) - x.1.eval xs = (y - x.1.eval xs) - (y - (r0.eval xs - k0 • step)) := by abel
          rw [this, heq]; abel⟩
      · obtain ⟨hl, hhl, g, heq⟩ := h x hx hlast
        exact ⟨hl + (y - (r0.eval xs - k0 • step)), hlast ▸ Ltop.add_mem hhl hy0, g, by
          have : y - x.1.eval xs = ((r0.eval xs - k0 • step) - x.1.eval xs) + (y - (r0.eval xs - k0 • step)) := by abel
          rw [this, heq]; abel⟩
      · obtain ⟨hl, hhl, g, heq⟩ := hhit
        exact h x hx hlast ⟨hl + (y - (r0.eval xs - k0 • step)), hlast ▸ Ltop.add_mem hhl hy0, g, by
          have : y - x.1.eval xs = ((r0.eval xs - k0 • step) - x.1.eval xs) + (y - (r0.eval xs - k0 • step)) := by abel
          rw [this, heq]; abel⟩
      · obtain ⟨hl, hhl, g, heq⟩ := hhit; rw [hlast] at hhl
        exact h x hx hlast ⟨hl - (y - (r0.eval xs - k0 • step)), Ltop.sub_mem hhl hy0, g, by
          have : (r0.eval xs - k0 • step) - x.1.eval xs = (y - x.1.eval xs) - (y - (r0.eval xs - k0 • step)) := by abel
          rw [this, heq]; abel⟩
    rw [htop_pos, htop_forb]
    cases hmax : maxExpTerm posLow with
    | none =>
      dsimp only
      have hpos_nil : posLow = [] := (maxExpTerm_none_iff posLow).1 hmax
      rw [realize_congrLevelForm hp hLmono _ hrec_prev step k0 hstep E 0 (by omega) r0 none
        (fun _ => rfl) (fun _ h => by cases h) posLow forbLow (by simp [hpos_nil]) hforbLow_b]
      constructor
      · rintro ⟨htp, htf, ⟨y, hy0, _, hlp, hlf⟩⟩
        refine ⟨y, hy0, fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).1.2 htp x hx hlast
          · exact (hlow_pos y).2 hlp x hx hlast
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).2.2 htf x hx hlast
          · exact (hlow_forb y).2 hlf x hx hlast
      · rintro ⟨y, hy0, hpos, hforb⟩
        refine ⟨(htop_iff y hy0).1.1 (fun x hx _ => hpos x hx),
                (htop_iff y hy0).2.1 (fun x hx _ => hforb x hx),
                ⟨y, hy0, (fun _ h => by cases h), (hlow_pos y).1 (fun x hx _ => hpos x hx),
                  (hlow_forb y).1 (fun x hx _ => hforb x hx)⟩⟩
    | some m =>
      dsimp only
      obtain ⟨hm_mem, hm_max⟩ := maxExpTerm_some_mem_and_max posLow m hmax
      have hm_b : 1 ≤ m.2.2 ∧ m.2.2 ≤ E := hposLow_b m hm_mem
      rw [realize_congrLevelForm hp hLmono _ hrec_prev step k0 hstep (E - m.2.2) m.2.2 (by omega)
        r0 (some m.1) (by simp) (fun _ _ => hm_b.1) posLow forbLow
        (fun x hx => ⟨(hposLow_b x hx).1, hm_max x hx⟩) hforbLow_b]
      constructor
      · rintro ⟨htp, htf, ⟨y, hy0, _, hlp, hlf⟩⟩
        refine ⟨y, hy0, fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).1.2 htp x hx hlast
          · exact (hlow_pos y).2 hlp x hx hlast
        · by_cases hlast : x.2.1 = Fin.last (t + 1)
          · exact (htop_iff y hy0).2.2 htf x hx hlast
          · exact (hlow_forb y).2 hlf x hx hlast
      · rintro ⟨y, hy0, hpos, hforb⟩
        have hlp := (hlow_pos y).1 (fun x hx _ => hpos x hx)
        obtain ⟨hl, hhl, g, heq⟩ := hlp m hm_mem
        have hm_prev : ∃ h ∈ (L (Fin.last t).castSucc).eval Hs, ∃ g : G, y - m.1.eval xs = h + (p ^ m.2.2) • g :=
          ⟨hl, hLmono (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last m.2.1)) hl hhl, g, heq⟩
        exact ⟨(htop_iff y hy0).1.1 (fun x hx _ => hpos x hx),
               (htop_iff y hy0).2.1 (fun x hx _ => hforb x hx),
               ⟨y, hy0, (fun c hc => by injection hc with hcm; subst hcm; exact hm_prev),
                 hlp, (hlow_forb y).1 (fun x hx _ => hforb x hx)⟩⟩

end CongrSysSyntax

/-! ## Section 3: Prime Factorization and Multi-Prime CRT Bridge -/

section MultiPrimeCRT

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Computable prime-power factorization of `m ≥ 1`: returns `(p, e)` pairs with `p.Prime`,
    `1 ≤ e`, pairwise distinct primes, and `∏ p^e = m`. -/
def primeFactorsPowAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, d, m =>
    if m ≤ 1 then []
    else if d * d > m then [(m, 1)]
    else if m % d = 0 then
      let v := natVal d m
      (d, v) :: primeFactorsPowAux fuel (d + 1) (m / d ^ v)
    else
      primeFactorsPowAux fuel (d + 1) m

def primeFactorsPow (m : ℕ) : List (ℕ × ℕ) :=
  primeFactorsPowAux m 2 m

private theorem primeFactorsPowAux_spec :
    ∀ (fuel d m : ℕ), 2 ≤ d → 1 ≤ m → m ≤ fuel + d - 1 →
      (∀ q : ℕ, 2 ≤ q → q < d → ¬ (q ∣ m)) →
      (∀ x ∈ primeFactorsPowAux fuel d m, x.1.Prime ∧ 1 ≤ x.2 ∧ d ≤ x.1) ∧
      (primeFactorsPowAux fuel d m).Pairwise (fun a b => a.1 < b.1) ∧
      ((primeFactorsPowAux fuel d m).map fun x => x.1 ^ x.2).prod = m
  | 0, d, m, hd, hm, hle, hmin => by
    have hm1 : m = 1 := by
      by_contra hne
      have h2 : 2 ≤ m := by omega
      have hmlt : m < d := by omega
      exact hmin m h2 hmlt (dvd_refl m)
    subst hm1
    simp [primeFactorsPowAux]
  | fuel + 1, d, m, hd, hm, hle, hmin => by
    simp only [primeFactorsPowAux]
    split_ifs with hm1 hsq hmod
    · have : m = 1 := by omega
      subst this; simp
    · have hm_prime : m.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun k hk2 hkm hdvd => ?_⟩
        by_cases hkd : k < d
        · exact hmin k hk2 hkd hdvd
        · have hquot_lt : m / k < d := by
            have h1 : k * (m / k) = m := Nat.mul_div_cancel' hdvd
            by_contra hge; push Not at hge
            have h2 : d * d ≤ k * (m / k) := Nat.mul_le_mul (by omega) hge
            omega
          have hquot2 : 2 ≤ m / k := by
            have h1 : k * (m / k) = m := Nat.mul_div_cancel' hdvd
            by_contra hlt; push Not at hlt
            have : m / k ≤ 1 := by omega
            have : k * (m / k) ≤ k * 1 := Nat.mul_le_mul_left k this
            omega
          exact hmin (m / k) hquot2 hquot_lt (Nat.div_dvd_of_dvd hdvd)
      have hdm : d ≤ m := by
        by_contra hlt; push Not at hlt
        exact hmin m (by omega) hlt (dvd_refl m)
      simp [hm_prime, hdm]
    · have hd_prime : d.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨hd, fun k hk2 hkd hdvd => ?_⟩
        exact hmin k hk2 hkd (dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hmod))
      obtain ⟨hdvd_pow, hcop_d⟩ := natVal_spec hd_prime hm
      set v := natVal d m
      have hv1 : 1 ≤ v := by
        by_contra hv0
        have hvz : v = 0 := by omega
        rw [hvz, pow_zero, Nat.div_one] at hcop_d
        exact hd_prime.not_dvd_one (hcop_d.dvd_of_dvd_mul_left (by simpa using Nat.dvd_of_mod_eq_zero hmod))
      have hm'_pos : 1 ≤ m / d ^ v := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_pow) (pow_pos hd_prime.pos v)
      have hm'_le : m / d ^ v ≤ fuel + (d + 1) - 1 := by
        have hlt : m / d ^ v < m := by
          have hd2 : 2 ≤ d ^ v := by
            calc 2 ≤ d := hd
              _ = d ^ 1 := (pow_one d).symm
              _ ≤ d ^ v := Nat.pow_le_pow_right hd_prime.pos hv1
          exact Nat.div_lt_self (by omega) hd2
        omega
      have hmin' : ∀ q : ℕ, 2 ≤ q → q < d + 1 → ¬ (q ∣ m / d ^ v) := by
        intro q hq2 hqd hdvdq
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hqd) with rfl | hqlt
        · exact hd_prime.not_dvd_one (hcop_d.dvd_of_dvd_mul_left (by simpa using hdvdq))
        · exact hmin q hq2 hqlt (dvd_trans hdvdq (Nat.div_dvd_of_dvd hdvd_pow))
      obtain ⟨ih1, ih2, ih3⟩ := primeFactorsPowAux_spec fuel (d + 1) (m / d ^ v) (by omega) hm'_pos hm'_le hmin'
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨hd_prime, hv1, le_refl d⟩
        · obtain ⟨hp, he, hge⟩ := ih1 x hx'
          exact ⟨hp, he, by omega⟩
      · rw [List.pairwise_cons]
        exact ⟨fun x hx => by have := (ih1 x hx).2.2; omega, ih2⟩
      · simp only [List.map_cons, List.prod_cons, ih3]
        exact Nat.mul_div_cancel' hdvd_pow
    · have hmin' : ∀ q : ℕ, 2 ≤ q → q < d + 1 → ¬ (q ∣ m) := by
        intro q hq2 hqd hdvdq
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hqd) with rfl | hqlt
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvdq)
        · exact hmin q hq2 hqlt hdvdq
      obtain ⟨ih1, ih2, ih3⟩ := primeFactorsPowAux_spec fuel (d + 1) m (by omega) hm (by omega) hmin'
      exact ⟨fun x hx => let ⟨hp, he, hge⟩ := ih1 x hx; ⟨hp, he, by omega⟩, ih2, ih3⟩

theorem primeFactorsPow_spec {m : ℕ} (hm : 1 ≤ m) :
    (∀ x ∈ primeFactorsPow m, x.1.Prime ∧ 1 ≤ x.2) ∧
    (primeFactorsPow m).Pairwise (fun a b => a.1 < b.1) ∧
    ((primeFactorsPow m).map fun x => x.1 ^ x.2).prod = m := by
  have ⟨h1, h2, h3⟩ := primeFactorsPowAux_spec m 2 m (le_refl 2) hm (by omega) (fun _ h2 hlt => by omega)
  exact ⟨fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.1⟩, h2, h3⟩

/-- `y ∈ M • G` iff `y ∈ p^e • G` for every `(p, e) ∈ primeFactorsPow M`. -/
theorem mem_nsmul_iff_primeFactorsPow {M : ℕ} (hM : 1 ≤ M) (y : G) :
    (∃ x : G, y = M • x) ↔
    ∀ pe ∈ primeFactorsPow M, ∃ x : G, y = (pe.1 ^ pe.2) • x := by
  obtain ⟨hpr, hpw, hprod⟩ := primeFactorsPow_spec hM
  constructor
  · rintro ⟨x, rfl⟩ pe hpe
    have hdvd : pe.1 ^ pe.2 ∣ M := by
      rw [← hprod]
      exact List.dvd_prod (List.mem_map.2 ⟨pe, hpe, rfl⟩)
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q • x, by rw [hq, mul_smul]⟩
  · intro hall
    -- Prove by induction on any list `l` of pairwise-coprime moduli:
    -- if `∀ m ∈ l, ∃ x, y = m • x`, then `∃ x, y = l.prod • x`!
    have hprod_div : ∀ (l : List ℕ), l.Pairwise Nat.Coprime →
        (∀ m ∈ l, ∃ x : G, y = m • x) → ∃ x : G, y = l.prod • x := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨y, by simp⟩
      | cons a rest ih =>
        intro hpw' hall'
        rw [List.pairwise_cons] at hpw'
        obtain ⟨x1, hx1⟩ := hall' a (by simp)
        obtain ⟨x2, hx2⟩ := ih hpw'.2 (fun m hm => hall' m (by simp [hm]))
        have hcop : Nat.Coprime a rest.prod := by
          clear ih hx1 hx2 hall'
          induction rest with
          | nil => simp
          | cons b bs ihb =>
            rw [List.prod_cons]
            exact (hpw'.1 b (by simp)).mul_right
              (ihb ⟨fun c hc => hpw'.1 c (by simp [hc]), (List.pairwise_cons.1 hpw'.2).2⟩)
        let u : ℤ := Nat.gcdA a rest.prod
        let v : ℤ := Nat.gcdB a rest.prod
        have hbez := Nat.gcd_eq_gcd_ab a rest.prod
        rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        have huv : (a : ℤ) * u + (rest.prod : ℤ) * v = 1 := hbez.symm
        refine ⟨u • x2 + v • x1, ?_⟩
        rw [List.prod_cons, smul_add]
        have h1 : (a * rest.prod) • (u • x2) = ((a : ℤ) * u) • y := by
          rw [mul_smul, ← natCast_zsmul _ rest.prod, ← mul_zsmul, mul_comm (rest.prod : ℤ) u,
              mul_zsmul, natCast_zsmul, ← hx2, ← natCast_zsmul _ a, ← mul_zsmul]
        have h2 : (a * rest.prod) • (v • x1) = ((rest.prod : ℤ) * v) • y := by
          rw [mul_comm a rest.prod, mul_smul, ← natCast_zsmul _ a, ← mul_zsmul,
              mul_comm (a : ℤ) v, mul_zsmul, natCast_zsmul, ← hx1, ← natCast_zsmul _ rest.prod, ← mul_zsmul]
        rw [h1, h2, ← add_zsmul, huv, one_zsmul]
    rw [← hprod]
    apply hprod_div
    · rw [List.pairwise_map]
      refine (hpw.imp_of_mem ?_)
      intro a b ha hb hlt
      have hpa := (hpr a ha).1
      have hpb := (hpr b hb).1
      exact ((Nat.coprime_primes hpa hpb).2 (ne_of_lt hlt)).pow a.2 b.2
    · intro m hm
      rw [List.mem_map] at hm
      obtain ⟨pe, hpe, rfl⟩ := hm
      exact hall pe hpe

/-- Multi-prime CRT inside any convex subgroup `H : CSub G`:
    systems of prime-power congruences for pairwise distinct primes `ps` are jointly satisfiable
    in `r0 + H` iff each prime's system is individually satisfiable in `r0 + H`. -/
theorem exists_multi_prime_congr_iff {H : CSub G} {r0 : G} {s : ℕ}
    (p : Fin s → ℕ) (E : Fin s → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (P : Fin s → G → Prop)
    (hinv : ∀ i y1 y2, (∃ g : G, y1 - y2 = (p i ^ E i) • g) → (P i y1 ↔ P i y2)) :
    (∃ y : G, y - r0 ∈ H ∧ ∀ i : Fin s, P i y) ↔
    ∀ i : Fin s, ∃ y : G, y - r0 ∈ H ∧ P i y := by
  constructor
  · rintro ⟨y, hyH, hP⟩ i; exact ⟨y, hyH, hP i⟩
  · intro hall
    choose yi hyiH hyiP using hall
    have hcop : ∀ i j : Fin s, i ≠ j → Nat.Coprime (p i ^ E i) (p j ^ E j) := fun i j hij =>
      ((Nat.coprime_primes (hp i) (hp j)).2 (fun heq => hij (hinj heq))).pow (E i) (E j)
    let hs : Fin s → H.toAddSubgroup := fun i => ⟨yi i - r0, hyiH i⟩
    obtain ⟨h, hh⟩ := crt_nsmul s (fun i => p i ^ E i) hcop hs
    refine ⟨r0 + h.1, by simpa using h.2, fun i => ?_⟩
    obtain ⟨g, hg⟩ := hh i
    have hdiff : (r0 + h.1) - yi i = (p i ^ E i) • g.1 := by
      have hval : h.1 - (yi i - r0) = (p i ^ E i) • g.1 := congrArg Subtype.val hg
      have : (r0 + h.1) - yi i = h.1 - (yi i - r0) := by abel
      rw [this, hval]
    exact (hinv i (r0 + h.1) (yi i) ⟨g.1, hdiff⟩).2 (hyiP i)

end MultiPrimeCRT

/-! ## Section 3b: Plus-Subgroups (`H` and `H^+`) and Dimension Formulas -/

section PlusSubgroups

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A subgroup level in a congruence chain: either `H` (`.plain`) or `H^+` (`.plus`). -/
inductive PlusSubTerm (m : ℕ) : Type
  | plain (s : SubTerm m) : PlusSubTerm m
  | plus (s : SubTerm m) : PlusSubTerm m
  deriving DecidableEq, Repr

/-- Semantic membership in `L` mod `p^e • G` (`e ≥ 1`):
    - `plain H`: `v ∈ H + p^e • G`
    - `plus H`: `∀ H' > H, v ∈ H' + p^e • G` -/
def PlusMem (p e : ℕ) (v : G) : CSub G × Bool → Prop
  | (H, false) => ∃ h ∈ H, ∃ g : G, v = h + (p ^ e) • g
  | (H, true) => ∀ H' : CSub G, H < H' → ∃ h ∈ H', ∃ g : G, v = h + (p ^ e) • g

theorem PlusMem.zero {p e : ℕ} (L : CSub G × Bool) : PlusMem p e (0 : G) L := by
  cases L with | mk H b =>
    cases b
    · exact ⟨0, H.zero_mem, 0, by simp⟩
    · intro H' _; exact ⟨0, H'.zero_mem, 0, by simp⟩

theorem PlusMem.add {p e : ℕ} {L : CSub G × Bool} {u v : G}
    (hu : PlusMem p e u L) (hv : PlusMem p e v L) : PlusMem p e (u + v) L := by
  cases L with | mk H b =>
    cases b
    · obtain ⟨h1, hh1, g1, rfl⟩ := hu
      obtain ⟨h2, hh2, g2, rfl⟩ := hv
      exact ⟨h1 + h2, H.add_mem hh1 hh2, g1 + g2, by rw [smul_add]; abel⟩
    · intro H' hH'
      obtain ⟨h1, hh1, g1, rfl⟩ := hu H' hH'
      obtain ⟨h2, hh2, g2, rfl⟩ := hv H' hH'
      exact ⟨h1 + h2, H'.add_mem hh1 hh2, g1 + g2, by rw [smul_add]; abel⟩

theorem PlusMem.neg {p e : ℕ} {L : CSub G × Bool} {u : G}
    (hu : PlusMem p e u L) : PlusMem p e (-u) L := by
  cases L with | mk H b =>
    cases b
    · obtain ⟨h, hh, g, rfl⟩ := hu
      exact ⟨-h, H.neg_mem hh, -g, by rw [smul_neg]; abel⟩
    · intro H' hH'
      obtain ⟨h, hh, g, rfl⟩ := hu H' hH'
      exact ⟨-h, H'.neg_mem hh, -g, by rw [smul_neg]; abel⟩

theorem PlusMem.sub {p e : ℕ} {L : CSub G × Bool} {u v : G}
    (hu : PlusMem p e u L) (hv : PlusMem p e v L) : PlusMem p e (u - v) L := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Purity of `PlusMem` mod `p^e`: if `p^k • v ∈ L(e + k)` then `v ∈ L(e)`. -/
theorem PlusMem.of_pow_smul {p e k : ℕ} (hp : p.Prime) {L : CSub G × Bool} {v : G}
    (h : PlusMem p (e + k) ((p ^ k) • v) L) : PlusMem p e v L := by
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  cases L with | mk H b =>
    cases b
    · obtain ⟨h0, hh0, g, heq⟩ := h
      have hmem : (p ^ k) • (v - (p ^ e) • g) ∈ H := by
        have h1 : (p ^ k) • (v - (p ^ e) • g) = h0 := by
          rw [smul_sub, ← mul_smul, ← pow_add, Nat.add_comm k e, heq]; abel
        rwa [h1]
      exact ⟨v - (p ^ e) • g, H.mem_of_nsmul_mem' hpk_pos hmem, g, by abel⟩
    · intro H' hH'
      obtain ⟨h0, hh0, g, heq⟩ := h H' hH'
      have hmem : (p ^ k) • (v - (p ^ e) • g) ∈ H' := by
        have h1 : (p ^ k) • (v - (p ^ e) • g) = h0 := by
          rw [smul_sub, ← mul_smul, ← pow_add, Nat.add_comm k e, heq]; abel
        rwa [h1]
      exact ⟨v - (p ^ e) • g, H'.mem_of_nsmul_mem' hpk_pos hmem, g, by abel⟩

/-- Ordering on `CSub G × Bool` (lexicographic: `(H, false) < (H, true) < (H', false)` for `H < H'`). -/
def PlusLe (L1 L2 : CSub G × Bool) : Prop :=
  L1.1 < L2.1 ∨ (L1.1 = L2.1 ∧ (L1.2 = false ∨ L2.2 = true))

theorem PlusMem.mono {p e : ℕ} {L1 L2 : CSub G × Bool} (hle : PlusLe L1 L2) {v : G}
    (hv : PlusMem p e v L1) : PlusMem p e v L2 := by
  rcases L1 with ⟨H1, b1⟩; rcases L2 with ⟨H2, b2⟩
  rcases hle with hlt | ⟨rfl, hb⟩
  · cases b1 <;> cases b2
    · obtain ⟨h, hh, g, rfl⟩ := hv
      exact ⟨h, le_of_lt hlt h hh, g, rfl⟩
    · intro H' hH'
      obtain ⟨h, hh, g, rfl⟩ := hv
      exact ⟨h, le_of_lt (lt_trans hlt hH') h hh, g, rfl⟩
    · exact hv H2 hlt
    · intro H' hH'; exact hv H' (lt_trans hlt hH')
  · cases b1 <;> cases b2
    · exact hv
    · intro H' hH'
      obtain ⟨h, hh, g, rfl⟩ := hv
      exact ⟨h, le_of_lt hH' h hh, g, rfl⟩
    · simp at hb
    · exact hv

/-- Strict-between dimension `HasStrictDimAtLeast p L1 L2 r`:
    there exist `u_1, ..., u_r ∈ L2` whose nontrivial `𝔽_p`-combinations all lie outside `L1^{+, p, 1}`. -/
def HasStrictDimAtLeast (p : ℕ) (L1 L2 : CSub G) (r : ℕ) : Prop :=
  ∃ u : Fin r → G, (∀ i, u i ∈ L2) ∧
    ∀ c : Fin r → ℕ, (∀ i, c i < p) → (∃ i, c i ≠ 0) →
      ¬ PlusMem p 1 ((Finset.univ : Finset (Fin r)).sum (fun i => c i • u i)) (L1, true)

/-- Exact 1-quantifier characterization of `HasStrictDimAtLeast` for `r ≥ 1`! -/
theorem hasStrictDimAtLeast_iff {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (L1 L2 : CSub G) :
    HasStrictDimAtLeast p L1 L2 r ↔
    ∃ H1 : CSub G, HasJumpDimAtLeast p H1 1 ∧ L1 < H1 ∧ H1 < L2 ∧ HasDimAtLeast p H1 L2 r := by
  constructor
  · rintro ⟨u, huL2, hind⟩
    -- For each nonzero `c : Fin r → Fin p`, pick `H'_c > L1` with `∑ c i • u i ∉ H'_c + p • G`.
    let Nz := { c : Fin r → Fin p // ∃ i, (c i).val ≠ 0 }
    have hnz_nonempty : Nonempty Nz := by
      let c0 : Fin r → Fin p := fun _ => ⟨1, hp.one_lt⟩
      exact ⟨⟨c0, ⟨⟨0, by omega⟩, by simp [c0]⟩⟩⟩
    have hex : ∀ c : Nz, ∃ H' : CSub G, L1 < H' ∧
        ¬ ∃ h ∈ H', ∃ g : G, (Finset.univ : Finset (Fin r)).sum (fun i => (c.1 i).val • u i) = h + p • g := by
      intro c
      have hnot := hind (fun i => (c.1 i).val) (fun i => (c.1 i).isLt) c.2
      simp only [PlusMem, pow_one, not_forall] at hnot
      obtain ⟨H', hlt, hnot'⟩ := hnot
      exact ⟨H', hlt, hnot'⟩
    choose H' hH'gt hH'not using hex
    -- `Nz` is finite and nonempty, so take the minimum of `H' c` over all `c : Nz`!
    have hfin_ne : (Finset.univ : Finset Nz).Nonempty := Finset.univ_nonempty
    let S : Finset (CSub G) := Finset.univ.image H'
    have hS_ne : S.Nonempty := hfin_ne.image H'
    let Hmin : CSub G := S.min' hS_ne
    have hHmin_mem : Hmin ∈ S := Finset.min'_mem S hS_ne
    obtain ⟨cmin, _, hcmin⟩ := Finset.mem_image.1 hHmin_mem
    have hL1_lt_Hmin : L1 < Hmin := hcmin ▸ hH'gt cmin
    have hdim_Hmin : HasDimAtLeast p Hmin L2 r := by
      refine ⟨u, huL2, fun c hcp hne hhit => ?_⟩
      let c' : Nz := ⟨fun i => ⟨c i, hcp i⟩, hne⟩
      have hle : Hmin ≤ H' c' := Finset.min'_le S (H' c') (Finset.mem_image.2 ⟨c', Finset.mem_univ _, rfl⟩)
      obtain ⟨h, hh, g, heq⟩ := hhit
      exact hH'not c' ⟨h, hle h hh, g, heq⟩
    have hHmin_le_L2 : Hmin ≤ L2 := by
      rcases le_total Hmin L2 with hle | hge
      · exact hle
      · exfalso
        obtain ⟨u', hu'L2, hind'⟩ := hdim_Hmin
        have hnot_u0 := hind' (fun i => if i = ⟨0, hr⟩ then 1 else 0)
          (fun i => by split_ifs; exact hp.one_lt; exact hp.pos)
          ⟨⟨0, hr⟩, by simp⟩
        apply hnot_u0
        refine ⟨u' ⟨0, hr⟩, hge _ (hu'L2 ⟨0, hr⟩), 0, ?_⟩
        simp
    -- By the Spine–Dimension Bridge (`spine_chain_of_hasDimAtLeast`), find `H1 ∈ S_p(G)` with `Hmin ≤ H1 < L2`!
    obtain ⟨k, C, d, hCmono, hCge, hClt, hdpos, hCjump, hsum⟩ :=
      spine_chain_of_hasDimAtLeast hp r hHmin_le_L2 hdim_Hmin
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      subst hk'
      simp at hsum; omega
    let H1 := C ⟨0, hk_pos⟩
    refine ⟨H1, ?_, lt_of_lt_of_le hL1_lt_Hmin (hCge ⟨0, hk_pos⟩), hClt ⟨0, hk_pos⟩, ?_⟩
    · obtain ⟨v, hv, hvind⟩ := hCjump ⟨0, hk_pos⟩
      have hd1 : 0 < d ⟨0, hk_pos⟩ := hdpos ⟨0, hk_pos⟩
      refine ⟨fun _ => v ⟨0, hd1⟩, fun _ => hv ⟨0, hd1⟩, fun c hcp ⟨j, hj⟩ => ?_⟩
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hndiv := (hv ⟨0, hd1⟩).1
      have heq := (hv ⟨0, hd1⟩).2
      dsimp only [H1]
      rw [← heq]
      exact nsmul_not_mem_add_psmul hp (not_mem_H_n_add_nsmul hndiv) (Nat.pos_of_ne_zero hj) (hcp 0)
    · have hCge' : ∀ i : Fin k, H1 ≤ C i := fun i => by
        rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hgt
        · have : i = ⟨0, hk_pos⟩ := Fin.ext h0.symm
          rw [this]
        · exact le_of_lt (hCmono hgt)
      exact hasDimAtLeast_mono hsum.ge (hasDimAtLeast_of_spine_chain hp C hCmono hCge' hClt d hCjump)
  · rintro ⟨H1, _, hL1_lt, _, ⟨u, huL2, hind⟩⟩
    refine ⟨u, huL2, fun c hcp hne hall => ?_⟩
    have hhit := hall H1 hL1_lt
    rw [pow_one] at hhit
    exact hind c hcp hne hhit

/-- Computable formula for `HasStrictDimAtLeast p s1 s2 r`. -/
def strictDimForm {n m : ℕ} (p : ℕ) (s1 s2 : SubTerm m) (r : ℕ) : OAGForm n m :=
  if r = 0 then .tru
  else .exS p (.and (.atom (.subLt s1.shift (.var 0)))
                (.and (.atom (.subLt (.var 0) s2.shift))
                      (.atom (.hasDim p (.var 0) s2.shift r))))

theorem realize_strictDimForm {n m : ℕ} {p r : ℕ} (hp : p.Prime)
    (s1 s2 : SubTerm m) (xs : Fin n → G) (Hs : Fin m → CSub G) :
    (strictDimForm p s1 s2 r).Realize xs Hs ↔
    HasStrictDimAtLeast p (s1.eval Hs) (s2.eval Hs) r := by
  simp only [strictDimForm]
  split_ifs with hr0
  · subst hr0
    simp only [OAGForm.realize_tru, true_iff]
    exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
  · simp only [OAGForm.Realize, OAGForm.realize_and, OAGAtom.Realize, SubTerm.eval_shift]
    rw [hasStrictDimAtLeast_iff hp (by omega)]
    rfl

end PlusSubgroups

end FODecide.OrderedAbelianGroups
