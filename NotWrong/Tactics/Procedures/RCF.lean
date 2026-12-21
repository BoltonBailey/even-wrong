/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.ACF
public import NotWrong.Tactics.Procedures.SignTable

/-!
# Real closed fields: `Th(ℝ, 0, 1, +, ×, -)`

Quantifier elimination by the Cohen–Hörmander procedure. Formulas have atoms `P = 0` and `P > 0`
for polynomials `P` with integer coefficients. To eliminate `∃ x_0` from `φ`, collect the
polynomials of `φ` as polynomials in `x_0` (with coefficients polynomials in the other
variables) and compute their *sign table* (`NotWrong.Tactics.Procedures.SignTable`): `∃ x_0, φ`
holds iff some sign vector of the table satisfies `φ`.

The table of a family `F` is computed from the table of a family `Q` that is simpler: the longest
`p ∈ F` is replaced by its derivative `p'` and the pseudo-remainders of `p` by the other members
and by `p'`. In the table of `Q`, the sign of `p` at a root of some `q` is the sign of the
remainder of `p` by `q` (`derive`); between consecutive roots of the members of `F` and of `p'`,
`p` is monotone, so it has a root exactly when its signs at the ends are opposite
(`SignTable.Valid.ins`).

The signs of the leading coefficients are not known, so the procedure is written in
continuation-passing style: whenever it needs the sign of a coefficient (a polynomial in the
other variables), it produces a disjunction over the three possible signs (`withSign`).
-/

@[expose] public section

namespace FODecide.RCF

open FirstOrder FirstOrder.Language Structure Polynomial FODecide.LinearQE FODecide.ACF
  FODecide.ACF.UPoly FODecide.SignTable Filter Topology

/-! ### Derivatives and pseudo-remainders -/

/-- The derivative in `x_0`. -/
def derivU : UPoly → UPoly
  | [] => []
  | [_] => []
  | _ :: u => add u (shift 1 (derivU u))

theorem toP_derivU (u : UPoly) (ρ : ℕ → ℝ) : toP (derivU u) ρ = derivative (toP u ρ) := by
  induction u with
  | nil => simp [derivU, toP]
  | cons c u ih =>
    rcases u with _ | ⟨d, u⟩
    · simp [derivU, toP]
    · change toP (add (d :: u) (shift 1 (derivU (d :: u)))) ρ = _
      rw [toP_add, toP_shift, ih]
      simp only [toP, derivative_add, derivative_C, derivative_mul, derivative_X, pow_one]
      ring

theorem length_derivU (u : UPoly) : (derivU u).length = u.length - 1 := by
  induction u with
  | nil => simp [derivU]
  | cons c u ih =>
    rcases u with _ | ⟨d, u⟩
    · simp [derivU]
    · change (add (d :: u) (shift 1 (derivU (d :: u)))).length = _
      rw [length_add]
      simp only [shift, List.length_append, List.length_replicate, ih, List.length_cons]
      omega

/-- The number of steps of pseudo-division, which is the exponent of the leading coefficient of
the divisor. -/
def steps : ℕ → UPoly → UPoly → ℕ
  | 0, _, _ => 0
  | k + 1, f, g => if f.length < g.length then 0 else steps k (step f g) g + 1

theorem premAux_spec' {g : UPoly} (hg : g ≠ []) (ρ : ℕ → ℝ) (k : ℕ) (f : UPoly) :
    ∃ S : ℝ[X],
      C ((lc g).eval ρ) ^ steps k f g * toP f ρ = S * toP g ρ + toP (premAux k f g) ρ := by
  induction k generalizing f with
  | zero => exact ⟨0, by simp [premAux, steps]⟩
  | succ k ih =>
    by_cases hfg : f.length < g.length
    · exact ⟨0, by simp [premAux, steps, hfg]⟩
    · have hs := step_spec hg (not_lt.1 hfg) ρ
      obtain ⟨S, hS⟩ := ih (step f g)
      refine ⟨S + C ((lc g).eval ρ) ^ steps k (step f g) g * C ((lc f).eval ρ) *
        X ^ (f.length - g.length), ?_⟩
      simp only [premAux, steps, hfg, ↓reduceIte]
      rw [hs.1] at hS
      linear_combination hS

/-- The exponent in `prem`. -/
def premExp (f g : UPoly) : ℕ := steps f.length f g

/-- At a root of `g`, the sign of `f` is determined by the sign of its pseudo-remainder. -/
theorem sign_at_root {f g : UPoly} (hg : g ≠ []) (ρ : ℕ → ℝ) (hlc : (lc g).eval ρ ≠ 0) {x : ℝ}
    (hx : (toP g ρ).eval x = 0) :
    SignType.sign ((toP f ρ).eval x) =
      SignType.sign ((toP (prem f g) ρ).eval x) * SignType.sign ((lc g).eval ρ) ^ premExp f g := by
  obtain ⟨S, hS⟩ := premAux_spec' hg ρ f.length f
  have := congrArg (Polynomial.eval x) hS
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
    hx, mul_zero, zero_add] at this
  rw [prem, premExp, ← this, sign_mul, sign_pow, mul_comm, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul]
  rcases lt_or_gt_of_ne hlc with h | h
  · rw [sign_neg h]; simp
  · rw [sign_pos h]; simp

/-! ### Formulas with sign atoms -/

/-- Quantifier-free formulas with atoms `P = 0` and `P > 0`. -/
inductive RFR
  | tt
  | ff
  | eq (P : ACF.Poly)
  | pos (P : ACF.Poly)
  | and (a b : RFR)
  | or (a b : RFR)
  | not (a : RFR)

namespace RFR

/-- The meaning of a formula. -/
def eval : RFR → (ℕ → ℝ) → Prop
  | tt, _ => True
  | ff, _ => False
  | eq P, ρ => P.eval ρ = 0
  | pos P, ρ => 0 < P.eval ρ
  | .and a b, ρ => a.eval ρ ∧ b.eval ρ
  | .or a b, ρ => a.eval ρ ∨ b.eval ρ
  | not a, ρ => ¬a.eval ρ

/-- The truth value of a closed formula. -/
def evalZ : RFR → Bool
  | tt => true
  | ff => false
  | eq P => decide (RF.val0 P = 0)
  | pos P => decide (0 < RF.val0 P)
  | .and a b => a.evalZ && b.evalZ
  | .or a b => a.evalZ || b.evalZ
  | not a => !a.evalZ

theorem evalZ_iff (φ : RFR) : φ.evalZ = true ↔ φ.eval (fun _ => 0) := by
  induction φ with
  | tt => simp [evalZ, eval]
  | ff => simp [evalZ, eval]
  | eq P => simp [evalZ, eval, RF.eval_zero (K := ℝ)]
  | pos P => simp [evalZ, eval, RF.eval_zero (K := ℝ)]
  | and a b iha ihb => simp [evalZ, eval, iha, ihb]
  | or a b iha ihb => simp [evalZ, eval, iha, ihb]
  | not a ih => rw [evalZ, eval, ← ih]; simp

end RFR

/-! ### Case splits on signs -/

/-- Whether a polynomial has no variables. -/
def closedP (c : ACF.Poly) : Bool := c.all fun m => m.2.all (· = 0)

theorem prodE_of_all {e : List ℕ} (h : e.all (· = 0) = true) (ρ : ℕ → ℝ) : prodE e ρ = 1 := by
  induction e generalizing ρ with
  | nil => rfl
  | cons k e ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [prodE, h.1, ih h.2]

theorem eval_of_closedP {c : ACF.Poly} (h : closedP c = true) (ρ : ℕ → ℝ) :
    c.eval ρ = (RF.val0 c : ℝ) := by
  rw [← RF.eval_zero]
  simp only [closedP, List.all_eq_true] at h
  simp only [ACF.Poly.eval]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm' : m.2.all (· = 0) = true := List.all_eq_true.2 (h m hm)
  rw [prodE_of_all hm', prodE_of_all hm']

/-- The sign of an integer. -/
def isgn (n : ℤ) : SignType := if 0 < n then 1 else if n < 0 then -1 else 0

theorem isgn_eq (n : ℤ) : isgn n = SignType.sign (n : ℝ) := by
  unfold isgn
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [if_neg (by omega), if_pos h, sign_neg (by exact_mod_cast h)]
  · simp
  · rw [if_pos h, sign_pos (by exact_mod_cast h)]

/-- Continue with the sign of `c`, which is normalized. -/
def withSignN (c : ACF.Poly) (k : SignType → RFR) : RFR :=
  if closedP c then k (isgn (RF.val0 c))
  else .or (.and (.eq c) (k 0)) (.or (.and (.pos c) (k 1)) (.and (.pos c.neg) (k (-1))))

/-- Continue with the sign of `c`. -/
def withSign (c : ACF.Poly) (k : SignType → RFR) : RFR := withSignN (Poly.norm c) k

theorem withSignN_iff (c : ACF.Poly) (k : SignType → RFR) (ρ : ℕ → ℝ) :
    (withSignN c k).eval ρ ↔ (k (SignType.sign (c.eval ρ))).eval ρ := by
  unfold withSignN
  split_ifs with h
  · rw [isgn_eq, eval_of_closedP h]
  · simp only [RFR.eval, ACF.Poly.eval_neg, neg_pos]
    rcases lt_trichotomy (c.eval ρ) 0 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le, sign_neg h]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le, sign_pos h]

theorem withSign_iff (c : ACF.Poly) (k : SignType → RFR) (ρ : ℕ → ℝ) :
    (withSign c k).eval ρ ↔ (k (SignType.sign (c.eval ρ))).eval ρ := by
  rw [withSign, withSignN_iff, Poly.eval_norm]

/-! ### Normalization -/

/-- A polynomial in `x_0` together with the sign of its leading coefficient, which is nonzero
unless the polynomial is empty. -/
def Nrm (ρ : ℕ → ℝ) (q : UPoly × SignType) : Prop :=
  (q.1 = [] ∧ q.2 = 0) ∨ (q.1 ≠ [] ∧ q.2 ≠ 0 ∧ SignType.sign ((lc q.1).eval ρ) = q.2)

/-- Drop vanishing leading coefficients, and continue with the result and the sign of its leading
coefficient. -/
def norm1 : ℕ → UPoly → (UPoly × SignType → RFR) → RFR
  | _, [], k => k ([], 0)
  | 0, _, k => k ([], 0)
  | n + 1, u, k => withSign (lc u) fun s => if s = 0 then norm1 n u.dropLast k else k (u, s)

theorem norm1_spec (ρ : ℕ → ℝ) (k : UPoly × SignType → RFR) (n : ℕ) (u : UPoly)
    (hn : u.length ≤ n) : ∃ q, Nrm ρ q ∧ toP q.1 ρ = toP u ρ ∧ q.1.length ≤ u.length ∧
      ((norm1 n u k).eval ρ ↔ (k q).eval ρ) := by
  induction n generalizing u with
  | zero =>
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨([], 0), Or.inl ⟨rfl, rfl⟩, rfl, le_rfl, by simp [norm1]⟩
  | succ n ih =>
    rcases u with _ | ⟨c, u⟩
    · exact ⟨([], 0), Or.inl ⟨rfl, rfl⟩, rfl, le_rfl, by simp [norm1]⟩
    · have e : norm1 (n + 1) (c :: u) k = withSign (lc (c :: u)) fun s =>
          if s = 0 then norm1 n (c :: u).dropLast k else k (c :: u, s) := rfl
      rw [e, withSign_iff]
      by_cases hs : SignType.sign ((lc (c :: u)).eval ρ) = 0
      · simp only [hs, ↓reduceIte]
        rw [sign_eq_zero_iff] at hs
        obtain ⟨q, h1, h2, h3, h4⟩ := ih (c :: u).dropLast (by simp at hn ⊢; omega)
        refine ⟨q, h1, ?_, ?_, h4⟩
        · rw [h2, toP_eq_dropLast (c :: u) ρ, hs]; simp
        · simp at h3 ⊢; omega
      · simp only [hs, ↓reduceIte]
        exact ⟨(c :: u, _), Or.inr ⟨List.cons_ne_nil _ _, hs, rfl⟩, rfl, le_rfl, Iff.rfl⟩

/-- Normalize a list of polynomials. -/
def normL : List UPoly → (List (UPoly × SignType) → RFR) → RFR
  | [], k => k []
  | u :: us, k => norm1 u.length u fun q => normL us fun qs => k (q :: qs)

theorem normL_spec (ρ : ℕ → ℝ) (us : List UPoly) (k : List (UPoly × SignType) → RFR) :
    ∃ qs : List (UPoly × SignType), (∀ q ∈ qs, Nrm ρ q) ∧
      List.Forall₂ (fun q u => toP q.1 ρ = toP u ρ ∧ q.1.length ≤ u.length) qs us ∧
      ((normL us k).eval ρ ↔ (k qs).eval ρ) := by
  induction us generalizing k with
  | nil => exact ⟨[], by simp, List.Forall₂.nil, by simp [normL]⟩
  | cons u us ih =>
    obtain ⟨q, h1, h2, h3, h4⟩ := norm1_spec ρ (fun q => normL us fun qs => k (q :: qs))
      u.length u le_rfl
    obtain ⟨qs, k1, k2, k3⟩ := ih fun qs => k (q :: qs)
    refine ⟨q :: qs, ?_, List.Forall₂.cons ⟨h2, h3⟩ k2, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, k1⟩
    · rw [normL, h4, k3]

/-! ### The Cohen–Hörmander step -/

/-- The signs of a family at `x`. -/
noncomputable def sgs (ρ : ℕ → ℝ) (F : List (UPoly × SignType)) (x : ℝ) : List SignType :=
  F.map fun q => SignType.sign ((toP q.1 ρ).eval x)

/-- The largest length in a family. -/
def maxLen (F : List (UPoly × SignType)) : ℕ := (F.map fun q => q.1.length).foldr max 0

/-- The index of a longest member. -/
def maxIdx (F : List (UPoly × SignType)) : ℕ := F.findIdx fun q => q.1.length = maxLen F

/-- The sign of `p` at a root of a member `q` of `Q'` (nonzero, with leading coefficient of sign
`q.2`), from the signs `vq` of `Q'` and `vr` of the remainders of `p` by `Q'`. -/
def pscan (p : UPoly) : List (UPoly × SignType) → List SignType → List SignType →
    Option SignType
  | q :: Q', a :: vq, b :: vr =>
    if a = 0 ∧ q.2 ≠ 0 then some (b * q.2 ^ premExp p q.1) else pscan p Q' vq vr
  | _, _, _ => none

/-- Insert `s` at index `i` of the first `m` entries of `v`. -/
def place (m i : ℕ) (vs : List SignType × SignType) : List SignType :=
  (vs.1.take m).insertIdx i vs.2

/-- The table of `F` from the table of `Q' ++ R`, where `Q'` is `F` without its member `p` at
index `i`, followed by the derivative of `p`, and `R` are the remainders of `p` by `Q'`. -/
def derive (p : UPoly × SignType) (Q' : List (UPoly × SignType)) (i : ℕ)
    (TQ : Tab (List SignType) (List SignType)) : Tab (List SignType) (List SignType) :=
  let m := Q'.length
  let T1 : Tab (List SignType) (List SignType × Option SignType) :=
    TQ.map (fun v => v.take m) fun v => (v.take m, pscan p.1 Q' (v.take m) (v.drop m))
  let T3 := T1.merge.ins (p.2 * (-1) ^ (p.1.length - 1)) p.2
  T3.map (place (m - 1) i) (place (m - 1) i)

/-- The remainders of `p` by the members of `Q'`. -/
def rems (p : UPoly) (Q' : List (UPoly × SignType)) : List UPoly :=
  Q'.map fun q => if q.2 = 0 then [] else prem p q.1

/-- The distinct members of a family that are not constant. -/
def compress (F : List (UPoly × SignType)) : List (UPoly × SignType) :=
  (F.filter fun q => 2 ≤ q.1.length).dedup

/-- The signs of a family `F` from the signs `v` of `compress F`. -/
def expand (F : List (UPoly × SignType)) (v : List SignType) : List SignType :=
  F.map fun q => if q.1.length ≤ 1 then q.2 else v.getD ((compress F).idxOf q) 0

/-- One level of the procedure: at most `c` more steps with the longest member of the family
taken out, then `g`. -/
def chAux (g : List (UPoly × SignType) → (Tab (List SignType) (List SignType) → RFR) → RFR) :
    ℕ → List (UPoly × SignType) → (Tab (List SignType) (List SignType) → RFR) → RFR
  | 0, F, k => g F k
  | c + 1, F, k =>
    if F.all (fun q => q.1.length ≤ 1) then k ⟨F.map (·.2), []⟩ else
      let i := maxIdx F
      let p := F.getD i ([], 0)
      let Q' := F.eraseIdx i ++ [(derivU p.1, p.2)]
      normL (rems p.1 Q') fun R =>
        chAux g c (compress (Q' ++ R)) fun TG =>
          k (derive p Q' i (TG.map (expand (Q' ++ R)) (expand (Q' ++ R))))

/-- The sign table of a normalized family `F` of members of length at most `L`, passed to the
continuation `k`. -/
def ch : ℕ → List (UPoly × SignType) → (Tab (List SignType) (List SignType) → RFR) → RFR
  | 0, F, k => if F.all (fun q => q.1.length ≤ 1) then k ⟨F.map (·.2), []⟩ else .ff
  | L + 1, F, k => chAux (ch L) (F.countP fun q => q.1.length = L + 1) F k

/-! ### Facts about families -/

theorem sgs_append (ρ : ℕ → ℝ) (A B : List (UPoly × SignType)) (x : ℝ) :
    sgs ρ (A ++ B) x = sgs ρ A x ++ sgs ρ B x := List.map_append

theorem length_sgs (ρ : ℕ → ℝ) (A : List (UPoly × SignType)) (x : ℝ) :
    (sgs ρ A x).length = A.length := List.length_map _

theorem le_maxLen {F : List (UPoly × SignType)} {q : UPoly × SignType} (hq : q ∈ F) :
    q.1.length ≤ maxLen F := by
  induction F with
  | nil => simp at hq
  | cons a F ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hq with rfl | hq
    · exact le_max_left _ _
    · exact (ih hq).trans (le_max_right _ _)

theorem exists_maxLen {F : List (UPoly × SignType)} (hF : F ≠ []) :
    ∃ q ∈ F, q.1.length = maxLen F := by
  induction F with
  | nil => exact absurd rfl hF
  | cons a F ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases F with _ | ⟨b, F⟩
    · exact ⟨a, List.mem_cons_self, by simp⟩
    · obtain ⟨q, hq, hq'⟩ := ih (List.cons_ne_nil _ _)
      rcases le_total a.1.length (List.foldr max 0 ((b :: F).map fun q => q.1.length)) with h | h
      · exact ⟨q, List.mem_cons_of_mem _ hq, by rw [max_eq_right h, hq']⟩
      · exact ⟨a, List.mem_cons_self, by rw [max_eq_left h]⟩

theorem maxIdx_spec {F : List (UPoly × SignType)} (hF : F ≠ []) :
    ∃ h : maxIdx F < F.length, F[maxIdx F].1.length = maxLen F := by
  obtain ⟨q, hq, hq'⟩ := exists_maxLen hF
  have hlt : maxIdx F < F.length :=
    List.findIdx_lt_length_of_exists ⟨q, hq, by simpa using hq'⟩
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at this
  exact this

/-! ### Analysis of polynomials -/

theorem eventually_sign_eq {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : f a ≠ 0) :
    ∀ᶠ x in 𝓝 a, SignType.sign (f x) = SignType.sign (f a) := by
  rcases lt_or_gt_of_ne ha with h | h
  · filter_upwards [(hf.tendsto a).eventually (gt_mem_nhds h)] with x hx
    rw [sign_neg h, sign_neg hx]
  · filter_upwards [(hf.tendsto a).eventually (lt_mem_nhds h)] with x hx
    rw [sign_pos h, sign_pos hx]

theorem sign_atTop (P : ℝ[X]) (hP : 0 < P.natDegree) :
    ∀ᶠ x in atTop, SignType.sign (P.eval x) = SignType.sign P.leadingCoeff := by
  have hd : 0 < P.degree := natDegree_pos_iff_degree_pos.1 hP
  have hne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hP)
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [(tendsto_atBot_of_leadingCoeff_nonpos hd h.le).eventually
      (eventually_lt_atBot 0)] with x hx
    rw [sign_neg h, sign_neg hx]
  · filter_upwards [(tendsto_atTop_of_leadingCoeff_nonneg hd h.le).eventually
      (eventually_gt_atTop 0)] with x hx
    rw [sign_pos h, sign_pos hx]

theorem sign_atBot (P : ℝ[X]) (hP : 0 < P.natDegree) :
    ∀ᶠ x in atBot, SignType.sign (P.eval x) =
      SignType.sign P.leadingCoeff * (-1) ^ P.natDegree := by
  set Q := P.comp (-X)
  have hdeg : Q.natDegree = P.natDegree := by
    simp [Q, natDegree_comp]
  have hlc : Q.leadingCoeff = P.leadingCoeff * (-1) ^ P.natDegree := by
    rw [leadingCoeff_comp (by simp)]
    simp
  have := sign_atTop Q (by rw [hdeg]; exact hP)
  have h2 := tendsto_neg_atBot_atTop.eventually this
  filter_upwards [h2] with x hx
  simp only [Q, eval_comp, eval_neg, eval_X, neg_neg] at hx
  rw [hx, hlc, sign_mul, sign_pow]
  congr 2
  exact sign_neg (by norm_num)

/-! ### Correctness of the step -/

theorem Nrm.toP_eq_zero {ρ : ℕ → ℝ} {q : UPoly × SignType} (h : Nrm ρ q) (h2 : q.2 = 0) :
    toP q.1 ρ = 0 := by
  rcases h with ⟨h1, -⟩ | ⟨-, h3, -⟩
  · rw [h1]; rfl
  · exact absurd h2 h3

theorem Nrm.lc_ne {ρ : ℕ → ℝ} {q : UPoly × SignType} (h : Nrm ρ q) (h2 : q.2 ≠ 0) :
    q.1 ≠ [] ∧ (lc q.1).eval ρ ≠ 0 ∧ SignType.sign ((lc q.1).eval ρ) = q.2 := by
  rcases h with ⟨-, h3⟩ | ⟨h1, -, h3⟩
  · exact absurd h3 h2
  · exact ⟨h1, fun h0 => h2 (by rw [← h3, h0, sign_zero]), h3⟩

theorem pscan_none {p : UPoly} {ρ : ℕ → ℝ} {a : ℝ} :
    ∀ (Q' : List (UPoly × SignType)) (vr : List SignType), vr.length = Q'.length →
      pscan p Q' (sgs ρ Q' a) vr = none → ∀ q ∈ Q', q.2 ≠ 0 → (toP q.1 ρ).eval a ≠ 0
  | [], _, _, _ => by simp
  | q :: Q', [], h, _ => by simp at h
  | q :: Q', b :: vr, h, hn => by
    simp only [sgs, List.map_cons, pscan] at hn
    split_ifs at hn with hc
    simp only [not_and_or, not_not] at hc
    intro q' hq' h2
    rcases List.mem_cons.1 hq' with rfl | hq'
    · rcases hc with hc | hc
      · exact fun h0 => hc (by rw [h0, sign_zero])
      · exact absurd hc h2
    · exact pscan_none Q' vr (by simpa using h) hn q' hq' h2

theorem pscan_some {p : UPoly} {ρ : ℕ → ℝ} {a : ℝ} {t : SignType} :
    ∀ {Q' R : List (UPoly × SignType)},
      List.Forall₂ (fun r q => toP r.1 ρ = toP (if q.2 = 0 then [] else prem p q.1) ρ) R Q' →
      (∀ q ∈ Q', Nrm ρ q) →
      pscan p Q' (sgs ρ Q' a) (sgs ρ R a) = some t →
      SignType.sign ((toP p ρ).eval a) = t
  | _, _, .nil, _, h => by simp [sgs, pscan] at h
  | q :: Q', r :: R, .cons hr hR, hN, h => by
    simp only [sgs, List.map_cons, pscan] at h
    split_ifs at h with hc
    · obtain ⟨h0, h2⟩ := hc
      obtain ⟨hne, hlc, hs⟩ := (hN q List.mem_cons_self).lc_ne h2
      simp only [Option.some.injEq] at h
      rw [← h, sign_at_root hne ρ hlc (sign_eq_zero_iff.1 h0), hr, if_neg h2, hs]
    · exact pscan_some hR (fun q hq => hN q (List.mem_cons_of_mem _ hq)) h

theorem sgs_eventually {ρ : ℕ → ℝ} {a : ℝ} :
    ∀ (Q' : List (UPoly × SignType)), (∀ q ∈ Q', Nrm ρ q) →
      (∀ q ∈ Q', q.2 ≠ 0 → (toP q.1 ρ).eval a ≠ 0) →
      ∀ᶠ x in 𝓝 a, sgs ρ Q' x = sgs ρ Q' a
  | [], _, _ => by simp [sgs]
  | q :: Q', hN, hz => by
    have ih := sgs_eventually Q' (fun q hq => hN q (List.mem_cons_of_mem _ hq))
      (fun q hq => hz q (List.mem_cons_of_mem _ hq))
    have hq : ∀ᶠ x in 𝓝 a, SignType.sign ((toP q.1 ρ).eval x) =
        SignType.sign ((toP q.1 ρ).eval a) := by
      by_cases h2 : q.2 = 0
      · rw [(hN q List.mem_cons_self).toP_eq_zero h2]
        exact Eventually.of_forall fun _ => by simp
      · exact eventually_sign_eq (Polynomial.continuous _) (hz q List.mem_cons_self h2)
    filter_upwards [ih, hq] with x h1 h2
    simp only [sgs, List.map_cons] at h1 ⊢
    rw [h1, h2]

theorem lc_derivU (u : UPoly) (hu : 2 ≤ u.length) (ρ : ℕ → ℝ) :
    (lc (derivU u)).eval ρ = (lc u).eval ρ * ((u.length - 1 : ℕ) : ℝ) := by
  rw [← coeff_toP_lc (derivU u), toP_derivU, length_derivU, coeff_derivative,
    show u.length - 1 - 1 + 1 = u.length - 1 by omega, coeff_toP_lc]
  congr 1
  push_cast [show 1 ≤ u.length - 1 by omega]
  ring

theorem nrm_Q' {ρ : ℕ → ℝ} {F : List (UPoly × SignType)} (hF : ∀ q ∈ F, Nrm ρ q)
    {i : ℕ} (hi : i < F.length) {p : UPoly × SignType} (hp : F[i] = p) (hp2 : 2 ≤ p.1.length) :
    ∀ q ∈ F.eraseIdx i ++ [(derivU p.1, p.2)], Nrm ρ q := by
  have hpN : Nrm ρ p := hp ▸ hF _ (List.getElem_mem hi)
  have hpne : p.1 ≠ [] := fun h => by simp [h] at hp2
  have hp20 : p.2 ≠ 0 := by
    rcases hpN with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd h hpne
    · exact h
  obtain ⟨-, -, hsp⟩ := hpN.lc_ne hp20
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact hF q (List.mem_of_mem_eraseIdx hq)
  · rw [List.mem_singleton] at hq
    subst hq
    refine Or.inr ⟨fun h => ?_, hp20, ?_⟩
    · have := length_derivU p.1
      simp only at h
      rw [h] at this
      simp at this
      omega
    · rw [lc_derivU p.1 hp2, sign_mul, hsp, sign_pos (by
        have : 1 ≤ p.1.length - 1 := by omega
        exact_mod_cast this), mul_one]

theorem derive_valid {ρ : ℕ → ℝ} {F : List (UPoly × SignType)} (hF : ∀ q ∈ F, Nrm ρ q)
    {i : ℕ} (hi : i < F.length) {p : UPoly × SignType} (hp : F[i] = p) (hp2 : 2 ≤ p.1.length)
    {R : List (UPoly × SignType)}
    (hR : List.Forall₂ (fun r q => toP r.1 ρ = toP (if q.2 = 0 then [] else prem p.1 q.1) ρ) R
      (F.eraseIdx i ++ [(derivU p.1, p.2)]))
    {TQ : Tab (List SignType) (List SignType)}
    (hT : Valid (sgs ρ ((F.eraseIdx i ++ [(derivU p.1, p.2)]) ++ R))
      (sgs ρ ((F.eraseIdx i ++ [(derivU p.1, p.2)]) ++ R)) TQ) :
    Valid (sgs ρ F) (sgs ρ F) (derive p (F.eraseIdx i ++ [(derivU p.1, p.2)]) i TQ) := by
  set Q' := F.eraseIdx i ++ [(derivU p.1, p.2)] with hQ'
  set P := toP p.1 ρ with hP
  -- facts about `p`
  have hpN : Nrm ρ p := hp ▸ hF _ (List.getElem_mem hi)
  have hpne : p.1 ≠ [] := fun h => by simp [h] at hp2
  have hp20 : p.2 ≠ 0 := by
    rcases hpN with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd h hpne
    · exact h
  obtain ⟨-, hlc, hsp⟩ := hpN.lc_ne hp20
  have hdeg : P.natDegree = p.1.length - 1 := natDegree_toP ρ hlc
  have hlead : P.leadingCoeff = (lc p.1).eval ρ := by
    rw [leadingCoeff, hdeg, coeff_toP_lc]
  have hdeg1 : 0 < P.natDegree := by omega
  -- the family `Q'` is normalized
  have hQN : ∀ q ∈ Q', Nrm ρ q := nrm_Q' hF hi hp hp2
  have hm : (sgs ρ Q' 0).length = Q'.length := length_sgs _ _ _
  have hRlen : R.length = Q'.length := hR.length_eq
  -- step 1: the signs of `Q'`, and of `p` at the roots of members of `Q'`
  have h1 := hT.map (oi' := sgs ρ Q')
    (op' := fun x => (sgs ρ Q' x, pscan p.1 Q' (sgs ρ Q' x) (sgs ρ R x)))
    (fi := fun v => v.take Q'.length)
    (fp := fun v => (v.take Q'.length, pscan p.1 Q' (v.take Q'.length) (v.drop Q'.length)))
    (fun x => by rw [sgs_append, List.take_left' (length_sgs _ _ _)])
    (fun x => by rw [sgs_append, List.take_left' (length_sgs _ _ _),
      List.drop_left' (length_sgs _ _ _)])
  -- step 2: remove the points that are roots of remainders only
  have h2 := h1.merge (sp := fun x => SignType.sign (P.eval x))
    (fun a ha => sgs_eventually Q' hQN (pscan_none Q' _ (by rw [length_sgs, hRlen]) ha))
    (fun a t ht => pscan_some hR hQN ht)
  -- step 3: insert the signs of `p`
  have hmono : ∀ (a b : ℝ) (v : List SignType), a < b → (∀ x, a < x → x < b → sgs ρ Q' x = v) →
      StrictMonoOn (fun x => P.eval x) (Set.Icc a b) ∨
        StrictAntiOn (fun x => P.eval x) (Set.Icc a b) := by
    intro a b v hab hv
    set D := derivative P
    have hlast : ∀ x, a < x → x < b → SignType.sign (D.eval x) =
        SignType.sign (D.eval ((a + b) / 2)) := by
      intro x hx1 hx2
      have e := (hv x hx1 hx2).trans (hv ((a + b) / 2) (by linarith) (by linarith)).symm
      rw [hQ', sgs_append, sgs_append] at e
      have := List.append_inj_right' e (by simp [sgs])
      simp only [sgs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
      rw [toP_derivU] at this
      exact this
    have hD : ∀ x ∈ interior (Set.Icc a b), deriv (fun x => P.eval x) x = D.eval x := by
      intro x _
      exact Polynomial.deriv P
    rcases lt_trichotomy (D.eval ((a + b) / 2)) 0 with h | h | h
    · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc a b)
        (Polynomial.continuous _).continuousOn fun x hx => ?_)
      rw [interior_Icc] at hx
      rw [hD x (by rwa [interior_Icc]), ← sign_eq_neg_one_iff, hlast x hx.1 hx.2, sign_neg h]
    · exfalso
      have hD0 : D = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (fun x hx => ?_) (Set.Ioo_infinite hab)
        have := hlast x hx.1 hx.2
        rw [h, sign_zero, sign_eq_zero_iff] at this
        exact this
      have := derivative_eq_zero.1 hD0
      omega
    · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc a b)
        (Polynomial.continuous _).continuousOn fun x hx => ?_)
      rw [interior_Icc] at hx
      rw [hD x (by rwa [interior_Icc]), ← sign_eq_one_iff, hlast x hx.1 hx.2, sign_pos h]
  have h3 := h2.ins (f := fun x => P.eval x) (Polynomial.continuous _) hmono
    (sbot := p.2 * (-1) ^ (p.1.length - 1)) (stop := p.2)
    (by rw [← hsp, ← hlead, ← hdeg]; exact sign_atBot P hdeg1)
    (by rw [← hsp, ← hlead]; exact sign_atTop P hdeg1)
  -- step 4: back to the order of `F`
  refine h3.map (fun x => ?_) (fun x => ?_) <;>
  · simp only [place]
    rw [hQ', sgs_append, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      ← length_sgs ρ (F.eraseIdx i) x, List.take_left]
    unfold sgs
    rw [← List.eraseIdx_map, List.insertIdx_eraseIdx_self (by simpa using hi.ne)]
    have : SignType.sign (P.eval x) = (F.map fun q => SignType.sign ((toP q.1 ρ).eval x))[i]'
        (by simpa using hi) := by
      simp [hp, hP]
    rw [this, List.set_getElem_self]

/-! ### Correctness of `ch` -/

theorem countP_eraseIdx {α : Type*} (l : List α) {i : ℕ} (h : i < l.length) (p : α → Bool) :
    l.countP p = (l.eraseIdx i).countP p + if p l[i] then 1 else 0 := by
  have e : (l.eraseIdx i).insertIdx i l[i] = l := by
    rw [List.insertIdx_eraseIdx_self h.ne, List.set_getElem_self]
  conv_lhs => rw [← e]
  rw [(List.perm_insertIdx _ _ (by rw [List.length_eraseIdx_of_lt h]; omega)).countP_eq,
    List.countP_cons]

theorem forall₂_mem {α β : Type*} {P : α → β → Prop} {Q : β → Prop} {Q' : α → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys) (hy : ∀ y ∈ ys, Q y)
    (hPQ : ∀ x y, P x y → Q y → Q' x) : ∀ x ∈ xs, Q' x := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hPQ _ _ hab (hy _ List.mem_cons_self)
    · exact ih (fun y hy' => hy y (List.mem_cons_of_mem _ hy')) x hx

theorem sign_const {ρ : ℕ → ℝ} {q : UPoly × SignType} (hq : Nrm ρ q) (h1 : q.1.length ≤ 1)
    (x : ℝ) : SignType.sign ((toP q.1 ρ).eval x) = q.2 := by
  rcases hq with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · rw [h2, h3]; simp [toP]
  · rw [← h4]
    obtain ⟨c, hc⟩ : ∃ c, q.1 = [c] := by
      rcases hq' : q.1 with _ | ⟨c, _ | ⟨d, u⟩⟩
      · exact absurd hq' h2
      · exact ⟨c, rfl⟩
      · rw [hq'] at h1; simp at h1
    rw [hc, ← coeff_toP_lc]
    simp [toP]

theorem mem_compress {F : List (UPoly × SignType)} {q : UPoly × SignType} :
    q ∈ compress F ↔ q ∈ F ∧ 2 ≤ q.1.length := by
  simp [compress, List.mem_dedup, List.mem_filter]

theorem expand_sgs {ρ : ℕ → ℝ} {F : List (UPoly × SignType)} (hF : ∀ q ∈ F, Nrm ρ q) (x : ℝ) :
    expand F (sgs ρ (compress F) x) = sgs ρ F x := by
  unfold expand
  conv_rhs => unfold sgs
  refine List.map_congr_left fun q hq => ?_
  split_ifs with h
  · exact (sign_const (hF q hq) h x).symm
  · have hm : q ∈ compress F := mem_compress.2 ⟨hq, by omega⟩
    have hi : (compress F).idxOf q < (compress F).length := List.idxOf_lt_length_of_mem hm
    rw [List.getD_eq_getElem _ _ (by rw [length_sgs]; exact hi)]
    simp only [sgs, List.getElem_map, List.getElem_idxOf]

theorem ch_base {ρ : ℕ → ℝ} {F : List (UPoly × SignType)} (hF : ∀ q ∈ F, Nrm ρ q)
    (h : F.all (fun q => q.1.length ≤ 1) = true) :
    Valid (sgs ρ F) (sgs ρ F) ⟨F.map (·.2), []⟩ := by
  intro x _
  unfold sgs
  refine List.map_congr_left fun q hq => ?_
  have h1 : q.1.length ≤ 1 := by simpa using List.all_eq_true.1 h q hq
  rcases hF q hq with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · rw [h2, h3]; simp [toP]
  · rw [← h4]
    obtain ⟨c, hc⟩ : ∃ c, q.1 = [c] := by
      rcases hq' : q.1 with _ | ⟨c, _ | ⟨d, u⟩⟩
      · exact absurd hq' h2
      · exact ⟨c, rfl⟩
      · rw [hq'] at h1; simp at h1
    rw [hc, ← coeff_toP_lc]
    simp [toP]

theorem chAux_spec (ρ : ℕ → ℝ)
    (g : List (UPoly × SignType) → (Tab (List SignType) (List SignType) → RFR) → RFR) (L : ℕ)
    (hg : ∀ F k, (∀ q ∈ F, Nrm ρ q) → (∀ q ∈ F, q.1.length ≤ L) →
      ∃ T, Valid (sgs ρ F) (sgs ρ F) T ∧ ((g F k).eval ρ ↔ (k T).eval ρ)) (c : ℕ) :
    ∀ (F : List (UPoly × SignType)) (k : Tab (List SignType) (List SignType) → RFR),
    (∀ q ∈ F, Nrm ρ q) → (∀ q ∈ F, q.1.length ≤ L + 1) →
    F.countP (fun q => q.1.length = L + 1) ≤ c →
    ∃ T, Valid (sgs ρ F) (sgs ρ F) T ∧ ((chAux g c F k).eval ρ ↔ (k T).eval ρ) := by
  induction c with
  | zero =>
    intro F k hF hL hc
    refine hg F k hF fun q hq => ?_
    have := List.countP_eq_zero.1 (Nat.le_zero.1 hc) q hq
    have := hL q hq
    simp only [decide_eq_true_eq] at *
    omega
  | succ c ih =>
  intro F k hF hL hc
  by_cases hall : F.all (fun q => q.1.length ≤ 1) = true
  · refine ⟨_, ch_base hF hall, ?_⟩
    simp [chAux, hall]
  have hFne : F ≠ [] := by rintro rfl; simp at hall
  obtain ⟨hi, hiM⟩ := maxIdx_spec hFne
  set i := maxIdx F with hi_def
  set M := maxLen F with hM_def
  replace hiM : F[i].1.length = M := hiM
  have hM2 : 2 ≤ M := by
    by_contra hcon
    apply hall
    rw [List.all_eq_true]
    intro q hq
    have := le_maxLen hq
    simp only [decide_eq_true_eq]
    omega
  have hML : M ≤ L + 1 := by rw [← hiM]; exact hL _ (List.getElem_mem _)
  set p := F.getD i ([], 0) with hp_def
  have hp : F[i] = p := by rw [hp_def, List.getD_eq_getElem _ _ hi]
  have hpM : p.1.length = M := by rw [← hp]; exact hiM
  have hp2 : 2 ≤ p.1.length := by omega
  set Q' := F.eraseIdx i ++ [(derivU p.1, p.2)] with hQ'
  set K : List (UPoly × SignType) → RFR := fun R =>
    chAux g c (compress (Q' ++ R)) fun TG =>
      k (derive p Q' i (TG.map (expand (Q' ++ R)) (expand (Q' ++ R)))) with hK
  have e : chAux g (c + 1) F k = normL (rems p.1 Q') K := by
    rw [chAux, if_neg hall]
  obtain ⟨R, hRN, hR2, hRe⟩ := normL_spec ρ (rems p.1 Q') K
  unfold rems at hR2
  rw [List.forall₂_map_right_iff] at hR2
  have hR : List.Forall₂ (fun r q => toP r.1 ρ = toP (if q.2 = 0 then [] else prem p.1 q.1) ρ)
      R Q' := hR2.imp fun _ _ h => h.1
  have hQN := nrm_Q' hF hi hp hp2
  have hQL : ∀ q ∈ Q', q.1.length ≤ M := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact le_maxLen (List.mem_of_mem_eraseIdx hq)
    · rw [List.mem_singleton] at hq
      subst hq
      simp only [length_derivU]
      omega
  have hRL : ∀ r ∈ R, r.1.length < M := by
    refine forall₂_mem hR2 (Q := fun q => q ∈ Q') (fun y hy => hy) ?_
    intro r q h hq
    refine lt_of_le_of_lt h.2 ?_
    split_ifs with h0
    · simp only [List.length_nil]; omega
    · have hqne : q.1 ≠ [] := by
        rcases hQN q hq with ⟨-, h'⟩ | ⟨h', -⟩
        · exact absurd h' h0
        · exact h'
      exact (length_prem_lt hqne).trans_le (hQL q hq)
  have hA : ∀ q ∈ Q' ++ R, Nrm ρ q := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hQN q hq
    · exact hRN q hq
  have hB : ∀ q ∈ Q' ++ R, q.1.length ≤ L + 1 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact (hQL q hq).trans hML
    · exact (hRL q hq).le.trans hML
  have hC : (Q' ++ R).countP (fun q => q.1.length = L + 1) ≤ c := by
    have h1 := countP_eraseIdx F hi (fun q => decide (q.1.length = L + 1))
    have h2 : R.countP (fun q => decide (q.1.length = L + 1)) = 0 :=
      List.countP_eq_zero.2 fun r hr => by have := hRL r hr; simp; omega
    rw [List.countP_append, h2, hQ', List.countP_append, List.countP_singleton]
    simp only [hiM, length_derivU, hpM] at h1 ⊢
    simp only [show ¬ (M - 1 = L + 1) by omega, decide_false]
    rcases hML.lt_or_eq with h | h
    · have h0 : F.countP (fun q => decide (q.1.length = L + 1)) = 0 :=
        List.countP_eq_zero.2 fun q hq => by have := le_maxLen hq; simp; omega
      simp only [show ¬ (M = L + 1) by omega, decide_false] at h1
      simp
      omega
    · simp only [h, decide_true, ↓reduceIte] at h1
      simp
      omega
  obtain ⟨TG, hTv, hTe⟩ := ih (compress (Q' ++ R))
    (fun TG => k (derive p Q' i (TG.map (expand (Q' ++ R)) (expand (Q' ++ R)))))
    (fun q hq => hA q (mem_compress.1 hq).1) (fun q hq => hB q (mem_compress.1 hq).1)
    (le_trans ((List.dedup_sublist _).trans List.filter_sublist).countP_le hC)
  exact ⟨_, derive_valid hF hi hp hp2 hR (hTv.map (expand_sgs hA) (expand_sgs hA)),
    by rw [e]; exact hRe.trans hTe⟩

theorem ch_spec (ρ : ℕ → ℝ) (L : ℕ) : ∀ (F : List (UPoly × SignType))
    (k : Tab (List SignType) (List SignType) → RFR), (∀ q ∈ F, Nrm ρ q) →
    (∀ q ∈ F, q.1.length ≤ L) →
    ∃ T, Valid (sgs ρ F) (sgs ρ F) T ∧ ((ch L F k).eval ρ ↔ (k T).eval ρ) := by
  induction L with
  | zero =>
    intro F k hF hL
    have hall : F.all (fun q => q.1.length ≤ 1) = true := by
      rw [List.all_eq_true]
      intro q hq
      have := hL q hq
      simp only [decide_eq_true_eq]
      omega
    exact ⟨_, ch_base hF hall, by simp [ch, hall]⟩
  | succ L ih =>
    intro F k hF hL
    exact chAux_spec ρ (ch L) L ih _ F k hF hL le_rfl

/-! ### Eliminating a quantifier -/

namespace RFR

/-- The polynomials of the atoms of a formula. -/
def atoms : RFR → List ACF.Poly
  | eq P => [P]
  | pos P => [P]
  | .and a b => atoms a ++ atoms b
  | .or a b => atoms a ++ atoms b
  | not a => atoms a
  | _ => []

/-- The truth value of a formula, given the signs of the polynomials of its atoms. -/
def sat (s : ACF.Poly → SignType) : RFR → Bool
  | tt => true
  | ff => false
  | eq P => decide (s P = 0)
  | pos P => decide (s P = 1)
  | .and a b => sat s a && sat s b
  | .or a b => sat s a || sat s b
  | not a => !sat s a

theorem sat_iff (s : ACF.Poly → SignType) (ρ : ℕ → ℝ) (φ : RFR)
    (hs : ∀ P ∈ atoms φ, s P = SignType.sign (P.eval ρ)) : sat s φ = true ↔ φ.eval ρ := by
  induction φ with
  | tt => simp [sat, eval]
  | ff => simp [sat, eval]
  | eq P =>
    simp only [sat, eval, decide_eq_true_eq, hs P (by simp [atoms]), sign_eq_zero_iff]
  | pos P =>
    simp only [sat, eval, decide_eq_true_eq, hs P (by simp [atoms]), sign_eq_one_iff]
  | and a b iha ihb =>
    simp only [atoms, List.mem_append] at hs
    simp [sat, eval, iha fun P h => hs P (Or.inl h), ihb fun P h => hs P (Or.inr h)]
  | or a b iha ihb =>
    simp only [atoms, List.mem_append] at hs
    simp [sat, eval, iha fun P h => hs P (Or.inl h), ihb fun P h => hs P (Or.inr h)]
  | not a ih =>
    rw [sat, eval, ← ih hs]
    simp

end RFR

/-- The sign of `P`, read from the signs `v` of the list `ps`. -/
def lookup (ps : List ACF.Poly) (v : List SignType) (P : ACF.Poly) : SignType :=
  v.getD (ps.idxOf P) 0

/-- `∃ x_0, φ`. -/
def exElim (φ : RFR) : RFR :=
  let ps := (φ.atoms.map Poly.norm).dedup
  normL (ps.map toU) fun F => ch (maxLen (compress F)) (compress F) fun T =>
    if (T.map (expand F) (expand F)).vals.any
      (fun v => RFR.sat (fun P => lookup ps v (Poly.norm P)) φ) then .tt
    else .ff

theorem exElim_iff (φ : RFR) (ρ : ℕ → ℝ) :
    (exElim φ).eval ρ ↔ ∃ x, φ.eval (cons x ρ) := by
  set ps := (φ.atoms.map Poly.norm).dedup with hps
  obtain ⟨F, hFN, hF2, he⟩ := normL_spec ρ (ps.map toU) fun F =>
    ch (maxLen (compress F)) (compress F) fun T =>
      if (T.map (expand F) (expand F)).vals.any (fun v => RFR.sat (fun P => lookup ps v (Poly.norm P)) φ) then .tt
      else .ff
  obtain ⟨T0, hT0, he2⟩ := ch_spec ρ (maxLen (compress F)) (compress F) (fun T =>
    if (T.map (expand F) (expand F)).vals.any (fun v => RFR.sat (fun P => lookup ps v (Poly.norm P)) φ) then .tt
    else .ff) (fun q hq => hFN q (mem_compress.1 hq).1) (fun q hq => le_maxLen hq)
  set T := T0.map (expand F) (expand F) with hTdef
  have hT : Valid (sgs ρ F) (sgs ρ F) T := hT0.map (expand_sgs hFN) (expand_sgs hFN)
  have hlook : ∀ x, ∀ P ∈ φ.atoms,
      lookup ps (sgs ρ F x) (Poly.norm P) = SignType.sign (P.eval (cons x ρ)) := by
    intro x P hP
    replace hP : Poly.norm P ∈ ps := List.mem_dedup.2 (List.mem_map_of_mem hP)
    have hlen := hF2.length_eq
    rw [List.length_map] at hlen
    have hi : ps.idxOf (Poly.norm P) < ps.length := List.idxOf_lt_length_of_mem hP
    have hiF : ps.idxOf (Poly.norm P) < F.length := by omega
    have h := (List.forall₂_iff_get.1 hF2).2 _ hiF (by simpa using hi)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_idxOf] at h
    rw [lookup, sgs, List.getD_eq_getElem _ _ (by simpa using hiF), List.getElem_map, h.1,
      eval_toP, eval_toU, Poly.eval_norm]
  change (normL (ps.map toU) _).eval ρ ↔ _
  rw [he, he2]
  have key := hT.exists_iff (fun v => RFR.sat (fun P => lookup ps v (Poly.norm P)) φ = true)
  constructor
  · intro h
    have h' : T.vals.any (fun v => RFR.sat (fun P => lookup ps v (Poly.norm P)) φ) = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      simp [hc, RFR.eval] at h
    obtain ⟨x, hx⟩ := key.2 (by simpa using h')
    exact ⟨x, (RFR.sat_iff _ _ φ (hlook x)).1 hx⟩
  · rintro ⟨x, hx⟩
    have := key.1 ⟨x, (RFR.sat_iff _ _ φ (hlook x)).2 hx⟩
    have h' : T.vals.any (fun v => RFR.sat (fun P => lookup ps v (Poly.norm P)) φ) = true := by simpa using this
    simp [h', RFR.eval]

/-! ### Deciding sentences of the language of rings -/

/-- The ring structure on `ℝ`. -/
instance realRingStructure : Language.ring.Structure ℝ :=
  (Ring.compatibleRingOfRing ℝ).toStructure

/-- Translate a formula, eliminating its quantifiers. -/
def qe : ∀ {n}, Language.ring.BoundedFormula Empty n → RFR
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => .eq ((polyOf t₁).add (polyOf t₂).neg)
  | _, .rel R _ => Empty.elim R
  | _, .imp φ ψ => .or (.not (qe φ)) (qe ψ)
  | _, .all φ => .not (exElim (.not (qe φ)))

theorem qe_iff {n : ℕ} (φ : Language.ring.BoundedFormula Empty n) (xs : Fin n → ℝ) :
    (qe φ).eval (envOf xs) ↔ φ.Realize Empty.elim xs := by
  letI := Ring.compatibleRingOfRing ℝ
  induction φ with
  | falsum => simp [qe, RFR.eval, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [qe, RFR.eval, Poly.eval_add, Poly.eval_neg, polyOf_eval, ← sub_eq_add_neg,
      sub_eq_zero]
    rfl
  | rel R _ => exact Empty.elim R
  | imp φ ψ ihφ ihψ =>
    simp only [qe, RFR.eval, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | all φ ih =>
    simp only [qe, RFR.eval, exElim_iff, BoundedFormula.realize_all, ← envOf_snoc, ih]
    push Not
    rfl

theorem realize_iff_evalZ (φ : Language.ring.Sentence) : ℝ ⊨ φ ↔ (qe φ).evalZ = true := by
  rw [RFR.evalZ_iff, ← envOf_zero]
  refine Iff.trans ?_ (qe_iff φ default).symm
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- The decision procedure for `Th(ℝ, 0, 1, +, ×, -)`. -/
def dp : DecisionProcedure Language.ring ℝ where
  run φ := some (qe φ).evalZ
  sound φ b hb := by
    cases hb
    exact realize_iff_evalZ φ

theorem dp_isComplete : dp.IsComplete := fun _ => by simp [dp]

end FODecide.RCF
