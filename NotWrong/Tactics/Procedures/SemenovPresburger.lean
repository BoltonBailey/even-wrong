module

public import NotWrong.Tactics.Procedures.SemenovSyntax

/-!
# Parametric Presburger Elimination over `ℕ`

Eliminates a single existential variable `x : ℕ` (at index `v`) from a conjunction of linear
inequalities `0 ≤ ∑ c_i X_i + param` and linear congruences `m ∣ (∑ c_i X_i + param)`, where
`param : SemTerm` is an arbitrary opaque parameter term.

Because `X_v ≥ 0` always supplies a lower bound, Cooper's theorem reduces to a single finite
disjunction `y = B_j + δ` (`0 ≤ δ < D`) with no `-∞` case.
-/

@[expose] public section

namespace FODecide.Semenov

/-- A linear expression `∑_i coeffs[i] * X_i + param`. -/
structure LinExpr where
  coeffs : List Int
  param  : SemTerm
  deriving DecidableEq, Repr

/-- A linear congruence `mod ∣ expr` (with `mod ≥ 1` in well-formed systems). -/
structure LinCong where
  mod  : Nat
  expr : LinExpr
  deriving DecidableEq, Repr

/-- A conjunction of linear inequalities `0 ≤ e` and congruences `m ∣ e`. -/
structure LinSys where
  ineqs : List LinExpr
  congs : List LinCong
  deriving DecidableEq, Repr

/-- Evaluate `∑_i cs[i] * xs(start + i)`. -/
def evalCoeffs (xs : Nat → Nat) : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, i => c * (xs i : Int) + evalCoeffs xs cs (i + 1)

def LinExpr.eval (xs : Nat → Nat) (ρ : Nat → Int) (e : LinExpr) : Int :=
  evalCoeffs xs e.coeffs 0 + e.param.eval ρ

def LinCong.eval (xs : Nat → Nat) (ρ : Nat → Int) (c : LinCong) : Prop :=
  if c.mod = 0 then c.expr.eval xs ρ = 0 else (c.mod : Int) ∣ c.expr.eval xs ρ

def LinSys.eval (xs : Nat → Nat) (ρ : Nat → Int) (s : LinSys) : Prop :=
  (∀ e ∈ s.ineqs, 0 ≤ e.eval xs ρ) ∧ (∀ c ∈ s.congs, c.eval xs ρ)

/-- Update assignment `xs` at index `v` to `x`. -/
def updNat (xs : Nat → Nat) (v x : Nat) : Nat → Nat :=
  fun i => if i = v then x else xs i

/-- Coefficient of variable `v` in a coefficient list. -/
def coeffAt : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, v + 1 => coeffAt cs v

/-- Set coefficient of variable `v` to `val` (padding with 0 if needed). -/
def setCoeff : List Int → Nat → Int → List Int
  | [], 0, val => [val]
  | [], v + 1, val => 0 :: setCoeff [] v val
  | _ :: cs, 0, val => val :: cs
  | c :: cs, v + 1, val => c :: setCoeff cs v val

/-- Zero out variable `v` in a coefficient list. -/
def zeroCoeff : List Int → Nat → List Int
  | [], _ => []
  | _ :: cs, 0 => 0 :: cs
  | c :: cs, v + 1 => c :: zeroCoeff cs v

/-- Pointwise addition of coefficient lists. -/
def addCoeffs : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

/-- Scalar multiplication of a coefficient list. -/
def smulCoeffs (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => (k * c) :: smulCoeffs k cs

def LinExpr.zero : LinExpr := ⟨[], .const 0⟩
def LinExpr.ofConst (k : Int) : LinExpr := ⟨[], .const k⟩
def LinExpr.ofParam (t : SemTerm) : LinExpr := ⟨[], t⟩
def LinExpr.ofVar (v : Nat) : LinExpr := ⟨setCoeff [] v 1, .const 0⟩
def LinExpr.add (a b : LinExpr) : LinExpr := ⟨addCoeffs a.coeffs b.coeffs, .add a.param b.param⟩
def LinExpr.smul (k : Int) (e : LinExpr) : LinExpr := ⟨smulCoeffs k e.coeffs, .smul k e.param⟩
def LinExpr.neg (e : LinExpr) : LinExpr := e.smul (-1)
def LinExpr.sub (a b : LinExpr) : LinExpr := a.add b.neg
def LinExpr.coeff (e : LinExpr) (v : Nat) : Int := coeffAt e.coeffs v
def LinExpr.clearVar (e : LinExpr) (v : Nat) : LinExpr := ⟨zeroCoeff e.coeffs v, e.param⟩

/-- Substitute `X_v := repl` (a `LinExpr`) into `e`. -/
def LinExpr.substVar (e : LinExpr) (v : Nat) (repl : LinExpr) : LinExpr :=
  let c := e.coeff v
  if c = 0 then e
  else (e.clearVar v).add (repl.smul c)

/-! ### Evaluation Lemmas for `LinExpr` -/

theorem evalCoeffs_addCoeffs (xs : Nat → Nat) :
    ∀ (as bs : List Int) (i : Nat),
      evalCoeffs xs (addCoeffs as bs) i = evalCoeffs xs as i + evalCoeffs xs bs i
  | [], bs, i => by simp [addCoeffs, evalCoeffs]
  | a :: as, [], i => by simp [addCoeffs, evalCoeffs]
  | a :: as, b :: bs, i => by
      simp only [addCoeffs, evalCoeffs, evalCoeffs_addCoeffs xs as bs (i + 1)]
      have : (a + b) * (xs i : Int) = a * (xs i : Int) + b * (xs i : Int) := Int.add_mul _ _ _
      omega

theorem evalCoeffs_smulCoeffs (xs : Nat → Nat) (k : Int) :
    ∀ (cs : List Int) (i : Nat),
      evalCoeffs xs (smulCoeffs k cs) i = k * evalCoeffs xs cs i
  | [], i => by simp [smulCoeffs, evalCoeffs]
  | c :: cs, i => by
      simp only [smulCoeffs, evalCoeffs, evalCoeffs_smulCoeffs xs k cs (i + 1)]
      rw [Int.mul_add, Int.mul_assoc]

theorem evalCoeffs_split (xs : Nat → Nat) :
    ∀ (cs : List Int) (start v : Nat),
      evalCoeffs xs cs start =
        coeffAt cs v * (xs (start + v) : Int) + evalCoeffs xs (zeroCoeff cs v) start
  | [], _, _ => by simp [evalCoeffs, coeffAt, zeroCoeff]
  | c :: cs, start, 0 => by simp [evalCoeffs, coeffAt, zeroCoeff]
  | c :: cs, start, v + 1 => by
      simp only [evalCoeffs, coeffAt, zeroCoeff]
      have ih := evalCoeffs_split xs cs (start + 1) v
      rw [show start + 1 + v = start + (v + 1) by omega] at ih
      omega

theorem evalCoeffs_zeroCoeff_upd (xs : Nat → Nat) (x : Nat) :
    ∀ (cs : List Int) (start v : Nat),
      evalCoeffs (updNat xs (start + v) x) (zeroCoeff cs v) start =
        evalCoeffs xs (zeroCoeff cs v) start
  | [], _, _ => rfl
  | _ :: cs, start, 0 => by
      simp only [zeroCoeff, evalCoeffs, Int.zero_mul, Int.zero_add]
      have h : ∀ (ds : List Int) (s : Nat), start < s →
          evalCoeffs (updNat xs (start + 0) x) ds s = evalCoeffs xs ds s := by
        intro ds
        induction ds with
        | nil => intro _ _; rfl
        | cons d ds ih =>
            intro s hs
            simp only [evalCoeffs, updNat]
            have hne : s ≠ start + 0 := by omega
            simp only [hne, ↓reduceIte, ih (s + 1) (by omega)]
      exact h cs (start + 1) (by omega)
  | c :: cs, start, v + 1 => by
      simp only [zeroCoeff, evalCoeffs]
      have hne : start ≠ start + (v + 1) := by omega
      have h1 : updNat xs (start + (v + 1)) x start = xs start := by
        simp [updNat]
      rw [h1]
      have ih := evalCoeffs_zeroCoeff_upd xs x cs (start + 1) v
      rw [show start + 1 + v = start + (v + 1) by omega] at ih
      rw [ih]

theorem evalCoeffs_setCoeff_nil (xs : Nat → Nat) (val : Int) :
    ∀ (start v : Nat), evalCoeffs xs (setCoeff [] v val) start = val * (xs (start + v) : Int)
  | start, 0 => by simp [setCoeff, evalCoeffs]
  | start, v + 1 => by
      simp only [setCoeff, evalCoeffs, Int.zero_mul, Int.zero_add]
      rw [evalCoeffs_setCoeff_nil xs val (start + 1) v]
      rw [show start + 1 + v = start + (v + 1) by omega]

theorem LinExpr.eval_add (xs : Nat → Nat) (ρ : Nat → Int) (a b : LinExpr) :
    (a.add b).eval xs ρ = a.eval xs ρ + b.eval xs ρ := by
  simp only [LinExpr.eval, LinExpr.add, SemTerm.eval, evalCoeffs_addCoeffs]
  omega

theorem LinExpr.eval_smul (xs : Nat → Nat) (ρ : Nat → Int) (k : Int) (e : LinExpr) :
    (e.smul k).eval xs ρ = k * e.eval xs ρ := by
  simp only [LinExpr.eval, LinExpr.smul, SemTerm.eval, evalCoeffs_smulCoeffs, Int.mul_add]

theorem LinExpr.eval_neg (xs : Nat → Nat) (ρ : Nat → Int) (e : LinExpr) :
    e.neg.eval xs ρ = -e.eval xs ρ := by
  simp [LinExpr.neg, LinExpr.eval_smul]

theorem LinExpr.eval_sub (xs : Nat → Nat) (ρ : Nat → Int) (a b : LinExpr) :
    (a.sub b).eval xs ρ = a.eval xs ρ - b.eval xs ρ := by
  simp [LinExpr.sub, LinExpr.eval_add, LinExpr.eval_neg]; omega

theorem LinExpr.eval_ofConst (xs : Nat → Nat) (ρ : Nat → Int) (k : Int) :
    (LinExpr.ofConst k).eval xs ρ = k := by
  simp [LinExpr.ofConst, LinExpr.eval, evalCoeffs, SemTerm.eval]

theorem LinExpr.eval_ofParam (xs : Nat → Nat) (ρ : Nat → Int) (t : SemTerm) :
    (LinExpr.ofParam t).eval xs ρ = t.eval ρ := by
  simp [LinExpr.ofParam, LinExpr.eval, evalCoeffs]

theorem LinExpr.eval_ofVar (xs : Nat → Nat) (ρ : Nat → Int) (v : Nat) :
    (LinExpr.ofVar v).eval xs ρ = (xs v : Int) := by
  simp [LinExpr.ofVar, LinExpr.eval, evalCoeffs_setCoeff_nil, SemTerm.eval]

theorem LinExpr.eval_split (xs : Nat → Nat) (ρ : Nat → Int) (e : LinExpr) (v : Nat) :
    e.eval xs ρ = e.coeff v * (xs v : Int) + (e.clearVar v).eval xs ρ := by
  simp only [LinExpr.eval, LinExpr.coeff, LinExpr.clearVar]
  have h := evalCoeffs_split xs e.coeffs 0 v
  simp only [Nat.zero_add] at h
  omega

theorem LinExpr.eval_clearVar_upd (xs : Nat → Nat) (ρ : Nat → Int) (e : LinExpr) (v x : Nat) :
    (e.clearVar v).eval (updNat xs v x) ρ = (e.clearVar v).eval xs ρ := by
  simp only [LinExpr.eval, LinExpr.clearVar]
  have h := evalCoeffs_zeroCoeff_upd xs x e.coeffs 0 v
  simp only [Nat.zero_add] at h
  rw [h]

theorem LinExpr.eval_substVar (xs : Nat → Nat) (ρ : Nat → Int) (e repl : LinExpr) (v : Nat)
    (h : (xs v : Int) = repl.eval xs ρ) :
    (e.substVar v repl).eval xs ρ = e.eval xs ρ := by
  unfold LinExpr.substVar
  dsimp only
  split
  · rfl
  · rw [LinExpr.eval_add, LinExpr.eval_smul, ← h]
    have hs := e.eval_split xs ρ v
    omega

theorem LinExpr.coeff_clearVar (e : LinExpr) (v : Nat) : (e.clearVar v).coeff v = 0 := by
  simp only [LinExpr.clearVar, LinExpr.coeff]
  suffices ∀ (cs : List Int) (k : Nat), coeffAt (zeroCoeff cs k) k = 0 from this e.coeffs v
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

theorem LinExpr.coeff_add (a b : LinExpr) (v : Nat) :
    (a.add b).coeff v = a.coeff v + b.coeff v := by
  simp only [LinExpr.add, LinExpr.coeff]
  suffices ∀ (as bs : List Int) (k : Nat), coeffAt (addCoeffs as bs) k = coeffAt as k + coeffAt bs k
    from this a.coeffs b.coeffs v
  intro as
  induction as with
  | nil => intro bs k; simp [addCoeffs, coeffAt]
  | cons a as ih =>
      intro bs k
      cases bs with
      | nil => simp [addCoeffs, coeffAt]
      | cons b bs =>
          cases k with
          | zero => simp [addCoeffs, coeffAt]
          | succ k' => exact ih bs k'

theorem LinExpr.coeff_smul (k : Int) (e : LinExpr) (v : Nat) :
    (e.smul k).coeff v = k * e.coeff v := by
  simp only [LinExpr.smul, LinExpr.coeff]
  suffices ∀ (cs : List Int) (j : Nat), coeffAt (smulCoeffs k cs) j = k * coeffAt cs j
    from this e.coeffs v
  intro cs
  induction cs with
  | nil => intro j; simp [smulCoeffs, coeffAt]
  | cons c cs ih =>
      intro j
      cases j with
      | zero => simp [smulCoeffs, coeffAt]
      | succ j' => exact ih j'

theorem LinExpr.coeff_substVar_self (e repl : LinExpr) (v : Nat) (hr : repl.coeff v = 0) :
    (e.substVar v repl).coeff v = 0 := by
  unfold LinExpr.substVar
  dsimp only
  split
  · assumption
  · rw [LinExpr.coeff_add, LinExpr.coeff_clearVar, LinExpr.coeff_smul, hr]; omega

/-! ### Cooper's Algorithm for `∃ x : ℕ` at Variable `v` -/

/-- Least common multiple of a list of positive natural numbers (ignoring 0s, ≥ 1). -/
def lcmList : List Nat → Nat
  | [] => 1
  | n :: ns => if n = 0 then lcmList ns else natLcm n (lcmList ns)

theorem lcmList_pos : ∀ ns : List Nat, 1 ≤ lcmList ns
  | [] => Nat.le_refl 1
  | n :: ns => by
      unfold lcmList
      split
      · exact lcmList_pos ns
      · rename_i hne
        rw [natLcm_eq]
        have h1 : 0 < n := Nat.pos_of_ne_zero hne
        have h2 : 0 < lcmList ns := lcmList_pos ns
        exact Nat.lcm_pos h1 h2

theorem dvd_lcmList : ∀ (ns : List Nat) (n : Nat), n ∈ ns → n ≠ 0 → n ∣ lcmList ns
  | [], _, h, _ => absurd h (List.not_mem_nil)
  | m :: ms, n, h, hne => by
      unfold lcmList
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · simp only [hne, ↓reduceIte, natLcm_eq]
        exact Nat.dvd_lcm_left n (lcmList ms)
      · split
        · exact dvd_lcmList ms n hmem hne
        · rw [natLcm_eq]
          exact Nat.dvd_trans (dvd_lcmList ms n hmem hne) (Nat.dvd_lcm_right m (lcmList ms))

/-- Simplify a `LinSys` by constant-folding variable-free inequalities and congruences.
Returns `none` if a trivially false constraint is found, or `some s'` with trivially true
constraints dropped. -/
def LinSys.simplify? (s : LinSys) : Option LinSys :=
  let rec simpIneqs : List LinExpr → Option (List LinExpr)
    | [] => some []
    | e :: es =>
        if e.coeffs.all (· == 0) then
          match e.param.evalConst? with
          | some k => if 0 ≤ k then simpIneqs es else none
          | none => (simpIneqs es).map (e :: ·)
        else if e.coeffs.all (· ≤ 0) then
          match e.param.evalConst? with
          | some k => if k < 0 then none else (simpIneqs es).map (e :: ·)
          | none => (simpIneqs es).map (e :: ·)
        else (simpIneqs es).map (e :: ·)
  let rec simpCongs : List LinCong → Option (List LinCong)
    | [] => some []
    | c :: cs =>
        if c.expr.coeffs.all (· == 0) then
          match c.expr.param.evalConst? with
          | some k =>
              let ok := if c.mod = 0 then k = 0 else k % (c.mod : Int) = 0
              if ok then simpCongs cs else none
          | none => (simpCongs cs).map (c :: ·)
        else (simpCongs cs).map (c :: ·)
  match simpIneqs s.ineqs, simpCongs s.congs with
  | some is', some cs' => some ⟨is'.eraseDups, cs'.eraseDups⟩
  | _, _ => none

theorem evalCoeffs_all_zero (xs : Nat → Nat) :
    ∀ (cs : List Int) (start : Nat), cs.all (· == 0) = true → evalCoeffs xs cs start = 0
  | [], _, _ => rfl
  | c :: cs, start, h => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      rw [evalCoeffs, h.1, Int.zero_mul, Int.zero_add]
      exact evalCoeffs_all_zero xs cs (start + 1) h.2

theorem evalCoeffs_all_nonpos (xs : Nat → Nat) :
    ∀ (cs : List Int) (start : Nat), cs.all (· ≤ 0) = true → evalCoeffs xs cs start ≤ 0
  | [], _, _ => Int.le_refl 0
  | c :: cs, start, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : c * (xs start : Int) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ -c) (Int.natCast_nonneg (xs start))
        rw [Int.neg_mul] at this; omega
      have h2 := evalCoeffs_all_nonpos xs cs (start + 1) h.2
      simp only [evalCoeffs]; omega

theorem LinSys.simplify?_subset (s s' : LinSys) (h : s.simplify? = some s') :
    (∀ e ∈ s'.ineqs, e ∈ s.ineqs) ∧ (∀ c ∈ s'.congs, c ∈ s.congs) := by
  unfold LinSys.simplify? at h
  have hI : ∀ (es es' : List LinExpr), LinSys.simplify?.simpIneqs es = some es' → ∀ e ∈ es', e ∈ es := by
    intro es
    induction es with
    | nil => intro es' h1; cases h1; intro _ h2; exact h2
    | cons e es ih =>
        intro es' h1
        unfold LinSys.simplify?.simpIneqs at h1
        split at h1
        · cases h2 : e.param.evalConst? with
          | some k =>
              rw [h2] at h1
              by_cases h0 : 0 ≤ k
              · simp only [h0, ↓reduceIte] at h1
                intro x hx; exact List.mem_cons_of_mem _ (ih es' h1 x hx)
              · simp only [h0, ↓reduceIte] at h1; cases h1
          | none =>
              rw [h2] at h1
              cases h3 : LinSys.simplify?.simpIneqs es with
              | none => rw [h3] at h1; cases h1
              | some rs =>
                  rw [h3] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
                  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih rs h3 x hx')
        · split at h1
          · cases h2 : e.param.evalConst? with
            | some k =>
                rw [h2] at h1
                by_cases h0 : k < 0
                · simp only [h0, ↓reduceIte] at h1; cases h1
                · simp only [h0, ↓reduceIte] at h1
                  cases h3 : LinSys.simplify?.simpIneqs es with
                  | none => rw [h3] at h1; cases h1
                  | some rs =>
                      rw [h3] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
                      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                      · exact List.mem_cons_self ..
                      · exact List.mem_cons_of_mem _ (ih rs h3 x hx')
            | none =>
                rw [h2] at h1
                cases h3 : LinSys.simplify?.simpIneqs es with
                | none => rw [h3] at h1; cases h1
                | some rs =>
                    rw [h3] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
                    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                    · exact List.mem_cons_self ..
                    · exact List.mem_cons_of_mem _ (ih rs h3 x hx')
          · cases h3 : LinSys.simplify?.simpIneqs es with
            | none => rw [h3] at h1; cases h1
            | some rs =>
                rw [h3] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
                intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (ih rs h3 x hx')
  have hC : ∀ (cs cs' : List LinCong), LinSys.simplify?.simpCongs cs = some cs' → ∀ c ∈ cs', c ∈ cs := by
    intro cs
    induction cs with
    | nil => intro cs' h1; cases h1; intro _ h2; exact h2
    | cons c cs ih =>
        intro cs' h1
        unfold LinSys.simplify?.simpCongs at h1
        split at h1
        · cases h2 : c.expr.param.evalConst? with
          | some k =>
              rw [h2] at h1
              dsimp only at h1
              by_cases h0 : (if c.mod = 0 then k = 0 else k % (c.mod : Int) = 0)
              · simp only [h0, ↓reduceIte] at h1
                intro x hx; exact List.mem_cons_of_mem _ (ih cs' h1 x hx)
              · simp only [h0, ↓reduceIte] at h1; cases h1
          | none =>
              rw [h2] at h1
              cases h3 : LinSys.simplify?.simpCongs cs with
              | none => rw [h3] at h1; cases h1
              | some rs =>
                  rw [h3] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
                  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih rs h3 x hx')
        · cases h3 : LinSys.simplify?.simpCongs cs with
          | none => rw [h3] at h1; cases h1
          | some rs =>
              rw [h3] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
              intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih rs h3 x hx')
  cases hi : LinSys.simplify?.simpIneqs s.ineqs <;> rw [hi] at h
  · cases h
  · cases hc : LinSys.simplify?.simpCongs s.congs <;> rw [hc] at h
    · cases h
    · cases h
      exact ⟨fun e he => hI _ _ hi e (List.mem_eraseDups.mp he),
             fun c hc' => hC _ _ hc c (List.mem_eraseDups.mp hc')⟩

theorem LinSys.simplify?_iff (s : LinSys) (xs : Nat → Nat) (ρ : Nat → Int) :
    match s.simplify? with
    | none => ¬ s.eval xs ρ
    | some s' => s'.eval xs ρ ↔ s.eval xs ρ := by
  unfold LinSys.simplify?
  have hI : ∀ es : List LinExpr,
      match LinSys.simplify?.simpIneqs es with
      | none => ¬ (∀ e ∈ es, 0 ≤ e.eval xs ρ)
      | some es' => (∀ e ∈ es', 0 ≤ e.eval xs ρ) ↔ (∀ e ∈ es, 0 ≤ e.eval xs ρ) := by
    intro es
    induction es with
    | nil => simp [LinSys.simplify?.simpIneqs]
    | cons e es ih =>
        unfold LinSys.simplify?.simpIneqs
        by_cases hz : e.coeffs.all (· == 0) = true
        · simp only [hz, ↓reduceIte]
          cases hk : e.param.evalConst? with
          | some k =>
              have hev : e.eval xs ρ = k := by
                simp only [LinExpr.eval, evalCoeffs_all_zero xs e.coeffs 0 hz, Int.zero_add]
                exact SemTerm.evalConst?_spec ρ e.param k hk
              by_cases h0 : 0 ≤ k
              · simp only [h0, ↓reduceIte]
                cases hrec : LinSys.simplify?.simpIneqs es <;> rw [hrec] at ih
                · intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                · simp only [List.mem_cons, forall_eq_or_imp, ih, hev, h0, true_and]
              · simp only [h0, ↓reduceIte]
                intro hall; exact h0 (hev ▸ hall e (List.mem_cons_self ..))
          | none =>
              cases hrec : LinSys.simplify?.simpIneqs es <;> rw [hrec] at ih
              · simp only [Option.map_none]
                intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
              · simp only [Option.map_some, List.mem_cons, forall_eq_or_imp, ih]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          by_cases hnp : e.coeffs.all (· ≤ 0) = true
          · simp only [hnp, ↓reduceIte]
            cases hk : e.param.evalConst? with
            | some k =>
                by_cases h0 : k < 0
                · simp only [h0, ↓reduceIte]
                  intro hall
                  have h1 := hall e (List.mem_cons_self ..)
                  have h2 := evalCoeffs_all_nonpos xs e.coeffs 0 hnp
                  have h3 := SemTerm.evalConst?_spec ρ e.param k hk
                  simp only [LinExpr.eval] at h1; omega
                · simp only [h0, ↓reduceIte]
                  cases hrec : LinSys.simplify?.simpIneqs es <;> rw [hrec] at ih
                  · simp only [Option.map_none]
                    intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                  · simp only [Option.map_some, List.mem_cons, forall_eq_or_imp, ih]
            | none =>
                cases hrec : LinSys.simplify?.simpIneqs es <;> rw [hrec] at ih
                · simp only [Option.map_none]
                  intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                · simp only [Option.map_some, List.mem_cons, forall_eq_or_imp, ih]
          · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
            cases hrec : LinSys.simplify?.simpIneqs es <;> rw [hrec] at ih
            · simp only [Option.map_none]
              intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
            · simp only [Option.map_some, List.mem_cons, forall_eq_or_imp, ih]
  have hC : ∀ cs : List LinCong,
      match LinSys.simplify?.simpCongs cs with
      | none => ¬ (∀ c ∈ cs, c.eval xs ρ)
      | some cs' => (∀ c ∈ cs', c.eval xs ρ) ↔ (∀ c ∈ cs, c.eval xs ρ) := by
    intro cs
    induction cs with
    | nil => simp [LinSys.simplify?.simpCongs]
    | cons c cs ih =>
        unfold LinSys.simplify?.simpCongs
        by_cases hz : c.expr.coeffs.all (· == 0) = true
        · simp only [hz, ↓reduceIte]
          cases hk : c.expr.param.evalConst? with
          | some k =>
              have hev : c.expr.eval xs ρ = k := by
                simp only [LinExpr.eval, evalCoeffs_all_zero xs c.expr.coeffs 0 hz, Int.zero_add]
                exact SemTerm.evalConst?_spec ρ c.expr.param k hk
              have hok : (if c.mod = 0 then k = 0 else k % (c.mod : Int) = 0) ↔ c.eval xs ρ := by
                unfold LinCong.eval; rw [hev]
                by_cases hm0 : c.mod = 0
                · simp [hm0]
                · simp [hm0, Int.dvd_iff_emod_eq_zero]
              by_cases h0 : (if c.mod = 0 then k = 0 else k % (c.mod : Int) = 0)
              · simp only [h0, ↓reduceIte]
                cases hrec : LinSys.simplify?.simpCongs cs <;> rw [hrec] at ih
                · intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                · simp only [List.mem_cons, forall_eq_or_imp, ih, hok.mp h0, true_and]
              · simp only [h0, ↓reduceIte]
                intro hall; exact h0 (hok.mpr (hall c (List.mem_cons_self ..)))
          | none =>
              cases hrec : LinSys.simplify?.simpCongs cs <;> rw [hrec] at ih
              · simp only [Option.map_none]
                intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
              · simp only [Option.map_some, List.mem_cons, forall_eq_or_imp, ih]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          cases hrec : LinSys.simplify?.simpCongs cs <;> rw [hrec] at ih
          · simp only [Option.map_none]
            intro hall; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          · simp only [Option.map_some, List.mem_cons, forall_eq_or_imp, ih]
  have hI' := hI s.ineqs
  have hC' := hC s.congs
  cases hi : LinSys.simplify?.simpIneqs s.ineqs <;> rw [hi] at hI'
  · intro hs; exact hI' hs.1
  · cases hc : LinSys.simplify?.simpCongs s.congs <;> rw [hc] at hC'
    · intro hs; exact hC' hs.2
    · unfold LinSys.eval
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨hI'.mp (fun e he => h1 e (List.mem_eraseDups.mpr he)),
               hC'.mp (fun c hc' => h2 c (List.mem_eraseDups.mpr hc'))⟩
      · intro ⟨h1, h2⟩
        exact ⟨fun e he => hI'.mpr h1 e (List.mem_eraseDups.mp he),
               fun c hc' => hC'.mpr h2 c (List.mem_eraseDups.mp hc')⟩

/-- Eliminate variable `v : Nat` (ranging over `ℕ`) from a `LinSys`, returning a disjunction
of `LinSys` in which variable `v` has coefficient 0 everywhere. -/
def elimLinVarCore (v : Nat) (s : LinSys) : List LinSys :=
  -- Step 1: Normalize all `mod = 0` congruences to two inequalities `0 ≤ e ∧ 0 ≤ -e`.
  let zeroIneqs := s.congs.filterMap fun c => if c.mod = 0 then some c.expr else none
  let ineqs0 := LinExpr.ofVar v :: (s.ineqs ++ zeroIneqs ++ zeroIneqs.map LinExpr.neg)
  let congs0 := s.congs.filter fun c => c.mod ≠ 0
  -- Step 2: Compute `L = lcm` of all nonzero `|coeff v|` across `ineqs0` and `congs0`.
  let coeffNats := (ineqs0.map fun e => (e.coeff v).natAbs) ++
                   (congs0.map fun c => (c.expr.coeff v).natAbs)
  let L := lcmList coeffNats
  -- Step 3: Scale each inequality and congruence to have `v`-coefficient in `{0, +L, -L}`.
  -- Separate into:
  --   lower bounds `B` meaning `y ≥ B` (from `a * x + R ≥ 0` with `a > 0`, scaled: `y + (L/a)*R ≥ 0`, so `B = -(L/a)*R`)
  --   upper bounds `U` meaning `y ≤ U` (from `a * x + R ≥ 0` with `a < 0`, scaled: `-y + (L/|a|)*R ≥ 0`, so `U = (L/|a|)*R`)
  --   free inequalities `F` (from `a = 0`: `R ≥ 0`)
  let lowers := ineqs0.filterMap fun e =>
    let a := e.coeff v
    if 0 < a then
      let scale : Int := (L / a.natAbs : Nat)
      some ((e.clearVar v).smul (-scale))
    else none
  let uppers := ineqs0.filterMap fun e =>
    let a := e.coeff v
    if a < 0 then
      let scale : Int := (L / a.natAbs : Nat)
      some ((e.clearVar v).smul scale)
    else none
  let freeIneqs := ineqs0.filter fun e => e.coeff v = 0
  -- Congruences on `y = L * x`:
  --   `L ∣ y` (always!)
  --   For each `m ∣ (a * x + R)` with `a ≠ 0`:
  --     let `scale = L / |a|`; multiply by `scale` (and negate if `a < 0`):
  --     `(scale * m) ∣ (y + sign(a) * scale * R)`.
  let yCongs : List (Nat × LinExpr) :=
    (L, LinExpr.zero) :: congs0.filterMap fun c =>
      let a := c.expr.coeff v
      if a = 0 then none
      else
        let scale := L / a.natAbs
        let sgn : Int := if 0 < a then (scale : Int) else -(scale : Int)
        some (scale * c.mod, (c.expr.clearVar v).smul sgn)
  let freeCongs := congs0.filter fun c => c.expr.coeff v = 0
  -- Step 4: Period `D = lcm` of all moduli in `yCongs`.
  let D := lcmList (yCongs.map Prod.fst)
  -- Step 5: For each lower bound `B ∈ lowers` and `δ ∈ [0, D - 1]`, substitute `y := B + δ`.
  lowers.flatMap fun B =>
    (List.range D).map fun δ =>
      let yExpr := B.add (LinExpr.ofConst (δ : Int))
      let newIneqs :=
        freeIneqs ++
        (lowers.map fun B' => yExpr.sub B') ++
        (uppers.map fun U => U.sub yExpr)
      let newCongs :=
        freeCongs ++
        (yCongs.map fun (m, S) => ⟨m, yExpr.add S⟩)
      ⟨newIneqs, newCongs⟩

/-- Every `LinExpr` in every output `LinSys` of `elimLinVarCore v s` has `v`-coefficient 0. -/
theorem elimLinVarCore_coeff_zero (v : Nat) (s : LinSys) :
    ∀ s' ∈ elimLinVarCore v s,
      (∀ e ∈ s'.ineqs, e.coeff v = 0) ∧ (∀ c ∈ s'.congs, c.expr.coeff v = 0) := by
  intro s' hs'
  unfold elimLinVarCore at hs'
  dsimp only at hs'
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs'
  rcases hs' with ⟨B, hB, δ, _, rfl⟩
  have hB0 : B.coeff v = 0 := by
    simp only [List.mem_filterMap] at hB
    rcases hB with ⟨e, _, he⟩
    split at he
    · cases he; rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar]; simp
    · cases he
  have hy0 : (B.add (LinExpr.ofConst (δ : Int))).coeff v = 0 := by
    rw [LinExpr.coeff_add, hB0]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
  constructor
  · intro e he
    simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at he
    rcases he with (⟨_, h0⟩ | ⟨B', hB', rfl⟩) | ⟨U, hU, rfl⟩
    · exact h0
    · rw [LinExpr.sub, LinExpr.coeff_add, hy0, LinExpr.neg, LinExpr.coeff_smul]
      simp only [List.mem_filterMap] at hB'
      rcases hB' with ⟨e0, _, he0⟩
      split at he0
      · cases he0; rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar]; simp
      · cases he0
    · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.neg, LinExpr.coeff_smul, hy0]
      simp only [List.mem_filterMap] at hU
      rcases hU with ⟨e0, _, he0⟩
      split at he0
      · cases he0; rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar]; simp
      · cases he0
  · intro c hc
    simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hc
    rcases hc with ⟨_, h0⟩ | ⟨⟨m, S⟩, hS, rfl⟩
    · exact h0
    · dsimp only
      rw [LinExpr.coeff_add, hy0, Int.zero_add]
      simp only [List.mem_cons, List.mem_filterMap] at hS
      rcases hS with h0 | ⟨c0, _, hc0⟩
      · cases h0; simp [LinExpr.zero, LinExpr.coeff, coeffAt]
      · split at hc0
        · cases hc0
        · cases hc0; rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar]; simp

private theorem int_mul_nonneg_cancel {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  by_cases h : 0 ≤ b
  · exact h
  · have hneg : 0 < a * (-b) := Int.mul_pos ha (by omega)
    rw [Int.mul_neg] at hneg
    omega

private theorem int_mul_eq_cancel {a b c : Int} (ha : 0 < a) (h : a * b = a * c) : b = c :=
  Int.eq_of_mul_eq_mul_left (by omega) h

/-- Soundness and completeness of `elimLinVarCore`:
`(∃ x : Nat, s.eval (updNat xs v x) ρ) ↔ (∃ s' ∈ elimLinVarCore v s, s'.eval xs ρ)`. -/
theorem elimLinVarCore_iff (v : Nat) (s : LinSys) (xs : Nat → Nat) (ρ : Nat → Int) :
    (∃ x : Nat, s.eval (updNat xs v x) ρ) ↔ (∃ s' ∈ elimLinVarCore v s, s'.eval xs ρ) := by
  unfold elimLinVarCore
  dsimp only
  let zeroIneqs := s.congs.filterMap fun c => if c.mod = 0 then some c.expr else none
  let ineqs0 := LinExpr.ofVar v :: (s.ineqs ++ zeroIneqs ++ zeroIneqs.map LinExpr.neg)
  let congs0 := s.congs.filter fun c => c.mod ≠ 0
  let coeffNats := (ineqs0.map fun e => (e.coeff v).natAbs) ++
                   (congs0.map fun c => (c.expr.coeff v).natAbs)
  let L := lcmList coeffNats
  let lowers := ineqs0.filterMap fun e =>
    let a := e.coeff v
    if 0 < a then some ((e.clearVar v).smul (-(L / a.natAbs : Nat))) else none
  let uppers := ineqs0.filterMap fun e =>
    let a := e.coeff v
    if a < 0 then some ((e.clearVar v).smul (L / a.natAbs : Nat)) else none
  let freeIneqs := ineqs0.filter fun e => e.coeff v = 0
  let yCongs : List (Nat × LinExpr) :=
    (L, LinExpr.zero) :: congs0.filterMap fun c =>
      let a := c.expr.coeff v
      if a = 0 then none
      else
        let scale := L / a.natAbs
        let sgn : Int := if 0 < a then (scale : Int) else -(scale : Int)
        some (scale * c.mod, (c.expr.clearVar v).smul sgn)
  let freeCongs := congs0.filter fun c => c.expr.coeff v = 0
  let D := lcmList (yCongs.map Prod.fst)
  have hLpos : 1 ≤ L := lcmList_pos coeffNats
  have hDpos : 1 ≤ D := lcmList_pos (yCongs.map Prod.fst)
  have hdiv_ineq : ∀ e ∈ ineqs0, e.coeff v ≠ 0 → (e.coeff v).natAbs ∣ L := by
    intro e he hne
    apply dvd_lcmList coeffNats
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    · exact Int.natAbs_ne_zero.mpr hne
  have hdiv_cong : ∀ c ∈ congs0, c.expr.coeff v ≠ 0 → (c.expr.coeff v).natAbs ∣ L := by
    intro c hc hne
    apply dvd_lcmList coeffNats
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · exact Int.natAbs_ne_zero.mpr hne
  have hsys_equiv : ∀ x : Nat,
      s.eval (updNat xs v x) ρ ↔
        (∀ e ∈ ineqs0, 0 ≤ e.eval (updNat xs v x) ρ) ∧
        (∀ c ∈ congs0, (c.mod : Int) ∣ c.expr.eval (updNat xs v x) ρ) := by
    intro x
    constructor
    · intro ⟨hi, hc⟩
      constructor
      · intro e he
        simp only [ineqs0, List.mem_cons, List.mem_append, List.mem_map] at he
        rcases he with rfl | ((he | he) | ⟨e0, he0, rfl⟩)
        · rw [LinExpr.eval_ofVar]; simp [updNat]
        · exact hi e he
        · simp only [zeroIneqs, List.mem_filterMap] at he
          rcases he with ⟨c, hcmem, hce⟩
          split at hce
          · rename_i hm0
            cases hce
            have hceval := hc c hcmem
            simp only [LinCong.eval, hm0, ↓reduceIte] at hceval
            omega
          · cases hce
        · simp only [zeroIneqs, List.mem_filterMap] at he0
          rcases he0 with ⟨c, hcmem, hce⟩
          split at hce
          · rename_i hm0
            cases hce
            have hceval := hc c hcmem
            simp only [LinCong.eval, hm0, ↓reduceIte] at hceval
            rw [LinExpr.eval_neg]; omega
          · cases hce
      · intro c hcmem
        simp only [congs0, List.mem_filter, ne_eq, decide_eq_true_eq] at hcmem
        have hceval := hc c hcmem.1
        simp only [LinCong.eval, hcmem.2, ↓reduceIte] at hceval
        exact hceval
    · intro ⟨hi, hc⟩
      constructor
      · intro e he
        exact hi e (by simp [ineqs0, he])
      · intro c hcmem
        unfold LinCong.eval
        by_cases hm0 : c.mod = 0
        · simp only [hm0, ↓reduceIte]
          have hmemz : c.expr ∈ zeroIneqs :=
            List.mem_filterMap.mpr ⟨c, hcmem, by simp [hm0]⟩
          have h1 : 0 ≤ c.expr.eval (updNat xs v x) ρ := hi _ (by simp [ineqs0, hmemz])
          have h2 : 0 ≤ c.expr.neg.eval (updNat xs v x) ρ :=
            hi _ (by simp [ineqs0, List.mem_map.mpr ⟨c.expr, hmemz, rfl⟩])
          rw [LinExpr.eval_neg] at h2; omega
        · simp only [hm0, ↓reduceIte]
          exact hc c (List.mem_filter.mpr ⟨hcmem, by simp [hm0]⟩)
  have hy_equiv : ∀ y : Int,
      ((∀ e ∈ freeIneqs, 0 ≤ e.eval xs ρ) ∧
       (∀ B ∈ lowers, B.eval xs ρ ≤ y) ∧
       (∀ U ∈ uppers, y ≤ U.eval xs ρ) ∧
       (∀ c ∈ freeCongs, c.eval xs ρ) ∧
       (∀ p ∈ yCongs, (p.1 : Int) ∣ (y + p.2.eval xs ρ))) ↔
      ∃ x : Nat, y = (L : Int) * (x : Int) ∧ s.eval (updNat xs v x) ρ := by
    intro y
    constructor
    · intro ⟨hfreeI, hlow, hup, hfreeC, hyC⟩
      have hLdvd : (L : Int) ∣ y := by
        have h := hyC (L, LinExpr.zero) (List.mem_cons_self ..)
        simpa [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval] using h
      have hy0 : 0 ≤ y := by
        have hcoeff1 : (LinExpr.ofVar v).coeff v = 1 := by
          simp only [LinExpr.ofVar, LinExpr.coeff]
          suffices ∀ k, coeffAt (setCoeff [] k 1) k = 1 from this v
          intro k; induction k with | zero => rfl | succ k ih => exact ih
        have hB0 : ((LinExpr.ofVar v).clearVar v).smul (-(L / ((LinExpr.ofVar v).coeff v).natAbs : Nat)) ∈ lowers :=
          List.mem_filterMap.mpr ⟨LinExpr.ofVar v, List.mem_cons_self .., by simp [hcoeff1]⟩
        have hle := hlow _ hB0
        have hzero : ((LinExpr.ofVar v).clearVar v).eval xs ρ = 0 := by
          have hs := (LinExpr.ofVar v).eval_split xs ρ v
          rw [LinExpr.eval_ofVar, hcoeff1, Int.one_mul] at hs
          omega
        rw [LinExpr.eval_smul, hzero, Int.mul_zero] at hle
        exact hle
      rcases hLdvd with ⟨k, hk⟩
      have hLgt : (0 : Int) < (L : Int) := by omega
      have hk0 : 0 ≤ k := int_mul_nonneg_cancel hLgt (by rw [← hk]; exact hy0)
      have hy_eq : y = (L : Int) * (k.toNat : Int) := by
        rw [hk, Int.toNat_of_nonneg hk0]
      refine ⟨k.toNat, hy_eq, (hsys_equiv k.toNat).mpr ⟨?_, ?_⟩⟩
      · intro e he
        rw [e.eval_split (updNat xs v k.toNat) ρ v, e.eval_clearVar_upd]
        simp only [updNat, ↓reduceIte]
        by_cases ha0 : e.coeff v = 0
        · rw [ha0, Int.zero_mul, Int.zero_add]
          have hmem : e ∈ freeIneqs := List.mem_filter.mpr ⟨he, by simp [ha0]⟩
          have hf := hfreeI e hmem
          rw [e.eval_split xs ρ v, ha0, Int.zero_mul, Int.zero_add] at hf
          exact hf
        · have hdvd := hdiv_ineq e he ha0
          let sc := L / (e.coeff v).natAbs
          have hscale_pos : 0 < sc :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha0))
          have hscale_mul : sc * (e.coeff v).natAbs = L :=
            Nat.div_mul_cancel hdvd
          have hscale_int : (sc : Int) * ((e.coeff v).natAbs : Int) = (L : Int) := by
            rw [← Int.natCast_mul, hscale_mul]
          by_cases hapos : 0 < e.coeff v
          · have hBmem : ((e.clearVar v).smul (-(sc : Int))) ∈ lowers :=
              List.mem_filterMap.mpr ⟨e, he, by simp [hapos, sc]⟩
            have hle := hlow _ hBmem
            rw [LinExpr.eval_smul, Int.neg_mul] at hle
            have haeq : ((e.coeff v).natAbs : Int) = e.coeff v := by omega
            have hmul : (sc : Int) * (e.coeff v * (k.toNat : Int)) = (L : Int) * (k.toNat : Int) := by
              rw [← Int.mul_assoc, ← haeq, hscale_int]
            have hcomb : 0 ≤ (sc : Int) * (e.coeff v * (k.toNat : Int) + (e.clearVar v).eval xs ρ) := by
              rw [Int.mul_add, hmul]; omega
            exact int_mul_nonneg_cancel (by omega) hcomb
          · have haneg : e.coeff v < 0 := by omega
            have hUmem : ((e.clearVar v).smul (sc : Int)) ∈ uppers :=
              List.mem_filterMap.mpr ⟨e, he, by simp [haneg, sc]⟩
            have hle := hup _ hUmem
            rw [LinExpr.eval_smul] at hle
            have haeq : ((e.coeff v).natAbs : Int) = -e.coeff v := by omega
            have hmul : (sc : Int) * (e.coeff v * (k.toNat : Int)) = -((L : Int) * (k.toNat : Int)) := by
              have h1 : (sc : Int) * (-e.coeff v) = (L : Int) := by
                rw [← haeq]; exact hscale_int
              rw [Int.mul_neg] at h1
              rw [← Int.mul_assoc, show (sc : Int) * e.coeff v = -(L : Int) by omega, Int.neg_mul]
            have hcomb : 0 ≤ (sc : Int) * (e.coeff v * (k.toNat : Int) + (e.clearVar v).eval xs ρ) := by
              rw [Int.mul_add, hmul]; omega
            exact int_mul_nonneg_cancel (by omega) hcomb
      · intro c hcmem
        rw [c.expr.eval_split (updNat xs v k.toNat) ρ v, c.expr.eval_clearVar_upd]
        simp only [updNat, ↓reduceIte]
        have hmodne : c.mod ≠ 0 := by
          simp only [congs0, List.mem_filter, ne_eq, decide_eq_true_eq] at hcmem
          exact hcmem.2
        by_cases ha0 : c.expr.coeff v = 0
        · rw [ha0, Int.zero_mul, Int.zero_add]
          have hf := hfreeC c (List.mem_filter.mpr ⟨hcmem, by simp [ha0]⟩)
          simp only [LinCong.eval, hmodne, ↓reduceIte] at hf
          rw [c.expr.eval_split xs ρ v, ha0, Int.zero_mul, Int.zero_add] at hf
          exact hf
        · have hdvd := hdiv_cong c hcmem ha0
          let scale := L / (c.expr.coeff v).natAbs
          have hscale_pos : 0 < scale :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha0))
          have hscale_mul : scale * (c.expr.coeff v).natAbs = L := Nat.div_mul_cancel hdvd
          have hscale_int : (scale : Int) * ((c.expr.coeff v).natAbs : Int) = (L : Int) := by
            rw [← Int.natCast_mul, hscale_mul]
          let sgn : Int := if 0 < c.expr.coeff v then (scale : Int) else -(scale : Int)
          have hpmem : (scale * c.mod, (c.expr.clearVar v).smul sgn) ∈ yCongs :=
            List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨c, hcmem, by simp [ha0, scale, sgn]⟩)
          have hyc := hyC _ hpmem
          dsimp only at hyc
          rw [LinExpr.eval_smul] at hyc
          have hsgn_mul : sgn * c.expr.coeff v = (L : Int) := by
            by_cases hp : 0 < c.expr.coeff v
            · simp only [sgn, hp, ↓reduceIte]
              have : ((c.expr.coeff v).natAbs : Int) = c.expr.coeff v := by omega
              rw [← this]; exact hscale_int
            · simp only [sgn, hp, ↓reduceIte]
              have : ((c.expr.coeff v).natAbs : Int) = -c.expr.coeff v := by omega
              rw [Int.neg_mul, ← Int.mul_neg, ← this]; exact hscale_int
          have hsum : y + sgn * (c.expr.clearVar v).eval xs ρ =
              sgn * (c.expr.coeff v * (k.toNat : Int) + (c.expr.clearVar v).eval xs ρ) := by
            rw [Int.mul_add, ← Int.mul_assoc, hsgn_mul, hy_eq]
          rw [hsum] at hyc
          rcases hyc with ⟨q, hq⟩
          rw [Int.natCast_mul, Int.mul_assoc] at hq
          by_cases hp : 0 < c.expr.coeff v
          · simp only [sgn, hp, ↓reduceIte] at hq
            exact ⟨q, int_mul_eq_cancel (by omega) hq⟩
          · simp only [sgn, hp, ↓reduceIte, Int.neg_mul] at hq
            have hq2 : (scale : Int) * (c.expr.coeff v * (k.toNat : Int) + (c.expr.clearVar v).eval xs ρ) =
                (scale : Int) * ((c.mod : Int) * (-q)) := by
              rw [Int.mul_neg, Int.mul_neg]; omega
            exact ⟨-q, int_mul_eq_cancel (by omega) hq2⟩
    · rintro ⟨x, rfl, hs⟩
      have ⟨hi, hc⟩ := (hsys_equiv x).mp hs
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        simp only [freeIneqs, List.mem_filter, decide_eq_true_eq] at he
        have h := hi e he.1
        rw [e.eval_split (updNat xs v x) ρ v, e.eval_clearVar_upd, he.2, Int.zero_mul, Int.zero_add] at h
        rw [e.eval_split xs ρ v, he.2, Int.zero_mul, Int.zero_add]
        exact h
      · intro B hB
        simp only [lowers, List.mem_filterMap] at hB
        rcases hB with ⟨e, he, hBe⟩
        split at hBe
        · rename_i hapos
          cases hBe
          have h := hi e he
          rw [e.eval_split (updNat xs v x) ρ v, e.eval_clearVar_upd] at h
          simp only [updNat, ↓reduceIte] at h
          have hdvd := hdiv_ineq e he (by omega)
          let sc := L / (e.coeff v).natAbs
          have hscale_mul : sc * (e.coeff v).natAbs = L := Nat.div_mul_cancel hdvd
          have hscale_int : (sc : Int) * ((e.coeff v).natAbs : Int) = (L : Int) := by
            rw [← Int.natCast_mul, hscale_mul]
          have haeq : ((e.coeff v).natAbs : Int) = e.coeff v := by omega
          have hmul : (sc : Int) * (e.coeff v * (x : Int)) = (L : Int) * (x : Int) := by
            rw [← Int.mul_assoc, ← haeq, hscale_int]
          have hnn : 0 ≤ (sc : Int) * (e.coeff v * (x : Int) + (e.clearVar v).eval xs ρ) :=
            Int.mul_nonneg (Int.natCast_nonneg sc) h
          rw [Int.mul_add, hmul] at hnn
          dsimp only [sc] at hnn
          rw [LinExpr.eval_smul, Int.neg_mul]
          omega
        · cases hBe
      · intro U hU
        simp only [uppers, List.mem_filterMap] at hU
        rcases hU with ⟨e, he, hUe⟩
        split at hUe
        · rename_i haneg
          cases hUe
          have h := hi e he
          rw [e.eval_split (updNat xs v x) ρ v, e.eval_clearVar_upd] at h
          simp only [updNat, ↓reduceIte] at h
          have hdvd := hdiv_ineq e he (by omega)
          let sc := L / (e.coeff v).natAbs
          have hscale_mul : sc * (e.coeff v).natAbs = L := Nat.div_mul_cancel hdvd
          have hscale_int : (sc : Int) * ((e.coeff v).natAbs : Int) = (L : Int) := by
            rw [← Int.natCast_mul, hscale_mul]
          have haeq : ((e.coeff v).natAbs : Int) = -e.coeff v := by omega
          have hmul : (sc : Int) * (e.coeff v * (x : Int)) = -((L : Int) * (x : Int)) := by
            have h1 : (sc : Int) * (-e.coeff v) = (L : Int) := by
              rw [← haeq]; exact hscale_int
            rw [Int.mul_neg] at h1
            rw [← Int.mul_assoc, show (sc : Int) * e.coeff v = -(L : Int) by omega, Int.neg_mul]
          have hnn : 0 ≤ (sc : Int) * (e.coeff v * (x : Int) + (e.clearVar v).eval xs ρ) :=
            Int.mul_nonneg (Int.natCast_nonneg sc) h
          rw [Int.mul_add, hmul] at hnn
          dsimp only [sc] at hnn
          rw [LinExpr.eval_smul]
          omega
        · cases hUe
      · intro c hcmem
        simp only [freeCongs, List.mem_filter, decide_eq_true_eq] at hcmem
        have hmodne : c.mod ≠ 0 := by
          simp only [congs0, List.mem_filter, ne_eq, decide_eq_true_eq] at hcmem
          exact hcmem.1.2
        have h := hc c hcmem.1
        rw [c.expr.eval_split (updNat xs v x) ρ v, c.expr.eval_clearVar_upd, hcmem.2, Int.zero_mul, Int.zero_add] at h
        simp only [LinCong.eval, hmodne, ↓reduceIte]
        rw [c.expr.eval_split xs ρ v, hcmem.2, Int.zero_mul, Int.zero_add]
        exact h
      · intro p hp
        simp only [yCongs, List.mem_cons, List.mem_filterMap] at hp
        rcases hp with rfl | ⟨c, hcmem, hcp⟩
        · simp [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval]
        · split at hcp
          · cases hcp
          · rename_i hane
            cases hcp
            dsimp only
            have h := hc c hcmem
            rw [c.expr.eval_split (updNat xs v x) ρ v, c.expr.eval_clearVar_upd] at h
            simp only [updNat, ↓reduceIte] at h
            have hdvd := hdiv_cong c hcmem hane
            let scale := L / (c.expr.coeff v).natAbs
            have hscale_mul : scale * (c.expr.coeff v).natAbs = L := Nat.div_mul_cancel hdvd
            have hscale_int : (scale : Int) * ((c.expr.coeff v).natAbs : Int) = (L : Int) := by
              rw [← Int.natCast_mul, hscale_mul]
            let sgn : Int := if 0 < c.expr.coeff v then (scale : Int) else -(scale : Int)
            have hsgn_mul : sgn * c.expr.coeff v = (L : Int) := by
              by_cases hp : 0 < c.expr.coeff v
              · simp only [sgn, hp, ↓reduceIte]
                have : ((c.expr.coeff v).natAbs : Int) = c.expr.coeff v := by omega
                rw [← this]; exact hscale_int
              · simp only [sgn, hp, ↓reduceIte]
                have : ((c.expr.coeff v).natAbs : Int) = -c.expr.coeff v := by omega
                rw [Int.neg_mul, ← Int.mul_neg, ← this]; exact hscale_int
            rw [LinExpr.eval_smul]
            have hsum : (L : Int) * (x : Int) + sgn * (c.expr.clearVar v).eval xs ρ =
                sgn * (c.expr.coeff v * (x : Int) + (c.expr.clearVar v).eval xs ρ) := by
              rw [Int.mul_add, ← Int.mul_assoc, hsgn_mul]
            rw [hsum]
            rcases h with ⟨q, hq⟩
            rw [hq, Int.natCast_mul]
            by_cases hp : 0 < c.expr.coeff v
            · simp only [sgn, hp, ↓reduceIte]
              exact ⟨q, (Int.mul_assoc _ _ _).symm⟩
            · simp only [sgn, hp, ↓reduceIte]
              refine ⟨-q, ?_⟩
              rw [Int.mul_neg, Int.neg_mul, Int.mul_assoc]
  have hmem_m : ∀ m S, (m, S) ∈ yCongs → m ≠ 0 := by
    intro m S hS
    simp only [yCongs, List.mem_cons, List.mem_filterMap] at hS
    rcases hS with h0 | ⟨c0, hc0mem, hc0⟩
    · cases h0; omega
    · split at hc0
      · cases hc0
      · rename_i hane
        cases hc0
        have hc0ne : c0.mod ≠ 0 := by
          simp only [congs0, List.mem_filter, ne_eq, decide_eq_true_eq] at hc0mem
          exact hc0mem.2
        have hdvd := hdiv_cong c0 hc0mem hane
        have hsp : 0 < L / (c0.expr.coeff v).natAbs :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hane))
        exact Nat.mul_ne_zero (by omega) hc0ne
  change (∃ x : Nat, s.eval (updNat xs v x) ρ) ↔
    ∃ s' ∈ lowers.flatMap (fun B => (List.range D).map (fun δ =>
      let yExpr := B.add (LinExpr.ofConst (δ : Int))
      LinSys.mk (freeIneqs ++ lowers.map (fun B' => yExpr.sub B') ++ uppers.map (fun U => U.sub yExpr))
                (freeCongs ++ yCongs.map (fun p => LinCong.mk p.1 (yExpr.add p.2))))),
      s'.eval xs ρ
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hs⟩
    have hy := (hy_equiv ((L : Int) * (x : Int))).mpr ⟨x, rfl, hs⟩
    rcases hy with ⟨hfreeI, hlow, hup, hfreeC, hyC⟩
    have hlow_ne : lowers ≠ [] := by
      have hcoeff1 : (LinExpr.ofVar v).coeff v = 1 := by
        simp only [LinExpr.ofVar, LinExpr.coeff]
        suffices ∀ k, coeffAt (setCoeff [] k 1) k = 1 from this v
        intro k; induction k with | zero => rfl | succ k ih => exact ih
      have hmem : ((LinExpr.ofVar v).clearVar v).smul (-(L / ((LinExpr.ofVar v).coeff v).natAbs : Nat)) ∈ lowers :=
        List.mem_filterMap.mpr ⟨LinExpr.ofVar v, List.mem_cons_self .., by simp [hcoeff1]⟩
      intro hnil; rw [hnil] at hmem; cases hmem
    have hex_max : ∀ (ls : List LinExpr), ls ≠ [] → ∃ Bmax ∈ ls, ∀ B' ∈ ls, B'.eval xs ρ ≤ Bmax.eval xs ρ := by
      intro ls
      induction ls with
      | nil => intro h; exact absurd rfl h
      | cons B Bs ih =>
          intro _
          cases Bs with
          | nil => exact ⟨B, List.mem_cons_self .., fun B' h => by simp at h; subst h; exact Int.le_refl _⟩
          | cons B2 Bs' =>
              rcases ih (by simp) with ⟨Bm, hBm, hmax⟩
              by_cases hle : Bm.eval xs ρ ≤ B.eval xs ρ
              · refine ⟨B, List.mem_cons_self .., fun B' h => ?_⟩
                rcases List.mem_cons.mp h with rfl | hrest
                · exact Int.le_refl _
                · exact Int.le_trans (hmax B' hrest) hle
              · refine ⟨Bm, List.mem_cons_of_mem _ hBm, fun B' h => ?_⟩
                rcases List.mem_cons.mp h with rfl | hrest
                · omega
                · exact hmax B' hrest
    rcases hex_max lowers hlow_ne with ⟨Bmax, hBmax, hmax⟩
    let y : Int := (L : Int) * (x : Int)
    have hyge : Bmax.eval xs ρ ≤ y := hlow Bmax hBmax
    let diff : Int := y - Bmax.eval xs ρ
    have hdiff0 : 0 ≤ diff := by omega
    let δ : Nat := (diff % (D : Int)).toNat
    have hδlt : δ < D := by
      have h1 : 0 ≤ diff % (D : Int) := Int.emod_nonneg diff (by omega)
      have h2 : diff % (D : Int) < (D : Int) := Int.emod_lt_of_pos diff (by omega)
      omega
    have hδeq : (δ : Int) = diff % (D : Int) := by
      have h1 : 0 ≤ diff % (D : Int) := Int.emod_nonneg diff (by omega)
      omega
    let y' : Int := Bmax.eval xs ρ + (δ : Int)
    have hy'le : y' ≤ y := by
      have hq : 0 ≤ diff / (D : Int) := Int.ediv_nonneg hdiff0 (by omega)
      have hmul0 : 0 ≤ (D : Int) * (diff / (D : Int)) := Int.mul_nonneg (by omega) hq
      have hdiv := Int.emod_add_mul_ediv diff (D : Int)
      omega
    have hy'mod : (D : Int) ∣ (y - y') := by
      refine ⟨diff / (D : Int), ?_⟩
      have hdiv := Int.emod_add_mul_ediv diff (D : Int)
      omega
    refine ⟨_, ⟨Bmax, hBmax, δ, hδlt, rfl⟩, ?_, ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_map] at he
      rcases he with (hf | ⟨B', hB', rfl⟩) | ⟨U, hU, rfl⟩
      · exact hfreeI e hf
      · rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_ofConst]
        have := hmax B' hB'
        omega
      · rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_ofConst]
        have := hup U hU
        omega
    · intro c hc
      simp only [List.mem_append, List.mem_map] at hc
      rcases hc with hf | ⟨⟨m, S⟩, hS, rfl⟩
      · exact hfreeC c hf
      · dsimp only [LinCong.eval]
        have hmne : m ≠ 0 := hmem_m m S hS
        simp only [hmne, ↓reduceIte]
        rw [LinExpr.eval_add, LinExpr.eval_add, LinExpr.eval_ofConst]
        have hmD : (m : Int) ∣ (D : Int) :=
          Int.ofNat_dvd.mpr (dvd_lcmList (yCongs.map Prod.fst) m
            (List.mem_map.mpr ⟨(m, S), hS, rfl⟩) hmne)
        have hmy : (m : Int) ∣ (y + S.eval xs ρ) := hyC (m, S) hS
        have hmdiff : (m : Int) ∣ (y - y') := Int.dvd_trans hmD hy'mod
        have heq : Bmax.eval xs ρ + (δ : Int) + S.eval xs ρ = (y + S.eval xs ρ) - (y - y') := by omega
        rw [heq]
        exact Int.dvd_sub hmy hmdiff
  · rintro ⟨_, ⟨B, hB, δ, _, rfl⟩, ⟨hi, hc⟩⟩
    let y : Int := B.eval xs ρ + (δ : Int)
    have ⟨x, _, hs⟩ := (hy_equiv y).mp ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨x, hs⟩
    · intro e he; exact hi e (by simp [he])
    · intro B' hB'
      have h := hi _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨B', hB', rfl⟩)))
      rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_ofConst] at h
      omega
    · intro U hU
      have h := hi _ (List.mem_append_right _ (List.mem_map.mpr ⟨U, hU, rfl⟩))
      rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_ofConst] at h
      omega
    · intro c hcmem; exact hc c (by simp [hcmem])
    · intro ⟨m, S⟩ hS
      have h := hc ⟨m, (B.add (LinExpr.ofConst (δ : Int))).add S⟩
        (List.mem_append_right _ (List.mem_map.mpr ⟨(m, S), hS, rfl⟩))
      have hmne : m ≠ 0 := hmem_m m S hS
      simp only [LinCong.eval, hmne, ↓reduceIte] at h
      rw [LinExpr.eval_add, LinExpr.eval_add, LinExpr.eval_ofConst] at h
      exact h

/-- Fast `elimLinVar`: simplifies first, skips `v` if unused, and prunes trivially false outputs. -/
def elimLinVar (v : Nat) (s : LinSys) : List LinSys :=
  match s.simplify? with
  | none => []
  | some s0 =>
      if s0.ineqs.all (fun e => e.coeff v == 0) && s0.congs.all (fun c => c.expr.coeff v == 0) then
        [s0]
      else
        (elimLinVarCore v s0).filterMap LinSys.simplify?

theorem elimLinVar_coeff_zero (v : Nat) (s : LinSys) :
    ∀ s' ∈ elimLinVar v s,
      (∀ e ∈ s'.ineqs, e.coeff v = 0) ∧ (∀ c ∈ s'.congs, c.expr.coeff v = 0) := by
  intro s' hs'
  unfold elimLinVar at hs'
  cases hsimp : s.simplify? with
  | none => rw [hsimp] at hs'; cases hs'
  | some s0 =>
      rw [hsimp] at hs'
      by_cases hall : (s0.ineqs.all (fun e => e.coeff v == 0) && s0.congs.all (fun c => c.expr.coeff v == 0)) = true
      · simp only [hall, ↓reduceIte, List.mem_singleton] at hs'
        subst hs'
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hall
        exact hall
      · simp only [hall, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hs'
        rcases hs' with ⟨s1, hs1, hsimp1⟩
        have hsub := LinSys.simplify?_subset s1 s' hsimp1
        have hcz := elimLinVarCore_coeff_zero v s0 s1 hs1
        exact ⟨fun e he => hcz.1 e (hsub.1 e he), fun c hc => hcz.2 c (hsub.2 c hc)⟩

theorem elimLinVar_iff (v : Nat) (s : LinSys) (xs : Nat → Nat) (ρ : Nat → Int) :
    (∃ x : Nat, s.eval (updNat xs v x) ρ) ↔ (∃ s' ∈ elimLinVar v s, s'.eval xs ρ) := by
  unfold elimLinVar
  cases hsimp : s.simplify? with
  | none =>
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      rintro ⟨x, hx⟩
      have h := LinSys.simplify?_iff s (updNat xs v x) ρ
      rw [hsimp] at h
      exact h hx
  | some s0 =>
      have hequiv : ∀ x : Nat, s.eval (updNat xs v x) ρ ↔ s0.eval (updNat xs v x) ρ := by
        intro x
        have h := LinSys.simplify?_iff s (updNat xs v x) ρ
        rw [hsimp] at h
        exact h.symm
      by_cases hall : (s0.ineqs.all (fun e => e.coeff v == 0) && s0.congs.all (fun c => c.expr.coeff v == 0)) = true
      · simp only [hall, ↓reduceIte, List.mem_singleton, exists_eq_left]
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hall
        have hindep : ∀ x : Nat, s0.eval (updNat xs v x) ρ ↔ s0.eval xs ρ := by
          intro x
          have he : ∀ e : LinExpr, e.coeff v = 0 → e.eval (updNat xs v x) ρ = e.eval xs ρ := by
            intro e he0
            rw [e.eval_split (updNat xs v x) ρ v, e.eval_split xs ρ v, he0, Int.zero_mul, Int.zero_add,
                Int.zero_mul, Int.zero_add]
            exact e.eval_clearVar_upd xs ρ v x
          unfold LinSys.eval
          constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
          · intro e hme; rw [← he e (hall.1 e hme)]; exact h1 e hme
          · intro c hmc; have := h2 c hmc; simp only [LinCong.eval, he c.expr (hall.2 c hmc)] at this ⊢; exact this
          · intro e hme; rw [he e (hall.1 e hme)]; exact h1 e hme
          · intro c hmc; have := h2 c hmc; simp only [LinCong.eval, he c.expr (hall.2 c hmc)] at this ⊢; exact this
        exact ⟨fun ⟨x, hx⟩ => (hindep x).mp ((hequiv x).mp hx),
               fun h => ⟨0, (hequiv 0).mpr ((hindep 0).mpr h)⟩⟩
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        have hcore := elimLinVarCore_iff v s0 xs ρ
        constructor
        · rintro ⟨x, hx⟩
          rcases hcore.mp ⟨x, (hequiv x).mp hx⟩ with ⟨s1, hs1, hs1ev⟩
          have hs := LinSys.simplify?_iff s1 xs ρ
          cases h1 : s1.simplify? with
          | none => rw [h1] at hs; exact absurd hs1ev hs
          | some s' =>
              rw [h1] at hs
              exact ⟨s', List.mem_filterMap.mpr ⟨s1, hs1, h1⟩, hs.mpr hs1ev⟩
        · rintro ⟨s', hs', hs'ev⟩
          rcases List.mem_filterMap.mp hs' with ⟨s1, hs1, h1⟩
          have hs := LinSys.simplify?_iff s1 xs ρ
          rw [h1] at hs
          rcases hcore.mpr ⟨s1, hs1, hs.mp hs'ev⟩ with ⟨x, hx⟩
          exact ⟨x, (hequiv x).mpr hx⟩

end FODecide.Semenov
