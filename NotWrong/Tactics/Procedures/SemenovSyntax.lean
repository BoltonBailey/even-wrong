module

/-!
# Semenov Arithmetic: Syntax, Semantics, and Elementary Lemmas

Defines the extended quantifier-elimination language `L_CP = (0, 1, +, -, <, ≡_m, ÷_d, 2^·, λ)`
for `Th(ℕ, 0, 1, +, 2^x)` together with its `ℤ`-valued semantics (variables ranging over `ℕ`),
shifting/substitution operations, and elementary arithmetic lemmas for `Nat.log2`, `Int.ediv`,
and ultimate periodicity of `2 ^ n % m`.
-/

@[expose] public section

namespace FODecide.Semenov

/-- Terms of the extended Semenov language `L_CP`, evaluated in `ℤ` with variables in `ℕ`. -/
inductive SemTerm where
  | var (v : Nat)
  | const (c : Int)
  | add (a b : SemTerm)
  | smul (c : Int) (t : SemTerm)
  | div (d : Nat) (t : SemTerm)
  | exp (t : SemTerm)
  | lam (t : SemTerm)
  deriving DecidableEq, Repr

/-- Formulas of `L_CP`. Existential quantifiers range over `ℕ` (de Bruijn index 0). -/
inductive SemForm where
  | tt
  | ff
  | le0 (t : SemTerm)
  | dvd (m : Nat) (t : SemTerm)
  | not (φ : SemForm)
  | and (φ ψ : SemForm)
  | or (φ ψ : SemForm)
  | ex (φ : SemForm)
  deriving DecidableEq, Repr

/-- Structurally recursive `log2` (avoids `WellFounded.fix` in `decide +kernel`). -/
def natLog2 (n : Nat) : Nat := go n n
where
  go : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, k => if k < 2 then 0 else 1 + go fuel (k / 2)

theorem natLog2_go_eq : ∀ fuel k : Nat, k ≤ fuel → natLog2.go fuel k = Nat.log2 k
  | 0, k, h => by
      have hk : k = 0 := by omega
      subst hk; rfl
  | fuel + 1, k, h => by
      unfold natLog2.go
      rw [Nat.log2_def]
      by_cases hlt : k < 2
      · have hge : ¬ (2 ≤ k) := by omega
        simp only [hlt, hge, ↓reduceIte]
      · have hge : 2 ≤ k := by omega
        simp only [hlt, hge, ↓reduceIte]
        rw [natLog2_go_eq fuel (k / 2) (by omega), Nat.add_comm]

@[simp] theorem natLog2_eq (n : Nat) : natLog2 n = Nat.log2 n :=
  natLog2_go_eq n n (Nat.le_refl n)

/-- Structurally recursive `gcd` (avoids `WellFounded.fix` in `decide +kernel`). -/
def natGcd (a b : Nat) : Nat := go (b + 1) a b
where
  go : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b = 0 then a else go fuel b (a % b)

theorem natGcd_go_eq : ∀ fuel a b : Nat, b < fuel → natGcd.go fuel a b = Nat.gcd a b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, a, b, h => by
      unfold natGcd.go
      by_cases hb : b = 0
      · subst hb; simp
      · simp only [hb, ↓reduceIte]
        have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
        rw [natGcd_go_eq fuel b (a % b) (by omega), Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

theorem natGcd_eq (a b : Nat) : natGcd a b = Nat.gcd a b :=
  natGcd_go_eq (b + 1) a b (Nat.lt_succ_self b)

/-- Structurally recursive `lcm` (avoids `WellFounded.fix` in `decide +kernel`). -/
def natLcm (a b : Nat) : Nat := a * b / natGcd a b

theorem natLcm_eq (a b : Nat) : natLcm a b = Nat.lcm a b := by
  simp [natLcm, natGcd_eq, Nat.lcm]

/-- Evaluate a `SemTerm` under a variable assignment `ρ : Nat → Int`. -/
def SemTerm.eval (ρ : Nat → Int) : SemTerm → Int
  | .var v => ρ v
  | .const c => c
  | .add a b => a.eval ρ + b.eval ρ
  | .smul c t => c * t.eval ρ
  | .div d t => if d = 0 then 0 else t.eval ρ / (d : Int)
  | .exp t =>
      let v := t.eval ρ
      if 0 ≤ v then (2 ^ v.toNat : Int) else 0
  | .lam t =>
      let v := t.eval ρ
      if 1 ≤ v then (natLog2 v.toNat : Int) else 0

/-- Extend an environment by prepending a `Nat` value at de Bruijn index 0. -/
def envCons (x : Nat) (ρ : Nat → Int) : Nat → Int
  | 0 => (x : Int)
  | n + 1 => ρ n

/-- Evaluate a `SemForm` to a `Prop` under `ρ : Nat → Int`. -/
def SemForm.eval (ρ : Nat → Int) : SemForm → Prop
  | .tt => True
  | .ff => False
  | .le0 t => 0 ≤ t.eval ρ
  | .dvd m t => if m = 0 then t.eval ρ = 0 else (m : Int) ∣ t.eval ρ
  | .not φ => ¬ φ.eval ρ
  | .and φ ψ => φ.eval ρ ∧ ψ.eval ρ
  | .or φ ψ => φ.eval ρ ∨ ψ.eval ρ
  | .ex φ => ∃ x : Nat, φ.eval (envCons x ρ)

/-- Boolean evaluation of a quantifier-free `SemForm` (returns `false` on `ex`). -/
def SemForm.evalBool (ρ : Nat → Int) : SemForm → Bool
  | .tt => true
  | .ff => false
  | .le0 t => decide (0 ≤ t.eval ρ)
  | .dvd m t => if m = 0 then decide (t.eval ρ = 0) else decide (t.eval ρ % (m : Int) = 0)
  | .not φ => !φ.evalBool ρ
  | .and φ ψ => φ.evalBool ρ && ψ.evalBool ρ
  | .or φ ψ => φ.evalBool ρ || ψ.evalBool ρ
  | .ex _ => false

/-- Check whether a `SemForm` is quantifier-free. -/
def SemForm.isQF : SemForm → Bool
  | .tt | .ff | .le0 _ | .dvd _ _ => true
  | .not φ => φ.isQF
  | .and φ ψ | .or φ ψ => φ.isQF && ψ.isQF
  | .ex _ => false

theorem SemForm.evalBool_iff (ρ : Nat → Int) :
    ∀ φ : SemForm, φ.isQF = true → (φ.evalBool ρ = true ↔ φ.eval ρ)
  | .tt, _ => by simp [evalBool, eval]
  | .ff, _ => by simp [evalBool, eval]
  | .le0 t, _ => by simp [evalBool, eval]
  | .dvd m t, _ => by
      simp only [evalBool, eval]
      split
      · simp
      · simp [Int.dvd_iff_emod_eq_zero]
  | .not φ, h => by
      simp only [evalBool, eval, Bool.not_eq_true', ← Bool.not_eq_true]
      exact not_congr (evalBool_iff ρ φ h)
  | .and φ ψ, h => by
      simp only [isQF, Bool.and_eq_true] at h
      simp only [evalBool, eval, Bool.and_eq_true]
      exact and_congr (evalBool_iff ρ φ h.1) (evalBool_iff ρ ψ h.2)
  | .or φ ψ, h => by
      simp only [isQF, Bool.and_eq_true] at h
      simp only [evalBool, eval, Bool.or_eq_true]
      exact or_congr (evalBool_iff ρ φ h.1) (evalBool_iff ρ ψ h.2)
  | .ex _, h => by simp [isQF] at h

/-- Smart constructors for `SemTerm` and `SemForm`. -/
def SemTerm.sub (a b : SemTerm) : SemTerm := .add a (.smul (-1) b)
def SemTerm.neg (a : SemTerm) : SemTerm := .smul (-1) a

theorem SemTerm.eval_sub (ρ : Nat → Int) (a b : SemTerm) :
    (a.sub b).eval ρ = a.eval ρ - b.eval ρ := by
  simp [sub, eval]; omega

theorem SemTerm.eval_neg (ρ : Nat → Int) (a : SemTerm) :
    a.neg.eval ρ = -a.eval ρ := by
  simp [neg, eval]

def SemForm.eq0 (t : SemTerm) : SemForm := .and (.le0 t) (.le0 t.neg)
def SemForm.lt0 (t : SemTerm) : SemForm := .le0 (.add t.neg (.const (-1)))
def SemForm.gt0 (t : SemTerm) : SemForm := .le0 (.add t (.const (-1)))

theorem SemForm.eval_eq0 (ρ : Nat → Int) (t : SemTerm) :
    (SemForm.eq0 t).eval ρ ↔ t.eval ρ = 0 := by
  simp [eq0, eval, SemTerm.eval_neg]; omega

theorem SemForm.eval_lt0 (ρ : Nat → Int) (t : SemTerm) :
    (SemForm.lt0 t).eval ρ ↔ t.eval ρ < 0 := by
  simp [lt0, eval, SemTerm.eval, SemTerm.eval_neg]; omega

theorem SemForm.eval_gt0 (ρ : Nat → Int) (t : SemTerm) :
    (SemForm.gt0 t).eval ρ ↔ 0 < t.eval ρ := by
  simp [gt0, eval, SemTerm.eval]; omega

/-- Does a `SemTerm` contain variable 0? -/
def SemTerm.hasVar0 : SemTerm → Bool
  | .var 0 => true
  | .var (_ + 1) => false
  | .const _ => false
  | .add a b => a.hasVar0 || b.hasVar0
  | .smul _ t | .div _ t | .exp t | .lam t => t.hasVar0

/-- Unshift all variables `v + 1 ↦ v` (valid when `hasVar0 = false`). -/
def SemTerm.unshift : SemTerm → SemTerm
  | .var 0 => .const 0
  | .var (v + 1) => .var v
  | .const c => .const c
  | .add a b => .add a.unshift b.unshift
  | .smul c t => .smul c t.unshift
  | .div d t => .div d t.unshift
  | .exp t => .exp t.unshift
  | .lam t => .lam t.unshift

theorem SemTerm.eval_unshift (x : Nat) (ρ : Nat → Int) :
    ∀ t : SemTerm, t.hasVar0 = false → t.unshift.eval ρ = t.eval (envCons x ρ)
  | .var 0, h => by simp [hasVar0] at h
  | .var (v + 1), _ => rfl
  | .const _, _ => rfl
  | .add a b, h => by
      simp only [hasVar0, Bool.or_eq_false_iff] at h
      simp [unshift, eval, eval_unshift x ρ a h.1, eval_unshift x ρ b h.2]
  | .smul c t, h => by simp [unshift, eval, eval_unshift x ρ t h]
  | .div d t, h => by simp [unshift, eval, eval_unshift x ρ t h]
  | .exp t, h => by simp [unshift, eval, eval_unshift x ρ t h]
  | .lam t, h => by simp [unshift, eval, eval_unshift x ρ t h]

/-- Evaluate a closed `SemTerm` to `some k`, or `none` if it contains any variable. -/
def SemTerm.evalConst? : SemTerm → Option Int
  | .var _ => none
  | .const c => some c
  | .add a b =>
      match a.evalConst?, b.evalConst? with
      | some va, some vb => some (va + vb)
      | _, _ => none
  | .smul c t =>
      match t.evalConst? with
      | some vt => some (c * vt)
      | none => none
  | .div d t =>
      if d = 0 then some 0
      else match t.evalConst? with
      | some vt => some (vt / (d : Int))
      | none => none
  | .exp t =>
      match t.evalConst? with
      | some vt => some (if 0 ≤ vt then (2 ^ vt.toNat : Int) else 0)
      | none => none
  | .lam t =>
      match t.evalConst? with
      | some vt => some (if 1 ≤ vt then (natLog2 vt.toNat : Int) else 0)
      | none => none

theorem SemTerm.evalConst?_spec (ρ : Nat → Int) :
    ∀ (t : SemTerm) (k : Int), t.evalConst? = some k → t.eval ρ = k
  | .var _, _, h => by simp [evalConst?] at h
  | .const _, _, h => by simp [evalConst?] at h; subst h; rfl
  | .add a b, k, h => by
      simp only [evalConst?] at h
      cases ha : a.evalConst? <;> rw [ha] at h
      · cases h
      · cases hb : b.evalConst? <;> rw [hb] at h
        · cases h
        · cases h; simp [eval, evalConst?_spec ρ a _ ha, evalConst?_spec ρ b _ hb]
  | .smul c t, k, h => by
      simp only [evalConst?] at h
      cases ht : t.evalConst? <;> rw [ht] at h
      · cases h
      · cases h; simp [eval, evalConst?_spec ρ t _ ht]
  | .div d t, k, h => by
      simp only [evalConst?] at h
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte] at h; cases h; simp [eval, hd0]
      · simp only [hd0, ↓reduceIte] at h
        cases ht : t.evalConst? <;> rw [ht] at h
        · cases h
        · cases h; simp [eval, hd0, evalConst?_spec ρ t _ ht]
  | .exp t, k, h => by
      simp only [evalConst?] at h
      cases ht : t.evalConst? <;> rw [ht] at h
      · cases h
      · cases h; simp [eval, evalConst?_spec ρ t _ ht]
  | .lam t, k, h => by
      simp only [evalConst?] at h
      cases ht : t.evalConst? <;> rw [ht] at h
      · cases h
      · cases h; simp [eval, evalConst?_spec ρ t _ ht]

/-- Conjunction / disjunction of a list of formulas. -/
def SemForm.andList : List SemForm → SemForm
  | [] => .tt
  | [φ] => φ
  | φ :: rest => .and φ (andList rest)

def SemForm.orList : List SemForm → SemForm
  | [] => .ff
  | [φ] => φ
  | φ :: rest => .or φ (orList rest)

theorem SemForm.eval_andList (ρ : Nat → Int) :
    ∀ xs : List SemForm, (andList xs).eval ρ ↔ ∀ φ ∈ xs, φ.eval ρ
  | [] => by simp [andList, eval]
  | [φ] => by simp [andList]
  | φ :: ψ :: rest => by
      simp only [andList, eval, List.mem_cons, forall_eq_or_imp]
      have ih := eval_andList ρ (ψ :: rest)
      simp only [List.mem_cons, forall_eq_or_imp] at ih
      exact and_congr Iff.rfl ih

theorem SemForm.eval_orList (ρ : Nat → Int) :
    ∀ xs : List SemForm, (orList xs).eval ρ ↔ ∃ φ ∈ xs, φ.eval ρ
  | [] => by simp [orList, eval]
  | [φ] => by simp [orList]
  | φ :: ψ :: rest => by
      simp only [orList, eval, List.mem_cons, exists_eq_or_imp]
      have ih := eval_orList ρ (ψ :: rest)
      simp only [List.mem_cons, exists_eq_or_imp] at ih
      exact or_congr Iff.rfl ih

theorem SemForm.isQF_andList : ∀ xs : List SemForm, (∀ φ ∈ xs, φ.isQF = true) → (andList xs).isQF = true
  | [], _ => rfl
  | [φ], h => h φ (by simp)
  | φ :: ψ :: rest, h => by
      simp only [andList, isQF, Bool.and_eq_true]
      exact ⟨h φ (by simp), isQF_andList (ψ :: rest) (fun x hx => h x (by simp [hx]))⟩

theorem SemForm.isQF_orList : ∀ xs : List SemForm, (∀ φ ∈ xs, φ.isQF = true) → (orList xs).isQF = true
  | [], _ => rfl
  | [φ], h => h φ (by simp)
  | φ :: ψ :: rest, h => by
      simp only [orList, isQF, Bool.and_eq_true]
      exact ⟨h φ (by simp), isQF_orList (ψ :: rest) (fun x hx => h x (by simp [hx]))⟩

/-! ## Elementary Arithmetic Lemmas: `Nat.log2`, `2^n`, and `2^n % m` Periodicity -/

theorem two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  exact Nat.log2_self_le (by omega)

theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  exact Nat.lt_log2_self

theorem two_pow_ge_linear_add (c : Nat) : ∀ m : Nat, c + 3 ≤ m → m + c + 1 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : c + 3 ≤ k
      · have h1 := ih hk
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      · have hkeq : k + 1 = c + 3 := by omega
        rw [hkeq]
        have h3 : 2 ^ (c + 3) = 8 * 2 ^ c := by
          rw [Nat.pow_add]; omega
        have h4 : c < 2 ^ c := Nat.lt_two_pow_self
        omega

theorem two_pow_dom_linear (c n : Nat) (hn : 2 * c + 4 ≤ n) : 2 ^ (c + 1) * n ≤ 2 ^ n := by
  have hm : c + 3 ≤ n - (c + 1) := by omega
  have h1 := two_pow_ge_linear_add c (n - (c + 1)) hm
  calc 2 ^ (c + 1) * n
      = 2 ^ (c + 1) * ((n - (c + 1)) + c + 1) := by congr 1; omega
    _ ≤ 2 ^ (c + 1) * 2 ^ (n - (c + 1)) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ ((c + 1) + (n - (c + 1))) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ n := by congr 1; omega

/-- Strip all factors of 2 from `m`: returns `(v2, oddPart)` with `m = 2^v2 * oddPart`. -/
def splitTwo (m : Nat) : Nat × Nat :=
  go m m 0
where
  go : Nat → Nat → Nat → Nat × Nat
  | 0, n, v => (v, n)
  | fuel + 1, n, v =>
      if n % 2 = 0 ∧ n ≠ 0 then go fuel (n / 2) (v + 1) else (v, n)

theorem splitTwo_go_spec : ∀ fuel n v : Nat, n ≤ fuel →
    let p := splitTwo.go fuel n v
    2 ^ p.1 * p.2 = 2 ^ v * n ∧ (n ≠ 0 → p.2 % 2 = 1)
  | 0, n, v, h => by
      have hn : n = 0 := by omega
      subst hn; simp [splitTwo.go]
  | fuel + 1, n, v, h => by
      unfold splitTwo.go
      split
      · rename_i hc
        have hlt : n / 2 ≤ fuel := by omega
        have ih := splitTwo_go_spec fuel (n / 2) (v + 1) hlt
        refine ⟨?_, fun _ => ih.2 (by omega)⟩
        rw [ih.1, Nat.pow_succ]
        have : 2 * (n / 2) = n := by omega
        calc 2 ^ v * 2 * (n / 2) = 2 ^ v * (2 * (n / 2)) := by rw [Nat.mul_assoc]
          _ = 2 ^ v * n := by rw [this]
      · rename_i hc
        refine ⟨rfl, fun hn => ?_⟩
        omega

theorem splitTwo_spec (m : Nat) :
    let p := splitTwo m
    2 ^ p.1 * p.2 = m ∧ (m ≠ 0 → p.2 % 2 = 1) := by
  have h := splitTwo_go_spec m m 0 (Nat.le_refl m)
  simpa [splitTwo] using h

/-- Multiplicative order of 2 modulo an odd `q ≥ 1` (returns 1 if `q ≤ 1` or `q % 2 = 0`).
Computed structurally by scanning `1..q`. -/
def ord2Mod (q : Nat) : Nat :=
  if q ≤ 1 ∨ q % 2 = 0 then 1
  else go q 1 (2 % q)
where
  go : Nat → Nat → Nat → Nat
  | 0, k, _ => k
  | fuel + 1, k, cur =>
      if cur = 1 then k else go fuel (k + 1) ((cur * 2) % q)

theorem ord2Mod_go_pos : ∀ fuel k cur : Nat, 1 ≤ k → 1 ≤ ord2Mod.go q fuel k cur
  | 0, k, _, hk => hk
  | fuel + 1, k, cur, hk => by
      unfold ord2Mod.go
      split
      · exact hk
      · exact ord2Mod_go_pos fuel (k + 1) _ (by omega)

theorem ord2Mod_pos (q : Nat) : 1 ≤ ord2Mod q := by
  unfold ord2Mod
  split
  · exact Nat.le_refl 1
  · exact ord2Mod_go_pos q 1 _ (Nat.le_refl 1)

theorem ord2Mod_go_spec (q : Nat) (hq : 1 < q) (hodd : q % 2 = 1) :
    ∀ fuel k cur : Nat, cur = 2 ^ k % q →
      (∃ j ≤ fuel, 2 ^ (k + j) % q = 1) →
      2 ^ (ord2Mod.go q fuel k cur) % q = 1
  | 0, k, cur, hcur, ⟨j, hj, h1⟩ => by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [ord2Mod.go] using h1
  | fuel + 1, k, cur, hcur, ⟨j, hj, h1⟩ => by
      unfold ord2Mod.go
      by_cases hc : cur = 1
      · simp only [hc, ↓reduceIte]; rw [← hcur, hc]
      · simp only [hc, ↓reduceIte]
        have hjpos : 1 ≤ j := by
          cases j with
          | zero => simp at h1; exact absurd (hcur.trans h1) hc
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hcur' : (cur * 2) % q = 2 ^ (k + 1) % q := by
          rw [hcur, Nat.pow_succ, Nat.mod_mul_mod]
        exact ord2Mod_go_spec q hq hodd fuel (k + 1) _ hcur'
          ⟨j - 1, by omega, by rwa [show k + 1 + (j - 1) = k + j by omega]⟩

/-- Pigeonhole principle: for odd `q > 1`, there exists `1 ≤ j ≤ q` with `2 ^ j % q = 1`. -/
theorem exists_two_pow_mod_eq_one (q : Nat) (hq : 1 < q) (hodd : q % 2 = 1) :
    ∃ j, 1 ≤ j ∧ j ≤ q ∧ 2 ^ j % q = 1 := by
  have hcard : ∃ a b, a < b ∧ b ≤ q ∧ 2 ^ a % q = 2 ^ b % q := by
    apply Classical.byContradiction
    intro h
    have hinj : ∀ a b, a ≤ q → b ≤ q → 2 ^ a % q = 2 ^ b % q → a = b := by
      intro a b ha hb hab
      by_cases hlt : a < b
      · exact absurd ⟨a, b, hlt, hb, hab⟩ h
      · by_cases hgt : b < a
        · exact absurd ⟨b, a, hgt, ha, hab.symm⟩ h
        · omega
    have hle : ∀ (q' n : Nat) (f : Fin n → Fin q'), (∀ i j, f i = f j → i = j) → n ≤ q' := by
      intro q'
      induction q' with
      | zero =>
          intro n f _
          cases n with
          | zero => exact Nat.le_refl 0
          | succ n' => exact absurd (f ⟨0, Nat.zero_lt_succ _⟩).isLt (Nat.not_lt_zero _)
      | succ q' ih =>
          intro n f hf
          cases n with
          | zero => exact Nat.zero_le _
          | succ n' =>
              -- Map `i : Fin n'` into `Fin q'` by swapping the image of `⟨n', _⟩` with `q'`.
              let lastVal := (f ⟨n', Nat.lt_succ_self _⟩).val
              let g : Fin n' → Fin q' := fun i =>
                let v := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
                if hlt : v < q' then ⟨v, hlt⟩
                else ⟨lastVal, by
                  have hne : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f ⟨n', Nat.lt_succ_self _⟩ := by
                    intro heq; have := hf _ _ heq; simp at this; omega
                  have hveq : v = q' := by have := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt; omega
                  have hlv : lastVal < q' + 1 := (f ⟨n', Nat.lt_succ_self _⟩).isLt
                  have hneq : lastVal ≠ q' := by
                    intro h; apply hne; apply Fin.ext; exact hveq.trans h.symm
                  omega⟩
              have hg : ∀ i j, g i = g j → i = j := by
                intro i j hij
                dsimp only [g] at hij
                split at hij <;> split at hij
                · rename_i h1 h2
                  have hval : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
                    Fin.mk.inj hij
                  have := hf _ _ (Fin.ext hval)
                  exact Fin.ext (by simpa using congrArg Fin.val this)
                · rename_i h1 h2
                  have hval : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = (f ⟨n', Nat.lt_succ_self _⟩).val :=
                    Fin.mk.inj hij
                  have := hf _ _ (Fin.ext hval)
                  simp at this; omega
                · rename_i h1 h2
                  have hval : (f ⟨n', Nat.lt_succ_self _⟩).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val :=
                    Fin.mk.inj hij
                  have := hf _ _ (Fin.ext hval)
                  simp at this; omega
                · rename_i h1 h2
                  have hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = q' := by
                    have := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt; omega
                  have hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = q' := by
                    have := (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt; omega
                  have heq : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
                    Fin.ext (hi.trans hj.symm)
                  have := hf _ _ heq
                  exact Fin.ext (by simpa using congrArg Fin.val this)
              exact Nat.succ_le_succ (ih n' g hg)
    let f : Fin (q + 1) → Fin q := fun i => ⟨2 ^ i.val % q, Nat.mod_lt _ (by omega)⟩
    have hf : ∀ i j, f i = f j → i = j := by
      intro i j hij
      apply Fin.ext
      exact hinj i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
        (congrArg Fin.val hij)
    have := hle q (q + 1) f hf
    omega
  rcases hcard with ⟨a, b, hab, hbq, heq⟩
  refine ⟨b - a, by omega, by omega, ?_⟩
  have hdvd : q ∣ 2 ^ a * (2 ^ (b - a) - 1) := by
    have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
    have hsub : 2 ^ a * (2 ^ (b - a) - 1) = 2 ^ b - 2 ^ a := by
      rw [Nat.mul_sub, Nat.mul_one, hpow]
    rw [hsub]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
  have hcop : Nat.Coprime q (2 ^ a) := by
    apply Nat.Coprime.pow_right
    rw [Nat.Coprime, Nat.gcd_comm]
    rw [Nat.gcd_rec, hodd]; rfl
  have hdvd2 : q ∣ (2 ^ (b - a) - 1) := hcop.dvd_of_dvd_mul_left hdvd
  have h1 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow _ _ (by omega)
  rcases hdvd2 with ⟨k, hk⟩
  have h2 : 2 ^ (b - a) = q * k + 1 := by omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

theorem two_pow_ord2Mod_mod (q : Nat) (hq : 1 ≤ q) (hodd : q % 2 = 1) :
    2 ^ ord2Mod q % q = 1 % q := by
  by_cases hq1 : q = 1
  · subst hq1; simp [Nat.mod_one]
  · have hqgt : 1 < q := by omega
    unfold ord2Mod
    have hcond : ¬ (q ≤ 1 ∨ q % 2 = 0) := by omega
    simp only [hcond, ↓reduceIte]
    rcases exists_two_pow_mod_eq_one q hqgt hodd with ⟨j, hj1, hjq, hjmod⟩
    rw [Nat.mod_eq_of_lt hqgt]
    exact ord2Mod_go_spec q hqgt hodd q 1 (2 % q) (by simp)
      ⟨j - 1, by omega, by rwa [show 1 + (j - 1) = j by omega]⟩

/-- Ultimate periodicity of `2 ^ n % m`: for `m ≥ 1`, let `(v, q) = splitTwo m` and
`p = ord2Mod q`. Then for all `n ≥ v`, `2 ^ (n + p) % m = 2 ^ n % m`. -/
theorem two_pow_mod_periodic (m : Nat) (hm : 1 ≤ m) (n : Nat)
    (hn : (splitTwo m).1 ≤ n) :
    2 ^ (n + ord2Mod (splitTwo m).2) % m = 2 ^ n % m := by
  have hs := splitTwo_spec m
  generalize hsp : splitTwo m = vp at hs hn ⊢
  rcases vp with ⟨v, q⟩
  dsimp only at hs hn ⊢
  have hmul : 2 ^ v * q = m := hs.1
  have hodd : q % 2 = 1 := hs.2 (by omega)
  have hqpos : 1 ≤ q := by
    cases q with
    | zero => rw [Nat.mul_zero] at hmul; omega
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hp : 2 ^ ord2Mod q % q = 1 % q := two_pow_ord2Mod_mod q hqpos hodd
  have hdvdq : q ∣ (2 ^ ord2Mod q - 1) :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hp)
  have hdvdm : m ∣ (2 ^ (n + ord2Mod q) - 2 ^ n) := by
    rw [← hmul]
    have hdiff : 2 ^ (n + ord2Mod q) - 2 ^ n = 2 ^ n * (2 ^ ord2Mod q - 1) := by
      rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one]
    rw [hdiff]
    have h2 : 2 ^ v ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn
    exact Nat.mul_dvd_mul h2 hdvdq
  have hle : 2 ^ n ≤ 2 ^ (n + ord2Mod q) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right n _)
  rcases hdvdm with ⟨k, hk⟩
  have heq : 2 ^ (n + ord2Mod q) = 2 ^ n + m * k := by omega
  rw [heq, Nat.add_mul_mod_self_left]

/-- Exact value of `2 ^ n % m` for `n ≥ v` given `n % p = r`. -/
def twoPowModClass (m r : Nat) : Nat :=
  let vp := splitTwo m
  let p := ord2Mod vp.2
  let offset := (r + p - (vp.1 % p)) % p
  2 ^ (vp.1 + offset) % m

theorem two_pow_mod_eq_class (m : Nat) (hm : 1 ≤ m) (n : Nat)
    (hn : (splitTwo m).1 ≤ n) :
    2 ^ n % m = twoPowModClass m (n % ord2Mod (splitTwo m).2) := by
  unfold twoPowModClass
  have hper_step := two_pow_mod_periodic m hm
  generalize hsp : splitTwo m = vp at hn hper_step ⊢
  rcases vp with ⟨v, q⟩
  dsimp only at hn hper_step ⊢
  have hp : 1 ≤ ord2Mod q := ord2Mod_pos q
  let p := ord2Mod q
  let offset := (n % p + p - v % p) % p
  have hmod : (v + offset) % p = n % p := by
    have hvlt : v % p < p := Nat.mod_lt v hp
    have h1 : (v % p + (n % p + p - v % p)) % p = (n % p + p) % p := by
      congr 1; omega
    have h2 : (v + offset) % p = (v % p + (n % p + p - v % p) % p) % p := by
      rw [Nat.add_mod v offset p]
      simp only [offset, Nat.mod_mod]
    have h3 : (v % p + (n % p + p - v % p) % p) % p = (v % p + (n % p + p - v % p)) % p :=
      Nat.add_mod_mod _ _ _
    rw [h2, h3, h1, Nat.add_mod_right, Nat.mod_mod]
  have hper : ∀ k t, v ≤ t → 2 ^ (t + k * p) % m = 2 ^ t % m := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
        intro t ht
        rw [Nat.succ_mul, ← Nat.add_assoc, hper_step _ (by omega)]
        exact ih t ht
  change 2 ^ n % m = 2 ^ (v + offset) % m
  by_cases hle : v + offset ≤ n
  · have hd : p ∣ (n - (v + offset)) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
    rcases hd with ⟨k, hk⟩
    have hreq : n = (v + offset) + k * p := by rw [Nat.mul_comm]; omega
    rw [hreq]
    exact hper k (v + offset) (Nat.le_add_right v offset)
  · have hd : p ∣ ((v + offset) - n) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    rcases hd with ⟨k, hk⟩
    have hreq : v + offset = n + k * p := by rw [Nat.mul_comm]; omega
    rw [hreq]
    exact (hper k n hn).symm

end FODecide.Semenov
