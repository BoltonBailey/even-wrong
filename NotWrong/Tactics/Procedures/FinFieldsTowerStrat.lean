/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTower

/-!
# Generic Tower-Based Galois Stratification (Pure `Init`)

Implements Fried–Sacerdote / Fried–Jarden Galois Stratification over triangular towers
`BaseTower α₀ s` (`FinFieldsTower.lean`), parameterized by a `TowerEngine α₀` so the
exact same stratification engine and proofs work uniformly for BOTH:
- Characteristic 0 (`ℚ`, `RatQ`): decides `∀ q = p^k, p > threshold → q > threshold → 𝔽_q ⊨ φ`.
- Fixed characteristic `p` (`𝔽_p`, `Nat`): decides `∀ k ≥ 1, p^k > threshold → 𝔽_{p^k} ⊨ φ`.

Every function is pure `Init` and structurally recursive so `decide +kernel` reduces cleanly.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Pure-`Init` Effective Curve Chebotarev Threshold -/

/-- Pure-`Init` copy of `stepanovThreshold` (definitionally equal). -/
def towerStepanovBound (n d : Nat) : Nat :=
  let D := n * d
  let M := 12 * n ^ 2 * D
  let A₂ := 12 * n * D + 2 * D
  let A₁ := 6 * n * (A₂ + 2 * M * D + 2 * D + 1) + 1
  n * (A₁ + 2 * D) + 1

/-- Pure-`Init` copy of `chebotarevCurveThreshold` (definitionally equal). -/
def towerChebotarevBound (n d W_G d_bad : Nat) : Nat :=
  let d_tw := n * (W_G + (n - 1) * d) + 1
  max (towerStepanovBound n d_tw)
    (max (n ^ 2 + d_tw + d_bad + 1) (2 * n * (d_bad + 2 * n ^ 3 * d_tw) + 1))

/-! ## Section 2: `TowerEngine` Abstraction & Tower Helpers -/

/-- Result of geometrically splitting a monic separable bivariate cover `F(X, Z)` over `K(B)[X]`
at a good base point `a₀`: gives the constant-field splitting extension `L₀ = K(B)[β]/(minpoly)`
and the list of geometrically irreducible factors over `L₀[X][Z]` plus Ostrowski witnesses. -/
structure GeomSplitData (α : Type) where
  basePt : Poly α
  minpoly : Poly α
  galElems : List (Poly α)
  rootsW : List (Poly α)
  geomFactors : List (Poly (Poly (Poly α)))
  witnesses : List (Poly α)

/-- Parameterized algebraic engine over a base field `K₀ : CompField α₀` (`ℚ` or `𝔽_p`). -/
structure TowerEngine (α₀ : Type) where
  K₀ : CompField α₀
  /-- `0` for characteristic 0 (`ℚ`), or prime `p` for fixed characteristic `p`. -/
  charP : Nat
  /-- Prime-power height bound for a base element (`max |num| den` for `ℚ`, `p` for `𝔽_p`). -/
  elemHeight : α₀ → Nat
  /-- Squarefree-part factorizer over `K(B)[Y]` for any `BaseTower α₀ s`. -/
  factorTower : {n : Nat} → {s : TowerShape n} → BaseTower α₀ s →
    Poly (s.Elem α₀) → List (Poly (s.Elem α₀))
  /-- Splitting field & Galois group over `K(B)` for any `BaseTower α₀ s`. -/
  splitTower : {n : Nat} → {s : TowerShape n} → BaseTower α₀ s →
    Poly (s.Elem α₀) → SplitDataGen (s.Elem α₀)
  /-- Geometric factorization of a monic separable cover `F(X, Z) ∈ K(B)(X)[Z]` over `K(B)`. -/
  geomSplit : {n : Nat} → {s : TowerShape n} → BaseTower α₀ s →
    Poly (RatFuncPoly (s.Elem α₀)) → GeomSplitData (s.Elem α₀)

/-- All-free tower of height `n`: `K₀(x_{n-1}, …, x_0)`. -/
def freeTowerShape : (n : Nat) → TowerShape n
  | 0 => .base
  | n + 1 => .free (freeTowerShape n)

def freeTower (α₀ : Type) : (n : Nat) → BaseTower α₀ (freeTowerShape n)
  | 0 => .base
  | n + 1 => .free (freeTower α₀ n)

/-- Embed a base element `c : α₀` into `K(B)`. -/
def BaseTower.const {α₀ : Type} (K₀ : CompField α₀) :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → α₀ → s.Elem α₀
  | _, _, .base, c => c
  | _, _, .free B, c => B.liftFree K₀ (B.const K₀ c)
  | _, _, .alg B _ _, c => B.liftAlg K₀ (B.const K₀ c)

/-- List of Frobenius exponents `[e_0, …, e_{n-1}]` for each variable of `B` (`0` for `.free`). -/
def BaseTower.frobPows {α₀ : Type} :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → List Nat
  | _, _, .base => []
  | _, _, .free B => 0 :: B.frobPows
  | _, _, .alg B _ e => e :: B.frobPows

/-- Maximum Frobenius exponent across all `.alg` steps in `B`. -/
def BaseTower.maxFrobPow {α₀ : Type} {n : Nat} {s : TowerShape n} (B : BaseTower α₀ s) : Nat :=
  B.frobPows.foldl max 0

/-- Raise every coefficient of `p` to the `p ^ e`-th power (identity when `p == 0` or `e == 0`). -/
def polyFrobPow {α : Type} (K : CompField α) (p e : Nat) (f : Poly α) : Poly α :=
  if p == 0 || e == 0 then f
  else f.map fun c => K.pow c (p ^ e)

/-- Extract every `p`-th coefficient `[c_0, c_p, c_{2p}, …]` of `f` (for `p ≥ 2`). -/
def extractPthCoeffs {α : Type} (K : CompField α) (p : Nat) (f : Poly α) : Poly α :=
  if p < 2 then f
  else
    let rec go : Nat → Poly α → Poly α
      | _, [] => []
      | i, c :: cs => if i % p == 0 then c :: go (i + 1) cs else go (i + 1) cs
    polyTrim K (go 0 f)

/-- Characteristic-`p` separable decomposition of `f ∈ K[Z]`: returns pairs `(g, e)` where each
`g` is monic irreducible **separable** over `K`, and `f(a) = 0 ↔ ∃ (g, e), g(a^{p^e}) = 0`. -/
def sepDecompFuel {α : Type} (K : CompField α) (p : Nat)
    (factorSep : Poly α → List (Poly α)) : Nat → Nat → Poly α → List (Poly α × Nat)
  | 0, _, _ => []
  | fuel + 1, e, f =>
      let fm := polyMonic K f
      let df := polyDeg K fm
      if df == 0 then []
      else
        let d := polyDeriv K fm
        if polyIsZero K d then
          if p < 2 then []
          else sepDecompFuel K p factorSep fuel (e + 1) (extractPthCoeffs K p fm)
        else
          let g := polyGcd K fm d
          let sepPart := polyMonic K (polyDiv K fm g)
          let sepFacs := (factorSep sepPart).map (·, e)
          if polyDeg K g == 0 then sepFacs
          else sepFacs ++ sepDecompFuel K p factorSep fuel e g

/-- Separable decomposition over a `BaseTower`: in char 0 (`eng.charP == 0`) simply factors `f`
with exponent `0`; in char `p > 0` runs `sepDecompFuel`. -/
def sepDecompTower {α₀ : Type} (eng : TowerEngine α₀) {n : Nat} {s : TowerShape n}
    (B : BaseTower α₀ s) (f : Poly (s.Elem α₀)) : List (Poly (s.Elem α₀) × Nat) :=
  let K := B.field eng.K₀
  if eng.charP == 0 then
    (eng.factorTower B (polySqfreePart K f)).map (·, 0)
  else
    sepDecompFuel K eng.charP (eng.factorTower B) (polyDeg K f + 1) 0 f

/-- Destination variable tuple in `K(B_dst)` modeling `Frob^{M}(vars(B_src))` where
`M = B_dst.maxFrobPow` (when `p == 0`, simply `B_dst.allVars K₀`). -/
def BaseTower.varsForSrc {α₀ : Type} (K₀ : CompField α₀) (p : Nat)
    {n : Nat} {s_src s_dst : TowerShape n}
    (B_src : BaseTower α₀ s_src) (B_dst : BaseTower α₀ s_dst) : List (s_dst.Elem α₀) :=
  if p == 0 then (List.range n).map (B_dst.var K₀)
  else
    let M := B_dst.maxFrobPow
    let K_dst := B_dst.field K₀
    (((List.range n).map (B_dst.var K₀)).zip (B_dst.frobPows.zip B_src.frobPows)).map
      fun (w, (ed, es)) => K_dst.pow w (p ^ (M - ed + es))

/-- Height (max base-element height) of an element `e : s.Elem α₀`. -/
def elemHeightTower {α₀ : Type} (h₀ : α₀ → Nat) :
    {n : Nat} → {s : TowerShape n} → s.Elem α₀ → Nat
  | _, .base, c => h₀ c
  | _, .free _, e =>
      let hn := e.num.foldl (fun acc c => max acc (elemHeightTower h₀ c)) 1
      e.den.foldl (fun acc c => max acc (elemHeightTower h₀ c)) hn
  | _, .alg _, p =>
      p.foldl (fun acc c => max acc (elemHeightTower h₀ c)) 1

def polyHeightTower {α₀ : Type} (h₀ : α₀ → Nat) {n : Nat} {s : TowerShape n}
    (p : Poly (s.Elem α₀)) : Nat :=
  p.foldl (fun acc c => max acc (elemHeightTower h₀ c)) 1

/-- Collect the list of de Bruijn variables `[B.var 0, B.var 1, …, B.var (n-1)]` of `B`. -/
def BaseTower.allVars {α₀ : Type} (K₀ : CompField α₀) {n : Nat} {s : TowerShape n}
    (B : BaseTower α₀ s) : List (s.Elem α₀) :=
  (List.range n).map (B.var K₀)

/-- Helper: map a partial function `f : α → Option (β × List γ)` over a list, accumulating
denominator lists (pure structural recursion). -/
def mapOptWithDens {α β γ : Type} (f : α → Option (β × List γ)) :
    List α → Option (List β × List γ)
  | [] => some ([], [])
  | x :: xs =>
      match f x, mapOptWithDens f xs with
      | some (y, d1), some (ys, d2) => some (y :: ys, d1 ++ d2)
      | _, _ => none

/-- Evaluate an element `e : s_src.Elem α₀` inside a destination tower `B_dst` by
substituting `vars = [v_0, v_1, …, v_{k-1}]` for the source tower's coordinates.
Returns `none` if some denominator evaluates to `0` in `K(B_dst)`.
Also collects all non-vanishing denominators encountered (to preserve specialization). -/
def evalInTower {α₀ : Type} (K₀ : CompField α₀) {m : Nat} {s_dst : TowerShape m}
    (B_dst : BaseTower α₀ s_dst) :
    {k : Nat} → {s_src : TowerShape k} → List (s_dst.Elem α₀) → s_src.Elem α₀ →
    Option (s_dst.Elem α₀ × List (s_dst.Elem α₀))
  | _, .base, _, c => some (B_dst.const K₀ c, [])
  | _, .free _, [], _ => none
  | _, .free _, v₀ :: vars', e =>
      let K := B_dst.field K₀
      match mapOptWithDens (evalInTower K₀ B_dst vars') e.num,
            mapOptWithDens (evalInTower K₀ B_dst vars') e.den with
      | some (numD, d1), some (denD, d2) =>
          let nv := polyEval K numD v₀
          let dv := polyEval K denD v₀
          if K.isZero dv then none
          else some (K.mul nv (K.inv dv), dv :: (d1 ++ d2))
      | _, _ => none
  | _, .alg _, [], _ => none
  | _, .alg _, v₀ :: vars', p =>
      let K := B_dst.field K₀
      match mapOptWithDens (evalInTower K₀ B_dst vars') p with
      | some (pD, d1) => some (polyEval K pD v₀, d1)
      | none => none

/-- Evaluate a polynomial `p : Poly (s_src.Elem α₀)` coefficientwise into `K(B_dst)`. -/
def evalPolyInTower {α₀ : Type} (K₀ : CompField α₀) {m : Nat} {s_dst : TowerShape m}
    (B_dst : BaseTower α₀ s_dst) {k : Nat} {s_src : TowerShape k}
    (vars : List (s_dst.Elem α₀)) :
    Poly (s_src.Elem α₀) → Option (Poly (s_dst.Elem α₀) × List (s_dst.Elem α₀))
  | [] => some ([], [])
  | c :: cs =>
      match evalInTower K₀ B_dst vars c, evalPolyInTower K₀ B_dst vars cs with
      | some (vc, dc), some (vcs, dcs) => some (vc :: vcs, dc ++ dcs)
      | _, _ => none

/-- Evaluate a list of elements into `K(B_dst)`. -/
def evalListInTower {α₀ : Type} (K₀ : CompField α₀) {m : Nat} {s_dst : TowerShape m}
    (B_dst : BaseTower α₀ s_dst) {k : Nat} {s_src : TowerShape k}
    (vars : List (s_dst.Elem α₀)) :
    List (s_src.Elem α₀) → Option (List (s_dst.Elem α₀) × List (s_dst.Elem α₀))
  | [] => some ([], [])
  | c :: cs =>
      match evalInTower K₀ B_dst vars c, evalListInTower K₀ B_dst vars cs with
      | some (vc, dc), some (vcs, dcs) => some (vc :: vcs, dc ++ dcs)
      | _, _ => none

/-! ## Section 3: `TowerStratum` and `TowerStrat` Data Structures -/

/-- A single normal Galois stratum over `𝔸^n` built on a triangular tower `BaseTower α₀ shape`. -/
structure TowerStratum (α₀ : Type) (n : Nat) where
  shape : TowerShape n
  tower : BaseTower α₀ shape
  /-- Nonzero elements of `K(tower)` that must be defined and nonzero at `a ∈ K^n`. -/
  nonzeros : List (shape.Elem α₀)
  /-- Monic irreducible separable polynomial `F(Z) ∈ K(tower)[Z]` defining the Galois cover `L/K(tower)`. -/
  coverPoly : Poly (shape.Elem α₀)
  /-- `deg(coverPoly)` distinct roots of `coverPoly` in `L = K(tower)[θ]/(coverPoly)`. -/
  galElems : List (Poly (shape.Elem α₀))
  /-- Conjugacy-closed subset `Con ⊆ Gal(L/K(tower))` (parallel to `galElems`). -/
  con : List Bool

/-- A Galois stratification over `𝔸^n` with effective prime-power threshold. -/
structure TowerStrat (α₀ : Type) (n : Nat) where
  threshold : Nat
  strata : List (TowerStratum α₀ n)

/-- Trivial Galois cover (`F(Z) = Z`, `G = {id}`) with constant truth value `b`. -/
def trivialTowerStratum {α₀ : Type} (K₀ : CompField α₀) {n : Nat} {s : TowerShape n}
    (B : BaseTower α₀ s) (nonzeros : List (s.Elem α₀)) (b : Bool) : TowerStratum α₀ n where
  shape := s
  tower := B
  nonzeros := nonzeros
  coverPoly := polyX (B.field K₀)
  galElems := [[]]
  con := [b]

def isTrivialTowerCover {α₀ : Type} {n : Nat} (st : TowerStratum α₀ n) : Bool :=
  st.galElems.length ≤ 1

/-- Height bound of a `BaseTower`: max height of all `.alg` defining polynomials. -/
def towerHeight {α₀ : Type} (h₀ : α₀ → Nat) :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → Nat
  | _, _, .base => 1
  | _, _, .free B => towerHeight h₀ B
  | _, _, .alg B g _ => max (towerHeight h₀ B) (polyHeightTower h₀ g)

/-- Height bound of a `TowerStratum`: max height of `tower`, `nonzeros`, `coverPoly`, `galElems`. -/
def towerStratumHeight {α₀ : Type} (h₀ : α₀ → Nat) {n : Nat} (st : TowerStratum α₀ n) : Nat :=
  let h0 := towerHeight h₀ st.tower
  let h1 := st.nonzeros.foldl (fun acc u => max acc (elemHeightTower h₀ u)) h0
  let h2 := max h1 (polyHeightTower h₀ st.coverPoly)
  st.galElems.foldl (fun acc g => max acc (polyHeightTower h₀ g)) h2

/-- Collect all nonzero structural denominators of `e : s.Elem α₀` as elements of `s.Elem α₀`.
For any `TowerSpec` at `a` with `elemHeightTower eng.elemHeight e ≤ bound`, `ElemDefinedAt`
holds iff every `d ∈ elemDenoms eng.K₀ B e` is defined and nonzero at `a`. -/
def elemDenoms {α₀ : Type} (K₀ : CompField α₀) :
    {n : Nat} → {s : TowerShape n} → (B : BaseTower α₀ s) → s.Elem α₀ → List (s.Elem α₀)
  | _, .base, .base, _ => []
  | _, .free s', .free B', e =>
      let K' := B'.field K₀
      let subDens : List (RatFuncPoly (s'.Elem α₀)) :=
        (e.num ++ e.den).flatMap fun c => (elemDenoms K₀ B' c).map (B'.liftFree K₀)
      subDens ++ [rfOfPoly K' e.den]
  | _, .alg _, .alg B' _ _, e =>
      e.flatMap fun c => (elemDenoms K₀ B' c).map (B'.liftAlg K₀)

def polyDenoms {α₀ : Type} (K₀ : CompField α₀) {n : Nat} {s : TowerShape n}
    (B : BaseTower α₀ s) (p : Poly (s.Elem α₀)) : List (s.Elem α₀) :=
  p.flatMap (elemDenoms K₀ B)

/-- Combine a list of `(threshold, items)` pairs by taking the `max` of thresholds and
concatenating the item lists. -/
def concatWithH {β : Type} (ls : List (Nat × List β)) : Nat × List β :=
  (ls.foldl (fun acc p => max acc p.1) 1, ls.flatMap Prod.snd)

def listHeightTower {α₀ : Type} (h₀ : α₀ → Nat) {n : Nat} {s : TowerShape n}
    (l : List (s.Elem α₀)) : Nat :=
  l.foldl (fun acc u => max acc (elemHeightTower h₀ u)) 1

def polyListHeightTower {α₀ : Type} (h₀ : α₀ → Nat) {n : Nat} {s : TowerShape n}
    (ps : List (Poly (s.Elem α₀))) : Nat :=
  ps.foldl (fun acc p => max acc (polyHeightTower h₀ p)) 1

/-! ## Section 4: `restrictZero` — Restricting a Tower to `e = 0` -/

/-- Helper: evaluate all `ancestors`'s `nonzeros` lists in `B_dst`. -/
def evalAncestorsNZ {α₀ : Type} (eng : TowerEngine α₀) {n : Nat} {s_dst : TowerShape n}
    (B_dst : BaseTower α₀ s_dst) :
    List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀)) →
    Option (List (s_dst.Elem α₀) × List (s_dst.Elem α₀))
  | [] => some ([], [])
  | ⟨_, B_i, nz_i⟩ :: rest =>
      let vars_i := B_i.varsForSrc eng.K₀ eng.charP B_dst
      match evalListInTower eng.K₀ B_dst vars_i nz_i, evalAncestorsNZ eng B_dst rest with
      | some (nD, d1), some (rD, d2) => some (nD ++ rD, d1 ++ d2)
      | _, _ => none

/-- Max height of all `nonzeros` in `ancestors`. -/
def ancestorsHeight {α₀ : Type} (h₀ : α₀ → Nat) {n : Nat}
    (ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))) : Nat :=
  ancestors.foldl (fun acc ⟨_, _, nz_i⟩ => max acc (listHeightTower h₀ nz_i)) 1

/-- Evaluate two polynomials `(p₁, p₂)` and a list of nonzero elements `ls` from `B_src`,
together with all `ancestors`'s nonzero lists, inside `B_dst` (recursing on `dimFuel` whenever
structural denominators of the evaluated objects vanish). Returns `(threshold, branches)` where
every branch `⟨s'', B'', nz'', p₁D, p₂D⟩` has all structural denominators of `nz'', p₁D, p₂D`
included in `nz''` (so `ElemDefinedAt` holds!). -/
def refineEval2Fuel {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      Nat × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀)))
    {s_src : TowerShape n}
    (B_src : BaseTower α₀ s_src) (p₁ p₂ : Poly (s_src.Elem α₀)) (ls : List (s_src.Elem α₀)) :
    Nat → {s_dst : TowerShape n} → (B_dst : BaseTower α₀ s_dst) →
    List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀)) →
    Nat × List (Σ s'' : TowerShape n, BaseTower α₀ s'' ×
      List (s''.Elem α₀) × Poly (s''.Elem α₀) × Poly (s''.Elem α₀))
  | 0, _, _, _ => (1, [])
  | dimFuel + 1, s_dst, B_dst, ancestors =>
      let K_dst := B_dst.field eng.K₀
      let varsSrc := B_src.varsForSrc eng.K₀ eng.charP B_dst
      match evalPolyInTower eng.K₀ B_dst varsSrc p₁,
            evalPolyInTower eng.K₀ B_dst varsSrc p₂,
            evalListInTower eng.K₀ B_dst varsSrc ls,
            evalAncestorsNZ eng B_dst ancestors with
      | some (p₁D, d1), some (p₂D, d2), some (lsD, d3), some (ancD, d4) =>
          if lsD.any K_dst.isZero || ancD.any K_dst.isZero then (1, [])
          else
            let coreNZ := ancD ++ lsD ++ d1 ++ d2 ++ d3 ++ d4
            let allDens := (polyDenoms eng.K₀ B_dst p₁D ++ polyDenoms eng.K₀ B_dst p₂D ++
              coreNZ.flatMap (elemDenoms eng.K₀ B_dst)).filter fun d => !K_dst.isZero d
            let allNZ := allDens ++ coreNZ
            let hMain := max (max (towerHeight eng.elemHeight B_dst) (listHeightTower eng.elemHeight allNZ))
              (max (max (polyHeightTower eng.elemHeight p₁D) (polyHeightTower eng.elemHeight p₂D))
                   (max (max (polyHeightTower eng.elemHeight p₁) (polyHeightTower eng.elemHeight p₂))
                        (max (listHeightTower eng.elemHeight ls) (ancestorsHeight eng.elemHeight ancestors))))
            let mainBr : Σ s'' : TowerShape n, BaseTower α₀ s'' ×
                List (s''.Elem α₀) × Poly (s''.Elem α₀) × Poly (s''.Elem α₀) :=
              ⟨s_dst, B_dst, allNZ, p₁D, p₂D⟩
            let (hBad, badBrs) := concatWithH <|
              allDens.map fun d =>
                let (hR, recDs) := recBase B_dst d
                let (hS, subBrs) := concatWithH <|
                  recDs.map fun ⟨s'', B'', nz''⟩ =>
                    refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors)
                (max hR hS, subBrs)
            (max hMain hBad, mainBr :: badBrs)
      | _, _, _, _ => (1, [])

/-- Auxiliary for `restrictBaseTowerZero` in the `.free` case: restricts `num(x_0^{p^{e_base}}) = 0`
(with denominator `den` nonzero and `extraNZ` nonzero on `B'`) by structural recursion on
`(dimFuel, polyFuel)`. Also returns the max height of all intermediate elements touched. -/
def restrictFreePolyZero {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      Nat × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))) :
    Nat → Nat → {s' : TowerShape n} → (B' : BaseTower α₀ s') →
    Poly (s'.Elem α₀) → Poly (s'.Elem α₀) → Nat → List (s'.Elem α₀) →
    Nat × List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀))
  | 0, _, _, _, _, _, _, _ => (1, [])
  | _, 0, _, _, _, _, _, _ => (1, [])
  | dimFuel + 1, polyFuel + 1, s', B', num, den, e_base, extraNZ =>
      let K' := B'.field eng.K₀
      let numT := polyTrim K' num
      let hHere := max (max (towerHeight eng.elemHeight B') (polyHeightTower eng.elemHeight numT))
        (max (polyHeightTower eng.elemHeight den) (listHeightTower eng.elemHeight extraNZ))
      if polyIsZero K' numT then
        (hHere, [⟨.free s', .free B', extraNZ.map (B'.liftFree eng.K₀)⟩])
      else
        let lc := polyLC K' numT
        -- Branch 1 (`lc ≠ 0`): separably decompose `numT` over `K(B')`:
        let factors := sepDecompTower eng B' numT
        let algData := factors.map fun (g, fpow) =>
          (g, fpow, polyMod K' (polyFrobPow K' eng.charP fpow den) g)
        let hFac := algData.foldl
          (fun acc (g, _, dm) => max acc (max (polyHeightTower eng.elemHeight g) (polyHeightTower eng.elemHeight dm)))
          hHere
        let algBranches : List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀)) :=
          algData.filterMap fun (g, fpow, denMod) =>
            if polyIsZero K' denMod then none
            else
              let gDens := polyDenoms eng.K₀ B' g ++ polyDenoms eng.K₀ B' denMod
              let nzG : List (Poly _) :=
                polyC K' lc :: denMod :: (gDens ++ extraNZ).map (B'.liftAlg eng.K₀)
              some ⟨.alg s', .alg B' g (e_base + fpow), nzG⟩
        -- Branch 2 (`lc = 0`): restrict `B'` to `lc = 0`, then refine-eval and recurse on `numT.dropLast`:
        let tailNum := numT.dropLast
        let lcDens := elemDenoms eng.K₀ B' lc
        let hLCBase := max hFac (listHeightTower eng.elemHeight lcDens)
        let (hRecLC, recLCs) := recBase B' lc
        let (hLC, lcBranches) := concatWithH <|
          recLCs.map fun ⟨s'', B'', nz''⟩ =>
            let (hRef, refs) := refineEval2Fuel eng recBase B' tailNum den (lcDens ++ extraNZ)
              (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
            let (hSub, subBrs) := concatWithH <|
              refs.map fun ⟨_, B''', nz''', tailD, denD⟩ =>
                let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                restrictFreePolyZero eng recBase dimFuel polyFuel B''' tailD denD
                  (e_base + M''') nz'''
            (max hRef hSub, subBrs)
        -- Branch 3 (denominators of `g` or `denMod` vanish on `B'`): restrict `B'` to `d = 0` (decreases `dim`):
        let allGDens := algData.flatMap fun (g, _, dm) =>
          polyDenoms eng.K₀ B' g ++ polyDenoms eng.K₀ B' dm
        let (hDen, denBranches) := concatWithH <|
          allGDens.map fun d =>
            let (hRecD, recDs) := recBase B' d
            let (hSub, subBranches) := concatWithH <|
              recDs.map fun ⟨s'', B'', nz''⟩ =>
                let (hRef, refs) := refineEval2Fuel eng recBase B' numT den extraNZ
                  (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                let (hSub2, subBrs2) := concatWithH <|
                  refs.map fun ⟨_, B''', nz''', numD, denD⟩ =>
                    let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                    restrictFreePolyZero eng recBase dimFuel (numD.length + 1) B''' numD denD
                      (e_base + M''') nz'''
                (max hRef hSub2, subBrs2)
            (max hRecD hSub, subBranches)
        (max (max hLCBase (max hRecLC hLC)) hDen, algBranches ++ lcBranches ++ denBranches)

/-- Auxiliary for `restrictBaseTowerZero` in the `.alg` case: finds all sub-towers of `B'`
where `g(x_0^{p^{e_base}}) = 0` AND `e(x_0^{p^{e_base}}) = 0` (with `g` monic of degree `≥ 1`),
recursing on `dimFuel` whenever `gcd(g, e) = 1` (via `polyResultant`) or denominators of
`polyExtGcd` / `sepDecompTower` vanish. -/
def restrictAlgPolyZero {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      Nat × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))) :
    Nat → {s' : TowerShape n} → (B' : BaseTower α₀ s') →
    Poly (s'.Elem α₀) → Poly (s'.Elem α₀) → Nat → List (s'.Elem α₀) →
    Nat × List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀))
  | 0, _, _, _, _, _, _ => (1, [])
  | dimFuel + 1, s', B', g, e, e_base, extraNZ =>
      let K' := B'.field eng.K₀
      let (h, u, v) := polyExtGcd K' g e
      let hHere := max (max (towerHeight eng.elemHeight B') (listHeightTower eng.elemHeight extraNZ))
        (max (max (polyHeightTower eng.elemHeight g) (polyHeightTower eng.elemHeight e))
             (max (polyHeightTower eng.elemHeight h)
                  (max (polyHeightTower eng.elemHeight u) (polyHeightTower eng.elemHeight v))))
      let recurseOn (cands : List (s'.Elem α₀)) :
          Nat × List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀)) :=
        concatWithH <|
          cands.map fun d =>
            let (hRecD, recDs) := recBase B' d
            let (hSub, subBranches) := concatWithH <|
              recDs.map fun ⟨s'', B'', nz''⟩ =>
                let (hRef, refs) := refineEval2Fuel eng recBase B' g e extraNZ
                  (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                let (hSub2, subBrs2) := concatWithH <|
                  refs.map fun ⟨_, B''', nz''', gD, eD⟩ =>
                    let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                    restrictAlgPolyZero eng recBase dimFuel B''' gD eD (e_base + M''') nz'''
                (max hRef hSub2, subBrs2)
            (max hRecD hSub, subBranches)
      if polyDeg K' h == 0 then
        let r := polyResultant K' g e
        let hRes := max hHere (elemHeightTower eng.elemHeight r)
        let (hOut, outBranches) := recurseOn (r :: elemDenoms eng.K₀ B' r)
        (max hRes hOut, outBranches)
      else
        let factors := sepDecompTower eng B' h
        let hFac := factors.foldl (fun acc (g', _) => max acc (polyHeightTower eng.elemHeight g')) hHere
        let mainBranches : List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀)) :=
          factors.map fun (g', fpow) =>
            let gDens := polyDenoms eng.K₀ B' g'
            ⟨.alg s', .alg B' g' (e_base + fpow), (gDens ++ extraNZ).map (B'.liftAlg eng.K₀)⟩
        let allGDens :=
          polyDenoms eng.K₀ B' h ++ polyDenoms eng.K₀ B' u ++ polyDenoms eng.K₀ B' v ++
          factors.flatMap fun (g', _) => polyDenoms eng.K₀ B' g'
        let (hDen, denBranches) := recurseOn allGDens
        (max hFac hDen, mainBranches ++ denBranches)

/-- Restrict a `BaseTower α₀ s` to the closed locus `e = 0` (`e : s.Elem α₀`), returning
`(threshold, branches)` where `branches` is a finite list of refined towers
`Σ s', BaseTower α₀ s' × List (s'.Elem α₀)` (each with `s'.dim < s.dim` when `e ≠ 0` in `K(B)`)
covering all points of `B` where `e` is defined and vanishes. Structurally recursive on `s` (`n`). -/
def restrictBaseTowerZero {α₀ : Type} (eng : TowerEngine α₀) :
    {n : Nat} → {s : TowerShape n} → (B : BaseTower α₀ s) → s.Elem α₀ →
    Nat × List (Σ s' : TowerShape n, BaseTower α₀ s' × List (s'.Elem α₀))
  | _, .base, .base, e =>
      (max 1 (eng.elemHeight e), if eng.K₀.isZero e then [⟨.base, .base, []⟩] else [])
  | _, .free s', .free B', e =>
      let K' := B'.field eng.K₀
      let numT := polyTrim K' e.num
      let (hR, res) := restrictFreePolyZero eng (restrictBaseTowerZero eng) (s'.dim + 1) (numT.length + 1)
        B' numT e.den 0 []
      (max (elemHeightTower eng.elemHeight e) hR, res)
  | _, .alg s', .alg B' g e_old, e =>
      let K' := B'.field eng.K₀
      let eT := polyTrim K' e
      let gDens := polyDenoms eng.K₀ B' g
      let hHere := max (max (towerHeight eng.elemHeight B') (polyHeightTower eng.elemHeight g))
        (max (elemHeightTower eng.elemHeight e) (listHeightTower eng.elemHeight gDens))
      if polyIsZero K' eT then
        (hHere, [⟨.alg s', .alg B' g e_old, []⟩])
      else
        let (hAlg, algRes) := restrictAlgPolyZero eng (restrictBaseTowerZero eng) (s'.dim + 1)
          B' g eT e_old gDens
        (max hHere hAlg, algRes)

/-! ## Section 5: Specializing a Stratum along a Tower Embedding -/

/-- Pull back a Galois cover `st` (on `B_src`) along a specialization to a new tower `B_dst`
(of the same height `n`), recursing on `dimFuel` whenever denominators or discriminant of
`sd.minpoly` vanish on a proper sublocus of `B_dst`. Returns `(threshold, strata)`. -/
def specializeStratumFuel {α₀ : Type} (eng : TowerEngine α₀) {n : Nat} :
    Nat → {s_dst : TowerShape n} → (B_dst : BaseTower α₀ s_dst) →
    List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)) →
    TowerStratum α₀ n → Nat × List (TowerStratum α₀ n)
  | 0, _, _, _, _ => (1, [])
  | dimFuel + 1, s_dst, B_dst, ancestors, st =>
      let K_dst := B_dst.field eng.K₀
      let hAnc := ancestors.foldl (fun acc anc => max acc (listHeightTower eng.elemHeight anc.2.2)) 1
      let hBase := max (max (towerHeight eng.elemHeight B_dst) hAnc) (towerStratumHeight eng.elemHeight st)
      let vars := st.tower.varsForSrc eng.K₀ eng.charP B_dst
      match evalAncestorsNZ eng B_dst ancestors, evalListInTower eng.K₀ B_dst vars st.nonzeros with
      | some (ancD, ancDens), some (nzD, den1) =>
          if ancD.any K_dst.isZero || nzD.any K_dst.isZero then (hBase, [])
          else if isTrivialTowerCover st then
            let coreTriv := ancD ++ ancDens ++ nzD ++ den1
            let badTriv := (coreTriv.flatMap (elemDenoms eng.K₀ B_dst)).filter fun b => !K_dst.isZero b
            let stTriv := trivialTowerStratum eng.K₀ B_dst (badTriv ++ coreTriv) (st.con.headD false)
            let hMain := max hBase (towerStratumHeight eng.elemHeight stTriv)
            let (hBad, badStrats) := concatWithH <|
              badTriv.map fun b =>
                let (hRecB, recBs) := restrictBaseTowerZero eng B_dst b
                let (hSub, subStrats) := concatWithH <|
                  recBs.map fun ⟨s'', B'', nz''⟩ =>
                    specializeStratumFuel eng dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors) st
                (max hRecB hSub, subStrats)
            (max hMain hBad, stTriv :: badStrats)
          else
            match evalPolyInTower eng.K₀ B_dst vars st.coverPoly with
            | none => (hBase, [])
            | some (covD, den2) =>
                let disc := polyResultant K_dst covD (polyDeriv K_dst covD)
                let hCov := max hBase (max (polyHeightTower eng.elemHeight covD)
                  (elemHeightTower eng.elemHeight disc))
                if polyDeg K_dst covD == 0 || K_dst.isZero disc then (hCov, [])
                else
                  let rec evalGals : List (Poly (st.shape.Elem α₀)) →
                      Option (List (Poly (s_dst.Elem α₀)) × List (s_dst.Elem α₀))
                    | [] => some ([], [])
                    | g :: gs =>
                        match evalPolyInTower eng.K₀ B_dst vars g, evalGals gs with
                        | some (gD, d1), some (gsD, d2) => some (gD :: gsD, d1 ++ d2)
                        | _, _ => none
                  match evalGals st.galElems with
                  | none => (hCov, [])
                  | some (galsD, den3) =>
                      let sd := eng.splitTower B_dst covD
                      let L := extField K_dst sd.minpoly
                      let covL := covD.map (polyC K_dst)
                      let hSD := max hCov (max (polyHeightTower eng.elemHeight sd.minpoly)
                        (max (polyListHeightTower eng.elemHeight sd.roots)
                             (polyListHeightTower eng.elemHeight sd.galElems)))
                      match sd.roots.find? fun r => L.isZero (polyEval L covL r) with
                      | none => (hSD, [])
                      | some α₁ =>
                          let conD := sd.galElems.map fun τ =>
                            let img := polyMod K_dst (polyComp K_dst α₁ τ) sd.minpoly
                            match (galsD.zipIdx).findSome? fun (g, idx) =>
                              if L.eq (polyMod K_dst (polyComp K_dst g α₁) sd.minpoly) img then some idx
                              else none with
                            | some i => st.con.getD i false
                            | none => false
                          let discSD := polyResultant K_dst sd.minpoly (polyDeriv K_dst sd.minpoly)
                          let coreNZ := disc :: (ancD ++ ancDens ++ nzD ++ den1 ++ den2 ++ den3)
                          let sdDens := polyDenoms eng.K₀ B_dst sd.minpoly ++
                            sd.galElems.flatMap (polyDenoms eng.K₀ B_dst) ++
                            sd.roots.flatMap (polyDenoms eng.K₀ B_dst) ++
                            coreNZ.flatMap (elemDenoms eng.K₀ B_dst) ++
                            polyDenoms eng.K₀ B_dst covD ++
                            galsD.flatMap (polyDenoms eng.K₀ B_dst)
                          let badSD := (discSD :: elemDenoms eng.K₀ B_dst discSD ++ sdDens).filter
                            fun b => !K_dst.isZero b
                          let stMain : TowerStratum α₀ n := {
                            shape := s_dst
                            tower := B_dst
                            nonzeros := badSD ++ coreNZ
                            coverPoly := sd.minpoly
                            galElems := sd.galElems
                            con := conD
                          }
                          let hMain := max hSD (max (elemHeightTower eng.elemHeight discSD)
                            (max (polyListHeightTower eng.elemHeight galsD)
                                 (towerStratumHeight eng.elemHeight stMain)))
                          let (hBad, badStrats) := concatWithH <|
                            badSD.map fun b =>
                              let (hRecB, recBs) := restrictBaseTowerZero eng B_dst b
                              let (hSub, subStrats) := concatWithH <|
                                recBs.map fun ⟨s'', B'', nz''⟩ =>
                                  specializeStratumFuel eng dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors) st
                              (max hRecB hSub, subStrats)
                          (max hMain hBad, stMain :: badStrats)
      | _, _ => (hBase, [])

def specializeStratum {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    {s_dst : TowerShape n} (B_dst : BaseTower α₀ s_dst)
    (extraNZ : List (s_dst.Elem α₀)) (st : TowerStratum α₀ n) :
    Nat × List (TowerStratum α₀ n) :=
  specializeStratumFuel eng (s_dst.dim + 1) B_dst [⟨s_dst, B_dst, extraNZ⟩] st

/-- Restrict a `TowerStratum α₀ n` to `e = 0`, returning `(threshold, strata)`. -/
def restrictStratumZero {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (st : TowerStratum α₀ n) (e : st.shape.Elem α₀) : Nat × List (TowerStratum α₀ n) :=
  let (hR, bs) := restrictBaseTowerZero eng st.tower e
  let (hS, sts) := concatWithH <| bs.map fun ⟨_, B', nz'⟩ => specializeStratum eng B' nz' st
  (max hR hS, sts)

/-! ## Section 6: Boolean Operations (`ofAtomEq`, `notStrat`, `andStrat`, `orStrat`) -/

def towerStratBot {α₀ : Type} (K₀ : CompField α₀) (n : Nat) : TowerStrat α₀ n :=
  { threshold := 1
    strata := [trivialTowerStratum K₀ (freeTower α₀ n) [] false] }

def towerStratTop {α₀ : Type} (K₀ : CompField α₀) (n : Nat) : TowerStrat α₀ n :=
  { threshold := 1
    strata := [trivialTowerStratum K₀ (freeTower α₀ n) [] true] }

/-- Atomic equality `t₁ = t₂` over `𝔸^n`: partitions `𝔸^n` into `V(t₁ - t₂)` (`true`) and
`D(t₁ - t₂)` (`false`). -/
def towerOfAtomEq {α₀ : Type} (eng : TowerEngine α₀) (n : Nat)
    (t₁ t₂ : RingTerm) : TowerStrat α₀ n :=
  let B := freeTower α₀ n
  let K := B.field eng.K₀
  let p := K.sub (B.evalTerm eng.K₀ t₁) (B.evalTerm eng.K₀ t₂)
  if K.isZero p then towerStratTop eng.K₀ n
  else
    let stNZ := trivialTowerStratum eng.K₀ B [p] false
    let (hZ, stZ) := restrictStratumZero eng (trivialTowerStratum eng.K₀ B [] true) p
    let allSt := stNZ :: stZ
    let h := allSt.foldl (fun acc st => max acc (towerStratumHeight eng.elemHeight st)) hZ
    { threshold := max h (elemHeightTower eng.elemHeight p), strata := allSt }

/-- Negation: complement `con` on every stratum. -/
def towerNotStrat {α₀ : Type} {n : Nat} (S : TowerStrat α₀ n) : TowerStrat α₀ n :=
  { threshold := S.threshold
    strata := S.strata.map fun st => { st with con := st.con.map (!·) } }

/-- Helper: restrict a single stratum `st` to `g(x_offset^{p^{e₂}}) = 0` (recursing on `dimFuel`
whenever denominators of `g` evaluated on `st.tower` vanish). -/
def restrictStratumByAlgEqFuel {α₀ : Type} (eng : TowerEngine α₀) {n k : Nat}
    {s₂' : TowerShape k} (B₂' : BaseTower α₀ s₂') (g : Poly (s₂'.Elem α₀)) (e₂ offset : Nat) :
    Nat → TowerStratum α₀ n → Nat × List (TowerStratum α₀ n)
  | 0, _ => (1, [])
  | dimFuel + 1, st =>
      let K := st.tower.field eng.K₀
      let p := eng.charP
      let M := if p == 0 then 0 else st.tower.maxFrobPow
      let tailVars := (st.tower.allVars eng.K₀).drop (offset + 1)
      let tailEd := st.tower.frobPows.drop (offset + 1)
      let vars :=
        if p == 0 then tailVars
        else ((tailVars.zip (tailEd.zip B₂'.frobPows)).map fun (w, (ed, es)) =>
          K.pow w (p ^ (M - ed + es)))
      match evalPolyInTower eng.K₀ st.tower vars g with
      | none => (1, [])
      | some (gD, dens) =>
          let w0 := st.tower.var eng.K₀ offset
          let ed0 := st.tower.frobPows.getD offset 0
          let v0 := if p == 0 then w0 else K.pow w0 (p ^ (M - ed0 + e₂))
          let val := polyEval K gD v0
          let badG := ((val :: dens).flatMap (elemDenoms eng.K₀ st.tower)).filter fun b => !K.isZero b
          let st' := { st with nonzeros := badG ++ dens ++ st.nonzeros }
          let (hR, res) := restrictStratumZero eng st' val
          let hMain := max (max hR (elemHeightTower eng.elemHeight val))
            (max (listHeightTower eng.elemHeight dens) (listHeightTower eng.elemHeight badG))
          let (hBad, badRes) := concatWithH <|
            badG.map fun b =>
              let (hB, bSts) := restrictStratumZero eng st b
              let (hSub, subSts) := concatWithH <|
                bSts.map (restrictStratumByAlgEqFuel eng B₂' g e₂ offset dimFuel)
              (max hB hSub, subSts)
          (max hMain hBad, res ++ badRes)

/-- Collect all `.alg` defining polynomials of a `BaseTower α₀ s` and restrict `sts` to them. -/
def restrictStrataByTowerEqs {α₀ : Type} (eng : TowerEngine α₀) {n : Nat} :
    {k : Nat} → {s₂ : TowerShape k} → BaseTower α₀ s₂ →
    Nat → List (TowerStratum α₀ n) → Nat × List (TowerStratum α₀ n)
  | _, .base, .base, _, sts => (1, sts)
  | _, .free _, .free B₂', offset, sts =>
      restrictStrataByTowerEqs eng B₂' (offset + 1) sts
  | _, .alg _, .alg B₂' g e₂, offset, sts =>
      let (h1, sts1) := restrictStrataByTowerEqs eng B₂' (offset + 1) sts
      let (h2, sts2) := concatWithH <|
        sts1.map fun st => restrictStratumByAlgEqFuel eng B₂' g e₂ offset (st.shape.dim + 1) st
      (max (max h1 h2) (polyHeightTower eng.elemHeight g), sts2)

/-- Combine two strata `st₁`, `st₂` on a common sub-tower `B` (carrying ancestor nonzeros),
recursing on `dimFuel` whenever denominators or discriminant of `sd.minpoly` vanish on a
proper sublocus of `B`. Returns `(threshold, strata)`. -/
def combineSameTowerFuel {α₀ : Type} (eng : TowerEngine α₀) (isAnd : Bool) {n : Nat} :
    Nat → TowerStratum α₀ n → TowerStratum α₀ n →
    {s : TowerShape n} → (B : BaseTower α₀ s) →
    List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)) →
    Nat × List (TowerStratum α₀ n)
  | 0, _, _, _, _, _ => (1, [])
  | dimFuel + 1, st₁, st₂, s, B, ancestors =>
      let K := B.field eng.K₀
      let op : Bool → Bool → Bool := if isAnd then (· && ·) else (· || ·)
      let hAnc := ancestors.foldl (fun acc anc => max acc (listHeightTower eng.elemHeight anc.2.2)) 1
      let hBase := max (max (towerHeight eng.elemHeight B) hAnc)
        (max (towerStratumHeight eng.elemHeight st₁) (towerStratumHeight eng.elemHeight st₂))
      let vars₁ := st₁.tower.varsForSrc eng.K₀ eng.charP B
      let vars₂ := st₂.tower.varsForSrc eng.K₀ eng.charP B
      let rec evalGals1 : List (Poly (st₁.shape.Elem α₀)) →
          Option (List (Poly (s.Elem α₀)) × List (s.Elem α₀))
        | [] => some ([], [])
        | g :: gs =>
            match evalPolyInTower eng.K₀ B vars₁ g, evalGals1 gs with
            | some (gD, dg), some (gsD, dgs) => some (gD :: gsD, dg ++ dgs)
            | _, _ => none
      let rec evalGals2 : List (Poly (st₂.shape.Elem α₀)) →
          Option (List (Poly (s.Elem α₀)) × List (s.Elem α₀))
        | [] => some ([], [])
        | g :: gs =>
            match evalPolyInTower eng.K₀ B vars₂ g, evalGals2 gs with
            | some (gD, dg), some (gsD, dgs) => some (gD :: gsD, dg ++ dgs)
            | _, _ => none
      match evalAncestorsNZ eng B ancestors,
            evalListInTower eng.K₀ B vars₁ st₁.nonzeros,
            evalListInTower eng.K₀ B vars₂ st₂.nonzeros with
      | some (ancD, ancDens), some (nz1D, dnz1), some (nz2D, dnz2) =>
          if ancD.any K.isZero || nz1D.any K.isZero || nz2D.any K.isZero then (hBase, [])
          else
            let recurseBad (cands : List (s.Elem α₀)) : Nat × List (TowerStratum α₀ n) :=
              concatWithH <|
                cands.map fun b =>
                  let (hRecB, recBs) := restrictBaseTowerZero eng B b
                  let (hSub, subStrats) := concatWithH <|
                    recBs.map fun ⟨s'', B'', nz''⟩ =>
                      combineSameTowerFuel eng isAnd dimFuel st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                  (max hRecB hSub, subStrats)
            let baseNZ := ancD ++ ancDens ++ nz1D ++ dnz1 ++ nz2D ++ dnz2
            if isTrivialTowerCover st₁ && isTrivialTowerCover st₂ then
              let badIn := (baseNZ.flatMap (elemDenoms eng.K₀ B)).filter fun b => !K.isZero b
              let stOut := trivialTowerStratum eng.K₀ B (badIn ++ baseNZ)
                (op (st₁.con.headD false) (st₂.con.headD false))
              let (hBad, badStrats) := recurseBad badIn
              (max (max hBase (towerStratumHeight eng.elemHeight stOut)) hBad, stOut :: badStrats)
            else if isTrivialTowerCover st₁ then
              match evalPolyInTower eng.K₀ B vars₂ st₂.coverPoly, evalGals2 st₂.galElems with
              | some (cov2D, dcov2), some (gals2D, dg2) =>
                  let disc2 := polyResultant K cov2D (polyDeriv K cov2D)
                  let hCov := max hBase (max (polyHeightTower eng.elemHeight cov2D)
                    (elemHeightTower eng.elemHeight disc2))
                  if polyDeg K cov2D == 0 || K.isZero disc2 then (hCov, [])
                  else
                    let sd := eng.splitTower B cov2D
                    let L := extField K sd.minpoly
                    let cov2L := cov2D.map (polyC K)
                    let hSD := max hCov (max (polyHeightTower eng.elemHeight sd.minpoly)
                      (max (polyListHeightTower eng.elemHeight sd.roots)
                           (polyListHeightTower eng.elemHeight sd.galElems)))
                    match sd.roots.find? fun r => L.isZero (polyEval L cov2L r) with
                    | none => (hSD, [])
                    | some α₂ =>
                        let b₁ := st₁.con.headD false
                        let conD := sd.galElems.map fun σ =>
                          let img2 := polyMod K (polyComp K α₂ σ) sd.minpoly
                          let idx2? := (gals2D.zipIdx).findSome? fun (g, idx) =>
                            if L.eq (polyMod K (polyComp K g α₂) sd.minpoly) img2 then some idx else none
                          op b₁ (match idx2? with | some i => st₂.con.getD i false | none => false)
                        let discSD := polyResultant K sd.minpoly (polyDeriv K sd.minpoly)
                        let coreNZ := disc2 :: (baseNZ ++ dcov2 ++ dg2)
                        let sdDens := polyDenoms eng.K₀ B sd.minpoly ++
                          sd.galElems.flatMap (polyDenoms eng.K₀ B) ++
                          sd.roots.flatMap (polyDenoms eng.K₀ B) ++
                          coreNZ.flatMap (elemDenoms eng.K₀ B) ++
                          polyDenoms eng.K₀ B cov2D ++
                          gals2D.flatMap (polyDenoms eng.K₀ B)
                        let badSD := (discSD :: elemDenoms eng.K₀ B discSD ++ sdDens).filter fun b => !K.isZero b
                        let stMain : TowerStratum α₀ n := {
                          shape := s, tower := B, nonzeros := badSD ++ coreNZ,
                          coverPoly := sd.minpoly, galElems := sd.galElems, con := conD
                        }
                        let hMain := max hSD (max (elemHeightTower eng.elemHeight discSD)
                          (max (polyListHeightTower eng.elemHeight gals2D)
                               (towerStratumHeight eng.elemHeight stMain)))
                        let (hBad, badStrats) := recurseBad badSD
                        (max hMain hBad, stMain :: badStrats)
              | _, _ => (hBase, [])
            else if isTrivialTowerCover st₂ then
              match evalPolyInTower eng.K₀ B vars₁ st₁.coverPoly, evalGals1 st₁.galElems with
              | some (cov1D, dcov1), some (gals1D, dg1) =>
                  let disc1 := polyResultant K cov1D (polyDeriv K cov1D)
                  let hCov := max hBase (max (polyHeightTower eng.elemHeight cov1D)
                    (elemHeightTower eng.elemHeight disc1))
                  if polyDeg K cov1D == 0 || K.isZero disc1 then (hCov, [])
                  else
                    let sd := eng.splitTower B cov1D
                    let L := extField K sd.minpoly
                    let cov1L := cov1D.map (polyC K)
                    let hSD := max hCov (max (polyHeightTower eng.elemHeight sd.minpoly)
                      (max (polyListHeightTower eng.elemHeight sd.roots)
                           (polyListHeightTower eng.elemHeight sd.galElems)))
                    match sd.roots.find? fun r => L.isZero (polyEval L cov1L r) with
                    | none => (hSD, [])
                    | some α₁ =>
                        let b₂ := st₂.con.headD false
                        let conD := sd.galElems.map fun σ =>
                          let img1 := polyMod K (polyComp K α₁ σ) sd.minpoly
                          let idx1? := (gals1D.zipIdx).findSome? fun (g, idx) =>
                            if L.eq (polyMod K (polyComp K g α₁) sd.minpoly) img1 then some idx else none
                          op (match idx1? with | some i => st₁.con.getD i false | none => false) b₂
                        let discSD := polyResultant K sd.minpoly (polyDeriv K sd.minpoly)
                        let coreNZ := disc1 :: (baseNZ ++ dcov1 ++ dg1)
                        let sdDens := polyDenoms eng.K₀ B sd.minpoly ++
                          sd.galElems.flatMap (polyDenoms eng.K₀ B) ++
                          sd.roots.flatMap (polyDenoms eng.K₀ B) ++
                          coreNZ.flatMap (elemDenoms eng.K₀ B) ++
                          polyDenoms eng.K₀ B cov1D ++
                          gals1D.flatMap (polyDenoms eng.K₀ B)
                        let badSD := (discSD :: elemDenoms eng.K₀ B discSD ++ sdDens).filter fun b => !K.isZero b
                        let stMain : TowerStratum α₀ n := {
                          shape := s, tower := B, nonzeros := badSD ++ coreNZ,
                          coverPoly := sd.minpoly, galElems := sd.galElems, con := conD
                        }
                        let hMain := max hSD (max (elemHeightTower eng.elemHeight discSD)
                          (max (polyListHeightTower eng.elemHeight gals1D)
                               (towerStratumHeight eng.elemHeight stMain)))
                        let (hBad, badStrats) := recurseBad badSD
                        (max hMain hBad, stMain :: badStrats)
              | _, _ => (hBase, [])
            else
              match evalPolyInTower eng.K₀ B vars₁ st₁.coverPoly, evalGals1 st₁.galElems,
                    evalPolyInTower eng.K₀ B vars₂ st₂.coverPoly, evalGals2 st₂.galElems with
              | some (cov1D, dcov1), some (gals1D, dg1), some (cov2D, dcov2), some (gals2D, dg2) =>
                  let disc1 := polyResultant K cov1D (polyDeriv K cov1D)
                  let disc2 := polyResultant K cov2D (polyDeriv K cov2D)
                  let hCov := max hBase (max (max (polyHeightTower eng.elemHeight cov1D)
                                                  (polyHeightTower eng.elemHeight cov2D))
                                             (max (elemHeightTower eng.elemHeight disc1)
                                                  (elemHeightTower eng.elemHeight disc2)))
                  if polyDeg K cov1D == 0 || K.isZero disc1 ||
                     polyDeg K cov2D == 0 || K.isZero disc2 then (hCov, [])
                  else
                    let prodF := polyMul K cov1D (polyDiv K cov2D (polyGcd K cov1D cov2D))
                    let sd := eng.splitTower B prodF
                    let L := extField K sd.minpoly
                    let f1L := cov1D.map (polyC K)
                    let f2L := cov2D.map (polyC K)
                    let hSD := max hCov (max (polyHeightTower eng.elemHeight sd.minpoly)
                      (max (polyListHeightTower eng.elemHeight sd.roots)
                           (polyListHeightTower eng.elemHeight sd.galElems)))
                    match sd.roots.find? (fun r => L.isZero (polyEval L f1L r)),
                          sd.roots.find? (fun r => L.isZero (polyEval L f2L r)) with
                    | some α₁, some α₂ =>
                        let con12 := sd.galElems.map fun σ =>
                          let img1 := polyMod K (polyComp K α₁ σ) sd.minpoly
                          let img2 := polyMod K (polyComp K α₂ σ) sd.minpoly
                          let idx1? := (gals1D.zipIdx).findSome? fun (g, idx) =>
                            if L.eq (polyMod K (polyComp K g α₁) sd.minpoly) img1 then some idx else none
                          let idx2? := (gals2D.zipIdx).findSome? fun (g, idx) =>
                            if L.eq (polyMod K (polyComp K g α₂) sd.minpoly) img2 then some idx else none
                          op (match idx1? with | some i => st₁.con.getD i false | none => false)
                             (match idx2? with | some i => st₂.con.getD i false | none => false)
                        let discSD := polyResultant K sd.minpoly (polyDeriv K sd.minpoly)
                        let coreNZ := disc1 :: disc2 :: (baseNZ ++ dcov1 ++ dg1 ++ dcov2 ++ dg2)
                        let sdDens := polyDenoms eng.K₀ B sd.minpoly ++
                          sd.galElems.flatMap (polyDenoms eng.K₀ B) ++
                          sd.roots.flatMap (polyDenoms eng.K₀ B) ++
                          coreNZ.flatMap (elemDenoms eng.K₀ B) ++
                          polyDenoms eng.K₀ B cov1D ++ polyDenoms eng.K₀ B cov2D ++
                          gals1D.flatMap (polyDenoms eng.K₀ B) ++ gals2D.flatMap (polyDenoms eng.K₀ B)
                        let badSD := (discSD :: elemDenoms eng.K₀ B discSD ++ sdDens).filter fun b => !K.isZero b
                        let stMain : TowerStratum α₀ n := {
                          shape := s, tower := B, nonzeros := badSD ++ coreNZ,
                          coverPoly := sd.minpoly, galElems := sd.galElems, con := con12
                        }
                        let hMain := max hSD (max (elemHeightTower eng.elemHeight discSD)
                          (max (max (polyListHeightTower eng.elemHeight gals1D)
                                    (polyListHeightTower eng.elemHeight gals2D))
                               (towerStratumHeight eng.elemHeight stMain)))
                        let (hBad, badStrats) := recurseBad badSD
                        (max hMain hBad, stMain :: badStrats)
                    | _, _ => (hSD, [])
              | _, _, _, _ => (hBase, [])
      | _, _, _ => (hBase, [])

/-- Intersect two strata `st₁` and `st₂` over `𝔸^n` and combine their conjugacy domains. -/
def intersectTowerStrata {α₀ : Type} (eng : TowerEngine α₀) (isAnd : Bool) {n : Nat}
    (st₁ st₂ : TowerStratum α₀ n) : Nat × List (TowerStratum α₀ n) :=
  let (hRef, refined) := restrictStrataByTowerEqs eng st₂.tower 0 [st₁]
  let (hOut, outSts) := concatWithH <|
    refined.map fun st =>
      combineSameTowerFuel eng isAnd (st.shape.dim + 1) st st₂ st.tower []
  (max hRef hOut, outSts)

def combineTowerStrat {α₀ : Type} (eng : TowerEngine α₀) (isAnd : Bool) {n : Nat}
    (S₁ S₂ : TowerStrat α₀ n) : TowerStrat α₀ n :=
  let (hAll, strata) := concatWithH <|
    S₁.strata.flatMap fun st₁ =>
      S₂.strata.map fun st₂ => intersectTowerStrata eng isAnd st₁ st₂
  let h := strata.foldl (fun acc st => max acc (towerStratumHeight eng.elemHeight st)) hAll
  { threshold := max (max S₁.threshold S₂.threshold) h, strata := strata }

def towerAndStrat {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (S₁ S₂ : TowerStrat α₀ n) : TowerStrat α₀ n :=
  combineTowerStrat eng true S₁ S₂

def towerOrStrat {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (S₁ S₂ : TowerStrat α₀ n) : TowerStrat α₀ n :=
  combineTowerStrat eng false S₁ S₂

/-! ## Section 7: Quantifier Elimination `towerElimEx` (Structurally Recursive on `dim`) -/

/-- Structural denominators of all algebraic minimal polynomials along a tower `B`. -/
def towerDenoms {α₀ : Type} (K₀ : CompField α₀) :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → List (s.Elem α₀)
  | _, .base, .base => []
  | _, .free _, .free B' => (towerDenoms K₀ B').map (B'.liftFree K₀)
  | _, .alg _, .alg B' g _ => (polyDenoms K₀ B' g ++ towerDenoms K₀ B').map (B'.liftAlg K₀)

/-- Expand `g(X)` to `g(X^k)` for `k ≥ 1` by inserting `k - 1` zeros between coefficients
(zero arithmetic operations, so every coefficient is either `K.zero` or a coefficient of `g`). -/
def polyExpandXPow {α : Type} (K : CompField α) (k : Nat) : Poly α → Poly α
  | [] => []
  | [c] => [c]
  | c :: rest => c :: List.replicate (k - 1) K.zero ++ polyExpandXPow K k rest

/-- Strata with `con = [false]` covering `𝔸^n \ dom(B)` (and vanishing locus of `towerDenoms`). -/
def complementBaseTower {α₀ : Type} (eng : TowerEngine α₀) :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → Nat × List (TowerStratum α₀ n)
  | _, .base, .base => (1, [])
  | _, .free _, .free B' =>
      let (h, sts) := complementBaseTower eng B'
      (h, sts.map fun st =>
        trivialTowerStratum eng.K₀ (.free st.tower) (st.nonzeros.map (st.tower.liftFree eng.K₀)) false)
  | _, .alg _, .alg B' g e =>
      let K' := B'.field eng.K₀
      let (hSub, subSts) := complementBaseTower eng B'
      let liftedSub := subSts.map fun st =>
        trivialTowerStratum eng.K₀ (.free st.tower) (st.nonzeros.map (st.tower.liftFree eng.K₀)) false
      let gPowNum := if eng.charP == 0 || e == 0 then g
        else polyExpandXPow K' (eng.charP ^ e) g
      let gPow : RatFuncPoly _ := { num := gPowNum, den := polyOne K' }
      let gDens := (polyDenoms eng.K₀ B' g).filter fun d => !K'.isZero d
      let stNeq := trivialTowerStratum eng.K₀ (.free B')
        (gPow :: gDens.map (B'.liftFree eng.K₀)) false
      let (hR, rSts) := concatWithH <| gDens.map fun d =>
        let (hd, bs) := restrictBaseTowerZero eng B' d
        (hd, bs.map fun ⟨_, B'', nz''⟩ =>
          trivialTowerStratum eng.K₀ (.free B'') (nz''.map (B''.liftFree eng.K₀)) false)
      let hAll := max (max hSub hR) (max (polyHeightTower eng.elemHeight g)
        (towerStratumHeight eng.elemHeight stNeq))
      (hAll, stNeq :: liftedSub ++ rSts)

/-- Extend a single stratum `st` (whose `nonzeros` contains `towerDenoms`) into a total
stratification of `𝔸^n` modeling `st.PointOn a ∧ st.Holds a`. -/
def extendToTotalStrat {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (st : TowerStratum α₀ n) (extraH : Nat) : TowerStrat α₀ n :=
  let (hComp, compSts) := complementBaseTower eng st.tower
  let K' := st.tower.field eng.K₀
  let nzAndDens := (st.nonzeros ++ st.nonzeros.flatMap (elemDenoms eng.K₀ st.tower)).filter
    fun u => !K'.isZero u
  let stFalse := trivialTowerStratum eng.K₀ st.tower [] false
  let (hZ, zSts) := concatWithH <| nzAndDens.map fun u => restrictStratumZero eng stFalse u
  let strata := st :: compSts ++ zSts
  let hSt := strata.foldl (fun acc s => max acc (towerStratumHeight eng.elemHeight s))
    (max (max extraH hComp) hZ)
  { threshold := hSt, strata := strata }

/-- Eliminate `∃ x_0` from a single `TowerStratum α₀ (n + 1)` using structural fuel `dimFuel`
(bounded by `st.shape.dim + 1`; every bad-locus recursive call strictly decreases `dim`!). -/
def elimExTowerStratumFuel {α₀ : Type} (eng : TowerEngine α₀) {n : Nat} :
    Nat → TowerStratum α₀ (n + 1) → TowerStrat α₀ n
  | 0, _ => towerStratBot eng.K₀ n
  | dimFuel + 1, st =>
      if !st.con.any id then
        towerStratBot eng.K₀ n
      else
        match st.shape, st.tower, st.nonzeros, st.coverPoly, st.galElems, st.con with
        | .alg s', .alg B' g e_old, nonzeros, coverPoly, galElems, con =>
            let K' := B'.field eng.K₀
            let discG := polyResultant K' g (polyDeriv K' g)
            -- Resultants of `g` with every `u ∈ nonzeros` (nonzero in `K(B')`):
            let resNZ := nonzeros.map fun u => polyResultant K' g u
            let badList0 := (discG :: elemDenoms eng.K₀ B' discG ++ resNZ ++
              resNZ.flatMap (elemDenoms eng.K₀ B') ++ polyDenoms eng.K₀ B' g ++
              nonzeros.flatMap (polyDenoms eng.K₀ B') ++ towerDenoms eng.K₀ B').filter
              fun b => !K'.isZero b
            let hBad0 := max (towerStratumHeight eng.elemHeight st)
              (max (elemHeightTower eng.elemHeight discG) (listHeightTower eng.elemHeight resNZ))
            -- Main open branch on `B'` (where all `badList` are nonzero):
            let (mainStrat, badSD) : TowerStrat α₀ n × List (s'.Elem α₀) :=
              if galElems.length ≤ 1 then
                -- Trivial cover (`Con = {1}`): `∃ x_0, g(x_0) = 0` iff `Frob` fixes a root of `g`!
                let sd := eng.splitTower B' g
                let L := extField K' sd.minpoly
                let con' := sd.galElems.map fun σ =>
                  sd.roots.any fun r => L.eq (polyMod K' (polyComp K' r σ) sd.minpoly) r
                let discSD := polyResultant K' sd.minpoly (polyDeriv K' sd.minpoly)
                let sdDens := polyDenoms eng.K₀ B' sd.minpoly ++
                  sd.galElems.flatMap (polyDenoms eng.K₀ B') ++
                  sd.roots.flatMap (polyDenoms eng.K₀ B')
                let badExtra := (discSD :: elemDenoms eng.K₀ B' discSD ++ sdDens).filter fun b => !K'.isZero b
                let stMain : TowerStratum α₀ n := {
                  shape := s', tower := B', nonzeros := badExtra ++ badList0,
                  coverPoly := sd.minpoly, galElems := sd.galElems, con := con'
                }
                let hM := max (max hBad0 (elemHeightTower eng.elemHeight discSD))
                  (max (polyListHeightTower eng.elemHeight sd.roots)
                       (towerStratumHeight eng.elemHeight stMain))
                (extendToTotalStrat eng stMain hM, badExtra)
              else
                let sdG := eng.splitTower B' g
                let L1 := extField K' sdG.minpoly
                let evalCovAt (r : Poly (s'.Elem α₀)) : Poly (Poly (s'.Elem α₀)) :=
                  coverPoly.map fun c => polyMod K' (polyComp K' c r) sdG.minpoly
                let prodCovL1 := sdG.roots.foldl
                  (fun acc r =>
                    let cov := evalCovAt r
                    polyMul L1 acc (polyDiv L1 cov (polyGcd L1 acc cov))) (polyOne L1)
                let prodCovK' : Poly (s'.Elem α₀) := prodCovL1.map fun c => polyCoeff K' c 0
                let compPoly := polyMul K' g (polyDiv K' prodCovK' (polyGcd K' g prodCovK'))
                let sd := eng.splitTower B' compPoly
                let L := extField K' sd.minpoly
                let gL := g.map (polyC K')
                let rootsG := sd.roots.filter fun r => L.isZero (polyEval L gL r)
                let con' := sd.galElems.map fun σ =>
                  rootsG.any fun r =>
                    if !L.eq (polyMod K' (polyComp K' r σ) sd.minpoly) r then false
                    else
                      let covAtR : Poly (Poly (s'.Elem α₀)) :=
                        coverPoly.map fun c => polyMod K' (polyComp K' c r) sd.minpoly
                      match sd.roots.find? fun θ => L.isZero (polyEval L covAtR θ) with
                      | none => false
                      | some θ =>
                          let imgθ := polyMod K' (polyComp K' θ σ) sd.minpoly
                          let idx? := (galElems.zipIdx).findSome? fun (γ, idx) =>
                            let γAtR : Poly (Poly (s'.Elem α₀)) :=
                              γ.map fun c => polyMod K' (polyComp K' c r) sd.minpoly
                            let γθ := polyEval L γAtR θ
                            if L.eq γθ imgθ then some idx else none
                          match idx? with
                          | some i => con.getD i false
                          | none => false
                let discSD := polyResultant K' sd.minpoly (polyDeriv K' sd.minpoly)
                let discComp := polyResultant K' compPoly (polyDeriv K' compPoly)
                let sdDens := polyDenoms eng.K₀ B' sd.minpoly ++
                  sd.galElems.flatMap (polyDenoms eng.K₀ B') ++
                  sd.roots.flatMap (polyDenoms eng.K₀ B') ++
                  polyDenoms eng.K₀ B' compPoly ++
                  coverPoly.flatMap (polyDenoms eng.K₀ B') ++
                  galElems.flatMap (fun γ => γ.flatMap (polyDenoms eng.K₀ B'))
                let badExtra := (discSD :: discComp ::
                  elemDenoms eng.K₀ B' discSD ++ elemDenoms eng.K₀ B' discComp ++ sdDens).filter
                  fun b => !K'.isZero b
                let stMain : TowerStratum α₀ n := {
                  shape := s', tower := B', nonzeros := badExtra ++ badList0,
                  coverPoly := sd.minpoly, galElems := sd.galElems, con := con'
                }
                let hM := max (max hBad0 (max (elemHeightTower eng.elemHeight discSD)
                    (max (elemHeightTower eng.elemHeight discComp) (polyHeightTower eng.elemHeight compPoly))))
                  (max (polyListHeightTower eng.elemHeight sd.roots)
                       (towerStratumHeight eng.elemHeight stMain))
                (extendToTotalStrat eng stMain hM, badExtra)
            let badList := badSD ++ badList0
            -- Bad-locus branches: restrict `B'` to `b = 0` (`b ∈ badList`) and recurse (dim drops!):
            let (hBadAll, badStrats) := concatWithH <|
              badList.map fun b =>
                let (hR, recBs) := restrictBaseTowerZero eng B' b
                let (hS, sStrats) := concatWithH <|
                  recBs.map fun ⟨_, B'', nz''⟩ =>
                    let vars'' := B'.varsForSrc eng.K₀ eng.charP B''
                    let M'' := if eng.charP == 0 then 0 else B''.maxFrobPow
                    match evalPolyInTower eng.K₀ B'' vars'' g with
                    | none => (1, [])
                    | some (gD, dg) =>
                        concatWithH <|
                          (sepDecompTower eng B'' gD).map fun (g', fpow) =>
                            let (hSp, spSts) := specializeStratum eng (.alg B'' g' (e_old + M'' + fpow))
                              ((nz'' ++ dg).map (B''.liftAlg eng.K₀)) st
                            (max hSp (polyHeightTower eng.elemHeight g'),
                              spSts.map fun stSpec => elimExTowerStratumFuel eng dimFuel stSpec)
                (max hR hS, sStrats)
            let out := badStrats.foldl (towerOrStrat eng) mainStrat
            { out with threshold := max out.threshold hBadAll }
        | .free s', .free B', nonzeros, coverPoly, galElems, con =>
            let K' := B'.field eng.K₀
            if galElems.length ≤ 1 then
              -- Trivial cover (`Con = {1}`): `∃ x_0, ∀ u ∈ nonzeros, u.num(x_0) ≠ 0 ∧ u.den(x_0) ≠ 0`.
              let nzDens := nonzeros.flatMap fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den
              let badLCs := (nonzeros.flatMap (fun u => [polyLC K' u.num, polyLC K' u.den]) ++ nzDens ++
                towerDenoms eng.K₀ B').filter fun c => !K'.isZero c
              let degSum := nonzeros.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) 0
              let stMain : TowerStratum α₀ n :=
                trivialTowerStratum eng.K₀ B' badLCs true
              let mainStrat : TowerStrat α₀ n :=
                extendToTotalStrat eng stMain (max (degSum + 1) (towerStratumHeight eng.elemHeight st))
              let (hBadAll, badStrats) := concatWithH <|
                badLCs.map fun b =>
                  let (hR, recBs) := restrictBaseTowerZero eng B' b
                  let (hS, sStrats) := concatWithH <|
                    recBs.map fun ⟨_, B'', nz''⟩ =>
                      let (hSp, spSts) := specializeStratum eng (.free B'') (nz''.map (B''.liftFree eng.K₀)) st
                      (hSp, spSts.map fun stSpec => elimExTowerStratumFuel eng dimFuel stSpec)
                  (max hR hS, sStrats)
              let out := badStrats.foldl (towerOrStrat eng) mainStrat
              { out with threshold := max out.threshold hBadAll }
            else
              -- Nontrivial cover over `K(B')(x_0)`: geometric factorization + Ostrowski + Chebotarev!
              let covTrim := polyTrim (ratFuncField K') coverPoly
              let gs := eng.geomSplit B' covTrim
              let L0 := extField K' gs.minpoly
              let df := polyDeg (ratFuncField K') covTrim
              let Fbiv := rfClearDenom K' covTrim
              let D := Fbiv.getLastD (polyOne K')
              let FmonK : Poly (Poly (s'.Elem α₀)) :=
                (Fbiv.zipIdx).map fun (c, j) =>
                  if j == df then polyOne K' else polyMul K' c (polyPow K' D (df - 1 - j))
              let dFmon := FmonK.foldl (fun acc c => max acc (polyDeg K' c)) 1
              let dG := max dFmon (gs.geomFactors.foldl
                (fun acc G => max acc (G.foldl (fun a2 c => max a2 (polyDeg L0 c)) 0)) 1)
              let cGal : Poly (s'.Elem α₀) :=
                galElems.foldl (fun acc γ =>
                  γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
              let maxGalNum := galElems.foldl (fun acc γ =>
                max acc (γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0)) 0
              let W_G := polyDeg K' cGal + maxGalNum + df * dG + 1
              let discCov := polyResultant (ratFuncField K') covTrim (polyDeriv (ratFuncField K') covTrim)
              let dBad := nonzeros.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) 0 +
                polyDeg K' D + polyDeg K' discCov.num + polyDeg K' discCov.den + polyDeg K' cGal + 1
              let chebBound := towerChebotarevBound df dG W_G dBad
              let D_a0 := polyEval L0 (D.map (polyC K')) gs.basePt
              -- Project `con ⊆ Gal(L/K(B')(x_0))` to `Gal(L0/K(B'))` via action on `G₁` at `x_0 = a₀`:
              let con' : List Bool :=
                match gs.geomFactors.head? with
                | none => gs.galElems.map fun _ => false
                | some G1 =>
                    -- Evaluate `G1` at `x_0 = gs.basePt` in `L0`:
                    let G1_a0 := rfEvalBase L0 G1 gs.basePt
                    let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
                    let D_a0_inv := L0.inv D_a0
                    -- Evaluate each `σ ∈ galElems` at `x_0 = gs.basePt` (cancelling `gcd(num, den)` first):
                    let activeGals := (galElems.zip con).filterMap fun (γ, b) =>
                      if b then some γ else none
                    let evalGalAtA0 (γ : Poly (RatFuncPoly (s'.Elem α₀))) : Poly (Poly (s'.Elem α₀)) :=
                      γ.map fun rf =>
                        let g := polyGcd K' rf.num rf.den
                        let num' := if polyDeg K' g == 0 then rf.num else polyDiv K' rf.num g
                        let den' := if polyDeg K' g == 0 then rf.den else polyDiv K' rf.den g
                        let nv := polyEval L0 (num'.map (polyC K')) gs.basePt
                        let dv := polyEval L0 (den'.map (polyC K')) gs.basePt
                        L0.mul nv (L0.inv dv)
                    gs.galElems.map fun τ =>
                      -- Check if `∃ γ ∈ Con`, `τ(R1)` matches `γ(R1)` (i.e. `τ(r1) ∈ γ(R1)`):
                      match R1.head? with
                      | none => false
                      | some r1 =>
                          activeGals.any fun γ =>
                            let γ_a0 := evalGalAtA0 γ
                            -- `r1 = D(a₀) * z1`, so `γ` sends `r1` to `D(a₀) * γ_a0(z1)`:
                            let z1 := L0.mul D_a0_inv r1
                            let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                            -- `τ` and `γ` agree on the constant field iff `τ(G1)` has `γr1` as a root at `a₀`:
                            let τG1 := bivGalApply K' gs.minpoly τ G1
                            let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                            L0.isZero (polyEval L0 τG1_a0 γr1)
              -- Bad locus in `K(B')`: norms of Ostrowski witnesses, `D(a₀)`, `lc(D)`, `lc(discCov)`,
              -- `lc(cGal)`, `lc(nonzeros)`, discriminant of `gs.minpoly`, and structural denominators:
              let witNorms := gs.witnesses.map fun w => polyResultant K' gs.minpoly w
              let da0Norm := polyResultant K' gs.minpoly D_a0
              let FmonL := FmonK.map fun cX => cX.map (polyC K')
              let Fmon_a0 := rfEvalBase L0 FmonL gs.basePt
              let discFa0 := polyResultant L0 Fmon_a0 (polyDeriv L0 Fmon_a0)
              let discFa0Norm := polyResultant K' gs.minpoly discFa0
              let nzLCs := nonzeros.flatMap fun u => [polyLC K' u.num, polyLC K' u.den]
              let discGS := polyResultant K' gs.minpoly (polyDeriv K' gs.minpoly)
              let gsDens := polyDenoms eng.K₀ B' gs.minpoly ++
                gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
                polyDenoms eng.K₀ B' gs.basePt ++
                gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
                gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
                gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
                nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
                coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
                galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
                polyDenoms eng.K₀ B' D ++
                polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
                polyDenoms eng.K₀ B' cGal
              let badList := (discGS :: da0Norm :: discFa0Norm ::
                polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
                elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
                elemDenoms eng.K₀ B' discFa0Norm ++
                witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++ gsDens ++
                towerDenoms eng.K₀ B').filter
                fun c => !K'.isZero c
              let stMain : TowerStratum α₀ n := {
                shape := s', tower := B', nonzeros := badList,
                coverPoly := gs.minpoly, galElems := gs.galElems, con := con'
              }
              let hGS1 := max (max (towerStratumHeight eng.elemHeight st) (elemHeightTower eng.elemHeight discGS))
                (max (max (polyHeightTower eng.elemHeight gs.basePt) (polyListHeightTower eng.elemHeight gs.rootsW))
                     (max (polyListHeightTower eng.elemHeight gs.witnesses) (listHeightTower eng.elemHeight witNorms)))
              let hGS2 := max (max (max (elemHeightTower eng.elemHeight da0Norm) (elemHeightTower eng.elemHeight discFa0Norm))
                                   (max (polyHeightTower eng.elemHeight cGal) (polyHeightTower eng.elemHeight D)))
                (max (max (polyHeightTower eng.elemHeight discCov.num) (polyHeightTower eng.elemHeight discCov.den))
                     (max (polyHeightTower eng.elemHeight gs.minpoly) (polyListHeightTower eng.elemHeight gs.galElems)))
              let hGF := gs.geomFactors.foldl
                (fun acc G => max acc (G.foldl (fun a2 p => max a2 (polyListHeightTower eng.elemHeight p)) 1)) 1
              let hGS := max (max hGS1 hGS2) hGF
              let mainStrat : TowerStrat α₀ n :=
                extendToTotalStrat eng stMain (max chebBound hGS)
              let (hBadAll, badStrats) := concatWithH <|
                badList.map fun b =>
                  let (hR, recBs) := restrictBaseTowerZero eng B' b
                  let (hS, sStrats) := concatWithH <|
                    recBs.map fun ⟨_, B'', nz''⟩ =>
                      let (hSp, spSts) := specializeStratum eng (.free B'') (nz''.map (B''.liftFree eng.K₀)) st
                      (hSp, spSts.map fun stSpec => elimExTowerStratumFuel eng dimFuel stSpec)
                  (max hR hS, sStrats)
              let out := badStrats.foldl (towerOrStrat eng) mainStrat
              { out with threshold := max out.threshold hBadAll }

/-- Eliminate `∃ x_0` from a `TowerStrat α₀ (n + 1)` by taking the disjunction over all strata. -/
def towerElimEx {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (S : TowerStrat α₀ (n + 1)) : TowerStrat α₀ n :=
  let results := S.strata.map fun st => elimExTowerStratumFuel eng (st.shape.dim + 1) st
  let combined := results.foldl (towerOrStrat eng) (towerStratBot eng.K₀ n)
  { combined with threshold := max S.threshold combined.threshold }

/-! ## Section 8: Formula Stratification & Base Decision (`n = 0`) -/

/-- Stratify any `RingForm` with `n` free de Bruijn variables into a `TowerStrat α₀ n`. -/
def towerStratify {α₀ : Type} (eng : TowerEngine α₀) : (n : Nat) → RingForm → TowerStrat α₀ n
  | n, .bot => towerStratBot eng.K₀ n
  | n, .top => towerStratTop eng.K₀ n
  | n, .eq t₁ t₂ => towerOfAtomEq eng n t₁ t₂
  | n, .not φ => towerNotStrat (towerStratify eng n φ)
  | n, .and φ ψ => towerAndStrat eng (towerStratify eng n φ) (towerStratify eng n ψ)
  | n, .or φ ψ => towerOrStrat eng (towerStratify eng n φ) (towerStratify eng n ψ)
  | n, .ex φ => towerElimEx eng (towerStratify eng (n + 1) φ)
  | n, .all φ => towerNotStrat (towerElimEx eng (towerNotStrat (towerStratify eng (n + 1) φ)))

/-- Decide whether a closed (`n = 0`) `TowerStrat α₀ 0` holds for all large finite fields:
every stratum's conjugacy domain must be the ENTIRE Galois group! -/
def towerDecideStrat0 {α₀ : Type} (S : TowerStrat α₀ 0) : Bool :=
  S.strata.all fun st => st.con.all id

/-! ## Section 9: Characteristic-0 `TowerEngine RatQ` (`engineQ`) -/

/-- Geometric factorization over `K(B)(X)` for characteristic-0 `BaseTowerQ s`. -/
def geomSplitQ {n : Nat} {s : TowerShape n} (B : BaseTowerQ s)
    (coverPoly : Poly (RatFuncPoly (s.Elem RatQ))) : GeomSplitData (s.Elem RatQ) :=
  let K := B.field
  let RF := ratFuncField K
  let sf := polyTrim RF coverPoly
  let df := polyDeg RF sf
  let Fbiv := rfClearDenom K sf
  let maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
  let a₀Nat := rfFindGoodBasePtAux K Fbiv df (2 * df * (maxDegX + 1) + 4) 0
  let a₀ := K.ofNat a₀Nat
  let fa := rfEvalBase K Fbiv a₀
  let sd := B.split fa
  let L := extField K sd.minpoly
  let D := Fbiv.getLastD (polyOne K)
  let FmonK : Poly (Poly (s.Elem RatQ)) :=
    (Fbiv.zipIdx).map fun (c, j) =>
      if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
  let D_a₀ := polyEval K D a₀
  let rootsW := sd.roots.map fun r => L.mul (polyC K D_a₀) r
  let FmonL := FmonK.map fun cX => cX.map (polyC K)
  let geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
  let witnesses := match geomFactors.head? with
    | some G1 => ostrowskiWitnesses L G1 (polyC K a₀) rootsW
    | none => []
  { basePt := polyC K a₀
    minpoly := sd.minpoly
    galElems := sd.galElems
    rootsW := rootsW
    geomFactors := geomFactors
    witnesses := witnesses }

/-- Characteristic-0 `TowerEngine RatQ` over `ℚ`. -/
def engineQ : TowerEngine RatQ where
  K₀ := ratField
  charP := 0
  elemHeight q := max q.num.natAbs q.den
  factorTower B := BaseTowerQ.factor B
  splitTower B := BaseTowerQ.split B
  geomSplit B := geomSplitQ B

end FODecide.FinFields
