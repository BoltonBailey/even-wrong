/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsCharP

/-!
# Complete Quantifier Elimination & Decision Procedure (`FinFieldsTowerElim`, Pure `Init`)

Defines `elimExAlgBadBranchFuel`, `elimExTowerStratumFuel'`, `towerElimEx'`, `towerStratify'`,
`decideFinFieldsCharP'`, and `decideFinFieldsTower'` — refining the `.alg` bad-locus branch of
`elimExTowerStratumFuel` so that any vanishing structural denominators of `sepDecompTower` factors
are recursively restricted (ensuring full covering even at singular points of algebraic towers).

Pure `Init` and structurally recursive so `decide +kernel` reduces cleanly.
-/

@[expose] public section

namespace FODecide.FinFields

/-- Auxiliary for the `.alg` bad-locus branch of `elimExTowerStratumFuel'`: given a sub-tower
`(B'', ancestors)` of `B'` with `s''.dim < subFuel`, evaluates `g` in `B''`, separates its factors
via `sepDecompTower`, specializes `st` to each factor, and recurses on `subFuel` whenever any
denominator of a factor or ancestor vanishes. -/
def elimExAlgBadBranchFuel {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (elimRec : TowerStratum α₀ (n + 1) → TowerStrat α₀ n)
    {s' : TowerShape n} (B' : BaseTower α₀ s') (g : Poly (s'.Elem α₀)) (e_old : Nat)
    (st : TowerStratum α₀ (n + 1)) :
    Nat → {s'' : TowerShape n} → (B'' : BaseTower α₀ s'') →
    List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)) →
    Nat × List (TowerStrat α₀ n)
  | 0, _, _, _ => (1, [])
  | subFuel + 1, _, B'', ancestors =>
      let K'' := B''.field eng.K₀
      let vars'' := B'.varsForSrc eng.K₀ eng.charP B''
      let M'' := if eng.charP == 0 then 0 else B''.maxFrobPow
      match evalPolyInTower eng.K₀ B'' vars'' g, evalAncestorsNZ eng B'' ancestors with
      | some (gD, dg), some (ancD, dAnc) =>
          if ancD.any K''.isZero || polyIsZero K'' gD then (1, [])
          else
            let facs := sepDecompTower eng B'' gD
            let coreNZ := ancD ++ dg ++ dAnc
            let facDens := (facs.flatMap (fun (g', _) => polyDenoms eng.K₀ B'' g') ++
              polyDenoms eng.K₀ B'' gD ++
              coreNZ.flatMap (elemDenoms eng.K₀ B'')).filter fun d => !K''.isZero d
            let hHere := max (max (towerHeight eng.elemHeight B'') (max (polyHeightTower eng.elemHeight g) (polyHeightTower eng.elemHeight gD)))
              (max (max (listHeightTower eng.elemHeight facDens) (ancestorsHeight eng.elemHeight ancestors))
                (max (listHeightTower eng.elemHeight coreNZ)
                  (facs.foldl (fun acc (g', _) => max acc (polyHeightTower eng.elemHeight g')) 1)))
            let (hMain, mainStrats) := concatWithH <|
              facs.map fun (g', fpow) =>
                let (hSp, spSts) := specializeStratum eng (.alg B'' g' (e_old + M'' + fpow))
                  ((facDens ++ coreNZ).map (B''.liftAlg eng.K₀)) st
                (max hSp (polyHeightTower eng.elemHeight g'), spSts.map elimRec)
            let (hBad, badStrats) := concatWithH <|
              facDens.map fun d =>
                let (hR, recDs) := restrictBaseTowerZero eng B'' d
                let (hS, subStrats) := concatWithH <|
                  recDs.map fun ⟨s''', B''', nz'''⟩ =>
                    elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel B'''
                      (⟨s''', B''', nz'''⟩ :: ancestors)
                (max hR hS, subStrats)
            (max (max hHere hMain) hBad, mainStrats ++ badStrats)
      | _, _ => (1, [])

/-- Eliminate `∃ x_0` from a single `TowerStratum α₀ (n + 1)` using structural fuel `dimFuel`
(bounded by `st.shape.dim + 1`; every bad-locus recursive call strictly decreases `dim`). -/
def elimExTowerStratumFuel' {α₀ : Type} (eng : TowerEngine α₀) {n : Nat} :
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
            let resNZ := nonzeros.map fun u => polyResultant K' g u
            let badList0 := (discG :: elemDenoms eng.K₀ B' discG ++ resNZ ++
              resNZ.flatMap (elemDenoms eng.K₀ B') ++ polyDenoms eng.K₀ B' g ++
              nonzeros.flatMap (polyDenoms eng.K₀ B') ++ towerDenoms eng.K₀ B').filter
              fun b => !K'.isZero b
            let hBad0 := max (towerStratumHeight eng.elemHeight st)
              (max (elemHeightTower eng.elemHeight discG) (listHeightTower eng.elemHeight resNZ))
            let (mainStrat, badSD) : TowerStrat α₀ n × List (s'.Elem α₀) :=
              if galElems.length ≤ 1 then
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
            let (hBadAll, badStrats) := concatWithH <|
              badList.map fun b =>
                let (hR, recBs) := restrictBaseTowerZero eng B' b
                let (hS, sStrats) := concatWithH <|
                  recBs.map fun ⟨s'', B'', nz''⟩ =>
                    elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                      (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                (max hR hS, sStrats)
            let out := badStrats.foldl (towerOrStrat eng) mainStrat
            { out with threshold := max out.threshold hBadAll }
        | .free s', .free B', nonzeros, coverPoly, galElems, con =>
            let K' := B'.field eng.K₀
            if galElems.length ≤ 1 then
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
                      (hSp, spSts.map fun stSpec => elimExTowerStratumFuel' eng dimFuel stSpec)
                  (max hR hS, sStrats)
              let out := badStrats.foldl (towerOrStrat eng) mainStrat
              { out with threshold := max out.threshold hBadAll }
            else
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
              let con' : List Bool :=
                match gs.geomFactors.head? with
                | none => gs.galElems.map fun _ => false
                | some G1 =>
                    let G1_a0 := rfEvalBase L0 G1 gs.basePt
                    let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
                    let D_a0_inv := L0.inv D_a0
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
                      match R1.head? with
                      | none => false
                      | some r1 =>
                          activeGals.any fun γ =>
                            let γ_a0 := evalGalAtA0 γ
                            let z1 := L0.mul D_a0_inv r1
                            let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                            let τG1 := bivGalApply K' gs.minpoly τ G1
                            let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                            L0.isZero (polyEval L0 τG1_a0 γr1)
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
                      (hSp, spSts.map fun stSpec => elimExTowerStratumFuel' eng dimFuel stSpec)
                  (max hR hS, sStrats)
              let out := badStrats.foldl (towerOrStrat eng) mainStrat
              { out with threshold := max out.threshold hBadAll }

/-- Eliminate `∃ x_0` from a `TowerStrat α₀ (n + 1)` by taking the disjunction over all strata. -/
def towerElimEx' {α₀ : Type} (eng : TowerEngine α₀) {n : Nat}
    (S : TowerStrat α₀ (n + 1)) : TowerStrat α₀ n :=
  let results := S.strata.map fun st => elimExTowerStratumFuel' eng (st.shape.dim + 1) st
  let combined := results.foldl (towerOrStrat eng) (towerStratBot eng.K₀ n)
  { combined with threshold := max S.threshold combined.threshold }

/-- Stratify any `RingForm` with `n` free de Bruijn variables into a `TowerStrat α₀ n`. -/
def towerStratify' {α₀ : Type} (eng : TowerEngine α₀) : (n : Nat) → RingForm → TowerStrat α₀ n
  | n, .bot => towerStratBot eng.K₀ n
  | n, .top => towerStratTop eng.K₀ n
  | n, .eq t₁ t₂ => towerOfAtomEq eng n t₁ t₂
  | n, .not φ => towerNotStrat (towerStratify' eng n φ)
  | n, .and φ ψ => towerAndStrat eng (towerStratify' eng n φ) (towerStratify' eng n ψ)
  | n, .or φ ψ => towerOrStrat eng (towerStratify' eng n φ) (towerStratify' eng n ψ)
  | n, .ex φ => towerElimEx' eng (towerStratify' eng (n + 1) φ)
  | n, .all φ => towerNotStrat (towerElimEx' eng (towerNotStrat (towerStratify' eng (n + 1) φ)))

/-- Fixed-characteristic `TowerEngine Nat` over `𝔽_p` with unit element height (`1`). -/
def engineFp1 (p : Nat) : TowerEngine Nat :=
  { engineFp p with elemHeight := fun _ => 1 }

/-- Decide `∀ k ≥ 1, 𝔽_{p^k} ⊨ φ` for a fixed prime `p`. -/
def decideFinFieldsCharP' (p : Nat) (φ : RingForm) : Bool :=
  let Sp := towerStratify' (engineFp1 p) 0 φ
  towerDecideStrat0 Sp && checkPrimePowersUpToFuel p Sp.threshold φ (Sp.threshold + 1) 1 p

/-- **Complete Computable Decision Procedure for the Theory of Finite Fields** (Ax 1968). -/
def decideFinFieldsTower' (φ : RingForm) : Bool :=
  let S0 := towerStratify' engineQ 0 φ
  towerDecideStrat0 S0 &&
  ((List.range (S0.threshold + 1)).all fun p =>
    if isPrimeBool p then decideFinFieldsCharP' p φ else true) &&
  checkAllFinFieldsUpTo S0.threshold φ

end FODecide.FinFields
