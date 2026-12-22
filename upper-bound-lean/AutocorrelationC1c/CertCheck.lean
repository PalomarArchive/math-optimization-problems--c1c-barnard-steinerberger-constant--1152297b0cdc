module

public import AutocorrelationC1c.TrigCore
public import AutocorrelationC1c.TrigData
public import AutocorrelationC1c.BernsteinCert
public import AutocorrelationC1c.CertData

@[expose] public section

namespace AutocorrelationC1c


def polyAddLinearInt (cs : List Int) (sc c0 c1 : Int) : List Int :=
  polyAddInt (polyScaleInt sc cs) [c0, c1]

theorem lcm36_div_cert :
    ((List.range 37).all fun j => decide (Nat.choose 36 j ∣ lcm36)) = true := by
  decide +kernel

theorem lcm36_div (j : Nat) (hj : j ≤ 36) : Nat.choose 36 j ∣ lcm36 := by
  have h := List.all_eq_true.mp lcm36_div_cert j (List.mem_range.mpr (by omega))
  exact decide_eq_true_eq.mp h

theorem lcm36_pos : 0 < lcm36 := by decide

theorem deltaHi_bracket_cert :
    deltaLoCapS * (100000000 * 44939095 * trigScale) ≤
      ((100000000 - 2 * 41075343) * 44939095 * trigScale + 2 * 41075343 * ((rotTable 1).2 + 9) * 10000000) * certScale ∧
    ((100000000 - 2 * 41075343) * 44939095 * trigScale + 2 * 41075343 * ((rotTable 1).2 + 9) * 10000000) * certScale ≤
      deltaHiCapS * (100000000 * 44939095 * trigScale) := by
  decide +kernel

def checkScalarTrigEntry (e : Nat × Int × Int × Int × Nat) : Bool :=
  let kind := e.1
  let p := e.2.1
  let qd := e.2.2.1
  let valS := e.2.2.2.1
  let k := e.2.2.2.2
  decide (0 ≤ p) && decide (0 < qd) && decide (0 < valS) &&
  (if kind == 0 then
    decide (cosTaylorNum (2 * k) p qd * certScale ≤ (certScale - valS) * cosTaylorDen (2 * k) qd)
   else if kind == 1 then
    decide ((valS - certScale) * cosTaylorDen (2 * k + 1) qd ≤ cosTaylorNum (2 * k + 1) p qd * certScale)
   else false)

theorem scalarTrigTable_cert :
    scalarTrigTable.all checkScalarTrigEntry = true := by
  decide +kernel

def checkTrigLookup (tid kind : Nat) (zN zD valS : Int) : Bool :=
  decide (tid < scalarTrigTable.length) && decide (0 < zD) && decide (0 ≤ zN) &&
  let e := scalarTrigTable.getD tid (2, 0, 1, 0, 0)
  decide (e.1 == kind) && decide (e.2.2.2.1 == valS) &&
  decide (e.2.1 * (10000000 * zD) == e.2.2.1 * (44939095 * zN))

def checkKernelAll : Bool :=
  let km := chebToMonoInt kernelPInts
  let sumP := (List.range 37).foldl (fun acc j => acc + kernelPInts.getD j 0) 0
  let sumCurv := (List.range 37).foldl (fun acc j => acc + kernelPInts.getD j 0 * ((j : Int) * (j : Int))) 0
  let sumU := kernelPInts.getD 0 0 * certScale +
    (List.range 35).foldl (fun acc i => acc + kernelPInts.getD (i + 2) 0 * capInt (i + 2)) 0
  let kmS1 := polyAddLinearInt km 1 (-(44 * kerScale / 100)) 0
  let kmS2 := polyAddLinearInt km 1 (-(95 * kerScale / 1000)) 0
  decide (kernelPInts.length == 37) &&
  decide (km.length == 37) &&
  kernelPInts.all (fun z => decide (0 ≤ z)) &&
  decide (sumP == kerScale) &&
  decide (sumCurv * (44939095 * 44939095) ≤ 85 * kerScale * (10000000 * 10000000)) &&
  decide (sumU ≤ uHiS * kerScale) &&
  decide (uHiS * kerScale + kernelPInts.getD 1 0 * capInt 1 ≤ UCapS * kerScale) &&
  decide (kerCosS1Lo * cosTaylorDen 17 100000000 ≤ cosTaylorNum 17 62914733 100000000 * 10000) &&
  decide (kerCosS2Lo * cosTaylorDen 17 80000000 ≤ cosTaylorNum 17 80890371 80000000 * 10000) &&
  checkMonoOnInterval lcm36 6 (-1) 2 1 km &&
  checkMonoOnInterval lcm36 2 kerCosS1Lo (10000 - kerCosS1Lo) 10000 kmS1 &&
  checkMonoOnInterval lcm36 2 kerCosS2Lo (10000 - kerCosS2Lo) 10000 kmS2

theorem kernel_cert : checkKernelAll = true := by
  decide +kernel

def checkDualSeg (cosLo cosHi sinHi : Int) (baseNeg : List Int)
    (seg : Int × Int × Int × Int × Int × Int × Nat) : Bool :=
  let pS := seg.1
  let dS := seg.2.1
  let qS := seg.2.2.1
  let aT := seg.2.2.2.1
  let bT := seg.2.2.2.2.1
  let cT := seg.2.2.2.2.2.1
  let nnSide := seg.2.2.2.2.2.2
  decide (0 < qS) && decide (0 < dS) && decide (-qS ≤ pS) && decide (pS + dS ≤ qS) &&
  (if nnSide == 1 then decide (0 ≤ pS) else decide (pS + dS ≤ 0)) &&
  (if cT == 0 then
    checkMonoOnInterval lcm36 5 pS dS qS baseNeg
   else
    let cUse := if nnSide == 1 then cosHi else cosLo
    let sc := bT * dualTrigScale
    let c0 := kerScale * (bT * dualTrigScale - sinHi * cT)
    let c1 := kerScale * (-bT * cUse + sinHi * aT)
    decide (aT * aT + bT * bT == cT * cT) && decide (0 < bT) && decide (0 < cT) &&
    checkMonoOnInterval lcm36 5 pS dS qS (polyAddLinearInt baseNeg sc c0 c1))

def checkSegChain : List (Int × Int × Int × Int × Int × Int × Nat) → Bool
  | [] => true
  | [_] => true
  | s1 :: s2 :: rest =>
    decide (s2.1 * s1.2.2.1 ≤ (s1.1 + s1.2.1) * s2.2.2.1) && checkSegChain (s2 :: rest)

def checkDualEntry (d : List Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × List (Int × Int × Int × Int × Int × Int × Nat)) : Bool :=
  let ws := d.1
  let hInt := d.2.1
  let icS := d.2.2.1
  let hS := d.2.2.2.1
  let rNum := d.2.2.2.2.1
  let rDen := d.2.2.2.2.2.1
  let zCutNum := d.2.2.2.2.2.2.1
  let zCutDen := d.2.2.2.2.2.2.2.1
  let tCutNum := d.2.2.2.2.2.2.2.2.1
  let tCutDen := d.2.2.2.2.2.2.2.2.2.1
  let cosLo := d.2.2.2.2.2.2.2.2.2.2.1
  let cosHi := d.2.2.2.2.2.2.2.2.2.2.2.1
  let sinHi := d.2.2.2.2.2.2.2.2.2.2.2.2.1
  let bNum := d.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let bDen := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let segs := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let baseNeg := (chebToMonoInt ws).map (fun z => -z)
  let pRraw := 44939095 * rNum
  let qRraw := 10000000 * rDen
  let gR : Int := (Nat.gcd pRraw.natAbs qRraw.natAbs : Int)
  let pR := pRraw / gR
  let qR := qRraw / gR
  let pZraw := 44939095 * zCutNum
  let qZraw := 10000000 * zCutDen
  let gZ : Int := (Nat.gcd pZraw.natAbs qZraw.natAbs : Int)
  let pZ := pZraw / gZ
  let qZ := qZraw / gZ
  let icSum := (List.range 36).foldl (fun acc i => acc + |ws.getD (i + 1) 0| * capInt (i + 1)) 0
  let polyCore := polyAddLinearInt baseNeg bNum (hInt * (bDen - bNum)) (-(hInt * bDen))
  let segCoverOk :=
    match segs with
    | [] => false
    | s0 :: _ =>
      let sLast := segs.getLastD s0
      decide (s0.1 * tCutDen ≤ tCutNum * s0.2.2.1) &&
      checkSegChain segs &&
      decide (cosHi * sLast.2.2.1 ≤ (sLast.1 + sLast.2.1) * dualTrigScale)
  decide (ws.length == 37) &&
  decide (baseNeg.length == 37) &&
  decide (0 ≤ hInt) &&
  decide (0 < rNum) && decide (0 < rDen) &&
  decide (0 < zCutNum) && decide (0 < zCutDen) &&
  decide (0 < tCutDen) && decide (-tCutDen < tCutNum) && decide (tCutNum < tCutDen) &&
  decide (0 < cosLo) && decide (cosLo ≤ cosHi) && decide (cosHi < dualTrigScale) && decide (0 < sinHi) &&
  decide (0 < bNum) && decide (0 < bDen) &&
  decide (rNum * zCutDen < zCutNum * rDen) &&
  decide (44939095 * (zCutNum * rDen + rNum * zCutDen) * 100000 < 314159 * 10000000 * zCutDen * rDen) &&
  decide (bNum * (2 * (10000000 * rDen) * (10000000 * rDen)) == bDen * (44939095 * rNum) * (44939095 * rNum)) &&
  decide (0 < gR) && decide (0 < qR) && decide (0 ≤ pR) && decide (pR * gR == pRraw) && decide (qR * gR == qRraw) &&
  decide (0 < gZ) && decide (0 < qZ) && decide (0 ≤ pZ) && decide (pZ * gZ == pZraw) && decide (qZ * gZ == qZraw) &&
  decide (cosLo * cosTaylorDen 17 qR ≤ cosTaylorNum 17 pR qR * dualTrigScale) &&
  decide (cosTaylorNum 16 pR qR * dualTrigScale ≤ cosHi * cosTaylorDen 16 qR) &&
  decide (sinTaylorNum 16 pR qR * dualTrigScale ≤ sinHi * sinTaylorDen 16 qR) &&
  decide (cosTaylorNum 20 pZ qZ * tCutDen ≤ tCutNum * cosTaylorDen 20 qZ) &&
  decide (hS == hInt * (certScale / kerScale)) &&
  decide (icS * kerScale ≤ ws.getD 0 0 * certScale - icSum) &&
  checkMonoOnInterval lcm36 7 (-tCutDen) (tCutNum + tCutDen) tCutDen baseNeg &&
  checkMonoOnInterval lcm36 2 cosLo (dualTrigScale - cosLo) dualTrigScale polyCore &&
  segCoverOk &&
  segs.all (checkDualSeg cosLo cosHi sinHi baseNeg)

def dummyDual : List Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × List (Int × Int × Int × Int × Int × Int × Nat) :=
  ([], 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, [])

theorem dual_cert_0 : checkDualEntry (dualTable.getD 0 dummyDual) = true := by decide +kernel
theorem dual_cert_1 : checkDualEntry (dualTable.getD 1 dummyDual) = true := by decide +kernel
theorem dual_cert_2 : checkDualEntry (dualTable.getD 2 dummyDual) = true := by decide +kernel
theorem dual_cert_3 : checkDualEntry (dualTable.getD 3 dummyDual) = true := by decide +kernel
theorem dual_cert_4 : checkDualEntry (dualTable.getD 4 dummyDual) = true := by decide +kernel
theorem dual_cert_5 : checkDualEntry (dualTable.getD 5 dummyDual) = true := by decide +kernel
theorem dual_cert_6 : checkDualEntry (dualTable.getD 6 dummyDual) = true := by decide +kernel
theorem dual_cert_7 : checkDualEntry (dualTable.getD 7 dummyDual) = true := by decide +kernel
theorem dual_cert_8 : checkDualEntry (dualTable.getD 8 dummyDual) = true := by decide +kernel
theorem dual_cert_9 : checkDualEntry (dualTable.getD 9 dummyDual) = true := by decide +kernel

theorem dualTable_all_ok (idx : Nat) (hidx : idx < 10) :
    checkDualEntry (dualTable.getD idx dummyDual) = true := by
  match idx with
  | 0 => exact dual_cert_0
  | 1 => exact dual_cert_1
  | 2 => exact dual_cert_2
  | 3 => exact dual_cert_3
  | 4 => exact dual_cert_4
  | 5 => exact dual_cert_5
  | 6 => exact dual_cert_6
  | 7 => exact dual_cert_7
  | 8 => exact dual_cert_8
  | 9 => exact dual_cert_9
  | n + 10 => omega

def checkDblBand (bnd : (Nat × Int × Int × Int × Int × Int × Int × Int × Int) ×
    (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) ×
    (Nat × Int × Nat × Int × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int) ×
    (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int)) : Bool :=
  let (t1, t2, t3, t4) := bnd
  let (dualIdx, rN, rD, z0N, z0D, RbdN, RbdD, RtestN, RtestD) := t1
  let (aLoS, gLoS, gHiS, aStarS, exS, sqS, guardS, qLoS, sqqS, capS, lamS) := t2
  let (tidB, bS, tidRt, phiRtS, cCurvS, tidVar, phiVarS, tid05, phi05S, tid14, phi14S, tidIn, phiInS, tidLift, phiLiftS) := t3
  let (etaS, ptmS, s0S, _gamLoS, _gamHiS, KvLoS, wLoS, wHiS, FubS, cSqS, JloS, exUbS) := t4
  let d := dualTable.getD dualIdx dummyDual
  let icS := d.2.2.1
  let hS := d.2.2.2.1
  let drN := d.2.2.2.2.1
  let drD := d.2.2.2.2.2.1
  let zCutN := d.2.2.2.2.2.2.1
  let zCutD := d.2.2.2.2.2.2.2.1
  let S := certScale
  let d2D := 10 * rD * rD
  let d2N := d2D - 425 * 4 * rN * rN
  let dmD := 10 * (40 * rD) * (40 * rD)
  let dmN := dmD - 425 * (40 * rN + rD) * (40 * rN + rD)
  let dBr := 10 * rD * rD - 425 * rN * rN
  let eN := 41075343 * rN
  let eD := 75000000 * rD
  let m14 := max (95 * aStarS) (1000 * capS)
  let p1I := kernelPInts.getD 1 0
  let vNum := 44939095 * 44939095 * rN * rN * exS
  let vDen := 2 * 10000000 * 10000000 * rD * rD * qLoS
  let w4 := 44939095 * 44939095 * 44939095 * 44939095
  let eNumLo := 3 * w4 * deltaLoCapS * deltaLoCapS * S
  let eNumHi := 3 * w4 * deltaHiCapS * deltaHiCapS * S
  let eDenW := 256 * (41075343 * 41075343) * phiVarS * phiVarS * etaS * cCurvS
  let bFs0 (wS : Int) : Int := (s0S + wS) * (bS * S - 2 * s0S * S + s0S * s0S)
  let bFps0 (wS : Int) : Int := bS * S - 2 * wS * S + 2 * wS * s0S - 4 * s0S * S + 3 * s0S * s0S
  let okF (wS : Int) : Bool :=
    decide (bFs0 wS + bFps0 wS * (bS - s0S) ≤ bS * FubS * S) &&
    decide (bFs0 wS - bFps0 wS * s0S ≤ bS * FubS * S)
  decide (dualIdx < 10) &&
  decide (drN * rD == rN * drD) &&
  decide (0 < rN) && decide (0 < rD) && decide (rN < rD) &&
  decide (rN * 100000000 < 39815572 * rD) &&
  decide (2 * zCutN * 100000000 < 139815572 * zCutD) &&
  decide (100000000 * (zCutN * rD + rN * zCutD) < 39815572 * zCutD * rD) &&
  decide (0 < z0D) && decide (4 * rN * z0D < z0N * rD) &&
  decide (2 * z0N * 100000000 < 139815572 * z0D) &&
  decide (2 * (rN * z0D + z0D * rD) * 100000000 < 139815572 * z0D * rD + 2 * z0N * rD * 100000000) &&
  decide (0 < d2N) && decide (0 < dmN) && decide (0 < dBr) &&
  decide (425 * rN * rN * S ≤ lamS * dBr) && decide (lamS ≤ S) &&
  decide (0 < aStarS) && (decide (aStarS ≤ aLoS) || decide (aStarS ≤ uHiS - gHiS)) &&
  decide (3 * UCapS * d2D * d2D ≤ 2 * aStarS * d2N * (d2D + d2N)) &&
  decide (160 * UCapS * dmD ≤ 303 * aStarS * dmN) &&
  decide (gHiS * (10 * rD * rD) ≤ exS * dBr) &&
  decide (0 ≤ sqS) && decide ((aStarS + exS) * S * S ≤ sqS * sqS * aStarS) &&
  decide (0 < RbdN) && decide (0 < RbdD) &&
  decide (rN * sqS * RbdD ≤ RbdN * rD * S) &&
  decide (rN * sqqS * RbdD ≤ RbdN * rD * S) &&
  decide ((z0N * RbdD + RbdN * z0D) * 100000000 < 39815572 * z0D * RbdD) &&
  decide (20 * RbdN < RbdD) &&
  decide (40 * rN < rD) &&
  decide (rN * RbdD * z0D + RbdN * rD * z0D < z0N * rD * RbdD) &&
  decide (0 < guardS) && decide (guardS * S ≤ icS * S + hS * aStarS) &&
  decide (0 < qLoS) && decide (deltaHiCapS * S ≤ (aStarS - qLoS) * (2 * guardS)) &&
  decide (0 ≤ sqqS) && decide ((qLoS + exS) * S * S ≤ sqqS * sqqS * qLoS) &&
  checkTrigLookup tidB 0 rN rD bS && decide (bS ≤ S) &&
  decide (44939095 * rN * 2 * 100000000 ≤ 314159265 * 10000000 * rD) &&
  decide (0 < RtestN) && decide (0 < RtestD) &&
  checkTrigLookup tidRt 0 RtestN RtestD phiRtS &&
  decide (44939095 * RtestN * 2 * 100000000 ≤ 314159265 * 10000000 * RtestD) &&
  decide (0 < cCurvS) && decide (cCurvS * RtestN * RtestN ≤ phiRtS * RtestD * RtestD) &&
  decide (2 * cCurvS * (10000000 * 10000000) ≤ 44939095 * 44939095 * S) &&
  decide (0 < z0N * rD * RtestD - 2 * rN * z0D * RtestD - RtestN * z0D * rD) &&
  checkTrigLookup tidVar 0 (z0N * rD * RtestD - 2 * rN * z0D * RtestD - RtestN * z0D * rD) (z0D * rD * RtestD) phiVarS &&
  checkTrigLookup tid05 0 (RbdD - 20 * RbdN) (20 * RbdD) phi05S &&
  checkTrigLookup tid14 0 (7 * RbdD - 50 * RbdN) (50 * RbdD) phi14S &&
  checkTrigLookup tidIn 0 (9 * RbdD - 40 * RbdN) (40 * RbdD) phiInS &&
  checkTrigLookup tidLift 0 (z0N * rD * RbdD - rN * z0D * RbdD - RbdN * z0D * rD) (z0D * rD * RbdD) phiLiftS &&
  decide (2 * (RtestN * rD * z0D + 4 * rN * RtestD * z0D) * 100000000 ≤ (139815572 * z0D + 2 * z0N * 100000000) * RtestD * rD) &&
  decide (100 * S * (2 * sqS * eN * phi05S + deltaHiCapS * S * eD) ≤ 88 * aStarS * aStarS * eD * phi05S) &&
  decide (1000 * S * (2 * sqS * eN * phi14S + deltaHiCapS * S * eD) ≤ 2 * aStarS * m14 * eD * phi14S) &&
  decide (0 ≤ capS) && decide (capS < aStarS) &&
  decide (S * (2 * sqS * eN * phiInS + deltaHiCapS * S * eD) ≤ 2 * aStarS * capS * eD * phiInS) &&
  decide (S * (2 * sqqS * eN * phiLiftS + deltaHiCapS * S * eD) ≤ 2 * qLoS * capS * eD * phiLiftS) &&
  decide (0 < etaS) && decide (etaS < S) && decide (0 ≤ ptmS) &&
  decide (ptmS * qLoS * RtestD * 100000000 ≤ RtestN * (2 * 41075343) * S * S) &&
  decide (0 ≤ s0S) && decide (s0S ≤ bS) && decide (0 ≤ FubS) &&
  decide (bS * p1I * p1I < S * kerScale * kerScale) &&
  decide (0 < KvLoS) &&
  decide (KvLoS * (12 * (41075343 * 41075343) * S * S) ≤ (S - etaS) * cCurvS * qLoS * qLoS * 10000) &&
  decide (wLoS * vDen * eDenW ≤ S * (vNum * eDenW + eNumLo * vDen)) &&
  decide (S * (vNum * eDenW + eNumHi * vDen) ≤ wHiS * vDen * eDenW) &&
  decide ((bS + wHiS) * S * S < KvLoS * ptmS * ptmS) &&
  decide (wHiS + 2 * s0S + bS ≤ 2 * S) &&
  okF wLoS && okF wHiS &&
  decide (bS * (2 * uHiS - capS) * (2 * uHiS - capS) * p1I * p1I ≤ 4 * cSqS * S * (S * kerScale * kerScale - bS * p1I * p1I)) &&
  decide ((JloS * bS + deltaHiCapS * S) * (150000000 * rD) ≤ S * bS * (3 * 8924657 * rD + 2 * 41075343 * rN)) &&
  decide (4 * FubS * S ≤ exUbS * KvLoS) &&
  decide (0 < (JloS * S * S - uHiS * uHiS * S - cSqS * S * S) + (S - lamS) * uHiS * gLoS - (S - uHiS) * capS * S - exUbS * S * S)

theorem dblBandTable_cert : dblBandTable.all checkDblBand = true := by
  decide +kernel

def checkCoarseBand (bnd : (Nat × Int × Int × Int × Int × Int × Int) ×
    (Int × Int × Int × Int × Int × Int × Int × Int) ×
    (Nat × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int × Int × Int)) : Bool :=
  let (t1, t2, t3) := bnd
  let (isOrd, rN, rD, z0N, z0D, RbdN, RbdD) := t1
  let (aLoS, gLoS, gHiS, aStarS, exS, sqS, capS, lamS) := t2
  let (tidB, bS, tidMid, phiMidS, tid14, phi14S, tidIn, phiInS, tidZ0, phiZ0S, tidEdge, phiEdgeS, cSqS, JloS) := t3
  let S := certScale
  let sCutN := if isOrd == 1 then 42 else rN
  let sCutD := if isOrd == 1 then 1000 else rD
  let dBr := 10 * rD * rD - 425 * rN * rN
  let dBs := 10 * sCutD * sCutD - 425 * sCutN * sCutN
  let d2D := 10 * rD * rD
  let d2N := d2D - 425 * 4 * rN * rN
  let dmD := 10 * (40 * rD) * (40 * rD)
  let dmN := dmD - 425 * (40 * rN + rD) * (40 * rN + rD)
  let eN := 41075343 * rN
  let eD := 75000000 * rD
  let m14 := max (95 * aStarS) (1000 * capS)
  let mOrd := max (44 * aStarS) (100 * capS)
  let p1I := kernelPInts.getD 1 0
  let midOk :=
    if isOrd == 1 then
      decide (1000 * RbdN < 42 * RbdD) &&
      checkTrigLookup tidMid 0 (42 * RbdD - 1000 * RbdN) (1000 * RbdD) phiMidS &&
      decide (100 * S * (2 * sqS * eN * phiMidS + deltaHiCapS * S * eD) ≤ 2 * aStarS * mOrd * eD * phiMidS)
    else
      decide (20 * RbdN < RbdD) &&
      decide (40 * rN < rD) &&
      decide (0 < d2N) && decide (0 < dmN) &&
      decide (3 * UCapS * d2D * d2D ≤ 2 * aStarS * d2N * (d2D + d2N)) &&
      decide (160 * UCapS * dmD ≤ 303 * aStarS * dmN) &&
      checkTrigLookup tidMid 0 (RbdD - 20 * RbdN) (20 * RbdD) phiMidS &&
      decide (100 * S * (2 * sqS * eN * phiMidS + deltaHiCapS * S * eD) ≤ 88 * aStarS * aStarS * eD * phiMidS)
  decide (0 < rN) && decide (0 < rD) && decide (rN < rD) &&
  decide (rN * 100000000 < 39815572 * rD) &&
  decide (rN * sCutD ≤ sCutN * rD) &&
  decide (0 < dBr) && decide (0 < dBs) &&
  decide (425 * rN * rN * S ≤ lamS * dBr) &&
  decide (425 * sCutN * sCutN * S ≤ lamS * dBs) && decide (lamS ≤ S) &&
  decide (0 < aStarS) && (decide (aStarS ≤ aLoS) || decide (aStarS ≤ uHiS - gHiS)) &&
  decide (gHiS * (10 * rD * rD) ≤ exS * dBr) &&
  decide (0 ≤ sqS) && decide ((aStarS + exS) * S * S ≤ sqS * sqS * aStarS) &&
  decide (0 < RbdN) && decide (0 < RbdD) && decide (0 < z0D) &&
  decide (rN * sqS * RbdD ≤ RbdN * rD * S) &&
  decide (50 * RbdN < 7 * RbdD) &&
  decide ((z0N * RbdD + RbdN * z0D) * 100000000 < 39815572 * z0D * RbdD) &&
  decide (4 * RbdN * 100000000 < 139815572 * RbdD) &&
  decide (9 * z0D < 40 * z0N) &&
  decide (2 * 44939095 * RbdN * 100000000 ≤ 314159265 * 10000000 * RbdD) &&
  checkTrigLookup tidB 0 rN rD bS &&
  decide (44939095 * rN * 2 * 100000000 ≤ 314159265 * 10000000 * rD) &&
  checkTrigLookup tid14 0 (7 * RbdD - 50 * RbdN) (50 * RbdD) phi14S &&
  checkTrigLookup tidIn 0 (9 * RbdD - 40 * RbdN) (40 * RbdD) phiInS &&
  checkTrigLookup tidZ0 0 (z0N * RbdD - RbdN * z0D) (z0D * RbdD) phiZ0S &&
  checkTrigLookup tidEdge 1 (2 * RbdN) RbdD phiEdgeS &&
  midOk &&
  decide (1000 * S * (2 * sqS * eN * phi14S + deltaHiCapS * S * eD) ≤ 2 * aStarS * m14 * eD * phi14S) &&
  decide (0 ≤ capS) && decide (capS < aStarS) &&
  decide (S * (2 * sqS * eN * phiInS + deltaHiCapS * S * eD) ≤ 2 * aStarS * capS * eD * phiInS) &&
  decide (S * (4 * sqS * eN * phiZ0S + deltaHiCapS * S * eD) ≤ 2 * aStarS * capS * eD * phiZ0S) &&
  decide (S * (2 * sqS * eN * phiEdgeS + deltaHiCapS * S * eD) ≤ aStarS * capS * eD * phiEdgeS) &&
  decide (bS * p1I * p1I < S * kerScale * kerScale) &&
  decide (bS * (2 * uHiS - capS) * (2 * uHiS - capS) * p1I * p1I ≤ 4 * cSqS * S * (S * kerScale * kerScale - bS * p1I * p1I)) &&
  decide ((JloS * bS + deltaHiCapS * S) * (150000000 * rD) ≤ S * bS * (3 * 8924657 * rD + 2 * 41075343 * rN)) &&
  decide (0 < (JloS * S * S - uHiS * uHiS * S - cSqS * S * S) + (S - lamS) * uHiS * gLoS - (S - uHiS) * capS * S)

theorem coarseBandTable_cert : coarseBandTable.all checkCoarseBand = true := by
  decide +kernel

end AutocorrelationC1c
