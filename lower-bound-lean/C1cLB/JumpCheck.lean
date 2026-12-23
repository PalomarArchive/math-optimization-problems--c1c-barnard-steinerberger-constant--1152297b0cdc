module

public import C1cLB.PolyInt
public import C1cLB.CertData

@[expose] public section

namespace C1cLB

def scalePolyToUAux (dMax k : Nat) : List Int → List Int
  | [] => []
  | c :: cs => (c * xDen ^ (dMax - k)) :: scalePolyToUAux dMax (k + 1) cs

def dMaxPiece : Nat := 30
def dMaxConv : Nat := 61

def pieceToU (cs : List Int) : List Int :=
  scalePolyToUAux dMaxPiece 0 cs

def mulFactAux (k fact : Nat) : List Int → List Int
  | [] => []
  | c :: cs => (c * Int.ofNat fact) :: mulFactAux (k + 1) (fact * (k + 1)) cs

def mulFact (p : List Int) : List Int :=
  mulFactAux 0 1 p

def pieceLeftPoly (pc : Int × Int × List Int) : List Int :=
  pieceToU pc.2.2

def pieceRightPoly (pc : Int × Int × List Int) : List Int :=
  pNeg (pShiftScale (pc.2.1 - pc.1) (pieceToU pc.2.2))

def insertSortedUnique (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedUnique x ys

def allBreakPts : List Int :=
  allPieces.foldl (fun acc pc =>
    insertSortedUnique pc.2.1 (insertSortedUnique pc.1 acc)) []

def jumpPolyAt (pt : Int) : List Int :=
  allPieces.foldl (fun acc pc =>
    let a1 := if pc.1 == pt then pAdd acc (pieceLeftPoly pc) else acc
    if pc.2.1 == pt then pAdd a1 (pieceRightPoly pc) else a1) []

def checkLeftCumAux (prev : Int) (cur : List Int) : List Int → Bool
  | [] => pEq cur []
  | p :: ps =>
    let cur1 := pAdd (pShiftScale (p - prev) cur) (jumpPolyAt p)
    match ps with
    | [] => pEq cur1 []
    | q :: _ =>
      let expect :=
        match allPieces.find? (fun pc => pc.1 == p && pc.2.1 == q) with
        | some pc => pieceToU pc.2.2
        | none => []
      pEq cur1 expect && checkLeftCumAux p cur1 ps

def checkLeftCum : Bool :=
  match allBreakPts with
  | [] => false
  | p :: ps =>
    let cur0 := jumpPolyAt p
    match ps with
    | [] => pEq cur0 []
    | q :: _ =>
      let expect :=
        match allPieces.find? (fun pc => pc.1 == p && pc.2.1 == q) with
        | some pc => pieceToU pc.2.2
        | none => []
      pEq cur0 expect && checkLeftCumAux p cur0 ps

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def gcdNat (a b : Nat) : Nat :=
  Nat.gcd a b

def lcmNat (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else (a / Nat.gcd a b) * b

def lcmRange : Nat → Nat
  | 0 => 1
  | n + 1 => lcmNat (n + 1) (lcmRange n)

def massLcm : Nat := lcmRange 31

def pieceMassIntAux (L : Int) (k : Nat) (lpow : Int) : List Int → Int
  | [] => 0
  | c :: cs =>
    let term := c * lpow * (xDen ^ (30 - k)) * Int.ofNat (massLcm / (k + 1))
    term + pieceMassIntAux L (k + 1) (lpow * L) cs

def pieceMassInt (pc : Int × Int × List Int) : Int :=
  let L := pc.2.1 - pc.1
  pieceMassIntAux L 0 L pc.2.2

def totalMassInt : Int :=
  allPieces.foldl (fun acc pc => acc + pieceMassInt pc) 0

def massDen : Int :=
  cDen * xDen ^ 31 * Int.ofNat massLcm

def checkMassIneq : Bool :=
  decide (0 < totalMassInt) &&
  decide (targetNum * tCertDen * totalMassInt * totalMassInt ≤
          tCertNum * targetDen * massDen * massDen)

def checkAllPiecesVca : Bool :=
  allPieces.all (fun pc => checkPieceVca (pc.2.1 - pc.1) xDen pc.2.2)

def checkPiecesOrderedAux : List (Int × Int × List Int) → Bool
  | [] => true
  | [pc] => decide (pc.1 < pc.2.1)
  | pc1 :: pc2 :: rest =>
    decide (pc1.1 < pc1.2.1) && decide (pc1.2.1 ≤ pc2.1) &&
    checkPiecesOrderedAux (pc2 :: rest)

def checkPiecesOrdered : Bool :=
  checkPiecesOrderedAux allPieces

def pAltSignAux (k : Nat) : List Int → List Int
  | [] => []
  | c :: cs => (if k % 2 == 0 then -c else c) :: pAltSignAux (k + 1) cs

def pAltSign (p : List Int) : List Int :=
  pAltSignAux 0 p

def pFlipOddAux (k : Nat) : List Int → List Int
  | [] => []
  | c :: cs => (if k % 2 == 0 then c else -c) :: pFlipOddAux (k + 1) cs

def pFlipOdd (p : List Int) : List Int :=
  pFlipOddAux 0 p

def checkRightCumAux (nextPt : Int) (cur : List Int) : List Int → Bool
  | [] => pEq cur []
  | p :: ps =>
    let cur1 := pAdd (pShiftScale (nextPt - p) cur) (pAltSign (jumpPolyAt p))
    match ps with
    | [] => pEq cur1 []
    | q :: _ =>
      let expect :=
        match allPieces.find? (fun pc => pc.1 == q && pc.2.1 == p) with
        | some pc => pFlipOdd (pShiftScale (pc.2.1 - pc.1) (pieceToU pc.2.2))
        | none => []
      pEq cur1 expect && checkRightCumAux p cur1 ps

def checkRightCum : Bool :=
  match allBreakPts.reverse with
  | [] => false
  | p :: ps =>
    let cur0 := pAltSign (jumpPolyAt p)
    match ps with
    | [] => pEq cur0 []
    | q :: _ =>
      let expect :=
        match allPieces.find? (fun pc => pc.1 == q && pc.2.1 == p) with
        | some pc => pFlipOdd (pShiftScale (pc.2.1 - pc.1) (pieceToU pc.2.2))
        | none => []
      pEq cur0 expect && checkRightCumAux p cur0 ps

def convFact : Nat := factNat dMaxConv

def convDivListAux (r cur : Nat) : Nat → List Int
  | 0 => [Int.ofNat (convFact / cur)]
  | n + 1 => Int.ofNat (convFact / cur) :: convDivListAux (r + 1) (cur * (r + 1)) n

def convDivList : List Int :=
  convDivListAux 0 1 dMaxConv

def convDivAt (r : Nat) : Int :=
  match convDivList[r]? with
  | some v => v
  | none => 0

def shiftDeltaPolyAux (d : Int) (pow : List Int) (acc : List Int) : List Int → List Int
  | [] => acc
  | w :: ws =>
    let acc1 := if w == 0 then acc else pAdd acc (pScale w pow)
    let pow1 := if ws.isEmpty then pow else pMulLin d (-1) pow
    shiftDeltaPolyAux d pow1 acc1 ws

def shiftDeltaPoly (d : Int) (wd : List Int) : List Int :=
  shiftDeltaPolyAux d [1] [] wd

def jumpDerivTable : List (Int × List Int) :=
  allBreakPts.map (fun pt => (pt, mulFact (jumpPolyAt pt)))

def convolveJumpRow (p : Nat) (vi : Int) (jj : List Int) (q : Nat)
    (acc : List Int) : List Int :=
  match jj with
  | [] => acc
  | vj :: jjs =>
    let acc1 :=
      if vj == 0 then acc
      else
        let r := p + q + 1
        let sgn : Int := if q % 2 == 0 then -1 else 1
        let w := sgn * vi * vj * convDivAt r
        pAdd acc (List.replicate r (0 : Int) ++ [w])
    convolveJumpRow p vi jjs (q + 1) acc1

def convolveJumpsAux (ji : List Int) (p : Nat) (jj : List Int) (acc : List Int) : List Int :=
  match ji with
  | [] => acc
  | vi :: jis =>
    let acc1 := if vi == 0 then acc else convolveJumpRow p vi jj 0 acc
    convolveJumpsAux jis (p + 1) jj acc1

def deltaWeightPolyFast (ji jj : List Int) : List Int :=
  convolveJumpsAux ji 0 jj []

def allLagDeltas : List Int :=
  let pts := allBreakPts
  pts.foldl (fun acc xi =>
    pts.foldl (fun acc2 xj =>
      let d := xj - xi
      if decide (0 < d) && decide (d < xDen) then
        insertSortedUnique d acc2
      else acc2) acc) []

def deltaContribAt (d : Int) : List Int :=
  let jt := jumpDerivTable
  jt.foldl (fun acc ei =>
    jt.foldl (fun acc2 ej =>
      if ej.1 - ei.1 == d then
        pAdd acc2 (shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2))
      else acc2) acc) []

def initGPoly : List Int :=
  let jt := jumpDerivTable
  jt.foldl (fun acc ei =>
    jt.foldl (fun acc2 ej =>
      let d := ej.1 - ei.1
      if decide (xDen ≤ d) then
        pAdd acc2 (shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2))
      else acc2) acc) []

def gDen : Int :=
  cDen ^ 2 * xDen ^ 61 * Int.ofNat convFact

def checkLagCellVca (uL uR : Int) (gPoly : List Int) : Bool :=
  let scaled := pZeroSub (pScale tCertDen gPoly) (tCertNum * gDen)
  vcaCheckRec 2 uL (uR - uL) 1 scaled

def checkLagSweepDown (uHi : Int) (gCur : List Int) : List Int → Bool
  | [] =>
    checkLagCellVca 0 uHi gCur
  | d :: ds =>
    let okCell := checkLagCellVca d uHi gCur
    let gNext := pAdd gCur (deltaContribAt d)
    okCell && checkLagSweepDown d gNext ds

def checkAllLagCells : Bool :=
  checkLagSweepDown xDen initGPoly allLagDeltas.reverse

def isStrictlySortedAux : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySortedAux (b :: rest)

def checkBreakPtsSorted : Bool :=
  isStrictlySortedAux allBreakPts

def checkPiecesLen : Bool :=
  allPieces.all (fun pc => decide (pc.2.2.length ≤ dMaxPiece + 1))

def checkAllLagDeltasSorted : Bool :=
  isStrictlySortedAux allLagDeltas

def checkJumpDerivLen : Bool :=
  jumpDerivTable.all (fun e => decide (e.2.length ≤ dMaxPiece + 1))

end C1cLB
