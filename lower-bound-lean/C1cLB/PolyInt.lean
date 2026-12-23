module

@[expose] public section

namespace C1cLB

def pAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: pAdd ps qs

def pNeg : List Int → List Int
  | [] => []
  | a :: ps => (-a) :: pNeg ps

def pSub (p q : List Int) : List Int :=
  pAdd p (pNeg q)

def pScale (s : Int) : List Int → List Int
  | [] => []
  | a :: ps => (s * a) :: pScale s ps

def pMul11 (p : List Int) : List Int :=
  pAdd p (0 :: p)

def pShift1 : List Int → List Int
  | [] => []
  | a :: ps => pAdd [a] (pMul11 (pShift1 ps))

def pMulLin (nL nH : Int) (p : List Int) : List Int :=
  pAdd (pScale nL p) (0 :: pScale nH p)

def pAffineAux (nL nH Dx : Int) : List Int → Int × List Int
  | [] => (1, [])
  | [c] => (1, [c])
  | c :: cs =>
    let r := pAffineAux nL nH Dx cs
    let d := r.1 * Dx
    (d, pAdd [c * d] (pMulLin nL nH r.2))

def pAffine (nL nH Dx : Int) (p : List Int) : List Int :=
  (pAffineAux nL nH Dx p).2

def pMobiusVca (nL nH Dx : Int) (p : List Int) : List Int :=
  pShift1 (pAffine nL nH Dx p).reverse

def allNonneg : List Int → Bool
  | [] => true
  | a :: ps => decide (0 ≤ a) && allNonneg ps

def pEvalInt (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * pEvalInt x cs

def pDerivIntAux (k : Nat) : List Int → List Int
  | [] => []
  | c :: cs => (c * Int.ofNat k) :: pDerivIntAux (k + 1) cs

def pDerivInt : List Int → List Int
  | [] => []
  | _ :: cs => pDerivIntAux 1 cs

def pShiftScale (d : Int) : List Int → List Int
  | [] => []
  | c :: cs => pAdd [c] (pMulLin d 1 (pShiftScale d cs))

def derivList (d : Nat) (p : List Int) : List Int :=
  match d with
  | 0 => []
  | m + 1 =>
    match p with
    | [] => []
    | c :: _ => c :: derivList m (pDerivInt p)

def pRevAux (acc : List Int) : List Int → List Int
  | [] => acc
  | a :: ps => pRevAux (a :: acc) ps

def pTrimAux : List Int → List Int
  | [] => []
  | a :: ps =>
    let r := pTrimAux ps
    if r.isEmpty && a == 0 then [] else a :: r

def pEq (p q : List Int) : Bool :=
  pTrimAux p == pTrimAux q

def vcaCheckRec (fuel : Nat) (nL nH Dx : Int) (p : List Int) : Bool :=
  if allNonneg (pMobiusVca nL nH Dx p) then true
  else
    match fuel with
    | 0 => false
    | f + 1 =>
      vcaCheckRec f (2 * nL) nH (2 * Dx) p &&
      vcaCheckRec f (2 * nL + nH) nH (2 * Dx) p

def pShiftPow (d : Int) : Nat → List Int
  | 0 => [1]
  | r + 1 => pMulLin d (-1) (pShiftPow d r)

def pZeroSub (p : List Int) (c : Int) : List Int :=
  match p with
  | [] => [-c]
  | a :: ps => (a - c) :: ps

def pDropConst : List Int → List Int
  | [] => []
  | _ :: ps => ps

def checkPieceVca (nH Dx : Int) (p : List Int) : Bool :=
  allNonneg (pMobiusVca 0 nH Dx p)

def checkShiftTail (nL nH Dx : Int) (T : Int) (p : List Int) : Bool :=
  allNonneg (pMobiusVca nL nH Dx (pZeroSub p T))

end C1cLB
