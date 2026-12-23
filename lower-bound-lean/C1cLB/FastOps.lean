module

public import C1cLB.PolySound
public import C1cLB.JumpCheck
public import C1cLB.JumpTables
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set Filter

namespace C1cLB


def pShiftStep : Nat → Int → List Int → List Int
  | 0, _, l => l
  | _, _, [] => []
  | k + 1, acc, a :: as =>
    let s := a + acc
    s :: pShiftStep k s as

def pShiftRevAux : Nat → List Int → List Int
  | 0, l => l
  | 1, l => l
  | k + 1, l => pShiftRevAux k (pShiftStep (k + 1) 0 l)

def pShift1Fast (p : List Int) : List Int :=
  (pShiftRevAux p.length p.reverse).reverse

def pMobiusVcaFast (nL nH Dx : Int) (p : List Int) : List Int :=
  let q := pAffine nL nH Dx p
  (pShiftRevAux q.length q).reverse

def vcaCheckRecFast (fuel : Nat) (nL nH Dx : Int) (p : List Int) : Bool :=
  if allNonneg (pMobiusVcaFast nL nH Dx p) then true
  else
    match fuel with
    | 0 => false
    | f + 1 =>
      vcaCheckRecFast f (2 * nL) nH (2 * Dx) p &&
      vcaCheckRecFast f (2 * nL + nH) nH (2 * Dx) p

def checkLagCellVcaFast (uL uR : Int) (gPoly : List Int) : Bool :=
  let scaled := pZeroSub (pScale tCertDen gPoly) (tCertNum * gDen)
  vcaCheckRecFast 2 uL (uR - uL) 1 scaled


private lemma pShiftStep_length (n : Nat) (acc : Int) (l : List Int) :
    (pShiftStep n acc l).length = l.length := by
  induction n generalizing acc l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a as => simp [pShiftStep, ih]

private lemma pShiftStep_split (n : Nat) (acc : Int) (l : List Int) (hn : n ≤ l.length) :
    pShiftStep n acc l = pShiftStep n acc (l.take n) ++ l.drop n := by
  induction n generalizing acc l with
  | zero => simp [pShiftStep]
  | succ k ih =>
    cases l with
    | nil => simp at hn
    | cons a as =>
      simp only [pShiftStep, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih (a + acc) as (by simpa using hn)

private lemma evalP_rev_pShiftStep_eq (l : List Int) (acc : Int) (z : ℝ) :
    ∀ (q : List Int) (r : Int),
      pShiftStep l.length acc l = q ++ [r] →
      evalP l.reverse z = (r : ℝ) - (acc : ℝ) * z ^ (l.length - 1) + (z - 1) * evalP q.reverse z := by
  induction l generalizing acc with
  | nil =>
    intro q r h
    simp [pShiftStep] at h
  | cons a as ih =>
    intro q r h
    simp only [List.length_cons, pShiftStep] at h
    cases as with
    | nil =>
      simp only [List.length_nil, pShiftStep] at h
      have hq : q = [] := by
        have := congrArg List.length h; simpa using this
      subst hq
      simp only [List.nil_append, List.cons.injEq, and_true] at h
      subst h
      simp [evalP]
    | cons b bs =>
      cases q with
      | nil =>
        have hlen := congrArg List.length h
        simp [pShiftStep_length] at hlen
      | cons q0 qs =>
        simp only [List.cons_append, List.cons.injEq] at h
        have hrec := ih (a + acc) qs r h.2
        have hrev_cons : (a :: b :: bs).reverse = (b :: bs).reverse ++ [a] := List.reverse_cons
        have hrev_q : (q0 :: qs).reverse = qs.reverse ++ [q0] := List.reverse_cons
        have happ : ∀ (m : List Int) (c : Int) (x : ℝ),
            evalP (m ++ [c]) x = evalP m x + (c : ℝ) * x ^ m.length := by
          intro m c x; induction m with
          | nil => simp [evalP]
          | cons u us ihu => simp [evalP, ihu, pow_succ]; ring
        rw [hrev_cons, happ, List.length_reverse, hrec, hrev_q, happ, List.length_reverse]
        have hlen_qs : qs.length = bs.length := by
          have h2 := congrArg List.length h.2
          rw [pShiftStep_length, List.length_append, List.length_singleton, List.length_cons] at h2
          omega
        rw [← h.1, hlen_qs]
        simp only [List.length_cons, Nat.add_sub_cancel, Int.cast_add, pow_succ]
        ring

private lemma pShiftRevAux_split (k : Nat) (l : List Int) (hk : k ≤ l.length) :
    pShiftRevAux k l = pShiftRevAux k (l.take k) ++ l.drop k := by
  induction k generalizing l with
  | zero => simp [pShiftRevAux]
  | succ m ih =>
    cases m with
    | zero =>
      change l = l.take 1 ++ l.drop 1
      exact (List.take_append_drop 1 l).symm
    | succ m2 =>
      simp only [pShiftRevAux]
      set s := pShiftStep (m2 + 2) 0 l
      have hslen : s.length = l.length := pShiftStep_length _ _ _
      set s1 := pShiftStep (m2 + 2) 0 (l.take (m2 + 2))
      have hs1len : s1.length = m2 + 2 := by rw [pShiftStep_length, List.length_take]; omega
      have hs : s = s1 ++ l.drop (m2 + 2) := pShiftStep_split (m2 + 2) 0 l hk
      rw [ih s (by omega), hs,
        List.take_append_of_le_length (by omega),
        List.drop_append_of_le_length (by omega),
        ← List.append_assoc,
        ← ih s1 (by omega)]

private lemma evalP_rev_pShiftRevAux (n : Nat) (l : List Int) (hl : l.length = n) (x : ℝ) :
    evalP (pShiftRevAux n l).reverse x = evalP l.reverse (x + 1) := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this; simp [pShiftRevAux, evalP]
  | succ m ih =>
    cases m with
    | zero =>
      cases l with
      | nil => simp at hl
      | cons a as =>
        have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst this; simp [pShiftRevAux, evalP]
    | succ m2 =>
      set s := pShiftStep (m2 + 2) 0 l with hs_def
      have hslen : s.length = m2 + 2 := by rw [hs_def, pShiftStep_length, hl]
      have hne : s ≠ [] := by intro h; rw [h] at hslen; simp at hslen
      have hsplit : s = s.dropLast ++ [s.getLast hne] := (List.dropLast_append_getLast hne).symm
      set q := s.dropLast with hq_def
      set r := s.getLast hne with hr_def
      have hqlen : q.length = m2 + 1 := by rw [hq_def, List.length_dropLast, hslen]; omega
      have hsyn := evalP_rev_pShiftStep_eq l 0 (x + 1) q r (by rw [hl]; exact hsplit)
      simp only [Int.cast_zero, zero_mul, sub_zero, add_sub_cancel_right] at hsyn
      have hstep : pShiftRevAux (m2 + 2) l = pShiftRevAux (m2 + 1) q ++ [r] := by
        simp only [pShiftRevAux, ← hs_def]
        rw [hsplit]
        have := pShiftRevAux_split (m2 + 1) (q ++ [r]) (by simp [hqlen])
        rw [this, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      rw [hstep, List.reverse_append, List.reverse_singleton, List.singleton_append, evalP_cons,
        ih q hqlen, hsyn]

theorem evalP_pShift1Fast (p : List Int) (x : ℝ) :
    evalP (pShift1Fast p) x = evalP p (x + 1) := by
  unfold pShift1Fast
  have h := evalP_rev_pShiftRevAux p.length p.reverse (by simp) x
  simpa using h

theorem evalP_pShiftRev_eq (p : List Int) (x : ℝ) :
    evalP (pShiftRevAux p.length p).reverse x = evalP p.reverse (x + 1) :=
  evalP_rev_pShiftRevAux p.length p rfl x

theorem evalP_pShift1Fast_eq_pShift1 (p : List Int) (x : ℝ) :
    evalP (pShift1Fast p) x = evalP (pShift1 p) x := by
  rw [evalP_pShift1Fast, evalP_pShift1]

theorem mobiusVcaFast_nonneg_on (nL nH Dx : Int) (hDx : 0 < (Dx : ℝ)) (hnH : 0 < (nH : ℝ))
    (p : List Int) (h : allNonneg (pMobiusVcaFast nL nH Dx p) = true)
    {t : ℝ} (htL : (nL : ℝ) / (Dx : ℝ) ≤ t) (htR : t ≤ ((nL : ℝ) + (nH : ℝ)) / (Dx : ℝ)) :
    0 ≤ evalP p t := by
  set q := pAffine nL nH Dx p with hq_def
  set v := ((Dx : ℝ) * t - (nL : ℝ)) / (nH : ℝ) with hv_def
  have hDx_ne : (Dx : ℝ) ≠ 0 := ne_of_gt hDx
  have ht_eq : ((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ) = t := by
    rw [hv_def]; field_simp [ne_of_gt hnH, hDx_ne]; ring
  have hq_eq : evalP q v = (Dx : ℝ) ^ (p.length - 1) * evalP p t := by
    rw [hq_def, evalP_pAffine nL nH Dx hDx_ne p v, ht_eq]
  have hpow_pos : 0 < (Dx : ℝ) ^ (p.length - 1) := pow_pos hDx _
  suffices hqv : 0 ≤ evalP q v by
    rw [hq_eq] at hqv
    exact nonneg_of_mul_nonneg_right hqv hpow_pos
  have hv0 : 0 ≤ v := by
    rw [hv_def]; apply div_nonneg _ hnH.le
    have := (div_le_iff₀ hDx).mp htL; linarith
  have hv1 : v ≤ 1 := by
    rw [hv_def, div_le_one hnH]
    have := (le_div_iff₀ hDx).mp htR; linarith
  have hpos_all : ∀ w : ℝ, 0 < w → w ≤ 1 → 0 ≤ evalP q w := by
    intro w hw0 hw1
    set y := (1 - w) / w
    have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hw1) hw0.le
    have h1py_eq : 1 + y = 1 / w := by simp [y]; field_simp [ne_of_gt hw0]; ring
    have h1py_pos : 0 < 1 + y := by rw [h1py_eq]; exact div_pos one_pos hw0
    have hw_inv : 1 / (1 + y) = w := by rw [h1py_eq]; field_simp [ne_of_gt hw0]
    have hid : (1 + y) ^ (q.length - 1) * evalP q w = evalP (pMobiusVcaFast nL nH Dx p) y := by
      rw [pMobiusVcaFast, ← hq_def, evalP_pShiftRev_eq, show y + 1 = 1 + y by ring,
        ← evalP_reverse_inv q (1 + y) (ne_of_gt h1py_pos), hw_inv]
    have hnn := evalP_nonneg_of_allNonneg _ h hy0
    rw [← hid] at hnn
    exact nonneg_of_mul_nonneg_right hnn (pow_pos h1py_pos _)
  rcases eq_or_lt_of_le hv0 with hv_zero | hv_pos
  · rw [← hv_zero]
    have hcont : Continuous (evalP q) := by
      clear hpos_all; induction q with
      | nil => exact continuous_const
      | cons _ _ ih => exact continuous_const.add (continuous_id.mul ih)
    by_contra hneg
    push Not at hneg
    have hopen : IsOpen {w : ℝ | evalP q w < 0} := isOpen_lt hcont continuous_const
    obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hopen 0 hneg
    set w := min (δ / 2) (1 / 2)
    have hw0 : 0 < w := lt_min (by linarith) (by norm_num)
    have hw1 : w ≤ 1 := le_trans (min_le_right ..) (by norm_num)
    have hwd : dist w 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hw0]
      exact lt_of_le_of_lt (min_le_left ..) (by linarith)
    have hlt : evalP q w < 0 := hδ hwd
    have hge : 0 ≤ evalP q w := hpos_all w hw0 hw1
    linarith
  · exact hpos_all v hv_pos hv1

theorem vcaCheckRecFast_sound (fuel : Nat) (nL nH Dx : Int) (hDx : 0 < (Dx : ℝ)) (hnH : 0 < (nH : ℝ))
    (p : List Int) (h : vcaCheckRecFast fuel nL nH Dx p = true)
    {t : ℝ} (htL : (nL : ℝ) / (Dx : ℝ) ≤ t) (htR : t ≤ ((nL : ℝ) + (nH : ℝ)) / (Dx : ℝ)) :
    0 ≤ evalP p t := by
  induction fuel generalizing nL Dx with
  | zero =>
    unfold vcaCheckRecFast at h
    split_ifs at h with ha
    · exact mobiusVcaFast_nonneg_on nL nH Dx hDx hnH p ha htL htR
  | succ f ih =>
    unfold vcaCheckRecFast at h
    split_ifs at h with ha
    · exact mobiusVcaFast_nonneg_on nL nH Dx hDx hnH p ha htL htR
    · rw [Bool.and_eq_true] at h
      have h2Dx : 0 < ((2 * Dx : Int) : ℝ) := by push_cast; linarith
      set mid := ((2 * nL + nH : Int) : ℝ) / ((2 * Dx : Int) : ℝ) with hmid
      by_cases htm : t ≤ mid
      · apply ih (2 * nL) (2 * Dx) h2Dx h.1
        · push_cast; have : (nL : ℝ) / (Dx : ℝ) = (2 * (nL : ℝ)) / (2 * (Dx : ℝ)) := by field_simp [ne_of_gt hDx]
          linarith
        · rw [hmid] at htm; push_cast at htm ⊢; exact htm
      · apply ih (2 * nL + nH) (2 * Dx) h2Dx h.2
        · linarith
        · push_cast at htR ⊢
          have : ((nL : ℝ) + (nH : ℝ)) / (Dx : ℝ) = (2 * (nL : ℝ) + (nH : ℝ) + (nH : ℝ)) / (2 * (Dx : ℝ)) := by
            field_simp [ne_of_gt hDx]; ring
          linarith


def pMulH : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q =>
    if a == 0 then 0 :: pMulH as q
    else pAdd (pScale a q) (0 :: pMulH as q)

def convDivAtH (r : Nat) : Int :=
  match convDivListData[r]? with | some v => v | none => 0

def mulConvDivH (r : Nat) : List Int → List Int
  | [] => []
  | w :: ws => (if w == 0 then 0 else w * convDivAtH r) :: mulConvDivH (r + 1) ws

def deltaContribH (d : Int) : List Int :=
  let raw := jumpDerivTableData.foldl (fun acc ei =>
    jumpDerivTableData.foldl (fun acc2 ej =>
      if ej.1 - ei.1 == d then
        pAdd acc2 (0 :: pMulH ei.2 (pAltSign ej.2))
      else acc2) acc) []
  shiftDeltaPoly d (mulConvDivH 0 raw)

def initGPolyH : List Int :=
  let ds := jumpDerivTableData.foldl (fun acc ei =>
    jumpDerivTableData.foldl (fun acc2 ej =>
      let d := ej.1 - ei.1
      if decide (xDen ≤ d) then insertSortedUnique d acc2 else acc2) acc) []
  ds.foldl (fun acc d => pAdd acc (deltaContribH d)) []

def checkLagSweepTo (uHi : Int) (gCur : List Int) (ds : List Int) (uEnd : Int) (gEnd : List Int) : Bool :=
  match ds with
  | [] => decide (uHi == uEnd) && pEq gCur gEnd
  | d :: rest =>
    checkLagCellVcaFast d uHi gCur &&
    checkLagSweepTo d (pAdd gCur (deltaContribH d)) rest uEnd gEnd

def checkLagSweepEnd (uHi : Int) (gCur : List Int) : List Int → Bool
  | [] => checkLagCellVcaFast 0 uHi gCur
  | d :: rest =>
    checkLagCellVcaFast d uHi gCur &&
    checkLagSweepEnd d (pAdd gCur (deltaContribH d)) rest

end C1cLB
