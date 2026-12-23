module

public import C1cLB.PolySound
public import C1cLB.JumpConv
public import C1cLB.JumpCheck
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

open MeasureTheory Set

namespace C1cLB


lemma xDen_pos_int : (0 : Int) < xDen := by
  unfold xDen xExp; positivity

lemma xDen_pos_real : (0 : ℝ) < (xDen : ℝ) := by
  exact_mod_cast xDen_pos_int

lemma cDen_pos_real : (0 : ℝ) < (cDen : ℝ) := by
  unfold cDen cExp; positivity

lemma convFact_pos : 0 < convFact := by
  have hpos : ∀ n, 0 < factNat n := by
    intro n; induction n with
    | zero => simp [factNat]
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
  exact hpos dMaxConv

lemma massLcm_pos : 0 < massLcm := by
  have hpos : ∀ n, 0 < lcmRange n := by
    intro n; induction n with
    | zero => simp [lcmRange]
    | succ k ih =>
      simp only [lcmRange, lcmNat]
      have hne : (k + 1 == 0 || lcmRange k == 0) = false := by
        simp [Nat.ne_of_gt ih]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hg : 0 < Nat.gcd (k + 1) (lcmRange k) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos k)
      have hle : Nat.gcd (k + 1) (lcmRange k) ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) (Nat.gcd_dvd_left _ _)
      exact Nat.mul_pos (Nat.div_pos hle hg) ih
  exact hpos 31

lemma massDen_pos_real : (0 : ℝ) < (massDen : ℝ) := by
  unfold massDen
  have hx := xDen_pos_real
  have hc := cDen_pos_real
  have hl : (0 : ℝ) < (massLcm : ℝ) := by exact_mod_cast massLcm_pos
  simp only [Int.cast_mul, Int.cast_pow]
  exact mul_pos (mul_pos hc (pow_pos hx _)) hl

lemma gDen_pos_real : (0 : ℝ) < (gDen : ℝ) := by
  unfold gDen
  have hx := xDen_pos_real
  have hc := cDen_pos_real
  have hf : (0 : ℝ) < (convFact : ℝ) := by exact_mod_cast convFact_pos
  simp only [Int.cast_mul, Int.cast_pow]
  exact mul_pos (mul_pos (pow_pos hc _) (pow_pos hx _)) hf

lemma tCertDen_pos_real : (0 : ℝ) < (tCertDen : ℝ) := by
  unfold tCertDen; norm_num

lemma targetDen_pos_real : (0 : ℝ) < (targetDen : ℝ) := by
  unfold targetDen; norm_num

noncomputable def scalePieceReal : ℝ :=
  (cDen : ℝ) * (xDen : ℝ) ^ dMaxPiece

lemma scalePieceReal_pos : 0 < scalePieceReal := by
  unfold scalePieceReal
  exact mul_pos cDen_pos_real (pow_pos xDen_pos_real _)

lemma tp_mul_pos_scale (r : Nat) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    tp r (s * u) = s ^ r * tp r u := by
  unfold tp
  by_cases hu : 0 < u
  · have hsu : 0 < s * u := mul_pos hs hu
    simp [hsu, hu, mul_pow, mul_div_assoc]
  · have hsu : ¬ (0 < s * u) := by
      intro h; exact hu ((mul_pos_iff_of_pos_left hs).mp h)
    simp [hsu, hu]

lemma evalP_pAltSignAux (k : Nat) (p : List Int) (x : ℝ) :
    evalP (pAltSignAux k p) x =
      (if k % 2 == 0 then -1 else 1) * evalP p (-x) := by
  induction p generalizing k with
  | nil => simp [pAltSignAux, evalP]
  | cons c cs ih =>
    simp only [pAltSignAux, evalP_cons]
    rw [ih (k + 1)]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]; ring
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

lemma evalP_pAltSign (p : List Int) (x : ℝ) :
    evalP (pAltSign p) x = -evalP p (-x) := by
  simpa [pAltSign] using evalP_pAltSignAux 0 p x

lemma evalP_pFlipOddAux (k : Nat) (p : List Int) (x : ℝ) :
    evalP (pFlipOddAux k p) x =
      (if k % 2 == 0 then 1 else -1) * evalP p (-x) := by
  induction p generalizing k with
  | nil => simp [pFlipOddAux, evalP]
  | cons c cs ih =>
    simp only [pFlipOddAux, evalP_cons]
    rw [ih (k + 1)]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]; ring

lemma evalP_pFlipOdd (p : List Int) (x : ℝ) :
    evalP (pFlipOdd p) x = evalP p (-x) := by
  simpa [pFlipOdd] using evalP_pFlipOddAux 0 p x

lemma evalP_pShiftScale (d : Int) (p : List Int) (x : ℝ) :
    evalP (pShiftScale d p) x = evalP p ((d : ℝ) + x) := by
  induction p with
  | nil => simp [pShiftScale, evalP]
  | cons c cs ih =>
    simp only [pShiftScale, evalP_pAdd, evalP_cons, evalP_nil, evalP_pMulLin, ih]
    push_cast; ring

lemma evalP_pZeroSub (p : List Int) (c : Int) (x : ℝ) :
    evalP (pZeroSub p c) x = evalP p x - (c : ℝ) := by
  cases p with
  | nil => simp [pZeroSub, evalP]
  | cons a ps => simp [pZeroSub, evalP]; ring

lemma evalP_pTrimAux (p : List Int) (x : ℝ) :
    evalP (pTrimAux p) x = evalP p x := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [pTrimAux]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hps : pTrimAux ps = [] := by
        cases h' : pTrimAux ps with
        | nil => rfl
        | cons _ _ => simp [h'] at h
      rw [hps] at ih
      simp [evalP, h.2, ← ih]
    · simp [evalP, ih]

lemma evalP_of_pEq {p q : List Int} (h : pEq p q = true) (x : ℝ) :
    evalP p x = evalP q x := by
  simp only [pEq, beq_iff_eq] at h
  rw [← evalP_pTrimAux p x, ← evalP_pTrimAux q x, h]

lemma evalP_replicate_zero_append (r : Nat) (w : Int) (x : ℝ) :
    evalP (List.replicate r (0 : Int) ++ [w]) x = (w : ℝ) * x ^ r := by
  induction r with
  | zero => simp [evalP]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalP_cons, Int.cast_zero, zero_add,
      ih, pow_succ]
    ring


noncomputable def evalTpLeft (k : Nat) : List Int → ℝ → ℝ
  | [], _ => 0
  | v :: vs, u => (v : ℝ) * tp k u + evalTpLeft (k + 1) vs u

noncomputable def evalTpRight (k : Nat) : List Int → ℝ → ℝ
  | [], _ => 0
  | v :: vs, u =>
    (if k % 2 == 0 then -(v : ℝ) else (v : ℝ)) * tp k u + evalTpRight (k + 1) vs u

lemma evalTpLeft_of_nonpos (k : Nat) (j : List Int) {u : ℝ} (hu : u ≤ 0) :
    evalTpLeft k j u = 0 := by
  induction j generalizing k with
  | nil => rfl
  | cons v vs ih => simp [evalTpLeft, tp_of_nonpos hu, ih]

lemma evalTpRight_of_nonpos (k : Nat) (j : List Int) {u : ℝ} (hu : u ≤ 0) :
    evalTpRight k j u = 0 := by
  induction j generalizing k with
  | nil => rfl
  | cons v vs ih => simp [evalTpRight, tp_of_nonpos hu, ih]

lemma factNat_eq_factorial (n : Nat) : factNat n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [factNat, Nat.factorial_succ, ih]

lemma evalTpLeft_mulFactAux (k fact : Nat) (hf : fact = Nat.factorial k) (p : List Int)
    {u : ℝ} (hu : 0 < u) :
    evalTpLeft k (mulFactAux k fact p) u = u ^ k * evalP p u := by
  induction p generalizing k fact with
  | nil => simp [mulFactAux, evalTpLeft, evalP]
  | cons b bs ih =>
    have hfpos : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    simp only [mulFactAux, evalTpLeft, tp_of_pos hu, evalP_cons]
    rw [ih (k + 1) (fact * (k + 1)) (by rw [hf, Nat.factorial_succ]; ring)]
    rw [hf, Int.cast_mul, show ((Int.ofNat (Nat.factorial k) : Int) : ℝ) = (Nat.factorial k : ℝ) from Int.cast_natCast _, pow_succ]
    field_simp [hfpos]

lemma evalTpLeft_mulFact_pos (p : List Int) {u : ℝ} (hu : 0 < u) :
    evalTpLeft 0 (mulFact p) u = evalP p u := by
  simpa [mulFact] using evalTpLeft_mulFactAux 0 1 rfl p hu

lemma evalTpRight_mulFactAux (k fact : Nat) (hf : fact = Nat.factorial k) (p : List Int)
    {u : ℝ} (hu : 0 < u) :
    evalTpRight k (mulFactAux k fact p) u =
      (if k % 2 == 0 then -1 else 1) * u ^ k * evalP p (-u) := by
  induction p generalizing k fact with
  | nil => simp [mulFactAux, evalTpRight, evalP]
  | cons b bs ih =>
    have hfpos : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    simp only [mulFactAux, evalTpRight, tp_of_pos hu, evalP_cons]
    rw [ih (k + 1) (fact * (k + 1)) (by rw [hf, Nat.factorial_succ]; ring)]
    rw [hf, Int.cast_mul, show ((Int.ofNat (Nat.factorial k) : Int) : ℝ) = (Nat.factorial k : ℝ) from Int.cast_natCast _, pow_succ]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]; field_simp [hfpos]; ring
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]; field_simp [hfpos]

lemma evalTpRight_mulFact_pos (p : List Int) {u : ℝ} (hu : 0 < u) :
    evalTpRight 0 (mulFact p) u = -evalP p (-u) := by
  simpa [mulFact] using evalTpRight_mulFactAux 0 1 rfl p hu

lemma evalTpRight_mulFact_eq_pAltSign (p : List Int) {u : ℝ} (hu : 0 < u) :
    evalTpRight 0 (mulFact p) u = evalP (pAltSign p) u := by
  rw [evalTpRight_mulFact_pos p hu, evalP_pAltSign]


lemma evalP_scalePolyToUAux (dMax k : Nat) (cs : List Int) (x : ℝ)
    (hlen : k + cs.length ≤ dMax + 1) :
    evalP (scalePolyToUAux dMax k cs) ((xDen : ℝ) * x) =
      (xDen : ℝ) ^ (dMax - k) * evalP cs x := by
  induction cs generalizing k with
  | nil => simp [scalePolyToUAux, evalP]
  | cons c rest ih =>
    simp only [scalePolyToUAux, evalP_cons, Int.cast_mul, Int.cast_pow, List.length_cons] at hlen ⊢
    rw [ih (k + 1) (by omega)]
    cases rest with
    | nil => simp [evalP, mul_comm]
    | cons c2 rest2 =>
      have hk : dMax - k = (dMax - (k + 1)) + 1 := by
        simp only [List.length_cons] at hlen; omega
      rw [hk, pow_succ]
      ring

lemma evalP_pieceToU (cs : List Int) (x : ℝ) (hlen : cs.length ≤ dMaxPiece + 1) :
    evalP (pieceToU cs) ((xDen : ℝ) * x) = (xDen : ℝ) ^ dMaxPiece * evalP cs x := by
  simpa [pieceToU] using evalP_scalePolyToUAux dMaxPiece 0 cs x (by omega)

lemma integral_pow_from_zero (k : Nat) (L : ℝ) :
    ∫ u in (0 : ℝ)..L, u ^ k = L ^ (k + 1) / ((k + 1 : Nat) : ℝ) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t => t ^ (k + 1) / ((k + 1 : Nat) : ℝ)) (x ^ k) x := by
    intro x _
    have h1 := (hasDerivAt_id' x).pow (k + 1)
    have h2 := h1.div_const ((k + 1 : Nat) : ℝ)
    have hk : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
    convert h2 using 1; simp only [Nat.add_sub_cancel]; field_simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [zero_pow (Nat.succ_ne_zero k)]

lemma continuous_evalP (p : List Int) : Continuous (evalP p) := by
  induction p with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

lemma lcmRange_dvd (n m : Nat) (hm : 1 ≤ m) (hmn : m ≤ n) : m ∣ lcmRange n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [lcmRange, lcmNat]
    have hpos : 0 < lcmRange k := by
      clear ih hm hmn
      induction k with
      | zero => simp [lcmRange]
      | succ j ihj =>
        simp only [lcmRange, lcmNat]
        have hne : (j + 1 == 0 || lcmRange j == 0) = false := by simp [Nat.ne_of_gt ihj]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hg : 0 < Nat.gcd (j + 1) (lcmRange j) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos j)
        exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) (Nat.gcd_dvd_left _ _)) hg) ihj
    have hne : (k + 1 == 0 || lcmRange k == 0) = false := by simp [Nat.ne_of_gt hpos]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hmul_eq : (k + 1) / Nat.gcd (k + 1) (lcmRange k) * lcmRange k = Nat.lcm (k + 1) (lcmRange k) := by
      unfold Nat.lcm
      exact Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _) _
    rw [hmul_eq]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_right _ _)

lemma massLcm_div_cast (k : Nat) (hk : k ≤ 30) :
    ((massLcm / (k + 1) : Nat) : ℝ) = (massLcm : ℝ) / ((k + 1 : Nat) : ℝ) := by
  have hdvd : (k + 1) ∣ massLcm := lcmRange_dvd 31 (k + 1) (by omega) (by omega)
  have hmul : (massLcm / (k + 1)) * (k + 1) = massLcm := Nat.div_mul_cancel hdvd
  have hmulR : ((massLcm / (k + 1) : Nat) : ℝ) * ((k + 1 : Nat) : ℝ) = (massLcm : ℝ) := by
    exact_mod_cast hmul
  exact (eq_div_iff (by positivity)).mpr hmulR

lemma integral_evalP_pieceToU_aux (L : Int) (k : Nat) (lpow : Int) (cs : List Int)
    (hlp : lpow = L ^ (k + 1)) (hlen : k + cs.length ≤ 31) :
    ∫ u in (0 : ℝ)..(L : ℝ), u ^ k * evalP (scalePolyToUAux 30 k cs) u =
      (pieceMassIntAux L k lpow cs : ℝ) / ((xDen : ℝ) ^ 0 * (massLcm : ℝ)) := by
  induction cs generalizing k lpow with
  | nil => simp [scalePolyToUAux, evalP, pieceMassIntAux]
  | cons c rest ih =>
    simp only [scalePolyToUAux, evalP_cons, pieceMassIntAux, List.length_cons] at hlen ⊢
    have hcont1 : IntervalIntegrable (fun u : ℝ =>
        (c * xDen ^ (30 - k) : Int) * u ^ k) volume 0 (L : ℝ) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hcont2 : IntervalIntegrable (fun u : ℝ =>
        u ^ (k + 1) * evalP (scalePolyToUAux 30 (k + 1) rest) u) volume 0 (L : ℝ) :=
      ((continuous_pow (k + 1)).mul (continuous_evalP _)).intervalIntegrable _ _
    have hsplit : (fun u : ℝ => u ^ k * (((c * xDen ^ (30 - k) : Int) : ℝ) +
          u * evalP (scalePolyToUAux 30 (k + 1) rest) u)) =
        (fun u : ℝ => ((c * xDen ^ (30 - k) : Int) : ℝ) * u ^ k +
          u ^ (k + 1) * evalP (scalePolyToUAux 30 (k + 1) rest) u) := by
      funext u; rw [pow_succ]; ring
    rw [hsplit, intervalIntegral.integral_add hcont1 hcont2,
      intervalIntegral.integral_const_mul, integral_pow_from_zero,
      ih (k + 1) (lpow * L) (by rw [hlp, ← pow_succ]) (by omega)]
    have hml : (massLcm : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast massLcm_pos)
    have hdiv := massLcm_div_cast k (by omega)
    rw [hlp]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, pow_zero, one_mul]
    rw [show ((Int.ofNat (massLcm / (k + 1)) : Int) : ℝ) = ((massLcm / (k + 1) : Nat) : ℝ) from Int.cast_natCast _, hdiv]
    push_cast
    field_simp [hml]

lemma integral_pieceToU_eq_mass (pc : Int × Int × List Int)
    (hlen : pc.2.2.length ≤ dMaxPiece + 1) :
    ∫ x in ((pc.1 : ℝ) / (xDen : ℝ))..((pc.2.1 : ℝ) / (xDen : ℝ)),
      evalP (pieceToU pc.2.2) ((xDen : ℝ) * x - (pc.1 : ℝ)) / scalePieceReal =
    (pieceMassInt pc : ℝ) / (massDen : ℝ) := by
  have hx := ne_of_gt xDen_pos_real
  have hc := ne_of_gt cDen_pos_real
  have hml : (massLcm : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast massLcm_pos)
  set a : ℝ := (pc.1 : ℝ) / (xDen : ℝ)
  set b : ℝ := (pc.2.1 : ℝ) / (xDen : ℝ)
  set L : Int := pc.2.1 - pc.1
  have hsub : ∫ x in a..b, evalP (pieceToU pc.2.2) ((xDen : ℝ) * x - (pc.1 : ℝ)) =
      (1 / (xDen : ℝ)) * ∫ u in (0 : ℝ)..(L : ℝ), evalP (pieceToU pc.2.2) u := by
    have := intervalIntegral.integral_comp_mul_sub
      (f := fun u => evalP (pieceToU pc.2.2) u) hx (pc.1 : ℝ) (a := a) (b := b)
    have ha : (xDen : ℝ) * a - (pc.1 : ℝ) = 0 := by simp [a]; field_simp [hx]; ring
    have hb : (xDen : ℝ) * b - (pc.1 : ℝ) = (L : ℝ) := by simp [b, L]; field_simp [hx]
    rw [ha, hb] at this
    simpa [one_div, smul_eq_mul] using this
  rw [intervalIntegral.integral_div, hsub]
  have h0 := integral_evalP_pieceToU_aux L 0 L pc.2.2 (by simp) (by simpa [dMaxPiece] using hlen)
  simp only [pow_zero, one_mul] at h0
  change (1 / (xDen : ℝ) * ∫ u in (0 : ℝ)..(L : ℝ), evalP (scalePolyToUAux 30 0 pc.2.2) u) /
    scalePieceReal = (pieceMassInt pc : ℝ) / (massDen : ℝ)
  rw [h0]
  unfold pieceMassInt massDen scalePieceReal dMaxPiece
  simp only [Int.cast_mul, Int.cast_pow, show ((Int.ofNat massLcm : Int) : ℝ) = (massLcm : ℝ) from Int.cast_natCast _]
  field_simp [hx, hc, hml]
  ring


lemma evalP_shiftDeltaPolyAux (d : Int) (pow acc : List Int) (wd : List Int) (x : ℝ) :
    evalP (shiftDeltaPolyAux d pow acc wd) x =
      evalP acc x + evalP pow x * evalP wd ((d : ℝ) - x) := by
  induction wd generalizing pow acc with
  | nil => simp [shiftDeltaPolyAux, evalP]
  | cons w ws ih =>
    simp only [shiftDeltaPolyAux]
    have hacc : evalP (if w == 0 then acc else pAdd acc (pScale w pow)) x =
        evalP acc x + (w : ℝ) * evalP pow x := by
      split_ifs with hw
      · simp only [beq_iff_eq] at hw; simp [hw]
      · rw [evalP_pAdd, evalP_pScale]
    cases ws with
    | nil =>
      simp only [shiftDeltaPolyAux, evalP_cons, evalP_nil, mul_zero, add_zero, hacc]
      ring
    | cons w2 ws2 =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih, hacc, evalP_pMulLin]
      simp only [evalP_cons, Int.cast_neg]
      ring

lemma evalP_shiftDeltaPoly (d : Int) (wd : List Int) (x : ℝ) :
    evalP (shiftDeltaPoly d wd) x = evalP wd ((d : ℝ) - x) := by
  simpa [shiftDeltaPoly, evalP] using evalP_shiftDeltaPolyAux d [1] [] wd x

lemma convDivListAux_get (r cur n i : Nat) (hcur : cur = Nat.factorial r) (hi : i ≤ n) :
    (convDivListAux r cur n)[i]? = some (Int.ofNat (convFact / Nat.factorial (r + i))) := by
  induction n generalizing r cur i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [convDivListAux, hcur]
  | succ m ih =>
    cases i with
    | zero => simp [convDivListAux, hcur]
    | succ j =>
      simp only [convDivListAux, List.getElem?_cons_succ]
      have h := ih (r + 1) (cur * (r + 1)) j (by rw [hcur, Nat.factorial_succ]; ring) (by omega)
      simpa [show r + 1 + j = r + (j + 1) by omega] using h

lemma convDivAt_eq (r : Nat) (hr : r ≤ dMaxConv) :
    convDivAt r = Int.ofNat (convFact / Nat.factorial r) := by
  unfold convDivAt convDivList
  rw [convDivListAux_get 0 1 dMaxConv r rfl hr]
  simp

lemma convDivAt_cast_real (r : Nat) (hr : r ≤ dMaxConv) :
    (convDivAt r : ℝ) = (convFact : ℝ) / (Nat.factorial r : ℝ) := by
  rw [convDivAt_eq r hr]
  have hdvd : Nat.factorial r ∣ convFact := by
    unfold convFact
    rw [factNat_eq_factorial]
    exact Nat.factorial_dvd_factorial hr
  have hfpos : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  have hmul : (convFact / Nat.factorial r) * Nat.factorial r = convFact :=
    Nat.div_mul_cancel hdvd
  have hmulR : ((convFact / Nat.factorial r : Nat) : ℝ) * (Nat.factorial r : ℝ) =
      (convFact : ℝ) := by exact_mod_cast hmul
  rw [show ((Int.ofNat (convFact / Nat.factorial r) : Int) : ℝ) =
      ((convFact / Nat.factorial r : Nat) : ℝ) from Int.cast_natCast _]
  exact (eq_div_iff hfpos).mpr hmulR

lemma evalP_convolveJumpRow (p : Nat) (vi : Int) (jj : List Int) (q : Nat)
    (acc : List Int) {u : ℝ} (hu : 0 < u) (hmax : p + q + jj.length ≤ dMaxConv) :
    evalP (convolveJumpRow p vi jj q acc) u =
      evalP acc u + (convFact : ℝ) * ∑ j ∈ Finset.range jj.length,
        (if (q + j) % 2 == 0 then (-1 : ℝ) else 1) * (vi : ℝ) * (jj[j]! : ℝ) *
          tp (p + (q + j) + 1) u := by
  induction jj generalizing q acc with
  | nil => simp [convolveJumpRow]
  | cons vj jjs ih =>
    simp only [convolveJumpRow, List.length_cons] at hmax ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, List.getElem!_cons_zero]
    set acc1 := if vj == 0 then acc else
      pAdd acc (List.replicate (p + q + 1) (0 : Int) ++
        [(if q % 2 == 0 then -1 else 1) * vi * vj * convDivAt (p + q + 1)])
    rw [ih (q + 1) acc1 (by omega)]
    have hstep_sum :
        ∑ j ∈ Finset.range jjs.length,
          (if (q + (j + 1)) % 2 == 0 then (-1 : ℝ) else 1) * (vi : ℝ) *
            ((vj :: jjs)[j + 1]! : ℝ) * tp (p + (q + (j + 1)) + 1) u =
        ∑ j ∈ Finset.range jjs.length,
          (if (q + 1 + j) % 2 == 0 then (-1 : ℝ) else 1) * (vi : ℝ) *
            (jjs[j]! : ℝ) * tp (p + (q + 1 + j) + 1) u := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi : q + (j + 1) = q + 1 + j := by omega
      simp [hi]
    rw [hstep_sum]
    have hterm : evalP acc1 u = evalP acc u +
        (convFact : ℝ) * ((if q % 2 == 0 then (-1 : ℝ) else 1) * (vi : ℝ) * (vj : ℝ) *
          tp (p + q + 1) u) := by
      unfold acc1
      by_cases hvj : vj = 0
      · simp [hvj]
      · have hne : (vj == 0) = false := by simp [hvj]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [evalP_pAdd, evalP_replicate_zero_append]
        have hr : p + q + 1 ≤ dMaxConv := by omega
        rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, convDivAt_cast_real (p + q + 1) hr,
          tp_of_pos hu]
        by_cases hq : q % 2 = 0 <;> simp [hq] <;> ring
    rw [hterm]
    ring

lemma evalP_convolveJumpsAux (ji : List Int) (p : Nat) (jj : List Int) (acc : List Int)
    {u : ℝ} (hu : 0 < u) (hmax : p + ji.length + jj.length ≤ dMaxConv + 1) :
    evalP (convolveJumpsAux ji p jj acc) u =
      evalP acc u + (convFact : ℝ) * ∑ i ∈ Finset.range ji.length,
        ∑ j ∈ Finset.range jj.length,
          (if j % 2 == 0 then (-1 : ℝ) else 1) * (ji[i]! : ℝ) * (jj[j]! : ℝ) *
            tp ((p + i) + j + 1) u := by
  induction ji generalizing p acc with
  | nil => simp [convolveJumpsAux]
  | cons vi jis ih =>
    simp only [convolveJumpsAux, List.length_cons] at hmax ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, List.getElem!_cons_zero]
    set acc1 := if vi == 0 then acc else convolveJumpRow p vi jj 0 acc
    rw [ih (p + 1) acc1 (by omega)]
    have hstep_sum :
        ∑ i ∈ Finset.range jis.length, ∑ j ∈ Finset.range jj.length,
          (if j % 2 == 0 then (-1 : ℝ) else 1) * ((vi :: jis)[i + 1]! : ℝ) * (jj[j]! : ℝ) *
            tp ((p + (i + 1)) + j + 1) u =
        ∑ i ∈ Finset.range jis.length, ∑ j ∈ Finset.range jj.length,
          (if j % 2 == 0 then (-1 : ℝ) else 1) * (jis[i]! : ℝ) * (jj[j]! : ℝ) *
            tp ((p + 1 + i) + j + 1) u := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi : p + (i + 1) = p + 1 + i := by omega
      simp [hi]
    rw [hstep_sum]
    have hrow : evalP acc1 u = evalP acc u +
        (convFact : ℝ) * ∑ j ∈ Finset.range jj.length,
          (if j % 2 == 0 then (-1 : ℝ) else 1) * (vi : ℝ) * (jj[j]! : ℝ) *
            tp (p + j + 1) u := by
      unfold acc1
      split_ifs with hvi
      · simp only [beq_iff_eq] at hvi; simp [hvi]
      · simpa using evalP_convolveJumpRow p vi jj 0 acc hu (by omega)
    rw [hrow]
    ring

lemma evalP_deltaWeightPolyFast_pos (ji jj : List Int) {u : ℝ} (hu : 0 < u)
    (hmax : ji.length + jj.length ≤ dMaxConv + 1) :
    evalP (deltaWeightPolyFast ji jj) u =
      (convFact : ℝ) * ∑ i ∈ Finset.range ji.length,
        ∑ j ∈ Finset.range jj.length,
          (if j % 2 == 0 then (-1 : ℝ) else 1) * (ji[i]! : ℝ) * (jj[j]! : ℝ) *
            tp (i + j + 1) u := by
  simpa [deltaWeightPolyFast, evalP] using
    evalP_convolveJumpsAux ji 0 jj [] hu (by omega)

lemma evalP_deltaWeightPolyFast_zero (ji jj : List Int)
    (_hmax : ji.length + jj.length ≤ dMaxConv + 1) :
    evalP (deltaWeightPolyFast ji jj) 0 = 0 := by
  have hzero_row : ∀ (p : Nat) (vi : Int) (jl : List Int) (q : Nat) (acc : List Int),
      evalP acc 0 = 0 → evalP (convolveJumpRow p vi jl q acc) 0 = 0 := by
    intro p vi jl; induction jl with
    | nil => intro q acc h; exact h
    | cons vj jjs ih =>
      intro q acc h
      simp only [convolveJumpRow]
      apply ih
      by_cases hvj : vj = 0
      · simpa [hvj] using h
      · have hne : (vj == 0) = false := by simp [hvj]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [evalP_pAdd, evalP_replicate_zero_append, h, zero_pow (by omega)]; ring
  have hzero_all : ∀ (il : List Int) (p : Nat) (acc : List Int),
      evalP acc 0 = 0 → evalP (convolveJumpsAux il p jj acc) 0 = 0 := by
    intro il; induction il with
    | nil => intro p acc h; exact h
    | cons vi jis ih =>
      intro p acc h
      simp only [convolveJumpsAux]
      apply ih
      split_ifs
      · exact h
      · exact hzero_row p vi jj 0 acc h
  exact hzero_all ji 0 [] rfl

lemma evalTpLeft_eq_sum (k : Nat) (j : List Int) (u : ℝ) :
    evalTpLeft k j u = ∑ i ∈ Finset.range j.length, (j[i]! : ℝ) * tp (k + i) u := by
  induction j generalizing k with
  | nil => simp [evalTpLeft]
  | cons v vs ih =>
    simp only [evalTpLeft, List.length_cons]
    rw [Finset.sum_range_succ', ih (k + 1)]
    simp only [Nat.add_zero, List.getElem!_cons_zero]
    have hrest : ∑ i ∈ Finset.range vs.length, ((v :: vs)[i + 1]! : ℝ) * tp (k + (i + 1)) u =
        ∑ i ∈ Finset.range vs.length, (vs[i]! : ℝ) * tp (k + 1 + i) u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : k + (i + 1) = k + 1 + i := by omega
      simp [hi]
    rw [hrest, add_comm]

lemma evalTpRight_eq_sum (k : Nat) (j : List Int) (u : ℝ) :
    evalTpRight k j u =
      ∑ i ∈ Finset.range j.length,
        (if (k + i) % 2 == 0 then -(j[i]! : ℝ) else (j[i]! : ℝ)) * tp (k + i) u := by
  induction j generalizing k with
  | nil => simp [evalTpRight]
  | cons v vs ih =>
    simp only [evalTpRight, List.length_cons]
    rw [Finset.sum_range_succ', ih (k + 1)]
    simp only [Nat.add_zero, List.getElem!_cons_zero]
    have hrest : ∑ i ∈ Finset.range vs.length,
          (if (k + (i + 1)) % 2 == 0 then -((v :: vs)[i + 1]! : ℝ) else ((v :: vs)[i + 1]! : ℝ)) *
            tp (k + (i + 1)) u =
        ∑ i ∈ Finset.range vs.length,
          (if (k + 1 + i) % 2 == 0 then -(vs[i]! : ℝ) else (vs[i]! : ℝ)) *
            tp (k + 1 + i) u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : k + (i + 1) = k + 1 + i := by omega
      simp [hi]
    rw [hrest, add_comm]

lemma integrable_sum_range (n : Nat) (f : Nat → ℝ → ℝ)
    (hf : ∀ i ∈ Finset.range n, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ Finset.range n, f i x) volume := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    have h2 := hf k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have heq : (fun x => ∑ i ∈ Finset.range (k + 1), f i x) =
        fun x => (∑ i ∈ Finset.range k, f i x) + f k x := by
      funext x; rw [Finset.sum_range_succ]
    rw [heq]; exact h1.add h2

lemma integral_sum_range (n : Nat) (f : Nat → ℝ → ℝ)
    (hf : ∀ i ∈ Finset.range n, Integrable (f i) volume) :
    ∫ x, ∑ i ∈ Finset.range n, f i x = ∑ i ∈ Finset.range n, ∫ x, f i x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfk : ∀ i ∈ Finset.range k, Integrable (f i) volume :=
      fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have h1 := integrable_sum_range k f hfk
    have h2 := hf k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have heq : (fun x => ∑ i ∈ Finset.range (k + 1), f i x) =
        fun x => (∑ i ∈ Finset.range k, f i x) + f k x := by
      funext x; rw [Finset.sum_range_succ]
    rw [heq, integral_add h1 h2, ih hfk, Finset.sum_range_succ]

lemma integrable_evalTpLeft_mul_evalTpRight (xi xj : Int) (ji jj : List Int) (t : ℝ) :
    Integrable (fun x : ℝ =>
      evalTpLeft 0 ji ((xDen : ℝ) * x - (xi : ℝ)) *
      evalTpRight 0 jj ((xj : ℝ) - (xDen : ℝ) * (x + t))) volume := by
  have hrew : (fun x : ℝ =>
      evalTpLeft 0 ji ((xDen : ℝ) * x - (xi : ℝ)) *
      evalTpRight 0 jj ((xj : ℝ) - (xDen : ℝ) * (x + t))) =
      fun x => ∑ i ∈ Finset.range ji.length, ∑ j ∈ Finset.range jj.length,
        ((ji[i]! : ℝ) * (if j % 2 == 0 then -(jj[j]! : ℝ) else (jj[j]! : ℝ)) *
          (xDen : ℝ) ^ i * (xDen : ℝ) ^ j) *
        (tp i (x - (xi : ℝ) / (xDen : ℝ)) *
          tp j (((xj : ℝ) / (xDen : ℝ) - t) - x)) := by
    funext x
    rw [evalTpLeft_eq_sum, evalTpRight_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxpos := xDen_pos_real
    have hxne := ne_of_gt hxpos
    have h1 : (xDen : ℝ) * x - (xi : ℝ) = (xDen : ℝ) * (x - (xi : ℝ) / (xDen : ℝ)) := by
      field_simp [hxne]
    have h2 : (xj : ℝ) - (xDen : ℝ) * (x + t) =
        (xDen : ℝ) * (((xj : ℝ) / (xDen : ℝ) - t) - x) := by
      field_simp [hxne]; ring
    simp only [Nat.zero_add, h1, h2, tp_mul_pos_scale _ hxpos]
    ring
  rw [hrew]
  refine integrable_sum_range _ _ fun i _ => integrable_sum_range _ _ fun j _ => ?_
  exact (integrable_tp_mul_tp i j _ _).const_mul _

lemma integral_evalTpLeft_mul_evalTpRight (xi xj : Int) (ji jj : List Int) (t : ℝ)
    (hmax : ji.length + jj.length ≤ dMaxConv + 1) :
    ∫ x : ℝ, evalTpLeft 0 ji ((xDen : ℝ) * x - (xi : ℝ)) *
      evalTpRight 0 jj ((xj : ℝ) - (xDen : ℝ) * (x + t)) =
    if (xDen : ℝ) * t < ((xj - xi : Int) : ℝ) then
      evalP (shiftDeltaPoly (xj - xi) (deltaWeightPolyFast ji jj)) ((xDen : ℝ) * t) /
        ((xDen : ℝ) * (convFact : ℝ))
    else 0 := by
  have hxpos := xDen_pos_real
  have hxne := ne_of_gt hxpos
  have hcfne : (convFact : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast convFact_pos)
  have hrew : (fun x : ℝ =>
      evalTpLeft 0 ji ((xDen : ℝ) * x - (xi : ℝ)) *
      evalTpRight 0 jj ((xj : ℝ) - (xDen : ℝ) * (x + t))) =
      fun x => ∑ i ∈ Finset.range ji.length, ∑ j ∈ Finset.range jj.length,
        ((ji[i]! : ℝ) * (if j % 2 == 0 then -(jj[j]! : ℝ) else (jj[j]! : ℝ)) *
          (xDen : ℝ) ^ i * (xDen : ℝ) ^ j) *
        (tp i (x - (xi : ℝ) / (xDen : ℝ)) *
          tp j (((xj : ℝ) / (xDen : ℝ) - t) - x)) := by
    funext x
    rw [evalTpLeft_eq_sum, evalTpRight_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (xDen : ℝ) * x - (xi : ℝ) = (xDen : ℝ) * (x - (xi : ℝ) / (xDen : ℝ)) := by
      field_simp [hxne]
    have h2 : (xj : ℝ) - (xDen : ℝ) * (x + t) =
        (xDen : ℝ) * (((xj : ℝ) / (xDen : ℝ) - t) - x) := by
      field_simp [hxne]; ring
    simp only [Nat.zero_add, h1, h2, tp_mul_pos_scale _ hxpos]
    ring
  rw [hrew, integral_sum_range _ _ fun i _ =>
    integrable_sum_range _ _ fun j _ => (integrable_tp_mul_tp i j _ _).const_mul _]
  have hsum :
      ∑ i ∈ Finset.range ji.length,
        ∫ x : ℝ, ∑ j ∈ Finset.range jj.length,
          ((ji[i]! : ℝ) * (if j % 2 == 0 then -(jj[j]! : ℝ) else (jj[j]! : ℝ)) *
            (xDen : ℝ) ^ i * (xDen : ℝ) ^ j) *
          (tp i (x - (xi : ℝ) / (xDen : ℝ)) *
            tp j (((xj : ℝ) / (xDen : ℝ) - t) - x)) =
      (1 / (xDen : ℝ)) * ∑ i ∈ Finset.range ji.length, ∑ j ∈ Finset.range jj.length,
        (if j % 2 == 0 then (-1 : ℝ) else 1) * (ji[i]! : ℝ) * (jj[j]! : ℝ) *
          tp (i + j + 1) (((xj - xi : Int) : ℝ) - (xDen : ℝ) * t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sum_range _ _ fun j _ => (integrable_tp_mul_tp i j _ _).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_tp_mul_tp]
    have hdiff : ((xj : ℝ) / (xDen : ℝ) - t) - (xi : ℝ) / (xDen : ℝ) =
        (((xj - xi : Int) : ℝ) - (xDen : ℝ) * t) / (xDen : ℝ) := by
      push_cast; field_simp [hxne]; ring
    have hscale : tp (i + j + 1) ((((xj - xi : Int) : ℝ) - (xDen : ℝ) * t) / (xDen : ℝ)) =
        tp (i + j + 1) (((xj - xi : Int) : ℝ) - (xDen : ℝ) * t) / (xDen : ℝ) ^ (i + j + 1) := by
      have h := tp_mul_pos_scale (i + j + 1) hxpos
        ((((xj - xi : Int) : ℝ) - (xDen : ℝ) * t) / (xDen : ℝ))
      rw [mul_div_cancel₀ _ hxne] at h
      exact (eq_div_iff (pow_ne_zero _ hxne)).mpr (by rw [mul_comm]; exact h.symm)
    rw [hdiff, hscale]
    have hpow : (xDen : ℝ) ^ (i + j + 1) = (xDen : ℝ) ^ i * (xDen : ℝ) ^ j * (xDen : ℝ) := by
      rw [pow_succ, pow_add]
    rw [hpow]
    by_cases hj : j % 2 = 0 <;> field_simp [hxne] <;> simp [hj]
  rw [hsum]
  by_cases hlt : (xDen : ℝ) * t < ((xj - xi : Int) : ℝ)
  · simp only [hlt, ↓reduceIte]
    have hupos : 0 < ((xj - xi : Int) : ℝ) - (xDen : ℝ) * t := sub_pos.mpr hlt
    rw [evalP_shiftDeltaPoly, evalP_deltaWeightPolyFast_pos ji jj hupos hmax]
    field_simp [hxne, hcfne]
  · simp only [hlt, ↓reduceIte]
    have hunonpos : ((xj - xi : Int) : ℝ) - (xDen : ℝ) * t ≤ 0 := by linarith
    have hz : ∀ i j, tp (i + j + 1) (((xj - xi : Int) : ℝ) - (xDen : ℝ) * t) = 0 := fun i j =>
      tp_of_nonpos hunonpos
    have hsz : (∑ i ∈ Finset.range ji.length, ∑ j ∈ Finset.range jj.length,
        (if j % 2 == 0 then (-1 : ℝ) else 1) * (ji[i]! : ℝ) * (jj[j]! : ℝ) *
          tp (i + j + 1) (((xj - xi : Int) : ℝ) - (xDen : ℝ) * t)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [hz i j, mul_zero]
    rw [hsz, mul_zero]

end C1cLB
