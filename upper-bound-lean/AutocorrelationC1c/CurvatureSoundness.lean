module

public import AutocorrelationC1c.RegionCheckAll


@[expose] public section

namespace AutocorrelationC1c

def verifyRegionMeta (idx : Nat) : Bool :=
  let R := dualRegions[idx]!
  let wSum := R.wNum[0]! + 2 * sumRangeZ (fun n => R.wNum[n]!) degN
  let wPos := verifyPow2 (fun n => if n ≤ degN then decide (0 < R.wNum[n]!) else true) 5 0
  decide (0 < R.aLoNum ∧ R.aLoNum < R.aHiNum ∧ R.u0Num < 0 ∧ 0 < R.u1Num ∧ wSum = modeScale) && wPos

def verifyAllRegionMeta : Bool :=
  verifyRegionMeta 0 && verifyRegionMeta 1 && verifyRegionMeta 2 && verifyRegionMeta 3 &&
  verifyRegionMeta 4 && verifyRegionMeta 5 && verifyRegionMeta 6

private theorem verifyAllRegionMeta_ok : verifyAllRegionMeta = true := by decide

theorem verifyRegionMeta_fin (idx : Fin 7) : verifyRegionMeta idx.1 = true := by
  have h := verifyAllRegionMeta_ok
  unfold verifyAllRegionMeta at h
  simp only [Bool.and_eq_true] at h
  fin_cases idx
  · exact h.1.1.1.1.1.1
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem regionPhi_ok_fin (idx : Fin 7) : verifyRegionPhi idx.1 = true := by
  fin_cases idx
  · exact regionPhi_ok_0
  · exact regionPhi_ok_1
  · exact regionPhi_ok_2
  · exact regionPhi_ok_3
  · exact regionPhi_ok_4
  · exact regionPhi_ok_5
  · exact regionPhi_ok_6

theorem regionGLo_ok_fin (idx : Fin 7) : verifyRegionGAll idx.1 (dualRegions[idx.1]!).aLoNum = true := by
  fin_cases idx
  · exact regionGLo_ok_0
  · exact regionGLo_ok_1
  · exact regionGLo_ok_2
  · exact regionGLo_ok_3
  · exact regionGLo_ok_4
  · exact regionGLo_ok_5
  · exact regionGLo_ok_6

theorem regionGHi_ok_fin (idx : Fin 7) : verifyRegionGAll idx.1 (dualRegions[idx.1]!).aHiNum = true := by
  fin_cases idx
  · exact regionGHi_ok_0
  · exact regionGHi_ok_1
  · exact regionGHi_ok_2
  · exact regionGHi_ok_3
  · exact regionGHi_ok_4
  · exact regionGHi_ok_5
  · exact regionGHi_ok_6

theorem sumRangeR_div (f : Nat → ℝ) (c : ℝ) (N : Nat) :
    sumRangeR (fun n => f n / c) N = sumRangeR f N / c := by
  induction N with
  | zero => simp [sumRangeR]
  | succ n ih => simp only [sumRangeR, ih, add_div]

theorem sumRangeR_sub (f g : Nat → ℝ) (N : Nat) :
    sumRangeR (fun n => f n - g n) N = sumRangeR f N - sumRangeR g N := by
  induction N with
  | zero => simp [sumRangeR]
  | succ n ih => simp only [sumRangeR, ih]; ring

theorem region_w_pos (idx : Fin 7) (n : Nat) (hn : n ≤ degN) : 0 < regW (dualRegions[idx.1]!) n := by
  have hm := verifyRegionMeta_fin idx
  unfold verifyRegionMeta at hm; simp only [Bool.and_eq_true] at hm
  have hw := verifyPow2_sound (fun k => if k ≤ degN then decide (0 < (dualRegions[idx.1]!).wNum[k]!) else true)
    5 0 hm.2 n (Nat.zero_le n) (by unfold degN at hn; omega)
  simp only [hn, ↓reduceIte, decide_eq_true_eq] at hw
  unfold regW; exact div_pos (by exact_mod_cast hw) (by unfold modeScale; norm_num)

theorem region_w_sum (idx : Fin 7) :
    regW (dualRegions[idx.1]!) 0 + 2 * sumRangeR (fun n => regW (dualRegions[idx.1]!) n) degN = 1 := by
  have hm := verifyRegionMeta_fin idx
  unfold verifyRegionMeta at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hsum : ((dualRegions[idx.1]!).wNum[0]! : ℝ) +
      2 * (sumRangeZ (fun n => (dualRegions[idx.1]!).wNum[n]!) degN : ℝ) = (modeScale : ℝ) := by
    exact_mod_cast hm.1.2.2.2.2
  rw [sumRangeZ_cast] at hsum
  unfold regW; rw [sumRangeR_div]
  have hden : (modeScale : ℝ) ≠ 0 := by unfold modeScale; norm_num
  field_simp [hden] at hsum ⊢; linarith

theorem region_meta_signs (idx : Fin 7) :
    0 < regALo (dualRegions[idx.1]!) ∧
    regALo (dualRegions[idx.1]!) < regAHi (dualRegions[idx.1]!) ∧
    regU0 (dualRegions[idx.1]!) < 0 ∧
    0 < regU1 (dualRegions[idx.1]!) := by
  have hm := verifyRegionMeta_fin idx
  unfold verifyRegionMeta at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  unfold regALo regAHi regU0 regU1
  have haS : (0 : ℝ) < (aScale : ℝ) := by unfold aScale; norm_num
  have hmS : (0 : ℝ) < (modeScale : ℝ) := by unfold modeScale; norm_num
  exact ⟨div_pos (by exact_mod_cast hm.1.1) haS, div_lt_div_of_pos_right (by exact_mod_cast hm.1.2.1) haS,
    div_neg_of_neg_of_pos (by exact_mod_cast hm.1.2.2.1) hmS, div_pos (by exact_mod_cast hm.1.2.2.2.1) hmS⟩

theorem dualRegions_cover_interval {a : ℝ} (ha_lo : (40369 : ℝ) / 100000 ≤ a) (ha_hi : a ≤ aMaxUpper) :
    ∃ idx : Fin 7, regALo (dualRegions[idx.1]!) ≤ a ∧ a ≤ regAHi (dualRegions[idx.1]!) := by
  have ha_ub : a ≤ (44800 : ℝ) / 100000 := by
    have : aMaxUpper ≤ (44800 : ℝ) / 100000 := by unfold aMaxUpper; norm_num
    linarith
  by_cases h0 : a ≤ (40419 : ℝ) / 100000
  · exact ⟨0, by unfold regALo dualRegions aScale; norm_num; linarith, by unfold regAHi dualRegions aScale; norm_num; linarith⟩
  · by_cases h1 : a ≤ (40519 : ℝ) / 100000
    · exact ⟨1, by unfold regALo dualRegions aScale; norm_num; linarith, by unfold regAHi dualRegions aScale; norm_num; linarith⟩
    · by_cases h2 : a ≤ (40769 : ℝ) / 100000
      · exact ⟨2, by unfold regALo dualRegions aScale; norm_num; linarith, by unfold regAHi dualRegions aScale; norm_num; linarith⟩
      · by_cases h3 : a ≤ (41369 : ℝ) / 100000
        · exact ⟨3, by unfold regALo dualRegions aScale; norm_num; linarith, by unfold regAHi dualRegions aScale; norm_num; linarith⟩
        · by_cases h4 : a ≤ (42369 : ℝ) / 100000
          · exact ⟨4, by unfold regALo dualRegions aScale; norm_num; linarith, by unfold regAHi dualRegions aScale; norm_num; linarith⟩
          · by_cases h5 : a ≤ (43569 : ℝ) / 100000
            · exact ⟨5, by unfold regALo dualRegions aScale; norm_num; linarith, by unfold regAHi dualRegions aScale; norm_num; linarith⟩
            · exact ⟨6, by unfold regALo dualRegions aScale; norm_num; linarith, by unfold regAHi dualRegions aScale; norm_num; linarith⟩

theorem evalPhiModes_shift (m : Nat) (l : List (Nat × Int)) (a b : Int) :
    evalPhiModes m l (a, b) = (a + (evalPhiModes m l (0, 0)).1, b + (evalPhiModes m l (0, 0)).2) := by
  induction l generalizing a b with
  | nil => simp [evalPhiModes]
  | cons hd tl ih =>
    rcases hd with ⟨n, dn⟩; simp only [evalPhiModes]; rw [ih, ih (0 + _)]; ext <;> dsimp only <;> ring

theorem evalPhiModes_hoist_eq (w : Array Int) (m N : Nat) :
    (evalPhiModes m (hoistPhiModes w N) (0, 0)).1 =
      sumRangeZ (fun n => (n : Int) * (n : Int) * w[n]! * (quadrantTrig (n * m)).1) N ∧
    (evalPhiModes m (hoistPhiModes w N) (0, 0)).2 =
      sumRangeZ (fun n => -((n : Int) * (n : Int) * (n : Int) * w[n]! * (quadrantTrig (n * m)).2)) N := by
  induction N with
  | zero => simp [hoistPhiModes, evalPhiModes, sumRangeZ]
  | succ n ih =>
    simp only [hoistPhiModes, evalPhiModes, sumRangeZ]; rw [evalPhiModes_shift]
    exact ⟨by dsimp only; rw [ih.1]; ring, by dsimp only; rw [ih.2]; ring⟩

theorem evalGModes_shift (m : Nat) (l : List (Nat × Int × Int × Int)) (a b c : Int) :
    evalGModes m l (a, b, c) =
      (a + (evalGModes m l (0, 0, 0)).1, b + (evalGModes m l (0, 0, 0)).2.1, c + (evalGModes m l (0, 0, 0)).2.2) := by
  induction l generalizing a b c with
  | nil => simp [evalGModes]
  | cons hd tl ih =>
    rcases hd with ⟨n, cn, cnk, cnk2⟩; simp only [evalGModes]; rw [ih, ih (0 + _)]
    exact Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))

theorem evalGModes_hoist_eq (R : DualRegion) (aNum : Int) (m N : Nat) (c0 : Int) :
    (evalGModes m (hoistGModes R aNum N) (c0, 0, 0)).1 =
      c0 + sumRangeZ (fun n => regionGCoeff R aNum n * (quadrantTrig (n * m)).1) N ∧
    (evalGModes m (hoistGModes R aNum N) (c0, 0, 0)).2.1 =
      sumRangeZ (fun n => -(regionGCoeff R aNum n * (n : Int) * (quadrantTrig (n * m)).2)) N ∧
    (evalGModes m (hoistGModes R aNum N) (c0, 0, 0)).2.2 =
      sumRangeZ (fun n => -(regionGCoeff R aNum n * (n : Int) * (n : Int) * (quadrantTrig (n * m)).1)) N := by
  rw [evalGModes_shift]
  suffices h0 :
      (evalGModes m (hoistGModes R aNum N) (0, 0, 0)).1 =
        sumRangeZ (fun n => regionGCoeff R aNum n * (quadrantTrig (n * m)).1) N ∧
      (evalGModes m (hoistGModes R aNum N) (0, 0, 0)).2.1 =
        sumRangeZ (fun n => -(regionGCoeff R aNum n * (n : Int) * (quadrantTrig (n * m)).2)) N ∧
      (evalGModes m (hoistGModes R aNum N) (0, 0, 0)).2.2 =
        sumRangeZ (fun n => -(regionGCoeff R aNum n * (n : Int) * (n : Int) * (quadrantTrig (n * m)).1)) N by
    exact ⟨by dsimp only; rw [h0.1], by dsimp only; rw [h0.2.1]; ring, by dsimp only; rw [h0.2.2]; ring⟩
  induction N with
  | zero => simp [hoistGModes, evalGModes, sumRangeZ]
  | succ n ih =>
    simp only [hoistGModes, evalGModes, sumRangeZ]; rw [evalGModes_shift]
    exact ⟨by dsimp only; rw [ih.1]; ring, by dsimp only; rw [ih.2.1]; ring, by dsimp only; rw [ih.2.2]; ring⟩

theorem gridStep_le_halfStep : gridStep ≤ (halfStepInt : ℝ) / 1000000000 := by
  have := Real.pi_lt_d20; unfold gridStep halfStepInt; linarith

theorem twoX0Sq_le_int : 2 * freqX0 ^ 2 ≤ (twoX0SqInt : ℝ) / 1000000 := by
  unfold freqX0 twoX0SqInt; norm_num

theorem quadrantTrig_mid_accurate (j n : Nat) :
    let θm : ℝ := ((2 * j + 1 : Nat) : ℝ) * gridStep
    |(((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)) - Real.cos ((n : ℝ) * θm)| ≤ 4 / 1000000000 ∧
    |(((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)) - Real.sin ((n : ℝ) * θm)| ≤ 4 / 1000000000 := by
  intro θm
  have hacc := quadrantTrig_accurate (n * (2 * j + 1))
  rwa [show ((n * (2 * j + 1) : Nat) : ℝ) * gridStep = (n : ℝ) * θm by dsimp only [θm]; push_cast; ring] at hacc

theorem regionNegPhiDD_on_cell (idx : Fin 7) (j : Nat) (hj : j < trigK) (θ : ℝ)
    (hlo : (2 * j : ℝ) * gridStep ≤ θ) (hhi : θ ≤ (2 * j + 2 : ℝ) * gridStep) :
    0 ≤ (phiBoundOf idx.1 j : ℝ) ∧
    regionNegPhiDD (dualRegions[idx.1]!) θ ≤ (phiBoundOf idx.1 j : ℝ) / (phiScale : ℝ) := by
  let R := dualRegions[idx.1]!
  have hchk := verifyPow2_sound (fun k =>
    if k < trigK then
      let ub := phiBoundOf idx.1 k
      let p := evalPhiModes (2 * k + 1) (hoistPhiModes R.wNum degN) (0, 0)
      let lhs := twoX0SqInt * (scale2e18 * p.1 + 2 * scale1e9 * |p.2| * halfStepInt + regionPhiRem R)
      decide (0 ≤ ub ∧ lhs ≤ ub * scale2e39)
    else true) 9 0 (regionPhi_ok_fin idx) j (Nat.zero_le j) (by unfold trigK at hj; omega)
  simp only [hj, ↓reduceIte, decide_eq_true_eq] at hchk
  generalize phiBoundOf idx.1 j = ub at hchk ⊢
  refine ⟨by exact_mod_cast hchk.1, ?_⟩
  let θm : ℝ := ((2 * j + 1 : Nat) : ℝ) * gridStep
  let h : ℝ := θ - θm
  have habs_h : |h| ≤ (halfStepInt : ℝ) / 1000000000 :=
    le_trans (abs_le.mpr (by dsimp only [h, θm]; push_cast; exact ⟨by linarith, by linarith⟩)) gridStep_le_halfStep
  have hrad_nn : (0 : ℝ) ≤ (halfStepInt : ℝ) / 1000000000 := by unfold halfStepInt; norm_num
  have hmode : ∀ n : Nat, 1 ≤ n → n ≤ degN →
      ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * θ) ≤
      ((n : ℝ) ^ 2 * regW R n) * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)) +
      h * (-((n : ℝ) ^ 3 * regW R n * (((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)))) +
      ((n : ℝ) ^ 4 * regW R n) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2) +
      ((n : ℝ) ^ 2 * regW R n) * (4 / 1000000000) +
      ((n : ℝ) ^ 3 * regW R n) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000) := by
    intro n _ hn2
    have hw_nn : 0 ≤ regW R n := (region_w_pos idx n hn2).le
    rw [show (n : ℝ) * θ = (n : ℝ) * θm + (n : ℝ) * h by dsimp only [h]; ring]
    have hcos_ub : Real.cos ((n : ℝ) * θm + (n : ℝ) * h) ≤
        Real.cos ((n : ℝ) * θm) - (n : ℝ) * h * Real.sin ((n : ℝ) * θm) + ((n : ℝ) * h) ^ 2 / 2 := by
      linarith [(abs_le.mp (cos_taylor_rem2 ((n : ℝ) * θm) ((n : ℝ) * h))).2]
    have hacc := quadrantTrig_mid_accurate j n; dsimp only at hacc
    have hc_err : Real.cos ((n : ℝ) * θm) ≤ (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)) + 4 / 1000000000 := by
      linarith [(abs_le.mp hacc.1).1]
    have hs_err : -h * Real.sin ((n : ℝ) * θm) ≤
        h * (-(((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ))) + (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000) := by
      have hdiff : |Real.sin ((n : ℝ) * θm) - ((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)| ≤ 4 / 1000000000 := by
        rw [abs_sub_comm]; exact hacc.2
      have hmul : |h * (Real.sin ((n : ℝ) * θm) - ((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ))| ≤
          ((halfStepInt : ℝ) / 1000000000) * (4 / 1000000000) := by
        rw [abs_mul]; exact mul_le_mul habs_h hdiff (abs_nonneg _) hrad_nn
      linarith [(abs_le.mp hmul).1]
    have hh2 : h ^ 2 ≤ ((halfStepInt : ℝ) / 1000000000) ^ 2 := by
      rw [← sq_abs h]; exact sq_le_sq' (by linarith [abs_nonneg h]) habs_h
    have hcomb : Real.cos ((n : ℝ) * θm + (n : ℝ) * h) ≤
        (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)) +
        h * (-(n : ℝ) * (((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ))) +
        (n : ℝ) ^ 2 * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2) + 4 / 1000000000 +
        (n : ℝ) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000) := by
      nlinarith [mul_le_mul_of_nonneg_left hs_err (Nat.cast_nonneg n), sq_nonneg (n : ℝ)]
    have := mul_le_mul_of_nonneg_left hcomb (mul_nonneg (sq_nonneg (n : ℝ)) hw_nn); linarith
  have hsum := sumRangeR_mono _ _ degN hmode
  simp only [sumRangeR_add, sumRangeR_mul_left] at hsum
  have hep := evalPhiModes_hoist_eq R.wNum (2 * j + 1) degN
  let p := evalPhiModes (2 * j + 1) (hoistPhiModes R.wNum degN) (0, 0)
  have h_p1 : sumRangeR (fun n => ((n : ℝ) ^ 2 * regW R n) * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ))) degN =
      (p.1 : ℝ) / ((modeScale : ℝ) * (trigScale : ℝ)) := by
    have h1 : (p.1 : ℝ) = sumRangeR (fun n => ((n : ℝ) ^ 2 * (R.wNum[n]! : ℝ)) * ((quadrantTrig (n * (2 * j + 1))).1 : ℝ)) degN := by
      dsimp only [p]; rw [hep.1, sumRangeZ_cast]; congr 1; ext n; push_cast; ring
    rw [show (fun (n : Nat) => ((n : ℝ) ^ 2 * regW R n) * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ))) =
      fun (n : Nat) => (((n : ℝ) ^ 2 * (R.wNum[n]! : ℝ)) * ((quadrantTrig (n * (2 * j + 1))).1 : ℝ)) / ((modeScale : ℝ) * (trigScale : ℝ)) by ext n; unfold regW; ring,
      sumRangeR_div, ← h1]
  have h_p2 : sumRangeR (fun n => -((n : ℝ) ^ 3 * regW R n * (((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)))) degN =
      (p.2 : ℝ) / ((modeScale : ℝ) * (trigScale : ℝ)) := by
    have h1 : (p.2 : ℝ) = sumRangeR (fun n => -((n : ℝ) ^ 3 * (R.wNum[n]! : ℝ) * ((quadrantTrig (n * (2 * j + 1))).2 : ℝ))) degN := by
      dsimp only [p]; rw [hep.2, sumRangeZ_cast]; congr 1; ext n; push_cast; ring
    rw [show (fun (n : Nat) => -((n : ℝ) ^ 3 * regW R n * (((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)))) =
      fun (n : Nat) => (-((n : ℝ) ^ 3 * (R.wNum[n]! : ℝ) * ((quadrantTrig (n * (2 * j + 1))).2 : ℝ))) / ((modeScale : ℝ) * (trigScale : ℝ)) by ext n; unfold regW; ring,
      sumRangeR_div, ← h1]
  let Dphi : ℝ := (2 : ℝ) * (1000000000 : ℝ) ^ 4 * 1000
  have h_rem :
      sumRangeR (fun n => ((n : ℝ) ^ 4 * regW R n) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2)) degN +
      sumRangeR (fun n => ((n : ℝ) ^ 2 * regW R n) * (4 / 1000000000)) degN +
      sumRangeR (fun n => ((n : ℝ) ^ 3 * regW R n) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000)) degN =
      (regionPhiRem R : ℝ) / Dphi := by
    unfold regionPhiRem; push_cast [sumRangeZ_cast]
    have hm2 : sumRangeR (fun n => ((n : ℝ) ^ 2 * regW R n) * (4 / 1000000000)) degN =
        (4 / (1000000000 * (modeScale : ℝ))) * sumRangeR (fun n => (n : ℝ) * (n : ℝ) * (R.wNum[n]! : ℝ)) degN := by
      rw [← sumRangeR_mul_left]; congr 1; ext n; unfold regW; ring
    have hm3 : sumRangeR (fun n => ((n : ℝ) ^ 3 * regW R n) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000)) degN =
        (4 * (halfStepInt : ℝ) / ((1000000000 : ℝ) ^ 2 * (modeScale : ℝ))) *
          sumRangeR (fun n => (n : ℝ) * (n : ℝ) * (n : ℝ) * (R.wNum[n]! : ℝ)) degN := by
      rw [← sumRangeR_mul_left]; congr 1; ext n; unfold regW; ring
    have hm4 : sumRangeR (fun n => ((n : ℝ) ^ 4 * regW R n) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2)) degN =
        ((halfStepInt : ℝ) ^ 2 / (2 * (1000000000 : ℝ) ^ 2 * (modeScale : ℝ))) *
          sumRangeR (fun n => (n : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ) * (R.wNum[n]! : ℝ)) degN := by
      rw [← sumRangeR_mul_left]; congr 1; ext n; unfold regW; ring
    rw [hm2, hm3, hm4]; dsimp only [Dphi]; unfold scale1e12 scale2e18 scale1e9 errTolInt halfStepInt2 halfStepInt modeScale
    push_cast; ring
  have hhp2 : h * ((p.2 : ℝ) / ((modeScale : ℝ) * (trigScale : ℝ))) ≤
      ((halfStepInt : ℝ) / 1000000000) * (|(p.2 : ℝ)| / ((modeScale : ℝ) * (trigScale : ℝ))) := by
    have h1 := le_abs_self (h * ((p.2 : ℝ) / ((modeScale : ℝ) * (trigScale : ℝ))))
    rw [abs_mul, abs_div, abs_of_pos (by unfold modeScale trigScale; norm_num : (0 : ℝ) < (modeScale : ℝ) * (trigScale : ℝ))] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right habs_h (div_nonneg (abs_nonneg _) (by unfold modeScale trigScale; norm_num)))
  have hsum_ub : sumRangeR (fun n => ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * θ)) degN ≤
      ((scale2e18 : ℝ) * (p.1 : ℝ) + 2 * (scale1e9 : ℝ) * |(p.2 : ℝ)| * (halfStepInt : ℝ) + (regionPhiRem R : ℝ)) / Dphi := by
    rw [h_p1, h_p2] at hsum
    have heq : (p.1 : ℝ) / ((modeScale : ℝ) * (trigScale : ℝ)) +
        ((halfStepInt : ℝ) / 1000000000) * (|(p.2 : ℝ)| / ((modeScale : ℝ) * (trigScale : ℝ))) + (regionPhiRem R : ℝ) / Dphi =
        ((scale2e18 : ℝ) * (p.1 : ℝ) + 2 * (scale1e9 : ℝ) * |(p.2 : ℝ)| * (halfStepInt : ℝ) + (regionPhiRem R : ℝ)) / Dphi := by
      dsimp only [Dphi]; unfold modeScale trigScale scale2e18 scale1e9; push_cast; ring
    linarith [h_rem, hhp2, heq]
  have hchk_r : (twoX0SqInt : ℝ) *
      ((scale2e18 : ℝ) * (p.1 : ℝ) + 2 * (scale1e9 : ℝ) * |(p.2 : ℝ)| * (halfStepInt : ℝ) + (regionPhiRem R : ℝ)) ≤
      (ub : ℝ) * (scale2e39 : ℝ) := by
    have hraw : ((twoX0SqInt * (scale2e18 * p.1 + 2 * scale1e9 * |p.2| * halfStepInt + regionPhiRem R) : Int) : ℝ) ≤
        ((ub * scale2e39 : Int) : ℝ) := by exact_mod_cast hchk.2
    push_cast at hraw; exact hraw
  unfold regionNegPhiDD
  let S := sumRangeR (fun n => ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * θ)) degN
  let U := ((scale2e18 : ℝ) * (p.1 : ℝ) + 2 * (scale1e9 : ℝ) * |(p.2 : ℝ)| * (halfStepInt : ℝ) + (regionPhiRem R : ℝ)) / Dphi
  have h2x0_nn : 0 ≤ 2 * freqX0 ^ 2 := by positivity
  have hub_nn : (0 : ℝ) ≤ (ub : ℝ) / (phiScale : ℝ) := div_nonneg (by exact_mod_cast hchk.1) (by unfold phiScale; norm_num)
  by_cases hU : 0 ≤ U
  · have hfinal : ((twoX0SqInt : ℝ) / 1000000) * U ≤ (ub : ℝ) / (phiScale : ℝ) := by
      have hden : (0 : ℝ) < 1000000 * Dphi := by dsimp only [Dphi]; positivity
      have hsc : (scale2e39 : ℝ) / (1000000 * Dphi) = 1 / (phiScale : ℝ) := by dsimp only [Dphi]; unfold scale2e39 phiScale; norm_num
      have hdiv := div_le_div_of_nonneg_right hchk_r hden.le
      have hlhs_eq : (twoX0SqInt : ℝ) *
          ((scale2e18 : ℝ) * (p.1 : ℝ) + 2 * (scale1e9 : ℝ) * |(p.2 : ℝ)| * (halfStepInt : ℝ) + (regionPhiRem R : ℝ)) /
          (1000000 * Dphi) = ((twoX0SqInt : ℝ) / 1000000) * U := by dsimp only [U]; ring
      have hrhs_eq : (ub : ℝ) * (scale2e39 : ℝ) / (1000000 * Dphi) = (ub : ℝ) / (phiScale : ℝ) := by rw [mul_div_assoc, hsc]; ring
      linarith
    have hstep : 2 * freqX0 ^ 2 * S ≤ ((twoX0SqInt : ℝ) / 1000000) * U :=
      le_trans (mul_le_mul_of_nonneg_left hsum_ub h2x0_nn) (mul_le_mul_of_nonneg_right twoX0Sq_le_int hU)
    change 2 * freqX0 ^ 2 * S ≤ _; linarith
  · have hSU : S ≤ U := hsum_ub
    have : 2 * freqX0 ^ 2 * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2x0_nn (by linarith [hSU])
    change 2 * freqX0 ^ 2 * S ≤ _; linarith

theorem regionNegPhiDD_even (R : DualRegion) (θ : ℝ) : regionNegPhiDD R (-θ) = regionNegPhiDD R θ := by
  unfold regionNegPhiDD; congr 1; congr 1
  simp_rw [show ∀ n : Nat, ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * -θ) =
    ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * θ) from fun n => by rw [mul_neg, Real.cos_neg]]

theorem regionNegPhiDD_add_int_two_pi (R : DualRegion) (θ : ℝ) (q : ℤ) :
    regionNegPhiDD R (θ + (q : ℝ) * (2 * Real.pi)) = regionNegPhiDD R θ := by
  unfold regionNegPhiDD; congr 1; congr 1
  simp_rw [show ∀ n : Nat, ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * (θ + (q : ℝ) * (2 * Real.pi))) =
    ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * θ) from fun n => by
      rw [show (n : ℝ) * (θ + (q : ℝ) * (2 * Real.pi)) = (n : ℝ) * θ + ((n * q : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]]

theorem regionG_even (R : DualRegion) (a θ : ℝ) : regionG R a (-θ) = regionG R a θ := by
  unfold regionG; congr 1; congr 1
  simp_rw [show ∀ n : Nat, (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * -θ) =
    (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * θ) from fun n => by rw [mul_neg, Real.cos_neg]]

theorem regionG_add_int_two_pi (R : DualRegion) (a θ : ℝ) (q : ℤ) :
    regionG R a (θ + (q : ℝ) * (2 * Real.pi)) = regionG R a θ := by
  unfold regionG; congr 1; congr 1
  simp_rw [show ∀ n : Nat, (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) *
      Real.cos ((n : ℝ) * (θ + (q : ℝ) * (2 * Real.pi))) =
    (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * θ) from fun n => by
      rw [show (n : ℝ) * (θ + (q : ℝ) * (2 * Real.pi)) = (n : ℝ) * θ + ((n * q : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]]

theorem regionNegPhiDD_shift_bound (idx : Fin 7) (j : Nat) (hj : j < trigK) (θ s : ℝ)
    (hlo : (2 * j : ℝ) * gridStep ≤ θ) (hhi : θ ≤ (2 * j + 2 : ℝ) * gridStep)
    (hs : |s| ≤ 2 * freqX0 * paramS) :
    max 0 (regionNegPhiDD (dualRegions[idx.1]!) (θ - s)) ≤
      (windowMaxShift (phiBoundOf idx.1) j : ℝ) / (phiScale : ℝ) := by
  have hd2_pos : 0 < 2 * gridStep := by unfold gridStep; linarith [Real.pi_pos]
  have hs_lt : |s| < 16 * (2 * gridStep) := by
    have hpi := Real.pi_gt_d20; have : 2 * freqX0 * paramS < 16 * (2 * gridStep) := by unfold freqX0 paramS gridStep; linarith
    linarith
  let ψ : ℝ := θ - s
  let k : ℤ := Int.floor (ψ / (2 * gridStep))
  have hk_lo : (k : ℝ) * (2 * gridStep) ≤ ψ := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (ψ / (2 * gridStep))) hd2_pos.le
    rwa [div_mul_cancel₀ _ hd2_pos.ne'] at this
  have hk_hi : ψ < ((k : ℝ) + 1) * (2 * gridStep) := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (ψ / (2 * gridStep))) hd2_pos
    rwa [div_mul_cancel₀ _ hd2_pos.ne'] at this
  have hk_ge : (j : ℤ) - 16 ≤ k := by
    have hlow : ((j : ℝ) - 16) * (2 * gridStep) < ψ := by dsimp only [ψ]; linarith [(abs_lt.mp hs_lt).2]
    have hlt : ((j : ℤ) - 16 : ℤ) < k + 1 := by exact_mod_cast (show (j : ℝ) - 16 < (k : ℝ) + 1 by nlinarith)
    omega
  have hk_le : k ≤ (j : ℤ) + 16 := by
    have hupp : ψ < ((j : ℝ) + 17) * (2 * gridStep) := by dsimp only [ψ]; linarith [(abs_lt.mp hs_lt).1]
    have hlt : k < (j : ℤ) + 17 := by exact_mod_cast (show (k : ℝ) < (j : ℝ) + 17 by nlinarith)
    omega
  let t : Nat := Int.toNat (k - ((j : ℤ) - 16))
  have ht_le : t ≤ 32 := by dsimp only [t]; omega
  have ht_eq : (k : ℤ) = (j : ℤ) + (t : ℤ) - 16 := by dsimp only [t]; omega
  let M : ℤ := ((2 * trigK : Nat) : ℤ)
  have hM_pos : (0 : ℤ) < M := by dsimp only [M]; unfold trigK; omega
  let q : ℤ := k / M
  let rZ : ℤ := k % M
  have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg k (ne_of_gt hM_pos)
  have hrZ_lt : rZ < M := Int.emod_lt_of_pos k hM_pos
  have hk_div : k = M * q + rZ := by dsimp only [q, rZ, M]; unfold trigK; omega
  let m : Nat := Int.toNat rZ
  have hm_lt : m < 2 * trigK := by dsimp only [m, M] at *; omega
  have hm_cast : (m : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
  have hm_eq_mod : m = (j + 2 * trigK + t - 16) % (2 * trigK) := by
    have hcast : ((j + 2 * trigK + t - 16 : Nat) : ℤ) = k + M := by dsimp only [M]; unfold trigK at *; omega
    have hmod_nat : (((j + 2 * trigK + t - 16) % (2 * trigK) : Nat) : ℤ) = rZ := by
      rw [Int.natCast_emod]; change ((j + 2 * trigK + t - 16 : Nat) : ℤ) % M = rZ; rw [hcast, Int.add_emod_right]
    omega
  have h2K_pi : (M : ℝ) * (2 * gridStep) = 2 * Real.pi := by dsimp only [M]; unfold trigK gridStep; push_cast; ring
  let ψ0 : ℝ := ψ - (q : ℝ) * (2 * Real.pi)
  have hψ_per : regionNegPhiDD (dualRegions[idx.1]!) ψ = regionNegPhiDD (dualRegions[idx.1]!) ψ0 := by
    conv_lhs => rw [show ψ = ψ0 + (q : ℝ) * (2 * Real.pi) by dsimp only [ψ0]; ring]
    exact regionNegPhiDD_add_int_two_pi _ _ _
  have hψ0_lo : (2 * m : ℝ) * gridStep ≤ ψ0 := by
    have h1 : (k : ℝ) * (2 * gridStep) = (q : ℝ) * (2 * Real.pi) + (2 * m : ℝ) * gridStep := by
      have : (k : ℝ) = (M : ℝ) * (q : ℝ) + (m : ℝ) := by exact_mod_cast (by rw [hm_cast]; exact hk_div)
      rw [this, add_mul, mul_assoc, mul_comm (q : ℝ) (2 * gridStep), ← mul_assoc, h2K_pi]; ring
    dsimp only [ψ0]; linarith
  have hψ0_hi : ψ0 ≤ (2 * m + 2 : ℝ) * gridStep := by
    have h1 : ((k : ℝ) + 1) * (2 * gridStep) = (q : ℝ) * (2 * Real.pi) + (2 * m + 2 : ℝ) * gridStep := by
      have : (k : ℝ) = (M : ℝ) * (q : ℝ) + (m : ℝ) := by exact_mod_cast (by rw [hm_cast]; exact hk_div)
      have hmq : (M : ℝ) * (q : ℝ) * (2 * gridStep) = (q : ℝ) * (2 * Real.pi) := by
        rw [mul_comm (M : ℝ) (q : ℝ), mul_assoc, h2K_pi]
      rw [this, add_mul, add_mul, hmq]; ring
    dsimp only [ψ0]; linarith
  have href_eq : foldCellIndex (j + 2 * trigK + t - 16) = if m < trigK then m else 2 * trigK - 1 - m := by
    unfold foldCellIndex; rw [← hm_eq_mod]
  have hmax_ge : (phiBoundOf idx.1 (foldCellIndex (j + 2 * trigK + t - 16)) : ℝ) ≤
      (windowMaxShift (phiBoundOf idx.1) j : ℝ) := by
    exact_mod_cast windowMaxShift_ge (phiBoundOf idx.1) j t ht_le
  have hphi_pos : (0 : ℝ) < (phiScale : ℝ) := by unfold phiScale; norm_num
  have hcell : 0 ≤ (phiBoundOf idx.1 (foldCellIndex (j + 2 * trigK + t - 16)) : ℝ) ∧
      regionNegPhiDD (dualRegions[idx.1]!) ψ0 ≤ (phiBoundOf idx.1 (foldCellIndex (j + 2 * trigK + t - 16)) : ℝ) / (phiScale : ℝ) := by
    rw [href_eq]
    split_ifs with hlt
    · exact regionNegPhiDD_on_cell idx m hlt ψ0 hψ0_lo hψ0_hi
    · let m' := 2 * trigK - 1 - m
      have hm'_lt : m' < trigK := by omega
      have hsym : regionNegPhiDD (dualRegions[idx.1]!) ψ0 = regionNegPhiDD (dualRegions[idx.1]!) (2 * Real.pi - ψ0) := by
        rw [← regionNegPhiDD_even _ (2 * Real.pi - ψ0),
          show -(2 * Real.pi - ψ0) = ψ0 + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, regionNegPhiDD_add_int_two_pi]
      rw [hsym]
      have h2pi_eq : 2 * Real.pi = (4 * trigK : ℝ) * gridStep := by unfold trigK gridStep; ring
      have hm'_cast : (m' : ℝ) = (2 * trigK : ℝ) - 1 - (m : ℝ) := by
        dsimp only [m']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      exact regionNegPhiDD_on_cell idx m' hm'_lt (2 * Real.pi - ψ0) (by rw [h2pi_eq, hm'_cast]; linarith) (by rw [h2pi_eq, hm'_cast]; linarith)
  rw [hψ_per]
  exact max_le (div_nonneg (le_trans hcell.1 hmax_ge) hphi_pos.le)
    (le_trans hcell.2 (div_le_div_of_nonneg_right hmax_ge hphi_pos.le))

end AutocorrelationC1c
