module

public import AutocorrelationC1c.CurvatureSoundness


@[expose] public section

namespace AutocorrelationC1c

theorem regionG_taylor3_lower (R : DualRegion) (aNum : Int) (j : Nat) (θ : ℝ)
    (hlo : (2 * j : ℝ) * gridStep ≤ θ) (hhi : θ ≤ (2 * j + 2 : ℝ) * gridStep) :
    let a : ℝ := (aNum : ℝ) / (aScale : ℝ)
    let c0t : Int := (aNum * R.wNum[0]! + aScale * R.qNum[0]!) * trigScale
    let tr := evalGModes (2 * j + 1) (hoistGModes R aNum degN) (c0t, 0, 0)
    let gLbI : Int := scale6e27 * tr.1 - scale6e18 * |tr.2.1| * halfStepInt +
      scale3e9 * (if tr.2.2 < 0 then tr.2.2 else 0) * halfStepInt2 - regionGRem R aNum
    (gLbI : ℝ) / ((aScale : ℝ) * (modeScale : ℝ) * (6 * (1000000000 : ℝ) ^ 4 * 1000)) ≤ regionG R a θ := by
  intro a c0t tr gLbI
  let θm : ℝ := ((2 * j + 1 : Nat) : ℝ) * gridStep
  let h : ℝ := θ - θm
  have habs_h : |h| ≤ (halfStepInt : ℝ) / 1000000000 :=
    le_trans (abs_le.mpr (by dsimp only [h, θm]; push_cast; exact ⟨by linarith, by linarith⟩)) gridStep_le_halfStep
  have hrad_nn : (0 : ℝ) ≤ (halfStepInt : ℝ) / 1000000000 := by unfold halfStepInt; norm_num
  let cnR : Nat → ℝ := fun n => (regionGCoeff R aNum n : ℝ) / ((aScale : ℝ) * (modeScale : ℝ))
  have hcoeff_eq : ∀ n : Nat, (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) = cnR n := fun n => by
    have haS : (aScale : ℝ) ≠ 0 := by unfold aScale; norm_num
    have hmS : (modeScale : ℝ) ≠ 0 := by unfold modeScale; norm_num
    dsimp only [cnR, a]; unfold regionGCoeff regW regQ regU1
    by_cases hn1 : n = 1
    · subst hn1; simp only [beq_self_eq_true, ↓reduceIte]; push_cast; field_simp [haS, hmS]
    · simp only [hn1, beq_false_of_ne hn1, ↓reduceIte, Bool.false_eq_true]; push_cast; field_simp [haS, hmS]; ring
  have hmode : ∀ n : Nat, 1 ≤ n → n ≤ degN →
      cnR n * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)) +
      h * (-(cnR n * (n : ℝ) * (((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)))) +
      (h ^ 2 / 2) * (-(cnR n * (n : ℝ) ^ 2 * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)))) -
      (|cnR n| * (n : ℝ) ^ 3 * (((halfStepInt : ℝ) / 1000000000) ^ 3 / 6) +
       |cnR n| * (4 / 1000000000) +
       |cnR n| * (n : ℝ) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000) +
       |cnR n| * (n : ℝ) ^ 2 * (4 / 1000000000) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2)) ≤
      cnR n * Real.cos ((n : ℝ) * θ) := by
    intro n _ _
    rw [show (n : ℝ) * θ = (n : ℝ) * θm + (n : ℝ) * h by dsimp only [h]; ring]
    have htay := cos_taylor_rem3 ((n : ℝ) * θm) ((n : ℝ) * h)
    have hacc := quadrantTrig_mid_accurate j n; dsimp only at hacc
    have hnh_abs : |(n : ℝ) * h| ≤ (n : ℝ) * ((halfStepInt : ℝ) / 1000000000) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]; exact mul_le_mul_of_nonneg_left habs_h (Nat.cast_nonneg n)
    have hnh3 : |(n : ℝ) * h| ^ 3 ≤ ((n : ℝ) * ((halfStepInt : ℝ) / 1000000000)) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hnh_abs 3
    have herr_tay : |Real.cos ((n : ℝ) * θm + (n : ℝ) * h) -
        (Real.cos ((n : ℝ) * θm) - (n : ℝ) * h * Real.sin ((n : ℝ) * θm) - ((n : ℝ) * h) ^ 2 / 2 * Real.cos ((n : ℝ) * θm))| ≤
        (n : ℝ) ^ 3 * (((halfStepInt : ℝ) / 1000000000) ^ 3 / 6) := by
      rw [show Real.cos ((n : ℝ) * θm + (n : ℝ) * h) -
          (Real.cos ((n : ℝ) * θm) - (n : ℝ) * h * Real.sin ((n : ℝ) * θm) - ((n : ℝ) * h) ^ 2 / 2 * Real.cos ((n : ℝ) * θm)) =
          Real.cos ((n : ℝ) * θm + (n : ℝ) * h) -
          (Real.cos ((n : ℝ) * θm) - Real.sin ((n : ℝ) * θm) * ((n : ℝ) * h) - Real.cos ((n : ℝ) * θm) * ((n : ℝ) * h) ^ 2 / 2) by ring]
      have : ((n : ℝ) * ((halfStepInt : ℝ) / 1000000000)) ^ 3 / 6 = (n : ℝ) ^ 3 * (((halfStepInt : ℝ) / 1000000000) ^ 3 / 6) := by ring
      linarith
    have hc_e : |Real.cos ((n : ℝ) * θm) - ((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)| ≤ 4 / 1000000000 := by
      rw [abs_sub_comm]; exact hacc.1
    have hs_e : |Real.sin ((n : ℝ) * θm) - ((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)| ≤ 4 / 1000000000 := by
      rw [abs_sub_comm]; exact hacc.2
    have hh2 : h ^ 2 ≤ ((halfStepInt : ℝ) / 1000000000) ^ 2 := by
      rw [← sq_abs h]; exact sq_le_sq' (by linarith [abs_nonneg h]) habs_h
    let ca := ((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)
    let sa := ((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)
    have hdiff_cos :
        |Real.cos ((n : ℝ) * θm + (n : ℝ) * h) - (ca - (n : ℝ) * h * sa - ((n : ℝ) * h) ^ 2 / 2 * ca)| ≤
        (n : ℝ) ^ 3 * (((halfStepInt : ℝ) / 1000000000) ^ 3 / 6) + 4 / 1000000000 +
        (n : ℝ) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000) +
        (n : ℝ) ^ 2 * (4 / 1000000000) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2) := by
      rw [show Real.cos ((n : ℝ) * θm + (n : ℝ) * h) - (ca - (n : ℝ) * h * sa - ((n : ℝ) * h) ^ 2 / 2 * ca) =
          (Real.cos ((n : ℝ) * θm + (n : ℝ) * h) - (Real.cos ((n : ℝ) * θm) - (n : ℝ) * h * Real.sin ((n : ℝ) * θm) -
            ((n : ℝ) * h) ^ 2 / 2 * Real.cos ((n : ℝ) * θm))) +
          (Real.cos ((n : ℝ) * θm) - ca) + (-(n : ℝ) * h * (Real.sin ((n : ℝ) * θm) - sa)) +
          (-((n : ℝ) * h) ^ 2 / 2 * (Real.cos ((n : ℝ) * θm) - ca)) by ring]
      have ht1 := abs_add_le
        ((Real.cos ((n : ℝ) * θm + (n : ℝ) * h) - (Real.cos ((n : ℝ) * θm) - (n : ℝ) * h * Real.sin ((n : ℝ) * θm) -
          ((n : ℝ) * h) ^ 2 / 2 * Real.cos ((n : ℝ) * θm))) +
         (Real.cos ((n : ℝ) * θm) - ca) + (-(n : ℝ) * h * (Real.sin ((n : ℝ) * θm) - sa)))
        (-((n : ℝ) * h) ^ 2 / 2 * (Real.cos ((n : ℝ) * θm) - ca))
      have ht2 := abs_add_le
        ((Real.cos ((n : ℝ) * θm + (n : ℝ) * h) - (Real.cos ((n : ℝ) * θm) - (n : ℝ) * h * Real.sin ((n : ℝ) * θm) -
          ((n : ℝ) * h) ^ 2 / 2 * Real.cos ((n : ℝ) * θm))) +
         (Real.cos ((n : ℝ) * θm) - ca))
        (-(n : ℝ) * h * (Real.sin ((n : ℝ) * θm) - sa))
      have ht3 := abs_add_le
        (Real.cos ((n : ℝ) * θm + (n : ℝ) * h) - (Real.cos ((n : ℝ) * θm) - (n : ℝ) * h * Real.sin ((n : ℝ) * θm) -
          ((n : ℝ) * h) ^ 2 / 2 * Real.cos ((n : ℝ) * θm)))
        (Real.cos ((n : ℝ) * θm) - ca)
      have hb1 : |-(n : ℝ) * h * (Real.sin ((n : ℝ) * θm) - sa)| ≤ (n : ℝ) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
        have := mul_le_mul_of_nonneg_left (mul_le_mul habs_h hs_e (abs_nonneg _) hrad_nn) (Nat.cast_nonneg n); linarith
      have hb2 : |-((n : ℝ) * h) ^ 2 / 2 * (Real.cos ((n : ℝ) * θm) - ca)| ≤
          (n : ℝ) ^ 2 * (4 / 1000000000) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2) := by
        rw [show -((n : ℝ) * h) ^ 2 / 2 * (Real.cos ((n : ℝ) * θm) - ca) = -((n : ℝ) ^ 2 * h ^ 2 / 2) * (Real.cos ((n : ℝ) * θm) - ca) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        have hsq : (n : ℝ) ^ 2 * h ^ 2 / 2 ≤ (n : ℝ) ^ 2 * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2) := by nlinarith [sq_nonneg (n : ℝ)]
        have := mul_le_mul hsq hc_e (abs_nonneg _) (by positivity); linarith
      linarith
    have hmul_cn := mul_le_mul_of_nonneg_left hdiff_cos (abs_nonneg (cnR n))
    rw [← abs_mul] at hmul_cn
    have hlb := (abs_le.mp hmul_cn).1
    rw [show cnR n * (Real.cos ((n : ℝ) * θm + (n : ℝ) * h) - (ca - (n : ℝ) * h * sa - ((n : ℝ) * h) ^ 2 / 2 * ca)) =
        cnR n * Real.cos ((n : ℝ) * θm + (n : ℝ) * h) -
        (cnR n * ca + h * (-(cnR n * (n : ℝ) * sa)) + (h ^ 2 / 2) * (-(cnR n * (n : ℝ) ^ 2 * ca))) by ring] at hlb
    linarith
  have hsum := sumRangeR_mono _ _ degN hmode
  rw [sumRangeR_sub, sumRangeR_add, sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left] at hsum
  have htr_eq := evalGModes_hoist_eq R aNum (2 * j + 1) degN c0t
  let D_sc : ℝ := (aScale : ℝ) * (modeScale : ℝ) * (trigScale : ℝ)
  have hD_pos : 0 < D_sc := by dsimp only [D_sc]; unfold aScale modeScale trigScale; norm_num
  let D_gLb : ℝ := (aScale : ℝ) * (modeScale : ℝ) * (6 * (1000000000 : ℝ) ^ 4 * 1000)
  have h_tr1 : (a * regW R 0 + regQ R 0) +
      sumRangeR (fun n => cnR n * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ))) degN = (tr.1 : ℝ) / D_sc := by
    have h1 : (tr.1 : ℝ) = (c0t : ℝ) + sumRangeR (fun n => (regionGCoeff R aNum n : ℝ) * ((quadrantTrig (n * (2 * j + 1))).1 : ℝ)) degN := by
      dsimp only [tr]; rw [htr_eq.1, Int.cast_add, sumRangeZ_cast]; congr 1; congr 1; ext n; push_cast; ring
    have hc0 : a * regW R 0 + regQ R 0 = (c0t : ℝ) / D_sc := by
      dsimp only [a, c0t, D_sc]; unfold regW regQ aScale modeScale trigScale; push_cast; field_simp
    rw [show (fun n => cnR n * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ))) =
      fun n => ((regionGCoeff R aNum n : ℝ) * ((quadrantTrig (n * (2 * j + 1))).1 : ℝ)) / D_sc by ext n; dsimp only [cnR, D_sc]; ring,
      sumRangeR_div, hc0, ← add_div, ← h1]
  have h_tr2 : sumRangeR (fun n => -(cnR n * (n : ℝ) * (((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)))) degN =
      (tr.2.1 : ℝ) / D_sc := by
    have h1 : (tr.2.1 : ℝ) = sumRangeR (fun n => -((regionGCoeff R aNum n : ℝ) * (n : ℝ) * ((quadrantTrig (n * (2 * j + 1))).2 : ℝ))) degN := by
      dsimp only [tr]; rw [htr_eq.2.1, sumRangeZ_cast]; congr 1; ext n; push_cast; ring
    rw [show (fun n => -(cnR n * (n : ℝ) * (((quadrantTrig (n * (2 * j + 1))).2 : ℝ) / (trigScale : ℝ)))) =
      fun n => (-((regionGCoeff R aNum n : ℝ) * (n : ℝ) * ((quadrantTrig (n * (2 * j + 1))).2 : ℝ))) / D_sc by ext n; dsimp only [cnR, D_sc]; ring,
      sumRangeR_div, ← h1]
  have h_tr3 : sumRangeR (fun n => -(cnR n * (n : ℝ) ^ 2 * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)))) degN =
      (tr.2.2 : ℝ) / D_sc := by
    have h1 : (tr.2.2 : ℝ) = sumRangeR (fun n => -((regionGCoeff R aNum n : ℝ) * (n : ℝ) * (n : ℝ) * ((quadrantTrig (n * (2 * j + 1))).1 : ℝ))) degN := by
      dsimp only [tr]; rw [htr_eq.2.2, sumRangeZ_cast]; congr 1; ext n; push_cast; ring
    rw [show (fun n => -(cnR n * (n : ℝ) ^ 2 * (((quadrantTrig (n * (2 * j + 1))).1 : ℝ) / (trigScale : ℝ)))) =
      fun n => (-((regionGCoeff R aNum n : ℝ) * (n : ℝ) * (n : ℝ) * ((quadrantTrig (n * (2 * j + 1))).1 : ℝ))) / D_sc by ext n; dsimp only [cnR, D_sc]; ring,
      sumRangeR_div, ← h1]
  have h_rem :
      sumRangeR (fun n => |cnR n| * (n : ℝ) ^ 3 * (((halfStepInt : ℝ) / 1000000000) ^ 3 / 6) +
        |cnR n| * (4 / 1000000000) + |cnR n| * (n : ℝ) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000) +
        |cnR n| * (n : ℝ) ^ 2 * (4 / 1000000000) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2)) degN ≤
      (regionGRem R aNum : ℝ) / D_gLb := by
    have habs_cn : ∀ n, |cnR n| = (|regionGCoeff R aNum n| : ℝ) / ((aScale : ℝ) * (modeScale : ℝ)) := fun n => by
      dsimp only [cnR]; rw [abs_div, abs_of_pos (by unfold aScale modeScale; norm_num : (0 : ℝ) < (aScale : ℝ) * (modeScale : ℝ))]
    simp only [sumRangeR_add]; unfold regionGRem; push_cast [sumRangeZ_cast]
    have hs0 : sumRangeR (fun n => |cnR n| * (4 / 1000000000)) degN =
        (4 / (1000000000 * ((aScale : ℝ) * (modeScale : ℝ)))) * sumRangeR (fun n => (|regionGCoeff R aNum n| : ℝ)) degN := by
      rw [← sumRangeR_mul_left]; congr 1; ext n; rw [habs_cn]; ring
    have hs1 : sumRangeR (fun n => |cnR n| * (n : ℝ) * (4 / 1000000000) * ((halfStepInt : ℝ) / 1000000000)) degN =
        (4 * (halfStepInt : ℝ) / ((1000000000 : ℝ) ^ 2 * ((aScale : ℝ) * (modeScale : ℝ)))) *
          sumRangeR (fun n => (|regionGCoeff R aNum n| : ℝ) * (n : ℝ)) degN := by
      rw [← sumRangeR_mul_left]; congr 1; ext n; rw [habs_cn]; ring
    have hs2 : sumRangeR (fun n => |cnR n| * (n : ℝ) ^ 2 * (4 / 1000000000) * (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2)) degN =
        (2 * (halfStepInt : ℝ) ^ 2 / ((1000000000 : ℝ) ^ 3 * ((aScale : ℝ) * (modeScale : ℝ)))) *
          sumRangeR (fun n => (|regionGCoeff R aNum n| : ℝ) * (n : ℝ) * (n : ℝ)) degN := by
      rw [← sumRangeR_mul_left]; congr 1; ext n; rw [habs_cn]; ring
    have hs3 : sumRangeR (fun n => |cnR n| * (n : ℝ) ^ 3 * (((halfStepInt : ℝ) / 1000000000) ^ 3 / 6)) degN =
        ((halfStepInt : ℝ) ^ 3 / (6 * (1000000000 : ℝ) ^ 3 * ((aScale : ℝ) * (modeScale : ℝ)))) *
          sumRangeR (fun n => (|regionGCoeff R aNum n| : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ)) degN := by
      rw [← sumRangeR_mul_left]; congr 1; ext n; rw [habs_cn]; ring
    have hS3_nn : 0 ≤ sumRangeR (fun n => (|regionGCoeff R aNum n| : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ)) degN := by
      have h0 : ∀ k, sumRangeR (fun _ => (0 : ℝ)) k = 0 := fun k => by induction k with | zero => simp [sumRangeR] | succ m ih => simp [sumRangeR, ih]
      rw [← h0 degN]; exact sumRangeR_mono _ _ degN (fun n _ _ => by positivity)
    rw [hs0, hs1, hs2, hs3]; dsimp only [D_gLb]
    unfold scale1e12 scale6e27 scale6e18 scale3e9 errTolInt halfStepInt3 halfStepInt2 halfStepInt aScale modeScale
    push_cast; nlinarith [hS3_nn]
  have hterm1 : -((halfStepInt : ℝ) / 1000000000) * (|(tr.2.1 : ℝ)| / D_sc) ≤ h * ((tr.2.1 : ℝ) / D_sc) := by
    have h1 := (abs_le.mp (le_refl |h * ((tr.2.1 : ℝ) / D_sc)|)).1
    rw [abs_mul, abs_div, abs_of_pos hD_pos] at h1
    linarith [mul_le_mul_of_nonneg_right habs_h (div_nonneg (abs_nonneg (tr.2.1 : ℝ)) hD_pos.le)]
  have hterm2 : (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2) * (((if tr.2.2 < 0 then tr.2.2 else 0 : Int) : ℝ) / D_sc) ≤
      (h ^ 2 / 2) * ((tr.2.2 : ℝ) / D_sc) := by
    have hh2 : h ^ 2 ≤ ((halfStepInt : ℝ) / 1000000000) ^ 2 := by rw [← sq_abs h]; exact sq_le_sq' (by linarith [abs_nonneg h]) habs_h
    split_ifs with hneg
    · have : (tr.2.2 : ℝ) / D_sc ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hneg) hD_pos.le; nlinarith
    · have : 0 ≤ (tr.2.2 : ℝ) / D_sc := div_nonneg (by exact_mod_cast le_of_not_gt hneg) hD_pos.le
      simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / 2) this
  have halg : (gLbI : ℝ) / D_gLb =
      (tr.1 : ℝ) / D_sc - ((halfStepInt : ℝ) / 1000000000) * (|(tr.2.1 : ℝ)| / D_sc) +
      (((halfStepInt : ℝ) / 1000000000) ^ 2 / 2) * (((if tr.2.2 < 0 then tr.2.2 else 0 : Int) : ℝ) / D_sc) -
      (regionGRem R aNum : ℝ) / D_gLb := by
    dsimp only [gLbI, D_sc, D_gLb]; unfold scale6e27 scale6e18 scale3e9 halfStepInt2 halfStepInt trigScale aScale modeScale; push_cast; ring
  have hg_eq : regionG R a θ = (a * regW R 0 + regQ R 0) + sumRangeR (fun n => cnR n * Real.cos ((n : ℝ) * θ)) degN := by
    unfold regionG; congr 1; congr 1; ext n; rw [hcoeff_eq n]
  rw [hg_eq, halg]; rw [h_tr2, h_tr3] at hsum; linarith [h_tr1, h_rem, hsum, hterm1, hterm2]

private theorem regionG_penalized_endpoint_Icc (idx : Fin 7) (aNum : Int) (ha_pos : 0 < aNum)
    (hchkAll : verifyRegionGAll idx.1 aNum = true) (θ s : ℝ)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) (hs : |s| ≤ 2 * freqX0 * paramS) :
    let R := dualRegions[idx.1]!
    let a : ℝ := (aNum : ℝ) / (aScale : ℝ)
    regU0 R ≤ regionG R a θ - (t2SUpper / (4 * a)) * max 0 (regionNegPhiDD R (θ - s)) := by
  intro R a
  have hd2_pos : 0 < 2 * gridStep := by unfold gridStep; linarith [Real.pi_pos]
  have hpi_eq : Real.pi = (2 * trigK : ℝ) * gridStep := by unfold trigK gridStep; ring
  let j0 : Nat := Nat.floor (θ / (2 * gridStep))
  let j : Nat := if j0 < trigK then j0 else trigK - 1
  have hj : j < trigK := by dsimp only [j]; split_ifs <;> unfold trigK at * <;> omega
  have hj_lo : (2 * j : ℝ) * gridStep ≤ θ := by
    dsimp only [j]; split_ifs with hlt
    · have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hθ0 hd2_pos.le)) hd2_pos.le
      rw [div_mul_cancel₀ _ hd2_pos.ne'] at this; dsimp only [j0] at *; linarith
    · have hge : (trigK : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast le_of_not_gt hlt
      have := mul_le_mul_of_nonneg_right (le_trans hge (Nat.floor_le (div_nonneg hθ0 hd2_pos.le))) hd2_pos.le
      rw [div_mul_cancel₀ _ hd2_pos.ne'] at this
      have hstep : (2 * (trigK - 1 : Nat) : ℝ) * gridStep ≤ (trigK : ℝ) * (2 * gridStep) := by
        unfold trigK; push_cast; linarith [hd2_pos]
      linarith
  have hj_hi : θ ≤ (2 * j + 2 : ℝ) * gridStep := by
    dsimp only [j]; split_ifs with hlt
    · have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (θ / (2 * gridStep))) hd2_pos
      rw [div_mul_cancel₀ _ hd2_pos.ne'] at this; dsimp only [j0] at *; linarith
    · have : (2 * (trigK - 1 : Nat) + 2 : ℝ) * gridStep = Real.pi := by rw [hpi_eq]; unfold trigK; push_cast; ring
      linarith
  unfold verifyRegionGAll at hchkAll; simp only [Bool.and_eq_true] at hchkAll
  let c0t : Int := (aNum * R.wNum[0]! + aScale * R.qNum[0]!) * trigScale
  let tr := evalGModes (2 * j + 1) (hoistGModes R aNum degN) (c0t, 0, 0)
  let gLbI : Int := scale6e27 * tr.1 - scale6e18 * |tr.2.1| * halfStepInt +
    scale3e9 * (if tr.2.2 < 0 then tr.2.2 else 0) * halfStepInt2 - regionGRem R aNum
  let pmI : Int := windowMaxShift (phiBoundOf idx.1) j
  have hcell_chk : 40000 * aNum * gLbI - 5413 * pmI * scale6e47 ≥ 40000 * aNum * R.u0Num * scale6e44 := by
    have hchunk : ∀ lo : Nat, lo ≤ j → j < lo + 64 → verifyRegionGChunk idx.1 aNum lo = true →
        40000 * aNum * gLbI - 5413 * pmI * scale6e47 ≥ 40000 * aNum * R.u0Num * scale6e44 := by
      intro lo hlo1 hlo2 hc; unfold verifyRegionGChunk at hc
      have hsp := verifyPow2_sound _ 6 lo hc j hlo1 (by omega)
      simp only [hj, ↓reduceIte, decide_eq_true_eq] at hsp; exact hsp
    unfold trigK at hj
    by_cases c0 : j < 64
    · exact hchunk 0 (by omega) (by omega) hchkAll.1.1.1.1.1
    · by_cases c1 : j < 128
      · exact hchunk 64 (by omega) (by omega) hchkAll.1.1.1.1.2
      · by_cases c2 : j < 192
        · exact hchunk 128 (by omega) (by omega) hchkAll.1.1.1.2
        · by_cases c3 : j < 256
          · exact hchunk 192 (by omega) (by omega) hchkAll.1.1.2
          · by_cases c4 : j < 320
            · exact hchunk 256 (by omega) (by omega) hchkAll.1.2
            · exact hchunk 320 (by omega) (by omega) hchkAll.2
  have hg_ge := regionG_taylor3_lower R aNum j θ hj_lo hj_hi; dsimp only at hg_ge
  have hshift := regionNegPhiDD_shift_bound idx j hj θ s hj_lo hj_hi hs
  have ha_r_pos : 0 < a := div_pos (by exact_mod_cast ha_pos) (by unfold aScale; norm_num)
  have ht2_nn : 0 ≤ t2SUpper := by unfold t2SUpper; norm_num
  have hpen_le := mul_le_mul_of_nonneg_left hshift (div_nonneg ht2_nn (by linarith : (0 : ℝ) ≤ 4 * a))
  let D_gLb : ℝ := (aScale : ℝ) * (modeScale : ℝ) * (6 * (1000000000 : ℝ) ^ 4 * 1000)
  have hchk_r : (40000 : ℝ) * (aNum : ℝ) * (R.u0Num : ℝ) * (scale6e44 : ℝ) ≤
      (40000 : ℝ) * (aNum : ℝ) * (gLbI : ℝ) - (5413 : ℝ) * (pmI : ℝ) * (scale6e47 : ℝ) := by
    have hr : ((40000 * aNum * R.u0Num * scale6e44 : Int) : ℝ) ≤
        ((40000 * aNum * gLbI - 5413 * pmI * scale6e47 : Int) : ℝ) := by exact_mod_cast hcell_chk
    push_cast at hr; linarith
  have hgoal_a : a * regU0 R ≤ a * ((gLbI : ℝ) / D_gLb) - (t2SUpper / 4) * ((pmI : ℝ) / (phiScale : ℝ)) := by
    have hDtot : (0 : ℝ) < (40000 : ℝ) * (aScale : ℝ) * D_gLb := by dsimp only [D_gLb]; unfold aScale modeScale; norm_num
    have hdiv := div_le_div_of_nonneg_right hchk_r hDtot.le
    rw [show (40000 : ℝ) * (aNum : ℝ) * (R.u0Num : ℝ) * (scale6e44 : ℝ) / ((40000 : ℝ) * (aScale : ℝ) * D_gLb) = a * regU0 R by
        dsimp only [a, D_gLb]; unfold regU0 aScale modeScale scale6e44; field_simp; ring,
      show ((40000 : ℝ) * (aNum : ℝ) * (gLbI : ℝ) - (5413 : ℝ) * (pmI : ℝ) * (scale6e47 : ℝ)) / ((40000 : ℝ) * (aScale : ℝ) * D_gLb) =
        a * ((gLbI : ℝ) / D_gLb) - (t2SUpper / 4) * ((pmI : ℝ) / (phiScale : ℝ)) by
        dsimp only [a, D_gLb]; unfold t2SUpper phiScale aScale modeScale scale6e47; field_simp; ring] at hdiv
    exact hdiv
  have hdiv_a : regU0 R ≤ (gLbI : ℝ) / D_gLb - (t2SUpper / (4 * a)) * ((pmI : ℝ) / (phiScale : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hgoal_a ha_r_pos.le
    rw [mul_div_cancel_left₀ _ ha_r_pos.ne',
      show (a * ((gLbI : ℝ) / D_gLb) - (t2SUpper / 4) * ((pmI : ℝ) / (phiScale : ℝ))) / a =
        (gLbI : ℝ) / D_gLb - (t2SUpper / (4 * a)) * ((pmI : ℝ) / (phiScale : ℝ)) by field_simp [ha_r_pos.ne']] at h1
    exact h1
  have hg_ge' : (gLbI : ℝ) / D_gLb ≤ regionG R a θ := hg_ge
  have hpen_le' : (t2SUpper / (4 * a)) * max 0 (regionNegPhiDD R (θ - s)) ≤
      (t2SUpper / (4 * a)) * ((pmI : ℝ) / (phiScale : ℝ)) := hpen_le
  linarith [hg_ge', hpen_le', hdiv_a]

theorem regionG_penalized_lower (idx : Fin 7) {a θ s : ℝ}
    (ha_lo : regALo (dualRegions[idx.1]!) ≤ a) (ha_hi : a ≤ regAHi (dualRegions[idx.1]!))
    (hs : |s| ≤ 2 * freqX0 * paramS) :
    let R := dualRegions[idx.1]!
    regU0 R ≤ regionG R a θ - (t2SUpper / (4 * a)) * max 0 (regionNegPhiDD R (θ - s)) := by
  intro R
  have hsigns := region_meta_signs idx
  have haLo_pos : 0 < regALo R := hsigns.1
  have haHi_pos : 0 < regAHi R := lt_trans haLo_pos hsigns.2.1
  have ha_pos : 0 < a := lt_of_lt_of_le haLo_pos ha_lo
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let q : ℤ := Int.floor (θ / (2 * Real.pi))
  let θ0 : ℝ := θ - (q : ℝ) * (2 * Real.pi)
  have hθ0_nn : 0 ≤ θ0 := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) h2pi_pos.le
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at this; dsimp only [θ0]; linarith
  have hθ0_lt : θ0 < 2 * Real.pi := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2pi_pos
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at this; dsimp only [θ0]; linarith
  have hend_all : ∀ aNum : Int, 0 < aNum → verifyRegionGAll idx.1 aNum = true →
      regU0 R ≤ regionG R ((aNum : ℝ) / (aScale : ℝ)) θ -
        (t2SUpper / (4 * ((aNum : ℝ) / (aScale : ℝ)))) * max 0 (regionNegPhiDD R (θ - s)) := by
    intro aNum haN hc
    let ae : ℝ := (aNum : ℝ) / (aScale : ℝ)
    have hperG : regionG R ae θ = regionG R ae θ0 := by
      conv_lhs => rw [show θ = θ0 + (q : ℝ) * (2 * Real.pi) by dsimp only [θ0]; ring]
      exact regionG_add_int_two_pi _ _ _ _
    have hperP : regionNegPhiDD R (θ - s) = regionNegPhiDD R (θ0 - s) := by
      conv_lhs => rw [show θ - s = (θ0 - s) + (q : ℝ) * (2 * Real.pi) by dsimp only [θ0]; ring]
      exact regionNegPhiDD_add_int_two_pi _ _ _
    rw [hperG, hperP]
    by_cases hle : θ0 ≤ Real.pi
    · exact regionG_penalized_endpoint_Icc idx aNum haN hc θ0 s hθ0_nn hle hs
    · have hG_sym : regionG R ae θ0 = regionG R ae (2 * Real.pi - θ0) := by
        rw [← regionG_even R ae (2 * Real.pi - θ0), show -(2 * Real.pi - θ0) = θ0 + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, regionG_add_int_two_pi]
      have hP_sym : regionNegPhiDD R (θ0 - s) = regionNegPhiDD R ((2 * Real.pi - θ0) - (-s)) := by
        rw [← regionNegPhiDD_even R ((2 * Real.pi - θ0) - (-s)),
          show -((2 * Real.pi - θ0) - (-s)) = (θ0 - s) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, regionNegPhiDD_add_int_two_pi]
      rw [hG_sym, hP_sym]
      exact regionG_penalized_endpoint_Icc idx aNum haN hc (2 * Real.pi - θ0) (-s) (by linarith) (by linarith) (by simpa [abs_neg] using hs)
  have hm := verifyRegionMeta_fin idx; unfold verifyRegionMeta at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hlo_ep : regU0 R ≤ regionG R (regALo R) θ - (t2SUpper / (4 * regALo R)) * max 0 (regionNegPhiDD R (θ - s)) :=
    hend_all R.aLoNum hm.1.1 (regionGLo_ok_fin idx)
  have hhi_ep : regU0 R ≤ regionG R (regAHi R) θ - (t2SUpper / (4 * regAHi R)) * max 0 (regionNegPhiDD R (θ - s)) :=
    hend_all R.aHiNum (lt_trans hm.1.1 hm.1.2.1) (regionGHi_ok_fin idx)
  let lam : ℝ := (a - regALo R) / (regAHi R - regALo R)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith [hsigns.2.1])
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; rw [div_le_one (by linarith [hsigns.2.1])]; linarith
  have ha_comb : a = (1 - lam) * regALo R + lam * regAHi R := by
    dsimp only [lam]; field_simp [show regAHi R - regALo R ≠ 0 by linarith [hsigns.2.1]]; ring
  have hG_aff : regionG R a θ = (1 - lam) * regionG R (regALo R) θ + lam * regionG R (regAHi R) θ := by
    unfold regionG
    have hsum_aff : ∀ N : Nat,
        sumRangeR (fun n => (2 * (((1 - lam) * regALo R + lam * regAHi R) * regW R n + regQ R n) +
          if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * θ)) N =
        (1 - lam) * sumRangeR (fun n => (2 * (regALo R * regW R n + regQ R n) + if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * θ)) N +
        lam * sumRangeR (fun n => (2 * (regAHi R * regW R n + regQ R n) + if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * θ)) N := by
      intro N; induction N with | zero => simp [sumRangeR] | succ n ih => simp only [sumRangeR, ih]; ring
    rw [ha_comb, hsum_aff]; ring
  have hinv_conv : 1 / a ≤ (1 - lam) * (1 / regALo R) + lam * (1 / regAHi R) := by
    have hdiff : (1 - lam) * (1 / regALo R) + lam * (1 / regAHi R) - 1 / a =
        lam * (1 - lam) * (regAHi R - regALo R) ^ 2 / (a * regALo R * regAHi R) := by
      rw [ha_comb]
      have hpos_c : (1 - lam) * regALo R + lam * regAHi R ≠ 0 := by rw [← ha_comb]; exact ha_pos.ne'
      field_simp [hpos_c, haLo_pos.ne', haHi_pos.ne']; ring
    have hnn : 0 ≤ lam * (1 - lam) * (regAHi R - regALo R) ^ 2 / (a * regALo R * regAHi R) :=
      div_nonneg (mul_nonneg (mul_nonneg hlam0 (by linarith)) (sq_nonneg _)) (by positivity)
    linarith
  let C : ℝ := (t2SUpper / 4) * max 0 (regionNegPhiDD R (θ - s))
  have ht2_4_nn : 0 ≤ t2SUpper / 4 := by unfold t2SUpper; norm_num
  have hC_nn : 0 ≤ C := mul_nonneg ht2_4_nn (le_max_left 0 (regionNegPhiDD R (θ - s)))
  have hpen_conv : C * (1 / a) ≤ (1 - lam) * (C * (1 / regALo R)) + lam * (C * (1 / regAHi R)) := by
    have := mul_le_mul_of_nonneg_left hinv_conv hC_nn; linarith
  have hrew : ∀ x : ℝ, (t2SUpper / (4 * x)) * max 0 (regionNegPhiDD R (θ - s)) = C * (1 / x) := fun x => by dsimp only [C]; ring
  rw [hrew a, hG_aff]; rw [hrew (regALo R)] at hlo_ep; rw [hrew (regAHi R)] at hhi_ep; nlinarith

noncomputable def regionWExt (R : DualRegion) : ℝ :=
  2 * (1 - 2 * paramS) * regW R 0 +
  4 * sumRangeR (fun n => regW R n * (Real.sin ((n : ℝ) * freqX0) - Real.sin ((n : ℝ) * (2 * freqX0 * paramS))) / ((n : ℝ) * freqX0)) degN

noncomputable def regionN2 (R : DualRegion) : ℝ :=
  (regQ R 0) ^ 2 / regW R 0 + 2 * sumRangeR (fun n => (regQ R n) ^ 2 / regW R n) degN

def n2BoundTable : Nat → Array Int
  | 0 => #[0, 0, 1062853508556521, 771205863242686, 38551521439823, 5865073, 0, 0, 18534021356, 467401148155, 0, 0, 59665195435, 255349745084, 0, 0, 52285314535, 26604990493, 0, 0, 12760492825, 5379822531, 0, 0, 3505214369]
  | 1 => #[0, 0, 1206823396493433, 743167359079080, 23535411185492, 0, 0, 4106773066653, 27409173317, 2480528547549, 0, 0, 188855698015, 467894172976, 0, 0, 105730823498, 81489843818, 0, 0, 37001635323, 11341494494, 0, 0, 8501331558]
  | 2 => #[0, 0, 1322364430181188, 756967157282765, 19218025081015, 0, 0, 2678302880727, 1264933684, 0, 0, 179215748370, 239495451352, 0, 0, 109318090879, 264956366167, 0, 0, 72685430464, 127184808832, 0, 0, 88023757824, 29807733102]
  | 3 => #[0, 0, 1511760406764057, 808974049893805, 11881766007720, 0, 0, 3717054590059, 20664786361, 0, 0, 182087439861, 251982489505, 0, 0, 120481947004, 315848155784, 0, 0, 61312500000, 43708797724, 0, 0, 38461539, 0]
  | 4 => #[0, 0, 2105414276307979, 945965821744884, 678010167680, 0, 0, 2063381684089, 0, 0, 2486382216368, 245060300257, 0, 0, 52489479150, 0, 0, 11997097524, 23133750608, 0, 0, 51168368492, 0, 0, 37719863708]
  | 5 => #[0, 0, 4241631589588399, 1082257158774216, 0, 0, 32979532914345, 0, 0, 6670179269873, 0, 0, 6122713904737, 8007401348097, 0, 0, 1250731665136, 0, 0, 304928393020, 0, 0, 146058757803, 80537565702, 0]
  | _ => #[0, 0, 8433892820631402, 0, 0, 224656048052339, 0, 0, 51494727262841, 0, 0, 25331233327108, 0, 0, 16680005506023, 0, 0, 11825654550520, 0, 0, 6633634606540, 0, 0, 3091567118377, 0]

def wExtBoundTable : Nat → Array Int
  | 0 => #[0, -244068173, 5454700533040070, 4694143098641993, -4955023641682588, -701018708647478, 11270771, -22597417, -62822328346365, -7993485354091, -2686293, -34684032, -4671343431438, -81150127572, -14574216, -29088063, -300119626834, -16610969081, -19039426, -14901130, 23229469597, -24928557620, -14752677, -340623, 4943673133]
  | 1 => #[0, -244068173, 6096419945647426, 4482263956569406, -3208297019157506, -45683616, 11270771, -164215571589105, -380049095285292, -32075534801782, -2686293, -34684032, -12881917899399, -214121379035, -14574216, -29088063, -703964072231, -37351957912, -19039426, -14901130, 50003430425, -52833731206, -14752677, -340623, 8604168072]
  | 2 => #[0, -244068173, 6342767109055099, 4483234830374172, -3010582488228537, -45683616, 11270771, -98588534629955, -141790822715085, -12269732, -2686293, -28640304935796, -16336667866552, -738803, -14574216, -7880247157573, -1636163120861, -644610, -19039426, -1219538291431, 172085521046, -4808749, -14752677, -5333478810, 59410004705]
  | 3 => #[0, -244068173, 6375172774655300, 4481889408573647, -2967372544568097, -45683616, 11270771, -94591141790067, -132080333670782, -12269732, -2686293, -22535533737703, -12274502038622, -738803, -14574216, -6030944461881, -1229952667536, -644610, -19039426, -649689273312, 66313751211, -4808749, -14752677, -8856204, 5728475]
  | 4 => #[0, -244068173, 6728955442990906, 4343371863650768, -2478778155731018, -45683616, 11270771, -30909606929084, -50263411, -12269732, -1759812479114, -14624175352473, -27527230, -738803, -266664433666, -29088063, -8075112, -3331347286, -313312807332, -14901130, 3145068, -85711151817, -14752677, -340623, 62205500057]
  | 5 => #[0, -244068173, 8091531137652732, 3175193438679748, -68600714, -45683616, 46163825419912, -22597417, -50263411, -15647393590450, -2686293, -34684032, -42537058008507, -858002278812, -14574216, -29088063, -1564165418852, -644610, -19039426, -936640336068, 3145068, -4808749, -382891003784, -3305067371, 5728475]
  | _ => #[0, -244068173, 9356816527618920, 32428398, -68600714, -1417692827299938, 11270771, -22597417, -394236847995329, -12269732, -2686293, -102882620512486, -27527230, -738803, -20656867339380, -29088063, -8075112, -502108424070, -19039426, -14901130, 1436006434213, -4808749, -14752677, -75809791224, 5728475]

def verifyRegionGap (idx : Nat) : Bool :=
  let R := dualRegions[idx]!
  let uArr := n2BoundTable idx
  let vArr := wExtBoundTable idx
  let okN2 := verifyPow2 (fun n => if n ≤ degN then decide (R.qNum[n]! * R.qNum[n]! * scale1e9 ≤ uArr[n]! * R.wNum[n]!) else true) 5 0
  let okW := verifyPow2 (fun n =>
    if 1 ≤ n ∧ n ≤ degN then
      decide (R.wNum[n]! * ((anchorCosSin n).2 - (doubleAnchorCosSin n).2 + 2000) * 1000000 ≤ vArr[n]! * (n : Int) * 4493409458)
    else true) 5 0
  let n2Sum : Int := uArr[0]! + 2 * sumRangeZ (fun n => uArr[n]!) degN
  let wExt18 : Int := 1946200000 * R.wNum[0]! + 4 * sumRangeZ (fun n => vArr[n]!) degN
  let rhs25 : Int := 8215343 * (53800000000000000 + wExt18) + 3569314 * 1000000000000000000
  let aL := R.aLoNum
  let rhs31 : Int := 2 * aL * rhs25 * 1000000
  let lhs31 : Int :=
    4 * aL * aL * aL * 1000000000000000000000 +
    8 * aL * R.u0Num * (100000 - aL) * 100000000000000000 +
    8 * aL * aL * R.u1Num * 100000000000000000 -
    2 * R.u1Num * 4493409458 * 4493409458 * 5413 -
    8 * aL * R.u1Num * 907366 * 10000000000000 -
    4 * aL * n2Sum * 10000000000000
  okN2 && okW && decide (rhs31 < lhs31)

def verifyAllRegionGaps : Bool :=
  verifyRegionGap 0 && verifyRegionGap 1 && verifyRegionGap 2 && verifyRegionGap 3 &&
  verifyRegionGap 4 && verifyRegionGap 5 && verifyRegionGap 6

private theorem verifyAllRegionGaps_ok : verifyAllRegionGaps = true := by decide

private theorem verifyRegionGap_fin (idx : Fin 7) : verifyRegionGap idx.1 = true := by
  have h := verifyAllRegionGaps_ok
  unfold verifyAllRegionGaps at h; simp only [Bool.and_eq_true] at h
  fin_cases idx
  · exact h.1.1.1.1.1.1
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem region_duality_gap_strict (idx : Fin 7) {a : ℝ} (ha_lo : regALo (dualRegions[idx.1]!) ≤ a) :
    let R := dualRegions[idx.1]!
    targetM * (4 * paramS + regionWExt R) + (1 - 2 * targetM) <
      a ^ 2 + 2 * regU0 R * (1 - a) +
      2 * regU1 R * (a - (freqX0 ^ 2 * t2SUpper) / (4 * a) - Real.sqrt deficitDelta) - regionN2 R := by
  intro R
  have hsigns := region_meta_signs idx
  have haLo_pos : 0 < regALo R := hsigns.1
  have hu0_neg : regU0 R < 0 := hsigns.2.2.1
  have hu1_pos : 0 < regU1 R := hsigns.2.2.2
  have ha_pos : 0 < a := lt_of_lt_of_le haLo_pos ha_lo
  have hmono :
      (regALo R) ^ 2 + 2 * regU0 R * (1 - regALo R) +
      2 * regU1 R * (regALo R - (freqX0 ^ 2 * t2SUpper) / (4 * regALo R) - Real.sqrt deficitDelta) - regionN2 R ≤
      a ^ 2 + 2 * regU0 R * (1 - a) +
      2 * regU1 R * (a - (freqX0 ^ 2 * t2SUpper) / (4 * a) - Real.sqrt deficitDelta) - regionN2 R := by
    have hdiv_le : (freqX0 ^ 2 * t2SUpper) / (4 * a) ≤ (freqX0 ^ 2 * t2SUpper) / (4 * regALo R) :=
      div_le_div_of_nonneg_left (by unfold freqX0 t2SUpper; positivity) (by linarith) (by linarith)
    nlinarith
  have hchk := verifyRegionGap_fin idx
  unfold verifyRegionGap at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  let uArr := n2BoundTable idx.1
  let vArr := wExtBoundTable idx.1
  let n2Sum : Int := uArr[0]! + 2 * sumRangeZ (fun n => uArr[n]!) degN
  let wExt18 : Int := 1946200000 * R.wNum[0]! + 4 * sumRangeZ (fun n => vArr[n]!) degN
  have hn2_term : ∀ n : Nat, n ≤ degN → (regQ R n) ^ 2 / regW R n ≤ (uArr[n]! : ℝ) / (1000000000000000000 : ℝ) := by
    intro n hn
    have hsp := verifyPow2_sound _ 5 0 hchk.1.1 n (Nat.zero_le n) (by unfold degN at hn; omega)
    simp only [hn, ↓reduceIte, decide_eq_true_eq] at hsp
    have hr : (R.qNum[n]! : ℝ) * (R.qNum[n]! : ℝ) * (scale1e9 : ℝ) ≤ (uArr[n]! : ℝ) * (R.wNum[n]! : ℝ) := by exact_mod_cast hsp
    have hw_num_pos : (0 : ℝ) < (R.wNum[n]! : ℝ) := by have := region_w_pos idx n hn; unfold regW modeScale at this; linarith
    unfold scale1e9 at hr; push_cast at hr; unfold regQ regW modeScale; push_cast
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (R.wNum[n]! : ℝ) / 1000000000),
      show ((R.qNum[n]! : ℝ) / 1000000000) ^ 2 = ((R.qNum[n]! : ℝ) * (R.qNum[n]! : ℝ) * 1000000000) / (1000000000 : ℝ) ^ 3 by ring,
      show (uArr[n]! : ℝ) / 1000000000000000000 * ((R.wNum[n]! : ℝ) / 1000000000) = ((uArr[n]! : ℝ) * (R.wNum[n]! : ℝ)) / (1000000000 : ℝ) ^ 3 by ring]
    exact div_le_div_of_nonneg_right hr (by positivity)
  have hn2_le : regionN2 R ≤ (n2Sum : ℝ) / (1000000000000000000 : ℝ) := by
    unfold regionN2
    have hs := sumRangeR_mono _ _ degN (fun n _ hn2 => hn2_term n hn2)
    rw [sumRangeR_div] at hs
    have hcast : (n2Sum : ℝ) = (uArr[0]! : ℝ) + 2 * sumRangeR (fun n => (uArr[n]! : ℝ)) degN := by
      dsimp only [n2Sum]; push_cast [sumRangeZ_cast]; ring
    rw [hcast]; linarith [hn2_term 0 (Nat.zero_le _)]
  have hwext_le : regionWExt R ≤ (wExt18 : ℝ) / (1000000000000000000 : ℝ) := by
    unfold regionWExt
    have hterm : ∀ n : Nat, 1 ≤ n → n ≤ degN →
        regW R n * (Real.sin ((n : ℝ) * freqX0) - Real.sin ((n : ℝ) * (2 * freqX0 * paramS))) / ((n : ℝ) * freqX0) ≤
        (vArr[n]! : ℝ) / (1000000000000000000 : ℝ) := by
      intro n hn1 hn2
      have hsp := verifyPow2_sound _ 5 0 hchk.1.2 n (Nat.zero_le n) (by unfold degN at hn2; omega)
      simp only [hn1, hn2, and_self, ↓reduceIte, decide_eq_true_eq] at hsp
      have hr : (R.wNum[n]! : ℝ) * (((anchorCosSin n).2 : ℝ) - ((doubleAnchorCosSin n).2 : ℝ) + 2000) * 1000000 ≤
          (vArr[n]! : ℝ) * (n : ℝ) * 4493409458 := by exact_mod_cast hsp
      have hw_nn : 0 ≤ regW R n := (region_w_pos idx n hn2).le
      have hden_pos : 0 < (n : ℝ) * freqX0 := mul_pos (by exact_mod_cast hn1) (by unfold freqX0; norm_num)
      have h1 := (abs_le.mp (anchorCosSin_accurate n hn2).2).1
      have h2 := (abs_le.mp (doubleAnchorCosSin_accurate n hn2).2).2
      have hsin_ub : Real.sin ((n : ℝ) * freqX0) - Real.sin ((n : ℝ) * (2 * freqX0 * paramS)) ≤
          (((anchorCosSin n).2 : ℝ) - ((doubleAnchorCosSin n).2 : ℝ) + 2000) / (trigScale : ℝ) := by
        unfold trigScale at h1 h2 ⊢; linarith
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_ub hw_nn) hden_pos.le) ?_
      unfold regW modeScale trigScale freqX0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      push_cast
      rw [show (R.wNum[n]! : ℝ) / 1000000000 * ((((anchorCosSin n).2 : ℝ) - ((doubleAnchorCosSin n).2 : ℝ) + 2000) / 1000000000000) /
          ((n : ℝ) * (4493409458 / 1000000000)) =
          ((R.wNum[n]! : ℝ) * (((anchorCosSin n).2 : ℝ) - ((doubleAnchorCosSin n).2 : ℝ) + 2000) * 1000000) /
          ((n : ℝ) * 4493409458 * 1000000000000000000) by field_simp [hn_pos.ne']; ring,
        show (vArr[n]! : ℝ) / 1000000000000000000 = ((vArr[n]! : ℝ) * (n : ℝ) * 4493409458) / ((n : ℝ) * 4493409458 * 1000000000000000000) by field_simp [hn_pos.ne']]
      exact div_le_div_of_nonneg_right hr (by positivity)
    have hs := sumRangeR_mono _ _ degN hterm
    rw [sumRangeR_div] at hs
    have h0 : 2 * (1 - 2 * paramS) * regW R 0 = (1946200000 * (R.wNum[0]! : ℝ)) / (1000000000000000000 : ℝ) := by
      unfold paramS regW modeScale; norm_num; ring
    have hcast : (wExt18 : ℝ) = 1946200000 * (R.wNum[0]! : ℝ) + 4 * sumRangeR (fun n => (vArr[n]! : ℝ)) degN := by
      dsimp only [wExt18]; push_cast [sumRangeZ_cast]; ring
    norm_num at h0 hcast; linarith [h0, hcast, hs]
  have haL_pos : (0 : ℝ) < (R.aLoNum : ℝ) := by unfold regALo aScale at haLo_pos; linarith
  have hDgap_pos : (0 : ℝ) < 4 * (R.aLoNum : ℝ) * (10000000000000000000000000000000 : ℝ) := by positivity
  have hgap_r :
      2 * (R.aLoNum : ℝ) * (8215343 * (53800000000000000 + (wExt18 : ℝ)) + 3569314 * 1000000000000000000) * 1000000 <
      4 * (R.aLoNum : ℝ) * (R.aLoNum : ℝ) * (R.aLoNum : ℝ) * 1000000000000000000000 +
      8 * (R.aLoNum : ℝ) * (R.u0Num : ℝ) * (100000 - (R.aLoNum : ℝ)) * 100000000000000000 +
      8 * (R.aLoNum : ℝ) * (R.aLoNum : ℝ) * (R.u1Num : ℝ) * 100000000000000000 -
      2 * (R.u1Num : ℝ) * 4493409458 * 4493409458 * 5413 -
      8 * (R.aLoNum : ℝ) * (R.u1Num : ℝ) * 907366 * 10000000000000 -
      4 * (R.aLoNum : ℝ) * (n2Sum : ℝ) * 10000000000000 := by
    have hr : ((2 * R.aLoNum * (8215343 * (53800000000000000 + wExt18) + 3569314 * 1000000000000000000) * 1000000 : Int) : ℝ) <
      ((4 * R.aLoNum * R.aLoNum * R.aLoNum * 1000000000000000000000 +
        8 * R.aLoNum * R.u0Num * (100000 - R.aLoNum) * 100000000000000000 +
        8 * R.aLoNum * R.aLoNum * R.u1Num * 100000000000000000 -
        2 * R.u1Num * 4493409458 * 4493409458 * 5413 -
        8 * R.aLoNum * R.u1Num * 907366 * 10000000000000 -
        4 * R.aLoNum * n2Sum * 10000000000000 : Int) : ℝ) := by exact_mod_cast hchk.2
    push_cast at hr; linarith
  have hdiv := div_lt_div_of_pos_right hgap_r hDgap_pos
  rw [show (2 * (R.aLoNum : ℝ) * (8215343 * (53800000000000000 + (wExt18 : ℝ)) + 3569314 * 1000000000000000000) * 1000000) /
      (4 * (R.aLoNum : ℝ) * (10000000000000000000000000000000 : ℝ)) =
      targetM * (4 * paramS + (wExt18 : ℝ) / 1000000000000000000) + (1 - 2 * targetM) by
      unfold targetM paramS; field_simp [haL_pos.ne']; ring,
    show (4 * (R.aLoNum : ℝ) * (R.aLoNum : ℝ) * (R.aLoNum : ℝ) * 1000000000000000000000 +
      8 * (R.aLoNum : ℝ) * (R.u0Num : ℝ) * (100000 - (R.aLoNum : ℝ)) * 100000000000000000 +
      8 * (R.aLoNum : ℝ) * (R.aLoNum : ℝ) * (R.u1Num : ℝ) * 100000000000000000 -
      2 * (R.u1Num : ℝ) * 4493409458 * 4493409458 * 5413 -
      8 * (R.aLoNum : ℝ) * (R.u1Num : ℝ) * 907366 * 10000000000000 -
      4 * (R.aLoNum : ℝ) * (n2Sum : ℝ) * 10000000000000) /
      (4 * (R.aLoNum : ℝ) * (10000000000000000000000000000000 : ℝ)) =
      (regALo R) ^ 2 + 2 * regU0 R * (1 - regALo R) +
      2 * regU1 R * (regALo R - (freqX0 ^ 2 * t2SUpper) / (4 * regALo R) - 907366 / 1000000000) -
      (n2Sum : ℝ) / 1000000000000000000 by
      unfold regALo regU0 regU1 freqX0 t2SUpper aScale modeScale; field_simp [haL_pos.ne']; ring] at hdiv
  have hm_pos : 0 < targetM := by unfold targetM; norm_num
  nlinarith [mul_le_mul_of_nonneg_left hwext_le hm_pos.le, hn2_le, hmono, sqrt_deficitDelta_le]

end AutocorrelationC1c
