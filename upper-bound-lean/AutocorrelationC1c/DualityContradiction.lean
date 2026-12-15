module

public import AutocorrelationC1c.WindowQuadrature


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

theorem corr_background_quadratic_lb (P1 : PeriodizedDensity) (idx : Fin 7) (B : Set ℝ)
    (hB_sub : B ⊆ periodDom) (μS : ℝ) :
    let R := dualRegions[idx.1]!
    2 * (∫ v in B, P1.F v * regionQPoly R (freqX0 * (v - μS))) - regionN2 R ≤
      ∫ u in B, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) := by
  intro R
  have hFB_int : IntegrableOn P1.F B := P1.F_int.mono_set hB_sub
  let cB : Nat → ℝ := fun n => ∫ v in B, P1.F v * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))
  let sB : Nat → ℝ := fun n => ∫ v in B, P1.F v * Real.sin ((n : ℝ) * (freqX0 * (v - μS)))
  have hFc_int : ∀ n : Nat, IntegrableOn (fun v => P1.F v * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))) B := fun n =>
    hFB_int.mono' (P1.F_meas.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, Real.abs_cos_le_one ((n : ℝ) * (freqX0 * (v - μS)))]
  have hFs_int : ∀ n : Nat, IntegrableOn (fun v => P1.F v * Real.sin ((n : ℝ) * (freqX0 * (v - μS)))) B := fun n =>
    hFB_int.mono' (P1.F_meas.mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, Real.abs_sin_le_one ((n : ℝ) * (freqX0 * (v - μS)))]
  have hinner : ∀ u, ∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)) =
      regW R 0 * cB 0 + 2 * sumRangeR (fun n =>
        regW R n * (Real.cos ((n : ℝ) * (freqX0 * (u - μS))) * cB n +
                    Real.sin ((n : ℝ) * (freqX0 * (u - μS))) * sB n)) degN := by
    intro u
    have hcos_sub : ∀ n : Nat, ∫ v in B, P1.F v * (regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u)))) =
        regW R n * (Real.cos ((n : ℝ) * (freqX0 * (u - μS))) * cB n + Real.sin ((n : ℝ) * (freqX0 * (u - μS))) * sB n) := fun n => by
      rw [show (fun v => P1.F v * (regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u))))) =
          fun v => (regW R n * Real.cos ((n : ℝ) * (freqX0 * (u - μS)))) * (P1.F v * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))) +
                   (regW R n * Real.sin ((n : ℝ) * (freqX0 * (u - μS)))) * (P1.F v * Real.sin ((n : ℝ) * (freqX0 * (v - μS)))) by
            ext v; rw [show (n : ℝ) * (freqX0 * (v - u)) = (n : ℝ) * (freqX0 * (v - μS)) - (n : ℝ) * (freqX0 * (u - μS)) by ring, Real.cos_sub]; ring,
        integral_add ((hFc_int n).const_mul _) ((hFs_int n).const_mul _), integral_const_mul, integral_const_mul]
      dsimp only [cB, sB]; ring
    have hsum_v : ∀ N : Nat,
        IntegrableOn (fun v => P1.F v * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u)))) N) B ∧
        ∫ v in B, P1.F v * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u)))) N =
          sumRangeR (fun n => regW R n * (Real.cos ((n : ℝ) * (freqX0 * (u - μS))) * cB n + Real.sin ((n : ℝ) * (freqX0 * (u - μS))) * sB n)) N := by
      intro N; induction N with
      | zero => simp [sumRangeR]
      | succ n ih =>
        have ht_int : IntegrableOn (fun v => P1.F v * (regW R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - u))))) B :=
          (hFB_int.const_mul |regW R (n + 1)|).mono'
            (P1.F_meas.mul (measurable_const.mul (Real.continuous_cos.comp
              (continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const)))).measurable)).aestronglyMeasurable <|
            ae_of_all _ fun v => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P1.F_nn v)]
              have : |regW R (n + 1)| * |Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - u)))| ≤ |regW R (n + 1)| := by
                nlinarith [abs_nonneg (regW R (n + 1)), Real.abs_cos_le_one (((n + 1 : Nat) : ℝ) * (freqX0 * (v - u)))]
              nlinarith [P1.F_nn v]
        have hr : (fun v => P1.F v * sumRangeR (fun k => regW R k * Real.cos ((k : ℝ) * (freqX0 * (v - u)))) (n + 1)) =
            fun v => P1.F v * sumRangeR (fun k => regW R k * Real.cos ((k : ℝ) * (freqX0 * (v - u)))) n +
                     P1.F v * (regW R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - u)))) := by ext v; simp only [sumRangeR]; ring
        refine ⟨by rw [hr]; exact ih.1.add ht_int, ?_⟩
        rw [hr, integral_add ih.1 ht_int, ih.2, hcos_sub (n + 1)]; simp only [sumRangeR]
    have hc0 : cB 0 = ∫ v in B, P1.F v := by dsimp only [cB]; simp
    rw [show (fun v => P1.F v * regionPhi R (freqX0 * (v - u))) =
        fun v => regW R 0 * P1.F v + 2 * (P1.F v * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u)))) degN) by ext v; unfold regionPhi; ring,
      integral_add (hFB_int.const_mul _) ((hsum_v degN).1.const_mul 2), integral_const_mul, integral_const_mul, (hsum_v degN).2, hc0]
  have houter : ∫ u in B, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) =
      regW R 0 * (cB 0) ^ 2 + 2 * sumRangeR (fun n => regW R n * ((cB n) ^ 2 + (sB n) ^ 2)) degN := by
    simp_rw [hinner]
    have hsum_u : ∀ N : Nat,
        IntegrableOn (fun u => P1.F u * sumRangeR (fun n =>
          regW R n * (Real.cos ((n : ℝ) * (freqX0 * (u - μS))) * cB n + Real.sin ((n : ℝ) * (freqX0 * (u - μS))) * sB n)) N) B ∧
        ∫ u in B, P1.F u * sumRangeR (fun n =>
          regW R n * (Real.cos ((n : ℝ) * (freqX0 * (u - μS))) * cB n + Real.sin ((n : ℝ) * (freqX0 * (u - μS))) * sB n)) N =
          sumRangeR (fun n => regW R n * ((cB n) ^ 2 + (sB n) ^ 2)) N := by
      intro N; induction N with
      | zero => simp [sumRangeR]
      | succ n ih =>
        have ht_rw : (fun u => P1.F u * (regW R (n + 1) *
            (Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS))) * cB (n + 1) +
             Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS))) * sB (n + 1)))) =
          fun u => (regW R (n + 1) * cB (n + 1)) * (P1.F u * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS)))) +
                   (regW R (n + 1) * sB (n + 1)) * (P1.F u * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS)))) := by ext u; ring
        have ht_int : IntegrableOn (fun u => P1.F u * (regW R (n + 1) *
            (Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS))) * cB (n + 1) +
             Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS))) * sB (n + 1)))) B := by
          rw [ht_rw]; exact ((hFc_int (n + 1)).const_mul _).add ((hFs_int (n + 1)).const_mul _)
        have hr : (fun u => P1.F u * sumRangeR (fun k =>
            regW R k * (Real.cos ((k : ℝ) * (freqX0 * (u - μS))) * cB k + Real.sin ((k : ℝ) * (freqX0 * (u - μS))) * sB k)) (n + 1)) =
          fun u => P1.F u * sumRangeR (fun k =>
            regW R k * (Real.cos ((k : ℝ) * (freqX0 * (u - μS))) * cB k + Real.sin ((k : ℝ) * (freqX0 * (u - μS))) * sB k)) n +
            P1.F u * (regW R (n + 1) * (Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS))) * cB (n + 1) +
              Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * (u - μS))) * sB (n + 1))) := by ext u; simp only [sumRangeR]; ring
        refine ⟨by rw [hr]; exact ih.1.add ht_int, ?_⟩
        rw [hr, integral_add ih.1 ht_int, ih.2, ht_rw,
          integral_add ((hFc_int (n + 1)).const_mul _) ((hFs_int (n + 1)).const_mul _),
          integral_const_mul, integral_const_mul]
        simp only [sumRangeR]; dsimp only [cB, sB]; ring
    have hc0 : cB 0 = ∫ u in B, P1.F u := by dsimp only [cB]; simp
    rw [show (fun u => P1.F u * (regW R 0 * cB 0 + 2 * sumRangeR (fun n =>
          regW R n * (Real.cos ((n : ℝ) * (freqX0 * (u - μS))) * cB n + Real.sin ((n : ℝ) * (freqX0 * (u - μS))) * sB n)) degN)) =
        fun u => (regW R 0 * cB 0) * P1.F u + 2 * (P1.F u * sumRangeR (fun n =>
          regW R n * (Real.cos ((n : ℝ) * (freqX0 * (u - μS))) * cB n + Real.sin ((n : ℝ) * (freqX0 * (u - μS))) * sB n)) degN) by ext u; ring,
      integral_add (hFB_int.const_mul _) ((hsum_u degN).1.const_mul 2), integral_const_mul, integral_const_mul, (hsum_u degN).2, ← hc0]; ring
  have hQ_eq : ∫ v in B, P1.F v * regionQPoly R (freqX0 * (v - μS)) = regQ R 0 * cB 0 + 2 * sumRangeR (fun n => regQ R n * cB n) degN := by
    have hsum_q : ∀ N : Nat,
        IntegrableOn (fun v => P1.F v * sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))) N) B ∧
        ∫ v in B, P1.F v * sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))) N =
          sumRangeR (fun n => regQ R n * cB n) N := by
      intro N; induction N with
      | zero => simp [sumRangeR]
      | succ n ih =>
        have ht_rw : (fun v => P1.F v * (regQ R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - μS))))) =
            fun v => regQ R (n + 1) * (P1.F v * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - μS)))) := by ext v; ring
        have ht_int : IntegrableOn (fun v => P1.F v * (regQ R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - μS))))) B := by
          rw [ht_rw]; exact (hFc_int (n + 1)).const_mul _
        have hr : (fun v => P1.F v * sumRangeR (fun k => regQ R k * Real.cos ((k : ℝ) * (freqX0 * (v - μS)))) (n + 1)) =
            fun v => P1.F v * sumRangeR (fun k => regQ R k * Real.cos ((k : ℝ) * (freqX0 * (v - μS)))) n +
                     P1.F v * (regQ R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - μS)))) := by ext v; simp only [sumRangeR]; ring
        refine ⟨by rw [hr]; exact ih.1.add ht_int, ?_⟩
        rw [hr, integral_add ih.1 ht_int, ih.2, ht_rw, integral_const_mul]; simp only [sumRangeR]; dsimp only [cB]
    have hc0 : cB 0 = ∫ v in B, P1.F v := by dsimp only [cB]; simp
    rw [show (fun v => P1.F v * regionQPoly R (freqX0 * (v - μS))) =
        fun v => regQ R 0 * P1.F v + 2 * (P1.F v * sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))) degN) by ext v; unfold regionQPoly; ring,
      integral_add (hFB_int.const_mul _) ((hsum_q degN).1.const_mul 2), integral_const_mul, integral_const_mul, (hsum_q degN).2, hc0]
  rw [houter, hQ_eq]; unfold regionN2
  have h0 : 2 * regQ R 0 * cB 0 - (regQ R 0) ^ 2 / regW R 0 ≤ regW R 0 * (cB 0) ^ 2 := by
    have hw0 : 0 < regW R 0 := region_w_pos idx 0 (Nat.zero_le _)
    have hw0_ne : regW R 0 ≠ 0 := hw0.ne'
    have hsq := mul_nonneg hw0.le (sq_nonneg (cB 0 - regQ R 0 / regW R 0))
    have heq : regW R 0 * (cB 0 - regQ R 0 / regW R 0) ^ 2 = regW R 0 * (cB 0) ^ 2 - 2 * regQ R 0 * cB 0 + (regQ R 0) ^ 2 / regW R 0 := by
      field_simp [hw0_ne]; ring
    linarith
  have hsum_sq : sumRangeR (fun n => 2 * regQ R n * cB n - (regQ R n) ^ 2 / regW R n) degN ≤
      sumRangeR (fun n => regW R n * ((cB n) ^ 2 + (sB n) ^ 2)) degN := by
    refine sumRangeR_mono _ _ degN fun n _ hn => ?_
    have hwn : 0 < regW R n := region_w_pos idx n hn
    have hwn_ne : regW R n ≠ 0 := hwn.ne'
    have hsq1 := mul_nonneg hwn.le (sq_nonneg (cB n - regQ R n / regW R n))
    have hsq2 := mul_nonneg hwn.le (sq_nonneg (sB n))
    have heq : regW R n * (cB n - regQ R n / regW R n) ^ 2 = regW R n * (cB n) ^ 2 - 2 * regQ R n * cB n + (regQ R n) ^ 2 / regW R n := by
      field_simp [hwn_ne]; ring
    linarith
  rw [sumRangeR_sub] at hsum_sq
  have hmul2 : sumRangeR (fun n => 2 * regQ R n * cB n) degN = 2 * sumRangeR (fun n => regQ R n * cB n) degN := by
    rw [← sumRangeR_mul_left]; congr 1; ext n; ring
  rw [hmul2] at hsum_sq; linarith

private theorem regionPhi_inner_expand (P1 : PeriodizedDensity) (R : DualRegion) (E2 : Set ℝ)
    (hE2 : E2 ⊆ periodDom) (u : ℝ) :
    ∫ v in E2, P1.F v * regionPhi R (freqX0 * (v - u)) =
      regW R 0 * (∫ v in E2, P1.F v) + 2 * sumRangeR (fun n => regW R n *
        (Real.cos ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
         Real.sin ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) degN := by
  have hE2F := P1.F_int.mono_set hE2
  have hFc : ∀ n : Nat, IntegrableOn (fun v => P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) E2 := fun n =>
    hE2F.mono' (P1.F_meas.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, Real.abs_cos_le_one ((n : ℝ) * (freqX0 * v))]
  have hFs : ∀ n : Nat, IntegrableOn (fun v => P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))) E2 := fun n =>
    hE2F.mono' (P1.F_meas.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, Real.abs_sin_le_one ((n : ℝ) * (freqX0 * v))]
  have hsum_v : ∀ N : Nat,
      IntegrableOn (fun v => P1.F v * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u)))) N) E2 ∧
      ∫ v in E2, P1.F v * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u)))) N =
        sumRangeR (fun n => regW R n *
          (Real.cos ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
           Real.sin ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) N := by
    intro N; induction N with
    | zero => simp [sumRangeR]
    | succ n ih =>
      have htr : (fun v => P1.F v * (regW R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - u))))) =
          fun v => (regW R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * u))) * (P1.F v * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * v))) +
                   (regW R (n + 1) * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * u))) * (P1.F v * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * v))) := by
        ext v; rw [show ((n + 1 : Nat) : ℝ) * (freqX0 * (v - u)) = ((n + 1 : Nat) : ℝ) * (freqX0 * v) - ((n + 1 : Nat) : ℝ) * (freqX0 * u) by ring, Real.cos_sub]; ring
      have hti : IntegrableOn (fun v => P1.F v * (regW R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - u))))) E2 := by
        rw [htr]; exact ((hFc (n + 1)).const_mul _).add ((hFs (n + 1)).const_mul _)
      have hr : (fun v => P1.F v * sumRangeR (fun k => regW R k * Real.cos ((k : ℝ) * (freqX0 * (v - u)))) (n + 1)) =
          fun v => P1.F v * sumRangeR (fun k => regW R k * Real.cos ((k : ℝ) * (freqX0 * (v - u)))) n +
                   P1.F v * (regW R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * (v - u)))) := by ext v; simp only [sumRangeR]; ring
      refine ⟨by rw [hr]; exact ih.1.add hti, ?_⟩
      rw [hr, integral_add ih.1 hti, ih.2, htr, integral_add ((hFc (n + 1)).const_mul _) ((hFs (n + 1)).const_mul _),
        integral_const_mul, integral_const_mul]; simp only [sumRangeR]; ring
  rw [show (fun v => P1.F v * regionPhi R (freqX0 * (v - u))) =
      fun v => regW R 0 * P1.F v + 2 * (P1.F v * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * (v - u)))) degN) by ext v; unfold regionPhi; ring,
    integral_add (hE2F.const_mul _) ((hsum_v degN).1.const_mul 2), integral_const_mul, integral_const_mul, (hsum_v degN).2]

private theorem regionPhi_outer_integrable (P1 : PeriodizedDensity) (idx : Fin 7) (E1 E2 : Set ℝ)
    (hE2_meas : MeasurableSet E2) (hE1 : E1 ⊆ periodDom) (hE2 : E2 ⊆ periodDom) :
    let R := dualRegions[idx.1]!
    IntegrableOn (fun u => P1.F u * ∫ v in E2, P1.F v * regionPhi R (freqX0 * (v - u))) E1 := by
  intro R
  have hE2F := P1.F_int.mono_set hE2
  have hphi_int_v : ∀ u, IntegrableOn (fun v => P1.F v * regionPhi R (freqX0 * (v - u))) periodDom := fun u =>
    P1.F_int.mono' (P1.F_meas.mul ((regionPhi_cont R).comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, regionPhi_abs_le_one idx (freqX0 * (v - u))]
  have hcont : Continuous (fun u => ∫ v in E2, P1.F v * regionPhi R (freqX0 * (v - u))) := by
    rw [funext (regionPhi_inner_expand P1 R E2 hE2)]
    have hcs := continuous_sumRangeR (fun n u => regW R n *
        (Real.cos ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
         Real.sin ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v)))))
      (fun n => by fun_prop) degN
    fun_prop
  refine (P1.F_int.mono_set hE1).mono' (P1.F_meas.mul hcont.measurable).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have hbnd : |∫ v in E2, P1.F v * regionPhi R (freqX0 * (v - u))| ≤ 1 := by
    calc |∫ v in E2, P1.F v * regionPhi R (freqX0 * (v - u))|
        ≤ ∫ v in E2, |P1.F v * regionPhi R (freqX0 * (v - u))| := abs_integral_le_integral_abs
      _ ≤ ∫ v in E2, P1.F v :=
          setIntegral_mono_on ((hphi_int_v u).mono_set hE2).abs hE2F hE2_meas fun v _ => by
            rw [abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, regionPhi_abs_le_one idx (freqX0 * (v - u))]
      _ ≤ ∫ v in periodDom, P1.F v := setIntegral_mono_set P1.F_int (ae_of_all _ P1.F_nn) (Filter.Eventually.of_forall hE2)
      _ = 1 := P1.F_one
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn u)]; nlinarith [P1.F_nn u]

private theorem regionPhi_sym_cross (P1 : PeriodizedDensity) (idx : Fin 7) (S B : Set ℝ)
    (hS_sub : S ⊆ periodDom) (hB_sub : B ⊆ periodDom) :
    let R := dualRegions[idx.1]!
    ∫ u in S, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) =
      ∫ v in B, P1.F v * (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) := by
  intro R
  have hExpand : ∀ (E1 E2 : Set ℝ), E1 ⊆ periodDom → E2 ⊆ periodDom →
      ∫ u in E1, P1.F u * (∫ v in E2, P1.F v * regionPhi R (freqX0 * (v - u))) =
      regW R 0 * (∫ u in E1, P1.F u) * (∫ v in E2, P1.F v) +
      2 * sumRangeR (fun n => regW R n *
        ((∫ u in E1, P1.F u * Real.cos ((n : ℝ) * (freqX0 * u))) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
         (∫ u in E1, P1.F u * Real.sin ((n : ℝ) * (freqX0 * u))) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) degN := by
    intro E1 E2 hE1 hE2
    have h1F := P1.F_int.mono_set hE1
    have hFc : ∀ n : Nat, IntegrableOn (fun x => P1.F x * Real.cos ((n : ℝ) * (freqX0 * x))) E1 := fun n =>
      h1F.mono' (P1.F_meas.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable <|
        ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn x)]; nlinarith [P1.F_nn x, Real.abs_cos_le_one ((n : ℝ) * (freqX0 * x))]
    have hFs : ∀ n : Nat, IntegrableOn (fun x => P1.F x * Real.sin ((n : ℝ) * (freqX0 * x))) E1 := fun n =>
      h1F.mono' (P1.F_meas.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable <|
        ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn x)]; nlinarith [P1.F_nn x, Real.abs_sin_le_one ((n : ℝ) * (freqX0 * x))]
    simp_rw [regionPhi_inner_expand P1 R E2 hE2]
    have hsu : ∀ N : Nat,
        IntegrableOn (fun u => P1.F u * sumRangeR (fun n => regW R n *
          (Real.cos ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
           Real.sin ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) N) E1 ∧
        ∫ u in E1, P1.F u * sumRangeR (fun n => regW R n *
          (Real.cos ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
           Real.sin ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) N =
        sumRangeR (fun n => regW R n *
          ((∫ u in E1, P1.F u * Real.cos ((n : ℝ) * (freqX0 * u))) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
           (∫ u in E1, P1.F u * Real.sin ((n : ℝ) * (freqX0 * u))) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) N := by
      intro N; induction N with
      | zero => simp [sumRangeR]
      | succ n ih =>
        have htr : (fun u => P1.F u * (regW R (n + 1) *
            (Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * v))) +
             Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * v)))))) =
          fun u => (regW R (n + 1) * (∫ v in E2, P1.F v * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * v)))) *
              (P1.F u * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * u))) +
            (regW R (n + 1) * (∫ v in E2, P1.F v * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * v)))) *
              (P1.F u * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * u))) := by ext u; ring
        have hti : IntegrableOn (fun u => P1.F u * (regW R (n + 1) *
            (Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * v))) +
             Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * v)))))) E1 := by
          rw [htr]; exact ((hFc (n + 1)).const_mul _).add ((hFs (n + 1)).const_mul _)
        have hr : (fun u => P1.F u * sumRangeR (fun k => regW R k *
            (Real.cos ((k : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((k : ℝ) * (freqX0 * v))) +
             Real.sin ((k : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((k : ℝ) * (freqX0 * v))))) (n + 1)) =
          fun u => P1.F u * sumRangeR (fun k => regW R k *
            (Real.cos ((k : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((k : ℝ) * (freqX0 * v))) +
             Real.sin ((k : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((k : ℝ) * (freqX0 * v))))) n +
            P1.F u * (regW R (n + 1) *
              (Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * v))) +
               Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin (((n + 1 : Nat) : ℝ) * (freqX0 * v))))) := by
          ext u; simp only [sumRangeR]; ring
        refine ⟨by rw [hr]; exact ih.1.add hti, ?_⟩
        rw [hr, integral_add ih.1 hti, ih.2, htr, integral_add ((hFc (n + 1)).const_mul _) ((hFs (n + 1)).const_mul _),
          integral_const_mul, integral_const_mul]; simp only [sumRangeR]; ring
    rw [show (fun u => P1.F u * (regW R 0 * (∫ v in E2, P1.F v) + 2 * sumRangeR (fun n => regW R n *
          (Real.cos ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
           Real.sin ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) degN)) =
        fun u => (regW R 0 * (∫ v in E2, P1.F v)) * P1.F u + 2 * (P1.F u * sumRangeR (fun n => regW R n *
          (Real.cos ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
           Real.sin ((n : ℝ) * (freqX0 * u)) * (∫ v in E2, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) degN) by ext u; ring,
      integral_add (h1F.const_mul _) ((hsu degN).1.const_mul 2), integral_const_mul, integral_const_mul, (hsu degN).2]; ring
  have heven_u : ∀ v, (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) = ∫ u in S, P1.F u * regionPhi R (freqX0 * (u - v)) := fun v => by
    congr 1; ext u; rw [show freqX0 * (v - u) = -(freqX0 * (u - v)) by ring, regionPhi_even]
  simp_rw [heven_u]; rw [hExpand S B hS_sub hB_sub, hExpand B S hB_sub hS_sub]
  have hsum_sym : ∀ N : Nat,
      sumRangeR (fun n => regW R n *
        ((∫ u in S, P1.F u * Real.cos ((n : ℝ) * (freqX0 * u))) * (∫ v in B, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) +
         (∫ u in S, P1.F u * Real.sin ((n : ℝ) * (freqX0 * u))) * (∫ v in B, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))))) N =
      sumRangeR (fun n => regW R n *
        ((∫ v in B, P1.F v * Real.cos ((n : ℝ) * (freqX0 * v))) * (∫ u in S, P1.F u * Real.cos ((n : ℝ) * (freqX0 * u))) +
         (∫ v in B, P1.F v * Real.sin ((n : ℝ) * (freqX0 * v))) * (∫ u in S, P1.F u * Real.sin ((n : ℝ) * (freqX0 * u))))) N := by
    intro N; induction N with | zero => simp [sumRangeR] | succ n ih => simp only [sumRangeR, ih]; ring
  rw [hsum_sym degN]; ring

theorem bilin_spike_background_split (P1 : PeriodizedDensity) (idx : Fin 7) :
    let R := dualRegions[idx.1]!
    let S : Set ℝ := Set.Icc (-paramS) paramS
    let B : Set ℝ := periodDom \ S
    let a : ℝ := ∫ u in S, P1.F u
    a ^ 2 + 2 * (∫ v in B, P1.F v * (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u)))) +
      (∫ u in B, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)))) ≤
      ∫ t in periodDom, P1.G t * extTestKernel R t := by
  intro R S B a
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hB_meas : MeasurableSet B := periodDom_meas.diff hS_meas
  have hS_sub : S ⊆ periodDom := fun u hu => by have := periodL0_bracket.1; dsimp only [S] at hu; unfold paramS at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hB_sub : B ⊆ periodDom := Set.sdiff_subset
  have hdisj : Disjoint S B := disjoint_sdiff_self_right
  have hunion : periodDom = S ∪ B := (Set.union_sdiff_cancel hS_sub).symm
  have hFS_int : IntegrableOn P1.F S := P1.F_int.mono_set hS_sub
  have h_bilin := P1.bilinear_corr (extTestKernel R) (extTestKernel_meas R) (extTestKernel_periodic R) ⟨1, extTestKernel_abs_le_one idx⟩
  have hpsi_int_v : ∀ u, IntegrableOn (fun v => P1.F v * extTestKernel R (v - u)) periodDom := fun u =>
    P1.F_int.mono' (P1.F_meas.mul ((extTestKernel_meas R).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, extTestKernel_abs_le_one idx (v - u)]
  have hphi_int_v : ∀ u, IntegrableOn (fun v => P1.F v * regionPhi R (freqX0 * (v - u))) periodDom := fun u =>
    P1.F_int.mono' (P1.F_meas.mul ((regionPhi_cont R).comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, regionPhi_abs_le_one idx (freqX0 * (v - u))]
  have hSS_eq : ∀ u ∈ S, ∫ v in S, P1.F v * extTestKernel R (v - u) = a := fun u hu =>
    setIntegral_congr_fun hS_meas fun v hv => by
      have hvu : |v - u| ≤ 2 * paramS := abs_le.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩
      have hdom : v - u ∈ periodDom := by have := periodL0_bracket.1; unfold paramS at hvu; rw [abs_le] at hvu; exact ⟨by linarith, by linarith⟩
      unfold extTestKernel; rw [wrapDom_eq_self hdom]; simp [hvu]
  have hinner_S : ∀ u ∈ S, a + (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) ≤ ∫ v in periodDom, P1.F v * extTestKernel R (v - u) := fun u hu => by
    rw [hunion, setIntegral_union hdisj hB_meas ((hpsi_int_v u).mono_set hS_sub) ((hpsi_int_v u).mono_set hB_sub), hSS_eq u hu]
    exact add_le_add le_rfl (setIntegral_mono_on ((hphi_int_v u).mono_set hB_sub) ((hpsi_int_v u).mono_set hB_sub) hB_meas fun v _ =>
      mul_le_mul_of_nonneg_left (regionPhi_le_extTestKernel idx (v - u)) (P1.F_nn v))
  have hinner_B : ∀ u ∈ B, (∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u))) + (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) ≤
      ∫ v in periodDom, P1.F v * extTestKernel R (v - u) := fun u _ => by
    rw [hunion, setIntegral_union hdisj hB_meas ((hpsi_int_v u).mono_set hS_sub) ((hpsi_int_v u).mono_set hB_sub)]
    exact add_le_add
      (setIntegral_mono_on ((hphi_int_v u).mono_set hS_sub) ((hpsi_int_v u).mono_set hS_sub) hS_meas fun v _ =>
        mul_le_mul_of_nonneg_left (regionPhi_le_extTestKernel idx (v - u)) (P1.F_nn v))
      (setIntegral_mono_on ((hphi_int_v u).mono_set hB_sub) ((hpsi_int_v u).mono_set hB_sub) hB_meas fun v _ =>
        mul_le_mul_of_nonneg_left (regionPhi_le_extTestKernel idx (v - u)) (P1.F_nn v))
  have houter_psi_int : IntegrableOn (fun u => P1.F u * ∫ v in periodDom, P1.F v * extTestKernel R (v - u)) periodDom := by
    have hm_in : Measurable (fun u => ∫ v in periodDom, P1.F v * extTestKernel R (v - u)) :=
      ((P1.F_meas.comp measurable_snd).mul ((extTestKernel_meas R).comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
    refine P1.F_int.mono' (P1.F_meas.mul hm_in).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have hbnd : |∫ v in periodDom, P1.F v * extTestKernel R (v - u)| ≤ 1 := by
      calc |∫ v in periodDom, P1.F v * extTestKernel R (v - u)|
          ≤ ∫ v in periodDom, |P1.F v * extTestKernel R (v - u)| := abs_integral_le_integral_abs
        _ ≤ ∫ v in periodDom, P1.F v :=
            setIntegral_mono_on (hpsi_int_v u).abs P1.F_int periodDom_meas fun v _ => by
              rw [abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, extTestKernel_abs_le_one idx (v - u)]
        _ = 1 := P1.F_one
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn u)]; nlinarith [P1.F_nn u]
  have hsplit_dom : ∫ u in periodDom, P1.F u * (∫ v in periodDom, P1.F v * extTestKernel R (v - u)) =
      (∫ u in S, P1.F u * (∫ v in periodDom, P1.F v * extTestKernel R (v - u))) +
      (∫ u in B, P1.F u * (∫ v in periodDom, P1.F v * extTestKernel R (v - u))) := by
    rw [← setIntegral_union hdisj hB_meas (houter_psi_int.mono_set hS_sub) (houter_psi_int.mono_set hB_sub), ← hunion]
  rw [h_bilin, hsplit_dom]
  have hS_part : a ^ 2 + (∫ u in S, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)))) ≤
      ∫ u in S, P1.F u * (∫ v in periodDom, P1.F v * extTestKernel R (v - u)) := by
    have hr : (fun u => P1.F u * (a + ∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)))) =
        fun u => a * P1.F u + P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) := by ext u; ring
    have h1 : a ^ 2 + (∫ u in S, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)))) =
        ∫ u in S, P1.F u * (a + ∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) := by
      rw [hr, integral_add (hFS_int.const_mul a) (regionPhi_outer_integrable P1 idx S B hB_meas hS_sub hB_sub), integral_const_mul]; dsimp only [a]; ring
    rw [h1]
    exact setIntegral_mono_on (by rw [hr]; exact (hFS_int.const_mul a).add (regionPhi_outer_integrable P1 idx S B hB_meas hS_sub hB_sub))
      (houter_psi_int.mono_set hS_sub) hS_meas fun u hu => mul_le_mul_of_nonneg_left (hinner_S u hu) (P1.F_nn u)
  have hB_part : (∫ u in B, P1.F u * (∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u)))) +
      (∫ u in B, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)))) ≤
      ∫ u in B, P1.F u * (∫ v in periodDom, P1.F v * extTestKernel R (v - u)) := by
    have hr : (fun u => P1.F u * ((∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u))) +
                                  (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))))) =
        fun u => P1.F u * (∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u))) +
                 P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))) := by ext u; ring
    have h1 : (∫ u in B, P1.F u * (∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u)))) +
        (∫ u in B, P1.F u * (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)))) =
        ∫ u in B, P1.F u * ((∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u))) +
                            (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u)))) := by
      rw [hr, integral_add (regionPhi_outer_integrable P1 idx B S hS_meas hB_sub hS_sub)
        (regionPhi_outer_integrable P1 idx B B hB_meas hB_sub hB_sub)]
    have hB_int_lhs : IntegrableOn (fun u => P1.F u * ((∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u))) +
        (∫ v in B, P1.F v * regionPhi R (freqX0 * (v - u))))) B := by
      rw [hr]
      exact (regionPhi_outer_integrable P1 idx B S hS_meas hB_sub hS_sub).add
        (regionPhi_outer_integrable P1 idx B B hB_meas hB_sub hB_sub)
    rw [h1]
    exact setIntegral_mono_on hB_int_lhs
      (houter_psi_int.mono_set hB_sub) hB_meas fun u hu => mul_le_mul_of_nonneg_left (hinner_B u hu) (P1.F_nn u)
  have hI_SB_eq := regionPhi_sym_cross P1 idx S B hS_sub hB_sub
  have hBS_sym : ∫ u in B, P1.F u * (∫ v in S, P1.F v * regionPhi R (freqX0 * (v - u))) =
      ∫ v in B, P1.F v * (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) := by
    congr 1; ext v; congr 1; congr 1; ext u; rw [show freqX0 * (u - v) = -(freqX0 * (v - u)) by ring, regionPhi_even]
  linarith [hI_SB_eq, hBS_sym]

theorem periodized_density_contradiction (P : PeriodizedDensity) : False := by
  obtain ⟨P1, ha_lo0, ha_hi0, hμS_abs, hS_var⟩ := localize_spike_mass P
  let S : Set ℝ := Set.Icc (-paramS) paramS
  let B : Set ℝ := periodDom \ S
  let a : ℝ := ∫ u in S, P1.F u
  let μS : ℝ := (∫ u in S, u * P1.F u) / a
  obtain ⟨idx, ha_lo, ha_hi⟩ := dualRegions_cover_interval ha_lo0 ha_hi0
  let R := dualRegions[idx.1]!
  have hsigns := region_meta_signs idx
  have ha_pos : 0 < a := lt_of_lt_of_le hsigns.1 ha_lo
  have hu1_pos : 0 < regU1 R := hsigns.2.2.2
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hB_meas : MeasurableSet B := periodDom_meas.diff hS_meas
  have hS_sub : S ⊆ periodDom := fun u hu => by have := periodL0_bracket.1; dsimp only [S] at hu; unfold paramS at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hB_sub : B ⊆ periodDom := Set.sdiff_subset
  have hdisj : Disjoint S B := disjoint_sdiff_self_right
  have hunion : periodDom = S ∪ B := (Set.union_sdiff_cancel hS_sub).symm
  have hFS_int : IntegrableOn P1.F S := P1.F_int.mono_set hS_sub
  have hFB_int : IntegrableOn P1.F B := P1.F_int.mono_set hB_sub
  have hB_mass : ∫ v in B, P1.F v = 1 - a := by
    have h1 := P1.F_one; rw [hunion, setIntegral_union hdisj hB_meas hFS_int hFB_int] at h1; dsimp only [a]; linarith
  have h_ub := corr_extTestKernel_upper P1 idx
  have h_split_lb := bilin_spike_background_split P1 idx
  have hphi_int_v : ∀ u, IntegrableOn (fun v => P1.F v * regionPhi R (freqX0 * (v - u))) periodDom := fun u =>
    P1.F_int.mono' (P1.F_meas.mul ((regionPhi_cont R).comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, regionPhi_abs_le_one idx (freqX0 * (v - u))]
  have hS_com0 : ∫ u in S, (u - μS) * P1.F u = 0 := by
    have hu_int : IntegrableOn (fun u => u * P1.F u) S :=
      (hFS_int.const_mul paramS).mono' (measurable_id.mul P1.F_meas).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem hS_meas] with u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn u)]; nlinarith [P1.F_nn u, abs_le.mpr hu])
    rw [show (fun u => (u - μS) * P1.F u) = fun u => u * P1.F u - μS * P1.F u by ext u; ring,
      integral_sub hu_int (hFS_int.const_mul μS), integral_const_mul]
    dsimp only [μS, a]; rw [div_mul_cancel₀ _ ha_pos.ne', sub_self]
  have hS_var_div : ∫ u in S, (u - μS) ^ 2 * P1.F u ≤ t2SUpper / (2 * a) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hS_var]
  have hS_sq_int : IntegrableOn (fun u => (u - μS) ^ 2 * P1.F u) S :=
    (hFS_int.const_mul ((2 * paramS) ^ 2)).mono' (((measurable_id.sub measurable_const).pow_const 2).mul P1.F_meas).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hS_meas] with u hu
          have hμ := abs_le.mp hμS_abs
          have habs : |u - μS| ≤ 2 * paramS := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
          have hsq : (u - μS) ^ 2 ≤ (2 * paramS) ^ 2 := by rw [← sq_abs (u - μS)]; exact sq_le_sq' (by unfold paramS; linarith [abs_nonneg (u - μS)]) habs
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (P1.F_nn u)]; nlinarith [P1.F_nn u])
  have hS_lin_int : IntegrableOn (fun u => (u - μS) * P1.F u) S :=
    (hFS_int.const_mul (2 * paramS)).mono' ((measurable_id.sub measurable_const).mul P1.F_meas).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hS_meas] with u hu
          have hμ := abs_le.mp hμS_abs
          have habs : |u - μS| ≤ 2 * paramS := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn u)]; nlinarith [P1.F_nn u])
  have hpt_B : ∀ v : ℝ,
      regU0 R ≤ (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) +
        regionQPoly R (freqX0 * (v - μS)) + regU1 R * Real.cos (freqX0 * (v - μS)) := fun v => by
    let θ : ℝ := freqX0 * (v - μS)
    obtain ⟨sStar, hsStar_mem, c1, htaylor⟩ := regionPhi_second_order_lb R θ
    let M : ℝ := max 0 (regionNegPhiDD R (θ - sStar))
    have hM_nn : 0 ≤ M := le_max_left 0 _
    have hlb_int : a * regionPhi R θ - (t2SUpper / (4 * a)) * M ≤ ∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u)) := by
      have hr : (fun u => P1.F u * (regionPhi R θ + c1 * (u - μS) - (M / 2) * (u - μS) ^ 2)) =
          fun u => (regionPhi R θ * P1.F u + c1 * ((u - μS) * P1.F u)) - (M / 2) * ((u - μS) ^ 2 * P1.F u) := by ext u; ring
      have h12 : IntegrableOn (fun u => regionPhi R θ * P1.F u + c1 * ((u - μS) * P1.F u)) S := (hFS_int.const_mul _).add (hS_lin_int.const_mul _)
      have h1 : a * regionPhi R θ - (M / 2) * (∫ u in S, (u - μS) ^ 2 * P1.F u) =
          ∫ u in S, P1.F u * (regionPhi R θ + c1 * (u - μS) - (M / 2) * (u - μS) ^ 2) := by
        rw [hr, integral_sub h12 (hS_sq_int.const_mul _), integral_add (hFS_int.const_mul _) (hS_lin_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hS_com0]; dsimp only [a]; ring
      have hintR : IntegrableOn (fun u => P1.F u * regionPhi R (freqX0 * (v - u))) S := by
        rw [show (fun u => P1.F u * regionPhi R (freqX0 * (v - u))) = fun u => P1.F u * regionPhi R (freqX0 * (u - v)) by
          ext u; rw [show freqX0 * (v - u) = -(freqX0 * (u - v)) by ring, regionPhi_even]]
        exact (hphi_int_v v).mono_set hS_sub
      have h2 : ∫ u in S, P1.F u * (regionPhi R θ + c1 * (u - μS) - (M / 2) * (u - μS) ^ 2) ≤
          ∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u)) :=
        setIntegral_mono_on (by rw [hr]; exact h12.sub (hS_sq_int.const_mul _)) hintR hS_meas fun u hu => by
          have hμ := abs_le.mp hμS_abs
          have ht := htaylor (u - μS) (abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩)
          rw [show θ - freqX0 * (u - μS) = freqX0 * (v - u) by dsimp only [θ]; ring] at ht
          exact mul_le_mul_of_nonneg_left ht (P1.F_nn u)
      have h3 : (M / 2) * (∫ u in S, (u - μS) ^ 2 * P1.F u) ≤ (t2SUpper / (4 * a)) * M := by
        have := mul_le_mul_of_nonneg_left hS_var_div (by linarith : 0 ≤ M / 2)
        have : (M / 2) * (t2SUpper / (2 * a)) = (t2SUpper / (4 * a)) * M := by ring
        linarith
      linarith
    have hpen := regionG_penalized_lower idx ha_lo ha_hi (abs_le.mpr hsStar_mem) (θ := θ)
    dsimp only at hpen; rw [regionG_decomp] at hpen; linarith
  have hQ_int_B : IntegrableOn (fun v => P1.F v * regionQPoly R (freqX0 * (v - μS))) B := by
    let Cq : ℝ := |regQ R 0| + 2 * sumRangeR (fun n => |regQ R n|) degN
    have hCq : ∀ v, |regionQPoly R (freqX0 * (v - μS))| ≤ Cq := fun v => by
      unfold regionQPoly
      have ht := abs_add_le (regQ R 0) (2 * sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))) degN)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
      have hl : |sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * (freqX0 * (v - μS)))) degN| ≤ sumRangeR (fun n => |regQ R n|) degN :=
        le_trans (abs_sumRangeR_le _ _) (sumRangeR_mono _ _ degN fun n _ _ => by
          rw [abs_mul]; nlinarith [abs_nonneg (regQ R n), Real.abs_cos_le_one ((n : ℝ) * (freqX0 * (v - μS)))])
      dsimp only [Cq]; linarith
    exact (hFB_int.const_mul Cq).mono'
      (P1.F_meas.mul ((regionQPoly_cont R).comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, hCq v])
  have hcos_int_dom : IntegrableOn (fun v => P1.F v * Real.cos (freqX0 * (v - μS))) periodDom :=
    P1.F_int.mono' (P1.F_meas.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn v)]; nlinarith [P1.F_nn v, Real.abs_cos_le_one (freqX0 * (v - μS))]
  have hB_u0_lb : regU0 R * (1 - a) ≤
      (∫ v in B, P1.F v * (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u)))) +
      (∫ v in B, P1.F v * regionQPoly R (freqX0 * (v - μS))) +
      regU1 R * (∫ v in B, P1.F v * Real.cos (freqX0 * (v - μS))) := by
    have hphi_BS_int : IntegrableOn (fun v => P1.F v * ∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) B := by
      rw [show (fun v => P1.F v * ∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) =
          fun v => P1.F v * ∫ u in S, P1.F u * regionPhi R (freqX0 * (u - v)) by
        ext v; congr 1; congr 1; ext u; rw [show freqX0 * (v - u) = -(freqX0 * (u - v)) by ring, regionPhi_even]]
      exact regionPhi_outer_integrable P1 idx B S hS_meas hB_sub hS_sub
    have hr : (fun v => P1.F v * ((∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) +
        regionQPoly R (freqX0 * (v - μS)) + regU1 R * Real.cos (freqX0 * (v - μS)))) =
        fun v => (P1.F v * (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) +
          P1.F v * regionQPoly R (freqX0 * (v - μS))) + regU1 R * (P1.F v * Real.cos (freqX0 * (v - μS))) := by ext v; ring
    have h12 : IntegrableOn (fun v => P1.F v * (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) +
        P1.F v * regionQPoly R (freqX0 * (v - μS))) B := hphi_BS_int.add hQ_int_B
    have hcos_B_scaled : IntegrableOn (fun v => regU1 R * (P1.F v * Real.cos (freqX0 * (v - μS)))) B :=
      (hcos_int_dom.mono_set hB_sub).const_mul (regU1 R)
    have hrhs_int : IntegrableOn (fun v => P1.F v * ((∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) +
        regionQPoly R (freqX0 * (v - μS)) + regU1 R * Real.cos (freqX0 * (v - μS)))) B := by
      rw [hr]; exact h12.add hcos_B_scaled
    rw [show regU0 R * (1 - a) = ∫ v in B, P1.F v * regU0 R by rw [integral_mul_const, hB_mass]; ring,
      show (∫ v in B, P1.F v * (∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u)))) +
        (∫ v in B, P1.F v * regionQPoly R (freqX0 * (v - μS))) +
        regU1 R * (∫ v in B, P1.F v * Real.cos (freqX0 * (v - μS))) =
        ∫ v in B, P1.F v * ((∫ u in S, P1.F u * regionPhi R (freqX0 * (v - u))) +
          regionQPoly R (freqX0 * (v - μS)) + regU1 R * Real.cos (freqX0 * (v - μS))) by
        rw [hr, integral_add h12 hcos_B_scaled, integral_add hphi_BS_int hQ_int_B, integral_const_mul]]
    exact setIntegral_mono_on (hFB_int.mul_const (regU0 R)) hrhs_int
      hB_meas fun v _ => mul_le_mul_of_nonneg_left (hpt_B v) (P1.F_nn v)
  have hcos_S_lb : a - (freqX0 ^ 2 * t2SUpper) / (4 * a) ≤ ∫ u in S, P1.F u * Real.cos (freqX0 * (u - μS)) := by
    have hr : (fun u => P1.F u * (1 - (freqX0 * (u - μS)) ^ 2 / 2)) =
        fun u => P1.F u - (freqX0 ^ 2 / 2) * ((u - μS) ^ 2 * P1.F u) := by ext u; ring
    have h1 : a - (freqX0 ^ 2 / 2) * (∫ u in S, (u - μS) ^ 2 * P1.F u) = ∫ u in S, P1.F u * (1 - (freqX0 * (u - μS)) ^ 2 / 2) := by
      rw [hr, integral_sub hFS_int (hS_sq_int.const_mul _), integral_const_mul]
    have h2 : ∫ u in S, P1.F u * (1 - (freqX0 * (u - μS)) ^ 2 / 2) ≤ ∫ u in S, P1.F u * Real.cos (freqX0 * (u - μS)) :=
      setIntegral_mono_on (by rw [hr]; exact hFS_int.sub (hS_sq_int.const_mul (freqX0 ^ 2 / 2)))
        (hcos_int_dom.mono_set hS_sub) hS_meas fun u _ => by
          have hcos_ge : 1 - (freqX0 * (u - μS)) ^ 2 / 2 ≤ Real.cos (freqX0 * (u - μS)) := by
            have hc := cos_taylor_rem2 0 (freqX0 * (u - μS))
            simp only [zero_add, Real.cos_zero, Real.sin_zero, zero_mul, sub_zero] at hc
            linarith [(abs_le.mp hc).1]
          exact mul_le_mul_of_nonneg_left hcos_ge (P1.F_nn u)
    have h3 : (freqX0 ^ 2 / 2) * (∫ u in S, (u - μS) ^ 2 * P1.F u) ≤ (freqX0 ^ 2 * t2SUpper) / (4 * a) := by
      have := mul_le_mul_of_nonneg_left hS_var_div (by positivity : (0 : ℝ) ≤ freqX0 ^ 2 / 2)
      have : (freqX0 ^ 2 / 2) * (t2SUpper / (2 * a)) = (freqX0 ^ 2 * t2SUpper) / (4 * a) := by ring
      linarith
    linarith
  have hcos_B_ub : ∫ v in B, P1.F v * Real.cos (freqX0 * (v - μS)) ≤
      Real.sqrt deficitDelta - (a - (freqX0 ^ 2 * t2SUpper) / (4 * a)) := by
    have hsum : ∫ v in periodDom, P1.F v * Real.cos (freqX0 * (v - μS)) =
        (∫ u in S, P1.F u * Real.cos (freqX0 * (u - μS))) + (∫ v in B, P1.F v * Real.cos (freqX0 * (v - μS))) := by
      rw [hunion, setIntegral_union hdisj hB_meas (hcos_int_dom.mono_set hS_sub) (hcos_int_dom.mono_set hB_sub)]
    linarith [(abs_le.mp (P1.first_harmonic_le μS)).2]
  have hBB := corr_background_quadratic_lb P1 idx B hB_sub μS
  have hgap := region_duality_gap_strict idx ha_lo
  have hmul_u1 : 2 * regU1 R * (a - (freqX0 ^ 2 * t2SUpper) / (4 * a) - Real.sqrt deficitDelta) ≤
      -(2 * regU1 R * (∫ v in B, P1.F v * Real.cos (freqX0 * (v - μS)))) := by nlinarith [hcos_B_ub, hu1_pos]
  linarith

end AutocorrelationC1c
