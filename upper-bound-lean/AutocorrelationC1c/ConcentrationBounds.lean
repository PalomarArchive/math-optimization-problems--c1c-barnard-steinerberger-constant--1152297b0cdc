module

public import AutocorrelationC1c.PeriodicWrapping


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

theorem PeriodizedDensity.trapezoid_inner_le (P : PeriodizedDensity) (u B : ℝ) (hB : 0 ≤ B)
    (hwin : ∀ y ∈ Set.Icc (-paramR2) paramR2, windowMass P paramR1 (u + y) ≤ B) :
    ∫ v in periodDom, P.F v * trapKernel (wrapDom (v - u)) ≤ B := by
  have hr2_pos : 0 < paramR2 := by unfold paramR2 paramAlpha paramR; norm_num
  have hr1_lt : paramR1 < periodL0 / 2 := by have := periodL0_bracket.1; unfold paramR1 paramAlpha paramR; linarith
  have htau_wmeas : Measurable (fun t => trapKernel (wrapDom t)) := trapKernel_meas.comp wrapDom_meas
  have hint_v : IntegrableOn (fun v => P.F v * trapKernel (wrapDom (v - u))) periodDom :=
    P.F_int.mono' (P.F_meas.mul (htau_wmeas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (trapKernel_nonneg _)]
        nlinarith [P.F_nn v, trapKernel_le_one (wrapDom (v - u))]
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun v => mul_nonneg (P.F_nn v) (trapKernel_nonneg _))]
  let ind : ℝ → ℝ → ENNReal := fun v y => if |wrapDom (v - u - y)| ≤ paramR1 then 1 else 0
  have hind_meas : Measurable (fun p : ℝ × ℝ => ind p.1 p.2) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (wrapDom_meas.comp ((measurable_fst.sub measurable_const).sub measurable_snd))) measurable_const)
      measurable_const measurable_const
  have hpoint : ∀ v, ENNReal.ofReal (P.F v * trapKernel (wrapDom (v - u))) =
      ENNReal.ofReal (1 / (2 * paramR2)) *
        ∫⁻ y in Set.Ioc (-paramR2) paramR2, ENNReal.ofReal (P.F v) * ind v y := fun v => by
    rw [ENNReal.ofReal_mul (P.F_nn v), trapKernel_wrapDom_eq_conv (v - u),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * paramR2)),
      intervalIntegral.integral_of_le (by linarith : -paramR2 ≤ paramR2)]
    have hm_y : Measurable (fun y => if |wrapDom (v - u - y)| ≤ paramR1 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
        (wrapDom_meas.comp (measurable_const.sub measurable_id))) measurable_const)
        measurable_const measurable_const
    have hi_y : IntegrableOn (fun y => if |wrapDom (v - u - y)| ≤ paramR1 then (1 : ℝ) else 0) (Set.Ioc (-paramR2) paramR2) :=
      (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        hm_y.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hnn_y : ∀ᵐ y ∂(volume.restrict (Set.Ioc (-paramR2) paramR2)),
        0 ≤ (if |wrapDom (v - u - y)| ≤ paramR1 then (1 : ℝ) else 0) :=
      ae_of_all _ fun y => by split_ifs <;> norm_num
    rw [ofReal_integral_eq_lintegral_ofReal hi_y hnn_y]
    have hind_eq : (fun y => ENNReal.ofReal (if |wrapDom (v - u - y)| ≤ paramR1 then (1 : ℝ) else 0)) =
        fun y => ind v y := by ext y; dsimp only [ind]; split_ifs <;> simp
    rw [hind_eq, ← mul_assoc, mul_comm (ENNReal.ofReal (P.F v)), mul_assoc]
    congr 1
    exact (lintegral_const_mul (ENNReal.ofReal (P.F v)) (hind_meas.comp (measurable_const.prodMk measurable_id))).symm
  simp_rw [hpoint]
  have hprod_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (P.F p.1) * ind p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp (P.F_meas.comp measurable_fst)).mul hind_meas
  rw [lintegral_const_mul _ hprod_meas.lintegral_prod_right, lintegral_lintegral_swap hprod_meas.aemeasurable]
  have hinner_le : ∀ y ∈ Set.Ioc (-paramR2) paramR2,
      ∫⁻ v in periodDom, ENNReal.ofReal (P.F v) * ind v y ≤ ENNReal.ofReal B := by
    intro y hy
    have hper_v : Function.Periodic (fun v => ENNReal.ofReal (P.F v) * ind v y) periodL0 := fun v => by
      dsimp only [ind]; rw [P.F_per v, show v + periodL0 - u - y = (v - u - y) + periodL0 by ring, wrapDom_periodic]
    have hm_v : Measurable (fun v => ENNReal.ofReal (P.F v) * ind v y) :=
      (ENNReal.measurable_ofReal.comp P.F_meas).mul (hind_meas.comp (measurable_id.prodMk measurable_const))
    rw [← setLIntegral_periodDom_shift hm_v hper_v (u + y)]
    have hsimp : ∀ w ∈ periodDom, ENNReal.ofReal (P.F (w + (u + y))) * ind (w + (u + y)) y =
        Set.indicator (Set.Icc (-paramR1) paramR1) (fun w => ENNReal.ofReal (P.F (w + (u + y)))) w := by
      intro w hw; dsimp only [ind]
      rw [show w + (u + y) - u - y = w by ring, wrapDom_eq_self hw]
      by_cases h1 : w ∈ Set.Icc (-paramR1) paramR1
      · simp [h1, abs_le.mpr h1]
      · simp [h1, show ¬ |w| ≤ paramR1 from fun hc => h1 (abs_le.mp hc)]
    have hsub_dom : Set.Icc (-paramR1) paramR1 ⊆ periodDom := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [setLIntegral_congr_fun periodDom_meas hsimp, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub_dom,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hFsh_int : IntegrableOn (fun w => P.F (w + (u + y))) (Set.Ioc (-paramR1) paramR1) :=
      (P.shift (u + y)).F_int.mono_set fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hFsh_int (ae_of_all _ fun w => P.F_nn _)]
    have hwin_eq : ∫ w in Set.Ioc (-paramR1) paramR1, P.F (w + (u + y)) = windowMass P paramR1 (u + y) := by
      rw [← intervalIntegral.integral_of_le (by unfold paramR1 paramAlpha paramR; norm_num : -paramR1 ≤ paramR1),
        intervalIntegral.integral_comp_add_right]
      unfold windowMass
      rw [show -paramR1 + (u + y) = u + y - paramR1 by ring, show paramR1 + (u + y) = u + y + paramR1 by ring]
    rw [hwin_eq]
    exact ENNReal.ofReal_le_ofReal (hwin y ⟨le_of_lt hy.1, hy.2⟩)
  have hbound : ∫⁻ y in Set.Ioc (-paramR2) paramR2, ∫⁻ v in periodDom, ENNReal.ofReal (P.F v) * ind v y ≤
      ∫⁻ _ in Set.Ioc (-paramR2) paramR2, ENNReal.ofReal B :=
    setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun y hy => hinner_le y hy)
  refine le_trans (mul_le_mul_of_nonneg_left hbound zero_le) ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
    show paramR2 - -paramR2 = 2 * paramR2 by ring, ← mul_assoc,
    mul_comm (ENNReal.ofReal (1 / (2 * paramR2))), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * paramR2)),
    one_div_mul_cancel (by positivity : (2 * paramR2 : ℝ) ≠ 0), ENNReal.ofReal_one, mul_one]

private theorem integral_trapKernel_periodDom : ∫ t in periodDom, trapKernel t = 2 * paramR1 := by
  have hr_pos : 0 < paramR := by unfold paramR; norm_num
  have har_pos : 0 < paramAlpha * paramR := by unfold paramAlpha paramR; norm_num
  have htau_even : ∀ t, trapKernel (-t) = trapKernel t := fun t => by simp [trapKernel, abs_neg]
  have hii : ∀ u v : ℝ, IntervalIntegrable trapKernel volume u v := fun u v =>
    IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const trapKernel_meas.aestronglyMeasurable
      (ae_of_all _ fun x => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (trapKernel_nonneg x)]; exact trapKernel_le_one x)
  rw [show ∫ t in periodDom, trapKernel t = ∫ t in (-periodL0 / 2)..(periodL0 / 2), trapKernel t from
    (intervalIntegral.integral_of_le (by linarith [periodL0_pos])).symm,
    ← intervalIntegral.integral_add_adjacent_intervals (hii (-periodL0 / 2) 0) (hii 0 (periodL0 / 2))]
  have hneg_pos : ∫ t in (-periodL0 / 2)..(0 : ℝ), trapKernel t = ∫ t in (0 : ℝ)..(periodL0 / 2), trapKernel t := by
    have hc := intervalIntegral.integral_comp_neg (a := (-periodL0 / 2 : ℝ)) (b := (0 : ℝ)) trapKernel
    simp only [neg_zero, htau_even, show -(-periodL0 / 2) = periodL0 / 2 by ring] at hc
    exact hc
  rw [hneg_pos,
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 paramR) (hii paramR (periodL0 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (paramAlpha * paramR)) (hii (paramAlpha * paramR) paramR)]
  have i1 : ∫ t in (0 : ℝ)..(paramAlpha * paramR), trapKernel t = paramAlpha * paramR := by
    have hc1 : Set.EqOn trapKernel (fun _ => (1 : ℝ)) (Set.Ioc 0 (paramAlpha * paramR)) := fun t ht => by
      unfold trapKernel; rw [abs_of_pos ht.1]; simp [ht.2]
    rw [intervalIntegral.integral_of_le har_pos.le, setIntegral_congr_fun measurableSet_Ioc hc1,
      setIntegral_const, Real.volume_real_Ioc_of_le har_pos.le, smul_eq_mul]; ring
  have i2 : ∫ t in (paramAlpha * paramR)..paramR, trapKernel t = paramR2 := by
    have har_le : paramAlpha * paramR ≤ paramR := by unfold paramAlpha paramR; norm_num
    have hc2 : Set.EqOn trapKernel (fun t => (paramR - t) / (2 * paramR2)) (Set.Ioc (paramAlpha * paramR) paramR) := fun t ht => by
      unfold trapKernel; rw [abs_of_pos (lt_trans har_pos ht.1)]; simp [not_le_of_gt ht.1, ht.2]
    rw [intervalIntegral.integral_of_le har_le, setIntegral_congr_fun measurableSet_Ioc hc2, ← intervalIntegral.integral_of_le har_le]
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := paramAlpha * paramR) (b := paramR)
      (f := fun t => (paramR * t - t ^ 2 / 2) / (2 * paramR2)) (f' := fun t => (paramR - t) / (2 * paramR2))
      (fun t _ => ((((hasDerivAt_id t).const_mul paramR).sub ((hasDerivAt_pow 2 t).div_const 2)).div_const _).congr_deriv (by ring))
      (((continuous_const.sub continuous_id).div_const _).intervalIntegrable (paramAlpha * paramR) paramR)
    rw [hd]; unfold paramR2 paramAlpha paramR; norm_num
  have i3 : ∫ t in paramR..(periodL0 / 2), trapKernel t = 0 := by
    have hle3 : paramR ≤ periodL0 / 2 := by have := periodL0_bracket.1; unfold paramR; linarith
    have hc3 : Set.EqOn trapKernel (fun _ => (0 : ℝ)) (Set.Ioc paramR (periodL0 / 2)) := fun t ht => by
      unfold trapKernel; rw [abs_of_pos (lt_trans hr_pos ht.1)]
      have h1 : ¬ t ≤ paramAlpha * paramR := by
        have : paramAlpha * paramR < paramR := by unfold paramAlpha paramR; norm_num
        linarith [ht.1]
      simp [h1, not_le_of_gt ht.1]
    rw [intervalIntegral.integral_of_le hle3, setIntegral_congr_fun measurableSet_Ioc hc3, setIntegral_const, smul_eq_mul, mul_zero]
  rw [i1, i2, i3]; unfold paramR1 paramR2 paramAlpha paramR; norm_num

theorem PeriodizedDensity.trapezoid_corr_ge (P : PeriodizedDensity) :
    jTauLower ≤ ∫ t in periodDom, P.G t * trapKernel t := by
  have hr_lt : paramR < periodL0 - 1 := by have := periodL0_bracket.1; unfold paramR; linarith
  have htau_even : ∀ t, trapKernel (-t) = trapKernel t := fun t => by simp [trapKernel, abs_neg]
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hWtau_int : IntegrableOn (fun t => targetM * doubleWindow t * trapKernel t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono'
      ((measurable_const.mul doubleWindow_meas).mul trapKernel_meas).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (trapKernel_nonneg t)]
        have hmw : |targetM * doubleWindow t| ≤ 2 := by unfold targetM doubleWindow; split_ifs <;> norm_num
        nlinarith [abs_nonneg (targetM * doubleWindow t), trapKernel_le_one t])
  have hHtau_int : IntegrableOn (fun t => P.H t * trapKernel t) periodDom :=
    P.H_int.mono' (P.H_meas.mul trapKernel_meas).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (trapKernel_nonneg t)]
      nlinarith [P.H_nn t, trapKernel_le_one t]
  have hsplit_G : ∫ t in periodDom, P.G t * trapKernel t =
      (∫ t in periodDom, targetM * doubleWindow t * trapKernel t) + (∫ t in periodDom, P.H t * trapKernel t) := by
    rw [← integral_add hWtau_int hHtau_int]
    exact integral_congr_ae (by filter_upwards [P.H_ae_eq] with t ht; rw [ht]; ring)
  have hWtau_eq : ∫ t in periodDom, targetM * doubleWindow t * trapKernel t = 2 * targetM * paramR1 := by
    have heq_on : Set.EqOn (fun t => targetM * doubleWindow t * trapKernel t) (fun t => targetM * trapKernel t) periodDom := by
      intro t _
      by_cases h : |t| ≤ paramR
      · unfold doubleWindow; simp [lt_of_le_of_lt h hr_lt]
      · have h0 : trapKernel t = 0 := by
          unfold trapKernel
          have h1 : ¬ |t| ≤ paramAlpha * paramR := by
            have : paramAlpha * paramR < paramR := by unfold paramAlpha paramR; norm_num
            linarith
          simp [h1, h]
        simp [h0]
    rw [setIntegral_congr_fun periodDom_meas heq_on, integral_const_mul, integral_trapKernel_periodDom]; ring
  have hHrem_int : IntegrableOn (fun t => P.H t * (1 - trapKernel t)) periodDom := by
    rw [show (fun t => P.H t * (1 - trapKernel t)) = fun t => P.H t - P.H t * trapKernel t by ext t; ring]
    exact P.H_int.sub hHtau_int
  have hHrem_eq : ∫ t in periodDom, P.H t * (1 - trapKernel t) = (1 - 2 * targetM) - ∫ t in periodDom, P.H t * trapKernel t := by
    rw [show (fun t => P.H t * (1 - trapKernel t)) = fun t => P.H t - P.H t * trapKernel t by ext t; ring,
      integral_sub P.H_int hHtau_int, P.H_integral]
  have hHrem_ub : ∫ t in periodDom, P.H t * (1 - trapKernel t) ≤ ((56645 : ℝ) / 10) * deficitDelta := by
    let g : ℝ → ℝ := fun t => P.H t * (1 - trapKernel t)
    have hg_even : ∀ t, g (-t) = g t := fun t => by dsimp only [g]; rw [P.H_even t, htau_even t]
    have hsp : periodDom = Set.Ioc (-periodL0 / 2) 0 ∪ Set.Ioc 0 (periodL0 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith [periodL0_pos]) (by linarith [periodL0_pos])).symm
    have h1 : IntegrableOn g (Set.Ioc (-periodL0 / 2) 0) := hHrem_int.mono_set (by rw [hsp]; exact Set.subset_union_left)
    have h2 : IntegrableOn g (Set.Ioc 0 (periodL0 / 2)) := hHrem_int.mono_set (by rw [hsp]; exact Set.subset_union_right)
    have hneg_eq : ∫ t in Set.Ioc (-periodL0 / 2) (0 : ℝ), g t = ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), g t := by
      rw [← intervalIntegral.integral_of_le (by linarith [periodL0_pos]), ← intervalIntegral.integral_of_le (by linarith [periodL0_pos])]
      have hc := intervalIntegral.integral_comp_neg (a := (-periodL0 / 2 : ℝ)) (b := (0 : ℝ)) g
      simp only [neg_zero, hg_even, show -(-periodL0 / 2) = periodL0 / 2 by ring] at hc
      exact hc
    have hcos_int : IntegrableOn (fun t => P.H t * (1 - Real.cos (freqX0 * t))) (Set.Ioc 0 (periodL0 / 2)) :=
      ((P.H_int.mono_set (by rw [hsp]; exact Set.subset_union_right)).const_mul 2).mono'
        (P.H_meas.mul (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable <|
        ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (by linarith [Real.cos_le_one (freqX0 * t)])]
          nlinarith [P.H_nn t, Real.neg_one_le_cos (freqX0 * t)]
    have hhalf_le : ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), g t ≤
        ((56645 : ℝ) / 10) * ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H t * (1 - Real.cos (freqX0 * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on h2 (hcos_int.const_mul _) measurableSet_Ioc fun t ht => ?_
      dsimp only [g]; nlinarith [P.H_nn t, one_sub_trapKernel_le t ht.1.le ht.2]
    change ∫ t in periodDom, g t ≤ _
    rw [hsp, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2, hneg_eq]
    linarith [P.half_deficit]
  linarith [jTau_lower_bound]

theorem PeriodizedDensity.trapezoid_split_bound (P : PeriodizedDensity) {a1 Mout : ℝ}
    (ha1_nn : 0 ≤ a1) (hMout_nn : 0 ≤ Mout)
    (hmax : ∀ u : ℝ, windowMass P paramR1 u ≤ a1)
    (hout : ∀ u ∈ periodDom \ Set.Icc (-paramS) paramS, ∀ y ∈ Set.Icc (-paramR2) paramR2,
      windowMass P paramR1 (u + y) ≤ Mout) :
    let a := ∫ u in Set.Icc (-paramS) paramS, P.F u
    jTauLower ≤ a * a1 + (1 - a) * Mout := by
  intro a
  have hS_sub : Set.Icc (-paramS) paramS ⊆ periodDom := fun u hu => by
    have := periodL0_bracket.1; unfold paramS at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htau_wmeas : Measurable (fun t => trapKernel (wrapDom t)) := trapKernel_meas.comp wrapDom_meas
  have hcorr_eq : ∫ t in periodDom, P.G t * trapKernel t =
      ∫ u in periodDom, P.F u * (∫ v in periodDom, P.F v * trapKernel (wrapDom (v - u))) := by
    have hc : Set.EqOn (fun t => P.G t * trapKernel t) (fun t => P.G t * trapKernel (wrapDom t)) periodDom :=
      fun t ht => by dsimp only; rw [wrapDom_eq_self ht]
    rw [setIntegral_congr_fun periodDom_meas hc]
    exact P.bilinear_corr (fun t => trapKernel (wrapDom t)) htau_wmeas (fun t => by simp only [wrapDom_periodic t])
      ⟨1, fun t => by rw [abs_of_nonneg (trapKernel_nonneg _)]; exact trapKernel_le_one _⟩
  have hj := P.trapezoid_corr_ge
  rw [hcorr_eq] at hj
  let g : ℝ → ℝ := fun u => P.F u * (∫ v in periodDom, P.F v * trapKernel (wrapDom (v - u)))
  have hg_meas : Measurable g :=
    P.F_meas.mul ((P.F_meas.comp measurable_snd).mul
      (htau_wmeas.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right.measurable
  have hg_int : IntegrableOn g periodDom :=
    (P.F_int.const_mul (max a1 Mout)).mono' hg_meas.aestronglyMeasurable <| ae_of_all _ fun u => by
      dsimp only [g]
      have hnn : 0 ≤ ∫ v in periodDom, P.F v * trapKernel (wrapDom (v - u)) :=
        setIntegral_nonneg periodDom_meas fun v _ => mul_nonneg (P.F_nn v) (trapKernel_nonneg _)
      have hle := P.trapezoid_inner_le u a1 ha1_nn (fun y _ => hmax (u + y))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u), abs_of_nonneg hnn]
      nlinarith [P.F_nn u, le_max_left a1 Mout]
  have hsplit_dom : periodDom = Set.Icc (-paramS) paramS ∪ (periodDom \ Set.Icc (-paramS) paramS) :=
    (Set.union_sdiff_cancel hS_sub).symm
  have hdisj : Disjoint (Set.Icc (-paramS) paramS) (periodDom \ Set.Icc (-paramS) paramS) := disjoint_sdiff_self_right
  have hF_in : IntegrableOn P.F (Set.Icc (-paramS) paramS) := P.F_int.mono_set hS_sub
  have hF_out : IntegrableOn P.F (periodDom \ Set.Icc (-paramS) paramS) := P.F_int.mono_set Set.sdiff_subset
  have hF_out_eq : ∫ u in periodDom \ Set.Icc (-paramS) paramS, P.F u = 1 - a := by
    have hu := P.F_one
    conv_lhs at hu => rw [hsplit_dom]
    rw [setIntegral_union hdisj (periodDom_meas.diff measurableSet_Icc) hF_in hF_out] at hu
    dsimp only [a]; linarith
  have hin_le : ∫ u in Set.Icc (-paramS) paramS, g u ≤ a * a1 := by
    calc ∫ u in Set.Icc (-paramS) paramS, g u
        ≤ ∫ u in Set.Icc (-paramS) paramS, a1 * P.F u :=
          setIntegral_mono_on (hg_int.mono_set hS_sub) (hF_in.const_mul a1) measurableSet_Icc fun u _ => by
            dsimp only [g]; nlinarith [P.F_nn u, P.trapezoid_inner_le u a1 ha1_nn (fun y _ => hmax (u + y))]
      _ = a * a1 := by rw [integral_const_mul, mul_comm]
  have hout_le : ∫ u in periodDom \ Set.Icc (-paramS) paramS, g u ≤ (1 - a) * Mout := by
    calc ∫ u in periodDom \ Set.Icc (-paramS) paramS, g u
        ≤ ∫ u in periodDom \ Set.Icc (-paramS) paramS, Mout * P.F u :=
          setIntegral_mono_on (hg_int.mono_set Set.sdiff_subset) (hF_out.const_mul Mout)
            (periodDom_meas.diff measurableSet_Icc) fun u hu => by
              dsimp only [g]; nlinarith [P.F_nn u, P.trapezoid_inner_le u Mout hMout_nn (fun y hy => hout u hu y hy)]
      _ = (1 - a) * Mout := by rw [integral_const_mul, hF_out_eq, mul_comm]
  have htot : ∫ u in periodDom, g u =
      (∫ u in Set.Icc (-paramS) paramS, g u) + (∫ u in periodDom \ Set.Icc (-paramS) paramS, g u) := by
    conv_lhs => rw [hsplit_dom]
    exact setIntegral_union hdisj (periodDom_meas.diff measurableSet_Icc)
      (hg_int.mono_set hS_sub) (hg_int.mono_set Set.sdiff_subset)
  linarith

theorem PeriodizedDensity.core_mass_le_aMax (P : PeriodizedDensity) :
    ∫ u in Set.Icc (-paramS) paramS, P.F u ≤ aMaxUpper := by
  let a : ℝ := ∫ u in Set.Icc (-paramS) paramS, P.F u
  have hS_pos : 0 < paramS := by unfold paramS; norm_num
  have h2S_lt : 2 * paramS < periodL0 - 1 := by have := periodL0_bracket.1; unfold paramS; linarith
  have h2S_half : 2 * paramS < periodL0 / 2 := by have := periodL0_bracket.1; unfold paramS; linarith
  have hS_sub : Set.Icc (-paramS) paramS ⊆ periodDom := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h2S_sub : Set.Icc (-2 * paramS) (2 * paramS) ⊆ periodDom := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha_nn : 0 ≤ a := setIntegral_nonneg measurableSet_Icc fun u _ => P.F_nn u
  let ψ : ℝ → ℝ := fun t => if |wrapDom t| ≤ 2 * paramS then 1 else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp wrapDom_meas) measurable_const) measurable_const measurable_const
  have hψ_per : Function.Periodic ψ periodL0 := fun t => by dsimp only [ψ]; rw [wrapDom_periodic t]
  have hψ_nn : ∀ t, 0 ≤ ψ t := fun t => by dsimp only [ψ]; split_ifs <;> norm_num
  have hψ_le1 : ∀ t, ψ t ≤ 1 := fun t => by dsimp only [ψ]; split_ifs <;> norm_num
  have hcorr := P.bilinear_corr ψ hψ_meas hψ_per ⟨1, fun t => by rw [abs_of_nonneg (hψ_nn t)]; exact hψ_le1 t⟩
  have ha2_le : a ^ 2 ≤ ∫ t in periodDom, P.G t * ψ t := by
    rw [hcorr]
    have hinner : ∀ u ∈ Set.Icc (-paramS) paramS, a ≤ ∫ v in periodDom, P.F v * ψ (v - u) := by
      intro u hu
      have hi : IntegrableOn (fun v => P.F v * ψ (v - u)) periodDom :=
        P.F_int.mono' (P.F_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (hψ_nn _)]
            nlinarith [P.F_nn v, hψ_le1 (v - u)]
      calc a = ∫ v in Set.Icc (-paramS) paramS, P.F v * ψ (v - u) := by
            refine (setIntegral_congr_fun measurableSet_Icc fun v hv => ?_).symm
            have hvu : |v - u| ≤ 2 * paramS := abs_le.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩
            dsimp only [ψ]
            rw [wrapDom_eq_self ⟨by linarith [(abs_le.mp hvu).1], by linarith [(abs_le.mp hvu).2]⟩]
            simp [hvu]
        _ ≤ ∫ v in periodDom, P.F v * ψ (v - u) :=
            setIntegral_mono_set hi (ae_of_all _ fun v => mul_nonneg (P.F_nn v) (hψ_nn _)) (Filter.Eventually.of_forall hS_sub)
    have houter_int : IntegrableOn (fun u => P.F u * ∫ v in periodDom, P.F v * ψ (v - u)) periodDom :=
      P.F_int.mono' (P.F_meas.mul ((P.F_meas.comp measurable_snd).mul
        (hψ_meas.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable <|
        ae_of_all _ fun u => by
          have hnn : 0 ≤ ∫ v in periodDom, P.F v * ψ (v - u) :=
            setIntegral_nonneg periodDom_meas fun v _ => mul_nonneg (P.F_nn v) (hψ_nn (v - u))
          have hle1 : ∫ v in periodDom, P.F v * ψ (v - u) ≤ 1 := by
            calc ∫ v in periodDom, P.F v * ψ (v - u) ≤ ∫ v in periodDom, P.F v :=
                  setIntegral_mono_on (P.F_int.mono' (P.F_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
                    (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (hψ_nn _)]; nlinarith [P.F_nn v, hψ_le1 (v - u)]))
                    P.F_int periodDom_meas fun v _ => by nlinarith [P.F_nn v, hψ_le1 (v - u)]
              _ = 1 := P.F_one
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u), abs_of_nonneg hnn]; nlinarith [P.F_nn u]
    calc a ^ 2 = ∫ u in Set.Icc (-paramS) paramS, a * P.F u := by rw [integral_const_mul, sq]
      _ ≤ ∫ u in Set.Icc (-paramS) paramS, P.F u * ∫ v in periodDom, P.F v * ψ (v - u) :=
          setIntegral_mono_on ((P.F_int.mono_set hS_sub).const_mul a) (houter_int.mono_set hS_sub)
            measurableSet_Icc fun u hu => by nlinarith [P.F_nn u, hinner u hu]
      _ ≤ ∫ u in periodDom, P.F u * ∫ v in periodDom, P.F v * ψ (v - u) :=
          setIntegral_mono_set houter_int
            (ae_of_all _ fun u => mul_nonneg (P.F_nn u) (setIntegral_nonneg periodDom_meas fun v _ => mul_nonneg (P.F_nn v) (hψ_nn _)))
            (Filter.Eventually.of_forall hS_sub)
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hWψ_int : IntegrableOn (fun t => targetM * doubleWindow t * ψ t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono' ((measurable_const.mul doubleWindow_meas).mul hψ_meas).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn t)]
        have hm : |targetM * doubleWindow t| ≤ 2 := by unfold targetM doubleWindow; split_ifs <;> norm_num
        nlinarith [abs_nonneg (targetM * doubleWindow t), hψ_le1 t]
  have hHψ_int : IntegrableOn (fun t => P.H t * ψ t) periodDom :=
    P.H_int.mono' (P.H_meas.mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (hψ_nn t)]; nlinarith [P.H_nn t, hψ_le1 t]
  have hGψ_ub : ∫ t in periodDom, P.G t * ψ t ≤ (1 - 2 * targetM) + 4 * targetM * paramS := by
    have hsp : ∫ t in periodDom, P.G t * ψ t =
        (∫ t in periodDom, targetM * doubleWindow t * ψ t) + (∫ t in periodDom, P.H t * ψ t) := by
      rw [← integral_add hWψ_int hHψ_int]
      exact integral_congr_ae (by filter_upwards [P.H_ae_eq] with t ht; rw [ht]; ring)
    have hW_eq : ∫ t in periodDom, targetM * doubleWindow t * ψ t = 4 * targetM * paramS := by
      have hc : Set.EqOn (fun t => targetM * doubleWindow t * ψ t)
          (Set.indicator (Set.Icc (-2 * paramS) (2 * paramS)) (fun _ => targetM)) periodDom := by
        intro t ht; dsimp only [ψ]; rw [wrapDom_eq_self ht]
        have hiff : |t| ≤ 2 * paramS ↔ t ∈ Set.Icc (-2 * paramS) (2 * paramS) := by
          rw [abs_le, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases h : t ∈ Set.Icc (-2 * paramS) (2 * paramS)
        · simp only [h, Set.indicator_of_mem, hiff.mpr h, ↓reduceIte, mul_one]
          unfold doubleWindow; simp [lt_of_le_of_lt (hiff.mpr h) h2S_lt]
        · simp only [h, Set.indicator_of_notMem, not_false_eq_true, show ¬ |t| ≤ 2 * paramS from fun hc' => h (hiff.mp hc'), ↓reduceIte, mul_zero]
      rw [setIntegral_congr_fun periodDom_meas hc, setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr h2S_sub, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    have hH_le : ∫ t in periodDom, P.H t * ψ t ≤ 1 - 2 * targetM := by
      rw [← P.H_integral]
      exact setIntegral_mono_on hHψ_int P.H_int periodDom_meas fun t _ => by nlinarith [P.H_nn t, hψ_le1 t]
    linarith
  have ha_sqrt : a ≤ Real.sqrt ((1 - 2 * targetM) + 4 * targetM * paramS) := by
    rw [← Real.sqrt_sq ha_nn]; exact Real.sqrt_le_sqrt (le_trans ha2_le hGψ_ub)
  exact le_trans ha_sqrt aMax_upper_bound

theorem one_sub_cos_div_sq_antitone {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hypi : y ≤ Real.pi) :
    (1 - Real.cos y) * x ^ 2 ≤ (1 - Real.cos x) * y ^ 2 := by
  by_cases hx_zero : x = 0
  · subst hx_zero; simp
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hhp : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, t * Real.cos t - Real.sin t ≤ 0 := by
    have hanti : AntitoneOn (fun t : ℝ => t * Real.cos t - Real.sin t) (Set.Icc 0 Real.pi) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
        ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin).continuousOn
        (fun t _ => (((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have hd : HasDerivAt (fun r : ℝ => r * Real.cos r - Real.sin r) (-t * Real.sin t) t :=
            (((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by simp only [id_eq]; ring)
          rw [hd.deriv]; nlinarith [ht.1, Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le])
    intro t ht; simpa using hanti ⟨le_rfl, Real.pi_pos.le⟩ ht ht.1
  have hh : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, t * Real.sin t - 2 * (1 - Real.cos t) ≤ 0 := by
    have hanti : AntitoneOn (fun t : ℝ => t * Real.sin t - 2 * (1 - Real.cos t)) (Set.Icc 0 Real.pi) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
        ((continuous_id.mul Real.continuous_sin).sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))).continuousOn
        (fun t _ => (((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)).sub
          (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 2)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have hd : HasDerivAt (fun r : ℝ => r * Real.sin r - 2 * (1 - Real.cos r)) (t * Real.cos t - Real.sin t) t :=
            (((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)).sub
              (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 2)).congr_deriv (by simp only [id_eq]; ring)
          rw [hd.deriv]; exact hhp t ⟨ht.1.le, ht.2.le⟩)
    intro t ht; simpa using hanti ⟨le_rfl, Real.pi_pos.le⟩ ht ht.1
  have hf_anti : AntitoneOn (fun t : ℝ => (1 - Real.cos t) / t ^ 2) (Set.Icc x y) :=
    antitoneOn_of_deriv_nonpos (convex_Icc x y)
      ((continuous_const.sub Real.continuous_cos).continuousOn.div (continuous_pow 2).continuousOn
        (fun t ht => by have : 0 < t := lt_of_lt_of_le hx_pos ht.1; positivity))
      (fun t ht => (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).div (hasDerivAt_pow 2 t)
        (by have : 0 < t := lt_of_lt_of_le hx_pos (interior_subset ht).1; positivity)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := lt_trans hx_pos ht.1
        have hd : HasDerivAt (fun r : ℝ => (1 - Real.cos r) / r ^ 2) ((t * Real.sin t - 2 * (1 - Real.cos t)) / t ^ 3) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).div (hasDerivAt_pow 2 t)
            (by positivity)).congr_deriv (by simp only [Pi.sub_apply]; field_simp [ht_pos.ne']; ring)
        rw [hd.deriv]
        exact div_nonpos_of_nonpos_of_nonneg (hh t ⟨ht_pos.le, le_trans ht.2.le hypi⟩) (by positivity))
  have hle := hf_anti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  rwa [div_le_div_iff₀ (by positivity) (by positivity)] at hle

private theorem variance_eq_double_integral (P : PeriodizedDensity) {E : Set ℝ} {cE R : ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ periodDom) (hE_diam : ∀ u ∈ E, |u - cE| ≤ R)
    (hR_nn : 0 ≤ R) (hm_pos : 0 < ∫ u in E, P.F u) :
    let mE := ∫ u in E, P.F u
    let μE := (∫ u in E, u * P.F u) / mE
    2 * mE * (∫ u in E, (u - μE) ^ 2 * P.F u) =
      ∫ u in E, P.F u * (∫ v in E, P.F v * (v - u) ^ 2) := by
  intro mE μE
  have hFE_int : IntegrableOn P.F E := P.F_int.mono_set hE_sub
  let CE : ℝ := |cE| + R
  have hCE0 : 0 ≤ CE := by dsimp only [CE]; linarith [abs_nonneg cE]
  have hCE : ∀ u ∈ E, |u| ≤ CE := fun u hu => by
    have h2 := abs_add_le (u - cE) cE; rw [sub_add_cancel] at h2; dsimp only [CE]; linarith [hE_diam u hu]
  have huF_int : IntegrableOn (fun u => u * P.F u) E :=
    (hFE_int.const_mul CE).mono' (measurable_id.mul P.F_meas).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hE_meas] with u hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u)]; nlinarith [P.F_nn u, hCE u hu])
  have hu2F_int : IntegrableOn (fun u => u ^ 2 * P.F u) E :=
    (hFE_int.const_mul (CE ^ 2)).mono' ((measurable_id.pow_const 2).mul P.F_meas).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hE_meas] with u hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg (P.F_nn u)]
          have hsq : u ^ 2 ≤ CE ^ 2 := by rw [← sq_abs u]; exact sq_le_sq' (by linarith [abs_nonneg u, hCE0]) (hCE u hu)
          nlinarith [P.F_nn u])
  have hμ_mul : ∫ u in E, u * P.F u = mE * μE := by dsimp only [μE]; rw [mul_div_cancel₀ _ hm_pos.ne']
  have hsub1 : ∫ u in E, (u - μE) ^ 2 * P.F u = (∫ u in E, u ^ 2 * P.F u) - mE * μE ^ 2 := by
    have h12 : IntegrableOn (fun u => u ^ 2 * P.F u - (2 * μE) * (u * P.F u)) E := hu2F_int.sub (huF_int.const_mul (2 * μE))
    rw [show (fun u => (u - μE) ^ 2 * P.F u) = fun u => (u ^ 2 * P.F u - (2 * μE) * (u * P.F u)) + μE ^ 2 * P.F u by ext u; ring,
      integral_add h12 (hFE_int.const_mul _),
      integral_sub hu2F_int (huF_int.const_mul _), integral_const_mul, integral_const_mul, hμ_mul]
    change _ = (∫ u in E, u ^ 2 * P.F u) - mE * μE ^ 2; ring
  have hinner : ∀ u, ∫ v in E, P.F v * (v - u) ^ 2 = (∫ v in E, v ^ 2 * P.F v) - 2 * u * (mE * μE) + u ^ 2 * mE := fun u => by
    have h12 : IntegrableOn (fun v => v ^ 2 * P.F v - (2 * u) * (v * P.F v)) E := hu2F_int.sub (huF_int.const_mul (2 * u))
    rw [show (fun v => P.F v * (v - u) ^ 2) = fun v => (v ^ 2 * P.F v - (2 * u) * (v * P.F v)) + u ^ 2 * P.F v by ext v; ring,
      integral_add h12 (hFE_int.const_mul _),
      integral_sub hu2F_int (huF_int.const_mul _), integral_const_mul, integral_const_mul, hμ_mul]
  simp_rw [hinner]
  let S2 := ∫ v in E, v ^ 2 * P.F v
  have h12' : IntegrableOn (fun u => S2 * P.F u - (2 * mE * μE) * (u * P.F u)) E :=
    (hFE_int.const_mul S2).sub (huF_int.const_mul (2 * mE * μE))
  rw [show (fun u => P.F u * (S2 - 2 * u * (mE * μE) + u ^ 2 * mE)) =
      fun u => (S2 * P.F u - (2 * mE * μE) * (u * P.F u)) + mE * (u ^ 2 * P.F u) by ext u; ring,
    integral_add h12' (hu2F_int.const_mul mE),
    integral_sub (hFE_int.const_mul S2) (huF_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hμ_mul, hsub1]
  dsimp only [S2, mE]; ring

theorem PeriodizedDensity.local_variance_bound (P : PeriodizedDensity) {E : Set ℝ} {cE R : ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ periodDom) (hE_diam : ∀ u ∈ E, |u - cE| ≤ R)
    (hR_pos : 0 < R) (h2R_lt : 2 * R < periodL0 - 1) (h2xR_pi : 2 * freqX0 * R ≤ Real.pi)
    (hm_pos : 0 < ∫ u in E, P.F u) :
    let mE := ∫ u in E, P.F u
    let μE := (∫ u in E, u * P.F u) / mE
    2 * mE * (∫ u in E, (u - μE) ^ 2 * P.F u) ≤
      (16 : ℝ) / 3 * targetM * R ^ 3 + ((2 * R) ^ 2 / (1 - Real.cos (2 * freqX0 * R))) * deficitDelta := by
  intro mE μE
  have hx0_pos : 0 < freqX0 := by unfold freqX0; norm_num
  have h2R_half : 2 * R < periodL0 / 2 := by linarith [periodL0_lt_two]
  have h2R_sub : Set.Icc (-2 * R) (2 * R) ⊆ periodDom := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hFE_int : IntegrableOn P.F E := P.F_int.mono_set hE_sub
  rw [variance_eq_double_integral P hE_meas hE_sub hE_diam hR_pos.le hm_pos]
  let ψ : ℝ → ℝ := fun t => if |wrapDom t| ≤ 2 * R then (wrapDom t) ^ 2 else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp wrapDom_meas) measurable_const)
      (wrapDom_meas.pow_const 2) measurable_const
  have hψ_per : Function.Periodic ψ periodL0 := fun t => by dsimp only [ψ]; rw [wrapDom_periodic t]
  have hψ_nn : ∀ t, 0 ≤ ψ t := fun t => by dsimp only [ψ]; split_ifs <;> positivity
  have hψ_le : ∀ t, ψ t ≤ (2 * R) ^ 2 := fun t => by
    dsimp only [ψ]; split_ifs with h
    · rw [← sq_abs (wrapDom t)]; exact sq_le_sq' (by linarith [abs_nonneg (wrapDom t)]) h
    · positivity
  have hcorr := P.bilinear_corr ψ hψ_meas hψ_per ⟨(2 * R) ^ 2, fun t => by rw [abs_of_nonneg (hψ_nn t)]; exact hψ_le t⟩
  have hle_corr : ∫ u in E, P.F u * (∫ v in E, P.F v * (v - u) ^ 2) ≤ ∫ t in periodDom, P.G t * ψ t := by
    rw [hcorr]
    have hinner_le : ∀ u ∈ E, ∫ v in E, P.F v * (v - u) ^ 2 ≤ ∫ v in periodDom, P.F v * ψ (v - u) := by
      intro u hu
      have hi_dom : IntegrableOn (fun v => P.F v * ψ (v - u)) periodDom :=
        (P.F_int.const_mul ((2 * R) ^ 2)).mono' (P.F_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (hψ_nn _)]; nlinarith [P.F_nn v, hψ_le (v - u)]
      have hcongr : Set.EqOn (fun v => P.F v * (v - u) ^ 2) (fun v => P.F v * ψ (v - u)) E := fun v hv => by
        have hvu : |v - u| ≤ 2 * R := by
          have h3 := abs_sub (v - cE) (u - cE); rw [show (v - cE) - (u - cE) = v - u by ring] at h3
          linarith [hE_diam v hv, hE_diam u hu]
        have hmem : v - u ∈ periodDom := ⟨by linarith [(abs_le.mp hvu).1], by linarith [(abs_le.mp hvu).2]⟩
        dsimp only [ψ]; rw [wrapDom_eq_self hmem]; simp [hvu]
      rw [setIntegral_congr_fun hE_meas hcongr]
      exact setIntegral_mono_set hi_dom (ae_of_all _ fun v => mul_nonneg (P.F_nn v) (hψ_nn _)) (Filter.Eventually.of_forall hE_sub)
    have houter_int : IntegrableOn (fun u => P.F u * ∫ v in periodDom, P.F v * ψ (v - u)) periodDom :=
      (P.F_int.const_mul ((2 * R) ^ 2)).mono'
        (P.F_meas.mul ((P.F_meas.comp measurable_snd).mul
          (hψ_meas.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable <|
        ae_of_all _ fun u => by
          have hnn : 0 ≤ ∫ v in periodDom, P.F v * ψ (v - u) :=
            setIntegral_nonneg periodDom_meas fun v _ => mul_nonneg (P.F_nn v) (hψ_nn (v - u))
          have hbd : ∫ v in periodDom, P.F v * ψ (v - u) ≤ (2 * R) ^ 2 := by
            calc ∫ v in periodDom, P.F v * ψ (v - u) ≤ ∫ v in periodDom, (2 * R) ^ 2 * P.F v :=
                  setIntegral_mono_on ((P.F_int.const_mul ((2 * R) ^ 2)).mono'
                    (P.F_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
                    (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (hψ_nn _)]; nlinarith [P.F_nn v, hψ_le (v - u)]))
                    (P.F_int.const_mul _) periodDom_meas fun v _ => by nlinarith [P.F_nn v, hψ_le (v - u)]
              _ = (2 * R) ^ 2 := by rw [integral_const_mul, P.F_one, mul_one]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u), abs_of_nonneg hnn]; nlinarith [P.F_nn u]
    have hlhs_int : IntegrableOn (fun u => P.F u * ∫ v in E, P.F v * (v - u) ^ 2) E :=
      (hFE_int.const_mul ((2 * R) ^ 2 * mE)).mono'
        (P.F_meas.mul ((P.F_meas.comp measurable_snd).mul
          ((measurable_snd.sub measurable_fst).pow_const 2)).stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable <|
        by filter_upwards [ae_restrict_mem hE_meas] with u hu
           have hnn : 0 ≤ ∫ v in E, P.F v * (v - u) ^ 2 :=
             setIntegral_nonneg hE_meas fun v _ => mul_nonneg (P.F_nn v) (sq_nonneg (v - u))
           have hbd : ∫ v in E, P.F v * (v - u) ^ 2 ≤ (2 * R) ^ 2 * mE := by
             have hsq_ev : ∀ v ∈ E, (v - u) ^ 2 ≤ (2 * R) ^ 2 := fun v hv => by
               have hvu : |v - u| ≤ 2 * R := by
                 have := abs_sub (v - cE) (u - cE); rw [show (v - cE) - (u - cE) = v - u by ring] at this
                 linarith [hE_diam v hv, hE_diam u hu]
               rw [← sq_abs (v - u)]; exact sq_le_sq' (by linarith [abs_nonneg (v - u)]) hvu
             calc ∫ v in E, P.F v * (v - u) ^ 2 ≤ ∫ v in E, (2 * R) ^ 2 * P.F v :=
                   setIntegral_mono_on ((hFE_int.const_mul ((2 * R) ^ 2)).mono'
                     (P.F_meas.mul ((measurable_id.sub measurable_const).pow_const 2)).aestronglyMeasurable
                     (by filter_upwards [ae_restrict_mem hE_meas] with v hv
                         rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (sq_nonneg _)]
                         nlinarith [P.F_nn v, hsq_ev v hv]))
                     (hFE_int.const_mul _) hE_meas fun v hv => by nlinarith [P.F_nn v, hsq_ev v hv]
               _ = (2 * R) ^ 2 * mE := integral_const_mul _ _
           rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u), abs_of_nonneg hnn]; nlinarith [P.F_nn u]
    calc ∫ u in E, P.F u * ∫ v in E, P.F v * (v - u) ^ 2
        ≤ ∫ u in E, P.F u * ∫ v in periodDom, P.F v * ψ (v - u) :=
          setIntegral_mono_on hlhs_int (houter_int.mono_set hE_sub) hE_meas fun u hu => mul_le_mul_of_nonneg_left (hinner_le u hu) (P.F_nn u)
      _ ≤ ∫ u in periodDom, P.F u * ∫ v in periodDom, P.F v * ψ (v - u) :=
          setIntegral_mono_set houter_int
            (ae_of_all _ fun u => mul_nonneg (P.F_nn u) (setIntegral_nonneg periodDom_meas fun v _ => mul_nonneg (P.F_nn v) (hψ_nn _)))
            (Filter.Eventually.of_forall hE_sub)
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hWψ_int : IntegrableOn (fun t => targetM * doubleWindow t * ψ t) periodDom :=
    (integrableOn_const (C := 2 * (2 * R) ^ 2) hdom_fin).mono' ((measurable_const.mul doubleWindow_meas).mul hψ_meas).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn t)]
        have hm : |targetM * doubleWindow t| ≤ 2 := by unfold targetM doubleWindow; split_ifs <;> norm_num
        nlinarith [abs_nonneg (targetM * doubleWindow t), hψ_le t]
  have hHψ_int : IntegrableOn (fun t => P.H t * ψ t) periodDom :=
    (P.H_int.const_mul ((2 * R) ^ 2)).mono' (P.H_meas.mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (hψ_nn t)]; nlinarith [P.H_nn t, hψ_le t]
  have hsp : ∫ t in periodDom, P.G t * ψ t =
      (∫ t in periodDom, targetM * doubleWindow t * ψ t) + (∫ t in periodDom, P.H t * ψ t) := by
    rw [← integral_add hWψ_int hHψ_int]
    exact integral_congr_ae (by filter_upwards [P.H_ae_eq] with t ht; rw [ht]; ring)
  have hW_val : ∫ t in periodDom, targetM * doubleWindow t * ψ t = (16 : ℝ) / 3 * targetM * R ^ 3 := by
    have hc : Set.EqOn (fun t => targetM * doubleWindow t * ψ t)
        (Set.indicator (Set.Icc (-2 * R) (2 * R)) (fun t => targetM * t ^ 2)) periodDom := by
      intro t ht; dsimp only [ψ]; rw [wrapDom_eq_self ht]
      have hiff : |t| ≤ 2 * R ↔ t ∈ Set.Icc (-2 * R) (2 * R) := by
        rw [abs_le, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases h : t ∈ Set.Icc (-2 * R) (2 * R)
      · simp only [h, Set.indicator_of_mem, hiff.mpr h, ↓reduceIte]; unfold doubleWindow; simp [lt_of_le_of_lt (hiff.mpr h) h2R_lt]
      · simp only [h, Set.indicator_of_notMem, not_false_eq_true, show ¬ |t| ≤ 2 * R from fun hc' => h (hiff.mp hc'), ↓reduceIte, mul_zero]
    rw [setIntegral_congr_fun periodDom_meas hc, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr h2R_sub, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R), intervalIntegral.integral_const_mul]
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 3 / 3) (f' := fun t : ℝ => t ^ 2)
      (fun t _ => ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))
      ((continuous_pow 2).intervalIntegrable (-2 * R) (2 * R))
    rw [hd]; ring
  have hden_pos : 0 < 1 - Real.cos (2 * freqX0 * R) := by
    have := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      (⟨by positivity, h2xR_pi⟩ : 2 * freqX0 * R ∈ Set.Icc 0 Real.pi) (by positivity)
    simpa using this
  have hH_le : ∫ t in periodDom, P.H t * ψ t ≤ ((2 * R) ^ 2 / (1 - Real.cos (2 * freqX0 * R))) * deficitDelta := by
    have hHcos_int : IntegrableOn (fun t => P.H t * (1 - Real.cos (freqX0 * t))) periodDom :=
      (P.H_int.const_mul 2).mono'
        (P.H_meas.mul (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable <|
        ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (by linarith [Real.cos_le_one (freqX0 * t)])]
          nlinarith [P.H_nn t, Real.neg_one_le_cos (freqX0 * t)]
    have hpt : ∀ t ∈ periodDom, P.H t * ψ t ≤ ((2 * R) ^ 2 / (1 - Real.cos (2 * freqX0 * R))) * (P.H t * (1 - Real.cos (freqX0 * t))) := by
      intro t ht; dsimp only [ψ]; rw [wrapDom_eq_self ht]
      split_ifs with hle
      · have hanti := one_sub_cos_div_sq_antitone (x := freqX0 * |t|) (y := 2 * freqX0 * R) (by positivity) (by nlinarith) h2xR_pi
        have hcos_abs : Real.cos (freqX0 * |t|) = Real.cos (freqX0 * t) := by
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]
          · rw [abs_of_neg ht0, mul_neg, Real.cos_neg]
        rw [hcos_abs, show (freqX0 * |t|) ^ 2 = freqX0 ^ 2 * t ^ 2 by rw [mul_pow, sq_abs],
          show (2 * freqX0 * R) ^ 2 = freqX0 ^ 2 * (2 * R) ^ 2 by ring] at hanti
        have hcancel : (1 - Real.cos (2 * freqX0 * R)) * t ^ 2 ≤ (1 - Real.cos (freqX0 * t)) * (2 * R) ^ 2 := by
          nlinarith [sq_pos_of_pos hx0_pos]
        have hdiv : t ^ 2 ≤ ((2 * R) ^ 2 / (1 - Real.cos (2 * freqX0 * R))) * (1 - Real.cos (freqX0 * t)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
        nlinarith [P.H_nn t]
      · rw [mul_zero]; exact mul_nonneg (by positivity) (mul_nonneg (P.H_nn t) (by linarith [Real.cos_le_one (freqX0 * t)]))
    have hdef : ∫ t in periodDom, P.H t * (1 - Real.cos (freqX0 * t)) ≤ deficitDelta := by
      nlinarith [P.fourier_deficit, sq_nonneg (∫ u in periodDom, P.F u * Real.cos (freqX0 * u)),
        sq_nonneg (∫ u in periodDom, P.F u * Real.sin (freqX0 * u))]
    calc ∫ t in periodDom, P.H t * ψ t
        ≤ ∫ t in periodDom, ((2 * R) ^ 2 / (1 - Real.cos (2 * freqX0 * R))) * (P.H t * (1 - Real.cos (freqX0 * t))) :=
          setIntegral_mono_on hHψ_int (hHcos_int.const_mul _) periodDom_meas hpt
      _ = ((2 * R) ^ 2 / (1 - Real.cos (2 * freqX0 * R))) * ∫ t in periodDom, P.H t * (1 - Real.cos (freqX0 * t)) := integral_const_mul _ _
      _ ≤ ((2 * R) ^ 2 / (1 - Real.cos (2 * freqX0 * R))) * deficitDelta := mul_le_mul_of_nonneg_left hdef (by positivity)
  linarith

end AutocorrelationC1c
