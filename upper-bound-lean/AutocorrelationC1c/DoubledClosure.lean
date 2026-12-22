module

public import AutocorrelationC1c.DoubledMaster

@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory


theorem T1_zero_eq_integral (P : DoubledDensity) (r : ℝ) :
    T1 P r 0 = ∫ u in periodDom, P.F1 u * tauPer r u := by
  unfold T1; simp only [sub_zero]

theorem max_pmin_cap_le {a0 pmin cap K : ℝ} (hcap_nn : 0 ≤ cap) (hcap_le : cap ≤ a0)
    (hpmin : pmin ≤ K) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    max (a0 * pmin) cap ≤ a0 * K + cap * (1 - K) := by
  refine max_le ?_ ?_
  · have h1 : a0 * pmin ≤ a0 * K := mul_le_mul_of_nonneg_left hpmin (le_trans hcap_nn hcap_le)
    have h2 : 0 ≤ cap * (1 - K) := mul_nonneg hcap_nn (by linarith)
    linarith
  · nlinarith

theorem kernel_deficit_pointwise {p : List ℝ} {r s_cut lam_c u : ℝ}
    (hr : 0 < r) (hrs : r ≤ s_cut) (hBs : paramB * s_cut ^ 2 < 1)
    (hlam_r : paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ lam_c)
    (hlam_s : paramB * s_cut ^ 2 / (1 - paramB * s_cut ^ 2) ≤ lam_c)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hu : u ∈ periodDom) :
    0 ≤ trigKernel p u - tauPer r u ∧
    (|u| ≤ s_cut → 1 - trigKernel p u ≤ lam_c * (trigKernel p u - tauPer r u)) := by
  have hBr : paramB * r ^ 2 < 1 := by
    have : r ^ 2 ≤ s_cut ^ 2 := sq_le_sq' (by linarith) hrs
    nlinarith [paramB_pos]
  rw [tauPer_eq_on_dom r hu]
  by_cases hur : |u| ≤ r
  · rw [tauR_eq_of_abs_le hr hur]
    have hq := hp_quad u
    have hu2 : u ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg u]) hur
    have hdiff : (1 - paramB * r ^ 2) * (u ^ 2 / r ^ 2) ≤ trigKernel p u - (1 - u ^ 2 / r ^ 2) := by
      have : paramB * u ^ 2 = (paramB * r ^ 2) * (u ^ 2 / r ^ 2) := by field_simp [hr.ne']
      linarith
    have hnn : 0 ≤ trigKernel p u - (1 - u ^ 2 / r ^ 2) :=
      le_trans (mul_nonneg (by linarith) (div_nonneg (sq_nonneg u) (sq_nonneg r))) hdiff
    refine ⟨hnn, fun _ => ?_⟩
    have h1 : 1 - trigKernel p u ≤ (paramB * r ^ 2 / (1 - paramB * r ^ 2)) * (trigKernel p u - (1 - u ^ 2 / r ^ 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - paramB * r ^ 2)]
      have hmul : (1 - trigKernel p u) * (1 - paramB * r ^ 2) ≤ (paramB * u ^ 2) * (1 - paramB * r ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have heq : (paramB * u ^ 2) * (1 - paramB * r ^ 2) = (paramB * r ^ 2) * ((1 - paramB * r ^ 2) * (u ^ 2 / r ^ 2)) := by
        field_simp [hr.ne']
      have h2 := mul_le_mul_of_nonneg_left hdiff (mul_nonneg paramB_pos.le (sq_nonneg r))
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hlam_r hnn)
  · push Not at hur
    rw [tauR_eq_zero_of_abs_ge hr hur.le, sub_zero]
    refine ⟨hp_nn u, fun hus => ?_⟩
    have hu2 : u ^ 2 ≤ s_cut ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg u]) hus
    have hK_lo : 1 - paramB * s_cut ^ 2 ≤ trigKernel p u := by nlinarith [hp_quad u, paramB_pos]
    have h1mK : 1 - trigKernel p u ≤ paramB * s_cut ^ 2 := by nlinarith [hp_quad u, paramB_pos]
    have h1 : 1 - trigKernel p u ≤ (paramB * s_cut ^ 2 / (1 - paramB * s_cut ^ 2)) * trigKernel p u := by
      have hpos : 0 < 1 - paramB * s_cut ^ 2 := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      have ha : (1 - trigKernel p u) * (1 - paramB * s_cut ^ 2) ≤ (paramB * s_cut ^ 2) * (1 - paramB * s_cut ^ 2) :=
        mul_le_mul_of_nonneg_right h1mK hpos.le
      have hb : (paramB * s_cut ^ 2) * (1 - paramB * s_cut ^ 2) ≤ (paramB * s_cut ^ 2) * trigKernel p u :=
        mul_le_mul_of_nonneg_left hK_lo (mul_nonneg paramB_pos.le (sq_nonneg s_cut))
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hlam_s (hp_nn u))

theorem core_ub_coarse (P : DoubledDensity) {p : List ℝ} {r s_cut cap lam_c : ℝ}
    (hr : 0 < r) (hrL : r < periodL0 / 2) (hrs : r ≤ s_cut) (hBs : paramB * s_cut ^ 2 < 1)
    (hlam_r : paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ lam_c)
    (hlam_s : paramB * s_cut ^ 2 / (1 - paramB * s_cut ^ 2) ≤ lam_c)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_le1 : ∀ t, trigKernel p t ≤ 1)
    (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hcap_nn : 0 ≤ cap) (hcap_le : cap ≤ T1 P r 0)
    (hmax : ∀ u, T1 P r u ≤ T1 P r 0)
    (hout : ∀ u ∈ periodDom, s_cut < |u| → T1 P r u ≤ T1 P r 0 * trigKernel p u + cap * (1 - trigKernel p u)) :
    let M0 := ∫ v in periodDom, P.F1 v * trigKernel p v
    let a0 := T1 P r 0
    ∫ u in periodDom, P.F1 u * T1 P r u ≤
      M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap := by
  intro M0 a0
  have ha0_nn : 0 ≤ a0 := T1_nonneg P r 0
  have hlam_nn : 0 ≤ lam_c := le_trans (div_nonneg (mul_nonneg paramB_pos.le (sq_nonneg r)) (by
    have : r ^ 2 ≤ s_cut ^ 2 := sq_le_sq' (by linarith) hrs; nlinarith [paramB_pos])) hlam_r
  have hK_int : IntegrableOn (fun u => P.F1 u * trigKernel p u) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul (trigKernel_meas p)).aestronglyMeasurable <| ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg (hp_nn u)]
      exact mul_le_of_le_one_right (P.F1_nn u) (hp_le1 u)
  have htau_int : IntegrableOn (fun u => P.F1 u * tauPer r u) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul (tauPer_meas r)).aestronglyMeasurable <| ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg (tauPer_nonneg r u)]
      exact mul_le_of_le_one_right (P.F1_nn u) (tauPer_le_one hr u)
  have hT_int : IntegrableOn (fun u => P.F1 u * T1 P r u) periodDom :=
    (P.F1_int.const_mul a0).mono' (P.F1_meas.mul (T1_continuous P hr hrL).measurable).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg (T1_nonneg P r u)]
        nlinarith [P.F1_nn u, hmax u]
  have hRHS_int : IntegrableOn (fun u => (a0 - cap) * (P.F1 u * trigKernel p u) + cap * P.F1 u +
      ((a0 - cap) * lam_c) * (P.F1 u * trigKernel p u - P.F1 u * tauPer r u)) periodDom :=
    ((hK_int.const_mul _).add (P.F1_int.const_mul _)).add ((hK_int.sub htau_int).const_mul _)
  have hmono : ∫ u in periodDom, P.F1 u * T1 P r u ≤
      ∫ u in periodDom, ((a0 - cap) * (P.F1 u * trigKernel p u) + cap * P.F1 u +
        ((a0 - cap) * lam_c) * (P.F1 u * trigKernel p u - P.F1 u * tauPer r u)) := by
    refine setIntegral_mono_on hT_int hRHS_int periodDom_meas fun u hu => ?_
    have hkd := kernel_deficit_pointwise hr hrs hBs hlam_r hlam_s hp_nn hp_quad hu
    have hbase : T1 P r u ≤ a0 * trigKernel p u + cap * (1 - trigKernel p u) +
        (a0 - cap) * lam_c * (trigKernel p u - tauPer r u) := by
      by_cases hus : |u| ≤ s_cut
      · have h1 := hkd.2 hus
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a0 - cap by linarith)
        have h3 := hmax u
        linarith
      · push Not at hus
        have h1 := hout u hu hus
        have h2 : 0 ≤ (a0 - cap) * lam_c * (trigKernel p u - tauPer r u) :=
          mul_nonneg (mul_nonneg (by linarith) hlam_nn) hkd.1
        linarith
    have hmul := mul_le_mul_of_nonneg_left hbase (P.F1_nn u)
    linarith
  have hRHS_eval : ∫ u in periodDom, ((a0 - cap) * (P.F1 u * trigKernel p u) + cap * P.F1 u +
      ((a0 - cap) * lam_c) * (P.F1 u * trigKernel p u - P.F1 u * tauPer r u)) =
      a0 * M0 + cap * (1 - M0) + (a0 - cap) * lam_c * (M0 - a0) := by
    have h12 : IntegrableOn (fun u => (a0 - cap) * (P.F1 u * trigKernel p u) + cap * P.F1 u) periodDom :=
      (hK_int.const_mul _).add (P.F1_int.const_mul _)
    have h3 : IntegrableOn (fun u => ((a0 - cap) * lam_c) * (P.F1 u * trigKernel p u - P.F1 u * tauPer r u)) periodDom :=
      (hK_int.sub htau_int).const_mul _
    rw [integral_add h12 h3,
      integral_add (hK_int.const_mul _) (P.F1_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub hK_int htau_int, P.F1_one, ← T1_zero_eq_integral P r]
    dsimp only [M0, a0]; ring
  have hM0_ge : a0 ≤ M0 := by
    have : 0 ≤ M0 - a0 := by
      rw [show M0 - a0 = ∫ u in periodDom, (P.F1 u * trigKernel p u - P.F1 u * tauPer r u) by
        rw [integral_sub hK_int htau_int, ← T1_zero_eq_integral P r]]
      refine setIntegral_nonneg periodDom_meas fun u hu => ?_
      have := (kernel_deficit_pointwise hr hrs hBs hlam_r hlam_s hp_nn hp_quad hu).1
      nlinarith [P.F1_nn u]
    linarith
  have hfinal : a0 * M0 + cap * (1 - M0) + (a0 - cap) * lam_c * (M0 - a0) ≤
      M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap := by
    have : (M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap) -
        (a0 * M0 + cap * (1 - M0) + (a0 - cap) * lam_c * (M0 - a0)) =
        (M0 - a0 + cap) * lam_c * (M0 - a0) := by ring
    have hnn : 0 ≤ (M0 - a0 + cap) * lam_c * (M0 - a0) :=
      mul_nonneg (mul_nonneg (by linarith) hlam_nn) (by linarith)
    linarith
  linarith

theorem core_ub_dbl (P : DoubledDensity) {p : List ℝ} {r z0 cap lam_c : ℝ}
    (hr : 0 < r) (hrL : r < periodL0 / 2) (hBr : paramB * r ^ 2 < 1)
    (hlam_r : paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ lam_c)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_le1 : ∀ t, trigKernel p t ≤ 1)
    (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hcap_nn : 0 ≤ cap) (hcap_le : cap ≤ T1 P r 0)
    (hmax : ∀ u, T1 P r u ≤ T1 P r 0)
    (hmid : ∀ u ∈ periodDom, r < |u| → |u| < z0 →
      T1 P r u ≤ T1 P r 0 * trigKernel p u + cap * (1 - trigKernel p u))
    (hlift : ∀ u ∈ periodDom, z0 ≤ |u| → T2 P r u ≤ cap ∧ T2 P r (u + periodL0) ≤ cap) :
    let M0 := ∫ v in periodDom, P.F1 v * trigKernel p v
    let a0 := T1 P r 0
    ∫ u in periodDom, P.F1 u * T1 P r u ≤
      M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap +
      ∫ u in {u ∈ periodDom | z0 ≤ |u|}, (P.F2 u * T2 P r (u + periodL0) + P.F2 (u + periodL0) * T2 P r u) := by
  intro M0 a0
  have ha0_nn : 0 ≤ a0 := T1_nonneg P r 0
  have hlam_nn : 0 ≤ lam_c := le_trans (div_nonneg (mul_nonneg paramB_pos.le (sq_nonneg r)) (by linarith)) hlam_r
  let A := {u ∈ periodDom | z0 ≤ |u|}
  have hA_m : MeasurableSet A := periodDom_meas.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hA_sub : A ⊆ periodDom := fun _ hu => hu.1
  have hK_int : IntegrableOn (fun u => P.F1 u * trigKernel p u) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul (trigKernel_meas p)).aestronglyMeasurable <| ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg (hp_nn u)]
      exact mul_le_of_le_one_right (P.F1_nn u) (hp_le1 u)
  have htau_int : IntegrableOn (fun u => P.F1 u * tauPer r u) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul (tauPer_meas r)).aestronglyMeasurable <| ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg (tauPer_nonneg r u)]
      exact mul_le_of_le_one_right (P.F1_nn u) (tauPer_le_one hr u)
  have hT_int : IntegrableOn (fun u => P.F1 u * T1 P r u) periodDom :=
    (P.F1_int.const_mul a0).mono' (P.F1_meas.mul (T1_continuous P hr hrL).measurable).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg (T1_nonneg P r u)]
        nlinarith [P.F1_nn u, hmax u]
  have hT2_m : Measurable (T2 P r) := by
    have hm : Measurable (Function.uncurry fun x y : ℝ => P.F2 y * tau2Per r (y - x)) :=
      (P.F2_meas.comp measurable_snd).mul ((tau2Per_meas r).comp (measurable_snd.sub measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hT2_le1 : ∀ u, T2 P r u ≤ 1 := fun u => le_trans
    (setIntegral_mono_on (P.F2_int.mono' (P.F2_meas.mul ((tau2Per_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tau2Per_nonneg r _)]; nlinarith [P.F2_nn v, tau2Per_le_one hr (v - u)])
      P.F2_int period2Dom_meas fun v _ => mul_le_of_le_one_right (P.F2_nn v) (tau2Per_le_one hr _)) P.F2_one.le
  let cross : ℝ → ℝ := fun u => P.F2 u * T2 P r (u + periodL0) + P.F2 (u + periodL0) * T2 P r u
  have hcross_int : IntegrableOn cross periodDom := by
    have h1 : IntegrableOn (fun u => P.F2 u * T2 P r (u + periodL0)) periodDom :=
      (P.F2_int.mono_set fun u hu => ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩).mono'
        (P.F2_meas.mul (hT2_m.comp (measurable_id.add measurable_const))).aestronglyMeasurable <| ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u), abs_of_nonneg (T2_nonneg P r _)]
          nlinarith [P.F2_nn u, hT2_le1 (u + periodL0)]
    have h2 : IntegrableOn (fun u => P.F2 (u + periodL0) * T2 P r u) periodDom :=
      (setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.mono'
        ((P.F2_meas.comp (measurable_id.add measurable_const)).mul hT2_m).aestronglyMeasurable <| ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (T2_nonneg P r u)]
          nlinarith [P.F2_nn (u + periodL0), hT2_le1 u]
    exact h1.add h2
  let rhsBase : ℝ → ℝ := fun u => (a0 - cap) * (P.F1 u * trigKernel p u) + cap * P.F1 u +
    ((a0 - cap) * lam_c) * (P.F1 u * trigKernel p u - P.F1 u * tauPer r u)
  have hrhsB_int : IntegrableOn rhsBase periodDom :=
    ((hK_int.const_mul _).add (P.F1_int.const_mul _)).add ((hK_int.sub htau_int).const_mul _)
  have hind_int : IntegrableOn (A.indicator cross) periodDom := hcross_int.indicator hA_m
  have hind_eq : ∫ u in periodDom, A.indicator cross u = ∫ u in A, cross u := by
    rw [setIntegral_indicator hA_m, Set.inter_eq_right.mpr hA_sub]
  have hmono : ∫ u in periodDom, P.F1 u * T1 P r u ≤
      ∫ u in periodDom, (rhsBase u + A.indicator cross u) := by
    refine setIntegral_mono_on hT_int (hrhsB_int.add (hcross_int.indicator hA_m)) periodDom_meas fun u hu => ?_
    have hkd := kernel_deficit_pointwise hr le_rfl hBr hlam_r hlam_r hp_nn hp_quad hu
    have hdef_nn : 0 ≤ (a0 - cap) * lam_c * (trigKernel p u - tauPer r u) :=
      mul_nonneg (mul_nonneg (by linarith) hlam_nn) hkd.1
    by_cases hz : z0 ≤ |u|
    · have huA : u ∈ A := ⟨hu, hz⟩
      rw [Set.indicator_of_mem huA]
      have hT12 := T1_eq_T2_add_shift P hr hrL u
      have hl := hlift u hu hz
      have hsame : P.F2 u * T2 P r u + P.F2 (u + periodL0) * T2 P r (u + periodL0) ≤ P.F1 u * cap := by
        unfold DoubledDensity.F1
        have h1 := mul_le_mul_of_nonneg_left hl.1 (P.F2_nn u)
        have h2 := mul_le_mul_of_nonneg_left hl.2 (P.F2_nn (u + periodL0))
        linarith
      have hcap_le_base : cap ≤ a0 * trigKernel p u + cap * (1 - trigKernel p u) := by
        nlinarith [hp_nn u, hp_le1 u]
      have hF1_eq : P.F1 u * T1 P r u =
          (P.F2 u * T2 P r u + P.F2 (u + periodL0) * T2 P r (u + periodL0)) + cross u := by
        rw [hT12]; unfold DoubledDensity.F1; dsimp only [cross]; ring
      dsimp only [rhsBase]
      have h2 := mul_le_mul_of_nonneg_left (le_trans hcap_le_base (le_add_of_nonneg_right hdef_nn)) (P.F1_nn u)
      linarith
    · push Not at hz
      have huNA : u ∉ A := fun h => not_lt.mpr h.2 hz
      rw [Set.indicator_of_notMem huNA, add_zero]
      dsimp only [rhsBase]
      have hbase : T1 P r u ≤ a0 * trigKernel p u + cap * (1 - trigKernel p u) +
          (a0 - cap) * lam_c * (trigKernel p u - tauPer r u) := by
        by_cases hur : |u| ≤ r
        · have h1 := mul_le_mul_of_nonneg_left (hkd.2 hur) (show 0 ≤ a0 - cap by linarith)
          linarith [hmax u]
        · push Not at hur
          linarith [hmid u hu hur hz]
      have hmul := mul_le_mul_of_nonneg_left hbase (P.F1_nn u)
      linarith
  have hRHS_eval : ∫ u in periodDom, (rhsBase u + A.indicator cross u) =
      a0 * M0 + cap * (1 - M0) + (a0 - cap) * lam_c * (M0 - a0) + ∫ u in A, cross u := by
    rw [integral_add hrhsB_int (hcross_int.indicator hA_m), hind_eq]
    dsimp only [rhsBase]
    have h12 : IntegrableOn (fun u => (a0 - cap) * (P.F1 u * trigKernel p u) + cap * P.F1 u) periodDom :=
      (hK_int.const_mul _).add (P.F1_int.const_mul _)
    have h3 : IntegrableOn (fun u => ((a0 - cap) * lam_c) * (P.F1 u * trigKernel p u - P.F1 u * tauPer r u)) periodDom :=
      (hK_int.sub htau_int).const_mul _
    rw [integral_add h12 h3,
      integral_add (hK_int.const_mul _) (P.F1_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub hK_int htau_int, P.F1_one, ← T1_zero_eq_integral P r]
    dsimp only [M0, a0]; ring
  have hM0_ge : a0 ≤ M0 := by
    have : 0 ≤ M0 - a0 := by
      rw [show M0 - a0 = ∫ u in periodDom, (P.F1 u * trigKernel p u - P.F1 u * tauPer r u) by
        rw [integral_sub hK_int htau_int, ← T1_zero_eq_integral P r]]
      refine setIntegral_nonneg periodDom_meas fun u hu => ?_
      have := (kernel_deficit_pointwise hr le_rfl hBr hlam_r hlam_r hp_nn hp_quad hu).1
      nlinarith [P.F1_nn u]
    linarith
  have hfinal : a0 * M0 + cap * (1 - M0) + (a0 - cap) * lam_c * (M0 - a0) ≤
      M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap := by
    have : (M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap) -
        (a0 * M0 + cap * (1 - M0) + (a0 - cap) * lam_c * (M0 - a0)) =
        (M0 - a0 + cap) * lam_c * (M0 - a0) := by ring
    have hnn : 0 ≤ (M0 - a0 + cap) * lam_c * (M0 - a0) :=
      mul_nonneg (mul_nonneg (by linarith) hlam_nn) (by linarith)
    linarith
  linarith

theorem phiGap_le_deltaHi (P : DoubledDensity) : P.phiGap ≤ deltaHi := by
  have hs := P.fourier_deficit_split
  have hc := P.phiCore_nonneg
  have hd := delta_le_deltaHi
  have hsq : 0 ≤ (∫ u in periodDom, P.F1 u * Real.cos (freqX0 * u)) ^ 2 +
      (∫ u in periodDom, P.F1 u * Real.sin (freqX0 * u)) ^ 2 := by positivity
  linarith

theorem cover_list_contradiction {x : ℝ} :
    ∀ (bs : List (ℝ × ℝ)),
      (∀ b ∈ bs, b.1 ≤ x → x ≤ b.2 → False) →
      ∀ (lo hi : ℝ), lo ≤ x → x ≤ hi →
      (match bs with
        | [] => False
        | b0 :: rest => b0.1 ≤ lo ∧
          (bs.zip bs.tail).all (fun p => decide (p.2.1 ≤ p.1.2)) = true ∧
          hi ≤ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).2) →
      False := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ h; exact h
  | cons b0 rest ih =>
    intro hall lo hi hlo hhi hcov
    rcases rest with _ | ⟨b1, rest'⟩
    · simp only [List.getLast_singleton] at hcov
      exact hall b0 (List.mem_cons_self ..) (le_trans hcov.1 hlo) (le_trans hhi hcov.2.2)
    · by_cases hxb0 : x ≤ b0.2
      · exact hall b0 (List.mem_cons_self ..) (le_trans hcov.1 hlo) hxb0
      · push Not at hxb0
        have hchain : b1.1 ≤ b0.2 ∧ ((b1 :: rest').zip rest').all (fun p => decide (p.2.1 ≤ p.1.2)) = true := by
          simpa [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using hcov.2.1
        have hlast : (b0 :: b1 :: rest').getLast (List.cons_ne_nil _ _) = (b1 :: rest').getLast (List.cons_ne_nil _ _) :=
          List.getLast_cons (List.cons_ne_nil _ _)
        dsimp only at hcov
        rw [hlast] at hcov
        exact ih (fun b hb => hall b (List.mem_cons_of_mem _ hb)) b0.2 hi hxb0.le hhi
          ⟨hchain.1, hchain.2, hcov.2.2⟩

theorem T2_periodic (P : DoubledDensity) (r : ℝ) : Function.Periodic (T2 P r) period2L0 := fun u => by
  unfold T2; refine setIntegral_congr_fun period2Dom_meas fun v _ => ?_
  have hp := (tau2Per_per r).zsmul (-1 : ℤ) (v - u)
  simpa [zsmul_eq_mul, show v - (u + period2L0) = (v - u) + ((-1 : ℤ) : ℝ) * period2L0 by push_cast; ring] using
    congrArg (P.F2 v * ·) hp

theorem one_sub_cos_ge_symm_band {a t : ℝ} (ha0 : 0 ≤ a) (haL : a ≤ periodL0 / 2)
    (ht1 : a ≤ t) (ht2 : t ≤ periodL0 - a) :
    1 - Real.cos (freqX0 * a) ≤ 1 - Real.cos (freqX0 * t) := by
  have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
  have hwa_pi : freqX0 * a ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left haL freqX0_pos.le; linarith
  by_cases hmid : t ≤ periodL0 / 2
  · have hcos : Real.cos (freqX0 * t) ≤ Real.cos (freqX0 * a) :=
      Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg freqX0_pos.le ha0, hwa_pi⟩
        ⟨mul_nonneg freqX0_pos.le (le_trans ha0 ht1), by have := mul_le_mul_of_nonneg_left hmid freqX0_pos.le; linarith⟩
        (mul_le_mul_of_nonneg_left ht1 freqX0_pos.le)
    linarith
  · push Not at hmid
    have hsym : Real.cos (freqX0 * t) = Real.cos (freqX0 * (periodL0 - t)) := by
      rw [mul_sub, hx0L, show 2 * Real.pi - freqX0 * t = -(freqX0 * t) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
    rw [hsym]
    have hcos : Real.cos (freqX0 * (periodL0 - t)) ≤ Real.cos (freqX0 * a) :=
      Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg freqX0_pos.le ha0, hwa_pi⟩
        ⟨mul_nonneg freqX0_pos.le (by linarith), by have := mul_le_mul_of_nonneg_left (show periodL0 - t ≤ periodL0 / 2 by linarith) freqX0_pos.le; linarith⟩
        (mul_le_mul_of_nonneg_left (by linarith : a ≤ periodL0 - t) freqX0_pos.le)
    linarith

private lemma deltaHi_nonneg : 0 ≤ deltaHi := by
  unfold deltaHi trigScale; norm_num [rotTable, rotTableList]

private lemma doubleWindow_le_one_on {a b : ℝ} (ha : 0 < a) (hb : b < periodL0 - 1) :
    ∀ t ∈ Set.Icc a b, doubleWindow t ≤ 1 := fun t ht => by
  have ht_dom : t ∈ periodDom := ⟨by linarith only [ht.1, ha, periodL0_pos], by linarith only [ht.2, hb, periodL0_lt_two]⟩
  unfold doubleWindow; rw [wrap1_eq_self ht_dom, abs_of_pos (by linarith only [ht.1, ha])]
  simp only [show t < periodL0 - 1 by linarith only [ht.2, hb], ↓reduceIte]; exact le_rfl

private lemma parabolic_smooth_T1_edge_step1 (P : DoubledDensity) {r R a0 V1 u : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hRL : R < periodL0 / 2)
    (ha0_pos : 0 < a0) (ha0 : a0 = T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hV1 : V1 = ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2)
    (hR_eq : R ^ 2 = r ^ 2 * (1 + V1 / (a0 * r ^ 2))) :
    a0 * T1 P r u ≤ ∫ t in periodDom, P.G1 t * tauPer R (t - u) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hrL : r < periodL0 / 2 := lt_of_le_of_lt hR hRL
  have hsub_r : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith only [hv.1, hrL], by linarith only [hv.2, hrL]⟩
  have hF1_r : IntegrableOn P.F1 (Set.Icc (-r) r) := P.F1_int.mono_set hsub_r
  have ha0_eq : a0 = ∫ v in Set.Icc (-r) r, P.F1 v * (1 - v ^ 2 / r ^ 2) := by
    rw [ha0]; unfold T1
    have hsub_oc : Set.Ioc (-r) r ⊆ periodDom := fun v hv => hsub_r ⟨le_of_lt hv.1, hv.2⟩
    have hi : IntegrableOn (fun v => P.F1 v * tauPer r (v - 0)) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
          nlinarith [P.F1_nn v, tauPer_le_one hr (v - 0)]
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
    rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
      (hi.mono_set hsub_oc) (hi.mono_set Set.sdiff_subset)]
    have hz : ∫ v in periodDom \ Set.Ioc (-r) r, P.F1 v * tauPer r (v - 0) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun v ⟨hv, hnot⟩ => by
        rw [sub_zero, tauPer_eq_on_dom r hv]
        have hab : r ≤ |v| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
    rw [hz, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv => by
      rw [sub_zero, tauPer_eq_on_dom r (hsub_r hv), tauR_eq_of_abs_le hr (abs_le.mpr hv)]
  have hψ_meas : Measurable (fun t => tauPer R (t - u)) := (tauPer_meas R).comp (measurable_id.sub measurable_const)
  have hψ_per : Function.Periodic (fun t => tauPer R (t - u)) periodL0 := fun t => by
    dsimp only; rw [show t + periodL0 - u = (t - u) + periodL0 by ring, tauPer_per]
  rw [P.bilinear_corr1 hψ_meas hψ_per ⟨1, fun t => by rw [abs_of_nonneg (tauPer_nonneg R _)]; exact tauPer_le_one hR_pos _⟩]
  have htau_ge : ∀ x v : ℝ, tauR R (x - v) ≤ tauPer R (x - v) := fun x v => by
    by_cases h1 : |x - v| ≤ R
    · have hmem : x - v ∈ periodDom := ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      rw [tauPer_eq_on_dom R hmem]
    · push Not at h1; rw [tauR_eq_zero_of_abs_ge hR_pos h1.le]; exact tauPer_nonneg R _
  have hF1_prod : IntegrableOn (fun p : ℝ × ℝ => P.F1 p.1 * (P.F1 p.2 * tauPer R (p.2 - p.1 - u))) (periodDom ×ˢ periodDom) := by
    have hm : Measurable (fun p : ℝ × ℝ => P.F1 p.1 * (P.F1 p.2 * tauPer R (p.2 - p.1 - u))) :=
      (P.F1_meas.comp measurable_fst).mul ((P.F1_meas.comp measurable_snd).mul
        ((tauPer_meas R).comp ((measurable_snd.sub measurable_fst).sub measurable_const)))
    have hprod : IntegrableOn (fun p : ℝ × ℝ => P.F1 p.1 * P.F1 p.2) (periodDom ×ˢ periodDom) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact P.F1_int.mul_prod P.F1_int
    exact hprod.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F1_nn p.1), abs_of_nonneg (P.F1_nn p.2),
        abs_of_nonneg (tauPer_nonneg R _)]
      nlinarith [mul_nonneg (P.F1_nn p.1) (P.F1_nn p.2), tauPer_le_one hR_pos (p.2 - p.1 - u)])
  have hswap : ∫ v in periodDom, P.F1 v * (∫ w in periodDom, P.F1 w * tauPer R (w - v - u)) =
      ∫ w in periodDom, P.F1 w * (∫ v in periodDom, P.F1 v * tauPer R (w - v - u)) := by
    have h1 : ∫ v in periodDom, P.F1 v * (∫ w in periodDom, P.F1 w * tauPer R (w - v - u)) =
        ∫ v in periodDom, ∫ w in periodDom, P.F1 v * (P.F1 w * tauPer R (w - v - u)) := by
      congr 1; ext v; rw [integral_const_mul]
    have h2 : ∫ w in periodDom, P.F1 w * (∫ v in periodDom, P.F1 v * tauPer R (w - v - u)) =
        ∫ w in periodDom, ∫ v in periodDom, P.F1 v * (P.F1 w * tauPer R (w - v - u)) := by
      congr 1; ext w; rw [← integral_const_mul]; congr 1; ext v; ring
    rw [h1, h2]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF1_prod
    exact integral_integral_swap hF1_prod
  rw [hswap]; unfold T1; rw [← integral_const_mul]
  have hI_int : IntegrableOn (fun w => P.F1 w * ∫ v in periodDom, P.F1 v * tauPer R (w - v - u)) periodDom := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF1_prod
    unfold IntegrableOn
    refine hF1_prod.integral_prod_right.congr (ae_of_all _ fun w => ?_)
    dsimp only; rw [← integral_const_mul]
    refine setIntegral_congr_fun periodDom_meas fun v _ => by ring
  have hT1_int : IntegrableOn (fun w => a0 * (P.F1 w * tauPer r (w - u))) periodDom :=
    (P.F1_int.const_mul a0).mono'
      (measurable_const.mul (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const)))).aestronglyMeasurable <|
      ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha0_pos.le, abs_of_nonneg (P.F1_nn w),
          abs_of_nonneg (tauPer_nonneg r _)]
        nlinarith [mul_nonneg ha0_pos.le (P.F1_nn w), tauPer_le_one hr (w - u)]
  refine setIntegral_mono_on hT1_int hI_int periodDom_meas fun w _ => ?_
  rw [show a0 * (P.F1 w * tauPer r (w - u)) = P.F1 w * (a0 * tauPer r (w - u)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (P.F1_nn w)
  set x := wrap1 (w - u)
  by_cases hx : |x| ≤ r
  · have hpt := parabolic_smooth_pointwise (μ := 0) hr hR ha0_pos P.F1_nn hF1_r
      (by simp only [sub_zero]; exact hcenter) ha0_eq hV1 hR_eq hx
    simp only [add_zero] at hpt
    refine le_trans hpt ?_
    have hi_v : IntegrableOn (fun v => P.F1 v * tauPer R (w - v - u)) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas R).comp ((measurable_const.sub measurable_id).sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg R _)]
          nlinarith [P.F1_nn v, tauPer_le_one hR_pos (w - v - u)]
    have hi_R : IntegrableOn (fun v => P.F1 v * tauR R (x - v)) (Set.Icc (-r) r) :=
      hF1_r.mono' (P.F1_meas.mul ((tauR_meas R).comp (measurable_const.sub measurable_id))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauR_nonneg R _)]
          nlinarith [P.F1_nn v, tauR_le_one hR_pos (x - v)]
    refine le_trans (setIntegral_mono_on hi_R (hi_v.mono_set hsub_r) measurableSet_Icc fun v _ => ?_)
      (setIntegral_mono_set hi_v (ae_of_all _ fun v => mul_nonneg (P.F1_nn v) (tauPer_nonneg R _)) (subset_ae_le hsub_r))
    have hper_eq : tauPer R (w - v - u) = tauPer R (x - v) := by
      let k : ℤ := Int.ceil (((w - u) - periodL0 / 2) / periodL0)
      have hwu : w - u = x + (k : ℝ) * periodL0 := by dsimp only [x, wrap1, k]; ring
      have hp := (tauPer_per R).zsmul k (x - v)
      simp only [zsmul_eq_mul] at hp
      rw [show w - v - u = (x - v) + (k : ℝ) * periodL0 by linarith, hp]
    rw [hper_eq]; exact mul_le_mul_of_nonneg_left (htau_ge x v) (P.F1_nn v)
  · push Not at hx
    unfold tauPer; rw [tauR_eq_zero_of_abs_ge hr hx.le, mul_zero]
    exact integral_nonneg fun v => mul_nonneg (P.F1_nn v) (tauPer_nonneg R _)

private lemma parabolic_smooth_T1_edge_step2 (P : DoubledDensity) {r R phi_edge u : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hRL2 : 2 * R < periodL0 / 2)
    (hphi_pos : 0 < phi_edge) (hphi_le : phi_edge ≤ 1 + Real.cos (2 * freqX0 * R))
    (hu_lo : periodL0 / 2 - R ≤ |u|) (hu_hi : |u| ≤ periodL0 / 2) :
    ∫ t in periodDom, P.G1 t * tauPer R (t - u) ≤
      (R / r) * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / phi_edge := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hRL : R < periodL0 / 2 := by linarith only [hR_pos, hRL2]
  have hfin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hW_int : IntegrableOn (fun t => targetM * doubleWindow t * tauPer R (t - u)) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hfin).mono'
      ((measurable_const.mul doubleWindow_meas).mul ((tauPer_meas R).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tauPer_nonneg R _)]
        have hm : |targetM| ≤ 1 := by unfold targetM; norm_num
        have hw : |doubleWindow t| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        have h1 : |targetM| * |doubleWindow t| ≤ 2 := by nlinarith [abs_nonneg targetM, abs_nonneg (doubleWindow t)]
        nlinarith [tauPer_nonneg R (t - u), tauPer_le_one hR_pos (t - u)]
  have hH_int : IntegrableOn (fun t => P.H1 t * tauPer R (t - u)) periodDom :=
    P.H1_int.mono' (P.H1_meas.mul ((tauPer_meas R).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H1_nn t), abs_of_nonneg (tauPer_nonneg R _)]
        nlinarith [P.H1_nn t, tauPer_le_one hR_pos (t - u)]
  have hae : ∀ᵐ t ∂(volume.restrict periodDom),
      P.G1 t * tauPer R (t - u) = targetM * doubleWindow t * tauPer R (t - u) + P.H1 t * tauPer R (t - u) := by
    filter_upwards [P.G1_ae_eq] with t ht; rw [ht]; ring
  rw [integral_congr_ae hae, integral_add hW_int hH_int]
  have htau_int : IntegrableOn (tauPer R) periodDom :=
    (integrableOn_const (C := (1 : ℝ)) hfin).mono' (tauPer_meas R).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (tauPer_nonneg R t)]; exact tauPer_le_one hR_pos t
  have htau_sh := setIntegral_periodDom_shift (tauPer_meas R) (tauPer_per R) htau_int (-u)
  have hW_le : ∫ t in periodDom, targetM * doubleWindow t * tauPer R (t - u) ≤
      (R / r) * (2 * ((4 / 3 : ℝ) * targetM * r)) := by
    have h1 : ∫ t in periodDom, targetM * doubleWindow t * tauPer R (t - u) ≤
        ∫ t in periodDom, (2 * targetM) * tauPer R (t + (-u)) := by
      refine setIntegral_mono_on hW_int (htau_sh.1.const_mul (2 * targetM)) periodDom_meas fun t _ => ?_
      have hw : doubleWindow t ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
      rw [show t + (-u) = t - u by ring]
      have htm := mul_le_mul_of_nonneg_left hw targetM_pos.le
      have htr := tauPer_nonneg R (t - u)
      nlinarith only [htm, htr]
    refine le_trans h1 ?_
    rw [integral_const_mul, htau_sh.2]
    have hsub_R : Set.Ioc (-R) R ⊆ periodDom := fun t ht => ⟨by linarith only [ht.1, hRL], by linarith only [ht.2, hRL]⟩
    have htau_eval : ∫ t in periodDom, tauPer R t = (4 / 3 : ℝ) * R := by
      conv_lhs => rw [← Set.union_sdiff_cancel hsub_R]
      rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
        (htau_int.mono_set hsub_R) (htau_int.mono_set Set.sdiff_subset)]
      have hz : ∫ t in periodDom \ Set.Ioc (-R) R, tauPer R t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ⟨ht, hnot⟩ => by
          rw [tauPer_eq_on_dom R ht]
          have hab : R ≤ |t| := by
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
            rcases hnot with h1 | h2
            · rw [abs_of_nonpos (by linarith only [h1, hR_pos])]; linarith only [h1]
            · rw [abs_of_pos (by linarith only [h2, hR_pos])]; linarith only [h2]
          exact tauR_eq_zero_of_abs_ge hR_pos hab
      rw [hz, add_zero]
      have hcon : ∫ t in Set.Ioc (-R) R, tauPer R t = ∫ t in Set.Ioc (-R) R, tauR R t :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => tauPer_eq_on_dom R (hsub_R ht)
      rw [hcon, ← MeasureTheory.integral_Icc_eq_integral_Ioc, integral_tauR_Icc hR_pos]
    exact le_of_eq (by rw [htau_eval]; field_simp [hr.ne'])
  have hH_le : ∫ t in periodDom, P.H1 t * tauPer R (t - u) ≤ deltaHi / phi_edge := by
    have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
      measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    have hH1_phi : IntegrableOn (fun t => P.H1 t * (1 - Real.cos (freqX0 * t))) periodDom :=
      (P.H1_int.const_mul 2).mono' (P.H1_meas.mul hcos_m).aestronglyMeasurable <| ae_of_all _ fun t => by
        have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith only [Real.cos_le_one (freqX0 * t)]
        have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith only [Real.neg_one_le_cos (freqX0 * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H1_nn t), abs_of_nonneg h1]; nlinarith only [P.H1_nn t, h2]
    have h1 : ∫ t in periodDom, P.H1 t * tauPer R (t - u) ≤
        ∫ t in periodDom, P.H1 t * (1 - Real.cos (freqX0 * t)) / phi_edge := by
      refine setIntegral_mono_on hH_int (hH1_phi.div_const phi_edge) periodDom_meas fun t ht => ?_
      by_cases hwr : R ≤ |wrap1 (t - u)|
      · unfold tauPer; rw [tauR_eq_zero_of_abs_ge hR_pos hwr, mul_zero]
        exact div_nonneg (mul_nonneg (P.H1_nn t) (by linarith only [Real.cos_le_one (freqX0 * t)])) hphi_pos.le
      · push Not at hwr
        have ht_abs : periodL0 / 2 - 2 * R ≤ |t| := by
          let k : ℤ := Int.ceil (((t - u) - periodL0 / 2) / periodL0)
          have htu : t - u = wrap1 (t - u) + (k : ℝ) * periodL0 := by dsimp only [wrap1, k]; ring
          have hab_t : |t| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
          have htu_bd : |t - u| ≤ periodL0 := le_trans (abs_sub t u) (by linarith only [hab_t, hu_hi])
          have hk_bd : |(k : ℝ)| * periodL0 < 2 * periodL0 := by
            have h1 : |(k : ℝ) * periodL0| ≤ |t - u| + |wrap1 (t - u)| := by
              have : (k : ℝ) * periodL0 = (t - u) - wrap1 (t - u) := by linarith only [htu]
              rw [this]; exact abs_sub _ _
            rw [abs_mul, abs_of_pos periodL0_pos] at h1; linarith only [h1, htu_bd, hwr, hRL, periodL0_pos]
          have hk_lt2 : |(k : ℝ)| < 2 := by nlinarith only [hk_bd, periodL0_pos]
          have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
            have h2 : -2 < k ∧ k < 2 := abs_lt.mp (by exact_mod_cast hk_lt2)
            omega
          rcases hk_int with hk | hk | hk
          · rw [hk] at htu; push_cast at htu
            have hneg : t ≤ 0 := by linarith only [htu, (abs_le.mp hu_hi).2, (abs_lt.mp hwr).2, hRL]
            rw [abs_of_nonpos hneg]; linarith only [htu, (abs_le.mp hu_hi).2, (abs_lt.mp hwr).2, hR_pos]
          · rw [hk] at htu; push_cast at htu
            have htri : |u| ≤ |t| + |t - u| := by
              simpa only [sub_sub_cancel] using abs_sub t (t - u)
            have htu_eq : |t - u| = |wrap1 (t - u)| := by
              conv_lhs => rw [htu]
              rw [zero_mul, add_zero]
            linarith only [htri, htu_eq, hu_lo, hwr]
          · rw [hk] at htu; push_cast at htu
            have hpos : 0 ≤ t := by linarith only [htu, (abs_le.mp hu_hi).1, (abs_lt.mp hwr).1, hRL]
            rw [abs_of_nonneg hpos]; linarith only [htu, (abs_le.mp hu_hi).1, (abs_lt.mp hwr).1, hR_pos]
        have hcos_t : Real.cos (freqX0 * t) ≤ -Real.cos (2 * freqX0 * R) := by
          have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
          have hca : Real.cos (freqX0 * t) = Real.cos (freqX0 * |t|) := by
            rcases le_or_gt 0 t with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg h, mul_neg, Real.cos_neg]
          rw [hca]
          have hpi_eq : Real.pi - 2 * freqX0 * R = freqX0 * (periodL0 / 2 - 2 * R) := by linarith only [hx0L]
          rw [← Real.cos_pi_sub (2 * freqX0 * R), hpi_eq]
          refine Real.strictAntiOn_cos.antitoneOn
            ⟨mul_nonneg freqX0_pos.le (by linarith only [hRL2]),
             by have := mul_le_mul_of_nonneg_left (show periodL0 / 2 - 2 * R ≤ periodL0 / 2 by linarith only [hR_pos]) freqX0_pos.le; linarith only [this, hx0L]⟩
            ⟨mul_nonneg freqX0_pos.le (abs_nonneg t),
             by have := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩ : |t| ≤ periodL0 / 2) freqX0_pos.le; linarith only [this, hx0L]⟩
            (mul_le_mul_of_nonneg_left ht_abs freqX0_pos.le)
        rw [le_div_iff₀ hphi_pos]
        have hmul : tauPer R (t - u) * phi_edge ≤ 1 - Real.cos (freqX0 * t) := by
          nlinarith only [tauPer_nonneg R (t - u), tauPer_le_one hR_pos (t - u), hphi_pos, hphi_le, hcos_t]
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (P.H1_nn t)
    refine le_trans h1 ?_
    rw [integral_div]
    refine div_le_div_of_nonneg_right ?_ hphi_pos.le
    have hsplit : periodDom = Set.Ioc (-periodL0 / 2) 0 ∪ Set.Ioc 0 (periodL0 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith only [periodL0_pos]) (by linarith only [periodL0_pos])).symm
    have hneg_eq : ∫ t in Set.Ioc (-periodL0 / 2) (0 : ℝ), P.H1 t * (1 - Real.cos (freqX0 * t)) =
        ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H1 t * (1 - Real.cos (freqX0 * t)) := by
      rw [← intervalIntegral.integral_of_le (by linarith only [periodL0_pos] : -periodL0 / 2 ≤ 0),
        ← intervalIntegral.integral_of_le (by linarith only [periodL0_pos] : (0 : ℝ) ≤ periodL0 / 2)]
      have hcn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := periodL0 / 2)
        (f := fun t => P.H1 t * (1 - Real.cos (freqX0 * t)))
      simp only [neg_zero] at hcn
      rw [show -(periodL0 / 2) = -periodL0 / 2 by ring] at hcn
      rw [← hcn]
      refine intervalIntegral.integral_congr fun t _ => by rw [P.H1_even t, mul_neg, Real.cos_neg]
    have htot : ∫ t in periodDom, P.H1 t * (1 - Real.cos (freqX0 * t)) =
        2 * ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H1 t * (1 - Real.cos (freqX0 * t)) := by
      conv_lhs => rw [hsplit]
      rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hH1_phi.mono_set (by rw [hsplit]; exact Set.subset_union_left))
        (hH1_phi.mono_set (by rw [hsplit]; exact Set.subset_union_right)), hneg_eq]; ring
    rw [htot]; linarith only [integral_H1_pos_half_le P]
  linarith only [hW_le, hH_le]

theorem parabolic_smooth_T1_edge (P : DoubledDensity) {r R a0 V1 phi_edge : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hRL2 : 2 * R < periodL0 / 2)
    (ha0_pos : 0 < a0) (ha0 : a0 = T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hV1 : V1 = ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2)
    (hR_eq : R ^ 2 = r ^ 2 * (1 + V1 / (a0 * r ^ 2)))
    (hphi_pos : 0 < phi_edge) (hphi_le : phi_edge ≤ 1 + Real.cos (2 * freqX0 * R))
    {u : ℝ} (hu_lo : periodL0 / 2 - R ≤ |u|) (hu_hi : |u| ≤ periodL0 / 2) :
    T1 P r u ≤ ((R / r) * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / phi_edge) / a0 := by
  have h1 := parabolic_smooth_T1_edge_step1 P hr hR (by linarith only [hr, hR, hRL2]) ha0_pos ha0 hcenter hV1 hR_eq (u := u)
  have h2 := parabolic_smooth_T1_edge_step2 P hr hR hRL2 hphi_pos hphi_le hu_lo hu_hi
  rw [le_div_iff₀ ha0_pos, mul_comm]; exact h1.trans h2

private lemma band_R_setup (P : DoubledDensity) {p : List ℝ}
    {r a_lo g_hi u_hi a_star excess sq_scale R_bd : ℝ}
    (hr : 0 < r) (hrL2 : r < periodL0 / 2) (hBr : paramB * r ^ 2 < 1)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (ha_lo : a_lo ≤ T1 P r 0)
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel p v) - T1 P r 0) (u_hi - T1 P r 0) ≤ g_hi)
    (ha_star_pos : 0 < a_star) (ha_star_le : a_star ≤ max a_lo (u_hi - g_hi))
    (hex_ge : g_hi / (1 - paramB * r ^ 2) ≤ excess)
    (hsq_nn : 0 ≤ sq_scale) (hsq_ge : 1 + excess / a_star ≤ sq_scale ^ 2)
    (hRbd_ge : r * sq_scale ≤ R_bd) :
    let a0 := T1 P r 0
    let V1 := ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2
    let R := Real.sqrt (r ^ 2 * (1 + V1 / (a0 * r ^ 2)))
    a_star ≤ a0 ∧ 0 < a0 ∧ a0 ≤ ∫ v in periodDom, P.F1 v * trigKernel p v ∧
    V1 ≤ r ^ 2 * excess ∧
    R ^ 2 = r ^ 2 * (1 + V1 / (a0 * r ^ 2)) ∧
    r ≤ R ∧ R / r ≤ sq_scale ∧ R ≤ R_bd := by
  intro a0 V1 R
  set M0 := ∫ v in periodDom, P.F1 v * trigKernel p v
  have ha_ge : a_star ≤ a0 := by
    have h1 : u_hi - g_hi ≤ a0 := by linarith only [le_max_right (M0 - a0) (u_hi - a0), hg_hi]
    exact le_trans ha_star_le (max_le ha_lo h1)
  have ha0_pos : 0 < a0 := lt_of_lt_of_le ha_star_pos ha_ge
  have hgv := gap_variance_bound P hr hrL2 hBr hp_nn hp_quad
  have hV1_nn : 0 ≤ V1 := integral_nonneg fun v => mul_nonneg (P.F1_nn v) (sq_nonneg v)
  have hV1_le : V1 ≤ r ^ 2 * excess := by
    have h1 : M0 - a0 ≤ g_hi := le_trans (le_max_left _ _) hg_hi
    have h2 : (M0 - a0) / (1 - paramB * r ^ 2) ≤ excess :=
      le_trans (div_le_div_of_nonneg_right h1 (by linarith only [hBr])) hex_ge
    calc V1 ≤ r ^ 2 * (M0 - a0) / (1 - paramB * r ^ 2) := hgv.2.2
      _ = r ^ 2 * ((M0 - a0) / (1 - paramB * r ^ 2)) := by ring
      _ ≤ r ^ 2 * excess := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
  have hR_sq : R ^ 2 = r ^ 2 * (1 + V1 / (a0 * r ^ 2)) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg r) (by positivity))
  have hR_ge_r : r ≤ R := by
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt (by nlinarith only [show 0 ≤ V1 / (a0 * r ^ 2) by positivity, sq_nonneg r])
  have hex_nn : 0 ≤ excess :=
    le_trans (div_nonneg (by linarith only [hgv.2.1, le_max_left (M0 - a0) (u_hi - a0), hg_hi]) (by linarith only [hBr])) hex_ge
  have hR_div : R / r ≤ sq_scale := by
    rw [div_le_iff₀ hr, ← Real.sqrt_sq (mul_nonneg hsq_nn hr.le)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : V1 / (a0 * r ^ 2) ≤ excess / a_star := by
      calc V1 / (a0 * r ^ 2) ≤ (r ^ 2 * excess) / (a0 * r ^ 2) := div_le_div_of_nonneg_right hV1_le (by positivity)
        _ = excess / a0 := by field_simp [hr.ne', ha0_pos.ne']
        _ ≤ excess / a_star := div_le_div_of_nonneg_left hex_nn ha_star_pos ha_ge
    nlinarith only [h1, hsq_ge, sq_nonneg r]
  have hR_le_bd : R ≤ R_bd :=
    le_trans (by have := mul_le_mul_of_nonneg_left hR_div hr.le; rwa [mul_div_cancel₀ _ hr.ne'] at this) hRbd_ge
  exact ⟨ha_ge, ha0_pos, by linarith only [hgv.2.1], hV1_le, hR_sq, hR_ge_r, hR_div, hR_le_bd⟩

private lemma band_q0_setup (P : DoubledDensity) {w : List ℝ}
    {r z_cut h a_star excess guard q_lo sq_scale_q R_bd : ℝ}
    (hw_len : w.length = 37) (hr : 0 < r) (hrL2 : r < periodL0 / 2)
    (hrz_cut : r < z_cut) (hz_cutL : z_cut < periodL0 / 2) (hgap_cut : 1 < periodL0 - z_cut - r)
    (hh_nn : 0 ≤ h) (hguard_pos : 0 < guard)
    (hguard_le : guard ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) + h * a_star)
    (hD_core : ∀ u ∈ periodDom, |u| ≤ r → trigKernel w u + h * tauR r u ≤ 0)
    (hD_mid : ∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r, trigKernel w u ≤ 1 - Real.cos (freqX0 * (u - v)))
    (hD_out : ∀ u ∈ periodDom, z_cut < |u| → trigKernel w u ≤ 0)
    (hq1_le_q0 : ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v ≤ ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v)
    (ha_ge : a_star ≤ T1 P r 0) (hV1_le : ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2 ≤ r ^ 2 * excess)
    (hq_lo_pos : 0 < q_lo) (hq_lo_le : q_lo ≤ a_star - deltaHi / (2 * guard))
    (hsqq_nn : 0 ≤ sq_scale_q) (hsqq_ge : 1 + excess / q_lo ≤ sq_scale_q ^ 2) (hRbd_geq : r * sq_scale_q ≤ R_bd) :
    let q0_act := ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v
    let V0 := ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2
    let Rq := Real.sqrt (r ^ 2 * (1 + V0 / (q0_act * r ^ 2)))
    q_lo ≤ q0_act ∧ 0 < q0_act ∧ V0 ≤ r ^ 2 * excess ∧
    q_lo ≤ ∫ v in Set.Icc (-r) r, P.F2 v ∧
    Rq ^ 2 = r ^ 2 * (1 + V0 / (q0_act * r ^ 2)) ∧
    r ≤ Rq ∧ Rq / r ≤ sq_scale_q ∧ Rq ≤ R_bd ∧
    q0_act = ∫ v in Set.Icc (-r) r, P.F2 v * (1 - v ^ 2 / r ^ 2) := by
  intro q0_act V0 Rq
  set a0 := T1 P r 0
  set q1_act := ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v
  have hsub_r : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith only [hv.1, hrL2], by linarith only [hv.2, hrL2]⟩
  have hq_sum : q0_act + q1_act = a0 := by
    have hsub_oc : Set.Ioc (-r) r ⊆ periodDom := fun v hv => hsub_r ⟨le_of_lt hv.1, hv.2⟩
    have ha0_eq : a0 = ∫ v in Set.Icc (-r) r, P.F1 v * tauR r v := by
      dsimp only [a0]; unfold T1
      have hi : IntegrableOn (fun v => P.F1 v * tauPer r (v - 0)) periodDom :=
        P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]; nlinarith only [P.F1_nn v, tauPer_nonneg r (v - 0), tauPer_le_one hr (v - 0)]
      conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
      rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc) (hi.mono_set hsub_oc) (hi.mono_set Set.sdiff_subset)]
      have hz : ∫ v in periodDom \ Set.Ioc (-r) r, P.F1 v * tauPer r (v - 0) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun v ⟨hv, hnot⟩ => by
          rw [sub_zero, tauPer_eq_on_dom r hv]
          have hab : r ≤ |v| := by
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
            rcases hnot with h1 | h2
            · rw [abs_of_nonpos (by linarith only [h1, hr])]; linarith only [h1]
            · rw [abs_of_pos (by linarith only [h2, hr])]; linarith only [h2]
          rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
      rw [hz, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun v hv => by rw [sub_zero, tauPer_eq_on_dom r (hsub_r hv)]
    have hi0 : IntegrableOn (fun v => P.F2 v * tauR r v) (Set.Icc (-r) r) :=
      (P.F2_int.mono_set fun v hv => ⟨by linarith only [hv.1, hrL2, periodL0_pos], by linarith only [hv.2, hrL2, periodL0_pos]⟩).mono'
        (P.F2_meas.mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tauR_nonneg r v)]; nlinarith only [P.F2_nn v, tauR_nonneg r v, tauR_le_one hr v]
    have hi1 : IntegrableOn (fun v => P.F2 (v + periodL0) * tauR r v) (Set.Icc (-r) r) :=
      ((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.mono_set hsub_r).mono'
        ((P.F2_meas.comp (measurable_id.add measurable_const)).mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (tauR_nonneg r v)]; nlinarith only [P.F2_nn (v + periodL0), tauR_nonneg r v, tauR_le_one hr v]
    rw [ha0_eq, ← integral_add hi0 hi1]
    exact setIntegral_congr_fun measurableSet_Icc fun v _ => by unfold DoubledDensity.F1; ring
  have hguard_a0 : guard ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) + h * a0 :=
    le_trans hguard_le (by nlinarith only [hguard_le, ha_ge, hh_nn])
  have hdg := dual_guard_bound P hw_len hr hrz_cut hz_cutL hgap_cut hh_nn hguard_a0 hD_core hD_mid hD_out hq1_le_q0
  have hq1_le : q1_act ≤ deltaHi / (2 * guard) := by
    rw [le_div_iff₀ (by positivity)]
    have hpg := phiGap_le_deltaHi P
    have hmul : q1_act * (2 * guard) = 2 * q1_act * guard := by ring
    linarith only [hdg, hpg, hmul]
  have hq0_ge : q_lo ≤ q0_act := by linarith only [hq_lo_le, ha_ge, hq_sum, hq1_le]
  have hq0_act_pos : 0 < q0_act := lt_of_lt_of_le hq_lo_pos hq0_ge
  have hV0_nn : 0 ≤ V0 := integral_nonneg fun v => mul_nonneg (P.F2_nn v) (sq_nonneg v)
  have hV0_le_V1 : V0 ≤ ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2 := by
    have hi2 : IntegrableOn (fun v => P.F2 v * v ^ 2) (Set.Icc (-r) r) :=
      ((P.F2_int.mono_set fun v hv => ⟨by linarith only [hv.1, hrL2, periodL0_pos], by linarith only [hv.2, hrL2, periodL0_pos]⟩).const_mul (r ^ 2)).mono'
        (P.F2_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable <| (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (sq_nonneg v)]
          have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg v, hv.1, hv.2]) (abs_le.mpr hv)
          nlinarith only [P.F2_nn v, this])
    have hi1 : IntegrableOn (fun v => P.F1 v * v ^ 2) (Set.Icc (-r) r) :=
      ((P.F1_int.mono_set hsub_r).const_mul (r ^ 2)).mono'
        (P.F1_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable <| (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (sq_nonneg v)]
          have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg v, hv.1, hv.2]) (abs_le.mpr hv)
          nlinarith only [P.F1_nn v, this])
    exact setIntegral_mono_on hi2 hi1 measurableSet_Icc fun v _ => by
      unfold DoubledDensity.F1; nlinarith only [P.F2_nn (v + periodL0), sq_nonneg v]
  have hV0_le : V0 ≤ r ^ 2 * excess := le_trans hV0_le_V1 hV1_le
  have hex_nn : 0 ≤ excess := by nlinarith only [hV0_nn, hV0_le, sq_pos_of_pos hr]
  have hq0_le_mass : q_lo ≤ ∫ v in Set.Icc (-r) r, P.F2 v := by
    refine le_trans hq0_ge ?_
    have hi0 : IntegrableOn (fun v => P.F2 v * tauR r v) (Set.Icc (-r) r) :=
      (P.F2_int.mono_set fun v hv => ⟨by linarith only [hv.1, hrL2, periodL0_pos], by linarith only [hv.2, hrL2, periodL0_pos]⟩).mono'
        (P.F2_meas.mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tauR_nonneg r v)]; nlinarith only [P.F2_nn v, tauR_nonneg r v, tauR_le_one hr v]
    exact setIntegral_mono_on hi0 (P.F2_int.mono_set fun v hv => ⟨by linarith only [hv.1, hrL2, periodL0_pos], by linarith only [hv.2, hrL2, periodL0_pos]⟩)
      measurableSet_Icc fun v _ => mul_le_of_le_one_right (P.F2_nn v) (tauR_le_one hr v)
  have hRq_sq : Rq ^ 2 = r ^ 2 * (1 + V0 / (q0_act * r ^ 2)) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg r) (by positivity))
  have hRq_ge_r : r ≤ Rq := by
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt (by nlinarith only [show 0 ≤ V0 / (q0_act * r ^ 2) by positivity, sq_nonneg r])
  have hRq_div : Rq / r ≤ sq_scale_q := by
    rw [div_le_iff₀ hr, ← Real.sqrt_sq (mul_nonneg hsqq_nn hr.le)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : V0 / (q0_act * r ^ 2) ≤ excess / q_lo := by
      calc V0 / (q0_act * r ^ 2) ≤ (r ^ 2 * excess) / (q0_act * r ^ 2) := div_le_div_of_nonneg_right hV0_le (by positivity)
        _ = excess / q0_act := by field_simp [hr.ne', hq0_act_pos.ne']
        _ ≤ excess / q_lo := div_le_div_of_nonneg_left hex_nn hq_lo_pos hq0_ge
    nlinarith only [h1, hsqq_ge, sq_nonneg r]
  have hRq_le_bd : Rq ≤ R_bd :=
    le_trans (by have := mul_le_mul_of_nonneg_left hRq_div hr.le; rwa [mul_div_cancel₀ _ hr.ne'] at this) hRbd_geq
  have hq0_act_eq : q0_act = ∫ v in Set.Icc (-r) r, P.F2 v * (1 - v ^ 2 / r ^ 2) :=
    setIntegral_congr_fun measurableSet_Icc fun v hv => by rw [tauR_eq_of_abs_le hr (abs_le.mpr hv)]
  exact ⟨hq0_ge, hq0_act_pos, hV0_le, hq0_le_mass, hRq_sq, hRq_ge_r, hRq_div, hRq_le_bd, hq0_act_eq⟩

private lemma band_dbl_hmid (P : DoubledDensity) {p : List ℝ}
    {r z0 U a_star sq_scale R_bd cap phi_05 phi_14 phi_in R : ℝ}
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_le1 : ∀ t, trigKernel p t ≤ 1)
    (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hp_s1 : ∀ t, |t| ≤ 7 / 50 → (44 : ℝ) / 100 ≤ trigKernel p t)
    (hp_s2 : ∀ t, |t| ≤ 9 / 40 → (95 : ℝ) / 1000 ≤ trigKernel p t)
    (hM_U : ∀ u0 : ℝ, ∫ v in periodDom, P.F1 v * trigKernel p (v - u0) ≤ U)
    (hr : 0 < r) (_hz0_hi : z0 < periodL0 / 2)
    (hB_2r : paramB * (2 * r) ^ 2 < 1) (hB_m : paramB * (r + (1 / 20 : ℝ) / 2) ^ 2 < 1)
    (ha_star_pos : 0 < a_star) (ha_ge : a_star ≤ T1 P r 0)
    (hl1_1 : (3 / 2 : ℝ) * U / (1 - paramB * (2 * r) ^ 2) - a_star ≤ a_star * (1 - paramB * (2 * r) ^ 2))
    (hl1_2 : U / (1 - paramB * (r + (1 / 20 : ℝ) / 2) ^ 2) - a_star ≤ a_star * (1 - paramB * ((1 / 20 : ℝ)) ^ 2))
    (hsq_nn : 0 ≤ sq_scale) (hRbd_z0 : z0 + R_bd < periodL0 - 1)
    (hRbd_smid : R_bd < 1 / 20) (hr_smid2 : 2 * r < 1 / 20)
    (hR_ge_r : r ≤ R) (hR_div : R / r ≤ sq_scale) (hR_le_bd : R ≤ R_bd)
    (hR_sq : R ^ 2 = r ^ 2 * (1 + (∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2) / (T1 P r 0 * r ^ 2)))
    (hphi05_pos : 0 < phi_05) (hphi05_le : phi_05 ≤ 1 - Real.cos (freqX0 * (1 / 20 - R_bd)))
    (hphi14_pos : 0 < phi_14) (hphi14_le : phi_14 ≤ 1 - Real.cos (freqX0 * (7 / 50 - R_bd)))
    (hphiin_pos : 0 < phi_in) (hphiin_le : phi_in ≤ 1 - Real.cos (freqX0 * (9 / 40 - R_bd)))
    (hd05_ok : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_05) / a_star ≤ a_star * (44 / 100 : ℝ))
    (hd14_ok : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_14) / a_star ≤ max (a_star * (95 / 1000 : ℝ)) cap)
    (hcap_nn : 0 ≤ cap) (hcap_lt : cap < a_star)
    (hcap_in : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_in) / a_star ≤ cap) :
    ∀ u ∈ periodDom, r < |u| → |u| < z0 →
      T1 P r u ≤ T1 P r 0 * trigKernel p u + cap * (1 - trigKernel p u) := by
  set a0 := T1 P r 0
  have ha0_pos : 0 < a0 := lt_of_lt_of_le ha_star_pos ha_ge
  have hdeltaHi_nn : 0 ≤ deltaHi := deltaHi_nonneg
  have hR_lt_half : R < periodL0 / 2 := by linarith only [hR_le_bd, hRbd_smid, periodL0_gt_one]
  intro u _ hru huz
  by_cases h1 : |u| ≤ 1 / 20
  · have hl1 := lemma1_mid_dom P hr hr_smid2 (by linarith only [hr_smid2, periodL0_gt_one]) hB_2r hB_m (by unfold paramB; norm_num)
      hp_nn hp_quad hM_U ha_ge hl1_1 hl1_2 hru h1
    have hK := hp_quad u
    have h2 := mul_le_mul_of_nonneg_left hK ha0_pos.le
    have h3 : 0 ≤ cap * (1 - trigKernel p u) := mul_nonneg hcap_nn (by linarith only [hp_le1 u])
    linarith only [hl1, h2, h3]
  · push Not at h1
    by_cases h2 : |u| ≤ 7 / 50
    · have hsm := parabolic_smooth_T1 P hr hR_ge_r hR_lt_half ha0_pos rfl hcenter rfl hR_sq
        (by linarith only [hR_le_bd, hRbd_smid]) hphi05_pos zero_le_one
        (doubleWindow_le_one_on (by linarith only [hR_le_bd, hRbd_smid]) (by linarith only [hR_le_bd, hRbd_smid, periodL0_bracket.1]))
        (fun t ht => le_trans hphi05_le (one_sub_cos_ge_symm_band (by linarith only [hRbd_smid]) (by linarith only [hr, hR_ge_r, hR_le_bd, periodL0_bracket.1]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hR_le_bd, periodL0_bracket.1])))
        (by linarith only [hR_le_bd, hRbd_smid, periodL0_gt_one]) h1.le h2
      have hnum : (R / r) * (1 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_05 ≤
          sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_05 := by
        have ht_nn : 0 ≤ (4 / 3 : ℝ) * targetM * r := mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le
        nlinarith only [hR_div, ht_nn]
      have hle_d05 : T1 P r u ≤ a_star * (44 / 100 : ℝ) :=
        le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
          (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsq_nn (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)) (div_nonneg (div_nonneg hdeltaHi_nn (by norm_num)) hphi05_pos.le)) ha_star_pos ha_ge) hd05_ok))
      have hK := hp_s1 u h2
      have hcap_term : 0 ≤ cap * (1 - trigKernel p u) := mul_nonneg hcap_nn (by linarith only [hp_le1 u])
      nlinarith only [hle_d05, hK, hcap_term, ha_ge, ha_star_pos]
    · push Not at h2
      by_cases h3 : |u| ≤ 9 / 40
      · have hsm := parabolic_smooth_T1 P hr hR_ge_r hR_lt_half ha0_pos rfl hcenter rfl hR_sq
          (by linarith only [hR_le_bd, hRbd_smid]) hphi14_pos zero_le_one
          (doubleWindow_le_one_on (by linarith only [hR_le_bd, hRbd_smid]) (by linarith only [hR_le_bd, hRbd_smid, periodL0_bracket.1]))
          (fun t ht => le_trans hphi14_le (one_sub_cos_ge_symm_band (by linarith only [hRbd_smid]) (by linarith only [hr, hR_ge_r, hR_le_bd, periodL0_bracket.1]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hR_le_bd, periodL0_bracket.1])))
          (by linarith only [hR_le_bd, hRbd_smid, periodL0_gt_one]) h2.le h3
        have hnum : (R / r) * (1 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_14 ≤
            sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_14 := by
          have ht_nn : 0 ≤ (4 / 3 : ℝ) * targetM * r := mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le
          nlinarith only [hR_div, ht_nn]
        have hle_d14 : T1 P r u ≤ max (a0 * (95 / 1000 : ℝ)) cap :=
          le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
            (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsq_nn (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)) (div_nonneg (div_nonneg hdeltaHi_nn (by norm_num)) hphi14_pos.le)) ha_star_pos ha_ge)
              (le_trans hd14_ok (max_le_max_right cap (by linarith only [ha_ge])))))
        exact le_trans hle_d14 (max_pmin_cap_le hcap_nn (by linarith only [hcap_lt, ha_ge]) (hp_s2 u h3) (hp_nn u) (hp_le1 u))
      · push Not at h3
        have hsm := parabolic_smooth_T1 P hr hR_ge_r hR_lt_half ha0_pos rfl hcenter rfl hR_sq
          (by linarith only [hR_le_bd, hRbd_smid]) hphiin_pos zero_le_one
          (doubleWindow_le_one_on (by linarith only [hR_le_bd, hRbd_smid]) (by linarith only [hR_le_bd, hRbd_z0]))
          (fun t ht => le_trans hphiin_le (one_sub_cos_ge_symm_band (by linarith only [hRbd_smid]) (by linarith only [hr, hR_ge_r, hR_le_bd, periodL0_bracket.1]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hR_le_bd, hRbd_z0, hr, hR_ge_r])))
          (by linarith only [hR_le_bd, hRbd_z0, periodL0_lt_two]) h3.le huz.le
        have hnum : (R / r) * (1 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_in ≤
            sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_in := by
          have ht_nn : 0 ≤ (4 / 3 : ℝ) * targetM * r := mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le
          nlinarith only [hR_div, ht_nn]
        have hle_cap : T1 P r u ≤ cap :=
          le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
            (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsq_nn (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)) (div_nonneg (div_nonneg hdeltaHi_nn (by norm_num)) hphiin_pos.le)) ha_star_pos ha_ge) hcap_in))
        nlinarith only [hle_cap, hp_nn u, hp_le1 u, hcap_lt, ha_ge]

private lemma band_dbl_hlift (P : DoubledDensity)
    {r z0 q_lo sq_scale_q R_bd cap phi_lift Rq : ℝ}
    (hr : 0 < r) (hz0_hi : z0 < periodL0 / 2)
    (_hRbd_z0 : z0 + R_bd < periodL0 - 1) (hRbd_z0r : r + R_bd < z0)
    (hq_lo_pos : 0 < q_lo) (hq0_ge : q_lo ≤ ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v)
    (hq0_act_eq : ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v = ∫ v in Set.Icc (-r) r, P.F2 v * (1 - v ^ 2 / r ^ 2))
    (hsqq_nn : 0 ≤ sq_scale_q)
    (hRq_ge_r : r ≤ Rq) (hRq_div : Rq / r ≤ sq_scale_q) (hRq_le_bd : Rq ≤ R_bd)
    (hRq_sq : Rq ^ 2 = r ^ 2 * (1 + (∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2) / ((∫ v in Set.Icc (-r) r, P.F2 v * tauR r v) * r ^ 2)))
    (hphilift_pos : 0 < phi_lift) (hphilift_le : phi_lift ≤ 1 - Real.cos (freqX0 * (z0 - r - R_bd)))
    (hcap_lift : (sq_scale_q * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_lift) / q_lo ≤ cap) :
    ∀ u ∈ periodDom, z0 ≤ |u| → T2 P r u ≤ cap ∧ T2 P r (u + periodL0) ≤ cap := by
  set q0_act := ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v
  have hq0_act_pos : 0 < q0_act := lt_of_lt_of_le hq_lo_pos hq0_ge
  have hdeltaHi_nn : 0 ≤ deltaHi := deltaHi_nonneg
  have hT2_on : ∀ v : ℝ, z0 ≤ |v| → |v| ≤ periodL0 - z0 → T2 P r v ≤ cap := fun v hv1 hv2 => by
    have hsm := parabolic_smooth_T2 P hr hRq_ge_r (by linarith only [hRq_le_bd, hRbd_z0r, hz0_hi, hr]) hq0_act_pos hq0_act_eq rfl hRq_sq
      (by linarith only [hRq_le_bd, hRbd_z0r]) hphilift_pos
      (fun t ht => le_trans hphilift_le (one_sub_cos_ge_symm_band (by linarith only [hRbd_z0r]) (by linarith only [hRq_le_bd, hRq_ge_r, hz0_hi, hr]) (by linarith only [ht.1, hRq_le_bd]) (by linarith only [ht.2, hRq_le_bd])))
      hv1 hv2
    have hnum : (Rq / r) * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_lift ≤
        sq_scale_q * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_lift := by
      have ht_nn : 0 ≤ (4 / 3 : ℝ) * targetM * r := mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le
      nlinarith only [hRq_div, ht_nn]
    exact le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum hq0_act_pos.le)
      (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsqq_nn (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)) (div_nonneg (div_nonneg hdeltaHi_nn (by norm_num)) hphilift_pos.le)) hq_lo_pos hq0_ge) hcap_lift))
  intro u hu hz
  have hu_abs : |u| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith only [hu.1], hu.2⟩
  refine ⟨hT2_on u hz (by linarith only [hu_abs, hz0_hi]), ?_⟩
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hz hu_abs
    have hp := T2_periodic P r (u - periodL0)
    rw [show u - periodL0 + period2L0 = u + periodL0 by unfold period2L0; ring] at hp
    rw [hp]
    exact hT2_on (u - periodL0) (by rw [abs_of_neg (by linarith only [hu_abs, periodL0_pos])]; linarith only [hu_abs, hz0_hi])
      (by rw [abs_of_neg (by linarith only [hu_abs, periodL0_pos])]; linarith only [hz])
  · rw [abs_of_neg hu0] at hz hu_abs
    exact hT2_on (u + periodL0) (by rw [abs_of_pos (by linarith only [hu_abs, periodL0_pos])]; linarith only [hu_abs, hz0_hi])
      (by rw [abs_of_pos (by linarith only [hu_abs, periodL0_pos])]; linarith only [hz])

theorem band_contradiction_dbl (P : DoubledDensity) {p w : List ℝ}
    {r z0 z_cut h a_lo g_lo g_hi u_hi U b a_star excess sq_scale R_bd guard q_lo sq_scale_q cap lam_c : ℝ}
    {R_test c_curv phi_05 phi_14 phi_in phi_lift phi_var eta_v p_tilde_max s0 F_ub : ℝ}
    (hmax : ∀ u, T1 P r u ≤ T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hq1_le_q0 : ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v ≤
                 ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v)
    (ha_lo : a_lo ≤ T1 P r 0)
    (hg_lo : g_lo ≤ max ((∫ v in periodDom, P.F1 v * trigKernel p v) - T1 P r 0) (u_hi - T1 P r 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel p v) - T1 P r 0) (u_hi - T1 P r 0) ≤ g_hi)
    (hp_len : p.length = 37) (hp_c_nn : ∀ j, 0 ≤ p.getD j 0)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_le1 : ∀ t, trigKernel p t ≤ 1)
    (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hp_s1 : ∀ t, |t| ≤ 7 / 50 → (44 : ℝ) / 100 ≤ trigKernel p t)
    (hp_s2 : ∀ t, |t| ≤ 9 / 40 → (95 : ℝ) / 1000 ≤ trigKernel p t)
    (hu_hi : p.getD 0 0 + ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ((capInt j : ℝ) / (capScale : ℝ)) ≤ u_hi)
    (hU : u_hi + p.getD 1 0 * ((capInt 1 : ℝ) / (capScale : ℝ)) ≤ U)
    (hw_len : w.length = 37) (hh_nn : 0 ≤ h) (hguard_pos : 0 < guard)
    (hguard_le : guard ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) + h * a_star)
    (hD_core : ∀ u ∈ periodDom, |u| ≤ r → trigKernel w u + h * tauR r u ≤ 0)
    (hD_mid : ∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r, trigKernel w u ≤ 1 - Real.cos (freqX0 * (u - v)))
    (hD_out : ∀ u ∈ periodDom, z_cut < |u| → trigKernel w u ≤ 0)
    (hr : 0 < r) (hr1 : r < 1) (hrL : r < periodL0 - 1) (hrz_cut : r < z_cut) (hz_cutL : z_cut < periodL0 / 2)
    (hgap_cut : 1 < periodL0 - z_cut - r)
    (hz0_lo : 2 * r < z0) (hz0_hi : z0 < periodL0 / 2)
    (hgap_rect : 1 < periodL0 / 2 + z0 - r) (hgap_rect2 : periodL0 / 2 + r < periodL0 - z0 + r)
    (hB_2r : paramB * (2 * r) ^ 2 < 1) (hB_m : paramB * (r + (1 / 20 : ℝ) / 2) ^ 2 < 1)
    (hlam_r : paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ lam_c) (hlam1 : lam_c ≤ 1)
    (ha_star_pos : 0 < a_star) (ha_star_le : a_star ≤ max a_lo (u_hi - g_hi))
    (hl1_1 : (3 / 2 : ℝ) * U / (1 - paramB * (2 * r) ^ 2) - a_star ≤ a_star * (1 - paramB * (2 * r) ^ 2))
    (hl1_2 : U / (1 - paramB * (r + (1 / 20 : ℝ) / 2) ^ 2) - a_star ≤ a_star * (1 - paramB * ((1 / 20 : ℝ)) ^ 2))
    (hex_ge : g_hi / (1 - paramB * r ^ 2) ≤ excess) (hsq_nn : 0 ≤ sq_scale) (hsq_ge : 1 + excess / a_star ≤ sq_scale ^ 2)
    (_hRbd_pos : 0 < R_bd) (hRbd_ge : r * sq_scale ≤ R_bd) (hRbd_z0 : z0 + R_bd < periodL0 - 1)
    (hRbd_smid : R_bd < 1 / 20) (hr_smid2 : 2 * r < 1 / 20) (hRbd_z0r : r + R_bd < z0)
    (hq_lo_pos : 0 < q_lo) (hq_lo_le : q_lo ≤ a_star - deltaHi / (2 * guard))
    (hsqq_nn : 0 ≤ sq_scale_q) (hsqq_ge : 1 + excess / q_lo ≤ sq_scale_q ^ 2) (hRbd_geq : r * sq_scale_q ≤ R_bd)
    (hphi05_pos : 0 < phi_05) (hphi05_le : phi_05 ≤ 1 - Real.cos (freqX0 * (1 / 20 - R_bd)))
    (hphi14_pos : 0 < phi_14) (hphi14_le : phi_14 ≤ 1 - Real.cos (freqX0 * (7 / 50 - R_bd)))
    (hphiin_pos : 0 < phi_in) (hphiin_le : phi_in ≤ 1 - Real.cos (freqX0 * (9 / 40 - R_bd)))
    (hphilift_pos : 0 < phi_lift) (hphilift_le : phi_lift ≤ 1 - Real.cos (freqX0 * (z0 - r - R_bd)))
    (hd05_ok : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_05) / a_star ≤ a_star * (44 / 100 : ℝ))
    (hd14_ok : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_14) / a_star ≤ max (a_star * (95 / 1000 : ℝ)) cap)
    (hcap_nn : 0 ≤ cap) (hcap_lt : cap < a_star)
    (hcap_in : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_in) / a_star ≤ cap)
    (hcap_lift : (sq_scale_q * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_lift) / q_lo ≤ cap)
    (hR_test : 0 < R_test) (hR_pi : freqX0 * R_test ≤ Real.pi / 2)
    (hc_pos : 0 < c_curv) (hc_le : c_curv ≤ (1 - Real.cos (freqX0 * R_test)) / R_test ^ 2) (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_var_pos : 0 < phi_var) (hzmin_pos : 0 < z0 - 2 * r - R_test)
    (hphi_var_le : phi_var ≤ 1 - Real.cos (freqX0 * (z0 - 2 * r - R_test)))
    (hdiam_ok : periodL0 / 2 - z0 + 4 * r ≤ periodL0 - R_test)
    (hdiam_pi : freqX0 * (periodL0 / 2 - z0 + 4 * r) < Real.pi)
    (heta0 : 0 < eta_v) (heta1 : eta_v < 1)
    (hp_tm_nn : 0 ≤ p_tilde_max) (hptm_le : p_tilde_max ≤ R_test * (2 * targetM) / q_lo)
    (hb_pos : 0 < b) (hb_le : b ≤ 1 - Real.cos (freqX0 * r)) (hb_le1 : b ≤ 1) (hr_pi : freqX0 * r ≤ Real.pi / 2)
    (hs0_lo : 0 ≤ s0) (hs0_hi : s0 ≤ b) (hF_nn : 0 ≤ F_ub)
    (hden_pos : 0 < 1 / b - p.getD 1 0 ^ 2)
    (hcert :
     let var_phi := (freqX0 ^ 2 / 2) * (r ^ 2 * excess / q_lo)
     let gamma0 := (q_lo / (2 * targetM)) ^ 2 / 3
     let c_err := (freqX0 ^ 2 / 2) * q_lo * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)
     let K_v := (1 - eta_v) * c_curv * gamma0
     let w_phi := var_phi + c_err ^ 2 / (4 * eta_v * c_curv * gamma0)
     let L := 1 / b
     let e := (4 / 3 : ℝ) * targetM * r
     let J := 1 - 2 * targetM + e - deltaHi / b
     let c_sq := ((u_hi - cap / 2) * p.getD 1 0) ^ 2 / (1 / b - p.getD 1 0 ^ 2)
     (b < K_v * p_tilde_max ^ 2 - w_phi) ∧
     (w_phi + 2 * s0 + b ≤ 2) ∧
     ((s0 + w_phi) * (1 - L * (2 * s0 - s0 ^ 2)) +
       (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * (b - s0) ≤ F_ub) ∧
     ((s0 + w_phi) * (1 - L * (2 * s0 - s0 ^ 2)) -
       (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * s0 ≤ F_ub) ∧
     (0 < (J - u_hi ^ 2 - c_sq) + (1 - lam_c) * u_hi * g_lo - (1 - u_hi) * cap - 4 * F_ub / K_v)) :
    False := by
  set a0 := T1 P r 0
  set M0 := ∫ v in periodDom, P.F1 v * trigKernel p v
  set C1 := ∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)
  set S1 := ∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)
  set c1 := Real.sqrt (C1 ^ 2 + S1 ^ 2)
  have hrL2 : r < periodL0 / 2 := by linarith only [hrL, periodL0_lt_two]
  have hBr : paramB * r ^ 2 < 1 := by nlinarith only [paramB_pos, sq_nonneg r, hB_2r]
  obtain ⟨ha_ge, ha0_pos, ha0_le_M0, hV1_le, hR_sq, hR_ge_r, hR_div, hR_le_bd⟩ :=
    band_R_setup P hr hrL2 hBr hp_nn hp_quad ha_lo hg_hi ha_star_pos ha_star_le hex_ge hsq_nn hsq_ge hRbd_ge
  have hM0_le : M0 ≤ u_hi + p.getD 1 0 * c1 := by
    have hk := kernel_conv_le P hp_len hp_c_nn 0
    simp only [sub_zero] at hk
    linarith only [hk, hu_hi]
  have hM_U : ∀ u0 : ℝ, ∫ v in periodDom, P.F1 v * trigKernel p (v - u0) ≤ U := fun u0 => by
    have hk := kernel_conv_le P hp_len hp_c_nn u0
    have hcap1 := cap_bound_at 1 (by omega) (by omega)
    have hmode1 := P.fourier_mode_cap 1 (by omega)
    simp only [Nat.cast_one, one_mul] at hmode1 hcap1
    have hc1_le : c1 ≤ (capInt 1 : ℝ) / (capScale : ℝ) := by
      rw [Real.sqrt_le_left hcap1.1]; exact le_trans hmode1 hcap1.2
    have hmul := mul_le_mul_of_nonneg_left hc1_le (hp_c_nn 1)
    linarith only [hk, hmul, hu_hi, hU]
  obtain ⟨hq0_ge, _hq0_act_pos, hV0_le, hq0_le_mass, hRq_sq, hRq_ge_r, hRq_div, hRq_le_bd, hq0_act_eq⟩ :=
    band_q0_setup P hw_len hr hrL2 hrz_cut hz_cutL hgap_cut hh_nn hguard_pos hguard_le
      hD_core hD_mid hD_out hq1_le_q0 ha_ge hV1_le hq_lo_pos hq_lo_le hsqq_nn hsqq_ge hRbd_geq
  have hmid := band_dbl_hmid P hcenter hp_nn hp_le1 hp_quad hp_s1 hp_s2 hM_U
    hr hz0_hi hB_2r hB_m ha_star_pos ha_ge hl1_1 hl1_2 hsq_nn hRbd_z0 hRbd_smid hr_smid2
    hR_ge_r hR_div hR_le_bd hR_sq hphi05_pos hphi05_le hphi14_pos hphi14_le hphiin_pos hphiin_le
    hd05_ok hd14_ok hcap_nn hcap_lt hcap_in
  have hlift := band_dbl_hlift P hr hz0_hi hRbd_z0 hRbd_z0r hq_lo_pos hq0_ge hq0_act_eq hsqq_nn
    hRq_ge_r hRq_div hRq_le_bd hRq_sq hphilift_pos hphilift_le hcap_lift
  have hcore := core_ub_dbl P hr hrL2 hBr hlam_r hp_nn hp_le1 hp_quad hcap_nn (by linarith only [hcap_lt, ha_ge]) hmax hmid hlift
  have hmaster := doubled_energy_master_ineq P hr hr1 hrL hz0_lo hz0_hi hgap_rect hgap_rect2
    hq_lo_pos hq0_le_mass hV0_le hR_test hR_pi hc_pos hc_le hc_ub hphi_var_pos hzmin_pos hphi_var_le
    hdiam_ok hdiam_pi heta0 heta1 hp_tm_nn hptm_le hb_pos hb_le hr_pi
    (lv := 1) le_rfl (by simpa using hb_le1) (by simp) hs0_lo hs0_hi hF_nn hcore
    hcert.1 hcert.2.1 hcert.2.2.1 hcert.2.2.2.1
  simp only [sub_self, zero_mul, add_zero] at hmaster
  have hgeff := geff_master_algebra ha0_pos.le (lt_of_lt_of_le hcap_lt ha_ge) (by linarith only [ha0_le_M0])
    (le_trans (div_nonneg (mul_nonneg paramB_pos.le (sq_nonneg r)) (by linarith only [hBr])) hlam_r) hlam1 (hp_c_nn 1) (Real.sqrt_nonneg _) hb_pos hden_pos hM0_le
  have hsq_c1 : c1 ^ 2 = C1 ^ 2 + S1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [hsq_c1] at hgeff
  have h1mlam_nn : 0 ≤ (1 - lam_c) * u_hi := mul_nonneg (by linarith only [hlam1]) (le_trans (by
    have h0 := hp_c_nn 0
    have hs : 0 ≤ ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ((capInt j : ℝ) / (capScale : ℝ)) :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hp_c_nn j) (cap_bound_at j (by simp only [Finset.mem_Icc] at hj; omega) (by simp only [Finset.mem_Icc] at hj; omega)).1
    linarith only [h0, hs]) hu_hi)
  have hg_mono : (1 - lam_c) * u_hi * g_lo ≤ (1 - lam_c) * u_hi * max (M0 - a0) (u_hi - a0) :=
    mul_le_mul_of_nonneg_left hg_lo h1mlam_nn
  dsimp only at hcert hmaster hgeff
  rw [← mul_div_assoc] at hmaster
  linarith only [hmaster, hgeff, hg_mono, hcert.2.2.2.2]

private lemma band_coarse_hout (P : DoubledDensity) {p : List ℝ}
    {r s_cut z0 a_star sq_scale R_bd cap phi_14 phi_in phi_z0 phi_edge R : ℝ}
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_le1 : ∀ t, trigKernel p t ≤ 1)
    (hp_s2 : ∀ t, |t| ≤ 9 / 40 → (95 : ℝ) / 1000 ≤ trigKernel p t)
    (hmid_s1 : ∀ u ∈ periodDom, s_cut < |u| → |u| ≤ 7 / 50 →
      T1 P r u ≤ T1 P r 0 * trigKernel p u + cap * (1 - trigKernel p u))
    (hr : 0 < r) (ha_star_pos : 0 < a_star) (ha_ge : a_star ≤ T1 P r 0)
    (hsq_nn : 0 ≤ sq_scale) (hRbd_pos : 0 < R_bd)
    (hRbd_14 : R_bd < 7 / 50) (hRbd_z0 : z0 + R_bd < periodL0 - 1) (hRbd_2L : 2 * R_bd < periodL0 / 2)
    (hz0_225 : (9 : ℝ) / 40 < z0)
    (hR_ge_r : r ≤ R) (hR_div : R / r ≤ sq_scale) (hR_le_bd : R ≤ R_bd)
    (hR_sq : R ^ 2 = r ^ 2 * (1 + (∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2) / (T1 P r 0 * r ^ 2)))
    (hphi14_pos : 0 < phi_14) (hphi14_le : phi_14 ≤ 1 - Real.cos (freqX0 * (7 / 50 - R_bd)))
    (hphiin_pos : 0 < phi_in) (hphiin_le : phi_in ≤ 1 - Real.cos (freqX0 * (9 / 40 - R_bd)))
    (hphiz0_pos : 0 < phi_z0) (hphiz0_le : phi_z0 ≤ 1 - Real.cos (freqX0 * (z0 - R_bd)))
    (hphiedge_pos : 0 < phi_edge) (hphiedge_le : phi_edge ≤ 1 + Real.cos (2 * freqX0 * R_bd))
    (h2wR_pi : 2 * freqX0 * R_bd ≤ Real.pi)
    (hd14_ok : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_14) / a_star ≤ max (a_star * (95 / 1000 : ℝ)) cap)
    (hcap_nn : 0 ≤ cap) (hcap_lt : cap < a_star)
    (hcap_in : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_in) / a_star ≤ cap)
    (hcap_mid : (sq_scale * (2 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_z0) / a_star ≤ cap)
    (hcap_edge : (sq_scale * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / phi_edge) / a_star ≤ cap) :
    ∀ u ∈ periodDom, s_cut < |u| → T1 P r u ≤ T1 P r 0 * trigKernel p u + cap * (1 - trigKernel p u) := by
  set a0 := T1 P r 0
  have ha0_pos : 0 < a0 := lt_of_lt_of_le ha_star_pos ha_ge
  have hdeltaHi_nn : 0 ≤ deltaHi := deltaHi_nonneg
  have hR_lt_half : R < periodL0 / 2 := by linarith only [hR_le_bd, hRbd_14, periodL0_gt_one]
  have hdw2 : ∀ t : ℝ, doubleWindow t ≤ 2 := fun t => by unfold doubleWindow; split_ifs <;> norm_num
  intro u hu hsu
  have hu_abs : |u| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith only [hu.1], hu.2⟩
  by_cases h1 : |u| ≤ 7 / 50
  · exact hmid_s1 u hu hsu h1
  · push Not at h1
    by_cases h2 : |u| ≤ 9 / 40
    · have hsm := parabolic_smooth_T1 P hr hR_ge_r hR_lt_half ha0_pos rfl hcenter rfl hR_sq
        (by linarith only [hR_le_bd, hRbd_14]) hphi14_pos zero_le_one
        (doubleWindow_le_one_on (by linarith only [hR_le_bd, hRbd_14]) (by linarith only [hR_le_bd, hRbd_14, periodL0_bracket.1]))
        (fun t ht => le_trans hphi14_le (one_sub_cos_ge_symm_band (by linarith only [hRbd_14]) (by linarith only [hRbd_pos, periodL0_bracket.1]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hR_le_bd, periodL0_bracket.1])))
        (by linarith only [hR_le_bd, hRbd_14, periodL0_gt_one]) h1.le h2
      have hnum : (R / r) * (1 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_14 ≤
          sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_14 := by
        have ht_nn : 0 ≤ (4 / 3 : ℝ) * targetM * r := mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le
        nlinarith only [hR_div, ht_nn]
      have hle_d14 : T1 P r u ≤ max (a0 * (95 / 1000 : ℝ)) cap :=
        le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
          (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsq_nn (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)) (div_nonneg (div_nonneg hdeltaHi_nn (by norm_num)) hphi14_pos.le)) ha_star_pos ha_ge)
            (le_trans hd14_ok (max_le_max_right cap (by linarith only [ha_ge])))))
      exact le_trans hle_d14 (max_pmin_cap_le hcap_nn (by linarith only [hcap_lt, ha_ge]) (hp_s2 u h2) (hp_nn u) (hp_le1 u))
    · push Not at h2
      have hle_cap : T1 P r u ≤ cap := by
        by_cases h3 : |u| ≤ z0
        · have hsm := parabolic_smooth_T1 P hr hR_ge_r hR_lt_half ha0_pos rfl hcenter rfl hR_sq
            (by linarith only [hR_le_bd, hRbd_14]) hphiin_pos zero_le_one
            (doubleWindow_le_one_on (by linarith only [hR_le_bd, hRbd_14]) (by linarith only [hR_le_bd, hRbd_z0]))
            (fun t ht => le_trans hphiin_le (one_sub_cos_ge_symm_band (by linarith only [hRbd_14]) (by linarith only [hRbd_pos, periodL0_bracket.1]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hR_le_bd, hRbd_z0, hRbd_pos])))
            (by linarith only [hR_le_bd, hRbd_z0, periodL0_lt_two]) h2.le h3
          have hnum : (R / r) * (1 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_in ≤
              sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_in := by
            have ht_nn : 0 ≤ (4 / 3 : ℝ) * targetM * r := mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le
            nlinarith only [hR_div, ht_nn]
          exact le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
            (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsq_nn (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)) (div_nonneg (div_nonneg hdeltaHi_nn (by norm_num)) hphiin_pos.le)) ha_star_pos ha_ge) hcap_in))
        · push Not at h3
          by_cases h4 : |u| ≤ periodL0 / 2 - R
          · have hsm := parabolic_smooth_T1 P hr hR_ge_r hR_lt_half ha0_pos rfl hcenter rfl hR_sq
              (by linarith only [hR_le_bd, hRbd_14, hz0_225]) hphiz0_pos (by norm_num) (fun t _ => hdw2 t)
              (fun t ht => le_trans hphiz0_le (one_sub_cos_ge_symm_band (by linarith only [hRbd_14, hz0_225]) (by linarith only [hRbd_z0, periodL0_lt_two, hRbd_pos]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hRbd_z0, periodL0_lt_two, hRbd_pos])))
              (by linarith only [hR_lt_half]) h3.le h4
            have hnum : (R / r) * (2 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_z0 ≤
                sq_scale * (2 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_z0 := by
              have ht_nn : 0 ≤ 2 * ((4 / 3 : ℝ) * targetM * r) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)
              nlinarith only [hR_div, ht_nn]
            exact le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
              (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsq_nn (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le))) (div_nonneg (div_nonneg hdeltaHi_nn (by norm_num)) hphiz0_pos.le)) ha_star_pos ha_ge) hcap_mid))
          · push Not at h4
            have hcos_edge : Real.cos (2 * freqX0 * R_bd) ≤ Real.cos (2 * freqX0 * R) :=
              Real.strictAntiOn_cos.antitoneOn
                ⟨mul_nonneg (mul_nonneg (by norm_num) freqX0_pos.le) (le_trans hr.le hR_ge_r),
                  by nlinarith only [freqX0_pos, hR_le_bd, h2wR_pi]⟩
                ⟨mul_nonneg (mul_nonneg (by norm_num) freqX0_pos.le) hRbd_pos.le, h2wR_pi⟩
                (by nlinarith only [freqX0_pos, hR_le_bd])
            have hsm := parabolic_smooth_T1_edge P hr hR_ge_r (by linarith only [hR_le_bd, hRbd_2L]) ha0_pos rfl hcenter rfl hR_sq
              hphiedge_pos (by linarith only [hphiedge_le, hcos_edge]) h4.le hu_abs
            have hnum : (R / r) * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / phi_edge ≤
                sq_scale * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / phi_edge := by
              have ht_nn : 0 ≤ 2 * ((4 / 3 : ℝ) * targetM * r) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le)
              nlinarith only [hR_div, ht_nn]
            exact le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
              (le_trans (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hsq_nn (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) targetM_pos.le) hr.le))) (div_nonneg hdeltaHi_nn hphiedge_pos.le)) ha_star_pos ha_ge) hcap_edge))
      nlinarith only [hle_cap, hp_nn u, hp_le1 u, hcap_lt, ha_ge]

theorem band_contradiction_coarse (P : DoubledDensity) {p : List ℝ}
    {r s_cut z0 a_lo g_lo g_hi u_hi b a_star excess sq_scale R_bd cap lam_c : ℝ}
    {phi_14 phi_in phi_z0 phi_edge : ℝ}
    (hmax : ∀ u, T1 P r u ≤ T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (ha_lo : a_lo ≤ T1 P r 0)
    (hg_lo : g_lo ≤ max ((∫ v in periodDom, P.F1 v * trigKernel p v) - T1 P r 0) (u_hi - T1 P r 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel p v) - T1 P r 0) (u_hi - T1 P r 0) ≤ g_hi)
    (hp_len : p.length = 37) (hp_c_nn : ∀ j, 0 ≤ p.getD j 0)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_le1 : ∀ t, trigKernel p t ≤ 1)
    (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hp_s2 : ∀ t, |t| ≤ 9 / 40 → (95 : ℝ) / 1000 ≤ trigKernel p t)
    (hu_hi : p.getD 0 0 + ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ((capInt j : ℝ) / (capScale : ℝ)) ≤ u_hi)
    (hmid_s1 : ∀ u ∈ periodDom, s_cut < |u| → |u| ≤ 7 / 50 →
      T1 P r u ≤ T1 P r 0 * trigKernel p u + cap * (1 - trigKernel p u))
    (hr : 0 < r) (hr1 : r < 1) (hrL : r < periodL0 - 1) (hrs : r ≤ s_cut) (hBs : paramB * s_cut ^ 2 < 1)
    (hlam_r : paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ lam_c)
    (hlam_s : paramB * s_cut ^ 2 / (1 - paramB * s_cut ^ 2) ≤ lam_c) (hlam1 : lam_c ≤ 1)
    (ha_star_pos : 0 < a_star) (ha_star_le : a_star ≤ max a_lo (u_hi - g_hi))
    (hex_ge : g_hi / (1 - paramB * r ^ 2) ≤ excess) (hsq_nn : 0 ≤ sq_scale) (hsq_ge : 1 + excess / a_star ≤ sq_scale ^ 2)
    (hRbd_pos : 0 < R_bd) (hRbd_ge : r * sq_scale ≤ R_bd)
    (hRbd_14 : R_bd < 7 / 50) (hRbd_z0 : z0 + R_bd < periodL0 - 1) (hRbd_2L : 2 * R_bd < periodL0 / 2)
    (hz0_225 : (9 : ℝ) / 40 < z0)
    (hphi14_pos : 0 < phi_14) (hphi14_le : phi_14 ≤ 1 - Real.cos (freqX0 * (7 / 50 - R_bd)))
    (hphiin_pos : 0 < phi_in) (hphiin_le : phi_in ≤ 1 - Real.cos (freqX0 * (9 / 40 - R_bd)))
    (hphiz0_pos : 0 < phi_z0) (hphiz0_le : phi_z0 ≤ 1 - Real.cos (freqX0 * (z0 - R_bd)))
    (hphiedge_pos : 0 < phi_edge) (hphiedge_le : phi_edge ≤ 1 + Real.cos (2 * freqX0 * R_bd))
    (h2wR_pi : 2 * freqX0 * R_bd ≤ Real.pi)
    (hd14_ok : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_14) / a_star ≤ max (a_star * (95 / 1000 : ℝ)) cap)
    (hcap_nn : 0 ≤ cap) (hcap_lt : cap < a_star)
    (hcap_in : (sq_scale * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_in) / a_star ≤ cap)
    (hcap_mid : (sq_scale * (2 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_z0) / a_star ≤ cap)
    (hcap_edge : (sq_scale * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / phi_edge) / a_star ≤ cap)
    (hb_pos : 0 < b) (hb_le : b ≤ 1 - Real.cos (freqX0 * r)) (hr_pi : freqX0 * r ≤ Real.pi / 2)
    (hden_pos : 0 < 1 / b - p.getD 1 0 ^ 2)
    (hmg :
      let e := (4 / 3 : ℝ) * targetM * r
      let J := 1 - 2 * targetM + e - deltaHi / b
      let c_sq := ((u_hi - cap / 2) * p.getD 1 0) ^ 2 / (1 / b - p.getD 1 0 ^ 2)
      0 < (J - u_hi ^ 2 - c_sq) + (1 - lam_c) * u_hi * g_lo - (1 - u_hi) * cap) :
    False := by
  set a0 := T1 P r 0
  set M0 := ∫ v in periodDom, P.F1 v * trigKernel p v
  set C1 := ∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)
  set S1 := ∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)
  set c1 := Real.sqrt (C1 ^ 2 + S1 ^ 2)
  have hrL2 : r < periodL0 / 2 := by linarith only [hrL, periodL0_lt_two]
  have hBr : paramB * r ^ 2 < 1 := by
    have : r ^ 2 ≤ s_cut ^ 2 := sq_le_sq' (by linarith only [hr, hrs]) hrs
    nlinarith only [paramB_pos, this, hBs]
  obtain ⟨ha_ge, ha0_pos, ha0_le_M0, _hV1_le, hR_sq, hR_ge_r, hR_div, hR_le_bd⟩ :=
    band_R_setup P hr hrL2 hBr hp_nn hp_quad ha_lo hg_hi ha_star_pos ha_star_le hex_ge hsq_nn hsq_ge hRbd_ge
  have hM0_le : M0 ≤ u_hi + p.getD 1 0 * c1 := by
    have hk := kernel_conv_le P hp_len hp_c_nn 0
    simp only [sub_zero] at hk; linarith only [hk, hu_hi]
  have hout := band_coarse_hout P hcenter hp_nn hp_le1 hp_s2 hmid_s1 hr ha_star_pos ha_ge hsq_nn
    hRbd_pos hRbd_14 hRbd_z0 hRbd_2L hz0_225 hR_ge_r hR_div hR_le_bd hR_sq
    hphi14_pos hphi14_le hphiin_pos hphiin_le hphiz0_pos hphiz0_le hphiedge_pos hphiedge_le h2wR_pi
    hd14_ok hcap_nn hcap_lt hcap_in hcap_mid hcap_edge
  have hcore := core_ub_coarse P hr hrL2 hrs hBs hlam_r hlam_s hp_nn hp_le1 hp_quad hcap_nn (by linarith only [hcap_lt, ha_ge]) hmax hout
  have hlo := energy_lower_simple P hr hr1 hrL hb_pos hb_le hr_pi
  have hgeff := geff_master_algebra ha0_pos.le (lt_of_lt_of_le hcap_lt ha_ge) (by linarith only [ha0_le_M0])
    (le_trans (div_nonneg (mul_nonneg paramB_pos.le (sq_nonneg r)) (by linarith only [hBr])) hlam_r) hlam1 (hp_c_nn 1) (Real.sqrt_nonneg _) hb_pos hden_pos hM0_le
  have hsq_c1 : c1 ^ 2 = C1 ^ 2 + S1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [hsq_c1] at hgeff
  have h1mlam_nn : 0 ≤ (1 - lam_c) * u_hi := mul_nonneg (by linarith only [hlam1]) (le_trans (by
    have h0 := hp_c_nn 0
    have hs : 0 ≤ ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ((capInt j : ℝ) / (capScale : ℝ)) :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hp_c_nn j) (cap_bound_at j (by simp only [Finset.mem_Icc] at hj; omega) (by simp only [Finset.mem_Icc] at hj; omega)).1
    linarith only [h0, hs]) hu_hi)
  have hg_mono : (1 - lam_c) * u_hi * g_lo ≤ (1 - lam_c) * u_hi * max (M0 - a0) (u_hi - a0) :=
    mul_le_mul_of_nonneg_left hg_lo h1mlam_nn
  dsimp only at hmg hcore hlo hgeff
  linarith only [hcore, hlo, hgeff, hg_mono, hmg]

end AutocorrelationC1c
