module

public import AutocorrelationC1c.DoubledLift

@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory


theorem rect_cos_form_le (P : DoubledDensity) {X Y : Set ℝ}
    (_hX_m : MeasurableSet X) (_hY_m : MeasurableSet Y)
    (hX_sub : X ⊆ period2Dom) (hY_sub : Y ⊆ period2Dom)
    {L : ℝ} (hL : 0 ≤ L) (hpX : 0 < ∫ x in X, P.F2 x) (hpY : 0 < ∫ y in Y, P.F2 y) :
    let pX := ∫ x in X, P.F2 x
    let pY := ∫ y in Y, P.F2 y
    let CX := ∫ x in X, P.F2 x * Real.cos (freqX0 * x)
    let SX := ∫ x in X, P.F2 x * Real.sin (freqX0 * x)
    let CY := ∫ y in Y, P.F2 y * Real.cos (freqX0 * y)
    let SY := ∫ y in Y, P.F2 y * Real.sin (freqX0 * y)
    let sX := 1 - Real.sqrt (CX ^ 2 + SX ^ 2) / pX
    let sY := 1 - Real.sqrt (CY ^ 2 + SY ^ 2) / pY
    ∫ x in X, P.F2 x * (∫ y in Y, P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) ≤
      pX * pY * (1 - L * (sX + sY - sX * sY)) := by
  intro pX pY CX SX CY SY sX sY
  have hX_int : IntegrableOn P.F2 X := P.F2_int.mono_set hX_sub
  have hY_int : IntegrableOn P.F2 Y := P.F2_int.mono_set hY_sub
  have hYc : IntegrableOn (fun y => P.F2 y * Real.cos (freqX0 * y)) Y :=
    hY_int.mono' (P.F2_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y)]; nlinarith [P.F2_nn y, Real.abs_cos_le_one (freqX0 * y)]
  have hYs : IntegrableOn (fun y => P.F2 y * Real.sin (freqX0 * y)) Y :=
    hY_int.mono' (P.F2_meas.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y)]; nlinarith [P.F2_nn y, Real.abs_sin_le_one (freqX0 * y)]
  have hXc : IntegrableOn (fun x => P.F2 x * Real.cos (freqX0 * x)) X :=
    hX_int.mono' (P.F2_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_cos_le_one (freqX0 * x)]
  have hXs : IntegrableOn (fun x => P.F2 x * Real.sin (freqX0 * x)) X :=
    hX_int.mono' (P.F2_meas.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_sin_le_one (freqX0 * x)]
  have hinner : ∀ x : ℝ, ∫ y in Y, P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x)))) =
      (1 - L) * pY + L * (Real.cos (freqX0 * x) * CY + Real.sin (freqX0 * x) * SY) := fun x => by
    have h12 : IntegrableOn (fun y => (1 - L) * P.F2 y + (L * Real.cos (freqX0 * x)) * (P.F2 y * Real.cos (freqX0 * y))) Y :=
      (hY_int.const_mul _).add (hYc.const_mul _)
    rw [show (fun y => P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) =
      (fun y => ((1 - L) * P.F2 y + (L * Real.cos (freqX0 * x)) * (P.F2 y * Real.cos (freqX0 * y))) +
                (L * Real.sin (freqX0 * x)) * (P.F2 y * Real.sin (freqX0 * y))) by
        ext y; rw [mul_sub freqX0, Real.cos_sub]; ring,
      integral_add h12 (hYs.const_mul _),
      integral_add (hY_int.const_mul _) (hYc.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [pY, CY, SY]; ring
  simp_rw [hinner]
  have hx12 : IntegrableOn (fun x => ((1 - L) * pY) * P.F2 x + (L * CY) * (P.F2 x * Real.cos (freqX0 * x))) X :=
    (hX_int.const_mul _).add (hXc.const_mul _)
  rw [show (fun x => P.F2 x * ((1 - L) * pY + L * (Real.cos (freqX0 * x) * CY + Real.sin (freqX0 * x) * SY))) =
    (fun x => (((1 - L) * pY) * P.F2 x + (L * CY) * (P.F2 x * Real.cos (freqX0 * x))) +
              (L * SY) * (P.F2 x * Real.sin (freqX0 * x))) by ext x; ring,
    integral_add hx12 (hXs.const_mul _),
    integral_add (hX_int.const_mul _) (hXc.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hcs : CX * CY + SX * SY ≤ Real.sqrt (CX ^ 2 + SX ^ 2) * Real.sqrt (CY ^ 2 + SY ^ 2) := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity : 0 ≤ CX ^ 2 + SX ^ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (CX * SY - SX * CY)])
  have hpX' : pX ≠ 0 := hpX.ne'
  have hpY' : pY ≠ 0 := hpY.ne'
  have hid : pX * pY * (1 - L * (sX + sY - sX * sY)) =
      (1 - L) * pX * pY + L * (Real.sqrt (CX ^ 2 + SX ^ 2) * Real.sqrt (CY ^ 2 + SY ^ 2)) := by
    dsimp only [sX, sY]; field_simp [hpX', hpY']; ring
  rw [hid]
  have h1 := mul_le_mul_of_nonneg_left hcs hL
  dsimp only [pX, CX, SX]; linarith

theorem phase_spread_mem_unit (P : DoubledDensity) {I : Set ℝ} (hI_m : MeasurableSet I)
    (hI_sub : I ⊆ period2Dom) (hp : 0 < ∫ x in I, P.F2 x) :
    let pI := ∫ x in I, P.F2 x
    let CI := ∫ x in I, P.F2 x * Real.cos (freqX0 * x)
    let SI := ∫ x in I, P.F2 x * Real.sin (freqX0 * x)
    let sI := 1 - Real.sqrt (CI ^ 2 + SI ^ 2) / pI
    0 ≤ sI ∧ sI ≤ 1 := by
  intro pI CI SI sI
  have hI_int : IntegrableOn P.F2 I := P.F2_int.mono_set hI_sub
  have hR_le_p : Real.sqrt (CI ^ 2 + SI ^ 2) ≤ pI := by
    by_cases hR0 : Real.sqrt (CI ^ 2 + SI ^ 2) = 0
    · rw [hR0]; exact hp.le
    · have hR_pos : 0 < Real.sqrt (CI ^ 2 + SI ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      set R := Real.sqrt (CI ^ 2 + SI ^ 2)
      have hR2 : R ^ 2 = CI ^ 2 + SI ^ 2 := Real.sq_sqrt (by positivity)
      have hIc : IntegrableOn (fun x => P.F2 x * Real.cos (freqX0 * x)) I :=
        hI_int.mono' (P.F2_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
          ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_cos_le_one (freqX0 * x)]
      have hIs : IntegrableOn (fun x => P.F2 x * Real.sin (freqX0 * x)) I :=
        hI_int.mono' (P.F2_meas.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
          ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_sin_le_one (freqX0 * x)]
      have hlin : R = ∫ x in I, P.F2 x * ((CI / R) * Real.cos (freqX0 * x) + (SI / R) * Real.sin (freqX0 * x)) := by
        rw [show (fun x => P.F2 x * ((CI / R) * Real.cos (freqX0 * x) + (SI / R) * Real.sin (freqX0 * x))) =
          (fun x => (CI / R) * (P.F2 x * Real.cos (freqX0 * x)) + (SI / R) * (P.F2 x * Real.sin (freqX0 * x))) by ext x; ring,
          integral_add (hIc.const_mul _) (hIs.const_mul _), integral_const_mul, integral_const_mul]
        dsimp only [CI, SI]; field_simp [hR_pos.ne']; linarith
      rw [hlin]
      refine setIntegral_mono_on (IntegrableOn.congr_fun ((hIc.const_mul (CI / R)).add (hIs.const_mul (SI / R))) (fun x _ => by dsimp only [Pi.add_apply]; ring) hI_m)
        hI_int hI_m fun x _ => ?_
      have hunit : ((CI / R) * Real.cos (freqX0 * x) + (SI / R) * Real.sin (freqX0 * x)) ^ 2 ≤ 1 := by
        have hsc := Real.sin_sq_add_cos_sq (freqX0 * x)
        have hcs1 : ((CI / R) ^ 2 + (SI / R) ^ 2) = 1 := by field_simp [hR_pos.ne']; linarith
        nlinarith [sq_nonneg ((CI / R) * Real.sin (freqX0 * x) - (SI / R) * Real.cos (freqX0 * x))]
      have hle1 : (CI / R) * Real.cos (freqX0 * x) + (SI / R) * Real.sin (freqX0 * x) ≤ 1 := by nlinarith
      nlinarith [P.F2_nn x]
  dsimp only [sI]
  exact ⟨by have := (div_le_one hp).mpr hR_le_p; linarith,
         by have : 0 ≤ Real.sqrt (CI ^ 2 + SI ^ 2) / pI := div_nonneg (Real.sqrt_nonneg _) hp.le; linarith⟩

theorem phi_ge_on_band {z_min phi_var t : ℝ} (hz0 : 0 < z_min) (hzL : z_min ≤ periodL0 / 2)
    (hphi : phi_var ≤ 1 - Real.cos (freqX0 * z_min))
    (ht_lo : z_min ≤ |t|) (ht_hi : |t| ≤ periodL0 - z_min) :
    phi_var ≤ 1 - Real.cos (freqX0 * t) := by
  have hcos_eq : Real.cos (freqX0 * t) = Real.cos (freqX0 * |t|) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.cos_neg]
  rw [hcos_eq]
  have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
  have hA_lo : freqX0 * z_min ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left hzL freqX0_pos.le
    rw [← mul_div_assoc, hx0L] at this; linarith
  have hlo : freqX0 * z_min ≤ freqX0 * |t| := mul_le_mul_of_nonneg_left ht_lo freqX0_pos.le
  have hhi : freqX0 * |t| ≤ 2 * Real.pi - freqX0 * z_min := by
    have := mul_le_mul_of_nonneg_left ht_hi freqX0_pos.le; rw [mul_sub, hx0L] at this; exact this
  have hcos_le : Real.cos (freqX0 * |t|) ≤ Real.cos (freqX0 * z_min) := by
    by_cases hpi : freqX0 * |t| ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg freqX0_pos.le hz0.le, hA_lo⟩
        ⟨by linarith [mul_pos freqX0_pos hz0], hpi⟩ hlo
    · push Not at hpi
      have hsym : Real.cos (freqX0 * |t|) = Real.cos (2 * Real.pi - freqX0 * |t|) := by
        rw [show 2 * Real.pi - freqX0 * |t| = -(freqX0 * |t|) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
      rw [hsym]
      have hA_nn : 0 ≤ freqX0 * z_min := mul_nonneg freqX0_pos.le hz0.le
      exact Real.strictAntiOn_cos.antitoneOn ⟨hA_nn, hA_lo⟩
        ⟨by linarith [hhi, hA_nn], by linarith [hpi]⟩ (by linarith [hhi])
  linarith

theorem single_rect_bound (P : DoubledDensity) {X Y : Set ℝ}
    (hX_m : MeasurableSet X) (hY_m : MeasurableSet Y)
    (hX_sub : X ⊆ period2Dom) (hY_sub : Y ⊆ period2Dom)
    {r q0 V0 R_test c_curv phi_var eta_v p_tilde_max b lv s0 s_cap F_ub : ℝ}
    (hr : 0 < r) (hrL : r < periodL0 / 2)
    (hq0_pos : 0 < q0) (hq0_le : q0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v)
    (hV0_le : ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2 ≤ V0)
    (hR_test : 0 < R_test) (hR_pi : freqX0 * R_test ≤ Real.pi / 2)
    (hc_pos : 0 < c_curv) (hc_le : c_curv ≤ (1 - Real.cos (freqX0 * R_test)) / R_test ^ 2)
    (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_pos : 0 < phi_var) (heta0 : 0 < eta_v) (heta1 : eta_v < 1)
    (hp_tm_nn : 0 ≤ p_tilde_max) (hptm_le : p_tilde_max ≤ R_test * (2 * targetM) / q0)
    (hb_pos : 0 < b) (hlv_ge1 : 1 ≤ lv) (hblv_le1 : b / lv ≤ 1)
    (hscap_eq : s_cap = b / lv) (hs0_lo : 0 ≤ s0) (hs0_hi : s0 ≤ s_cap) (hF_nn : 0 ≤ F_ub)
    {HX HY : Set ℝ} (hHX_m : MeasurableSet HX) (hHY_m : MeasurableSet HY)
    (hHX_half : HX ⊆ Set.Ioc 0 periodL0 ∨ HX ⊆ Set.Ioc (-periodL0) 0)
    (hHY_half : HY ⊆ Set.Ioc 0 periodL0 ∨ HY ⊆ Set.Ioc (-periodL0) 0)
    (hHX_supp : ∀ x ∈ X, ∀ v ∈ Set.Icc (-r) r, x - v ∈ HX)
    (hHY_supp : ∀ y ∈ Y, ∀ v ∈ Set.Icc (-r) r, y - v ∈ HY)
    (hHX_phi : ∀ t ∈ HX, phi_var ≤ 1 - Real.cos (freqX0 * t))
    (hHY_phi : ∀ t ∈ HY, phi_var ≤ 1 - Real.cos (freqX0 * t))
    {aX bX aY bY : ℝ} (habX : aX ≤ bX) (habY : aY ≤ bY)
    (hHX_Icc : HX ⊆ Set.Icc aX bX) (hHY_Icc : HY ⊆ Set.Icc aY bY)
    (hdiamX : bX - aX ≤ periodL0 - R_test) (hdiamY : bY - aY ≤ periodL0 - R_test)
    (hdiamX_pi : freqX0 * (bX - aX) < Real.pi) (hdiamY_pi : freqX0 * (bY - aY) < Real.pi) :
    let var_phi := (freqX0 ^ 2 / 2) * (V0 / q0)
    let gamma0 := (q0 / (2 * targetM)) ^ 2 / 3
    let c_err := (freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)
    let K_v := (1 - eta_v) * c_curv * gamma0
    let w_phi := var_phi + c_err ^ 2 / (4 * eta_v * c_curv * gamma0)
    let L := lv / b
    (b < K_v * p_tilde_max ^ 2 - w_phi) →
    (w_phi + 2 * s0 + s_cap ≤ 2) →
    ((s0 + w_phi) * (1 - L * (2 * s0 - s0 ^ 2)) +
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * (s_cap - s0) ≤ F_ub) →
    ((s0 + w_phi) * (1 - L * (2 * s0 - s0 ^ 2)) -
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * s0 ≤ F_ub) →
    ∫ x in X, P.F2 x * (∫ y in Y, P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) ≤ F_ub / K_v := by
  intro var_phi gamma0 c_err K_v w_phi L hptm_big hw_ok hF_pos hF_neg
  have hK_pos : 0 < K_v := by
    have htm := targetM_pos
    have h1e : 0 < 1 - eta_v := by linarith
    dsimp only [K_v, gamma0]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  set pX := ∫ x in X, P.F2 x
  set pY := ∫ y in Y, P.F2 y
  have hpX_nn : 0 ≤ pX := integral_nonneg fun x => P.F2_nn x
  have hpY_nn : 0 ≤ pY := integral_nonneg fun y => P.F2_nn y
  by_cases hzero : pX = 0 ∨ pY = 0
  ·
    have h0 : ∫ x in X, P.F2 x * (∫ y in Y, P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) = 0 := by
      rcases hzero with hx0 | hy0
      · have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => P.F2_nn x) (P.F2_int.mono_set hX_sub)).mp hx0
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx; simp [hx]
      · have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y => P.F2_nn y) (P.F2_int.mono_set hY_sub)).mp hy0
        refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
        have hinner0 : ∫ y in Y, P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x)))) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with y hy; simp [hy]
        dsimp only [Pi.zero_apply]; rw [hinner0, mul_zero]
    rw [h0]; exact div_nonneg hF_nn hK_pos.le
  · push Not at hzero
    have hpX_pos : 0 < pX := lt_of_le_of_ne hpX_nn (Ne.symm hzero.1)
    have hpY_pos : 0 < pY := lt_of_le_of_ne hpY_nn (Ne.symm hzero.2)
    refine le_trans (rect_cos_form_le P hX_m hY_m hX_sub hY_sub hL_pos.le hpX_pos hpY_pos) ?_
    have hsX_u := phase_spread_mem_unit P hX_m hX_sub hpX_pos
    have hsY_u := phase_spread_mem_unit P hY_m hY_sub hpY_pos
    have hscap_inv : s_cap = 1 / L := by rw [hscap_eq]; dsimp only [L]; field_simp [hb_pos.ne', (show 0 < lv by linarith).ne']
    have hscap_le_b : s_cap ≤ b := by
      rw [hscap_eq]; exact div_le_self hb_pos.le hlv_ge1
    refine amgm_rect_quad (w := w_phi) hpX_pos.le hpY_pos.le hsX_u.1 hsX_u.2 hsY_u.1 hsY_u.2 hK_pos hL_pos hF_nn hscap_inv
      (by rw [hscap_eq]; exact hblv_le1) ?_ ?_ ?_
    · intro hsX_lt
      exact interval_phase_bathtub_bound P hX_m hX_sub hr hrL hq0_pos hq0_le hV0_le hR_test hR_pi hc_pos hc_le hc_ub
        hphi_pos heta0 heta1 hp_tm_nn hptm_le hb_pos hHX_m hHX_half hHX_supp hHX_phi habX hHX_Icc hdiamX hdiamX_pi hpX_pos
        hptm_big (lt_of_lt_of_le hsX_lt hscap_le_b)
    · intro hsY_lt
      exact interval_phase_bathtub_bound P hY_m hY_sub hr hrL hq0_pos hq0_le hV0_le hR_test hR_pi hc_pos hc_le hc_ub
        hphi_pos heta0 heta1 hp_tm_nn hptm_le hb_pos hHY_m hHY_half hHY_supp hHY_phi habY hHY_Icc hdiamY hdiamY_pi hpY_pos
        hptm_big (lt_of_lt_of_le hsY_lt hscap_le_b)
    · intro s hs0 hs1
      have hcb := cubic_rect_bound (w := w_phi) (s0 := s0) hL_pos.le hs0_lo hs0_hi hs0 hs1 hw_ok
      dsimp only at hcb
      have hmax : max ((1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * (s_cap - s0))
          (-(1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * s0) ≤
          F_ub - (s0 + w_phi) * (1 - L * (2 * s0 - s0 ^ 2)) :=
        max_le (by linarith [hF_pos]) (by linarith [hF_neg])
      linarith

theorem T1_eq_T2_add_shift (P : DoubledDensity) {r : ℝ} (hr : 0 < r) (hrL : r < periodL0 / 2) (u : ℝ) :
    T1 P r u = T2 P r u + T2 P r (u + periodL0) := by
  have hm : Measurable (fun v => P.F2 v * tauPer r (v - u)) :=
    P.F2_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))
  have hp : Function.Periodic (fun v => P.F2 v * tauPer r (v - u)) period2L0 := fun v => by
    dsimp only; rw [P.F2_per v]
    have h2 : tauPer r (v + period2L0 - u) = tauPer r (v - u) := by
      unfold period2L0; rw [show v + 2 * periodL0 - u = (v - u + periodL0) + periodL0 by ring, tauPer_per, tauPer_per]
    rw [h2]
  have hi : IntegrableOn (fun v => P.F2 v * tauPer r (v - u)) period2Dom :=
    P.F2_int.mono' hm.aestronglyMeasurable <| ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tauPer_nonneg r _)]
      nlinarith [P.F2_nn v, tauPer_le_one hr (v - u)]
  have h1 : T1 P r u = ∫ v in period2Dom, P.F2 v * tauPer r (v - u) := by
    rw [(setIntegral_period2Dom_fold hm hp hi).2.2]
    unfold T1; refine setIntegral_congr_fun periodDom_meas fun v _ => ?_
    rw [show v + periodL0 - u = (v - u) + periodL0 by ring, tauPer_per]; unfold DoubledDensity.F1; ring
  have hsplit_tau : ∀ t : ℝ, tauPer r t = tau2Per r t + tau2Per r (t - periodL0) := fun t => by
    set w := wrap2 t
    have hw := wrap2_mem t
    have h2a : tau2Per r t = tauR r w := rfl
    have h2b : tau2Per r (t - periodL0) = tauR r (wrap2 (w - periodL0)) := by
      let k : ℤ := Int.ceil ((t - periodL0) / period2L0)
      have ht : t - periodL0 = (w - periodL0) + (k : ℝ) * period2L0 := by dsimp only [w, wrap2]; linarith
      unfold tau2Per; rw [ht, wrap2_add_int]
    have h1a : tauPer r t = tauR r (wrap1 w) := by
      let k : ℤ := Int.ceil ((t - periodL0) / period2L0)
      have ht : t = w + ((2 * k : ℤ) : ℝ) * periodL0 := by dsimp only [w, wrap2, k]; unfold period2L0; push_cast; linarith
      unfold tauPer; rw [ht, wrap1_add_int]
    rw [h1a, h2a, h2b]
    by_cases hmid : w ∈ periodDom
    · rw [wrap1_eq_self hmid]
      have hge : r ≤ |wrap2 (w - periodL0)| := by
        by_cases hw0 : 0 < w
        · have hm : w - periodL0 ∈ period2Dom := ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
          rw [wrap2_eq_self hm, abs_of_neg (by linarith [hmid.2])]; linarith [hmid.2]
        · push Not at hw0
          have hm : w + periodL0 ∈ period2Dom := ⟨by linarith [hmid.1], by linarith⟩
          have hw2 : wrap2 (w - periodL0) = w + periodL0 := by
            rw [show w - periodL0 = (w + periodL0) + ((-1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring,
              wrap2_add_int, wrap2_eq_self hm]
          rw [hw2, abs_of_pos (by linarith [hmid.1])]; linarith [hmid.1]
      rw [tauR_eq_zero_of_abs_ge hr hge, add_zero]
    · by_cases hw_pos : 0 < w
      · have hgt : periodL0 / 2 < w := by
          simp only [periodDom, Set.mem_Ioc, not_and_or, not_lt, not_le] at hmid
          rcases hmid with h | h
          · linarith [periodL0_pos]
          · exact h
        have hm1 : w - periodL0 ∈ periodDom := ⟨by linarith, by linarith [hw.2]⟩
        have hm2 : w - periodL0 ∈ period2Dom := ⟨by linarith [hm1.1, periodL0_pos], by linarith [hm1.2, periodL0_pos]⟩
        have hw1 : wrap1 w = w - periodL0 := by
          conv_lhs => rw [show w = (w - periodL0) + periodL0 by ring]
          rw [wrap1_periodic, wrap1_eq_self hm1]
        rw [hw1, wrap2_eq_self hm2, tauR_eq_zero_of_abs_ge hr (t := w) (by rw [abs_of_pos hw_pos]; linarith), zero_add]
      · push Not at hw_pos
        have hlt : w ≤ -periodL0 / 2 := by
          simp only [periodDom, Set.mem_Ioc, not_and_or, not_lt, not_le] at hmid
          rcases hmid with h | h
          · exact h
          · linarith [periodL0_pos]
        have hm1 : w + periodL0 ∈ periodDom := ⟨by linarith [hw.1], by linarith⟩
        have hm2 : w + periodL0 ∈ period2Dom := ⟨by linarith [hm1.1, periodL0_pos], by linarith [hm1.2, periodL0_pos]⟩
        have hw1 : wrap1 w = w + periodL0 := by rw [← wrap1_periodic w, wrap1_eq_self hm1]
        have hw2 : wrap2 (w - periodL0) = w + periodL0 := by
          rw [show w - periodL0 = (w + periodL0) + ((-1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring,
            wrap2_add_int, wrap2_eq_self hm2]
        rw [hw1, hw2, tauR_eq_zero_of_abs_ge hr (t := w) (by rw [abs_of_nonpos hw_pos]; linarith), zero_add]
  have hi1 : IntegrableOn (fun v => P.F2 v * tau2Per r (v - u)) period2Dom :=
    P.F2_int.mono' (P.F2_meas.mul ((tau2Per_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tau2Per_nonneg r _)]; nlinarith [P.F2_nn v, tau2Per_le_one hr (v - u)]
  have hi2 : IntegrableOn (fun v => P.F2 v * tau2Per r (v - (u + periodL0))) period2Dom :=
    P.F2_int.mono' (P.F2_meas.mul ((tau2Per_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tau2Per_nonneg r _)]; nlinarith [P.F2_nn v, tau2Per_le_one hr (v - (u + periodL0))]
  rw [h1]; unfold T2; rw [← integral_add hi1 hi2]
  refine setIntegral_congr_fun period2Dom_meas fun v _ => ?_
  rw [hsplit_tau (v - u), show v - u - periodL0 = v - (u + periodL0) by ring]; ring

theorem rect_fubini_period2 (P : DoubledDensity) {X Y : Set ℝ}
    (hX_m : MeasurableSet X) (hY_m : MeasurableSet Y)
    (hX_sub : X ⊆ period2Dom) (hY_sub : Y ⊆ period2Dom)
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_per : Function.Periodic ψ period2L0)
    (hψ_bd : ∃ C : ℝ, ∀ t, |ψ t| ≤ C) :
    let hXY : ℝ → ℝ := fun t => ∫ x in X, P.F2 x * Y.indicator P.F2 (wrap2 (x + t))
    IntegrableOn hXY period2Dom ∧
    ∫ t in period2Dom, hXY t * ψ t = ∫ x in X, P.F2 x * (∫ y in Y, P.F2 y * ψ (y - x)) := by
  intro hXY
  obtain ⟨C, hC⟩ := hψ_bd
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hprod_base : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * Y.indicator P.F2 (wrap2 (p.1 + p.2))) (X ×ˢ period2Dom) := by
    have hm : Measurable (fun p : ℝ × ℝ => P.F2 p.1 * Y.indicator P.F2 (wrap2 (p.1 + p.2))) :=
      (P.F2_meas.comp measurable_fst).mul ((P.F2_meas.indicator hY_m).comp (wrap2_meas.comp (measurable_fst.add measurable_snd)))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, integrable_prod_iff hm.aestronglyMeasurable]
    have hinner : ∀ x : ℝ, IntegrableOn (fun t => Y.indicator P.F2 (wrap2 (x + t))) period2Dom ∧
        ∫ t in period2Dom, Y.indicator P.F2 (wrap2 (x + t)) = ∫ y in Y, P.F2 y := fun x => by
      let g : ℝ → ℝ := fun u => Y.indicator P.F2 (wrap2 u)
      have hg_m : Measurable g := (P.F2_meas.indicator hY_m).comp wrap2_meas
      have hg_per : Function.Periodic g period2L0 := fun u => by dsimp only [g]; rw [wrap2_periodic u]
      have hg_int : IntegrableOn g period2Dom :=
        P.F2_int.mono' hg_m.aestronglyMeasurable <| (ae_restrict_iff' period2Dom_meas).mpr (ae_of_all _ fun u hu => by
          dsimp only [g]; rw [wrap2_eq_self hu, Real.norm_eq_abs]
          by_cases h : u ∈ Y <;> simp [h, abs_of_nonneg (P.F2_nn u), P.F2_nn u])
      have hsh := setIntegral_period2Dom_shift hg_m hg_per hg_int x
      have heq_fn : (fun t => Y.indicator P.F2 (wrap2 (x + t))) = fun t => g (t + x) := by ext t; dsimp only [g]; rw [add_comm]
      rw [heq_fn]
      refine ⟨hsh.1, ?_⟩
      rw [hsh.2]
      conv_rhs => rw [← Set.inter_eq_right.mpr hY_sub, ← setIntegral_indicator hY_m]
      refine setIntegral_congr_fun period2Dom_meas fun u hu => by dsimp only [g]; rw [wrap2_eq_self hu]
    refine ⟨ae_of_all _ fun x => (hinner x).1.const_mul (P.F2 x), ?_⟩
    have hnorm : (fun x => ∫ t in period2Dom, ‖P.F2 x * Y.indicator P.F2 (wrap2 (x + t))‖) =
        fun x => P.F2 x * ∫ y in Y, P.F2 y := by
      ext x
      have h1 : (fun t => ‖P.F2 x * Y.indicator P.F2 (wrap2 (x + t))‖) =
          fun t => P.F2 x * Y.indicator P.F2 (wrap2 (x + t)) := by
        ext t; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x),
          abs_of_nonneg (Set.indicator_nonneg (fun u _ => P.F2_nn u) _)]
      rw [h1, integral_const_mul, (hinner x).2]
    rw [hnorm]; exact (P.F2_int.mono_set hX_sub).mul_const _
  have hhXY_int : IntegrableOn hXY period2Dom := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_base
    unfold IntegrableOn
    exact hprod_base.integral_prod_right
  refine ⟨hhXY_int, ?_⟩
  have hprod_ψ : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * Y.indicator P.F2 (wrap2 (p.1 + p.2)) * ψ p.2) (X ×ˢ period2Dom) := by
    have hm : Measurable (fun p : ℝ × ℝ => P.F2 p.1 * Y.indicator P.F2 (wrap2 (p.1 + p.2)) * ψ p.2) :=
      ((P.F2_meas.comp measurable_fst).mul ((P.F2_meas.indicator hY_m).comp (wrap2_meas.comp (measurable_fst.add measurable_snd)))).mul
        (hψ_m.comp measurable_snd)
    refine (hprod_base.const_mul C).mono' hm.aestronglyMeasurable <| ae_of_all _ fun p => by
      have hnn : 0 ≤ P.F2 p.1 * Y.indicator P.F2 (wrap2 (p.1 + p.2)) :=
        mul_nonneg (P.F2_nn p.1) (Set.indicator_nonneg (fun u _ => P.F2_nn u) _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      nlinarith [hC p.2]
  have hLHS : ∫ t in period2Dom, hXY t * ψ t =
      ∫ t in period2Dom, ∫ x in X, P.F2 x * Y.indicator P.F2 (wrap2 (x + t)) * ψ t := by
    refine setIntegral_congr_fun period2Dom_meas fun t _ => by dsimp only [hXY]; rw [← integral_mul_const]
  rw [hLHS]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_ψ
  rw [← integral_integral_swap hprod_ψ]
  refine setIntegral_congr_fun hX_m fun x _ => ?_
  rw [show (fun t => P.F2 x * Y.indicator P.F2 (wrap2 (x + t)) * ψ t) =
    (fun t => P.F2 x * (Y.indicator P.F2 (wrap2 (x + t)) * ψ t)) by ext t; ring, integral_const_mul]
  congr 1
  let g : ℝ → ℝ := fun u => Y.indicator P.F2 (wrap2 u) * ψ (u - x)
  have hg_m : Measurable g :=
    ((P.F2_meas.indicator hY_m).comp wrap2_meas).mul (hψ_m.comp (measurable_id.sub measurable_const))
  have hg_per : Function.Periodic g period2L0 := fun u => by
    dsimp only [g]; rw [wrap2_periodic u, show u + period2L0 - x = (u - x) + period2L0 by ring, hψ_per]
  have hg_int : IntegrableOn g period2Dom :=
    (P.F2_int.const_mul C).mono' hg_m.aestronglyMeasurable <| (ae_restrict_iff' period2Dom_meas).mpr (ae_of_all _ fun u hu => by
      dsimp only [g]; rw [wrap2_eq_self hu, Real.norm_eq_abs, abs_mul]
      by_cases h : u ∈ Y
      · simp only [Set.indicator_of_mem h, abs_of_nonneg (P.F2_nn u)]; nlinarith [P.F2_nn u, hC (u - x)]
      · simp only [Set.indicator_of_notMem h, abs_zero, zero_mul]; exact mul_nonneg hC_nn (P.F2_nn u))
  have hsh := (setIntegral_period2Dom_shift hg_m hg_per hg_int x).2
  have heq1 : (fun t => Y.indicator P.F2 (wrap2 (x + t)) * ψ t) = fun t => g (t + x) := by
    ext t; dsimp only [g]; rw [add_comm x t, add_sub_cancel_right]
  rw [heq1, hsh]
  conv_rhs => rw [← Set.inter_eq_right.mpr hY_sub, ← setIntegral_indicator hY_m]
  refine setIntegral_congr_fun period2Dom_meas fun y hy => by
    dsimp only [g]; rw [wrap2_eq_self hy]; by_cases h : y ∈ Y <;> simp [h]

private lemma four_rect_hgap_pos_neg (P : DoubledDensity) {X1 Y1 X2 Y2 X3 Y3 X4 Y4 : Set ℝ}
    (hX1_m : MeasurableSet X1) (hY1_m : MeasurableSet Y1)
    (hX2_m : MeasurableSet X2) (hY2_m : MeasurableSet Y2)
    (hX3_m : MeasurableSet X3) (hY3_m : MeasurableSet Y3)
    (hX4_m : MeasurableSet X4) (hY4_m : MeasurableSet Y4)
    (hX1_sub : X1 ⊆ period2Dom) (hY1_sub : Y1 ⊆ period2Dom)
    (hX2_sub : X2 ⊆ period2Dom) (hY2_sub : Y2 ⊆ period2Dom)
    (hX3_sub : X3 ⊆ period2Dom) (hY3_sub : Y3 ⊆ period2Dom)
    (hX4_sub : X4 ⊆ period2Dom) (hY4_sub : Y4 ⊆ period2Dom)
    (hd12 : Disjoint X1 X2) (hd13 : Disjoint X1 X3) (hd14 : Disjoint X1 X4)
    (hd23 : Disjoint X2 X3) (hd24 : Disjoint X2 X4) (hd34 : Disjoint X3 X4) :
    let h1 : ℝ → ℝ := fun t => ∫ x in X1, P.F2 x * Y1.indicator P.F2 (wrap2 (x + t))
    let h2 : ℝ → ℝ := fun t => ∫ x in X2, P.F2 x * Y2.indicator P.F2 (wrap2 (x + t))
    let h3 : ℝ → ℝ := fun t => ∫ x in X3, P.F2 x * Y3.indicator P.F2 (wrap2 (x + t))
    let h4 : ℝ → ℝ := fun t => ∫ x in X4, P.F2 x * Y4.indicator P.F2 (wrap2 (x + t))
    let H_sub : ℝ → ℝ := fun t => h1 t + h2 t + h3 t + h4 t
    let gap := period2Dom \ Set.Ioc (-1 : ℝ) 1
    Measurable H_sub ∧ (∀ t, 0 ≤ H_sub t) ∧ (∀ᵐ t ∂(volume.restrict gap), H_sub t ≤ P.H2 t) := by
  intro h1 h2 h3 h4 H_sub gap
  have hgap_m : MeasurableSet gap := period2Dom_meas.diff measurableSet_Ioc
  have hh_meas : ∀ (X Y : Set ℝ), MeasurableSet X → MeasurableSet Y →
      Measurable (fun t => ∫ x in X, P.F2 x * Y.indicator P.F2 (wrap2 (x + t))) := fun X Y _ hYm =>
    (show Measurable (Function.uncurry fun t x => P.F2 x * Y.indicator P.F2 (wrap2 (x + t))) from
      (P.F2_meas.comp measurable_snd).mul ((P.F2_meas.indicator hYm).comp (wrap2_meas.comp (measurable_snd.add measurable_fst)))).stronglyMeasurable.integral_prod_right.measurable
  have hHs_m : Measurable H_sub :=
    (((hh_meas X1 Y1 hX1_m hY1_m).add (hh_meas X2 Y2 hX2_m hY2_m)).add (hh_meas X3 Y3 hX3_m hY3_m)).add (hh_meas X4 Y4 hX4_m hY4_m)
  have hh_nn : ∀ (X Y : Set ℝ) (t : ℝ), 0 ≤ ∫ x in X, P.F2 x * Y.indicator P.F2 (wrap2 (x + t)) := fun X Y t =>
    integral_nonneg fun x => mul_nonneg (P.F2_nn x) (Set.indicator_nonneg (fun u _ => P.F2_nn u) _)
  have hHs_nn : ∀ t, 0 ≤ H_sub t := fun t => add_nonneg (add_nonneg (add_nonneg (hh_nn X1 Y1 t) (hh_nn X2 Y2 t)) (hh_nn X3 Y3 t)) (hh_nn X4 Y4 t)
  refine ⟨hHs_m, hHs_nn, ?_⟩
  have hA_le : ∀ A : Set ℝ, MeasurableSet A → A ⊆ gap → ∫ t in A, H_sub t ≤ ∫ t in A, P.G2 t := fun A hA_m hA_sub => by
    classical
    let ψ : ℝ → ℝ := fun t => if wrap2 t ∈ A then 1 else 0
    have hψ_m : Measurable ψ := Measurable.ite (wrap2_meas hA_m) measurable_const measurable_const
    have hψ_per : Function.Periodic ψ period2L0 := fun t => by dsimp only [ψ]; rw [wrap2_periodic t]
    have hψ_bd : ∃ C : ℝ, ∀ t, |ψ t| ≤ C := ⟨1, fun t => by dsimp only [ψ]; split_ifs <;> norm_num⟩
    have hA_dom : A ⊆ period2Dom := hA_sub.trans Set.sdiff_subset
    have hf1 := rect_fubini_period2 P hX1_m hY1_m hX1_sub hY1_sub hψ_m hψ_per hψ_bd
    have hf2 := rect_fubini_period2 P hX2_m hY2_m hX2_sub hY2_sub hψ_m hψ_per hψ_bd
    have hf3 := rect_fubini_period2 P hX3_m hY3_m hX3_sub hY3_sub hψ_m hψ_per hψ_bd
    have hf4 := rect_fubini_period2 P hX4_m hY4_m hX4_sub hY4_sub hψ_m hψ_per hψ_bd
    have hG2_eq : ∫ t in A, P.G2 t = ∫ x in period2Dom, P.F2 x * (∫ y in period2Dom, P.F2 y * ψ (y - x)) := by
      rw [← P.bilinear_corr2 ψ hψ_m hψ_per hψ_bd]
      rw [show ∫ t in A, P.G2 t = ∫ t in period2Dom, A.indicator P.G2 t by
        rw [setIntegral_indicator hA_m, Set.inter_eq_right.mpr hA_dom]]
      refine setIntegral_congr_fun period2Dom_meas fun t ht => by dsimp only [ψ]; rw [wrap2_eq_self ht]; by_cases h : t ∈ A <;> simp [h]
    have hHs_eq : ∫ t in A, H_sub t = ∫ t in period2Dom, H_sub t * ψ t := by
      rw [show ∫ t in A, H_sub t = ∫ t in period2Dom, A.indicator H_sub t by
        rw [setIntegral_indicator hA_m, Set.inter_eq_right.mpr hA_dom]]
      refine setIntegral_congr_fun period2Dom_meas fun t ht => by dsimp only [ψ]; rw [wrap2_eq_self ht]; by_cases h : t ∈ A <;> simp [h]
    have hhψ_int : ∀ (f : ℝ → ℝ), Measurable f → (∀ t, 0 ≤ f t) → IntegrableOn f period2Dom → IntegrableOn (fun t => f t * ψ t) period2Dom :=
      fun f hfm hfnn hfi => hfi.mono' (hfm.mul hψ_m).aestronglyMeasurable <| ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfnn t)]
        dsimp only [ψ]; split_ifs <;> simp [hfnn t]
    rw [hHs_eq, hG2_eq]
    have i1 := hhψ_int h1 (hh_meas X1 Y1 hX1_m hY1_m) (hh_nn X1 Y1) hf1.1
    have i2 := hhψ_int h2 (hh_meas X2 Y2 hX2_m hY2_m) (hh_nn X2 Y2) hf2.1
    have i3 := hhψ_int h3 (hh_meas X3 Y3 hX3_m hY3_m) (hh_nn X3 Y3) hf3.1
    have i4 := hhψ_int h4 (hh_meas X4 Y4 hX4_m hY4_m) (hh_nn X4 Y4) hf4.1
    have i12 : IntegrableOn (fun t => h1 t * ψ t + h2 t * ψ t) period2Dom := i1.add i2
    have i123 : IntegrableOn (fun t => (h1 t * ψ t + h2 t * ψ t) + h3 t * ψ t) period2Dom := i12.add i3
    have hsum_eq : ∫ t in period2Dom, H_sub t * ψ t =
        (∫ t in period2Dom, h1 t * ψ t) + (∫ t in period2Dom, h2 t * ψ t) +
        (∫ t in period2Dom, h3 t * ψ t) + (∫ t in period2Dom, h4 t * ψ t) := by
      rw [show (fun t => H_sub t * ψ t) = (fun t => ((h1 t * ψ t + h2 t * ψ t) + h3 t * ψ t) + h4 t * ψ t) by ext t; dsimp only [H_sub]; ring,
        integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    rw [hsum_eq, hf1.2, hf2.2, hf3.2, hf4.2]
    let K : ℝ → ℝ := fun x => P.F2 x * ∫ y in period2Dom, P.F2 y * ψ (y - x)
    have hK_int : IntegrableOn K period2Dom := by
      have hF2_p : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * (P.F2 p.2 * ψ (p.2 - p.1))) (period2Dom ×ˢ period2Dom) := by
        have hm : Measurable (fun p : ℝ × ℝ => P.F2 p.1 * (P.F2 p.2 * ψ (p.2 - p.1))) :=
          (P.F2_meas.comp measurable_fst).mul ((P.F2_meas.comp measurable_snd).mul (hψ_m.comp (measurable_snd.sub measurable_fst)))
        have hprod : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * P.F2 p.2) (period2Dom ×ˢ period2Dom) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact P.F2_int.mul_prod P.F2_int
        exact hprod.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F2_nn p.1), abs_of_nonneg (P.F2_nn p.2)]
          dsimp only [ψ]; split_ifs <;> simp [mul_nonneg (P.F2_nn p.1) (P.F2_nn p.2)])
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF2_p
      unfold IntegrableOn
      simpa [K, integral_const_mul] using hF2_p.integral_prod_left
    have hK_nn : ∀ x, 0 ≤ K x := fun x => mul_nonneg (P.F2_nn x) (integral_nonneg fun y => mul_nonneg (P.F2_nn y) (by dsimp only [ψ]; split_ifs <;> norm_num))
    have hmono_rect : ∀ (X Y : Set ℝ), MeasurableSet X → X ⊆ period2Dom → Y ⊆ period2Dom →
        ∫ x in X, P.F2 x * (∫ y in Y, P.F2 y * ψ (y - x)) ≤ ∫ x in X, K x := fun X Y hXm hXs hYs => by
      have hi_X : IntegrableOn (fun x => P.F2 x * ∫ y in Y, P.F2 y * ψ (y - x)) X :=
        (hK_int.mono_set hXs).mono' (P.F2_meas.mul (by
          have hm : Measurable (Function.uncurry fun x y : ℝ => P.F2 y * ψ (y - x)) :=
            (P.F2_meas.comp measurable_snd).mul (hψ_m.comp (measurable_snd.sub measurable_fst))
          exact hm.stronglyMeasurable.integral_prod_right.measurable)).aestronglyMeasurable (ae_of_all _ fun x => by
            have hnn_in : 0 ≤ ∫ y in Y, P.F2 y * ψ (y - x) := integral_nonneg fun y => mul_nonneg (P.F2_nn y) (by dsimp only [ψ]; split_ifs <;> norm_num)
            have hle_in : ∫ y in Y, P.F2 y * ψ (y - x) ≤ ∫ y in period2Dom, P.F2 y * ψ (y - x) :=
              setIntegral_mono_set (P.F2_int.mono' (P.F2_meas.mul (hψ_m.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
                ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y)]; dsimp only [ψ]; split_ifs <;> simp [P.F2_nn y])
                (ae_of_all _ fun y => mul_nonneg (P.F2_nn y) (by dsimp only [ψ]; split_ifs <;> norm_num)) (subset_ae_le hYs)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x), abs_of_nonneg hnn_in]
            exact mul_le_mul_of_nonneg_left hle_in (P.F2_nn x))
      refine setIntegral_mono_on hi_X (hK_int.mono_set hXs) hXm fun x _ => mul_le_mul_of_nonneg_left ?_ (P.F2_nn x)
      exact setIntegral_mono_set (P.F2_int.mono' (P.F2_meas.mul (hψ_m.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y)]; dsimp only [ψ]; split_ifs <;> simp [P.F2_nn y])
        (ae_of_all _ fun y => mul_nonneg (P.F2_nn y) (by dsimp only [ψ]; split_ifs <;> norm_num)) (subset_ae_le hYs)
    have hU : X1 ∪ X2 ∪ X3 ∪ X4 ⊆ period2Dom := Set.union_subset (Set.union_subset (Set.union_subset hX1_sub hX2_sub) hX3_sub) hX4_sub
    calc (∫ x in X1, P.F2 x * ∫ y in Y1, P.F2 y * ψ (y - x)) + (∫ x in X2, P.F2 x * ∫ y in Y2, P.F2 y * ψ (y - x)) +
         (∫ x in X3, P.F2 x * ∫ y in Y3, P.F2 y * ψ (y - x)) + (∫ x in X4, P.F2 x * ∫ y in Y4, P.F2 y * ψ (y - x))
        ≤ (∫ x in X1, K x) + (∫ x in X2, K x) + (∫ x in X3, K x) + (∫ x in X4, K x) := by
          linarith [hmono_rect X1 Y1 hX1_m hX1_sub hY1_sub, hmono_rect X2 Y2 hX2_m hX2_sub hY2_sub,
            hmono_rect X3 Y3 hX3_m hX3_sub hY3_sub, hmono_rect X4 Y4 hX4_m hX4_sub hY4_sub]
      _ = ∫ x in X1 ∪ X2 ∪ X3 ∪ X4, K x := by
          rw [← setIntegral_union hd12 hX2_m (hK_int.mono_set hX1_sub) (hK_int.mono_set hX2_sub),
            ← setIntegral_union (Disjoint.union_left hd13 hd23) hX3_m (hK_int.mono_set (Set.union_subset hX1_sub hX2_sub)) (hK_int.mono_set hX3_sub),
            ← setIntegral_union (Disjoint.union_left (Disjoint.union_left hd14 hd24) hd34) hX4_m
              (hK_int.mono_set (Set.union_subset (Set.union_subset hX1_sub hX2_sub) hX3_sub)) (hK_int.mono_set hX4_sub)]
      _ ≤ ∫ x in period2Dom, K x := setIntegral_mono_set hK_int (ae_of_all _ hK_nn) (subset_ae_le hU)
  have hHs_int_dom : IntegrableOn H_sub period2Dom := by
    have f1 := (rect_fubini_period2 P hX1_m hY1_m hX1_sub hY1_sub (ψ := fun _ => (1 : ℝ)) measurable_const (fun _ => rfl) ⟨1, fun _ => by norm_num⟩).1
    have f2 := (rect_fubini_period2 P hX2_m hY2_m hX2_sub hY2_sub (ψ := fun _ => (1 : ℝ)) measurable_const (fun _ => rfl) ⟨1, fun _ => by norm_num⟩).1
    have f3 := (rect_fubini_period2 P hX3_m hY3_m hX3_sub hY3_sub (ψ := fun _ => (1 : ℝ)) measurable_const (fun _ => rfl) ⟨1, fun _ => by norm_num⟩).1
    have f4 := (rect_fubini_period2 P hX4_m hY4_m hX4_sub hY4_sub (ψ := fun _ => (1 : ℝ)) measurable_const (fun _ => rfl) ⟨1, fun _ => by norm_num⟩).1
    exact ((f1.add f2).add f3).add f4
  have hle_G2 : ∀ᵐ t ∂(volume.restrict gap), H_sub t ≤ P.G2 t := by
    set Bad := {t ∈ gap | P.G2 t < H_sub t}
    have hBad_m : MeasurableSet Bad := hgap_m.inter (measurableSet_lt P.G2_meas hHs_m)
    have hBad_sub : Bad ⊆ gap := fun _ ht => ht.1
    have hle := hA_le Bad hBad_m hBad_sub
    have hdiff_zero : ∫ t in Bad, (H_sub t - P.G2 t) = 0 :=
      le_antisymm (by rw [integral_sub (hHs_int_dom.mono_set (hBad_sub.trans Set.sdiff_subset)) (P.G2_int.mono_set (hBad_sub.trans Set.sdiff_subset))]; linarith)
        (setIntegral_nonneg hBad_m fun t ht => by linarith [ht.2])
    have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hBad_m).mpr (ae_of_all _ fun t ht => by dsimp only [Pi.sub_apply, Pi.zero_apply]; linarith [ht.2]))
      ((hHs_int_dom.mono_set (hBad_sub.trans Set.sdiff_subset)).sub (P.G2_int.mono_set (hBad_sub.trans Set.sdiff_subset)))).mp hdiff_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hBad_m] at hae_zero
    rw [ae_restrict_iff' hgap_m]
    filter_upwards [hae_zero] with t ht hmem
    by_contra hlt; push Not at hlt; have h0 := ht ⟨hmem, hlt⟩; dsimp only [Pi.sub_apply, Pi.zero_apply] at h0; linarith
  have hae_G2 : ∀ᵐ t ∂(volume.restrict gap), P.G2 t = targetM * win2 t + P.H2 t :=
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset P.H2_ae_eq
  have hae_ne : ∀ᵐ t ∂(volume.restrict gap), t ≠ -1 :=
    ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem hgap_m, hle_G2, hae_G2, hae_ne] with t ⟨ht_dom, ht_not⟩ h1 h2 hne
  have hgt1 : ¬ |t| ≤ 1 := by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht_not
    intro h; rcases abs_le.mp h with ⟨ha, hb⟩
    rcases ht_not with hc | hd
    · exact hne (le_antisymm hc ha)
    · linarith
  have hw0 : win2 t = 0 := by rw [win2_eq_on_dom ht_dom]; simp only [hgt1, ↓reduceIte]
  rw [hw0, mul_zero, zero_add] at h2
  linarith

private lemma four_rect_gap_eq_sum (P : DoubledDensity) {X1 Y1 X2 Y2 X3 Y3 X4 Y4 : Set ℝ}
    (hX1_m : MeasurableSet X1) (hY1_m : MeasurableSet Y1)
    (hX2_m : MeasurableSet X2) (hY2_m : MeasurableSet Y2)
    (hX3_m : MeasurableSet X3) (hY3_m : MeasurableSet Y3)
    (hX4_m : MeasurableSet X4) (hY4_m : MeasurableSet Y4)
    (hX1_sub : X1 ⊆ period2Dom) (hY1_sub : Y1 ⊆ period2Dom)
    (hX2_sub : X2 ⊆ period2Dom) (hY2_sub : Y2 ⊆ period2Dom)
    (hX3_sub : X3 ⊆ period2Dom) (hY3_sub : Y3 ⊆ period2Dom)
    (hX4_sub : X4 ⊆ period2Dom) (hY4_sub : Y4 ⊆ period2Dom)
    (hgap1 : ∀ x ∈ X1, ∀ y ∈ Y1, 1 < |wrap2 (y - x)|)
    (hgap2 : ∀ x ∈ X2, ∀ y ∈ Y2, 1 < |wrap2 (y - x)|)
    (hgap3 : ∀ x ∈ X3, ∀ y ∈ Y3, 1 < |wrap2 (y - x)|)
    (hgap4 : ∀ x ∈ X4, ∀ y ∈ Y4, 1 < |wrap2 (y - x)|)
    (ψ : ℝ → ℝ) (hψ_m : Measurable ψ) (hψ_per : Function.Periodic ψ period2L0) (hψ_bd : ∃ C : ℝ, ∀ t, |ψ t| ≤ C) :
    let h1 : ℝ → ℝ := fun t => ∫ x in X1, P.F2 x * Y1.indicator P.F2 (wrap2 (x + t))
    let h2 : ℝ → ℝ := fun t => ∫ x in X2, P.F2 x * Y2.indicator P.F2 (wrap2 (x + t))
    let h3 : ℝ → ℝ := fun t => ∫ x in X3, P.F2 x * Y3.indicator P.F2 (wrap2 (x + t))
    let h4 : ℝ → ℝ := fun t => ∫ x in X4, P.F2 x * Y4.indicator P.F2 (wrap2 (x + t))
    ∫ t in period2Dom \ Set.Ioc (-1 : ℝ) 1, (h1 t + h2 t + h3 t + h4 t) * ψ t =
      (∫ x in X1, P.F2 x * ∫ y in Y1, P.F2 y * ψ (y - x)) +
      (∫ x in X2, P.F2 x * ∫ y in Y2, P.F2 y * ψ (y - x)) +
      (∫ x in X3, P.F2 x * ∫ y in Y3, P.F2 y * ψ (y - x)) +
      (∫ x in X4, P.F2 x * ∫ y in Y4, P.F2 y * ψ (y - x)) := by
  intro h1 h2 h3 h4
  let H_sub : ℝ → ℝ := fun t => h1 t + h2 t + h3 t + h4 t
  let gap := period2Dom \ Set.Ioc (-1 : ℝ) 1
  have hgap_m : MeasurableSet gap := period2Dom_meas.diff measurableSet_Ioc
  have hh_meas : ∀ (X Y : Set ℝ), MeasurableSet X → MeasurableSet Y →
      Measurable (fun t => ∫ x in X, P.F2 x * Y.indicator P.F2 (wrap2 (x + t))) := fun X Y _ hYm =>
    (show Measurable (Function.uncurry fun t x => P.F2 x * Y.indicator P.F2 (wrap2 (x + t))) from
      (P.F2_meas.comp measurable_snd).mul ((P.F2_meas.indicator hYm).comp (wrap2_meas.comp (measurable_snd.add measurable_fst)))).stronglyMeasurable.integral_prod_right.measurable
  have hh_nn : ∀ (X Y : Set ℝ) (t : ℝ), 0 ≤ ∫ x in X, P.F2 x * Y.indicator P.F2 (wrap2 (x + t)) := fun X Y t =>
    integral_nonneg fun x => mul_nonneg (P.F2_nn x) (Set.indicator_nonneg (fun u _ => P.F2_nn u) _)
  have hh_core0 : ∀ (X Y : Set ℝ), (∀ x ∈ X, ∀ y ∈ Y, 1 < |wrap2 (y - x)|) →
      ∀ t ∈ Set.Ioc (-1 : ℝ) 1, ∫ x in X, P.F2 x * Y.indicator P.F2 (wrap2 (x + t)) = 0 := fun X Y hgp t ht => by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hnot : wrap2 (x + t) ∉ Y := fun hmem => by
      have h1' := hgp x hx (wrap2 (x + t)) hmem
      have hsub : wrap2 (wrap2 (x + t) - x) = t := by
        let k : ℤ := Int.ceil (((x + t) - periodL0) / period2L0)
        have heq : wrap2 (x + t) - x = t + ((-k : ℤ) : ℝ) * period2L0 := by unfold wrap2; dsimp only [k]; push_cast; ring
        rw [heq, wrap2_add_int, wrap2_eq_self ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩]
      rw [hsub] at h1'
      linarith [abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩]
    simp [hnot]
  obtain ⟨C, hC⟩ := hψ_bd
  have hf1 := rect_fubini_period2 P hX1_m hY1_m hX1_sub hY1_sub hψ_m hψ_per ⟨C, hC⟩
  have hf2 := rect_fubini_period2 P hX2_m hY2_m hX2_sub hY2_sub hψ_m hψ_per ⟨C, hC⟩
  have hf3 := rect_fubini_period2 P hX3_m hY3_m hX3_sub hY3_sub hψ_m hψ_per ⟨C, hC⟩
  have hf4 := rect_fubini_period2 P hX4_m hY4_m hX4_sub hY4_sub hψ_m hψ_per ⟨C, hC⟩
  have hhψ_i : ∀ (f : ℝ → ℝ), Measurable f → (∀ t, 0 ≤ f t) → IntegrableOn f period2Dom → IntegrableOn (fun t => f t * ψ t) period2Dom :=
    fun f hfm hfnn hfi => (hfi.const_mul C).mono' (hfm.mul hψ_m).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfnn t)]
      nlinarith [hfnn t, hC t]
  have i1 := hhψ_i h1 (hh_meas X1 Y1 hX1_m hY1_m) (hh_nn X1 Y1) hf1.1
  have i2 := hhψ_i h2 (hh_meas X2 Y2 hX2_m hY2_m) (hh_nn X2 Y2) hf2.1
  have i3 := hhψ_i h3 (hh_meas X3 Y3 hX3_m hY3_m) (hh_nn X3 Y3) hf3.1
  have i4 := hhψ_i h4 (hh_meas X4 Y4 hX4_m hY4_m) (hh_nn X4 Y4) hf4.1
  have hsub_core : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun t ht =>
    ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
  have hHs_core0 : ∀ t ∈ Set.Ioc (-1 : ℝ) 1, H_sub t = 0 := fun t ht => by
    dsimp only [H_sub, h1, h2, h3, h4]
    rw [hh_core0 X1 Y1 hgap1 t ht, hh_core0 X2 Y2 hgap2 t ht, hh_core0 X3 Y3 hgap3 t ht, hh_core0 X4 Y4 hgap4 t ht]; ring
  have hHs_ψ_int : IntegrableOn (fun t => H_sub t * ψ t) period2Dom := by
    rw [show (fun t => H_sub t * ψ t) = (fun t => ((h1 t * ψ t + h2 t * ψ t) + h3 t * ψ t) + h4 t * ψ t) by ext t; dsimp only [H_sub]; ring]
    exact ((i1.add i2).add i3).add i4
  have hdom_eq_gap : ∫ t in period2Dom, H_sub t * ψ t = ∫ t in gap, H_sub t * ψ t := by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_core]
    rw [setIntegral_union disjoint_sdiff_self_right hgap_m (hHs_ψ_int.mono_set hsub_core) (hHs_ψ_int.mono_set Set.sdiff_subset)]
    have hz : ∫ t in Set.Ioc (-1 : ℝ) 1, H_sub t * ψ t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hHs_core0 t ht, zero_mul]
    rw [hz, zero_add]
  have i12 : IntegrableOn (fun t => h1 t * ψ t + h2 t * ψ t) period2Dom := i1.add i2
  have i123 : IntegrableOn (fun t => (h1 t * ψ t + h2 t * ψ t) + h3 t * ψ t) period2Dom := i12.add i3
  rw [← hdom_eq_gap,
    show (fun t => H_sub t * ψ t) = (fun t => ((h1 t * ψ t + h2 t * ψ t) + h3 t * ψ t) + h4 t * ψ t) by ext t; dsimp only [H_sub]; ring,
    integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    hf1.2, hf2.2, hf3.2, hf4.2]

private lemma four_rect_icross_eval (P : DoubledDensity) {r z0 : ℝ}
    (hr : 0 < r) (hz0_lo : 2 * r < z0) (hz0_hi : z0 < periodL0 / 2)
    (hgap1 : ∀ x ∈ Set.Icc z0 (periodL0 / 2), ∀ y ∈ Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r), 1 < |wrap2 (y - x)|)
    (hgap2 : ∀ x ∈ Set.Ico (-periodL0 + z0) (-periodL0 / 2), ∀ y ∈ Set.Icc (z0 - r) (periodL0 / 2 + r), 1 < |wrap2 (y - x)|)
    (hgap3 : ∀ x ∈ Set.Icc (-periodL0 / 2) (-z0), ∀ y ∈ Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r), 1 < |wrap2 (y - x)|)
    (hgap4 : ∀ x ∈ Set.Ioc (periodL0 / 2) (periodL0 - z0), ∀ y ∈ Set.Icc (-periodL0 / 2 - r) (-z0 + r), 1 < |wrap2 (y - x)|) :
    (∫ x in Set.Icc z0 (periodL0 / 2), P.F2 x * ∫ y in Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r), P.F2 y * tauPer r (y - x)) +
    (∫ x in Set.Ico (-periodL0 + z0) (-periodL0 / 2), P.F2 x * ∫ y in Set.Icc (z0 - r) (periodL0 / 2 + r), P.F2 y * tauPer r (y - x)) +
    (∫ x in Set.Icc (-periodL0 / 2) (-z0), P.F2 x * ∫ y in Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r), P.F2 y * tauPer r (y - x)) +
    (∫ x in Set.Ioc (periodL0 / 2) (periodL0 - z0), P.F2 x * ∫ y in Set.Icc (-periodL0 / 2 - r) (-z0 + r), P.F2 y * tauPer r (y - x)) =
      ∫ u in {u ∈ periodDom | z0 ≤ |u|}, (P.F2 u * T2 P r (u + periodL0) + P.F2 (u + periodL0) * T2 P r u) := by
  let X1 := Set.Icc z0 (periodL0 / 2)
  let Y1 := Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r)
  let X2 := Set.Ico (-periodL0 + z0) (-periodL0 / 2)
  let Y2 := Set.Icc (z0 - r) (periodL0 / 2 + r)
  let X3 := Set.Icc (-periodL0 / 2) (-z0)
  let Y3 := Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r)
  let X4 := Set.Ioc (periodL0 / 2) (periodL0 - z0)
  let Y4 := Set.Icc (-periodL0 / 2 - r) (-z0 + r)
  have hY1_sub : Y1 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, periodL0_pos]⟩
  have hY2_sub : Y2 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1, periodL0_pos], by linarith [hy.2]⟩
  have hY3_sub : Y3 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1, periodL0_pos], by linarith [hy.2]⟩
  have hY4_sub : Y4 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, periodL0_pos]⟩
  have hinner_T2 : ∀ (X Y : Set ℝ), MeasurableSet Y → Y ⊆ period2Dom →
      (∀ x ∈ X, ∀ y ∈ Y, 1 < |wrap2 (y - x)|) →
      (∀ x ∈ X, ∀ y ∈ period2Dom \ Y, r ≤ |wrap2 (y - (x + periodL0))|) →
      ∀ x ∈ X, ∫ y in Y, P.F2 y * tauPer r (y - x) = T2 P r (x + periodL0) := fun X Y hYm hYsub hgp hout x hx => by
    have htau_eq : ∀ y ∈ Y, tauPer r (y - x) = tau2Per r (y - (x + periodL0)) := fun y hy => by
      have hgt1 := hgp x hx y hy
      set w := wrap2 (y - x)
      have hw := wrap2_mem (y - x)
      have h1a : tauPer r (y - x) = tauR r (wrap1 w) := by
        let k : ℤ := Int.ceil (((y - x) - periodL0) / period2L0)
        have ht : y - x = w + ((2 * k : ℤ) : ℝ) * periodL0 := by dsimp only [w, wrap2, k]; unfold period2L0; push_cast; linarith
        unfold tauPer; rw [ht, wrap1_add_int]
      have h2b : tau2Per r (y - (x + periodL0)) = tauR r (wrap2 (w - periodL0)) := by
        let k : ℤ := Int.ceil (((y - x) - periodL0) / period2L0)
        have ht : y - (x + periodL0) = (w - periodL0) + (k : ℝ) * period2L0 := by dsimp only [w, wrap2, k]; linarith
        unfold tau2Per; rw [ht, wrap2_add_int]
      rw [h1a, h2b]
      have hnot_mid : w ∉ periodDom := fun hm => by
        have : |w| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
        linarith [periodL0_lt_two]
      by_cases hw_pos : 0 < w
      · have hgt : periodL0 / 2 < w := by
          simp only [periodDom, Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot_mid
          rcases hnot_mid with h | h
          · linarith [periodL0_pos]
          · exact h
        have hm1 : w - periodL0 ∈ periodDom := ⟨by linarith, by linarith [hw.2]⟩
        have hm2 : w - periodL0 ∈ period2Dom := ⟨by linarith [hm1.1, periodL0_pos], by linarith [hm1.2, periodL0_pos]⟩
        have hw1 : wrap1 w = w - periodL0 := by
          conv_lhs => rw [show w = (w - periodL0) + periodL0 by ring]
          rw [wrap1_periodic, wrap1_eq_self hm1]
        rw [hw1, wrap2_eq_self hm2]
      · push Not at hw_pos
        have hlt : w ≤ -periodL0 / 2 := by
          simp only [periodDom, Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot_mid
          rcases hnot_mid with h | h
          · exact h
          · linarith [periodL0_pos]
        have hm1 : w + periodL0 ∈ periodDom := ⟨by linarith [hw.1], by linarith⟩
        have hm2 : w + periodL0 ∈ period2Dom := ⟨by linarith [hm1.1, periodL0_pos], by linarith [hm1.2, periodL0_pos]⟩
        have hw1 : wrap1 w = w + periodL0 := by rw [← wrap1_periodic w, wrap1_eq_self hm1]
        have hw2 : wrap2 (w - periodL0) = w + periodL0 := by
          rw [show w - periodL0 = (w + periodL0) + ((-1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring,
            wrap2_add_int, wrap2_eq_self hm2]
        rw [hw1, hw2]
    have hcongr : ∫ y in Y, P.F2 y * tauPer r (y - x) = ∫ y in Y, P.F2 y * tau2Per r (y - (x + periodL0)) :=
      setIntegral_congr_fun hYm fun y hy => by rw [htau_eq y hy]
    rw [hcongr]; unfold T2
    have hi : IntegrableOn (fun y => P.F2 y * tau2Per r (y - (x + periodL0))) period2Dom :=
      P.F2_int.mono' (P.F2_meas.mul ((tau2Per_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y), abs_of_nonneg (tau2Per_nonneg r _)]; nlinarith [P.F2_nn y, tau2Per_le_one hr (y - (x + periodL0))]
    conv_rhs => rw [← Set.union_sdiff_cancel hYsub]
    rw [setIntegral_union disjoint_sdiff_self_right (period2Dom_meas.diff hYm) (hi.mono_set hYsub) (hi.mono_set Set.sdiff_subset)]
    have hz : ∫ y in period2Dom \ Y, P.F2 y * tau2Per r (y - (x + periodL0)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
        unfold tau2Per; rw [tauR_eq_zero_of_abs_ge hr (hout x hx y hy), mul_zero]
    rw [hz, add_zero]
  have hout1 : ∀ x ∈ X1, ∀ y ∈ period2Dom \ Y1, r ≤ |wrap2 (y - (x + periodL0))| := fun x hx y ⟨hy, hnot⟩ => by
    have hw : wrap2 (y - (x + periodL0)) = wrap2 (y - (x - periodL0)) := by
      rw [show y - (x + periodL0) = (y - (x - periodL0)) + ((-1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring, wrap2_add_int]
    rw [hw]; simp only [Y1, Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlo | hhi
    · have hm : y - (x - periodL0) ∈ period2Dom := ⟨by linarith [hy.1, hx.2], by linarith [hlo, hx.1]⟩
      rw [wrap2_eq_self hm, abs_of_neg (by linarith [hlo, hx.1])]; linarith [hlo, hx.1]
    · by_cases hdom : y - (x - periodL0) ≤ periodL0
      · have hm : y - (x - periodL0) ∈ period2Dom := ⟨by linarith [hhi, hx.2], hdom⟩
        rw [wrap2_eq_self hm, abs_of_pos (by linarith [hhi, hx.2])]; linarith [hhi, hx.2]
      · push Not at hdom
        have hm : y - (x - periodL0) - period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith, by linarith [hy.2, hx.1]⟩
        have hw2 : wrap2 (y - (x - periodL0)) = y - (x - periodL0) - period2L0 := by
          conv_lhs => rw [show y - (x - periodL0) = (y - (x - periodL0) - period2L0) + ((1 : ℤ) : ℝ) * period2L0 by push_cast; ring]
          rw [wrap2_add_int, wrap2_eq_self hm]
        rw [hw2, abs_of_neg (by unfold period2L0; linarith [hy.2, hx.1])]; unfold period2L0; linarith [hy.2, hx.1]
  have hout2 : ∀ x ∈ X2, ∀ y ∈ period2Dom \ Y2, r ≤ |wrap2 (y - (x + periodL0))| := fun x hx y ⟨hy, hnot⟩ => by
    simp only [Y2, Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlo | hhi
    · by_cases hdom : -periodL0 < y - (x + periodL0)
      · have hm : y - (x + periodL0) ∈ period2Dom := ⟨hdom, by linarith [hlo, hx.1]⟩
        rw [wrap2_eq_self hm, abs_of_neg (by linarith [hlo, hx.1])]; linarith [hlo, hx.1]
      · push Not at hdom
        have hm : y - (x + periodL0) + period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith [hy.1, hx.2], by linarith⟩
        rw [← wrap2_periodic (y - (x + periodL0)), wrap2_eq_self hm, abs_of_pos (by unfold period2L0; linarith [hy.1, hx.2])]
        unfold period2L0; linarith [hy.1, hx.2]
    · have hm : y - (x + periodL0) ∈ period2Dom := ⟨by linarith [hhi, hx.2], by linarith [hy.2, hx.1]⟩
      rw [wrap2_eq_self hm, abs_of_pos (by linarith [hhi, hx.2])]; linarith [hhi, hx.2]
  have hout3 : ∀ x ∈ X3, ∀ y ∈ period2Dom \ Y3, r ≤ |wrap2 (y - (x + periodL0))| := fun x hx y ⟨hy, hnot⟩ => by
    simp only [Y3, Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlo | hhi
    · by_cases hdom : -periodL0 < y - (x + periodL0)
      · have hm : y - (x + periodL0) ∈ period2Dom := ⟨hdom, by linarith [hlo, hx.1]⟩
        rw [wrap2_eq_self hm, abs_of_neg (by linarith [hlo, hx.1])]; linarith [hlo, hx.1]
      · push Not at hdom
        have hm : y - (x + periodL0) + period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith [hy.1, hx.2], by linarith⟩
        rw [← wrap2_periodic (y - (x + periodL0)), wrap2_eq_self hm, abs_of_pos (by unfold period2L0; linarith [hy.1, hx.2])]
        unfold period2L0; linarith [hy.1, hx.2]
    · have hm : y - (x + periodL0) ∈ period2Dom := ⟨by linarith [hhi, hx.2], by linarith [hy.2, hx.1]⟩
      rw [wrap2_eq_self hm, abs_of_pos (by linarith [hhi, hx.2])]; linarith [hhi, hx.2]
  have hout4 : ∀ x ∈ X4, ∀ y ∈ period2Dom \ Y4, r ≤ |wrap2 (y - (x + periodL0))| := fun x hx y ⟨hy, hnot⟩ => by
    have hw : wrap2 (y - (x + periodL0)) = wrap2 (y - (x - periodL0)) := by
      rw [show y - (x + periodL0) = (y - (x - periodL0)) + ((-1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring, wrap2_add_int]
    rw [hw]; simp only [Y4, Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlo | hhi
    · have hm : y - (x - periodL0) ∈ period2Dom := ⟨by linarith [hy.1, hx.2], by linarith [hlo, hx.1]⟩
      rw [wrap2_eq_self hm, abs_of_neg (by linarith [hlo, hx.1])]; linarith [hlo, hx.1]
    · by_cases hdom : y - (x - periodL0) ≤ periodL0
      · have hm : y - (x - periodL0) ∈ period2Dom := ⟨by linarith [hhi, hx.2], hdom⟩
        rw [wrap2_eq_self hm, abs_of_pos (by linarith [hhi, hx.2])]; linarith [hhi, hx.2]
      · push Not at hdom
        have hm : y - (x - periodL0) - period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith, by linarith [hy.2, hx.1]⟩
        have hw2 : wrap2 (y - (x - periodL0)) = y - (x - periodL0) - period2L0 := by
          conv_lhs => rw [show y - (x - periodL0) = (y - (x - periodL0) - period2L0) + ((1 : ℤ) : ℝ) * period2L0 by push_cast; ring]
          rw [wrap2_add_int, wrap2_eq_self hm]
        rw [hw2, abs_of_neg (by unfold period2L0; linarith [hy.2, hx.1])]; unfold period2L0; linarith [hy.2, hx.1]
  rw [setIntegral_congr_fun (s := X1) measurableSet_Icc fun x hx => by rw [hinner_T2 X1 Y1 measurableSet_Icc hY1_sub hgap1 hout1 x hx],
    setIntegral_congr_fun (s := X2) measurableSet_Ico fun x hx => by rw [hinner_T2 X2 Y2 measurableSet_Icc hY2_sub hgap2 hout2 x hx],
    setIntegral_congr_fun (s := X3) measurableSet_Icc fun x hx => by rw [hinner_T2 X3 Y3 measurableSet_Icc hY3_sub hgap3 hout3 x hx],
    setIntegral_congr_fun (s := X4) measurableSet_Ioc fun x hx => by rw [hinner_T2 X4 Y4 measurableSet_Icc hY4_sub hgap4 hout4 x hx]]
  have hT2_per : Function.Periodic (T2 P r) period2L0 := fun u => by
    unfold T2; refine setIntegral_congr_fun period2Dom_meas fun v _ => ?_
    rw [show v - (u + period2L0) = (v - u) + ((-1 : ℤ) : ℝ) * period2L0 by push_cast; ring]
    have hp := (tau2Per_per r).zsmul (-1) (v - u); simp only [zsmul_eq_mul] at hp; rw [hp]
  have hX2_sh : ∫ x in X2, P.F2 x * T2 P r (x + periodL0) = ∫ u in Set.Icc z0 (periodL0 / 2), P.F2 (u + periodL0) * T2 P r u := by
    dsimp only [X2]
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -periodL0 + z0 ≤ -periodL0 / 2),
      ← intervalIntegral.integral_of_le (by linarith : z0 ≤ periodL0 / 2),
      show -periodL0 + z0 = z0 - periodL0 by ring, show -periodL0 / 2 = periodL0 / 2 - periodL0 by ring,
      ← intervalIntegral.integral_comp_sub_right (f := fun x => P.F2 x * T2 P r (x + periodL0)) periodL0]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hF : P.F2 (u - periodL0) = P.F2 (u + periodL0) := by
      rw [show u + periodL0 = (u - periodL0) + period2L0 by unfold period2L0; ring, P.F2_per]
    rw [hF, sub_add_cancel]
  have hX4_sh : ∫ x in X4, P.F2 x * T2 P r (x + periodL0) = ∫ u in Set.Ioc (-periodL0 / 2) (-z0), P.F2 (u + periodL0) * T2 P r u := by
    dsimp only [X4]
    rw [← intervalIntegral.integral_of_le (by linarith : periodL0 / 2 ≤ periodL0 - z0),
      ← intervalIntegral.integral_of_le (by linarith : -periodL0 / 2 ≤ -z0),
      show periodL0 / 2 = -periodL0 / 2 + periodL0 by ring, show periodL0 - z0 = -z0 + periodL0 by ring,
      ← intervalIntegral.integral_comp_add_right (f := fun x => P.F2 x * T2 P r (x + periodL0)) periodL0]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show u + periodL0 + periodL0 = u + period2L0 by unfold period2L0; ring, hT2_per]
  have hX3_oc : ∫ x in X3, P.F2 x * T2 P r (x + periodL0) = ∫ u in Set.Ioc (-periodL0 / 2) (-z0), P.F2 u * T2 P r (u + periodL0) :=
    MeasureTheory.integral_Icc_eq_integral_Ioc
  rw [hX2_sh, hX4_sh, hX3_oc]
  have hset_eq : {u ∈ periodDom | z0 ≤ |u|} = Set.Ioc (-periodL0 / 2) (-z0) ∪ Set.Icc z0 (periodL0 / 2) := by
    ext u; simp only [Set.mem_ofPred_eq, periodDom, Set.mem_union, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hab⟩
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu] at hab; exact Or.inr ⟨hab, h2⟩
      · rw [abs_of_neg hu] at hab; exact Or.inl ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩
      · exact ⟨⟨by linarith, h2⟩, by rw [abs_of_nonneg (by linarith)]; linarith⟩
  have hT2_m : Measurable (T2 P r) := by
    have hm : Measurable (Function.uncurry fun x y : ℝ => P.F2 y * tau2Per r (y - x)) :=
      (P.F2_meas.comp measurable_snd).mul ((tau2Per_meas r).comp (measurable_snd.sub measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hT2_bd : ∀ u, 0 ≤ T2 P r u ∧ T2 P r u ≤ 1 := fun u =>
    ⟨integral_nonneg fun v => mul_nonneg (P.F2_nn v) (tau2Per_nonneg r _),
     le_trans (setIntegral_mono_on (P.F2_int.mono' (P.F2_meas.mul ((tau2Per_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
       ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tau2Per_nonneg r _)]; nlinarith [P.F2_nn v, tau2Per_le_one hr (v - u)])
       P.F2_int period2Dom_meas fun v _ => mul_le_of_le_one_right (P.F2_nn v) (tau2Per_le_one hr _)) P.F2_one.le⟩
  have hi_a : IntegrableOn (fun u => P.F2 u * T2 P r (u + periodL0)) periodDom :=
    (P.F2_int.mono_set fun u hu => ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩).mono'
      (P.F2_meas.mul (hT2_m.comp (measurable_id.add measurable_const))).aestronglyMeasurable <| ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u), abs_of_nonneg (hT2_bd _).1]; nlinarith [P.F2_nn u, (hT2_bd (u + periodL0)).2]
  have hi_b : IntegrableOn (fun u => P.F2 (u + periodL0) * T2 P r u) periodDom :=
    (setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.mono'
      ((P.F2_meas.comp (measurable_id.add measurable_const)).mul hT2_m).aestronglyMeasurable <| ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (hT2_bd _).1]; nlinarith [P.F2_nn (u + periodL0), (hT2_bd u).2]
  have hsubL : Set.Ioc (-periodL0 / 2) (-z0) ⊆ periodDom := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have hsubR : Set.Icc z0 (periodL0 / 2) ⊆ periodDom := fun u hu => ⟨by linarith [hu.1], hu.2⟩
  have hdisjLR : Disjoint (Set.Ioc (-periodL0 / 2) (-z0)) (Set.Icc z0 (periodL0 / 2)) :=
    Set.disjoint_left.mpr fun _ a b => by linarith [a.2, b.1]
  have hi_ab : IntegrableOn (fun u => P.F2 u * T2 P r (u + periodL0) + P.F2 (u + periodL0) * T2 P r u) periodDom :=
    hi_a.add hi_b
  rw [hset_eq, setIntegral_union hdisjLR measurableSet_Icc (hi_ab.mono_set hsubL) (hi_ab.mono_set hsubR),
    integral_add (hi_a.mono_set hsubL) (hi_b.mono_set hsubL),
    integral_add (hi_a.mono_set hsubR) (hi_b.mono_set hsubR)]
  dsimp only [X1]; ring

private lemma doubled_rect_pair12_le (P : DoubledDensity)
    {r z0 q0 V0 R_test c_curv phi_var eta_v p_tilde_max b lv s0 s_cap F_ub : ℝ}
    (hr : 0 < r) (hrL2 : r < periodL0 / 2)
    (hz0_lo : 2 * r < z0) (hz0_hi : z0 < periodL0 / 2)
    (hq0_pos : 0 < q0) (hq0_le : q0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v)
    (hV0_le : ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2 ≤ V0)
    (hR_test : 0 < R_test) (hR_pi : freqX0 * R_test ≤ Real.pi / 2)
    (hc_pos : 0 < c_curv) (hc_le : c_curv ≤ (1 - Real.cos (freqX0 * R_test)) / R_test ^ 2)
    (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_pos : 0 < phi_var)
    (hzmin_pos : 0 < z0 - 2 * r - R_test)
    (hphi_var_le : phi_var ≤ 1 - Real.cos (freqX0 * (z0 - 2 * r - R_test)))
    (hdiam_ok : periodL0 / 2 - z0 + 4 * r ≤ periodL0 - R_test)
    (hdiam_pi : freqX0 * (periodL0 / 2 - z0 + 4 * r) < Real.pi)
    (heta0 : 0 < eta_v) (heta1 : eta_v < 1)
    (hp_tm_nn : 0 ≤ p_tilde_max) (hptm_le : p_tilde_max ≤ R_test * (2 * targetM) / q0)
    (hb_pos : 0 < b) (hlv_ge1 : 1 ≤ lv) (hblv_le1 : b / lv ≤ 1)
    (hscap_eq : s_cap = b / lv) (hs0_lo : 0 ≤ s0) (hs0_hi : s0 ≤ s_cap) (hF_nn : 0 ≤ F_ub)
    (hptm_big : b < ((1 - eta_v) * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)) * p_tilde_max ^ 2 -
      ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))))
    (hw_ok : ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) + 2 * s0 + s_cap ≤ 2)
    (hF_pos : (s0 + ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)))) * (1 - (lv / b) * (2 * s0 - s0 ^ 2)) +
      (1 - 2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) + (2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) - 4 * (lv / b)) * s0 + 3 * (lv / b) * s0 ^ 2) * (s_cap - s0) ≤ F_ub)
    (hF_neg : (s0 + ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)))) * (1 - (lv / b) * (2 * s0 - s0 ^ 2)) -
      (1 - 2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) + (2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) - 4 * (lv / b)) * s0 + 3 * (lv / b) * s0 ^ 2) * s0 ≤ F_ub) :
    let K_v := (1 - eta_v) * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)
    let L := lv / b
    (∫ x in Set.Icc z0 (periodL0 / 2), P.F2 x * ∫ y in Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r), P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) ≤ F_ub / K_v ∧
    (∫ x in Set.Ico (-periodL0 + z0) (-periodL0 / 2), P.F2 x * ∫ y in Set.Icc (z0 - r) (periodL0 / 2 + r), P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) ≤ F_ub / K_v := by
  have hzmin_le : z0 - 2 * r - R_test ≤ periodL0 / 2 := by linarith
  have hX1_sub : Set.Icc z0 (periodL0 / 2) ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1, periodL0_pos], by linarith [hx.2, periodL0_pos]⟩
  have hY1_sub : Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r) ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, periodL0_pos]⟩
  have hX2_sub : Set.Ico (-periodL0 + z0) (-periodL0 / 2) ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, periodL0_pos]⟩
  have hY2_sub : Set.Icc (z0 - r) (periodL0 / 2 + r) ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1, periodL0_pos], by linarith [hy.2]⟩
  refine ⟨?_, ?_⟩
  · exact single_rect_bound P measurableSet_Icc measurableSet_Icc hX1_sub hY1_sub hr hrL2 hq0_pos hq0_le hV0_le hR_test hR_pi hc_pos hc_le hc_ub
      hphi_pos heta0 heta1 hp_tm_nn hptm_le hb_pos hlv_ge1 hblv_le1 hscap_eq hs0_lo hs0_hi hF_nn
      (HX := Set.Icc (z0 - r) (periodL0 / 2 + r)) (HY := Set.Icc (-periodL0 + z0 - 2 * r) (-periodL0 / 2 + 2 * r))
      measurableSet_Icc measurableSet_Icc
      (Or.inl fun t ht => ⟨by linarith only [ht.1, hz0_lo, hr], by linarith only [ht.2, hrL2]⟩)
      (Or.inr fun t ht => ⟨by linarith only [ht.1, hz0_lo, hr], by linarith only [ht.2, hz0_lo, hz0_hi]⟩)
      (fun x hx v hv => ⟨by linarith only [hx.1, hv.2], by linarith only [hx.2, hv.1]⟩)
      (fun y hy v hv => ⟨by linarith only [hy.1, hv.2], by linarith only [hy.2, hv.1]⟩)
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo, hr])]; linarith only [ht.1, hr, hR_test])
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo, hr])]; linarith only [ht.2, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test]))
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo, hz0_hi])]; linarith only [ht.2, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test])
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo, hz0_hi])]; linarith only [ht.1, hr, hR_test, hz0_lo]))
      (by linarith only [hz0_hi, hr]) (by linarith only [hz0_hi, hr]) Set.Subset.rfl Set.Subset.rfl
      (by linarith only [hdiam_ok, hr]) (by linarith only [hdiam_ok, hr])
      (by nlinarith only [hdiam_pi, freqX0_pos, hr]) (by nlinarith only [hdiam_pi, freqX0_pos, hr])
      hptm_big hw_ok hF_pos hF_neg
  · exact single_rect_bound P measurableSet_Ico measurableSet_Icc hX2_sub hY2_sub hr hrL2 hq0_pos hq0_le hV0_le hR_test hR_pi hc_pos hc_le hc_ub
      hphi_pos heta0 heta1 hp_tm_nn hptm_le hb_pos hlv_ge1 hblv_le1 hscap_eq hs0_lo hs0_hi hF_nn
      (HX := Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r)) (HY := Set.Icc (z0 - 2 * r) (periodL0 / 2 + 2 * r))
      measurableSet_Icc measurableSet_Icc
      (Or.inr fun t ht => ⟨by linarith only [ht.1, hz0_lo, hr], by linarith only [ht.2, hz0_lo, hz0_hi, hr]⟩)
      (Or.inl fun t ht => ⟨by linarith only [ht.1, hz0_lo], by linarith only [ht.2, hz0_lo, hz0_hi]⟩)
      (fun x hx v hv => ⟨by linarith only [hx.1, hv.2], by linarith only [hx.2, hv.1]⟩)
      (fun y hy v hv => ⟨by linarith only [hy.1, hv.2], by linarith only [hy.2, hv.1]⟩)
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo, hz0_hi, hr])]; linarith only [ht.2, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test])
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo, hz0_hi, hr])]; linarith only [ht.1, hr, hR_test, hz0_lo]))
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo])]; linarith only [ht.1, hr, hR_test])
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo])]; linarith only [ht.2, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test]))
      (by linarith only [hz0_hi, hr]) (by linarith only [hz0_hi, hr]) Set.Subset.rfl Set.Subset.rfl
      (by linarith only [hdiam_ok, hr]) (by linarith only [hdiam_ok, hr])
      (by nlinarith only [hdiam_pi, freqX0_pos, hr]) (by nlinarith only [hdiam_pi, freqX0_pos, hr])
      hptm_big hw_ok hF_pos hF_neg

private lemma doubled_rect_pair34_le (P : DoubledDensity)
    {r z0 q0 V0 R_test c_curv phi_var eta_v p_tilde_max b lv s0 s_cap F_ub : ℝ}
    (hr : 0 < r) (hrL2 : r < periodL0 / 2)
    (hz0_lo : 2 * r < z0) (hz0_hi : z0 < periodL0 / 2)
    (hq0_pos : 0 < q0) (hq0_le : q0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v)
    (hV0_le : ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2 ≤ V0)
    (hR_test : 0 < R_test) (hR_pi : freqX0 * R_test ≤ Real.pi / 2)
    (hc_pos : 0 < c_curv) (hc_le : c_curv ≤ (1 - Real.cos (freqX0 * R_test)) / R_test ^ 2)
    (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_pos : 0 < phi_var)
    (hzmin_pos : 0 < z0 - 2 * r - R_test)
    (hphi_var_le : phi_var ≤ 1 - Real.cos (freqX0 * (z0 - 2 * r - R_test)))
    (hdiam_ok : periodL0 / 2 - z0 + 4 * r ≤ periodL0 - R_test)
    (hdiam_pi : freqX0 * (periodL0 / 2 - z0 + 4 * r) < Real.pi)
    (heta0 : 0 < eta_v) (heta1 : eta_v < 1)
    (hp_tm_nn : 0 ≤ p_tilde_max) (hptm_le : p_tilde_max ≤ R_test * (2 * targetM) / q0)
    (hb_pos : 0 < b) (hlv_ge1 : 1 ≤ lv) (hblv_le1 : b / lv ≤ 1)
    (hscap_eq : s_cap = b / lv) (hs0_lo : 0 ≤ s0) (hs0_hi : s0 ≤ s_cap) (hF_nn : 0 ≤ F_ub)
    (hptm_big : b < ((1 - eta_v) * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)) * p_tilde_max ^ 2 -
      ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))))
    (hw_ok : ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) + 2 * s0 + s_cap ≤ 2)
    (hF_pos : (s0 + ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)))) * (1 - (lv / b) * (2 * s0 - s0 ^ 2)) +
      (1 - 2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) + (2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) - 4 * (lv / b)) * s0 + 3 * (lv / b) * s0 ^ 2) * (s_cap - s0) ≤ F_ub)
    (hF_neg : (s0 + ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)))) * (1 - (lv / b) * (2 * s0 - s0 ^ 2)) -
      (1 - 2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) + (2 * (lv / b) * ((freqX0 ^ 2 / 2) * (V0 / q0) + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 / (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))) - 4 * (lv / b)) * s0 + 3 * (lv / b) * s0 ^ 2) * s0 ≤ F_ub) :
    let K_v := (1 - eta_v) * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3)
    let L := lv / b
    (∫ x in Set.Icc (-periodL0 / 2) (-z0), P.F2 x * ∫ y in Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r), P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) ≤ F_ub / K_v ∧
    (∫ x in Set.Ioc (periodL0 / 2) (periodL0 - z0), P.F2 x * ∫ y in Set.Icc (-periodL0 / 2 - r) (-z0 + r), P.F2 y * (1 - L * (1 - Real.cos (freqX0 * (y - x))))) ≤ F_ub / K_v := by
  have hzmin_le : z0 - 2 * r - R_test ≤ periodL0 / 2 := by linarith
  have hX3_sub : Set.Icc (-periodL0 / 2) (-z0) ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1, periodL0_pos], by linarith [hx.2, periodL0_pos]⟩
  have hY3_sub : Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r) ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1, periodL0_pos], by linarith [hy.2]⟩
  have hX4_sub : Set.Ioc (periodL0 / 2) (periodL0 - z0) ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1, periodL0_pos], by linarith [hx.2]⟩
  have hY4_sub : Set.Icc (-periodL0 / 2 - r) (-z0 + r) ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, periodL0_pos]⟩
  refine ⟨?_, ?_⟩
  · exact single_rect_bound P measurableSet_Icc measurableSet_Icc hX3_sub hY3_sub hr hrL2 hq0_pos hq0_le hV0_le hR_test hR_pi hc_pos hc_le hc_ub
      hphi_pos heta0 heta1 hp_tm_nn hptm_le hb_pos hlv_ge1 hblv_le1 hscap_eq hs0_lo hs0_hi hF_nn
      (HX := Set.Icc (-periodL0 / 2 - r) (-z0 + r)) (HY := Set.Icc (periodL0 / 2 - 2 * r) (periodL0 - z0 + 2 * r))
      measurableSet_Icc measurableSet_Icc
      (Or.inr fun t ht => ⟨by linarith only [ht.1, hrL2], by linarith only [ht.2, hz0_lo, hr]⟩)
      (Or.inl fun t ht => ⟨by linarith only [ht.1, hz0_lo, hz0_hi], by linarith only [ht.2, hz0_lo, hr]⟩)
      (fun x hx v hv => ⟨by linarith only [hx.1, hv.2], by linarith only [hx.2, hv.1]⟩)
      (fun y hy v hv => ⟨by linarith only [hy.1, hv.2], by linarith only [hy.2, hv.1]⟩)
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo, hr])]; linarith only [ht.2, hr, hR_test])
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo, hr])]; linarith only [ht.1, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test]))
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo, hz0_hi])]; linarith only [ht.1, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test])
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo, hz0_hi])]; linarith only [ht.2, hr, hR_test, hz0_lo]))
      (by linarith only [hz0_hi, hr]) (by linarith only [hz0_hi, hr]) Set.Subset.rfl Set.Subset.rfl
      (by linarith only [hdiam_ok, hr]) (by linarith only [hdiam_ok, hr])
      (by nlinarith only [hdiam_pi, freqX0_pos, hr]) (by nlinarith only [hdiam_pi, freqX0_pos, hr])
      hptm_big hw_ok hF_pos hF_neg
  · exact single_rect_bound P measurableSet_Ioc measurableSet_Icc hX4_sub hY4_sub hr hrL2 hq0_pos hq0_le hV0_le hR_test hR_pi hc_pos hc_le hc_ub
      hphi_pos heta0 heta1 hp_tm_nn hptm_le hb_pos hlv_ge1 hblv_le1 hscap_eq hs0_lo hs0_hi hF_nn
      (HX := Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r)) (HY := Set.Icc (-periodL0 / 2 - 2 * r) (-z0 + 2 * r))
      measurableSet_Icc measurableSet_Icc
      (Or.inl fun t ht => ⟨by linarith only [ht.1, hz0_lo, hz0_hi, hr], by linarith only [ht.2, hz0_lo, hr]⟩)
      (Or.inr fun t ht => ⟨by linarith only [ht.1, hz0_lo, hz0_hi], by linarith only [ht.2, hz0_lo]⟩)
      (fun x hx v hv => ⟨by linarith only [hx.1, hv.2], by linarith only [hx.2, hv.1]⟩)
      (fun y hy v hv => ⟨by linarith only [hy.1, hv.2], by linarith only [hy.2, hv.1]⟩)
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo, hz0_hi, hr])]; linarith only [ht.1, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test])
        (by rw [abs_of_pos (by linarith only [ht.1, hz0_lo, hz0_hi, hr])]; linarith only [ht.2, hr, hR_test, hz0_lo]))
      (fun t ht => phi_ge_on_band hzmin_pos hzmin_le hphi_var_le
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo])]; linarith only [ht.2, hr, hR_test])
        (by rw [abs_of_neg (by linarith only [ht.2, hz0_lo])]; linarith only [ht.1, hdiam_ok, hr, hz0_lo, hz0_hi, hR_test]))
      (by linarith only [hz0_hi, hr]) (by linarith only [hz0_hi, hr]) Set.Subset.rfl Set.Subset.rfl
      (by linarith only [hdiam_ok, hr]) (by linarith only [hdiam_ok, hr])
      (by nlinarith only [hdiam_pi, freqX0_pos, hr]) (by nlinarith only [hdiam_pi, freqX0_pos, hr])
      hptm_big hw_ok hF_pos hF_neg

private lemma four_rect_gaps_ok {r z0 : ℝ}
    (hr : 0 < r) (hz0_lo : 2 * r < z0) (hz0_hi : z0 < periodL0 / 2)
    (hgap_rect : 1 < periodL0 / 2 + z0 - r)
    (_hgap_rect2 : periodL0 / 2 + r < periodL0 - z0 + r) :
    (∀ x ∈ Set.Icc z0 (periodL0 / 2), ∀ y ∈ Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r), 1 < |wrap2 (y - x)|) ∧
    (∀ x ∈ Set.Ico (-periodL0 + z0) (-periodL0 / 2), ∀ y ∈ Set.Icc (z0 - r) (periodL0 / 2 + r), 1 < |wrap2 (y - x)|) ∧
    (∀ x ∈ Set.Icc (-periodL0 / 2) (-z0), ∀ y ∈ Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r), 1 < |wrap2 (y - x)|) ∧
    (∀ x ∈ Set.Ioc (periodL0 / 2) (periodL0 - z0), ∀ y ∈ Set.Icc (-periodL0 / 2 - r) (-z0 + r), 1 < |wrap2 (y - x)|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    by_cases hdom : -periodL0 < y - x
    · have hm : y - x ∈ period2Dom := ⟨hdom, by linarith [hx.1, hy.2]⟩
      rw [wrap2_eq_self hm, abs_of_neg (by linarith [hx.1, hy.2])]; linarith [hx.1, hy.2]
    · push Not at hdom
      have hm : y - x + period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith [hx.2, hy.1], by linarith⟩
      rw [← wrap2_periodic (y - x), wrap2_eq_self hm, abs_of_pos (by unfold period2L0; linarith [hx.2, hy.1])]
      unfold period2L0; linarith [hx.2, hy.1]
  · intro x hx y hy
    by_cases hdom : y - x ≤ periodL0
    · have hm : y - x ∈ period2Dom := ⟨by linarith [hx.2, hy.1], hdom⟩
      rw [wrap2_eq_self hm, abs_of_pos (by linarith [hx.2, hy.1])]; linarith [hx.2, hy.1]
    · push Not at hdom
      have hm : y - x - period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith, by linarith [hx.1, hy.2]⟩
      have hw : wrap2 (y - x) = y - x - period2L0 := by
        conv_lhs => rw [show y - x = (y - x - period2L0) + ((1 : ℤ) : ℝ) * period2L0 by push_cast; ring]
        rw [wrap2_add_int, wrap2_eq_self hm]
      rw [hw, abs_of_neg (by unfold period2L0; linarith [hx.1, hy.2])]; unfold period2L0; linarith [hx.1, hy.2]
  · intro x hx y hy
    by_cases hdom : y - x ≤ periodL0
    · have hm : y - x ∈ period2Dom := ⟨by linarith [hx.2, hy.1], hdom⟩
      rw [wrap2_eq_self hm, abs_of_pos (by linarith [hx.2, hy.1])]; linarith [hx.2, hy.1]
    · push Not at hdom
      have hm : y - x - period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith, by linarith [hx.1, hy.2]⟩
      have hw : wrap2 (y - x) = y - x - period2L0 := by
        conv_lhs => rw [show y - x = (y - x - period2L0) + ((1 : ℤ) : ℝ) * period2L0 by push_cast; ring]
        rw [wrap2_add_int, wrap2_eq_self hm]
      rw [hw, abs_of_neg (by unfold period2L0; linarith [hx.1, hy.2])]; unfold period2L0; linarith [hx.1, hy.2]
  · intro x hx y hy
    by_cases hdom : -periodL0 < y - x
    · have hm : y - x ∈ period2Dom := ⟨hdom, by linarith [hx.1, hy.2]⟩
      rw [wrap2_eq_self hm, abs_of_neg (by linarith [hx.1, hy.2])]; linarith [hx.1, hy.2]
    · push Not at hdom
      have hm : y - x + period2L0 ∈ period2Dom := by unfold period2L0; exact ⟨by linarith [hx.2, hy.1], by linarith⟩
      rw [← wrap2_periodic (y - x), wrap2_eq_self hm, abs_of_pos (by unfold period2L0; linarith [hx.2, hy.1])]
      unfold period2L0; linarith [hx.2, hy.1]

theorem doubled_energy_master_ineq (P : DoubledDensity) {p : List ℝ}
    {r z0 q0 V0 R_test c_curv phi_var eta_v p_tilde_max b lv s0 s_cap F_ub cap lam_c : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hrL : r < periodL0 - 1)
    (hz0_lo : 2 * r < z0) (hz0_hi : z0 < periodL0 / 2)
    (hgap_rect : 1 < periodL0 / 2 + z0 - r)
    (hgap_rect2 : periodL0 / 2 + r < periodL0 - z0 + r)
    (hq0_pos : 0 < q0) (hq0_le : q0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v)
    (hV0_le : ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2 ≤ V0)
    (hR_test : 0 < R_test) (hR_pi : freqX0 * R_test ≤ Real.pi / 2)
    (hc_pos : 0 < c_curv) (hc_le : c_curv ≤ (1 - Real.cos (freqX0 * R_test)) / R_test ^ 2)
    (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_pos : 0 < phi_var)
    (hzmin_pos : 0 < z0 - 2 * r - R_test)
    (hphi_var_le : phi_var ≤ 1 - Real.cos (freqX0 * (z0 - 2 * r - R_test)))
    (hdiam_ok : periodL0 / 2 - z0 + 4 * r ≤ periodL0 - R_test)
    (hdiam_pi : freqX0 * (periodL0 / 2 - z0 + 4 * r) < Real.pi)
    (heta0 : 0 < eta_v) (heta1 : eta_v < 1)
    (hp_tm_nn : 0 ≤ p_tilde_max) (hptm_le : p_tilde_max ≤ R_test * (2 * targetM) / q0)
    (hb_pos : 0 < b) (hb_le : b ≤ 1 - Real.cos (freqX0 * r)) (hr_pi : freqX0 * r ≤ Real.pi / 2)
    (hlv_ge1 : 1 ≤ lv) (hblv_le1 : b / lv ≤ 1)
    (hscap_eq : s_cap = b / lv) (hs0_lo : 0 ≤ s0) (hs0_hi : s0 ≤ s_cap) (hF_nn : 0 ≤ F_ub)
    (hcore_ub : ∫ u in periodDom, P.F1 u * T1 P r u ≤
      (∫ v in periodDom, P.F1 v * trigKernel p v) ^ 2 -
      (1 - lam_c) * (∫ v in periodDom, P.F1 v * trigKernel p v) *
        ((∫ v in periodDom, P.F1 v * trigKernel p v) - T1 P r 0) +
      (1 - ∫ v in periodDom, P.F1 v * trigKernel p v) * cap +
      ∫ u in {u ∈ periodDom | z0 ≤ |u|}, (P.F2 u * T2 P r (u + periodL0) + P.F2 (u + periodL0) * T2 P r u)) :
    let var_phi := (freqX0 ^ 2 / 2) * (V0 / q0)
    let gamma0 := (q0 / (2 * targetM)) ^ 2 / 3
    let c_err := (freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)
    let K_v := (1 - eta_v) * c_curv * gamma0
    let w_phi := var_phi + c_err ^ 2 / (4 * eta_v * c_curv * gamma0)
    let L := lv / b
    let e := (4 / 3 : ℝ) * targetM * r
    let J := 1 - 2 * targetM + e - deltaHi / b
    let C1 := ∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)
    let S1 := ∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)
    let M0 := ∫ v in periodDom, P.F1 v * trigKernel p v
    let a0 := T1 P r 0
    (b < K_v * p_tilde_max ^ 2 - w_phi) →
    (w_phi + 2 * s0 + s_cap ≤ 2) →
    ((s0 + w_phi) * (1 - L * (2 * s0 - s0 ^ 2)) +
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * (s_cap - s0) ≤ F_ub) →
    ((s0 + w_phi) * (1 - L * (2 * s0 - s0 ^ 2)) -
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * s0 + 3 * L * s0 ^ 2) * s0 ≤ F_ub) →
    J + (C1 ^ 2 + S1 ^ 2) / b ≤
      M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap +
      4 * (F_ub / K_v) + (lv - 1) * (P.phiGap / b) := by
  intro var_phi gamma0 c_err K_v w_phi L e J C1 S1 M0 a0 hptm_big hw_ok hF_pos hF_neg
  have hrL2 : r < periodL0 / 2 := by linarith
  let X1 := Set.Icc z0 (periodL0 / 2)
  let Y1 := Set.Icc (-periodL0 + z0 - r) (-periodL0 / 2 + r)
  let X2 := Set.Ico (-periodL0 + z0) (-periodL0 / 2)
  let Y2 := Set.Icc (z0 - r) (periodL0 / 2 + r)
  let X3 := Set.Icc (-periodL0 / 2) (-z0)
  let Y3 := Set.Icc (periodL0 / 2 - r) (periodL0 - z0 + r)
  let X4 := Set.Ioc (periodL0 / 2) (periodL0 - z0)
  let Y4 := Set.Icc (-periodL0 / 2 - r) (-z0 + r)
  have hX1_sub : X1 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1, periodL0_pos], by linarith [hx.2, periodL0_pos]⟩
  have hY1_sub : Y1 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, periodL0_pos]⟩
  have hX2_sub : X2 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, periodL0_pos]⟩
  have hY2_sub : Y2 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1, periodL0_pos], by linarith [hy.2]⟩
  have hX3_sub : X3 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1, periodL0_pos], by linarith [hx.2, periodL0_pos]⟩
  have hY3_sub : Y3 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1, periodL0_pos], by linarith [hy.2]⟩
  have hX4_sub : X4 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1, periodL0_pos], by linarith [hx.2]⟩
  have hY4_sub : Y4 ⊆ period2Dom := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, periodL0_pos]⟩
  obtain ⟨hgap1, hgap2, hgap3, hgap4⟩ := four_rect_gaps_ok hr hz0_lo hz0_hi hgap_rect hgap_rect2
  have hsub := four_rect_hgap_pos_neg P measurableSet_Icc measurableSet_Icc measurableSet_Ico measurableSet_Icc
    measurableSet_Icc measurableSet_Icc measurableSet_Ioc measurableSet_Icc
    hX1_sub hY1_sub hX2_sub hY2_sub hX3_sub hY3_sub hX4_sub hY4_sub
    (Set.disjoint_left.mpr fun _ a b => by linarith [a.1, b.2])
    (Set.disjoint_left.mpr fun _ a b => by linarith [a.1, b.2])
    (Set.disjoint_left.mpr fun _ a b => by linarith [a.2, b.1])
    (Set.disjoint_left.mpr fun _ a b => by linarith [a.2, b.1])
    (Set.disjoint_left.mpr fun _ a b => by linarith [a.2, b.1])
    (Set.disjoint_left.mpr fun _ a b => by linarith [a.2, b.1])
  have hE_lo := energy_lower_split_ge1 P hr hr1 hrL hb_pos hb_le hr_pi hlv_ge1 hsub.1 hsub.2.1 hsub.2.2
  have htau_per2 : Function.Periodic (tauPer r) period2L0 := fun t => by
    unfold period2L0; rw [show t + 2 * periodL0 = (t + periodL0) + periodL0 by ring, tauPer_per, tauPer_per]
  have htau_bd : ∃ C : ℝ, ∀ t, |tauPer r t| ≤ C := ⟨1, fun t => by rw [abs_of_nonneg (tauPer_nonneg r t)]; exact tauPer_le_one hr t⟩
  have hIcross_eq := (four_rect_gap_eq_sum P measurableSet_Icc measurableSet_Icc measurableSet_Ico measurableSet_Icc
    measurableSet_Icc measurableSet_Icc measurableSet_Ioc measurableSet_Icc
    hX1_sub hY1_sub hX2_sub hY2_sub hX3_sub hY3_sub hX4_sub hY4_sub
    hgap1 hgap2 hgap3 hgap4 (tauPer r) (tauPer_meas r) htau_per2 htau_bd).trans
    (four_rect_icross_eval P hr hz0_lo hz0_hi hgap1 hgap2 hgap3 hgap4)
  have hpen_m : Measurable (fun t => 1 - L * (1 - Real.cos (freqX0 * t))) :=
    measurable_const.sub (measurable_const.mul (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable))
  have hpen_per : Function.Periodic (fun t => 1 - L * (1 - Real.cos (freqX0 * t))) period2L0 := fun t => by
    have hx : freqX0 * (t + period2L0) = (freqX0 * t + 2 * Real.pi) + 2 * Real.pi := by
      unfold period2L0 periodL0; field_simp [freqX0_pos.ne']; ring
    dsimp only; rw [hx, Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hpen_bd : ∃ C : ℝ, ∀ t, |1 - L * (1 - Real.cos (freqX0 * t))| ≤ C := ⟨1 + 2 * L, fun t => by
    have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
    have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
    have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
    rw [abs_le]; constructor <;> nlinarith only [hL_nn, h1, h2]⟩
  have hpen_sum := four_rect_gap_eq_sum P measurableSet_Icc measurableSet_Icc measurableSet_Ico measurableSet_Icc
    measurableSet_Icc measurableSet_Icc measurableSet_Ioc measurableSet_Icc
    hX1_sub hY1_sub hX2_sub hY2_sub hX3_sub hY3_sub hX4_sub hY4_sub
    hgap1 hgap2 hgap3 hgap4 (fun t => 1 - L * (1 - Real.cos (freqX0 * t))) hpen_m hpen_per hpen_bd
  obtain ⟨hR1_le, hR2_le⟩ := doubled_rect_pair12_le P hr hrL2 hz0_lo hz0_hi hq0_pos hq0_le hV0_le hR_test hR_pi
    hc_pos hc_le hc_ub hphi_pos hzmin_pos hphi_var_le hdiam_ok hdiam_pi heta0 heta1 hp_tm_nn hptm_le
    hb_pos hlv_ge1 hblv_le1 hscap_eq hs0_lo hs0_hi hF_nn hptm_big hw_ok hF_pos hF_neg
  obtain ⟨hR3_le, hR4_le⟩ := doubled_rect_pair34_le P hr hrL2 hz0_lo hz0_hi hq0_pos hq0_le hV0_le hR_test hR_pi
    hc_pos hc_le hc_ub hphi_pos hzmin_pos hphi_var_le hdiam_ok hdiam_pi heta0 heta1 hp_tm_nn hptm_le
    hb_pos hlv_ge1 hblv_le1 hscap_eq hs0_lo hs0_hi hF_nn hptm_big hw_ok hF_pos hF_neg
  dsimp only [J, e, C1, S1, M0, a0, L] at hE_lo hIcross_eq hpen_sum hR1_le hR2_le hR3_le hR4_le ⊢
  linarith only [hE_lo, hcore_ub, hIcross_eq, hpen_sum, hR1_le, hR2_le, hR3_le, hR4_le]

end AutocorrelationC1c
