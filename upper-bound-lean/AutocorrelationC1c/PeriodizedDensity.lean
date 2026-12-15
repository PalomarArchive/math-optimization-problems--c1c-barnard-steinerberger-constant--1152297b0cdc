module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import AutocorrelationC1c.GridTrigSoundness


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

noncomputable def periodDom : Set ℝ := Set.Ioc (-periodL0 / 2) (periodL0 / 2)

theorem periodL0_pos : 0 < periodL0 := by linarith [periodL0_bracket.1]
theorem periodL0_gt_one : 1 < periodL0 := by linarith [periodL0_bracket.1]
theorem periodL0_lt_two : periodL0 < 2 := by linarith [periodL0_bracket.2]
theorem periodDom_meas : MeasurableSet periodDom := measurableSet_Ioc

noncomputable def doubleWindow (t : ℝ) : ℝ :=
  if |t| < periodL0 - 1 then 1 else 2

theorem doubleWindow_meas : Measurable doubleWindow :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const measurable_const

theorem doubleWindow_even (t : ℝ) : doubleWindow (-t) = doubleWindow t := by
  simp [doubleWindow, abs_neg]

private theorem doubleWindow_ae_one_inner :
    ∀ᵐ x ∂(volume.restrict (Set.Ioc (-(periodL0 - 1)) (periodL0 - 1))), doubleWindow x = 1 := by
  have hne : ∀ᵐ x ∂volume, x ≠ periodL0 - 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with x hx hxne
  unfold doubleWindow
  simp [abs_lt.mpr ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩]

private theorem doubleWindow_eq_two_left :
    Set.EqOn doubleWindow (fun _ => (2 : ℝ)) (Set.Ioc (-periodL0 / 2) (-(periodL0 - 1))) := by
  intro x hx; unfold doubleWindow
  have h1 : 0 < periodL0 - 1 := by linarith [periodL0_gt_one]
  have hge : periodL0 - 1 ≤ |x| := by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
  simp [not_lt_of_ge hge]

private theorem doubleWindow_eq_two_right :
    Set.EqOn doubleWindow (fun _ => (2 : ℝ)) (Set.Ioc (periodL0 - 1) (periodL0 / 2)) := by
  intro x hx; unfold doubleWindow
  have h1 : 0 < periodL0 - 1 := by linarith [periodL0_gt_one]
  have hge : periodL0 - 1 ≤ |x| := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
  simp [not_lt_of_ge hge]

theorem integral_doubleWindow : ∫ t in periodDom, doubleWindow t = 2 := by
  have h1 : 0 < periodL0 - 1 := by linarith [periodL0_gt_one]
  have h2 : periodL0 - 1 < periodL0 / 2 := by linarith [periodL0_lt_two]
  have ha : -periodL0 / 2 ≤ -(periodL0 - 1) := by linarith
  have hb : -(periodL0 - 1) ≤ periodL0 - 1 := by linarith
  have hc : periodL0 - 1 ≤ periodL0 / 2 := le_of_lt h2
  have hint : ∀ u v : ℝ, IntervalIntegrable doubleWindow volume u v := fun u v =>
    IntervalIntegrable.mono_fun' (g := fun _ => (2 : ℝ)) intervalIntegrable_const
      doubleWindow_meas.aestronglyMeasurable
      (ae_of_all _ fun x => by dsimp only; unfold doubleWindow; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  rw [show ∫ t in periodDom, doubleWindow t = ∫ t in (-periodL0 / 2)..(periodL0 / 2), doubleWindow t from
    (intervalIntegral.integral_of_le (by linarith [periodL0_pos])).symm,
    ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have i1 : ∫ t in (-periodL0 / 2)..(-(periodL0 - 1)), doubleWindow t = 2 * (-(periodL0 - 1) - (-periodL0 / 2)) := by
    rw [intervalIntegral.integral_of_le ha, setIntegral_congr_fun measurableSet_Ioc doubleWindow_eq_two_left,
      setIntegral_const, Real.volume_real_Ioc_of_le ha, smul_eq_mul]; ring
  have i2 : ∫ t in (-(periodL0 - 1))..(periodL0 - 1), doubleWindow t = (periodL0 - 1) - -(periodL0 - 1) := by
    rw [intervalIntegral.integral_of_le hb, integral_congr_ae doubleWindow_ae_one_inner,
      setIntegral_const, Real.volume_real_Ioc_of_le hb, smul_eq_mul]; ring
  have i3 : ∫ t in (periodL0 - 1)..(periodL0 / 2), doubleWindow t = 2 * (periodL0 / 2 - (periodL0 - 1)) := by
    rw [intervalIntegral.integral_of_le hc, setIntegral_congr_fun measurableSet_Ioc doubleWindow_eq_two_right,
      setIntegral_const, Real.volume_real_Ioc_of_le hc, smul_eq_mul]; ring
  rw [i1, i2, i3]; ring

theorem integral_doubleWindow_cos : ∫ t in periodDom, doubleWindow t * Real.cos (freqX0 * t) = -2 * thetaZero := by
  have hx0 : 0 < freqX0 := by unfold freqX0; norm_num
  have h1 : 0 < periodL0 - 1 := by linarith [periodL0_gt_one]
  have h2 : periodL0 - 1 < periodL0 / 2 := by linarith [periodL0_lt_two]
  have ha : -periodL0 / 2 ≤ -(periodL0 - 1) := by linarith
  have hb : -(periodL0 - 1) ≤ periodL0 - 1 := by linarith
  have hc : periodL0 - 1 ≤ periodL0 / 2 := le_of_lt h2
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t => doubleWindow t * Real.cos (freqX0 * t)) volume u v :=
    fun u v => IntervalIntegrable.mono_fun' (g := fun _ => (2 : ℝ)) intervalIntegrable_const
      (doubleWindow_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        have hw : |doubleWindow x| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        nlinarith [abs_nonneg (doubleWindow x), abs_nonneg (Real.cos (freqX0 * x)), Real.abs_cos_le_one (freqX0 * x)])
  have hcos_int : ∀ u v : ℝ, ∫ t in u..v, Real.cos (freqX0 * t) = (Real.sin (freqX0 * v) - Real.sin (freqX0 * u)) / freqX0 := by
    intro u v
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.sin (freqX0 * t) / freqX0) (f' := fun t => Real.cos (freqX0 * t))
      (fun t _ => (((Real.hasDerivAt_sin (freqX0 * t)).comp t ((hasDerivAt_id t).const_mul freqX0)).div_const freqX0).congr_deriv
        (by field_simp [hx0.ne']))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable u v)
    rw [h, sub_div]
  rw [show ∫ t in periodDom, doubleWindow t * Real.cos (freqX0 * t) =
      ∫ t in (-periodL0 / 2)..(periodL0 / 2), doubleWindow t * Real.cos (freqX0 * t) from
    (intervalIntegral.integral_of_le (by linarith [periodL0_pos])).symm,
    ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have i1 : ∫ t in (-periodL0 / 2)..(-(periodL0 - 1)), doubleWindow t * Real.cos (freqX0 * t) =
      2 * ((Real.sin (freqX0 * (-(periodL0 - 1))) - Real.sin (freqX0 * (-periodL0 / 2))) / freqX0) := by
    have hc1 : Set.EqOn (fun t => doubleWindow t * Real.cos (freqX0 * t)) (fun t => 2 * Real.cos (freqX0 * t))
        (Set.Ioc (-periodL0 / 2) (-(periodL0 - 1))) := fun x hx => by dsimp only; rw [doubleWindow_eq_two_left hx]
    rw [intervalIntegral.integral_of_le ha, setIntegral_congr_fun measurableSet_Ioc hc1,
      ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const_mul, hcos_int]
  have i2 : ∫ t in (-(periodL0 - 1))..(periodL0 - 1), doubleWindow t * Real.cos (freqX0 * t) =
      (Real.sin (freqX0 * (periodL0 - 1)) - Real.sin (freqX0 * (-(periodL0 - 1)))) / freqX0 := by
    have hc2 : ∀ᵐ x ∂(volume.restrict (Set.Ioc (-(periodL0 - 1)) (periodL0 - 1))),
        doubleWindow x * Real.cos (freqX0 * x) = Real.cos (freqX0 * x) := by
      filter_upwards [doubleWindow_ae_one_inner] with x hx; rw [hx, one_mul]
    rw [intervalIntegral.integral_of_le hb, integral_congr_ae hc2, ← intervalIntegral.integral_of_le hb, hcos_int]
  have i3 : ∫ t in (periodL0 - 1)..(periodL0 / 2), doubleWindow t * Real.cos (freqX0 * t) =
      2 * ((Real.sin (freqX0 * (periodL0 / 2)) - Real.sin (freqX0 * (periodL0 - 1))) / freqX0) := by
    have hc3 : Set.EqOn (fun t => doubleWindow t * Real.cos (freqX0 * t)) (fun t => 2 * Real.cos (freqX0 * t))
        (Set.Ioc (periodL0 - 1) (periodL0 / 2)) := fun x hx => by dsimp only; rw [doubleWindow_eq_two_right hx]
    rw [intervalIntegral.integral_of_le hc, setIntegral_congr_fun measurableSet_Ioc hc3,
      ← intervalIntegral.integral_of_le hc, intervalIntegral.integral_const_mul, hcos_int]
  rw [i1, i2, i3,
    show freqX0 * (periodL0 / 2) = Real.pi by unfold periodL0; field_simp [hx0.ne'],
    show freqX0 * (-periodL0 / 2) = -Real.pi by unfold periodL0; field_simp [hx0.ne'],
    show freqX0 * (-(periodL0 - 1)) = -(2 * Real.pi - freqX0) by unfold periodL0; field_simp [hx0.ne'],
    show freqX0 * (periodL0 - 1) = 2 * Real.pi - freqX0 by unfold periodL0; field_simp [hx0.ne'],
    Real.sin_neg, Real.sin_neg, Real.sin_pi, Real.sin_two_pi_sub]
  unfold thetaZero; ring

theorem setLIntegral_periodDom_shift {g : ℝ → ENNReal} (hg_meas : Measurable g)
    (hg_per : Function.Periodic g periodL0) (c : ℝ) :
    ∫⁻ u in periodDom, g (u + c) = ∫⁻ u in periodDom, g u := by
  have hL := periodL0_pos
  let k : ℤ := Int.floor (c / periodL0)
  let r : ℝ := c - (k : ℝ) * periodL0
  have hr0 : 0 ≤ r := by
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (c / periodL0)) hL.le
    rw [div_mul_cancel₀ _ hL.ne'] at hfl; dsimp only [r, k]; linarith
  have hrL : r < periodL0 := by
    have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (c / periodL0)) hL
    rw [div_mul_cancel₀ _ hL.ne'] at hfl; dsimp only [r, k]; linarith
  have hshift : ∀ u, g (u + c) = g (u + r) := fun u => by
    rw [show u + c = (u + r) + k • periodL0 by dsimp only [r]; simp [zsmul_eq_mul]; ring, hg_per.zsmul k]
  simp_rw [hshift]
  let a : ℝ := -periodL0 / 2
  let b : ℝ := periodL0 / 2
  have hsplit1 : periodDom = Set.Ioc a (b - r) ∪ Set.Ioc (b - r) b :=
    (Set.Ioc_union_Ioc_eq_Ioc (show a ≤ b - r by dsimp only [a, b]; linarith [hrL]) (sub_le_self b hr0)).symm
  have hsplit2 : periodDom = Set.Ioc a (a + r) ∪ Set.Ioc (a + r) b :=
    (Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right hr0) (show a + r ≤ b by dsimp only [a, b]; linarith [hrL])).symm
  have hsub : ∀ p q s : ℝ, ∫⁻ u in Set.Ioc p q, g (u + s) = ∫⁻ x in Set.Ioc (p + s) (q + s), g x := by
    intro p q s
    have hpre : (fun u => u + s) ⁻¹' Set.Ioc (p + s) (q + s) = Set.Ioc p q := by ext u; simp [Set.mem_Ioc]
    rw [← hpre, ← MeasureTheory.setLIntegral_map measurableSet_Ioc hg_meas (measurable_add_const s),
      (measurePreserving_add_right volume s).map_eq]
  conv_lhs => rw [hsplit1]
  rw [lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), hsub a (b - r) r, hsub (b - r) b r]
  have heq2 : ∫⁻ x in Set.Ioc b (b + r), g x = ∫⁻ x in Set.Ioc a (a + r), g x := by
    have hsubL := hsub a (a + r) periodL0
    rw [show a + periodL0 = b by dsimp only [a, b]; ring,
      show a + r + periodL0 = b + r by dsimp only [a, b]; ring] at hsubL
    rw [← hsubL]; congr 1; ext x; exact hg_per x
  rw [show b - r + r = b by ring, heq2, add_comm,
    ← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), ← hsplit2]

structure PeriodizedDensity where
  F : ℝ → ℝ
  G : ℝ → ℝ
  H : ℝ → ℝ
  F_meas : Measurable F
  F_nn : ∀ u, 0 ≤ F u
  F_per : Function.Periodic F periodL0
  F_int : IntegrableOn F periodDom
  F_one : ∫ u in periodDom, F u = 1
  G_meas : Measurable G
  G_nn : ∀ t, 0 ≤ G t
  G_per : Function.Periodic G periodL0
  G_even : ∀ t, G (-t) = G t
  G_int : IntegrableOn G periodDom
  G_one : ∫ t in periodDom, G t = 1
  H_meas : Measurable H
  H_nn : ∀ t, 0 ≤ H t
  H_even : ∀ t, H (-t) = H t
  H_int : IntegrableOn H periodDom
  H_ae_eq : ∀ᵐ t ∂(volume.restrict periodDom), G t = targetM * doubleWindow t + H t
  bilinear_corr : ∀ ψ : ℝ → ℝ, Measurable ψ → Function.Periodic ψ periodL0 →
    (∃ C : ℝ, ∀ t, |ψ t| ≤ C) →
    ∫ t in periodDom, G t * ψ t =
      ∫ u in periodDom, F u * (∫ v in periodDom, F v * ψ (v - u))
  fourier_deficit :
    (∫ t in periodDom, H t * (1 - Real.cos (freqX0 * t))) +
      ((∫ u in periodDom, F u * Real.cos (freqX0 * u)) ^ 2 +
       (∫ u in periodDom, F u * Real.sin (freqX0 * u)) ^ 2) = deficitDelta

theorem PeriodizedDensity.half_deficit (P : PeriodizedDensity) :
    ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H t * (1 - Real.cos (freqX0 * t)) ≤ deficitDelta / 2 := by
  have hfull : ∫ t in periodDom, P.H t * (1 - Real.cos (freqX0 * t)) ≤ deficitDelta := by
    nlinarith [P.fourier_deficit,
      sq_nonneg (∫ u in periodDom, P.F u * Real.cos (freqX0 * u)),
      sq_nonneg (∫ u in periodDom, P.F u * Real.sin (freqX0 * u))]
  let g : ℝ → ℝ := fun t => P.H t * (1 - Real.cos (freqX0 * t))
  have hg_even : ∀ t, g (-t) = g t := fun t => by dsimp only [g]; rw [P.H_even t, mul_neg, Real.cos_neg]
  have hg_int : IntegrableOn g periodDom :=
    (P.H_int.const_mul (2 : ℝ)).mono'
      (P.H_meas.mul (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t),
          abs_of_nonneg (by linarith [Real.cos_le_one (freqX0 * t)])]
        nlinarith [P.H_nn t, Real.neg_one_le_cos (freqX0 * t)]
  have hsplit : periodDom = Set.Ioc (-periodL0 / 2) 0 ∪ Set.Ioc 0 (periodL0 / 2) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [periodL0_pos]) (by linarith [periodL0_pos])).symm
  have hneg_eq : ∫ t in Set.Ioc (-periodL0 / 2) (0 : ℝ), g t = ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), g t := by
    rw [← intervalIntegral.integral_of_le (by linarith [periodL0_pos]),
      ← intervalIntegral.integral_of_le (by linarith [periodL0_pos])]
    have hcomp := intervalIntegral.integral_comp_neg (a := (-periodL0 / 2 : ℝ)) (b := (0 : ℝ)) g
    simp only [neg_zero, hg_even, show -(-periodL0 / 2) = periodL0 / 2 by ring] at hcomp
    exact hcomp
  rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg_int.mono_set (by rw [hsplit]; exact Set.subset_union_left))
    (hg_int.mono_set (by rw [hsplit]; exact Set.subset_union_right)), hneg_eq] at hfull
  linarith

theorem PeriodizedDensity.first_harmonic_le (P : PeriodizedDensity) (μ : ℝ) :
    |∫ u in periodDom, P.F u * Real.cos (freqX0 * (u - μ))| ≤ Real.sqrt deficitDelta := by
  have hFcos : IntegrableOn (fun u => P.F u * Real.cos (freqX0 * u)) periodDom :=
    P.F_int.mono' (P.F_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u)]
        nlinarith [P.F_nn u, Real.abs_cos_le_one (freqX0 * u)]
  have hFsin : IntegrableOn (fun u => P.F u * Real.sin (freqX0 * u)) periodDom :=
    P.F_int.mono' (P.F_meas.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u)]
        nlinarith [P.F_nn u, Real.abs_sin_le_one (freqX0 * u)]
  rw [show (fun u => P.F u * Real.cos (freqX0 * (u - μ))) =
      (fun u => Real.cos (freqX0 * μ) * (P.F u * Real.cos (freqX0 * u)) +
                Real.sin (freqX0 * μ) * (P.F u * Real.sin (freqX0 * u))) by ext u; rw [mul_sub, Real.cos_sub]; ring,
    integral_add (hFcos.const_mul _) (hFsin.const_mul _), integral_const_mul, integral_const_mul]
  let A := ∫ u in periodDom, P.F u * Real.cos (freqX0 * u)
  let B := ∫ u in periodDom, P.F u * Real.sin (freqX0 * u)
  have hHnn : 0 ≤ ∫ t in periodDom, P.H t * (1 - Real.cos (freqX0 * t)) :=
    integral_nonneg fun t => mul_nonneg (P.H_nn t) (by linarith [Real.cos_le_one (freqX0 * t)])
  have hAB : A ^ 2 + B ^ 2 ≤ deficitDelta := by linarith [P.fourier_deficit]
  have hcs : (Real.cos (freqX0 * μ) * A + Real.sin (freqX0 * μ) * B) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (freqX0 * μ), sq_nonneg (Real.sin (freqX0 * μ) * A - Real.cos (freqX0 * μ) * B)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_trans hcs hAB)

end AutocorrelationC1c
