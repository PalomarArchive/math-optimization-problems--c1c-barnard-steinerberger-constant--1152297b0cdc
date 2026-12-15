module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.MeanValue
public import AutocorrelationC1c.PeriodizationBridge
public import AutocorrelationC1c.Pass2Verification


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set Filter

theorem measurable_int_ceil : Measurable (Int.ceil : ℝ → ℤ) :=
  measurable_to_countable' fun k => by
    rw [show (Int.ceil : ℝ → ℤ) ⁻¹' {k} = Set.Ioc ((k : ℝ) - 1) (k : ℝ) by ext x; simp]
    exact measurableSet_Ioc

noncomputable def wrapDom (t : ℝ) : ℝ :=
  t - (Int.ceil ((t - periodL0 / 2) / periodL0) : ℝ) * periodL0

theorem wrapDom_meas : Measurable wrapDom :=
  measurable_id.sub
    ((measurable_from_top.comp (measurable_int_ceil.comp
      ((measurable_id.sub measurable_const).div_const periodL0))).mul measurable_const)

theorem wrapDom_mem (t : ℝ) : wrapDom t ∈ periodDom := by
  unfold wrapDom periodDom
  have hL := periodL0_pos
  have hm1 := mul_le_mul_of_nonneg_right (Int.le_ceil ((t - periodL0 / 2) / periodL0)) hL.le
  have hm2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((t - periodL0 / 2) / periodL0)) hL
  rw [div_mul_cancel₀ _ hL.ne'] at hm1
  rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hm2
  exact ⟨by linarith, by linarith⟩

theorem wrapDom_eq_self {t : ℝ} (ht : t ∈ periodDom) : wrapDom t = t := by
  unfold wrapDom
  have hL := periodL0_pos
  have hc : Int.ceil ((t - periodL0 / 2) / periodL0) = 0 := by
    rw [Int.ceil_eq_iff]; exact ⟨by rw [lt_div_iff₀ hL]; linarith [ht.1], by rw [div_le_iff₀ hL]; linarith [ht.2]⟩
  rw [hc]; simp

theorem wrapDom_periodic : Function.Periodic wrapDom periodL0 := fun t => by
  unfold wrapDom
  have hL := periodL0_pos.ne'
  rw [show (t + periodL0 - periodL0 / 2) / periodL0 = (t - periodL0 / 2) / periodL0 + 1 by field_simp [hL]; ring]
  have hceil : Int.ceil ((t - periodL0 / 2) / periodL0 + 1) = Int.ceil ((t - periodL0 / 2) / periodL0) + 1 := by
    rw [Int.ceil_eq_iff]; push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one ((t - periodL0 / 2) / periodL0)],
           by linarith [Int.le_ceil ((t - periodL0 / 2) / periodL0)]⟩
  rw [hceil]; push_cast; ring

theorem wrapDom_add_int (t : ℝ) (k : ℤ) : wrapDom (t + (k : ℝ) * periodL0) = wrapDom t := by
  simpa [zsmul_eq_mul] using wrapDom_periodic.zsmul k t

theorem abs_wrapDom_le (t : ℝ) : |wrapDom t| ≤ periodL0 / 2 := by
  have hm := wrapDom_mem t; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩

theorem abs_wrapDom_le_abs (t : ℝ) : |wrapDom t| ≤ |t| := by
  by_cases h : |t| ≤ periodL0 / 2
  · by_cases hneg : t = -periodL0 / 2
    · rw [hneg]
      have h1 : wrapDom (-periodL0 / 2) = periodL0 / 2 := by
        rw [← wrapDom_add_int (-periodL0 / 2) 1, show -periodL0 / 2 + ((1 : ℤ) : ℝ) * periodL0 = periodL0 / 2 by push_cast; ring]
        exact wrapDom_eq_self ⟨by linarith [periodL0_pos], le_rfl⟩
      rw [h1, abs_of_pos (by linarith [periodL0_pos]), abs_of_neg (by linarith [periodL0_pos])]; linarith
    · have hle := abs_le.mp h
      rw [wrapDom_eq_self ⟨lt_of_le_of_ne (by linarith [hle.1]) (Ne.symm hneg), hle.2⟩]
  · exact le_trans (abs_wrapDom_le t) (le_of_not_ge h)

theorem abs_wrapDom_sub_ge (a b : ℝ) : |wrapDom a| - |b| ≤ |wrapDom (a - b)| := by
  let k : ℤ := Int.ceil ((a - b - periodL0 / 2) / periodL0)
  have h1 : wrapDom a = wrapDom (wrapDom (a - b) + b) := by
    conv_lhs => rw [show a = (wrapDom (a - b) + b) + (k : ℝ) * periodL0 by unfold wrapDom; dsimp only [k]; ring]
    exact wrapDom_add_int (wrapDom (a - b) + b) k
  rw [h1]; linarith [abs_wrapDom_le_abs (wrapDom (a - b) + b), abs_add_le (wrapDom (a - b)) b]

theorem setIntegral_periodDom_shift_nonneg {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u) (hg_per : Function.Periodic g periodL0)
    (hg_int : IntegrableOn g periodDom) (c : ℝ) :
    IntegrableOn (fun u => g (u + c)) periodDom ∧
    ∫ u in periodDom, g (u + c) = ∫ u in periodDom, g u := by
  have hmeas_c : Measurable (fun u => g (u + c)) := hg_meas.comp (measurable_id.add measurable_const)
  have hm_of : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hg_meas
  have hlin := setLIntegral_periodDom_shift hm_of (fun u => by dsimp only; rw [hg_per u]) c
  have hfin : ∫⁻ u in periodDom, ENNReal.ofReal (g u) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun u => by rw [Real.eNorm_eq_ofReal (hg_nn u)]) hg_int.2
  have hint_c : IntegrableOn (fun u => g (u + c)) periodDom :=
    ⟨hmeas_c.aestronglyMeasurable, by
      show ∫⁻ u in periodDom, ‖g (u + c)‖ₑ < ⊤
      rw [show (fun u => ‖g (u + c)‖ₑ) = (fun u => ENNReal.ofReal (g (u + c))) by ext u; exact Real.eNorm_eq_ofReal (hg_nn _), hlin]
      exact hfin⟩
  exact ⟨hint_c, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => hg_nn (u + c)) hmeas_c.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => hg_nn u) hg_meas.aestronglyMeasurable, hlin]⟩

theorem setIntegral_periodDom_shift {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_per : Function.Periodic g periodL0)
    (hg_int : IntegrableOn g periodDom) (c : ℝ) :
    IntegrableOn (fun u => g (u + c)) periodDom ∧
    ∫ u in periodDom, g (u + c) = ∫ u in periodDom, g u := by
  let gp : ℝ → ℝ := fun u => max 0 (g u)
  let gn : ℝ → ℝ := fun u => max 0 (-g u)
  have hgp_m : Measurable gp := measurable_const.max hg_meas
  have hgn_m : Measurable gn := measurable_const.max hg_meas.neg
  have hgp_int : IntegrableOn gp periodDom :=
    hg_int.norm.mono' hgp_m.aestronglyMeasurable <| ae_of_all _ fun u => by
      dsimp only [gp]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
  have hgn_int : IntegrableOn gn periodDom :=
    hg_int.norm.mono' hgn_m.aestronglyMeasurable <| ae_of_all _ fun u => by
      dsimp only [gn]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le (abs_nonneg _) (neg_le_abs _)
  have hp := setIntegral_periodDom_shift_nonneg hgp_m (fun _ => le_max_left 0 _)
    (fun u => by dsimp only [gp]; rw [hg_per u]) hgp_int c
  have hn := setIntegral_periodDom_shift_nonneg hgn_m (fun _ => le_max_left 0 _)
    (fun u => by dsimp only [gn]; rw [hg_per u]) hgn_int c
  have hdec : ∀ x : ℝ, g x = gp x - gn x := fun x => by
    dsimp only [gp, gn]; by_cases h : 0 ≤ g x
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left (le_of_not_ge h), max_eq_right (by linarith)]; ring
  refine ⟨by rw [show (fun u => g (u + c)) = (fun u => gp (u + c) - gn (u + c)) by ext u; exact hdec _]; exact hp.1.sub hn.1, ?_⟩
  conv_lhs => rw [show (fun u => g (u + c)) = (fun u => gp (u + c) - gn (u + c)) by ext u; exact hdec _]
  conv_rhs => rw [show g = (fun u => gp u - gn u) by ext u; exact hdec _]
  rw [integral_sub hp.1 hn.1, integral_sub hgp_int hgn_int, hp.2, hn.2]

noncomputable def PeriodizedDensity.shift (P : PeriodizedDensity) (c : ℝ) : PeriodizedDensity where
  F := fun u => P.F (u + c)
  G := P.G
  H := P.H
  F_meas := P.F_meas.comp (measurable_id.add measurable_const)
  F_nn := fun u => P.F_nn (u + c)
  F_per := fun u => by dsimp only; rw [show u + periodL0 + c = (u + c) + periodL0 by ring]; exact P.F_per (u + c)
  F_int := (setIntegral_periodDom_shift_nonneg P.F_meas P.F_nn P.F_per P.F_int c).1
  F_one := by rw [(setIntegral_periodDom_shift_nonneg P.F_meas P.F_nn P.F_per P.F_int c).2, P.F_one]
  G_meas := P.G_meas
  G_nn := P.G_nn
  G_per := P.G_per
  G_even := P.G_even
  G_int := P.G_int
  G_one := P.G_one
  H_meas := P.H_meas
  H_nn := P.H_nn
  H_even := P.H_even
  H_int := P.H_int
  H_ae_eq := P.H_ae_eq
  bilinear_corr := fun ψ hψ_meas hψ_per ⟨C, hC⟩ => by
    rw [P.bilinear_corr ψ hψ_meas hψ_per ⟨C, hC⟩]
    have hinner : ∀ u, ∫ v in periodDom, P.F (v + c) * ψ (v - u) =
        ∫ v in periodDom, P.F v * ψ (v - (u + c)) := fun u => by
      have hm : Measurable (fun v => P.F v * ψ (v - (u + c))) :=
        P.F_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))
      have hp : Function.Periodic (fun v => P.F v * ψ (v - (u + c))) periodL0 := fun v => by
        dsimp only; rw [P.F_per v, show v + periodL0 - (u + c) = (v - (u + c)) + periodL0 by ring, hψ_per]
      have hi : IntegrableOn (fun v => P.F v * ψ (v - (u + c))) periodDom :=
        (P.F_int.const_mul C).mono' hm.aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v)]; nlinarith [P.F_nn v, hC (v - (u + c))]
      simpa [show ∀ v, v + c - (u + c) = v - u by intro v; ring] using (setIntegral_periodDom_shift hm hp hi c).2
    simp_rw [hinner]
    let outer : ℝ → ℝ := fun u => P.F u * ∫ v in periodDom, P.F v * ψ (v - u)
    have houter_per : Function.Periodic outer periodL0 := fun u => by
      dsimp only [outer]; rw [P.F_per u]; congr 1; congr 1; ext v
      have hpz := hψ_per.zsmul (-1 : ℤ) (v - u)
      simpa [zsmul_eq_mul, show v - (u + periodL0) = (v - u) + ((-1 : ℤ) : ℝ) * periodL0 by push_cast; ring] using
        congrArg (P.F v * ·) hpz
    have houter_meas : Measurable (fun u => ∫ v in periodDom, P.F v * ψ (v - u)) :=
      ((P.F_meas.comp measurable_snd).mul (hψ_meas.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right.measurable
    have houter_int : IntegrableOn outer periodDom := by
      refine (P.F_int.const_mul C).mono' (P.F_meas.mul houter_meas).aestronglyMeasurable ?_
      filter_upwards with u; dsimp only [outer]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u)]
      have hbd : |∫ v in periodDom, P.F v * ψ (v - u)| ≤ C := by
        have h1 := norm_integral_le_integral_norm (f := fun v => P.F v * ψ (v - u)) (μ := volume.restrict periodDom)
        have h2 : ∫ v in periodDom, ‖P.F v * ψ (v - u)‖ ≤ ∫ v in periodDom, C * P.F v :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (P.F_int.const_mul C) <|
            ae_of_all _ fun v => by dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v)]; nlinarith [P.F_nn v, hC (v - u)]
        rw [integral_const_mul, P.F_one, mul_one] at h2; rw [Real.norm_eq_abs] at h1; exact le_trans h1 h2
      nlinarith [P.F_nn u, hbd]
    exact (setIntegral_periodDom_shift (P.F_meas.mul houter_meas) houter_per houter_int c).2.symm
  fourier_deficit := by
    have hx0_ne : freqX0 ≠ 0 := by unfold freqX0; norm_num
    have hcos_m : Measurable (fun u => Real.cos (freqX0 * u)) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    have hsin_m : Measurable (fun u => Real.sin (freqX0 * u)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable
    have hcos_p : Function.Periodic (fun u => Real.cos (freqX0 * u)) periodL0 := fun u => by
      dsimp only; rw [show freqX0 * (u + periodL0) = freqX0 * u + 2 * Real.pi by unfold periodL0; field_simp [hx0_ne], Real.cos_add_two_pi]
    have hsin_p : Function.Periodic (fun u => Real.sin (freqX0 * u)) periodL0 := fun u => by
      dsimp only; rw [show freqX0 * (u + periodL0) = freqX0 * u + 2 * Real.pi by unfold periodL0; field_simp [hx0_ne], Real.sin_add_two_pi]
    have hFc : IntegrableOn (fun u => P.F u * Real.cos (freqX0 * u)) periodDom :=
      P.F_int.mono' (P.F_meas.mul hcos_m).aestronglyMeasurable <| ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u)]; nlinarith [P.F_nn u, Real.abs_cos_le_one (freqX0 * u)]
    have hFs : IntegrableOn (fun u => P.F u * Real.sin (freqX0 * u)) periodDom :=
      P.F_int.mono' (P.F_meas.mul hsin_m).aestronglyMeasurable <| ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u)]; nlinarith [P.F_nn u, Real.abs_sin_le_one (freqX0 * u)]
    have hCsh : ∫ u in periodDom, P.F (u + c) * Real.cos (freqX0 * u) =
        Real.cos (freqX0 * c) * (∫ u in periodDom, P.F u * Real.cos (freqX0 * u)) +
        Real.sin (freqX0 * c) * (∫ u in periodDom, P.F u * Real.sin (freqX0 * u)) := by
      have hrew : (fun u => P.F u * Real.cos (freqX0 * (u - c))) =
          (fun u => Real.cos (freqX0 * c) * (P.F u * Real.cos (freqX0 * u)) +
                    Real.sin (freqX0 * c) * (P.F u * Real.sin (freqX0 * u))) := by ext u; rw [mul_sub, Real.cos_sub]; ring
      have hmc : Measurable (fun u => P.F u * Real.cos (freqX0 * (u - c))) :=
        P.F_meas.mul (hcos_m.comp (measurable_id.sub measurable_const))
      have hsh := (setIntegral_periodDom_shift hmc
        (fun u => by rw [P.F_per u, show u + periodL0 - c = (u - c) + periodL0 by ring]; exact congrArg (P.F u * ·) (hcos_p (u - c)))
        (by rw [hrew]; exact (hFc.const_mul _).add (hFs.const_mul _)) c).2
      simp only [add_sub_cancel_right] at hsh
      rw [hsh, hrew, integral_add (hFc.const_mul _) (hFs.const_mul _), integral_const_mul, integral_const_mul]
    have hSsh : ∫ u in periodDom, P.F (u + c) * Real.sin (freqX0 * u) =
        Real.cos (freqX0 * c) * (∫ u in periodDom, P.F u * Real.sin (freqX0 * u)) -
        Real.sin (freqX0 * c) * (∫ u in periodDom, P.F u * Real.cos (freqX0 * u)) := by
      have hrew : (fun u => P.F u * Real.sin (freqX0 * (u - c))) =
          (fun u => Real.cos (freqX0 * c) * (P.F u * Real.sin (freqX0 * u)) -
                    Real.sin (freqX0 * c) * (P.F u * Real.cos (freqX0 * u))) := by ext u; rw [mul_sub, Real.sin_sub]; ring
      have hms : Measurable (fun u => P.F u * Real.sin (freqX0 * (u - c))) :=
        P.F_meas.mul (hsin_m.comp (measurable_id.sub measurable_const))
      have hsh := (setIntegral_periodDom_shift hms
        (fun u => by rw [P.F_per u, show u + periodL0 - c = (u - c) + periodL0 by ring]; exact congrArg (P.F u * ·) (hsin_p (u - c)))
        (by rw [hrew]; exact (hFs.const_mul _).sub (hFc.const_mul _)) c).2
      simp only [add_sub_cancel_right] at hsh
      rw [hsh, hrew, integral_sub (hFs.const_mul _) (hFc.const_mul _), integral_const_mul, integral_const_mul]
    rw [hCsh, hSsh]
    have hsq : (Real.cos (freqX0 * c) * (∫ u in periodDom, P.F u * Real.cos (freqX0 * u)) +
                Real.sin (freqX0 * c) * (∫ u in periodDom, P.F u * Real.sin (freqX0 * u))) ^ 2 +
               (Real.cos (freqX0 * c) * (∫ u in periodDom, P.F u * Real.sin (freqX0 * u)) -
                Real.sin (freqX0 * c) * (∫ u in periodDom, P.F u * Real.cos (freqX0 * u))) ^ 2 =
               (Real.sin (freqX0 * c) ^ 2 + Real.cos (freqX0 * c) ^ 2) *
               ((∫ u in periodDom, P.F u * Real.cos (freqX0 * u)) ^ 2 +
                (∫ u in periodDom, P.F u * Real.sin (freqX0 * u)) ^ 2) := by ring
    rw [hsq, Real.sin_sq_add_cos_sq, one_mul]; exact P.fourier_deficit

theorem PeriodizedDensity.H_integral (P : PeriodizedDensity) :
    ∫ t in periodDom, P.H t = 1 - 2 * targetM := by
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hMW_int : IntegrableOn (fun t => targetM * doubleWindow t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono' (measurable_const.mul doubleWindow_meas).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; unfold targetM doubleWindow; split_ifs <;> norm_num)
  have hsum : ∫ t in periodDom, P.G t = (∫ t in periodDom, targetM * doubleWindow t) + (∫ t in periodDom, P.H t) := by
    rw [← integral_add hMW_int P.H_int]; exact integral_congr_ae P.H_ae_eq
  rw [P.G_one, integral_const_mul, integral_doubleWindow] at hsum; linarith

theorem PeriodizedDensity.F_integrableOn_Ioc_shift (P : PeriodizedDensity) (c : ℝ) :
    IntegrableOn P.F (Set.Ioc (c - periodL0 / 2) (c + periodL0 / 2)) := by
  have hsh := (setIntegral_periodDom_shift_nonneg P.F_meas P.F_nn P.F_per P.F_int c).1
  have hpre : (fun u => u + c) ⁻¹' Set.Ioc (c - periodL0 / 2) (c + periodL0 / 2) = periodDom := by
    ext u; unfold periodDom; simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hiff := (measurePreserving_add_right volume c).integrableOn_comp_preimage (f := P.F)
    (s := Set.Ioc (c - periodL0 / 2) (c + periodL0 / 2)) (measurableEmbedding_addRight c)
  rw [hpre] at hiff; exact hiff.mp hsh

theorem PeriodizedDensity.F_intervalIntegrable (P : PeriodizedDensity) (a b : ℝ) :
    IntervalIntegrable P.F volume a b := by
  have hL := periodL0_pos
  let lo : ℝ := min a b; let hi : ℝ := max a b
  let k0 : ℤ := Int.floor ((lo - periodL0 / 2) / periodL0)
  let k1 : ℤ := Int.ceil ((hi + periodL0 / 2) / periodL0)
  have hcov : Set.Ioc lo hi ⊆ ⋃ k ∈ Finset.Icc k0 k1, Set.Ioc ((k : ℝ) * periodL0 - periodL0 / 2) ((k : ℝ) * periodL0 + periodL0 / 2) := by
    intro x hx
    let kx : ℤ := Int.ceil ((x - periodL0 / 2) / periodL0)
    have hm1 := mul_le_mul_of_nonneg_right (Int.le_ceil ((x - periodL0 / 2) / periodL0)) hL.le
    have hm2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((x - periodL0 / 2) / periodL0)) hL
    rw [div_mul_cancel₀ _ hL.ne'] at hm1; rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hm2
    have hkx_lo : k0 ≤ kx := by
      have : (k0 : ℝ) < (kx : ℝ) + 1 := by
        have h1 := Int.floor_le ((lo - periodL0 / 2) / periodL0)
        have h2 := div_lt_div_of_pos_right (show lo - periodL0 / 2 < x - periodL0 / 2 by linarith [hx.1]) hL
        have h3 := Int.le_ceil ((x - periodL0 / 2) / periodL0)
        dsimp only [k0, kx]; linarith
      have : k0 < kx + 1 := by exact_mod_cast this
      omega
    have hkx_hi : kx ≤ k1 := by
      have : (kx : ℝ) < (k1 : ℝ) + 1 := by
        have h1 := Int.ceil_lt_add_one ((x - periodL0 / 2) / periodL0)
        have h2 := div_le_div_of_nonneg_right (show x - periodL0 / 2 ≤ hi + periodL0 / 2 by linarith [hx.2]) hL.le
        have h3 := Int.le_ceil ((hi + periodL0 / 2) / periodL0)
        dsimp only [kx, k1]; linarith
      have : kx < k1 + 1 := by exact_mod_cast this
      omega
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hkx_lo, hkx_hi⟩) ⟨by dsimp only [kx]; linarith, by dsimp only [kx]; linarith⟩
  have hint_lo_hi : IntegrableOn P.F (Set.Ioc lo hi) :=
    (integrableOn_finset_iUnion.mpr fun (k : ℤ) _ => P.F_integrableOn_Ioc_shift ((k : ℝ) * periodL0)).mono_set hcov
  exact ⟨hint_lo_hi.mono_set (Set.Ioc_subset_Ioc (min_le_left a b) (le_max_right a b)),
         hint_lo_hi.mono_set (Set.Ioc_subset_Ioc (min_le_right a b) (le_max_left a b))⟩

noncomputable def windowMass (P : PeriodizedDensity) (R u : ℝ) : ℝ :=
  ∫ x in (u - R)..(u + R), P.F x

theorem windowMass_continuous (P : PeriodizedDensity) (R : ℝ) : Continuous (windowMass P R) := by
  have hprim := intervalIntegral.continuous_primitive (fun a b => P.F_intervalIntegrable a b) 0
  rw [show windowMass P R = fun u => (∫ t in (0 : ℝ)..(u + R), P.F t) - (∫ t in (0 : ℝ)..(u - R), P.F t) by
    ext u; unfold windowMass
    linarith [intervalIntegral.integral_add_adjacent_intervals (P.F_intervalIntegrable 0 (u - R)) (P.F_intervalIntegrable (u - R) (u + R))]]
  exact (hprim.comp (continuous_id.add continuous_const)).sub (hprim.comp (continuous_id.sub continuous_const))

theorem windowMass_periodic (P : PeriodizedDensity) (R : ℝ) : Function.Periodic (windowMass P R) periodL0 := fun u => by
  unfold windowMass
  have hsub := intervalIntegral.integral_comp_add_right (a := u - R) (b := u + R) P.F periodL0
  rw [show (fun x => P.F (x + periodL0)) = P.F from funext P.F_per,
    show u - R + periodL0 = u + periodL0 - R by ring,
    show u + R + periodL0 = u + periodL0 + R by ring] at hsub
  exact hsub.symm

theorem windowMass_nonneg (P : PeriodizedDensity) {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : 0 ≤ windowMass P R u :=
  intervalIntegral.integral_nonneg (by linarith) (fun x _ => P.F_nn x)

theorem exists_windowMass_max (P : PeriodizedDensity) (R : ℝ) :
    ∃ u0 : ℝ, ∀ u : ℝ, windowMass P R u ≤ windowMass P R u0 := by
  obtain ⟨u0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, periodL0_pos.le⟩ (windowMass_continuous P R).continuousOn
  refine ⟨u0, fun u => ?_⟩
  let k : ℤ := Int.floor (u / periodL0)
  let r : ℝ := u - (k : ℝ) * periodL0
  have hL := periodL0_pos
  have hr_mem : r ∈ Set.Icc (0 : ℝ) periodL0 := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (u / periodL0)) hL.le
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / periodL0)) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h1; rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h2
    dsimp only [r, k]; exact ⟨by linarith, by linarith⟩
  rw [show u = r + k • periodL0 by dsimp only [r]; simp [zsmul_eq_mul], (windowMass_periodic P R).zsmul k]
  exact hmax hr_mem

theorem trapKernel_nonneg (t : ℝ) : 0 ≤ trapKernel t := by
  have hr2 : 0 < paramR2 := by unfold paramR2 paramAlpha paramR; norm_num
  unfold trapKernel; split_ifs with h1 h2
  · norm_num
  · exact div_nonneg (by linarith) (by linarith)
  · norm_num

theorem trapKernel_le_one (t : ℝ) : trapKernel t ≤ 1 := by
  have hr2 : 0 < paramR2 := by unfold paramR2 paramAlpha paramR; norm_num
  have hsub : paramR - paramAlpha * paramR = 2 * paramR2 := by unfold paramR2 paramAlpha paramR; norm_num
  unfold trapKernel; split_ifs with h1 h2
  · norm_num
  · rw [div_le_one (by linarith)]; linarith
  · norm_num

theorem trapKernel_meas : Measurable trapKernel :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      ((measurable_const.sub continuous_abs.measurable).div_const _) measurable_const)

theorem trapKernel_wrapDom_eq_conv (t : ℝ) :
    trapKernel (wrapDom t) =
      (1 / (2 * paramR2)) * ∫ y in (-paramR2)..paramR2,
        if |wrapDom (t - y)| ≤ paramR1 then (1 : ℝ) else 0 := by
  have hr2 : 0 < paramR2 := by unfold paramR2 paramAlpha paramR; norm_num
  have hr1_eq : paramR1 - paramR2 = paramAlpha * paramR := by unfold paramR1 paramR2 paramAlpha paramR; norm_num
  have hr_eq : paramR1 + paramR2 = paramR := by unfold paramR1 paramR2 paramAlpha paramR; norm_num
  have hL_big : paramR + paramR2 < periodL0 / 2 := by
    have := periodL0_bracket.1; unfold paramR2 paramAlpha paramR; norm_num at *; linarith
  let w : ℝ := wrapDom t
  have hwrap_sub : ∀ y ∈ Set.Icc (-paramR2) paramR2, (|wrapDom (t - y)| ≤ paramR1 ↔ |w - y| ≤ paramR1) := by
    intro y hy
    have hy_abs : |y| ≤ paramR2 := abs_le.mpr hy
    by_cases hw : |w| ≤ paramR
    · have hsmall : |w - y| < periodL0 / 2 := by linarith [abs_sub w y]
      have hlt := abs_lt.mp hsmall
      have hsame : wrapDom (t - y) = w - y := by
        have hdiff : w - y + (Int.ceil ((t - periodL0 / 2) / periodL0) : ℝ) * periodL0 = t - y := by
          dsimp only [w]; unfold wrapDom; ring
        rw [← hdiff, wrapDom_add_int, wrapDom_eq_self ⟨by linarith [hlt.1], le_of_lt hlt.2⟩]
      rw [hsame]
    · have hgt : paramR < |w| := lt_of_not_ge hw
      have h1 : paramR1 < |wrapDom (t - y)| := by linarith [abs_wrapDom_sub_ge t y]
      have h2 : paramR1 < |w - y| := by linarith [abs_sub_abs_le_abs_sub w y]
      exact ⟨fun h => absurd h (not_le_of_gt h1), fun h => absurd h (not_le_of_gt h2)⟩
  have hint_congr : ∫ y in (-paramR2)..paramR2, (if |wrapDom (t - y)| ≤ paramR1 then (1 : ℝ) else 0) =
      ∫ y in (-paramR2)..paramR2, (if |w - y| ≤ paramR1 then (1 : ℝ) else 0) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith : -paramR2 ≤ paramR2)] at hy
    by_cases h : |w - y| ≤ paramR1
    · simp only [h, ↓reduceIte, (hwrap_sub y hy).mpr h]
    · simp only [h, show ¬ |wrapDom (t - y)| ≤ paramR1 from fun hc => h ((hwrap_sub y hy).mp hc), ↓reduceIte]
  rw [hint_congr]
  let a : ℝ := max (-paramR2) (w - paramR1)
  let b : ℝ := min paramR2 (w + paramR1)
  have h1d : ∫ y in (-paramR2)..paramR2, (if |w - y| ≤ paramR1 then (1 : ℝ) else 0) = max 0 (b - a) := by
    rw [intervalIntegral.integral_of_le (by linarith : -paramR2 ≤ paramR2)]
    have hset : (fun y : ℝ => if |w - y| ≤ paramR1 then (1 : ℝ) else 0) =
        Set.indicator (Set.Icc (w - paramR1) (w + paramR1)) (fun _ => (1 : ℝ)) := by
      ext y; unfold Set.indicator
      have hiff : |w - y| ≤ paramR1 ↔ y ∈ Set.Icc (w - paramR1) (w + paramR1) := by
        rw [abs_le, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases h : |w - y| ≤ paramR1
      · simp only [h, hiff.mp h, ↓reduceIte]
      · simp only [h, show ¬ y ∈ Set.Icc (w - paramR1) (w + paramR1) from fun hc => h (hiff.mpr hc), ↓reduceIte]
    rw [hset, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    have hvol_eq : volume (Set.Ioc (-paramR2) paramR2 ∩ Set.Icc (w - paramR1) (w + paramR1)) = volume (Set.Ioc a b) := by
      have hsub1 : Set.Ioo a b ⊆ Set.Ioc (-paramR2) paramR2 ∩ Set.Icc (w - paramR1) (w + paramR1) := fun y ⟨hy1, hy2⟩ =>
        ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy1, le_of_lt (lt_of_lt_of_le hy2 (min_le_left _ _))⟩,
         ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) hy1), le_of_lt (lt_of_lt_of_le hy2 (min_le_right _ _))⟩⟩
      have hsub2 : Set.Ioc (-paramR2) paramR2 ∩ Set.Icc (w - paramR1) (w + paramR1) ⊆ Set.Icc a b :=
        fun y ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨max_le (le_of_lt h1) h3, le_min h2 h4⟩
      have hle_ab : volume (Set.Ioc (-paramR2) paramR2 ∩ Set.Icc (w - paramR1) (w + paramR1)) ≤ volume (Set.Ioc a b) := by
        rw [measure_congr (Ioc_ae_eq_Icc (a := a) (b := b))]; exact measure_mono hsub2
      have hge_ab : volume (Set.Ioc a b) ≤ volume (Set.Ioc (-paramR2) paramR2 ∩ Set.Icc (w - paramR1) (w + paramR1)) := by
        rw [← measure_congr (Ioo_ae_eq_Ioc (a := a) (b := b))]; exact measure_mono hsub1
      exact le_antisymm hle_ab hge_ab
    rw [Measure.real, hvol_eq, Real.volume_Ioc]
    by_cases hba : 0 ≤ b - a
    · rw [ENNReal.toReal_ofReal hba, max_eq_right hba]
    · have hle0 : b - a ≤ 0 := le_of_lt (lt_of_not_ge hba)
      rw [ENNReal.ofReal_of_nonpos hle0, ENNReal.toReal_zero, max_eq_left hle0]
  rw [h1d]; unfold trapKernel; dsimp only [a, b]
  split_ifs with h1 h2
  · have hle := abs_le.mp h1
    have ha_eq : max (-paramR2) (w - paramR1) = -paramR2 := max_eq_left (by linarith [hle.1, hr1_eq])
    have hb_eq : min paramR2 (w + paramR1) = paramR2 := min_eq_left (by linarith [hle.2, hr1_eq])
    rw [ha_eq, hb_eq, max_eq_right (by linarith [hr2])]
    field_simp [hr2.ne']; ring
  · have hle := abs_le.mp h2; have hgt : paramAlpha * paramR < |w| := lt_of_not_ge h1
    have har_nn : 0 ≤ paramAlpha * paramR := by unfold paramAlpha paramR; norm_num
    by_cases hw0 : 0 ≤ w
    · rw [abs_of_nonneg hw0] at hgt ⊢
      have ha_eq : max (-paramR2) (w - paramR1) = w - paramR1 := max_eq_right (by linarith [hr1_eq])
      have hb_eq : min paramR2 (w + paramR1) = paramR2 := min_eq_left (by linarith [hr1_eq, har_nn, hr2])
      rw [ha_eq, hb_eq, max_eq_right (by linarith [hle.2, hr_eq])]
      field_simp [hr2.ne']; linarith [hr_eq]
    · rw [abs_of_neg (lt_of_not_ge hw0)] at hgt ⊢
      have ha_eq : max (-paramR2) (w - paramR1) = -paramR2 := max_eq_left (by linarith [hr1_eq, har_nn, hr2])
      have hb_eq : min paramR2 (w + paramR1) = w + paramR1 := min_eq_right (by linarith [hr1_eq])
      rw [ha_eq, hb_eq, max_eq_right (by linarith [hle.1, hr_eq])]
      field_simp [hr2.ne']; linarith [hr_eq]
  · have hgt : paramR < |w| := lt_of_not_ge h2
    have hnonpos : min paramR2 (w + paramR1) - max (-paramR2) (w - paramR1) ≤ 0 := by
      by_cases hw0 : 0 ≤ w
      · rw [abs_of_nonneg hw0] at hgt; linarith [min_le_left paramR2 (w + paramR1), le_max_right (-paramR2) (w - paramR1)]
      · rw [abs_of_neg (lt_of_not_ge hw0)] at hgt; linarith [min_le_right paramR2 (w + paramR1), le_max_left (-paramR2) (w - paramR1)]
    rw [max_eq_left hnonpos, mul_zero]

end AutocorrelationC1c
