module

public import AutocorrelationC1c.ConcentrationBounds


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

noncomputable def periodicArc (c δ t : ℝ) : ℝ :=
  if |wrapDom (t - c)| ≤ δ then 1 else 0

theorem periodicArc_meas (c δ : ℝ) : Measurable (periodicArc c δ) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
    (wrapDom_meas.comp (measurable_id.sub measurable_const))) measurable_const)
    measurable_const measurable_const

theorem periodicArc_periodic (c δ : ℝ) : Function.Periodic (periodicArc c δ) periodL0 := fun t => by
  unfold periodicArc; rw [show t + periodL0 - c = (t - c) + periodL0 by ring, wrapDom_periodic]

theorem periodicArc_nonneg (c δ t : ℝ) : 0 ≤ periodicArc c δ t := by unfold periodicArc; split_ifs <;> norm_num
theorem periodicArc_le_one (c δ t : ℝ) : periodicArc c δ t ≤ 1 := by unfold periodicArc; split_ifs <;> norm_num

theorem periodicArc_integral (c δ : ℝ) (hδ0 : 0 < δ) (hδL : δ < periodL0 / 2) :
    ∫ t in periodDom, periodicArc c δ t = 2 * δ := by
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn (periodicArc c δ) periodDom :=
    (integrableOn_const (C := (1 : ℝ)) hdom_fin).mono' (periodicArc_meas c δ).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (periodicArc_nonneg c δ t)]; exact periodicArc_le_one c δ t
  rw [← (setIntegral_periodDom_shift_nonneg (periodicArc_meas c δ) (periodicArc_nonneg c δ)
    (periodicArc_periodic c δ) hint c).2]
  have hsub : Set.Icc (-δ) δ ⊆ periodDom := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : Set.EqOn (fun t => periodicArc c δ (t + c)) (Set.indicator (Set.Icc (-δ) δ) (fun _ => (1 : ℝ))) periodDom := by
    intro t ht; dsimp only; unfold periodicArc; rw [add_sub_cancel_right, wrapDom_eq_self ht]
    by_cases h : t ∈ Set.Icc (-δ) δ
    · simp [h, abs_le.mpr h]
    · simp [h, show ¬ |t| ≤ δ from fun hc' => h (abs_le.mp hc')]
  rw [setIntegral_congr_fun periodDom_meas hc, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr hsub, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring

theorem periodicArc_nowrap {c δ t : ℝ} (ht : t ∈ periodDom) (hsmall : |c| + δ < periodL0 / 2)
    (hle : |wrapDom (t - c)| ≤ δ) : |t - c| ≤ δ := by
  have hL := periodL0_pos
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hle
  have htc : t - c ∈ periodDom := by
    have ht_abs : |t| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hle_sum : |t - c| ≤ periodL0 / 2 + |c| := le_trans (abs_sub t c) (by linarith)
    by_contra hnot
    simp only [periodDom, Set.mem_Ioc] at hnot; push Not at hnot
    by_cases h1 : -periodL0 / 2 < t - c
    · have hgt := hnot h1
      have hub : t - c ≤ periodL0 / 2 + |c| := le_trans (le_abs_self _) hle_sum
      have hweq : wrapDom (t - c) = t - c - periodL0 := by
        rw [← wrapDom_add_int (t - c) (-1),
          wrapDom_eq_self (show (t - c) + ((-1 : ℤ) : ℝ) * periodL0 ∈ periodDom by push_cast; exact ⟨by linarith, by linarith⟩)]
        push_cast; ring
      rw [hweq, abs_of_neg (by linarith)] at hle; linarith
    · have hle' := le_of_not_gt h1
      have hlb : -(periodL0 / 2 + |c|) ≤ t - c := by linarith [neg_le_abs (t - c)]
      have hweq : wrapDom (t - c) = t - c + periodL0 := by
        rw [← wrapDom_add_int (t - c) 1,
          wrapDom_eq_self (show (t - c) + ((1 : ℤ) : ℝ) * periodL0 ∈ periodDom by push_cast; exact ⟨by linarith, by linarith⟩)]
        push_cast; ring
      rw [hweq, abs_of_pos (by linarith)] at hle; linarith
  rwa [wrapDom_eq_self htc] at hle

theorem periodicArc_wrap_dist_ge {c δ dB t : ℝ} (ht : t ∈ periodDom) (hδ0 : 0 < δ) (hδL : δ < periodL0 / 2)
    (hdB0 : 0 < dB) (hdB_c : dB ≤ |c| - δ) (hwrap : dB ≤ periodL0 - (|c| + δ))
    (hle : |wrapDom (t - c)| ≤ δ) : dB ≤ |t| := by
  let k : ℤ := Int.ceil ((t - c - periodL0 / 2) / periodL0)
  have heq : t = c + (k : ℝ) * periodL0 + wrapDom (t - c) := by unfold wrapDom; dsimp only [k]; ring
  have ht_le : |t| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hk_abs : |c + (k : ℝ) * periodL0| ≤ periodL0 / 2 + δ := by
    have := abs_sub t (wrapDom (t - c)); rw [show t - wrapDom (t - c) = c + (k : ℝ) * periodL0 by linarith] at this; linarith
  have hk_le1 : -1 ≤ k ∧ k ≤ 1 := by
    constructor
    · by_contra hlt; push Not at hlt
      have hkle : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      have h1 : 2 * periodL0 - |c| ≤ -(c + (k : ℝ) * periodL0) := by nlinarith [le_abs_self c, neg_le_abs c, periodL0_pos]
      linarith [le_trans h1 (le_trans (neg_le_abs _) hk_abs)]
    · by_contra hgt'; push Not at hgt'
      have hkge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have h1 : 2 * periodL0 - |c| ≤ c + (k : ℝ) * periodL0 := by nlinarith [le_abs_self c, neg_le_abs c, periodL0_pos]
      linarith [le_trans h1 (le_trans (le_abs_self _) hk_abs)]
  have hck_ge : dB + δ ≤ |c + (k : ℝ) * periodL0| := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp; linarith
    · by_cases hk1 : k = 1
      · rw [hk1]; push_cast; rw [one_mul]
        have := abs_sub_abs_le_abs_sub periodL0 (-c)
        rw [abs_of_pos periodL0_pos, abs_neg, show periodL0 - -c = c + periodL0 by ring] at this; linarith
      · have hkm1 : k = -1 := by omega
        rw [hkm1]; push_cast; rw [neg_one_mul]
        have := abs_sub_abs_le_abs_sub periodL0 c
        rw [abs_of_pos periodL0_pos, abs_sub_comm, show c - periodL0 = c + -periodL0 by ring] at this; linarith
  have htri := abs_sub_abs_le_abs_sub (c + (k : ℝ) * periodL0) (-(wrapDom (t - c)))
  rw [abs_neg, show c + (k : ℝ) * periodL0 - -wrapDom (t - c) = t by linarith] at htri
  linarith

private theorem prod_le_corr_periodicArc (P : PeriodizedDensity) {E : Set ℝ} {cE rE z : ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ periodDom)
    (hE_diam : ∀ u ∈ E, |u - cE| ≤ rE) (hrE_nn : 0 ≤ rE) (hδ_lt : paramR1 + rE < periodL0 / 2) :
    (∫ u in E, P.F u) * windowMass P paramR1 z ≤ ∫ t in periodDom, P.G t * periodicArc (z - cE) (paramR1 + rE) t := by
  let c : ℝ := z - cE
  let δ : ℝ := paramR1 + rE
  have hr1_pos : 0 < paramR1 := by unfold paramR1 paramAlpha paramR; norm_num
  have hr1_half : paramR1 < periodL0 / 2 := by have := periodL0_bracket.1; unfold paramR1 paramAlpha paramR; linarith
  rw [P.bilinear_corr (periodicArc c δ) (periodicArc_meas c δ) (periodicArc_periodic c δ)
    ⟨1, fun t => by rw [abs_of_nonneg (periodicArc_nonneg c δ t)]; exact periodicArc_le_one c δ t⟩]
  have hinner : ∀ u ∈ E, windowMass P paramR1 z ≤ ∫ v in periodDom, P.F v * periodicArc c δ (v - u) := by
    intro u hu
    have hm_v : Measurable (fun v => P.F v * periodicArc c δ (v - u)) :=
      P.F_meas.mul ((periodicArc_meas c δ).comp (measurable_id.sub measurable_const))
    have hp_v : Function.Periodic (fun v => P.F v * periodicArc c δ (v - u)) periodL0 := fun v => by
      dsimp only; rw [P.F_per v, show v + periodL0 - u = (v - u) + periodL0 by ring, periodicArc_periodic]
    have hi_v : IntegrableOn (fun v => P.F v * periodicArc c δ (v - u)) periodDom :=
      P.F_int.mono' hm_v.aestronglyMeasurable <| ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (periodicArc_nonneg c δ _)]
        nlinarith [P.F_nn v, periodicArc_le_one c δ (v - u)]
    have hsh := setIntegral_periodDom_shift_nonneg hm_v (fun v => mul_nonneg (P.F_nn v) (periodicArc_nonneg c δ _)) hp_v hi_v z
    rw [← hsh.2]
    have hwin_eq : windowMass P paramR1 z = ∫ w in Set.Icc (-paramR1) paramR1, P.F (w + z) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by linarith : -paramR1 ≤ paramR1), intervalIntegral.integral_comp_add_right]
      unfold windowMass; rw [show -paramR1 + z = z - paramR1 by ring, show paramR1 + z = z + paramR1 by ring]
    have hsub_r1 : Set.Icc (-paramR1) paramR1 ⊆ periodDom := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hcongr : Set.EqOn (fun w => P.F (w + z)) (fun w => P.F (w + z) * periodicArc c δ (w + z - u)) (Set.Icc (-paramR1) paramR1) := fun w hw => by
      have hdiff : |(w + z - u) - c| ≤ δ := by
        rw [show (w + z - u) - c = w - (u - cE) by dsimp only [c]; ring]
        linarith [abs_sub w (u - cE), abs_le.mpr hw, hE_diam u hu]
      have hmem : (w + z - u) - c ∈ periodDom := ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩
      dsimp only; unfold periodicArc; rw [wrapDom_eq_self hmem]; simp [hdiff]
    rw [hwin_eq, setIntegral_congr_fun measurableSet_Icc hcongr]
    exact setIntegral_mono_set hsh.1 (ae_of_all _ fun w => mul_nonneg (P.F_nn _) (periodicArc_nonneg c δ _))
      (Filter.Eventually.of_forall hsub_r1)
  have houter_int : IntegrableOn (fun u => P.F u * ∫ v in periodDom, P.F v * periodicArc c δ (v - u)) periodDom :=
    P.F_int.mono' (P.F_meas.mul ((P.F_meas.comp measurable_snd).mul
      ((periodicArc_meas c δ).comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        have hnn : 0 ≤ ∫ v in periodDom, P.F v * periodicArc c δ (v - u) :=
          setIntegral_nonneg periodDom_meas fun v _ => mul_nonneg (P.F_nn v) (periodicArc_nonneg c δ (v - u))
        have hbd : ∫ v in periodDom, P.F v * periodicArc c δ (v - u) ≤ 1 := by
          calc ∫ v in periodDom, P.F v * periodicArc c δ (v - u) ≤ ∫ v in periodDom, P.F v :=
                setIntegral_mono_on (P.F_int.mono' (P.F_meas.mul ((periodicArc_meas c δ).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
                  (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn v), abs_of_nonneg (periodicArc_nonneg c δ _)]; nlinarith [P.F_nn v, periodicArc_le_one c δ (v - u)]))
                  P.F_int periodDom_meas fun v _ => by nlinarith [P.F_nn v, periodicArc_le_one c δ (v - u)]
            _ = 1 := P.F_one
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nn u), abs_of_nonneg hnn]; nlinarith [P.F_nn u]
  calc (∫ u in E, P.F u) * windowMass P paramR1 z
      = ∫ u in E, windowMass P paramR1 z * P.F u := by rw [integral_const_mul, mul_comm]
    _ ≤ ∫ u in E, P.F u * ∫ v in periodDom, P.F v * periodicArc c δ (v - u) :=
        setIntegral_mono_on ((P.F_int.mono_set hE_sub).const_mul _) (houter_int.mono_set hE_sub) hE_meas fun u hu => by
          nlinarith [P.F_nn u, hinner u hu]
    _ ≤ ∫ u in periodDom, P.F u * ∫ v in periodDom, P.F v * periodicArc c δ (v - u) :=
        setIntegral_mono_set houter_int
          (ae_of_all _ fun u => mul_nonneg (P.F_nn u) (setIntegral_nonneg periodDom_meas fun v _ => mul_nonneg (P.F_nn v) (periodicArc_nonneg c δ _)))
          (Filter.Eventually.of_forall hE_sub)

private theorem corr_periodicArc_unwrapped (P : PeriodizedDensity) {c δ dA : ℝ}
    (hδ0 : 0 < δ) (hδL : δ < periodL0 / 2) (hdA0 : 0 < dA) (hxA_pi : freqX0 * dA ≤ Real.pi)
    (hsepA : dA ≤ |c| - δ) (hA : |c| + δ ≤ periodL0 - 1) :
    ∫ t in periodDom, P.G t * periodicArc c δ t ≤
      2 * targetM * δ + (deficitDelta / 2) / (1 - Real.cos (freqX0 * dA)) := by
  have hx0_pos : 0 < freqX0 := by unfold freqX0; norm_num
  have hsmall : |c| + δ < periodL0 / 2 := by linarith [periodL0_lt_two]
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hψ_int : IntegrableOn (periodicArc c δ) periodDom :=
    (integrableOn_const (C := (1 : ℝ)) hdom_fin).mono' (periodicArc_meas c δ).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (periodicArc_nonneg c δ t)]; exact periodicArc_le_one c δ t
  have hWψ_int : IntegrableOn (fun t => targetM * doubleWindow t * periodicArc c δ t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono'
      ((measurable_const.mul doubleWindow_meas).mul (periodicArc_meas c δ)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicArc_nonneg c δ t)]
        have hm : |targetM * doubleWindow t| ≤ 2 := by unfold targetM doubleWindow; split_ifs <;> norm_num
        nlinarith [abs_nonneg (targetM * doubleWindow t), periodicArc_le_one c δ t]
  have hHψ_int : IntegrableOn (fun t => P.H t * periodicArc c δ t) periodDom :=
    P.H_int.mono' (P.H_meas.mul (periodicArc_meas c δ)).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (periodicArc_nonneg c δ t)]
      nlinarith [P.H_nn t, periodicArc_le_one c δ t]
  have hsp : ∫ t in periodDom, P.G t * periodicArc c δ t =
      (∫ t in periodDom, targetM * doubleWindow t * periodicArc c δ t) + (∫ t in periodDom, P.H t * periodicArc c δ t) := by
    rw [← integral_add hWψ_int hHψ_int]; exact integral_congr_ae (by filter_upwards [P.H_ae_eq] with t ht; rw [ht]; ring)
  have hW_le : ∫ t in periodDom, targetM * doubleWindow t * periodicArc c δ t ≤ 2 * targetM * δ := by
    have hne : ∀ᵐ t ∂(volume.restrict periodDom), t ≠ periodL0 - 1 ∧ t ≠ -(periodL0 - 1) :=
      ae_restrict_of_ae ((by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ periodL0 - 1).and (by rw [ae_iff]; simp))
    have hae : ∀ᵐ t ∂(volume.restrict periodDom), targetM * doubleWindow t * periodicArc c δ t ≤ targetM * periodicArc c δ t := by
      filter_upwards [ae_restrict_mem periodDom_meas, hne] with t ht ⟨hne1, hne2⟩
      unfold periodicArc; split_ifs with hle
      · have ht_le : |t| ≤ periodL0 - 1 := by
          have := abs_add_le (t - c) c; rw [sub_add_cancel] at this; linarith [periodicArc_nowrap ht hsmall hle]
        have ht_lt : |t| < periodL0 - 1 := lt_of_le_of_ne ht_le fun heq => by
          rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
          · exact hne1 h1
          · exact hne2 h2
        unfold doubleWindow; simp [ht_lt]
      · simp
    calc ∫ t in periodDom, targetM * doubleWindow t * periodicArc c δ t
        ≤ ∫ t in periodDom, targetM * periodicArc c δ t := integral_mono_ae hWψ_int (hψ_int.const_mul targetM) hae
      _ = 2 * targetM * δ := by rw [integral_const_mul, periodicArc_integral c δ hδ0 hδL]; ring
  have hdenA_pos : 0 < 1 - Real.cos (freqX0 * dA) := by
    simpa using Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      (⟨by positivity, hxA_pi⟩ : freqX0 * dA ∈ Set.Icc 0 Real.pi) (by positivity)
  have hHcos_int : IntegrableOn (fun t => P.H t * (1 - Real.cos (freqX0 * t))) periodDom :=
    (P.H_int.const_mul 2).mono'
      (P.H_meas.mul (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (by linarith [Real.cos_le_one (freqX0 * t)])]
        nlinarith [P.H_nn t, Real.neg_one_le_cos (freqX0 * t)]
  have hcos_ge : ∀ t ∈ periodDom, |t - c| ≤ δ → 1 - Real.cos (freqX0 * dA) ≤ 1 - Real.cos (freqX0 * t) := by
    intro t ht htc
    have ht_ge : dA ≤ |t| := by have := abs_sub_abs_le_abs_sub c t; rw [abs_sub_comm] at this; linarith
    have hcos_abs : Real.cos (freqX0 * t) = Real.cos (freqX0 * |t|) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0]
      · rw [abs_of_neg ht0, mul_neg, Real.cos_neg]
    rw [hcos_abs]
    have hxt_pi : freqX0 * |t| ≤ Real.pi := by
      have hLpi : freqX0 * (periodL0 / 2) = Real.pi := by unfold periodL0; field_simp [hx0_pos.ne']
      nlinarith [abs_le.mpr ⟨by linarith [ht.1], ht.2⟩]
    linarith [Real.strictAntiOn_cos.antitoneOn (⟨by positivity, hxA_pi⟩ : freqX0 * dA ∈ Set.Icc 0 Real.pi)
      (⟨by positivity, hxt_pi⟩ : freqX0 * |t| ∈ Set.Icc 0 Real.pi) (mul_le_mul_of_nonneg_left ht_ge hx0_pos.le)]
  have hsp_dom : periodDom = Set.Ioc (-periodL0 / 2) 0 ∪ Set.Ioc 0 (periodL0 / 2) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [periodL0_pos]) (by linarith [periodL0_pos])).symm
  have hH_le : ∫ t in periodDom, P.H t * periodicArc c δ t ≤ (deficitDelta / 2) / (1 - Real.cos (freqX0 * dA)) := by
    rw [hsp_dom, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hHψ_int.mono_set (by rw [hsp_dom]; exact Set.subset_union_left))
      (hHψ_int.mono_set (by rw [hsp_dom]; exact Set.subset_union_right))]
    rcases le_or_gt 0 c with hc0 | hc0
    · have hc_ge : dA + δ ≤ c := by rw [abs_of_nonneg hc0] at hsepA; linarith
      have hleft0 : ∫ t in Set.Ioc (-periodL0 / 2) (0 : ℝ), P.H t * periodicArc c δ t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          unfold periodicArc; split_ifs with hle
          · linarith [(abs_le.mp (periodicArc_nowrap (by rw [hsp_dom]; exact Or.inl ht) hsmall hle)).1, ht.2]
          · simp
      rw [hleft0, zero_add]
      have hle_r : ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H t * periodicArc c δ t ≤
          (1 / (1 - Real.cos (freqX0 * dA))) * ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H t * (1 - Real.cos (freqX0 * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hHψ_int.mono_set (by rw [hsp_dom]; exact Set.subset_union_right))
          ((hHcos_int.mono_set (by rw [hsp_dom]; exact Set.subset_union_right)).const_mul _) measurableSet_Ioc fun t ht => ?_
        unfold periodicArc; split_ifs with hle
        · have hmem : t ∈ periodDom := by rw [hsp_dom]; exact Or.inr ht
          rw [one_div_mul_eq_div, le_div_iff₀ hdenA_pos]; nlinarith [P.H_nn t, hcos_ge t hmem (periodicArc_nowrap hmem hsmall hle)]
        · rw [mul_zero]; exact mul_nonneg (by positivity) (mul_nonneg (P.H_nn t) (by linarith [Real.cos_le_one (freqX0 * t)]))
      rw [one_div_mul_eq_div] at hle_r
      exact le_trans hle_r (div_le_div_of_nonneg_right P.half_deficit hdenA_pos.le)
    · have hc_le : c ≤ -(dA + δ) := by rw [abs_of_neg hc0] at hsepA; linarith
      have hright0 : ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H t * periodicArc c δ t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          unfold periodicArc; split_ifs with hle
          · linarith [(abs_le.mp (periodicArc_nowrap (by rw [hsp_dom]; exact Or.inr ht) hsmall hle)).2, ht.1]
          · simp
      rw [hright0, add_zero]
      have hhalf_neg : ∫ t in Set.Ioc (-periodL0 / 2) (0 : ℝ), P.H t * (1 - Real.cos (freqX0 * t)) ≤ deficitDelta / 2 := by
        rw [← intervalIntegral.integral_of_le (by linarith [periodL0_pos])]
        have hc' := intervalIntegral.integral_comp_neg (a := (-periodL0 / 2 : ℝ)) (b := (0 : ℝ)) (fun t => P.H t * (1 - Real.cos (freqX0 * t)))
        have hev : ∀ t, P.H (-t) * (1 - Real.cos (freqX0 * -t)) = P.H t * (1 - Real.cos (freqX0 * t)) := fun t => by rw [P.H_even t, mul_neg, Real.cos_neg]
        simp only [neg_zero, hev, show -(-periodL0 / 2) = periodL0 / 2 by ring] at hc'
        rw [hc', intervalIntegral.integral_of_le (by linarith [periodL0_pos])]; exact P.half_deficit
      have hle_l : ∫ t in Set.Ioc (-periodL0 / 2) (0 : ℝ), P.H t * periodicArc c δ t ≤
          (1 / (1 - Real.cos (freqX0 * dA))) * ∫ t in Set.Ioc (-periodL0 / 2) (0 : ℝ), P.H t * (1 - Real.cos (freqX0 * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hHψ_int.mono_set (by rw [hsp_dom]; exact Set.subset_union_left))
          ((hHcos_int.mono_set (by rw [hsp_dom]; exact Set.subset_union_left)).const_mul _) measurableSet_Ioc fun t ht => ?_
        unfold periodicArc; split_ifs with hle
        · have hmem : t ∈ periodDom := by rw [hsp_dom]; exact Or.inl ht
          rw [one_div_mul_eq_div, le_div_iff₀ hdenA_pos]; nlinarith [P.H_nn t, hcos_ge t hmem (periodicArc_nowrap hmem hsmall hle)]
        · rw [mul_zero]; exact mul_nonneg (by positivity) (mul_nonneg (P.H_nn t) (by linarith [Real.cos_le_one (freqX0 * t)]))
      rw [one_div_mul_eq_div] at hle_l
      exact le_trans hle_l (div_le_div_of_nonneg_right hhalf_neg hdenA_pos.le)
  linarith

private theorem corr_periodicArc_wrapped (P : PeriodizedDensity) {c δ dB : ℝ}
    (hδ0 : 0 < δ) (hδL : δ < periodL0 / 2) (hdB0 : 0 < dB) (hxB_pi : freqX0 * dB ≤ Real.pi)
    (hdB_c : dB ≤ |c| - δ) (hwrap : dB ≤ periodL0 - (|c| + δ)) :
    ∫ t in periodDom, P.G t * periodicArc c δ t ≤
      4 * targetM * δ + deficitDelta / (1 - Real.cos (freqX0 * dB)) := by
  have hx0_pos : 0 < freqX0 := by unfold freqX0; norm_num
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hψ_int : IntegrableOn (periodicArc c δ) periodDom :=
    (integrableOn_const (C := (1 : ℝ)) hdom_fin).mono' (periodicArc_meas c δ).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (periodicArc_nonneg c δ t)]; exact periodicArc_le_one c δ t
  have hWψ_int : IntegrableOn (fun t => targetM * doubleWindow t * periodicArc c δ t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono'
      ((measurable_const.mul doubleWindow_meas).mul (periodicArc_meas c δ)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicArc_nonneg c δ t)]
        have hm : |targetM * doubleWindow t| ≤ 2 := by unfold targetM doubleWindow; split_ifs <;> norm_num
        nlinarith [abs_nonneg (targetM * doubleWindow t), periodicArc_le_one c δ t]
  have hHψ_int : IntegrableOn (fun t => P.H t * periodicArc c δ t) periodDom :=
    P.H_int.mono' (P.H_meas.mul (periodicArc_meas c δ)).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (periodicArc_nonneg c δ t)]
      nlinarith [P.H_nn t, periodicArc_le_one c δ t]
  have hsp : ∫ t in periodDom, P.G t * periodicArc c δ t =
      (∫ t in periodDom, targetM * doubleWindow t * periodicArc c δ t) + (∫ t in periodDom, P.H t * periodicArc c δ t) := by
    rw [← integral_add hWψ_int hHψ_int]; exact integral_congr_ae (by filter_upwards [P.H_ae_eq] with t ht; rw [ht]; ring)
  have hW_le : ∫ t in periodDom, targetM * doubleWindow t * periodicArc c δ t ≤ 4 * targetM * δ := by
    calc ∫ t in periodDom, targetM * doubleWindow t * periodicArc c δ t
        ≤ ∫ t in periodDom, (2 * targetM) * periodicArc c δ t :=
          setIntegral_mono_on hWψ_int (hψ_int.const_mul _) periodDom_meas fun t _ => by
            have hw2 : doubleWindow t ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
            have hm0 : 0 ≤ targetM := by unfold targetM; norm_num
            exact mul_le_mul_of_nonneg_right (by nlinarith) (periodicArc_nonneg c δ t)
      _ = 4 * targetM * δ := by rw [integral_const_mul, periodicArc_integral c δ hδ0 hδL]; ring
  have hdenB_pos : 0 < 1 - Real.cos (freqX0 * dB) := by
    simpa using Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      (⟨by positivity, hxB_pi⟩ : freqX0 * dB ∈ Set.Icc 0 Real.pi) (by positivity)
  have hHcos_int : IntegrableOn (fun t => P.H t * (1 - Real.cos (freqX0 * t))) periodDom :=
    (P.H_int.const_mul 2).mono'
      (P.H_meas.mul (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H_nn t), abs_of_nonneg (by linarith [Real.cos_le_one (freqX0 * t)])]
        nlinarith [P.H_nn t, Real.neg_one_le_cos (freqX0 * t)]
  have hdef : ∫ t in periodDom, P.H t * (1 - Real.cos (freqX0 * t)) ≤ deficitDelta := by
    nlinarith [P.fourier_deficit, sq_nonneg (∫ u in periodDom, P.F u * Real.cos (freqX0 * u)),
      sq_nonneg (∫ u in periodDom, P.F u * Real.sin (freqX0 * u))]
  have hH_le : ∫ t in periodDom, P.H t * periodicArc c δ t ≤ deficitDelta / (1 - Real.cos (freqX0 * dB)) := by
    have hle_int : ∫ t in periodDom, P.H t * periodicArc c δ t ≤
        (1 / (1 - Real.cos (freqX0 * dB))) * ∫ t in periodDom, P.H t * (1 - Real.cos (freqX0 * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hHψ_int (hHcos_int.const_mul _) periodDom_meas fun t ht => ?_
      unfold periodicArc; split_ifs with hle
      · have ht_ge := periodicArc_wrap_dist_ge ht hδ0 hδL hdB0 hdB_c hwrap hle
        have hcos_abs : Real.cos (freqX0 * t) = Real.cos (freqX0 * |t|) := by
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]
          · rw [abs_of_neg ht0, mul_neg, Real.cos_neg]
        have hxt_pi : freqX0 * |t| ≤ Real.pi := by
          have hLpi : freqX0 * (periodL0 / 2) = Real.pi := by unfold periodL0; field_simp [hx0_pos.ne']
          nlinarith [abs_le.mpr ⟨by linarith [ht.1], ht.2⟩]
        have hanti := Real.strictAntiOn_cos.antitoneOn (⟨by positivity, hxB_pi⟩ : freqX0 * dB ∈ Set.Icc 0 Real.pi)
          (⟨by positivity, hxt_pi⟩ : freqX0 * |t| ∈ Set.Icc 0 Real.pi) (mul_le_mul_of_nonneg_left ht_ge hx0_pos.le)
        rw [hcos_abs, one_div_mul_eq_div, le_div_iff₀ hdenB_pos]; nlinarith [P.H_nn t]
      · rw [mul_zero]; exact mul_nonneg (by positivity) (mul_nonneg (P.H_nn t) (by linarith [Real.cos_le_one (freqX0 * t)]))
    rw [one_div_mul_eq_div] at hle_int
    exact le_trans hle_int (div_le_div_of_nonneg_right hdef hdenB_pos.le)
  linarith

theorem PeriodizedDensity.separated_arc_prod_le (P : PeriodizedDensity) {E : Set ℝ} {cE rE z dA dB : ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ periodDom) (hE_diam : ∀ u ∈ E, |u - cE| ≤ rE) (hrE_nn : 0 ≤ rE)
    (hδ_lt : paramR1 + rE < periodL0 / 2) (hdA_pos : 0 < dA) (hdB_pos : 0 < dB)
    (hxA_pi : freqX0 * dA ≤ Real.pi) (hxB_pi : freqX0 * dB ≤ Real.pi)
    (hsepA : dA ≤ |z - cE| - (paramR1 + rE)) (hsepWrap : dB ≤ periodL0 - (|z - cE| + (paramR1 + rE)))
    (hsepB : periodL0 - 1 < |z - cE| + (paramR1 + rE) → dB ≤ |z - cE| - (paramR1 + rE)) :
    (∫ u in E, P.F u) * windowMass P paramR1 z ≤
      max (2 * targetM * (paramR1 + rE) + (deficitDelta / 2) / (1 - Real.cos (freqX0 * dA)))
          (4 * targetM * (paramR1 + rE) + deficitDelta / (1 - Real.cos (freqX0 * dB))) := by
  have hδ0 : 0 < paramR1 + rE := by
    have : 0 < paramR1 := by unfold paramR1 paramAlpha paramR; norm_num
    linarith
  have hprod := prod_le_corr_periodicArc P (z := z) hE_meas hE_sub hE_diam hrE_nn hδ_lt
  by_cases hA : |z - cE| + (paramR1 + rE) ≤ periodL0 - 1
  · exact le_trans hprod (le_trans (corr_periodicArc_unwrapped P hδ0 hδ_lt hdA_pos hxA_pi hsepA hA) (le_max_left _ _))
  · exact le_trans hprod (le_trans (corr_periodicArc_wrapped P hδ0 hδ_lt hdB_pos hxB_pi (hsepB (lt_of_not_ge hA)) hsepWrap) (le_max_right _ _))

private theorem first_pass_quadratic (P1 : PeriodizedDensity) {a1 μ1 : ℝ}
    (ha1_pos : 0 < a1) (hμ1_abs : |μ1| ≤ paramR1) (hmax1 : ∀ u, windowMass P1 paramR1 u ≤ a1)
    (hI1_mass : ∫ u in Set.Icc (-paramR1 - μ1) (paramR1 - μ1), P1.F u = a1) :
    let a := ∫ u in Set.Icc (-paramS) paramS, P1.F u
    0 ≤ a * a1 ^ 2 - (jTauLower + e1Upper) * a1 + e1Upper := by
  intro a
  have hr1_pos : 0 < paramR1 := by unfold paramR1 paramAlpha paramR; norm_num
  have hr2_le_r1 : paramR2 ≤ paramR1 := by unfold paramR1 paramR2 paramAlpha paramR; norm_num
  have hL_lo := periodL0_bracket.1
  have hL_hi := periodL0_bracket.2
  have hpi_lo := Real.pi_gt_d20
  let I1 : Set ℝ := Set.Icc (-paramR1 - μ1) (paramR1 - μ1)
  have hI1_sub_S : I1 ⊆ Set.Icc (-paramS) paramS := fun u hu => by
    have hμ := abs_le.mp hμ1_abs; have h2r1 : 2 * paramR1 ≤ paramS := by unfold paramR1 paramAlpha paramR paramS; norm_num
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hS_sub_dom : Set.Icc (-paramS) paramS ⊆ periodDom := fun u hu => by unfold paramS at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hpass1_out : ∀ u ∈ periodDom \ Set.Icc (-paramS) paramS, ∀ y ∈ Set.Icc (-paramR2) paramR2,
      windowMass P1 paramR1 (u + y) ≤ e1Upper / a1 := by
    intro u hu y hy
    have hu_gt : paramS < |u| := by by_contra hle; push Not at hle; exact hu.2 (abs_le.mp hle)
    have hu_le : |u| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩
    have hy_le : |y| ≤ paramR2 := abs_le.mpr hy
    have hc_lo : paramS - 2 * paramR1 ≤ |u + y - -μ1| := by
      have h1 := abs_add_le (u + (y + μ1)) (-(y + μ1))
      rw [abs_neg, show u + (y + μ1) + -(y + μ1) = u by ring] at h1
      rw [show u + y - -μ1 = u + (y + μ1) by ring]; linarith [abs_add_le y μ1]
    have hc_hi : |u + y - -μ1| ≤ periodL0 / 2 + 2 * paramR1 := by
      rw [show u + y - -μ1 = u + (y + μ1) by ring]; linarith [abs_add_le u (y + μ1), abs_add_le y μ1]
    have hprod := P1.separated_arc_prod_le (E := I1) (cE := -μ1) (rE := paramR1)
      (z := u + y) (dA := paramS - 4 * paramR1) (dB := periodL0 - 1 - 4 * paramR1)
      measurableSet_Icc (Set.Subset.trans hI1_sub_S hS_sub_dom)
      (fun w hw => abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩) hr1_pos.le
      (by unfold paramR1 paramAlpha paramR; linarith) (by unfold paramS paramR1 paramAlpha paramR; norm_num)
      (by unfold paramR1 paramAlpha paramR; linarith) (by unfold freqX0 paramS paramR1 paramAlpha paramR; linarith)
      (by unfold freqX0 paramR1 paramAlpha paramR; linarith) (by linarith)
      (by
        have h1 : 8 * paramR1 < 1 / 10 := by unfold paramR1 paramAlpha paramR; norm_num
        linarith) (fun _ => by linarith)
    rw [hI1_mass] at hprod
    have hmax_le : max (2 * targetM * (paramR1 + paramR1) + (deficitDelta / 2) / (1 - Real.cos (freqX0 * (paramS - 4 * paramR1))))
        (4 * targetM * (paramR1 + paramR1) + deficitDelta / (1 - Real.cos (freqX0 * (periodL0 - 1 - 4 * paramR1)))) ≤ e1Upper := by
      rw [show 2 * targetM * (paramR1 + paramR1) = 4 * targetM * paramR1 by ring,
        show 4 * targetM * (paramR1 + paramR1) = 8 * targetM * paramR1 by ring]
      exact max_le e1_upper_bounds.1 e1_upper_bounds.2
    rw [le_div_iff₀ ha1_pos, mul_comm]; exact le_trans hprod hmax_le
  have hsp := P1.trapezoid_split_bound ha1_pos.le (div_nonneg (by unfold e1Upper; norm_num) ha1_pos.le) hmax1 hpass1_out
  change jTauLower ≤ a * a1 + (1 - a) * (e1Upper / a1) at hsp
  have ha1_le_a : a1 ≤ a := by
    rw [← hI1_mass]
    exact setIntegral_mono_set (P1.F_int.mono_set hS_sub_dom) (ae_of_all _ P1.F_nn) (Filter.Eventually.of_forall hI1_sub_S)
  have he1_nn : 0 ≤ e1Upper := by unfold e1Upper; norm_num
  have hmul := mul_le_mul_of_nonneg_right hsp ha1_pos.le
  rw [add_mul, mul_assoc (1 - a), div_mul_cancel₀ _ ha1_pos.ne'] at hmul
  nlinarith

private theorem second_pass_contraction (P1 : PeriodizedDensity) {a1 μ1 lb : ℝ}
    (ha1_pos : 0 < a1) (hμ1_abs : |μ1| ≤ paramR1) (hmax1 : ∀ u, windowMass P1 paramR1 u ≤ a1)
    (hI1_mass : ∫ u in Set.Icc (-paramR1 - μ1) (paramR1 - μ1), P1.F u = a1)
    (hI1_var : 2 * a1 * (∫ u in Set.Icc (-paramR1 - μ1) (paramR1 - μ1), u ^ 2 * P1.F u) ≤ t2r1Upper)
    (hlb_pos : 0 < lb) (hlb_le : lb ≤ a1) (harho_pos : 0 < lb - t2r1Upper / (2 * lb * paramRho ^ 2)) :
    let a := ∫ u in Set.Icc (-paramS) paramS, P1.F u
    jTauLower ≤ a * a1 + (1 - a) * (num2Upper / (lb - t2r1Upper / (2 * lb * paramRho ^ 2))) := by
  intro a
  have hr1_pos : 0 < paramR1 := by unfold paramR1 paramAlpha paramR; norm_num
  have hr2_le_r1 : paramR2 ≤ paramR1 := by unfold paramR1 paramR2 paramAlpha paramR; norm_num
  have hrho_pos : 0 < paramRho := by unfold paramRho; norm_num
  have hL_lo := periodL0_bracket.1
  have hL_hi := periodL0_bracket.2
  have hpi_lo := Real.pi_gt_d20
  let I1 : Set ℝ := Set.Icc (-paramR1 - μ1) (paramR1 - μ1)
  have hI1_sub_S : I1 ⊆ Set.Icc (-paramS) paramS := fun u hu => by
    have hμ := abs_le.mp hμ1_abs; have h2r1 : 2 * paramR1 ≤ paramS := by unfold paramR1 paramAlpha paramR paramS; norm_num
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI1_sub_dom : I1 ⊆ periodDom := Set.Subset.trans hI1_sub_S fun u hu => by unfold paramS at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let Erho : Set ℝ := I1 ∩ Set.Icc (-paramRho) paramRho
  have hErho_sub : Erho ⊆ periodDom := Set.Subset.trans Set.inter_subset_left hI1_sub_dom
  have hcheb : ∫ u in I1 \ Set.Icc (-paramRho) paramRho, P1.F u ≤ t2r1Upper / (2 * a1 * paramRho ^ 2) := by
    have hu2_int : IntegrableOn (fun u => u ^ 2 * P1.F u) I1 :=
      ((P1.F_int.mono_set hI1_sub_dom).const_mul (paramS ^ 2)).mono' ((measurable_id.pow_const 2).mul P1.F_meas).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            have hsq : u ^ 2 ≤ paramS ^ 2 := by rw [← sq_abs u]; exact sq_le_sq' (by unfold paramS; linarith [abs_nonneg u]) (abs_le.mpr (hI1_sub_S hu))
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg (P1.F_nn u)]; nlinarith [P1.F_nn u])
    have h1 : paramRho ^ 2 * (∫ u in I1 \ Set.Icc (-paramRho) paramRho, P1.F u) ≤ ∫ u in I1, u ^ 2 * P1.F u := by
      rw [← integral_const_mul]
      calc ∫ u in I1 \ Set.Icc (-paramRho) paramRho, paramRho ^ 2 * P1.F u
          ≤ ∫ u in I1 \ Set.Icc (-paramRho) paramRho, u ^ 2 * P1.F u :=
            setIntegral_mono_on (((P1.F_int.mono_set hI1_sub_dom).mono_set Set.sdiff_subset).const_mul _)
              (hu2_int.mono_set Set.sdiff_subset) (measurableSet_Icc.diff measurableSet_Icc) fun u hu => by
                have hgt' : paramRho < |u| := by by_contra hle; push Not at hle; exact hu.2 (abs_le.mp hle)
                have hsq : paramRho ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact sq_le_sq' (by linarith) hgt'.le
                nlinarith [P1.F_nn u]
        _ ≤ ∫ u in I1, u ^ 2 * P1.F u :=
            setIntegral_mono_set hu2_int (ae_of_all _ fun u => mul_nonneg (sq_nonneg u) (P1.F_nn u)) (Filter.Eventually.of_forall Set.sdiff_subset)
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a1), hI1_var]
  have ha_rho_ge : lb - t2r1Upper / (2 * lb * paramRho ^ 2) ≤ ∫ u in Erho, P1.F u := by
    have hsum : ∫ u in I1, P1.F u = a1 := hI1_mass
    conv_lhs at hsum => rw [(Set.inter_union_sdiff I1 (Set.Icc (-paramRho) paramRho)).symm]
    rw [setIntegral_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
      (measurableSet_Icc.diff measurableSet_Icc) (P1.F_int.mono_set hErho_sub)
      ((P1.F_int.mono_set hI1_sub_dom).mono_set Set.sdiff_subset)] at hsum
    have hmon : t2r1Upper / (2 * a1 * paramRho ^ 2) ≤ t2r1Upper / (2 * lb * paramRho ^ 2) :=
      div_le_div_of_nonneg_left (by unfold t2r1Upper; norm_num) (by positivity) (by nlinarith)
    linarith
  have hpass2_out : ∀ u ∈ periodDom \ Set.Icc (-paramS) paramS, ∀ y ∈ Set.Icc (-paramR2) paramR2,
      windowMass P1 paramR1 (u + y) ≤ num2Upper / (lb - t2r1Upper / (2 * lb * paramRho ^ 2)) := by
    intro u hu y hy
    have hu_gt : paramS < |u| := by by_contra hle; push Not at hle; exact hu.2 (abs_le.mp hle)
    have hu_le : |u| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩
    have hy_le : |y| ≤ paramR2 := abs_le.mpr hy
    have hc_lo : paramS - paramR1 ≤ |u + y - 0| := by
      have := abs_add_le (u + y) (-y); rw [abs_neg, show u + y + -y = u by ring] at this; rw [sub_zero]; linarith
    have hc_hi : |u + y - 0| ≤ periodL0 / 2 + paramR1 := by rw [sub_zero]; linarith [abs_add_le u y]
    have hprod := P1.separated_arc_prod_le (E := Erho) (cE := 0) (rE := paramRho)
      (z := u + y) (dA := paramS - 2 * paramR1 - paramRho) (dB := periodL0 - 1 - 2 * (paramR1 + paramRho))
      (measurableSet_Icc.inter measurableSet_Icc) hErho_sub (fun w hw => by rw [sub_zero, abs_le]; exact hw.2) hrho_pos.le
      (by unfold paramR1 paramAlpha paramR paramRho; linarith) (by unfold paramS paramR1 paramAlpha paramR paramRho; norm_num)
      (by unfold paramR1 paramAlpha paramR paramRho; linarith) (by unfold freqX0 paramS paramR1 paramAlpha paramR paramRho; linarith)
      (by unfold freqX0 paramR1 paramAlpha paramR paramRho; linarith) (by linarith)
      (by
        have h1 : 4 * paramR1 + 3 * paramRho < 1 / 10 := by unfold paramR1 paramAlpha paramR paramRho; norm_num
        linarith) (fun _ => by linarith)
    have hmax_le : max (2 * targetM * (paramR1 + paramRho) + (deficitDelta / 2) / (1 - Real.cos (freqX0 * (paramS - 2 * paramR1 - paramRho))))
        (4 * targetM * (paramR1 + paramRho) + deficitDelta / (1 - Real.cos (freqX0 * (periodL0 - 1 - 2 * (paramR1 + paramRho))))) ≤ num2Upper :=
      max_le num2_upper_bounds.1 num2_upper_bounds.2
    rw [le_div_iff₀ harho_pos, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right ha_rho_ge (windowMass_nonneg P1 hr1_pos.le _)) (le_trans hprod hmax_le)
  exact P1.trapezoid_split_bound ha1_pos.le (div_nonneg (by unfold num2Upper; norm_num) harho_pos.le) hmax1 hpass2_out

theorem localize_spike_mass (P : PeriodizedDensity) :
    ∃ P1 : PeriodizedDensity,
      let a := ∫ u in Set.Icc (-paramS) paramS, P1.F u
      let μS := (∫ u in Set.Icc (-paramS) paramS, u * P1.F u) / a
      (40369 : ℝ) / 100000 ≤ a ∧ a ≤ aMaxUpper ∧ |μS| ≤ paramS ∧
      2 * a * (∫ u in Set.Icc (-paramS) paramS, (u - μS) ^ 2 * P1.F u) ≤ t2SUpper := by
  have hr1_pos : 0 < paramR1 := by unfold paramR1 paramAlpha paramR; norm_num
  have hS_pos : 0 < paramS := by unfold paramS; norm_num
  have hL_lo := periodL0_bracket.1
  have hpi_lo := Real.pi_gt_d20
  obtain ⟨u0, hu0_max⟩ := exists_windowMass_max P paramR1
  let P0 : PeriodizedDensity := P.shift u0
  let a1 : ℝ := windowMass P0 paramR1 0
  have hwin0_eq : ∀ u, windowMass P0 paramR1 u = windowMass P paramR1 (u + u0) := fun u => by
    unfold windowMass P0 PeriodizedDensity.shift
    have hc := intervalIntegral.integral_comp_add_right (a := u - paramR1) (b := u + paramR1) P.F u0
    rw [show u - paramR1 + u0 = u + u0 - paramR1 by ring, show u + paramR1 + u0 = u + u0 + paramR1 by ring] at hc; exact hc
  have hmax0 : ∀ u, windowMass P0 paramR1 u ≤ a1 := fun u => by
    rw [hwin0_eq u]; dsimp only [a1]; rw [hwin0_eq 0, zero_add]; exact hu0_max (u + u0)
  have ha1_nn : 0 ≤ a1 := windowMass_nonneg P0 hr1_pos.le 0
  have ha1_ge_jTau : jTauLower ≤ a1 := by
    have hsp := P0.trapezoid_split_bound ha1_nn ha1_nn hmax0 (fun u _ y _ => hmax0 (u + y)); linarith
  have ha1_pos : 0 < a1 := lt_of_lt_of_le (by unfold jTauLower; norm_num) ha1_ge_jTau
  have hr1_sub : Set.Icc (-paramR1) paramR1 ⊆ periodDom := fun u hu => by unfold paramR1 paramAlpha paramR at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hF0_r1_int : IntegrableOn P0.F (Set.Icc (-paramR1) paramR1) := P0.F_int.mono_set hr1_sub
  have ha1_eq_int : a1 = ∫ u in Set.Icc (-paramR1) paramR1, P0.F u := by
    dsimp only [a1]; unfold windowMass
    rw [zero_sub, zero_add, intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let μ1 : ℝ := (∫ u in Set.Icc (-paramR1) paramR1, u * P0.F u) / a1
  have hμ1_abs : |μ1| ≤ paramR1 := by
    have hu_int : IntegrableOn (fun u => u * P0.F u) (Set.Icc (-paramR1) paramR1) :=
      (hF0_r1_int.const_mul paramR1).mono' (measurable_id.mul P0.F_meas).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P0.F_nn u)]; nlinarith [P0.F_nn u, abs_le.mpr hu])
    have hup : ∫ u in Set.Icc (-paramR1) paramR1, u * P0.F u ≤ paramR1 * a1 := by
      rw [ha1_eq_int, ← integral_const_mul]
      exact setIntegral_mono_on hu_int (hF0_r1_int.const_mul _) measurableSet_Icc fun u hu => by nlinarith [P0.F_nn u, hu.2]
    have hlo : -paramR1 * a1 ≤ ∫ u in Set.Icc (-paramR1) paramR1, u * P0.F u := by
      rw [ha1_eq_int, ← integral_const_mul]
      exact setIntegral_mono_on (hF0_r1_int.const_mul _) hu_int measurableSet_Icc fun u hu => by nlinarith [P0.F_nn u, hu.1]
    dsimp only [μ1]; rw [abs_le, le_div_iff₀ ha1_pos, div_le_iff₀ ha1_pos]; exact ⟨by linarith, by linarith⟩
  let P1 : PeriodizedDensity := P0.shift μ1
  let a : ℝ := ∫ u in Set.Icc (-paramS) paramS, P1.F u
  let μS : ℝ := (∫ u in Set.Icc (-paramS) paramS, u * P1.F u) / a
  have hmax1 : ∀ u, windowMass P1 paramR1 u ≤ a1 := fun u => by
    have hc := intervalIntegral.integral_comp_add_right (a := u - paramR1) (b := u + paramR1) P0.F μ1
    rw [show u - paramR1 + μ1 = u + μ1 - paramR1 by ring, show u + paramR1 + μ1 = u + μ1 + paramR1 by ring] at hc
    unfold windowMass P1 PeriodizedDensity.shift
    rw [hc]
    exact hmax0 (u + μ1)
  let I1 : Set ℝ := Set.Icc (-paramR1 - μ1) (paramR1 - μ1)
  have hI1_sub_S : I1 ⊆ Set.Icc (-paramS) paramS := fun u hu => by
    have hμ := abs_le.mp hμ1_abs; have h2r1 : 2 * paramR1 ≤ paramS := by unfold paramR1 paramAlpha paramR paramS; norm_num
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hS_sub_dom : Set.Icc (-paramS) paramS ⊆ periodDom := fun u hu => by unfold paramS at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI1_sub_dom : I1 ⊆ periodDom := Set.Subset.trans hI1_sub_S hS_sub_dom
  have hI1_mass : ∫ u in I1, P1.F u = a1 := by
    dsimp only [I1, P1, PeriodizedDensity.shift]
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -paramR1 - μ1 ≤ paramR1 - μ1),
      intervalIntegral.integral_comp_add_right,
      show -paramR1 - μ1 + μ1 = -paramR1 by ring, show paramR1 - μ1 + μ1 = paramR1 by ring,
      intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc, ← ha1_eq_int]
  have ha1_le_a : a1 ≤ a := by
    rw [← hI1_mass]
    exact setIntegral_mono_set (P1.F_int.mono_set hS_sub_dom) (ae_of_all _ P1.F_nn) (Filter.Eventually.of_forall hI1_sub_S)
  have ha_pos : 0 < a := lt_of_lt_of_le ha1_pos ha1_le_a
  have hI1_com0 : (∫ u in I1, u * P1.F u) / (∫ u in I1, P1.F u) = 0 := by
    rw [hI1_mass, div_eq_zero_iff]; left
    dsimp only [I1, P1, PeriodizedDensity.shift]
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -paramR1 - μ1 ≤ paramR1 - μ1)]
    have hc := intervalIntegral.integral_comp_add_right (a := -paramR1 - μ1) (b := paramR1 - μ1) (fun x => (x - μ1) * P0.F x) μ1
    simp only [add_sub_cancel_right] at hc
    rw [hc, show -paramR1 - μ1 + μ1 = -paramR1 by ring, show paramR1 - μ1 + μ1 = paramR1 by ring,
      intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hu_int : IntegrableOn (fun x => x * P0.F x) (Set.Icc (-paramR1) paramR1) :=
      (hF0_r1_int.const_mul paramR1).mono' (measurable_id.mul P0.F_meas).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P0.F_nn x)]; nlinarith [P0.F_nn x, abs_le.mpr hx])
    rw [show (fun x => (x - μ1) * P0.F x) = fun x => x * P0.F x - μ1 * P0.F x by ext x; ring,
      integral_sub hu_int (hF0_r1_int.const_mul μ1), integral_const_mul, ← ha1_eq_int]
    dsimp only [μ1]; field_simp [ha1_pos.ne']; ring
  have hI1_var : 2 * a1 * (∫ u in I1, u ^ 2 * P1.F u) ≤ t2r1Upper := by
    have hsm := P1.local_variance_bound (E := I1) (cE := -μ1) (R := paramR1) measurableSet_Icc hI1_sub_dom
      (fun u hu => abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) hr1_pos
      (by unfold paramR1 paramAlpha paramR; linarith) (by unfold freqX0 paramR1 paramAlpha paramR; linarith) (by rw [hI1_mass]; exact ha1_pos)
    dsimp only at hsm; rw [hI1_com0, hI1_mass] at hsm; simp only [sub_zero] at hsm
    exact le_trans hsm t2r1_upper_bound
  have hS_var : 2 * a * (∫ u in Set.Icc (-paramS) paramS, (u - μS) ^ 2 * P1.F u) ≤ t2SUpper :=
    le_trans (P1.local_variance_bound (E := Set.Icc (-paramS) paramS) (cE := 0) (R := paramS) measurableSet_Icc hS_sub_dom
      (fun u hu => by rw [sub_zero, abs_le]; exact hu) hS_pos (by unfold paramS; linarith) (by unfold freqX0 paramS; linarith) ha_pos)
      t2S_upper_bound
  have hμS_abs : |μS| ≤ paramS := by
    have hFS_int := P1.F_int.mono_set hS_sub_dom
    have hu_int : IntegrableOn (fun u => u * P1.F u) (Set.Icc (-paramS) paramS) :=
      (hFS_int.const_mul paramS).mono' (measurable_id.mul P1.F_meas).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.F_nn u)]; nlinarith [P1.F_nn u, abs_le.mpr hu])
    have hup : ∫ u in Set.Icc (-paramS) paramS, u * P1.F u ≤ paramS * a := by
      dsimp only [a]; rw [← integral_const_mul]
      exact setIntegral_mono_on hu_int (hFS_int.const_mul _) measurableSet_Icc fun u hu => by nlinarith [P1.F_nn u, hu.2]
    have hlo : -paramS * a ≤ ∫ u in Set.Icc (-paramS) paramS, u * P1.F u := by
      dsimp only [a]; rw [← integral_const_mul]
      exact setIntegral_mono_on (hFS_int.const_mul _) hu_int measurableSet_Icc fun u hu => by nlinarith [P1.F_nn u, hu.1]
    dsimp only [μS]; rw [abs_le, le_div_iff₀ ha_pos, div_le_iff₀ ha_pos]; exact ⟨by linarith, by linarith⟩
  have ha_ge_leaf : (40369 : ℝ) / 100000 ≤ a := by
    by_contra hlt; push Not at hlt
    exact concentration_pass2_excluded (le_trans ha1_ge_jTau ha1_le_a) hlt.le ha1_ge_jTau ha1_le_a
      (first_pass_quadratic P1 ha1_pos hμ1_abs hmax1 hI1_mass)
      (fun lb hlb_pos hlb_le harho_pos => second_pass_contraction P1 ha1_pos hμ1_abs hmax1 hI1_mass hI1_var hlb_pos hlb_le harho_pos)
  exact ⟨P1, ha_ge_leaf, P1.core_mass_le_aMax, hμS_abs, hS_var⟩

end AutocorrelationC1c
