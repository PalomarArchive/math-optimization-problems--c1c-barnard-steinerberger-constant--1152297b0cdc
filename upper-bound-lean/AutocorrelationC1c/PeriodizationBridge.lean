module

public import AutocorrelationC1c.PeriodizedDensity


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

private theorem period_strip_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint fun k : ℤ =>
      Set.Ioc (-periodL0 / 2 + (k : ℝ) * periodL0) (periodL0 / 2 + (k : ℝ) * periodL0)) := by
  have hL := periodL0_pos
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  simp only [Set.mem_Ioc] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

private theorem period_strip_iUnion_univ :
    (⋃ k : ℤ, Set.Ioc (-periodL0 / 2 + (k : ℝ) * periodL0) (periodL0 / 2 + (k : ℝ) * periodL0)) = Set.univ := by
  have hL := periodL0_pos
  ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  let k : ℤ := Int.ceil ((x - periodL0 / 2) / periodL0)
  refine ⟨k, ?_, ?_⟩
  · have h2 := mul_lt_mul_of_pos_right (show (k : ℝ) - 1 < (x - periodL0 / 2) / periodL0 by
      dsimp only [k]; linarith [Int.ceil_lt_add_one ((x - periodL0 / 2) / periodL0)]) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h2; linarith
  · have h2 := mul_le_mul_of_nonneg_right (Int.le_ceil ((x - periodL0 / 2) / periodL0)) hL.le
    rw [div_mul_cancel₀ _ hL.ne'] at h2; linarith

private theorem lintegral_period_fold {g : ℝ → ENNReal} (hg : Measurable g) :
    ∑' k : ℤ, ∫⁻ u in periodDom, g (u + (k : ℝ) * periodL0) = ∫⁻ x, g x := by
  have hshift : ∀ k : ℤ, ∫⁻ u in periodDom, g (u + (k : ℝ) * periodL0) =
      ∫⁻ x in Set.Ioc (-periodL0 / 2 + (k : ℝ) * periodL0) (periodL0 / 2 + (k : ℝ) * periodL0), g x := fun k => by
    have hpre : (fun u => u + (k : ℝ) * periodL0) ⁻¹'
        Set.Ioc (-periodL0 / 2 + (k : ℝ) * periodL0) (periodL0 / 2 + (k : ℝ) * periodL0) = periodDom := by
      ext u; simp [periodDom, Set.mem_Ioc]
    rw [← hpre, ← MeasureTheory.setLIntegral_map measurableSet_Ioc hg (measurable_add_const _),
      (measurePreserving_add_right volume ((k : ℝ) * periodL0)).map_eq]
  simp_rw [hshift]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) period_strip_pairwise_disjoint,
    period_strip_iUnion_univ, Measure.restrict_univ]

private theorem integrableOn_toReal_of_lintegral_one {A : ℝ → ENNReal}
    (hA_meas : Measurable A) (hA_one : ∫⁻ u in periodDom, A u = 1) :
    (∀ᵐ u ∂(volume.restrict periodDom), A u < ⊤) ∧
    (∀ᵐ u ∂(volume.restrict periodDom), ENNReal.ofReal (A u).toReal = A u) ∧
    IntegrableOn (fun u => (A u).toReal) periodDom ∧
    ∫ u in periodDom, (A u).toReal = 1 := by
  have hlt : ∀ᵐ u ∂(volume.restrict periodDom), A u < ⊤ :=
    ae_lt_top hA_meas (by rw [hA_one]; exact ENNReal.one_ne_top)
  have hof : ∀ᵐ u ∂(volume.restrict periodDom), ENNReal.ofReal (A u).toReal = A u := by
    filter_upwards [hlt] with u hu; exact ENNReal.ofReal_toReal hu.ne
  have hint : IntegrableOn (fun u => (A u).toReal) periodDom := by
    refine ⟨hA_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ u in periodDom, ‖(A u).toReal‖ₑ = ∫⁻ u in periodDom, A u := by
      refine lintegral_congr_ae ?_
      filter_upwards [hof] with u hu
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, hu]
    rw [hnorm, hA_one]; exact ENNReal.one_lt_top
  have hone : ∫ u in periodDom, (A u).toReal = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    rw [lintegral_congr_ae hof, hA_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => ENNReal.toReal_nonneg) zero_le_one).mp (by simpa using h1)
  exact ⟨hlt, hof, hint, hone⟩

private theorem periodized_bilinear_nonneg {E : ℝ → ENNReal} (hE_meas : Measurable E)
    (hE_per : Function.Periodic E periodL0) (hE_one : ∫⁻ u in periodDom, E u = 1)
    {D : ℝ} {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_per : Function.Periodic φ periodL0)
    (hφ_nn : ∀ t, 0 ≤ φ t) (hφ_le : ∀ t, φ t ≤ D) :
    let F := fun u => (E u).toReal
    let G := fun t => (∫⁻ u in periodDom, E u * E (u + t)).toReal
    ∫ t in periodDom, G t * φ t = ∫ u in periodDom, F u * (∫ v in periodDom, F v * φ (v - u)) := by
  intro F G
  let Genn : ℝ → ENNReal := fun t => ∫⁻ u in periodDom, E u * E (u + t)
  have hGenn_meas : Measurable Genn :=
    ((hE_meas.comp measurable_snd).mul (hE_meas.comp (measurable_snd.add measurable_fst))).lintegral_prod_right'
  have hGenn_one : ∫⁻ t in periodDom, Genn t = 1 := by
    dsimp only [Genn]
    rw [lintegral_lintegral_swap ((hE_meas.comp measurable_snd).mul (hE_meas.comp (measurable_snd.add measurable_fst))).aemeasurable]
    have hinner : ∀ u, ∫⁻ t in periodDom, E u * E (u + t) = E u := fun u => by
      have hm : Measurable (fun t => E (u + t)) := hE_meas.comp (measurable_const.add measurable_id)
      rw [lintegral_const_mul (E u) hm,
        show (fun t => E (u + t)) = (fun t => E (t + u)) by ext t; rw [add_comm],
        setLIntegral_periodDom_shift hE_meas hE_per u, hE_one, mul_one]
    simp_rw [hinner, hE_one]
  obtain ⟨_, hF_of, hF_int, hF_one⟩ := integrableOn_toReal_of_lintegral_one hE_meas hE_one
  obtain ⟨_, hG_of, hG_int, _⟩ := integrableOn_toReal_of_lintegral_one hGenn_meas hGenn_one
  have hF_meas : Measurable F := hE_meas.ennreal_toReal
  have hG_meas : Measurable G := hGenn_meas.ennreal_toReal
  have hF_nn : ∀ u, 0 ≤ F u := fun _ => ENNReal.toReal_nonneg
  have hG_nn : ∀ t, 0 ≤ G t := fun _ => ENNReal.toReal_nonneg
  have hGφ_int : IntegrableOn (fun t => G t * φ t) periodDom :=
    (hG_int.const_mul D).mono' (hG_meas.mul hφ_meas).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn t), abs_of_nonneg (hφ_nn t)]
        nlinarith [hG_nn t, hφ_le t]
  have hof1 : ENNReal.ofReal (∫ t in periodDom, G t * φ t) = ∫⁻ t in periodDom, Genn t * ENNReal.ofReal (φ t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGφ_int (ae_of_all _ fun t => mul_nonneg (hG_nn t) (hφ_nn t))]
    refine lintegral_congr_ae ?_
    filter_upwards [hG_of] with t ht; rw [ENNReal.ofReal_mul (hG_nn t), ht]
  have hswap : ∫⁻ t in periodDom, Genn t * ENNReal.ofReal (φ t) =
      ∫⁻ u in periodDom, E u * (∫⁻ v in periodDom, E v * ENNReal.ofReal (φ (v - u))) := by
    dsimp only [Genn]
    have hpush : ∀ t, (∫⁻ u in periodDom, E u * E (u + t)) * ENNReal.ofReal (φ t) =
        ∫⁻ u in periodDom, E u * (E (u + t) * ENNReal.ofReal (φ t)) := fun t => by
      have hm : Measurable (fun u => E u * E (u + t)) := hE_meas.mul (hE_meas.comp (measurable_id.add measurable_const))
      rw [← lintegral_mul_const (ENNReal.ofReal (φ t)) hm]
      congr 1; ext u; ring
    simp_rw [hpush]
    rw [lintegral_lintegral_swap ((hE_meas.comp measurable_snd).mul
      ((hE_meas.comp (measurable_snd.add measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp (hφ_meas.comp measurable_fst)))).aemeasurable]
    congr 1; ext u
    have hm2 : Measurable (fun x => E (u + x) * ENNReal.ofReal (φ x)) :=
      (hE_meas.comp (measurable_const.add measurable_id)).mul (ENNReal.measurable_ofReal.comp hφ_meas)
    rw [lintegral_const_mul (E u) hm2]
    congr 1
    have hm3 : Measurable (fun v => E v * ENNReal.ofReal (φ (v - u))) :=
      hE_meas.mul (ENNReal.measurable_ofReal.comp (hφ_meas.comp (measurable_id.sub measurable_const)))
    have hsh := setLIntegral_periodDom_shift hm3
      (fun v => by dsimp only; rw [hE_per v, show v + periodL0 - u = (v - u) + periodL0 by ring, hφ_per]) u
    simpa [add_comm, add_sub_cancel_right] using hsh
  have hinner_eq : ∀ u, ENNReal.ofReal (∫ v in periodDom, F v * φ (v - u)) =
      ∫⁻ v in periodDom, E v * ENNReal.ofReal (φ (v - u)) := fun u => by
    have hint_v : IntegrableOn (fun v => F v * φ (v - u)) periodDom :=
      (hF_int.const_mul D).mono' (hF_meas.mul (hφ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn v), abs_of_nonneg (hφ_nn _)]
          nlinarith [hF_nn v, hφ_le (v - u)]
    rw [ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun v => mul_nonneg (hF_nn v) (hφ_nn _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hF_of] with v hv; rw [ENNReal.ofReal_mul (hF_nn v), hv]
  have houter_meas : Measurable (fun u => F u * ∫ v in periodDom, F v * φ (v - u)) := by
    have h1 : ∀ u, ∫ v in periodDom, F v * φ (v - u) =
        (∫⁻ v in periodDom, E v * ENNReal.ofReal (φ (v - u))).toReal := fun u => by
      rw [← hinner_eq u, ENNReal.toReal_ofReal (integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _))]
    simp_rw [h1]
    exact hF_meas.mul ((hE_meas.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (hφ_meas.comp (measurable_snd.sub measurable_fst)))).lintegral_prod_right'.ennreal_toReal
  have houter_int : IntegrableOn (fun u => F u * ∫ v in periodDom, F v * φ (v - u)) periodDom := by
    refine (hF_int.const_mul D).mono' houter_meas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have hinner_nn : 0 ≤ ∫ v in periodDom, F v * φ (v - u) :=
      integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _)
    have hinner_le : ∫ v in periodDom, F v * φ (v - u) ≤ D := by
      calc ∫ v in periodDom, F v * φ (v - u)
          ≤ ∫ v in periodDom, D * F v := by
            refine setIntegral_mono_on ?_ (hF_int.const_mul D) measurableSet_Ioc fun v _ => ?_
            · exact (hF_int.const_mul D).mono' (hF_meas.mul (hφ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
                (ae_of_all _ fun w => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn w), abs_of_nonneg (hφ_nn _)]
                  nlinarith [hF_nn w, hφ_le (w - u)])
            · nlinarith [hF_nn v, hφ_le (v - u)]
        _ = D * ∫ v in periodDom, F v := integral_const_mul D F
        _ = D := by rw [hF_one, mul_one]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn u), abs_of_nonneg hinner_nn]; nlinarith [hF_nn u]
  have hof2 : ENNReal.ofReal (∫ u in periodDom, F u * ∫ v in periodDom, F v * φ (v - u)) =
      ∫⁻ u in periodDom, E u * ∫⁻ v in periodDom, E v * ENNReal.ofReal (φ (v - u)) := by
    rw [ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun u => mul_nonneg (hF_nn u) (integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hF_of] with u hu; rw [ENNReal.ofReal_mul (hF_nn u), hu, hinner_eq u]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => mul_nonneg (hG_nn t) (hφ_nn t))
    (integral_nonneg fun u => mul_nonneg (hF_nn u) (integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _)))).mp
    (by rw [hof1, hswap, ← hof2])

private theorem autocorr_shift_subset_le {e : ℝ → ENNReal} (he_meas : Measurable e)
    (t : ℝ) (S : Finset ℤ) :
    ∑ m ∈ S, ∫⁻ x, e x * e (x + (t + (m : ℝ) * periodL0)) ≤
      ∫⁻ u in periodDom, (∑' k : ℤ, e (u + (k : ℝ) * periodL0)) * (∑' k : ℤ, e (u + t + (k : ℝ) * periodL0)) := by
  have hstep1 : ∀ m : ℤ, ∫⁻ x, e x * e (x + (t + (m : ℝ) * periodL0)) =
      ∑' k : ℤ, ∫⁻ u in periodDom, e (u + (k : ℝ) * periodL0) * e (u + ((k + m : ℤ) : ℝ) * periodL0 + t) := fun m => by
    have hm : Measurable (fun x => e x * e (x + (t + (m : ℝ) * periodL0))) :=
      he_meas.mul (he_meas.comp (measurable_id.add measurable_const))
    rw [← lintegral_period_fold hm]
    congr 1; ext k; congr 1; ext u; congr 2; push_cast; ring
  simp_rw [hstep1]
  have htsum_fin : ∀ (S' : Finset ℤ) (A : ℤ → ℤ → ENNReal),
      ∑ m ∈ S', ∑' k : ℤ, A m k = ∑' k : ℤ, ∑ m ∈ S', A m k := by
    intro S' A; classical
    induction S' using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← tsum_add]; congr 1; ext k; rw [Finset.sum_insert ha]
  rw [htsum_fin]
  have hfin : ∑' k : ℤ, ∑ m ∈ S, ∫⁻ u in periodDom, e (u + (k : ℝ) * periodL0) * e (u + ((k + m : ℤ) : ℝ) * periodL0 + t) =
      ∫⁻ u in periodDom, ∑' k : ℤ, ∑ m ∈ S, e (u + (k : ℝ) * periodL0) * e (u + ((k + m : ℤ) : ℝ) * periodL0 + t) := by
    rw [lintegral_tsum]
    · congr 1; ext k; classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hma : Measurable (fun u => e (u + (k : ℝ) * periodL0) * e (u + ((k + a : ℤ) : ℝ) * periodL0 + t)) :=
          (he_meas.comp (measurable_id.add measurable_const)).mul (he_meas.comp ((measurable_id.add measurable_const).add measurable_const))
        rw [lintegral_add_left hma, ih]
    · intro k
      exact (Finset.measurable_sum S fun m _ =>
        (he_meas.comp (measurable_id.add measurable_const)).mul
        (he_meas.comp ((measurable_id.add measurable_const).add measurable_const))).aemeasurable
  rw [hfin]
  refine lintegral_mono fun u => ?_
  have hmul : ∑' k : ℤ, ∑ m ∈ S, e (u + (k : ℝ) * periodL0) * e (u + ((k + m : ℤ) : ℝ) * periodL0 + t) =
      ∑' k : ℤ, e (u + (k : ℝ) * periodL0) * ∑ m ∈ S, e (u + ((k + m : ℤ) : ℝ) * periodL0 + t) := by
    congr 1; ext k; rw [Finset.mul_sum]
  rw [hmul, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun k => ?_; gcongr
  have hinj : Function.Injective (fun m : ℤ => k + m) := fun _ _ h => add_left_cancel h
  have hre : ∑ m ∈ S, e (u + ((k + m : ℤ) : ℝ) * periodL0 + t) =
      ∑ j ∈ S.map ⟨fun m => k + m, hinj⟩, e (u + t + (j : ℝ) * periodL0) := by
    rw [Finset.sum_map]; congr 1; ext m; dsimp only [Function.Embedding.coeFn_mk]; congr 1; ring
  rw [hre]; exact sum_le_tsum _

theorem construct_periodized_density (f : ℝ → ℝ)
    (hf_int : Integrable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hf_one : ∫ x : ℝ, f x = 1)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x : ℝ => f x * f (x + t)) →
      targetM ≤ ∫ x : ℝ, f x * f (x + t)) :
    Nonempty PeriodizedDensity := by
  let f0 : ℝ → ℝ := fun x => max 0 (hf_int.aestronglyMeasurable.mk f x)
  have hf0_meas : Measurable f0 := measurable_const.max hf_int.aestronglyMeasurable.measurable_mk
  have hf0_nn : ∀ x, 0 ≤ f0 x := fun _ => le_max_left 0 _
  have hf0_ae : f0 =ᵐ[volume] f := by
    filter_upwards [hf_int.aestronglyMeasurable.ae_eq_mk] with x hx
    dsimp only [f0]; rw [← hx, max_eq_right (hf_nn x)]
  have hf0_int : Integrable f0 := hf_int.congr hf0_ae.symm
  let e : ℝ → ENNReal := fun x => ENNReal.ofReal (f0 x)
  have he_meas : Measurable e := ENNReal.measurable_ofReal.comp hf0_meas
  have he_one : ∫⁻ x, e x = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf0_int (ae_of_all _ hf0_nn),
      (integral_congr_ae hf0_ae).trans hf_one, ENNReal.ofReal_one]
  let E : ℝ → ENNReal := fun u => ∑' k : ℤ, e (u + (k : ℝ) * periodL0)
  have hE_meas : Measurable E := by
    rw [show E = fun u => ⨆ s : Finset ℤ, ∑ k ∈ s, e (u + (k : ℝ) * periodL0) by ext u; exact tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun _ _ => he_meas.comp (measurable_id.add measurable_const)
  have hE_per : Function.Periodic E periodL0 := fun u => by
    dsimp only [E]
    rw [show (fun k : ℤ => e (u + periodL0 + (k : ℝ) * periodL0)) =
        (fun k : ℤ => e (u + ((k + 1 : ℤ) : ℝ) * periodL0)) by ext k; congr 1; push_cast; ring]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k => e (u + (k : ℝ) * periodL0))
  have hE_one : ∫⁻ u in periodDom, E u = 1 := by
    dsimp only [E]
    have hmk : ∀ k : ℤ, AEMeasurable (fun u => e (u + (k : ℝ) * periodL0)) (volume.restrict periodDom) :=
      fun _ => (he_meas.comp (measurable_id.add measurable_const)).aemeasurable
    rw [lintegral_tsum hmk, lintegral_period_fold he_meas, he_one]
  let F : ℝ → ℝ := fun u => (E u).toReal
  have hF_meas : Measurable F := hE_meas.ennreal_toReal
  have hF_nn : ∀ u, 0 ≤ F u := fun _ => ENNReal.toReal_nonneg
  have hF_per : Function.Periodic F periodL0 := fun u => by dsimp only [F]; rw [hE_per u]
  obtain ⟨_, hF_of, hF_int, hF_one⟩ := integrableOn_toReal_of_lintegral_one hE_meas hE_one
  let Genn : ℝ → ENNReal := fun t => ∫⁻ u in periodDom, E u * E (u + t)
  have hGenn_meas : Measurable Genn :=
    ((hE_meas.comp measurable_snd).mul (hE_meas.comp (measurable_snd.add measurable_fst))).lintegral_prod_right'
  have hGenn_per : Function.Periodic Genn periodL0 := fun t => by
    dsimp only [Genn]; congr 1; ext u; rw [← add_assoc, hE_per]
  have hGenn_even : ∀ t, Genn (-t) = Genn t := fun t => by
    dsimp only [Genn]
    have hm : Measurable (fun v => E (v + t) * E v) := (hE_meas.comp (measurable_id.add measurable_const)).mul hE_meas
    rw [show ∫⁻ u in periodDom, E u * E (u + -t) = ∫⁻ u in periodDom, (fun v => E (v + t) * E v) (u + -t) by
        congr 1; ext u; simp [add_assoc],
      setLIntegral_periodDom_shift hm (fun v => by rw [add_right_comm, hE_per, hE_per]) (-t)]
    congr 1; ext u; rw [mul_comm]
  have hGenn_one : ∫⁻ t in periodDom, Genn t = 1 := by
    dsimp only [Genn]
    rw [lintegral_lintegral_swap ((hE_meas.comp measurable_snd).mul (hE_meas.comp (measurable_snd.add measurable_fst))).aemeasurable]
    have hinner : ∀ u, ∫⁻ t in periodDom, E u * E (u + t) = E u := fun u => by
      have hm : Measurable (fun t => E (u + t)) := hE_meas.comp (measurable_const.add measurable_id)
      rw [lintegral_const_mul (E u) hm,
        show (fun t => E (u + t)) = (fun t => E (t + u)) by ext t; rw [add_comm],
        setLIntegral_periodDom_shift hE_meas hE_per u, hE_one, mul_one]
    simp_rw [hinner, hE_one]
  let G : ℝ → ℝ := fun t => (Genn t).toReal
  have hG_meas : Measurable G := hGenn_meas.ennreal_toReal
  have hG_nn : ∀ t, 0 ≤ G t := fun _ => ENNReal.toReal_nonneg
  have hG_per : Function.Periodic G periodL0 := fun t => by dsimp only [G]; rw [hGenn_per t]
  have hG_even : ∀ t, G (-t) = G t := fun t => by dsimp only [G]; rw [hGenn_even t]
  obtain ⟨hGenn_lt, _, hG_int, hG_one⟩ := integrableOn_toReal_of_lintegral_one hGenn_meas hGenn_one
  have hcorr_ge : ∀ s : ℝ, |s| ≤ 1 → ENNReal.ofReal targetM ≤ ∫⁻ x, e x * e (x + s) := by
    intro s hs
    have hsym : ∫⁻ x, e x * e (x + s) = ∫⁻ x, e x * e (x + |s|) := by
      by_cases hs0 : 0 ≤ s
      · rw [abs_of_nonneg hs0]
      · rw [abs_of_neg (lt_of_not_ge hs0)]
        simpa [add_assoc, neg_add_cancel_right, mul_comm] using
          lintegral_add_right_eq_self (μ := volume) (fun x => e x * e (x + -s)) s
    rw [hsym]
    have hae_prod : (fun x => f0 x * f0 (x + |s|)) =ᵐ[volume] (fun x => f x * f (x + |s|)) := by
      filter_upwards [hf0_ae, (measurePreserving_add_right volume |s|).quasiMeasurePreserving.ae_eq_comp hf0_ae] with x hx1 hx2
      simp only [Function.comp_apply] at hx2; rw [hx1, hx2]
    by_cases htop : (∫⁻ x, e x * e (x + |s|)) = ⊤
    · rw [htop]; exact le_top
    have hint_prod : Integrable (fun x => f0 x * f0 (x + |s|)) := by
      refine ⟨(hf0_meas.mul (hf0_meas.comp (measurable_id.add measurable_const))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => mul_nonneg (hf0_nn x) (hf0_nn _))]
      apply lt_top_iff_ne_top.mpr
      rw [show (fun x => ENNReal.ofReal (f0 x * f0 (x + |s|))) =
        (fun x => e x * e (x + |s|)) by ext x; exact ENNReal.ofReal_mul (hf0_nn x)]
      exact htop
    have hM_f0 : targetM ≤ ∫ x, f0 x * f0 (x + |s|) := by
      rw [integral_congr_ae hae_prod]
      exact hM |s| ⟨abs_nonneg s, hs⟩ (hint_prod.congr hae_prod)
    rw [← show ENNReal.ofReal (∫ x, f0 x * f0 (x + |s|)) = ∫⁻ x, e x * e (x + |s|) by
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun x => mul_nonneg (hf0_nn x) (hf0_nn _))]
      congr 1; ext x; exact ENNReal.ofReal_mul (hf0_nn x)]
    exact ENNReal.ofReal_le_ofReal hM_f0
  have hGenn_ge_MW : ∀ t ∈ periodDom, ENNReal.ofReal (targetM * doubleWindow t) ≤ Genn t := by
    intro t ht
    have habs_le1 : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, periodL0_lt_two]
    unfold doubleWindow; split_ifs with hsmall
    · rw [mul_one]
      have h0 := autocorr_shift_subset_le he_meas t {0}
      simp only [Finset.sum_singleton, Int.cast_zero, zero_mul, add_zero] at h0
      exact le_trans (hcorr_ge t habs_le1) h0
    · have hge : periodL0 - 1 ≤ |t| := le_of_not_gt hsmall
      have h2m : ENNReal.ofReal (targetM * 2) = ENNReal.ofReal targetM + ENNReal.ofReal targetM := by
        have hm0 : 0 ≤ targetM := by unfold targetM; norm_num
        rw [← ENNReal.ofReal_add hm0 hm0]; congr 1; ring
      rw [h2m]
      by_cases ht0 : 0 ≤ t
      · have h01 := autocorr_shift_subset_le he_meas t {0, -1}
        rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)] at h01
        simp only [Int.cast_zero, zero_mul, add_zero] at h01
        refine le_trans (add_le_add (hcorr_ge t habs_le1) (hcorr_ge _ ?_)) h01
        rw [abs_of_nonneg ht0] at hge; push_cast; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      · have h01 := autocorr_shift_subset_le he_meas t {0, 1}
        rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at h01
        simp only [Int.cast_zero, zero_mul, add_zero] at h01
        refine le_trans (add_le_add (hcorr_ge t habs_le1) (hcorr_ge _ ?_)) h01
        rw [abs_of_neg (lt_of_not_ge ht0)] at hge; push_cast; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  let H : ℝ → ℝ := fun t => max 0 (G t - targetM * doubleWindow t)
  have hH_meas : Measurable H := measurable_const.max (hG_meas.sub (measurable_const.mul doubleWindow_meas))
  have hH_nn : ∀ t, 0 ≤ H t := fun _ => le_max_left 0 _
  have hH_even : ∀ t, H (-t) = H t := fun t => by dsimp only [H]; rw [hG_even t, doubleWindow_even t]
  have hH_ae_eq : ∀ᵐ t ∂(volume.restrict periodDom), G t = targetM * doubleWindow t + H t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hGenn_lt] with t ht hfin
    have hG_ge : targetM * doubleWindow t ≤ G t := by
      have hm_nn : 0 ≤ targetM * doubleWindow t := by unfold targetM doubleWindow; split_ifs <;> norm_num
      rw [← ENNReal.toReal_ofReal hm_nn]; exact ENNReal.toReal_mono hfin.ne (hGenn_ge_MW t ht)
    dsimp only [H]; rw [max_eq_right (sub_nonneg.mpr hG_ge)]; ring
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hMW_int : IntegrableOn (fun t => targetM * doubleWindow t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono' (measurable_const.mul doubleWindow_meas).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; unfold targetM doubleWindow; split_ifs <;> norm_num)
  have hH_int : IntegrableOn H periodDom :=
    (hG_int.sub hMW_int).congr_fun_ae (by filter_upwards [hH_ae_eq] with t ht; dsimp only [Pi.sub_apply]; linarith)
  have hbilin : ∀ ψ : ℝ → ℝ, Measurable ψ → Function.Periodic ψ periodL0 → (∃ C : ℝ, ∀ t, |ψ t| ≤ C) →
      ∫ t in periodDom, G t * ψ t = ∫ u in periodDom, F u * (∫ v in periodDom, F v * ψ (v - u)) := by
    intro ψ hψ_meas hψ_per ⟨C, hC⟩
    have hshift := periodized_bilinear_nonneg hE_meas hE_per hE_one (D := 2 * C) (φ := fun t => ψ t + C)
      (hψ_meas.add measurable_const) (fun t => by simp [hψ_per t])
      (fun t => by linarith [(abs_le.mp (hC t)).1]) (fun t => by linarith [(abs_le.mp (hC t)).2])
    have hψ_intG : IntegrableOn (fun t => G t * ψ t) periodDom :=
      (hG_int.const_mul C).mono' (hG_meas.mul hψ_meas).aestronglyMeasurable <|
        ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn t)]; nlinarith [hG_nn t, hC t]
    have hlhs : ∫ t in periodDom, G t * (ψ t + C) = (∫ t in periodDom, G t * ψ t) + C := by
      rw [show (fun t => G t * (ψ t + C)) = (fun t => G t * ψ t + G t * C) by ext t; ring,
        integral_add hψ_intG (hG_int.mul_const C), integral_mul_const, hG_one, one_mul]
    have hinner_add : ∀ u, ∫ v in periodDom, F v * (ψ (v - u) + C) = (∫ v in periodDom, F v * ψ (v - u)) + C := fun u => by
      have hψu : IntegrableOn (fun v => F v * ψ (v - u)) periodDom :=
        (hF_int.const_mul C).mono' (hF_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn v)]; nlinarith [hF_nn v, hC (v - u)]
      rw [show (fun v => F v * (ψ (v - u) + C)) = (fun v => F v * ψ (v - u) + F v * C) by ext v; ring,
        integral_add hψu (hF_int.mul_const C), integral_mul_const, hF_one, one_mul]
    have h1 : IntegrableOn (fun u => F u * (∫ v in periodDom, F v * (ψ (v - u) + C))) periodDom := by
      have hinner_eq2 : ∀ u, ∫ v in periodDom, F v * (ψ (v - u) + C) =
          (∫⁻ v in periodDom, E v * ENNReal.ofReal (ψ (v - u) + C)).toReal := fun u => by
        have hint_v : IntegrableOn (fun v => F v * (ψ (v - u) + C)) periodDom :=
          (hF_int.const_mul (2 * C)).mono'
            (hF_meas.mul ((hψ_meas.comp (measurable_id.sub measurable_const)).add measurable_const)).aestronglyMeasurable <|
            ae_of_all _ fun v => by
              have hnn : 0 ≤ ψ (v - u) + C := by linarith [(abs_le.mp (hC (v - u))).1]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn v), abs_of_nonneg hnn]
              nlinarith [hF_nn v, (abs_le.mp (hC (v - u))).2]
        have hof := ofReal_integral_eq_lintegral_ofReal hint_v
          (ae_of_all _ fun v => mul_nonneg (hF_nn v) (by linarith [(abs_le.mp (hC (v - u))).1]))
        rw [lintegral_congr_ae (by filter_upwards [hF_of] with v hv; rw [ENNReal.ofReal_mul (hF_nn v), hv])] at hof
        rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun v => mul_nonneg (hF_nn v) (by linarith [(abs_le.mp (hC (v - u))).1]))]
      have hm2 : Measurable (fun u => ∫ v in periodDom, F v * (ψ (v - u) + C)) := by
        simp_rw [hinner_eq2]
        exact ((hE_meas.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp ((hψ_meas.comp (measurable_snd.sub measurable_fst)).add measurable_const))).lintegral_prod_right'.ennreal_toReal
      refine (hF_int.const_mul (2 * C)).mono' (hF_meas.mul hm2).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      have hnn : 0 ≤ ∫ v in periodDom, F v * (ψ (v - u) + C) :=
        integral_nonneg fun v => mul_nonneg (hF_nn v) (by linarith [(abs_le.mp (hC (v - u))).1])
      have hub : ∫ v in periodDom, F v * (ψ (v - u) + C) ≤ 2 * C := by
        calc ∫ v in periodDom, F v * (ψ (v - u) + C)
            ≤ ∫ v in periodDom, (2 * C) * F v := by
              refine setIntegral_mono_on ?_ (hF_int.const_mul (2 * C)) measurableSet_Ioc fun v _ => ?_
              · exact (hF_int.const_mul (2 * C)).mono'
                  (hF_meas.mul ((hψ_meas.comp (measurable_id.sub measurable_const)).add measurable_const)).aestronglyMeasurable
                  (ae_of_all _ fun w => by
                    have hnn' : 0 ≤ ψ (w - u) + C := by linarith [(abs_le.mp (hC (w - u))).1]
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn w), abs_of_nonneg hnn']
                    nlinarith [hF_nn w, (abs_le.mp (hC (w - u))).2])
              · nlinarith [hF_nn v, (abs_le.mp (hC (v - u))).2]
          _ = 2 * C := by rw [integral_const_mul, hF_one, mul_one]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn u), abs_of_nonneg hnn]; nlinarith [hF_nn u]
    have h2 : IntegrableOn (fun u => F u * ∫ v in periodDom, F v * ψ (v - u)) periodDom := by
      rw [show (fun u => F u * ∫ v in periodDom, F v * ψ (v - u)) =
          (fun u => F u * (∫ v in periodDom, F v * (ψ (v - u) + C)) - F u * C) by ext u; rw [hinner_add u]; ring]
      exact h1.sub (hF_int.mul_const C)
    have hrhs : ∫ u in periodDom, F u * (∫ v in periodDom, F v * (ψ (v - u) + C)) =
        (∫ u in periodDom, F u * ∫ v in periodDom, F v * ψ (v - u)) + C := by
      simp_rw [hinner_add]
      rw [show (fun u => F u * ((∫ v in periodDom, F v * ψ (v - u)) + C)) =
          (fun u => F u * (∫ v in periodDom, F v * ψ (v - u)) + F u * C) by ext u; ring,
        integral_add h2 (hF_int.mul_const C), integral_mul_const, hF_one, one_mul]
    dsimp only [F, G] at hshift hlhs hrhs ⊢; linarith
  have hfourier :
      (∫ t in periodDom, H t * (1 - Real.cos (freqX0 * t))) +
        ((∫ u in periodDom, F u * Real.cos (freqX0 * u)) ^ 2 +
         (∫ u in periodDom, F u * Real.sin (freqX0 * u)) ^ 2) = deficitDelta := by
    have hx0L : freqX0 * periodL0 = 2 * Real.pi := by
      unfold periodL0; field_simp [show freqX0 ≠ 0 by unfold freqX0; norm_num]
    have hcos_m : Measurable (fun t => Real.cos (freqX0 * t)) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    have hsin_m : Measurable (fun t => Real.sin (freqX0 * t)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable
    have hFcos : IntegrableOn (fun u => F u * Real.cos (freqX0 * u)) periodDom :=
      hF_int.mono' (hF_meas.mul hcos_m).aestronglyMeasurable <|
        ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn u)]; nlinarith [hF_nn u, Real.abs_cos_le_one (freqX0 * u)]
    have hFsin : IntegrableOn (fun u => F u * Real.sin (freqX0 * u)) periodDom :=
      hF_int.mono' (hF_meas.mul hsin_m).aestronglyMeasurable <|
        ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn u)]; nlinarith [hF_nn u, Real.abs_sin_le_one (freqX0 * u)]
    have hGcos_sq : ∫ t in periodDom, G t * Real.cos (freqX0 * t) =
        (∫ u in periodDom, F u * Real.cos (freqX0 * u)) ^ 2 + (∫ u in periodDom, F u * Real.sin (freqX0 * u)) ^ 2 := by
      rw [hbilin (fun t => Real.cos (freqX0 * t)) hcos_m (fun t => by simp [mul_add, hx0L, Real.cos_add_two_pi]) ⟨1, fun _ => Real.abs_cos_le_one _⟩]
      have hinner : ∀ u, ∫ v in periodDom, F v * Real.cos (freqX0 * (v - u)) =
          Real.cos (freqX0 * u) * (∫ v in periodDom, F v * Real.cos (freqX0 * v)) +
          Real.sin (freqX0 * u) * (∫ v in periodDom, F v * Real.sin (freqX0 * v)) := fun u => by
        rw [show (fun v => F v * Real.cos (freqX0 * (v - u))) =
            (fun v => Real.cos (freqX0 * u) * (F v * Real.cos (freqX0 * v)) +
                      Real.sin (freqX0 * u) * (F v * Real.sin (freqX0 * v))) by ext v; rw [mul_sub, Real.cos_sub]; ring,
          integral_add (hFcos.const_mul _) (hFsin.const_mul _), integral_const_mul, integral_const_mul]
      simp_rw [hinner]
      let C1 := ∫ v in periodDom, F v * Real.cos (freqX0 * v)
      let S1 := ∫ v in periodDom, F v * Real.sin (freqX0 * v)
      rw [show (fun u => F u * (Real.cos (freqX0 * u) * C1 + Real.sin (freqX0 * u) * S1)) =
          (fun u => C1 * (F u * Real.cos (freqX0 * u)) + S1 * (F u * Real.sin (freqX0 * u))) by ext u; ring,
        integral_add (hFcos.const_mul C1) (hFsin.const_mul S1), integral_const_mul, integral_const_mul]; ring
    have hG_int_c : IntegrableOn (fun t => G t * Real.cos (freqX0 * t)) periodDom :=
      hG_int.mono' (hG_meas.mul hcos_m).aestronglyMeasurable <|
        ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn t)]; nlinarith [hG_nn t, Real.abs_cos_le_one (freqX0 * t)]
    have hH_int_c : IntegrableOn (fun t => H t * (1 - Real.cos (freqX0 * t))) periodDom :=
      (hH_int.const_mul 2).mono' (hH_meas.mul (measurable_const.sub hcos_m)).aestronglyMeasurable <|
        ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hH_nn t), abs_of_nonneg (by linarith [Real.cos_le_one (freqX0 * t)])]
          nlinarith [hH_nn t, Real.neg_one_le_cos (freqX0 * t)]
    have hW_int_c : IntegrableOn (fun t => targetM * doubleWindow t * (1 - Real.cos (freqX0 * t))) periodDom :=
      (hMW_int.const_mul 2).mono' ((measurable_const.mul doubleWindow_meas).mul (measurable_const.sub hcos_m)).aestronglyMeasurable <|
        ae_of_all _ fun t => by
          have hmwn : 0 ≤ targetM * doubleWindow t := by unfold targetM doubleWindow; split_ifs <;> norm_num
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmwn, abs_of_nonneg (by linarith [Real.cos_le_one (freqX0 * t)])]
          nlinarith [Real.neg_one_le_cos (freqX0 * t)]
    have hG_1mc : ∫ t in periodDom, G t * (1 - Real.cos (freqX0 * t)) =
        (∫ t in periodDom, targetM * doubleWindow t * (1 - Real.cos (freqX0 * t))) +
        (∫ t in periodDom, H t * (1 - Real.cos (freqX0 * t))) := by
      rw [← integral_add hW_int_c hH_int_c]
      exact integral_congr_ae (by filter_upwards [hH_ae_eq] with t ht; rw [ht]; ring)
    have hG_lhs : ∫ t in periodDom, G t * (1 - Real.cos (freqX0 * t)) =
        1 - ((∫ u in periodDom, F u * Real.cos (freqX0 * u)) ^ 2 + (∫ u in periodDom, F u * Real.sin (freqX0 * u)) ^ 2) := by
      rw [show (fun t => G t * (1 - Real.cos (freqX0 * t))) = (fun t => G t - G t * Real.cos (freqX0 * t)) by ext t; ring,
        integral_sub hG_int hG_int_c, hG_one, hGcos_sq]
    have hW_val : ∫ t in periodDom, targetM * doubleWindow t * (1 - Real.cos (freqX0 * t)) =
        2 * targetM * (1 + thetaZero) := by
      have h1 : IntegrableOn (fun t => doubleWindow t * Real.cos (freqX0 * t)) periodDom :=
        (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono' (doubleWindow_meas.mul hcos_m).aestronglyMeasurable
          (ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_mul]
            have hw : |doubleWindow t| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
            nlinarith [abs_nonneg (doubleWindow t), abs_nonneg (Real.cos (freqX0 * t)), Real.abs_cos_le_one (freqX0 * t)])
      have h2 : IntegrableOn doubleWindow periodDom :=
        (integrableOn_const (C := (2 : ℝ)) hdom_fin).mono' doubleWindow_meas.aestronglyMeasurable
          (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; unfold doubleWindow; split_ifs <;> norm_num)
      rw [show (fun t => targetM * doubleWindow t * (1 - Real.cos (freqX0 * t))) =
          (fun t => targetM * (doubleWindow t - doubleWindow t * Real.cos (freqX0 * t))) by ext t; ring,
        integral_const_mul, integral_sub h2 h1, integral_doubleWindow, integral_doubleWindow_cos]; ring
    unfold deficitDelta; linarith
  exact ⟨⟨F, G, H, hF_meas, hF_nn, hF_per, hF_int, hF_one,
          hG_meas, hG_nn, hG_per, hG_even, hG_int, hG_one,
          hH_meas, hH_nn, hH_even, hH_int, hH_ae_eq, hbilin, hfourier⟩⟩

end AutocorrelationC1c
