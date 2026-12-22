module

public import AutocorrelationC1c.DoubledAnalytic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory


theorem one_sub_cos_ge_chord_sq {A u : ℝ} (hA0 : 0 < A) (hApi : A ≤ Real.pi / 2)
    (hu0 : 0 ≤ u) (huA : u ≤ A) :
    ((1 - Real.cos A) / A ^ 2) * u ^ 2 ≤ 1 - Real.cos u := by
  by_cases h0 : u = 0
  · subst h0; simp
  by_cases hA : u = A
  · subst hA; rw [div_mul_cancel₀ _ (sq_pos_of_pos hA0).ne']
  have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
  have huA' : u < A := lt_of_le_of_ne huA hA
  let k : ℝ := (1 - Real.cos A) / A ^ 2
  let h : ℝ → ℝ := fun t => (1 - Real.cos t) - k * t ^ 2
  let h' : ℝ → ℝ := fun t => Real.sin t - 2 * k * t
  let h'' : ℝ → ℝ := fun t => Real.cos t - 2 * k
  have hh_deriv : ∀ t, HasDerivAt h (h' t) t := fun t => by
    have h1 : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
    have h2 : HasDerivAt (fun x => k * x ^ 2) (2 * k * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul k using 1; ring
    exact h1.sub h2
  have hh'_deriv : ∀ t, HasDerivAt h' (h'' t) t := fun t => by
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun x => 2 * k * x) (2 * k) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * k)
    exact h1.sub h2
  have hh0 : h 0 = 0 := by simp [h]
  have hhA : h A = 0 := by dsimp only [h, k]; rw [div_mul_cancel₀ _ (sq_pos_of_pos hA0).ne', sub_self]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hgoal : 0 ≤ h u := by
    by_contra hneg
    push Not at hneg
    have hcont_h : Continuous h :=
      (continuous_const.sub Real.continuous_cos).sub (continuous_const.mul (continuous_pow 2))
    have hcont_h' : Continuous h' :=
      Real.continuous_sin.sub (continuous_const.mul continuous_id)
    obtain ⟨c1, ⟨hc1_lo, hc1_hi⟩, hc1_eq⟩ := exists_hasDerivAt_eq_slope h h' hu0'
      hcont_h.continuousOn (fun x _ => hh_deriv x)
    have hc1_neg : h' c1 < 0 := by rw [hc1_eq, hh0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hneg hu0'
    obtain ⟨c2, ⟨hc2_lo, hc2_hi⟩, hc2_eq⟩ := exists_hasDerivAt_eq_slope h h' huA'
      hcont_h.continuousOn (fun x _ => hh_deriv x)
    have hc2_pos : 0 < h' c2 := by rw [hc2_eq, hhA, zero_sub]; exact div_pos (by linarith) (by linarith)
    obtain ⟨d1, ⟨hd1_lo, hd1_hi⟩, hd1_eq⟩ := exists_hasDerivAt_eq_slope h' h'' hc1_lo
      hcont_h'.continuousOn (fun x _ => hh'_deriv x)
    have hd1_neg : h'' d1 < 0 := by rw [hd1_eq, hh'0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hc1_neg hc1_lo
    obtain ⟨d2, ⟨hd2_lo, hd2_hi⟩, hd2_eq⟩ := exists_hasDerivAt_eq_slope h' h'' (lt_trans hc1_hi hc2_lo)
      hcont_h'.continuousOn (fun x _ => hh'_deriv x)
    have hd2_pos : 0 < h'' d2 := by rw [hd2_eq]; exact div_pos (by linarith) (by linarith)
    have hcos_le : Real.cos d2 ≤ Real.cos d1 :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hd1_lo.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        (by linarith)
    dsimp only [h''] at hd1_neg hd2_pos
    linarith
  dsimp only [h, k] at hgoal; linarith

theorem one_sub_cos_ge_curv_min {R c_curv t : ℝ} (hR : 0 < R) (hRpi : freqX0 * R ≤ Real.pi / 2)
    (_hc_nn : 0 ≤ c_curv) (hc_le : c_curv ≤ (1 - Real.cos (freqX0 * R)) / R ^ 2)
    (ht_le : |t| ≤ periodL0 - R) :
    c_curv * min (t ^ 2) (R ^ 2) ≤ 1 - Real.cos (freqX0 * t) := by
  have hcos_eq : Real.cos (freqX0 * t) = Real.cos (freqX0 * |t|) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.cos_neg]
  rw [hcos_eq]
  by_cases hle : |t| ≤ R
  · have hsq : t ^ 2 ≤ R ^ 2 := by rw [← sq_abs t]; exact sq_le_sq' (by linarith [abs_nonneg t]) hle
    rw [min_eq_left hsq]
    have hA : 0 < freqX0 * R := mul_pos freqX0_pos hR
    have hch := one_sub_cos_ge_chord_sq hA hRpi (mul_nonneg freqX0_pos.le (abs_nonneg t))
      (mul_le_mul_of_nonneg_left hle freqX0_pos.le)
    have h1 : ((1 - Real.cos (freqX0 * R)) / (freqX0 * R) ^ 2) * (freqX0 * |t|) ^ 2 =
        ((1 - Real.cos (freqX0 * R)) / R ^ 2) * t ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      field_simp [freqX0_pos.ne', hR.ne']
    rw [h1] at hch
    exact le_trans (mul_le_mul_of_nonneg_right hc_le (sq_nonneg t)) hch
  · push Not at hle
    have hsq : R ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact sq_le_sq' (by linarith [abs_nonneg t]) hle.le
    rw [min_eq_right hsq]
    have h1 : c_curv * R ^ 2 ≤ 1 - Real.cos (freqX0 * R) := by
      have := mul_le_mul_of_nonneg_right hc_le (sq_pos_of_pos hR).le
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hR).ne'] at this
    refine le_trans h1 ?_
    have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
    have hlo : freqX0 * R ≤ freqX0 * |t| := mul_le_mul_of_nonneg_left hle.le freqX0_pos.le
    have hhi : freqX0 * |t| ≤ 2 * Real.pi - freqX0 * R := by
      have := mul_le_mul_of_nonneg_left ht_le freqX0_pos.le
      rw [mul_sub, hx0L] at this; exact this
    have hcos_le : Real.cos (freqX0 * |t|) ≤ Real.cos (freqX0 * R) := by
      by_cases hpi : freqX0 * |t| ≤ Real.pi
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨mul_nonneg freqX0_pos.le hR.le, by linarith [Real.pi_pos]⟩
          ⟨by linarith [mul_pos freqX0_pos hR], hpi⟩ hlo
      · push Not at hpi
        have hsym : Real.cos (freqX0 * |t|) = Real.cos (2 * Real.pi - freqX0 * |t|) := by
          rw [show 2 * Real.pi - freqX0 * |t| = -(freqX0 * |t|) + 2 * Real.pi by ring,
            Real.cos_add_two_pi, Real.cos_neg]
        rw [hsym]
        have hA_nn : 0 ≤ freqX0 * R := mul_nonneg freqX0_pos.le hR.le
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hA_nn, by linarith [Real.pi_pos]⟩
          ⟨by linarith [hhi, hA_nn], by linarith [hpi]⟩ (by linarith [hhi])
    linarith

theorem integral_sq_centered_Icc {t0 W : ℝ} (hW : 0 ≤ W) :
    ∫ t in Set.Icc (t0 - W) (t0 + W), (t - t0) ^ 2 = (2 / 3 : ℝ) * W ^ 3 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : t0 - W ≤ t0 + W),
    intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x ^ 2) t0,
    show t0 - W - t0 = -W by ring, show t0 + W - t0 = W by ring,
    integral_pow]
  norm_num; ring

theorem bathtub_truncated_sq {S : Set ℝ} (hS : MeasurableSet S) {g : ℝ → ℝ}
    {M_cap R t0 : ℝ} (hM : 0 < M_cap) (hR : 0 < R)
    (hg_meas : Measurable g) (hg_nn : ∀ t, 0 ≤ g t) (hg_le : ∀ t, g t ≤ M_cap)
    (hg_int : IntegrableOn g S) :
    let I := ∫ t in S, g t
    let K := fun t : ℝ => min ((t - t0) ^ 2) (R ^ 2)
    (I ≤ 2 * M_cap * R → I ^ 3 / (12 * M_cap ^ 2) ≤ ∫ t in S, g t * K t) ∧
    (2 * M_cap * R ≤ I → I * R ^ 2 - (4 / 3 : ℝ) * M_cap * R ^ 3 ≤ ∫ t in S, g t * K t) := by
  intro I K
  have hK_meas : Measurable K := ((measurable_id.sub measurable_const).pow_const 2).min measurable_const
  have hK_nn : ∀ t, 0 ≤ K t := fun t => le_min (sq_nonneg _) (sq_nonneg _)
  have hK_le : ∀ t, K t ≤ R ^ 2 := fun t => min_le_right _ _
  have hgK_int : IntegrableOn (fun t => g t * K t) S :=
    (hg_int.const_mul (R ^ 2)).mono' (hg_meas.mul hK_meas).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn t), abs_of_nonneg (hK_nn t)]
        nlinarith [hg_nn t, hK_le t]
  have hlayer : ∀ W : ℝ, 0 ≤ W → W ≤ R →
      W ^ 2 * (I - 2 * M_cap * W) + (2 / 3 : ℝ) * M_cap * W ^ 3 ≤ ∫ t in S, g t * K t := fun W hW0 hWR => by
    let B := Set.Icc (t0 - W) (t0 + W)
    let indB : ℝ → ℝ := Set.indicator B (fun _ => M_cap)
    have hB_meas : MeasurableSet B := measurableSet_Icc
    have hind_int_univ : Integrable indB :=
      (integrableOn_const (C := M_cap) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator hB_meas
    have hind_int_S : IntegrableOn indB S := hind_int_univ.integrableOn
    have hK_diff_int_B : IntegrableOn (fun t => (W ^ 2 - K t) * M_cap) B := by
      have h1 : IntegrableOn (fun t => W ^ 2 - (t - t0) ^ 2) B :=
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).sub
          (((continuous_id.sub continuous_const).pow 2).continuousOn.integrableOn_Icc)
      have h2 : ∀ t ∈ B, (W ^ 2 - K t) * M_cap = (W ^ 2 - (t - t0) ^ 2) * M_cap := fun t ht => by
        have hab : |t - t0| ≤ W := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hsqW : (t - t0) ^ 2 ≤ W ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (t - t0)]) hab
        have hsqR : (t - t0) ^ 2 ≤ R ^ 2 := le_trans hsqW (sq_le_sq' (by linarith) hWR)
        dsimp only [K]; rw [min_eq_left hsqR]
      exact IntegrableOn.congr_fun (h1.mul_const M_cap) (fun t ht => (h2 t ht).symm) hB_meas
    have hpt : ∀ t : ℝ, W ^ 2 * g t - (W ^ 2 - K t) * indB t ≤ g t * K t := fun t => by
      by_cases ht : t ∈ B
      · have hab : |t - t0| ≤ W := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hsqW : (t - t0) ^ 2 ≤ W ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (t - t0)]) hab
        have hsqR : (t - t0) ^ 2 ≤ R ^ 2 := le_trans hsqW (sq_le_sq' (by linarith) hWR)
        have hKW : K t ≤ W ^ 2 := by dsimp only [K]; rw [min_eq_left hsqR]; exact hsqW
        have hind : indB t = M_cap := Set.indicator_of_mem ht _
        rw [hind]; nlinarith [hg_le t]
      · have hind : indB t = 0 := Set.indicator_of_notMem ht _
        rw [hind, mul_zero, sub_zero]
        have hab : W ≤ |t - t0| := by
          simp only [B, Set.mem_Icc, not_and_or, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hsqW : W ^ 2 ≤ (t - t0) ^ 2 := by rw [← sq_abs (t - t0)]; exact sq_le_sq' (by linarith [abs_nonneg (t - t0)]) hab
        have hWR2 : W ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hWR
        have hKW : W ^ 2 ≤ K t := le_min hsqW hWR2
        nlinarith [hg_nn t]
    have hindK_int_S : IntegrableOn (fun t => (W ^ 2 - K t) * indB t) S := by
      have h1 : (fun t => (W ^ 2 - K t) * indB t) = Set.indicator B (fun t => (W ^ 2 - K t) * M_cap) := by
        ext t; by_cases ht : t ∈ B <;> simp [indB, ht]
      rw [h1]; exact (hK_diff_int_B.integrable_indicator hB_meas).integrableOn
    have hint1 : ∫ t in S, (W ^ 2 * g t - (W ^ 2 - K t) * indB t) ≤ ∫ t in S, g t * K t :=
      setIntegral_mono_on ((hg_int.const_mul (W ^ 2)).sub hindK_int_S) hgK_int hS fun t _ => hpt t
    rw [integral_sub (hg_int.const_mul (W ^ 2)) hindK_int_S, integral_const_mul] at hint1
    have hB_nn : ∀ t ∈ B, 0 ≤ (W ^ 2 - K t) * M_cap := fun t ht => by
      have hab : |t - t0| ≤ W := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsqW : (t - t0) ^ 2 ≤ W ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (t - t0)]) hab
      have hsqR : (t - t0) ^ 2 ≤ R ^ 2 := le_trans hsqW (sq_le_sq' (by linarith) hWR)
      dsimp only [K]; rw [min_eq_left hsqR]; nlinarith
    have hind_le : ∫ t in S, (W ^ 2 - K t) * indB t ≤ ∫ t in B, (W ^ 2 - K t) * M_cap := by
      have h1 : (fun t => (W ^ 2 - K t) * indB t) = Set.indicator B (fun t => (W ^ 2 - K t) * M_cap) := by
        ext t; by_cases ht : t ∈ B <;> simp [indB, ht]
      rw [h1, setIntegral_indicator hB_meas]
      exact setIntegral_mono_set hK_diff_int_B ((ae_restrict_iff' hB_meas).mpr (ae_of_all _ hB_nn))
        (subset_ae_le Set.inter_subset_right)
    have hB_eval : ∫ t in B, (W ^ 2 - K t) * M_cap = 2 * M_cap * W ^ 3 - (2 / 3 : ℝ) * M_cap * W ^ 3 := by
      have hcongr : ∫ t in B, (W ^ 2 - K t) * M_cap = ∫ t in B, (W ^ 2 - (t - t0) ^ 2) * M_cap := by
        refine setIntegral_congr_fun hB_meas fun t ht => ?_
        have hab : |t - t0| ≤ W := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hsqW : (t - t0) ^ 2 ≤ W ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (t - t0)]) hab
        have hsqR : (t - t0) ^ 2 ≤ R ^ 2 := le_trans hsqW (sq_le_sq' (by linarith) hWR)
        dsimp only [K]; rw [min_eq_left hsqR]
      have hsq_int : IntegrableOn (fun a : ℝ => (a - t0) ^ 2) B :=
        ((continuous_id.sub continuous_const).pow 2).continuousOn.integrableOn_Icc
      rw [hcongr, integral_mul_const,
        integral_sub (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hsq_int,
        setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
        integral_sq_centered_Icc hW0]
      ring
    linarith
  constructor
  · intro hI_le
    have hI_nn : 0 ≤ I := integral_nonneg fun t => hg_nn t
    set W := I / (2 * M_cap)
    have hW0 : 0 ≤ W := div_nonneg hI_nn (by positivity)
    have hWR : W ≤ R := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h := hlayer W hW0 hWR
    have heq : W ^ 2 * (I - 2 * M_cap * W) + (2 / 3 : ℝ) * M_cap * W ^ 3 = I ^ 3 / (12 * M_cap ^ 2) := by
      dsimp only [W]; field_simp [hM.ne']; ring
    linarith
  · intro hI_ge
    have h := hlayer R hR.le le_rfl
    linarith

theorem amgm_rect_quad {pX pY sX sY K_v w L s_cap F_ub : ℝ}
    (hpX : 0 ≤ pX) (hpY : 0 ≤ pY) (hsX0 : 0 ≤ sX) (hsX1 : sX ≤ 1) (hsY0 : 0 ≤ sY) (hsY1 : sY ≤ 1)
    (hK : 0 < K_v) (hL : 0 < L) (hF_nn : 0 ≤ F_ub)
    (hscap : s_cap = 1 / L) (_hscap_le1 : s_cap ≤ 1)
    (hX_bnd : sX < s_cap → K_v * pX ^ 2 ≤ sX + w)
    (hY_bnd : sY < s_cap → K_v * pY ^ 2 ≤ sY + w)
    (hcubic : ∀ s, 0 ≤ s → s ≤ s_cap → (s + w) * (1 - L * (2 * s - s ^ 2)) ≤ F_ub) :
    pX * pY * (1 - L * (sX + sY - sX * sY)) ≤ F_ub / K_v := by
  by_cases hbig : s_cap ≤ sX ∨ s_cap ≤ sY
  · have hge : s_cap ≤ sX + sY - sX * sY := by
      rcases hbig with h | h
      · nlinarith
      · nlinarith
    have hLge : 1 ≤ L * (sX + sY - sX * sY) := by
      have := mul_le_mul_of_nonneg_left hge hL.le
      rw [hscap, mul_one_div_cancel hL.ne'] at this; exact this
    have hneg : pX * pY * (1 - L * (sX + sY - sX * sY)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpX hpY) (by linarith)
    exact le_trans hneg (div_nonneg hF_nn hK.le)
  · push Not at hbig
    have h1 := hX_bnd hbig.1
    have h2 := hY_bnd hbig.2
    set s := (sX + sY) / 2
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs1 : s ≤ s_cap := by dsimp only [s]; linarith
    by_cases hpos : 1 - L * (sX + sY - sX * sY) ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpX hpY) hpos) (div_nonneg hF_nn hK.le)
    · push Not at hpos
      have hamgm_p : pX * pY ≤ (s + w) / K_v := by
        rw [le_div_iff₀ hK]
        have hsq : 2 * (pX * pY) ≤ pX ^ 2 + pY ^ 2 := by nlinarith [sq_nonneg (pX - pY)]
        have hsum : K_v * (pX ^ 2 + pY ^ 2) ≤ 2 * (s + w) := by dsimp only [s]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hsq hK.le]
      have hamgm_s : 2 * s - s ^ 2 ≤ sX + sY - sX * sY := by
        dsimp only [s]; nlinarith [sq_nonneg (sX - sY)]
      have hfac : 1 - L * (sX + sY - sX * sY) ≤ 1 - L * (2 * s - s ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hamgm_s hL.le]
      have hsw_nn : 0 ≤ (s + w) / K_v := le_trans (mul_nonneg hpX hpY) hamgm_p
      calc pX * pY * (1 - L * (sX + sY - sX * sY))
          ≤ ((s + w) / K_v) * (1 - L * (sX + sY - sX * sY)) :=
            mul_le_mul_of_nonneg_right hamgm_p hpos.le
        _ ≤ ((s + w) / K_v) * (1 - L * (2 * s - s ^ 2)) :=
            mul_le_mul_of_nonneg_left hfac hsw_nn
        _ = (s + w) * (1 - L * (2 * s - s ^ 2)) / K_v := by ring
        _ ≤ F_ub / K_v := div_le_div_of_nonneg_right (hcubic s hs0 hs1) hK.le


private lemma interval_phase_t0_ex (P : DoubledDensity) {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_sub : I ⊆ period2Dom) {a_H b_H : ℝ} (hab_le : a_H ≤ b_H)
    (hI_Icc : I ⊆ Set.Icc a_H b_H) (hdiam_pi : freqX0 * (b_H - a_H) < Real.pi) :
    let CI := ∫ x in I, P.F2 x * Real.cos (freqX0 * x)
    let SI := ∫ x in I, P.F2 x * Real.sin (freqX0 * x)
    ∃ t0 ∈ Set.Icc a_H b_H,
      (∫ x in I, P.F2 x * Real.cos (freqX0 * (x - t0))) = Real.sqrt (CI ^ 2 + SI ^ 2) ∧
      (∫ x in I, P.F2 x * Real.sin (freqX0 * (x - t0))) = 0 := by
  intro CI SI
  have hI_int : IntegrableOn P.F2 I := P.F2_int.mono_set hI_sub
  set u0 := (a_H + b_H) / 2
  have hFc : IntegrableOn (fun x => P.F2 x * Real.cos (freqX0 * x)) I :=
    hI_int.mono' (P.F2_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_cos_le_one (freqX0 * x)]
  have hFs : IntegrableOn (fun x => P.F2 x * Real.sin (freqX0 * x)) I :=
    hI_int.mono' (P.F2_meas.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
      ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_sin_le_one (freqX0 * x)]
  have hrot_c : ∀ t : ℝ, ∫ x in I, P.F2 x * Real.cos (freqX0 * (x - t)) =
      CI * Real.cos (freqX0 * t) + SI * Real.sin (freqX0 * t) := fun t => by
    rw [show (fun x => P.F2 x * Real.cos (freqX0 * (x - t))) =
      (fun x => Real.cos (freqX0 * t) * (P.F2 x * Real.cos (freqX0 * x)) +
                Real.sin (freqX0 * t) * (P.F2 x * Real.sin (freqX0 * x))) by
        ext x; rw [mul_sub, Real.cos_sub]; ring,
      integral_add (hFc.const_mul _) (hFs.const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [CI, SI]; ring
  have hrot_s : ∀ t : ℝ, ∫ x in I, P.F2 x * Real.sin (freqX0 * (x - t)) =
      SI * Real.cos (freqX0 * t) - CI * Real.sin (freqX0 * t) := fun t => by
    rw [show (fun x => P.F2 x * Real.sin (freqX0 * (x - t))) =
      (fun x => Real.cos (freqX0 * t) * (P.F2 x * Real.sin (freqX0 * x)) -
                Real.sin (freqX0 * t) * (P.F2 x * Real.cos (freqX0 * x))) by
        ext x; rw [mul_sub, Real.sin_sub]; ring,
      integral_sub (hFs.const_mul _) (hFc.const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [CI, SI]; ring
  have h_a : 0 ≤ ∫ x in I, P.F2 x * Real.sin (freqX0 * (x - a_H)) :=
    setIntegral_nonneg hI_meas fun x hx => mul_nonneg (P.F2_nn x)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freqX0_pos.le (by linarith [(hI_Icc hx).1]))
        (by have := mul_le_mul_of_nonneg_left (show x - a_H ≤ b_H - a_H by linarith [(hI_Icc hx).2]) freqX0_pos.le; linarith))
  have h_b : ∫ x in I, P.F2 x * Real.sin (freqX0 * (x - b_H)) ≤ 0 := by
    have hnn : 0 ≤ ∫ x in I, P.F2 x * (-Real.sin (freqX0 * (x - b_H))) :=
      setIntegral_nonneg hI_meas fun x hx => mul_nonneg (P.F2_nn x) (by
        rw [← Real.sin_neg, ← mul_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freqX0_pos.le (by linarith [(hI_Icc hx).2]))
          (by have := mul_le_mul_of_nonneg_left (show -(x - b_H) ≤ b_H - a_H by linarith [(hI_Icc hx).1]) freqX0_pos.le; linarith))
    rw [show (fun x => P.F2 x * -Real.sin (freqX0 * (x - b_H))) = (fun x => -(P.F2 x * Real.sin (freqX0 * (x - b_H)))) by ext x; ring,
      integral_neg] at hnn
    linarith
  have hcont_s : Continuous (fun t => SI * Real.cos (freqX0 * t) - CI * Real.sin (freqX0 * t)) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  rw [hrot_s a_H] at h_a; rw [hrot_s b_H] at h_b
  obtain ⟨t0, ht0_mem, ht0_zero⟩ := intermediate_value_Icc' hab_le hcont_s.continuousOn ⟨h_b, h_a⟩
  refine ⟨t0, ht0_mem, ?_, by rw [hrot_s t0]; exact ht0_zero⟩
  have hC0_sq : (∫ x in I, P.F2 x * Real.cos (freqX0 * (x - t0))) ^ 2 = CI ^ 2 + SI ^ 2 := by
    rw [hrot_c t0]
    have hsc := Real.sin_sq_add_cos_sq (freqX0 * t0)
    nlinarith [ht0_zero]
  have hC0_nn : 0 ≤ ∫ x in I, P.F2 x * Real.cos (freqX0 * (x - t0)) := by
    have hhalf : freqX0 * ((b_H - a_H) / 2) < Real.pi / 2 := by
      linarith [hdiam_pi, show freqX0 * ((b_H - a_H) / 2) = (freqX0 * (b_H - a_H)) / 2 by ring]
    have hCu0_nn : 0 ≤ ∫ x in I, P.F2 x * Real.cos (freqX0 * (x - u0)) :=
      setIntegral_nonneg hI_meas fun x hx => mul_nonneg (P.F2_nn x) (by
        apply Real.cos_nonneg_of_mem_Icc
        have h1 := (hI_Icc hx).1; have h2 := (hI_Icc hx).2
        have hbd : |x - u0| ≤ (b_H - a_H) / 2 := abs_le.mpr ⟨by dsimp only [u0]; linarith, by dsimp only [u0]; linarith⟩
        have hmul : |freqX0 * (x - u0)| ≤ freqX0 * ((b_H - a_H) / 2) := by
          rw [abs_mul, abs_of_pos freqX0_pos]; exact mul_le_mul_of_nonneg_left hbd freqX0_pos.le
        rcases abs_le.mp hmul with ⟨hl, hr'⟩
        exact ⟨by linarith [hl, hhalf], by linarith [hr', hhalf]⟩)
    have hcos_pos : 0 < Real.cos (freqX0 * (t0 - u0)) := by
      apply Real.cos_pos_of_mem_Ioo
      have hbd : |t0 - u0| ≤ (b_H - a_H) / 2 := abs_le.mpr ⟨by dsimp only [u0]; linarith [ht0_mem.1], by dsimp only [u0]; linarith [ht0_mem.2]⟩
      have hmul : |freqX0 * (t0 - u0)| ≤ freqX0 * ((b_H - a_H) / 2) := by
        rw [abs_mul, abs_of_pos freqX0_pos]; exact mul_le_mul_of_nonneg_left hbd freqX0_pos.le
      rcases abs_le.mp hmul with ⟨hl, hr'⟩
      exact ⟨by linarith [hl, hhalf], by linarith [hr', hhalf]⟩
    have hid : ∫ x in I, P.F2 x * Real.cos (freqX0 * (x - u0)) =
        Real.cos (freqX0 * (t0 - u0)) * (∫ x in I, P.F2 x * Real.cos (freqX0 * (x - t0))) := by
      rw [hrot_c u0, hrot_c t0]
      have hsub : freqX0 * u0 = freqX0 * t0 - freqX0 * (t0 - u0) := by ring
      rw [hsub, Real.cos_sub, Real.sin_sub]
      linear_combination -Real.sin (freqX0 * (t0 - u0)) * ht0_zero
    nlinarith only [hCu0_nn, hcos_pos, hid]
  rw [← Real.sqrt_sq hC0_nn, hC0_sq]

private lemma interval_phase_g_le_H2 (P : DoubledDensity) {I H_dom : Set ℝ}
    (hI_meas : MeasurableSet I) (hI_sub : I ⊆ period2Dom)
    (hH_meas : MeasurableSet H_dom) (hH_sub_dom : H_dom ⊆ period2Dom)
    {r : ℝ} (hsub_r : Set.Icc (-r) r ⊆ period2Dom)
    (hH_supp : ∀ x ∈ I, ∀ v ∈ Set.Icc (-r) r, x - v ∈ H_dom)
    (hprod_int : Integrable (fun p : ℝ × ℝ => P.F2 p.1 * Set.indicator I P.F2 (p.2 + p.1))
      ((volume.restrict (Set.Icc (-r) r)).prod volume))
    (hg_meas : Measurable fun t => ∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v))
    (hg_int : Integrable fun t => ∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v)) :
    ∀ᵐ t ∂(volume.restrict H_dom),
      (∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v)) ≤ targetM + P.H2 t := by
  let fI : ℝ → ℝ := Set.indicator I P.F2
  have hfI_meas : Measurable fI := P.F2_meas.indicator hI_meas
  have hfI_nn : ∀ x, 0 ≤ fI x := fun x => Set.indicator_nonneg (fun y _ => P.F2_nn y) x
  let g : ℝ → ℝ := fun t => ∫ v in Set.Icc (-r) r, P.F2 v * fI (t + v)
  have hle_G2_ae : ∀ᵐ t ∂(volume.restrict H_dom), g t ≤ P.G2 t := by
    have hA_le : ∀ A : Set ℝ, MeasurableSet A → A ⊆ H_dom → ∫ t in A, g t ≤ ∫ t in A, P.G2 t := fun A hA_m hA_sub => by
      classical
      let ψ : ℝ → ℝ := fun t => if wrap2 t ∈ A then 1 else 0
      have hψ_m : Measurable ψ := Measurable.ite (wrap2_meas hA_m) measurable_const measurable_const
      have hψ_per : Function.Periodic ψ period2L0 := fun t => by dsimp only [ψ]; rw [wrap2_periodic t]
      have hψ_bd : ∃ C : ℝ, ∀ t, |ψ t| ≤ C := ⟨1, fun t => by dsimp only [ψ]; split_ifs <;> norm_num⟩
      have hG2_eq : ∫ t in A, P.G2 t = ∫ t in period2Dom, P.G2 t * ψ t := by
        rw [show ∫ t in A, P.G2 t = ∫ t in period2Dom, A.indicator P.G2 t by
          rw [setIntegral_indicator hA_m, Set.inter_eq_right.mpr (hA_sub.trans hH_sub_dom)]]
        refine setIntegral_congr_fun period2Dom_meas fun t ht => ?_
        dsimp only [ψ]; rw [wrap2_eq_self ht]; by_cases h : t ∈ A <;> simp [h]
      rw [hG2_eq, P.bilinear_corr2 ψ hψ_m hψ_per hψ_bd]
      have hprod_A : Integrable (fun p : ℝ × ℝ => P.F2 p.1 * (fI (p.2 + p.1) * A.indicator (fun _ => (1 : ℝ)) p.2))
          ((volume.restrict (Set.Icc (-r) r)).prod volume) := by
        refine hprod_int.mono' ((P.F2_meas.comp measurable_fst).mul
          ((hfI_meas.comp (measurable_snd.add measurable_fst)).mul
            ((measurable_const.indicator hA_m).comp measurable_snd))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F2_nn p.1), abs_of_nonneg (hfI_nn _)]
        by_cases hp : p.2 ∈ A
        · simp [hp]; dsimp only [fI]; exact le_rfl
        · simp [hp]; exact mul_nonneg (P.F2_nn p.1) (hfI_nn _)
      have hLHS_eq : ∫ t in A, g t = ∫ v in Set.Icc (-r) r, P.F2 v * (∫ w in I, P.F2 w * A.indicator (fun _ => (1 : ℝ)) (w - v)) := by
        rw [← integral_indicator hA_m]
        have h1 : ∀ t, A.indicator g t = ∫ v in Set.Icc (-r) r, P.F2 v * (fI (t + v) * A.indicator (fun _ => (1 : ℝ)) t) := fun t => by
          by_cases ht : t ∈ A <;> simp [ht, g]
        simp_rw [h1]
        rw [← integral_integral_swap hprod_A]
        refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
        have hsh : ∫ a : ℝ, fI (a + v) * A.indicator (fun _ => (1 : ℝ)) a =
            ∫ w : ℝ, fI w * A.indicator (fun _ => (1 : ℝ)) (w - v) := by
          simpa [add_sub_cancel_right] using
            MeasureTheory.integral_add_right_eq_self (fun w => fI w * A.indicator (fun _ => (1 : ℝ)) (w - v)) v
        rw [integral_const_mul, hsh]
        have h2 : (fun w => fI w * A.indicator (fun _ => (1 : ℝ)) (w - v)) =
            I.indicator (fun w => P.F2 w * A.indicator (fun _ => (1 : ℝ)) (w - v)) := by
          ext w; by_cases hw : w ∈ I <;> simp [fI, hw]
        rw [h2, integral_indicator hI_meas]
      rw [hLHS_eq]
      have hinner_le : ∀ v ∈ Set.Icc (-r) r,
          ∫ w in I, P.F2 w * A.indicator (fun _ => (1 : ℝ)) (w - v) ≤
          ∫ w in period2Dom, P.F2 w * ψ (w - v) := fun v hv => by
        have hi_dom : IntegrableOn (fun w => P.F2 w * ψ (w - v)) period2Dom :=
          P.F2_int.mono' (P.F2_meas.mul (hψ_m.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
            ae_of_all _ fun w => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn w)]
              dsimp only [ψ]; split_ifs <;> simp [P.F2_nn w]
        have heq_I : ∫ w in I, P.F2 w * A.indicator (fun _ => (1 : ℝ)) (w - v) =
            ∫ w in I, P.F2 w * ψ (w - v) := by
          refine setIntegral_congr_fun hI_meas fun w hw => ?_
          have hmem : w - v ∈ period2Dom := hH_sub_dom (hH_supp w hw v hv)
          dsimp only [ψ]; rw [wrap2_eq_self hmem]; by_cases h : w - v ∈ A <;> simp [h]
        rw [heq_I]
        exact setIntegral_mono_set hi_dom (ae_of_all _ fun w => mul_nonneg (P.F2_nn w) (by dsimp only [ψ]; split_ifs <;> norm_num)) (subset_ae_le hI_sub)
      have houter_int : IntegrableOn (fun v => P.F2 v * ∫ w in period2Dom, P.F2 w * ψ (w - v)) period2Dom := by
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
        simpa [integral_const_mul] using hF2_p.integral_prod_left
      have hLHS_int : IntegrableOn (fun v => P.F2 v * ∫ w in I, P.F2 w * A.indicator (fun _ => (1 : ℝ)) (w - v)) (Set.Icc (-r) r) := by
        have h1 : IntegrableOn (fun v => ∫ t, P.F2 v * (fI (t + v) * A.indicator (fun _ => (1 : ℝ)) t)) (Set.Icc (-r) r) :=
          hprod_A.integral_prod_left
        refine h1.congr_fun (fun v _ => ?_) measurableSet_Icc
        dsimp only
        have hsh : ∫ a : ℝ, fI (a + v) * A.indicator (fun _ => (1 : ℝ)) a =
            ∫ w : ℝ, fI w * A.indicator (fun _ => (1 : ℝ)) (w - v) := by
          simpa [add_sub_cancel_right] using
            MeasureTheory.integral_add_right_eq_self (fun w => fI w * A.indicator (fun _ => (1 : ℝ)) (w - v)) v
        rw [integral_const_mul, hsh]
        have h2 : (fun w => fI w * A.indicator (fun _ => (1 : ℝ)) (w - v)) =
            I.indicator (fun w => P.F2 w * A.indicator (fun _ => (1 : ℝ)) (w - v)) := by
          ext w; by_cases hw : w ∈ I <;> simp [fI, hw]
        rw [h2, integral_indicator hI_meas]
      refine le_trans (setIntegral_mono_on hLHS_int (houter_int.mono_set hsub_r) measurableSet_Icc fun v hv =>
        mul_le_mul_of_nonneg_left (hinner_le v hv) (P.F2_nn v)) ?_
      exact setIntegral_mono_set houter_int
        (ae_of_all _ fun v => mul_nonneg (P.F2_nn v) (integral_nonneg fun w => mul_nonneg (P.F2_nn w) (by dsimp only [ψ]; split_ifs <;> norm_num)))
        (subset_ae_le hsub_r)
    set Bad := {t ∈ H_dom | P.G2 t < g t}
    have hBad_m : MeasurableSet Bad := hH_meas.inter (measurableSet_lt P.G2_meas hg_meas)
    have hBad_sub : Bad ⊆ H_dom := fun _ ht => ht.1
    have hle := hA_le Bad hBad_m hBad_sub
    have hdiff_le : ∫ t in Bad, (g t - P.G2 t) ≤ 0 := by
      rw [integral_sub hg_int.integrableOn (P.G2_int.mono_set (hBad_sub.trans hH_sub_dom))]; linarith
    have hdiff_nn : ∀ t ∈ Bad, 0 ≤ g t - P.G2 t := fun t ht => by linarith [ht.2]
    have hdiff_zero : ∫ t in Bad, (g t - P.G2 t) = 0 :=
      le_antisymm hdiff_le (setIntegral_nonneg hBad_m hdiff_nn)
    have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hBad_m).mpr (ae_of_all _ hdiff_nn))
      (hg_int.integrableOn.sub (P.G2_int.mono_set (hBad_sub.trans hH_sub_dom)))).mp hdiff_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hBad_m] at hae_zero
    rw [ae_restrict_iff' hH_meas]
    filter_upwards [hae_zero] with t ht hmem
    by_contra hlt; push Not at hlt
    have h0 := ht ⟨hmem, hlt⟩
    dsimp only [Pi.zero_apply] at h0; linarith
  have hae_G2 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hH_sub_dom P.H2_ae_eq
  filter_upwards [hle_G2_ae, hae_G2] with t h1 h2
  have hw : win2 t ≤ 1 := by unfold win2; split_ifs <;> norm_num
  nlinarith [targetM_pos]

private lemma interval_phase_Me_le (P : DoubledDensity) {H_dom : Set ℝ} {g : ℝ → ℝ} {phi_var : ℝ}
    (hH_meas : MeasurableSet H_dom)
    (hH_half : H_dom ⊆ Set.Ioc 0 periodL0 ∨ H_dom ⊆ Set.Ioc (-periodL0) 0)
    (hH_sub_dom : H_dom ⊆ period2Dom)
    (hH_phi : ∀ t ∈ H_dom, phi_var ≤ 1 - Real.cos (freqX0 * t))
    (hphi_pos : 0 < phi_var)
    (hg_le_G2 : ∀ᵐ t ∂(volume.restrict H_dom), g t ≤ targetM + P.H2 t)
    (hge_int : IntegrableOn (fun t => max 0 (g t - targetM)) H_dom) :
    ∫ t in H_dom, max 0 (g t - targetM) ≤ (deltaHi / 2) / phi_var := by
  let g_e : ℝ → ℝ := fun t => max 0 (g t - targetM)
  have hge_le_H2 : ∀ᵐ t ∂(volume.restrict H_dom), g_e t ≤ P.H2 t := by
    filter_upwards [hg_le_G2] with t ht
    dsimp only [g_e]; exact max_le (P.H2_nn t) (by linarith)
  have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
    measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hH2_phi_dom : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) period2Dom :=
    (P.H2_int.const_mul 2).mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <| ae_of_all _ fun t => by
      have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
      have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg h1]; nlinarith [P.H2_nn t]
  have h1 : ∫ t in H_dom, g_e t ≤ ∫ t in H_dom, P.H2 t * (1 - Real.cos (freqX0 * t)) / phi_var := by
    refine integral_mono_ae hge_int ((hH2_phi_dom.mono_set hH_sub_dom).div_const phi_var) ?_
    filter_upwards [ae_restrict_mem hH_meas, hge_le_H2] with t ht hle
    rw [le_div_iff₀ hphi_pos]; nlinarith [hH_phi t ht, P.H2_nn t]
  refine le_trans h1 ?_
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ hphi_pos.le
  rcases hH_half with hpos | hneg
  · exact le_trans (setIntegral_mono_set (hH2_phi_dom.mono_set (fun t (ht : t ∈ Set.Ioc 0 periodL0) => ⟨by linarith [ht.1, periodL0_pos], ht.2⟩))
      (ae_of_all _ fun t => mul_nonneg (P.H2_nn t) (by linarith [Real.cos_le_one (freqX0 * t)])) (subset_ae_le hpos))
      (integral_H2_pos_half_le P)
  · have hneg_eq : ∫ t in Set.Ioc (-periodL0) (0 : ℝ), P.H2 t * (1 - Real.cos (freqX0 * t)) =
        ∫ t in Set.Ioc (0 : ℝ) periodL0, P.H2 t * (1 - Real.cos (freqX0 * t)) := by
      rw [← intervalIntegral.integral_of_le (by linarith [periodL0_pos] : -periodL0 ≤ 0),
        ← intervalIntegral.integral_of_le periodL0_pos.le]
      have hcn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := periodL0)
        (f := fun t => P.H2 t * (1 - Real.cos (freqX0 * t)))
      simp only [neg_zero] at hcn
      rw [← hcn]
      refine intervalIntegral.integral_congr fun t _ => by rw [P.H2_even t, mul_neg, Real.cos_neg]
    refine le_trans (setIntegral_mono_set (hH2_phi_dom.mono_set (fun t (ht : t ∈ Set.Ioc (-periodL0) 0) => ⟨ht.1, by linarith [ht.2, periodL0_pos]⟩))
      (ae_of_all _ fun t => mul_nonneg (P.H2_nn t) (by linarith [Real.cos_le_one (freqX0 * t)])) (subset_ae_le hneg)) ?_
    rw [hneg_eq]; exact integral_H2_pos_half_le P

private lemma interval_phase_cos_conv (P : DoubledDensity) {I H_dom : Set ℝ}
    (hI_meas : MeasurableSet I) (hI_sub : I ⊆ period2Dom)
    (hH_meas : MeasurableSet H_dom)
    {r q0 V0 t0 : ℝ} (hsub_r : Set.Icc (-r) r ⊆ period2Dom)
    (hq0_pos : 0 < q0) (hq0_le : q0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v)
    (hV0_le : ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2 ≤ V0)
    (hp_I_pos : 0 < ∫ x in I, P.F2 x)
    (hC0_eq : ∫ x in I, P.F2 x * Real.cos (freqX0 * (x - t0)) =
      Real.sqrt ((∫ x in I, P.F2 x * Real.cos (freqX0 * x)) ^ 2 + (∫ x in I, P.F2 x * Real.sin (freqX0 * x)) ^ 2))
    (hS0_eq : ∫ x in I, P.F2 x * Real.sin (freqX0 * (x - t0)) = 0)
    (hprod_int : Integrable (fun p : ℝ × ℝ => P.F2 p.1 * Set.indicator I P.F2 (p.2 + p.1))
      ((volume.restrict (Set.Icc (-r) r)).prod volume))
    (hg_meas : Measurable fun t => ∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v))
    (hg_nn : ∀ t, 0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v))
    (hg_int : Integrable fun t => ∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v))
    (hg_supp : ∀ t, t ∉ H_dom → (∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v)) = 0)
    (hg_mass : ∫ t in H_dom, (∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v)) =
      (∫ v in Set.Icc (-r) r, P.F2 v) * (∫ x in I, P.F2 x)) :
    let pI := ∫ x in I, P.F2 x
    let CI := ∫ x in I, P.F2 x * Real.cos (freqX0 * x)
    let SI := ∫ x in I, P.F2 x * Real.sin (freqX0 * x)
    let sI := 1 - Real.sqrt (CI ^ 2 + SI ^ 2) / pI
    let var_phi := (freqX0 ^ 2 / 2) * (V0 / q0)
    let q_mass := ∫ v in Set.Icc (-r) r, P.F2 v
    ∫ t in H_dom, (∫ v in Set.Icc (-r) r, P.F2 v * Set.indicator I P.F2 (t + v)) * (1 - Real.cos (freqX0 * (t - t0))) ≤
      (q_mass * pI) * (sI + var_phi) := by
  intro pI CI SI sI var_phi q_mass
  have hI_int : IntegrableOn P.F2 I := P.F2_int.mono_set hI_sub
  have hF2_r : IntegrableOn P.F2 (Set.Icc (-r) r) := P.F2_int.mono_set hsub_r
  set M_tot := q_mass * pI
  have hR_I_nn : 0 ≤ Real.sqrt (CI ^ 2 + SI ^ 2) := Real.sqrt_nonneg _
  let fI : ℝ → ℝ := Set.indicator I P.F2
  have hfI_meas : Measurable fI := P.F2_meas.indicator hI_meas
  have hfI_nn : ∀ x, 0 ≤ fI x := fun x => Set.indicator_nonneg (fun y _ => P.F2_nn y) x
  let g : ℝ → ℝ := fun t => ∫ v in Set.Icc (-r) r, P.F2 v * fI (t + v)
  have hprod_cos : Integrable (fun p : ℝ × ℝ => P.F2 p.1 * (fI (p.2 + p.1) * Real.cos (freqX0 * (p.2 - t0))))
      ((volume.restrict (Set.Icc (-r) r)).prod volume) := by
    refine hprod_int.mono' ((P.F2_meas.comp measurable_fst).mul
      ((hfI_meas.comp (measurable_snd.add measurable_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_snd.sub continuous_const))).measurable)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        simp only [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F2_nn p.1), abs_of_nonneg (hfI_nn _)]
        nlinarith [mul_nonneg (P.F2_nn p.1) (hfI_nn (p.2 + p.1)), Real.abs_cos_le_one (freqX0 * (p.2 - t0))])
  have hg_cos_eq : ∫ t in H_dom, g t * Real.cos (freqX0 * (t - t0)) =
      (∫ v in Set.Icc (-r) r, P.F2 v * Real.cos (freqX0 * v)) * Real.sqrt (CI ^ 2 + SI ^ 2) := by
    have h1 : ∫ t in H_dom, g t * Real.cos (freqX0 * (t - t0)) = ∫ t, g t * Real.cos (freqX0 * (t - t0)) := by
      rw [← integral_indicator hH_meas]; congr 1; ext t
      by_cases ht : t ∈ H_dom
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; dsimp only [g, fI]; rw [hg_supp t ht, zero_mul]
    rw [h1]
    have h2 : ∀ t, g t * Real.cos (freqX0 * (t - t0)) =
        ∫ v in Set.Icc (-r) r, P.F2 v * (fI (t + v) * Real.cos (freqX0 * (t - t0))) := fun t => by
      dsimp only [g]; rw [← integral_mul_const]; congr 1; ext v; ring
    simp_rw [h2]
    rw [← integral_integral_swap hprod_cos]
    have hinner : ∀ v : ℝ, ∫ t, P.F2 v * (fI (t + v) * Real.cos (freqX0 * (t - t0))) =
        P.F2 v * Real.cos (freqX0 * v) * Real.sqrt (CI ^ 2 + SI ^ 2) := fun v => by
      have hsh : ∫ a : ℝ, fI (a + v) * Real.cos (freqX0 * (a - t0)) =
          ∫ x : ℝ, fI x * Real.cos (freqX0 * (x - v - t0)) := by
        simpa [add_sub_cancel_right] using
          MeasureTheory.integral_add_right_eq_self (fun x => fI x * Real.cos (freqX0 * (x - v - t0))) v
      rw [integral_const_mul, hsh]
      have h3 : (fun x => fI x * Real.cos (freqX0 * (x - v - t0))) =
          I.indicator (fun x => P.F2 x * Real.cos (freqX0 * (x - t0) - freqX0 * v)) := by
        ext x; by_cases hx : x ∈ I
        · dsimp only [fI]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; congr 2; ring
        · dsimp only [fI]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
      rw [h3, integral_indicator hI_meas]
      have hFc0 : IntegrableOn (fun x => P.F2 x * Real.cos (freqX0 * (x - t0))) I :=
        hI_int.mono' (P.F2_meas.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
          ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_cos_le_one (freqX0 * (x - t0))]
      have hFs0 : IntegrableOn (fun x => P.F2 x * Real.sin (freqX0 * (x - t0))) I :=
        hI_int.mono' (P.F2_meas.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
          ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_sin_le_one (freqX0 * (x - t0))]
      rw [show (fun x => P.F2 x * Real.cos (freqX0 * (x - t0) - freqX0 * v)) =
        (fun x => Real.cos (freqX0 * v) * (P.F2 x * Real.cos (freqX0 * (x - t0))) +
                  Real.sin (freqX0 * v) * (P.F2 x * Real.sin (freqX0 * (x - t0)))) by
          ext x; rw [Real.cos_sub]; ring,
        integral_add (hFc0.const_mul _) (hFs0.const_mul _), integral_const_mul, integral_const_mul,
        hC0_eq, hS0_eq, mul_zero, add_zero]; ring
    simp_rw [hinner, integral_mul_const]
  have hg_cos_int : IntegrableOn (fun t => g t * Real.cos (freqX0 * (t - t0))) H_dom :=
    hg_int.integrableOn.mono' (hg_meas.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn t)]
        nlinarith [hg_nn t, Real.abs_cos_le_one (freqX0 * (t - t0))]
  rw [show (fun t => g t * (1 - Real.cos (freqX0 * (t - t0)))) = (fun t => g t - g t * Real.cos (freqX0 * (t - t0))) by ext t; ring,
    integral_sub hg_int.integrableOn hg_cos_int, hg_mass, hg_cos_eq]
  have hcos_v_lo : q_mass - (freqX0 ^ 2 / 2) * V0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v * Real.cos (freqX0 * v) := by
    have hFv2 : IntegrableOn (fun v => P.F2 v * v ^ 2) (Set.Icc (-r) r) :=
      (hF2_r.const_mul (r ^ 2)).mono' (P.F2_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable <|
        (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (sq_nonneg v)]
          have hr_nn : 0 ≤ r := by linarith [hv.1, hv.2]
          have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg v]) (abs_le.mpr hv)
          nlinarith [P.F2_nn v])
    have hFcos : IntegrableOn (fun v => P.F2 v * Real.cos (freqX0 * v)) (Set.Icc (-r) r) :=
      hF2_r.mono' (P.F2_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
        ae_of_all _ fun v => by simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v)]; nlinarith [P.F2_nn v, Real.abs_cos_le_one (freqX0 * v)]
    have h1 : ∫ v in Set.Icc (-r) r, P.F2 v * (1 - Real.cos (freqX0 * v)) ≤
        ∫ v in Set.Icc (-r) r, (freqX0 ^ 2 / 2) * (P.F2 v * v ^ 2) :=
      setIntegral_mono_on (IntegrableOn.congr_fun (hF2_r.sub hFcos) (fun v _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc)
        (hFv2.const_mul _) measurableSet_Icc fun v _ => by
          have h := one_sub_cos_le_sq_div_two (freqX0 * v)
          have := mul_le_mul_of_nonneg_left h (P.F2_nn v); nlinarith
    rw [show (fun v => P.F2 v * (1 - Real.cos (freqX0 * v))) = (fun v => P.F2 v - P.F2 v * Real.cos (freqX0 * v)) by ext v; ring,
      integral_sub hF2_r hFcos, integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hV0_le (show (0 : ℝ) ≤ freqX0 ^ 2 / 2 by positivity)
    dsimp only [q_mass]; linarith
  have hRI_le : Real.sqrt (CI ^ 2 + SI ^ 2) ≤ pI := by
    have : Real.sqrt (CI ^ 2 + SI ^ 2) = ∫ x in I, P.F2 x * Real.cos (freqX0 * (x - t0)) := hC0_eq.symm
    rw [this]
    refine setIntegral_mono_on (hI_int.mono' (P.F2_meas.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable <|
      ae_of_all _ fun x => by simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn x)]; nlinarith [P.F2_nn x, Real.abs_cos_le_one (freqX0 * (x - t0))])
      hI_int hI_meas fun x _ => by nlinarith [P.F2_nn x, Real.cos_le_one (freqX0 * (x - t0))]
  have hV0_nn : 0 ≤ V0 := le_trans (integral_nonneg fun v => mul_nonneg (P.F2_nn v) (sq_nonneg v)) hV0_le
  have hmul : (q_mass - (freqX0 ^ 2 / 2) * V0) * Real.sqrt (CI ^ 2 + SI ^ 2) ≤
      (∫ v in Set.Icc (-r) r, P.F2 v * Real.cos (freqX0 * v)) * Real.sqrt (CI ^ 2 + SI ^ 2) :=
    mul_le_mul_of_nonneg_right hcos_v_lo hR_I_nn
  have hvp : (freqX0 ^ 2 / 2) * V0 * Real.sqrt (CI ^ 2 + SI ^ 2) ≤ M_tot * var_phi := by
    dsimp only [M_tot, var_phi]
    have h1 : (freqX0 ^ 2 / 2) * V0 * Real.sqrt (CI ^ 2 + SI ^ 2) ≤ (freqX0 ^ 2 / 2) * V0 * pI :=
      mul_le_mul_of_nonneg_left hRI_le (by positivity)
    have h2 : (freqX0 ^ 2 / 2) * V0 * pI = (q0 * pI) * ((freqX0 ^ 2 / 2) * (V0 / q0)) := by
      field_simp [hq0_pos.ne']
    have h3 : q0 * pI ≤ q_mass * pI := mul_le_mul_of_nonneg_right hq0_le hp_I_pos.le
    have hpos_v : (0 : ℝ) ≤ (freqX0 ^ 2 / 2) * (V0 / q0) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h3 hpos_v
    linarith only [h1, h2, h4]
  have hs_id : M_tot - q_mass * Real.sqrt (CI ^ 2 + SI ^ 2) = M_tot * sI := by
    have hpI_ne : pI ≠ 0 := hp_I_pos.ne'
    dsimp only [M_tot, sI]; field_simp [hpI_ne]
  linarith only [hmul, hvp, hs_id]

private lemma interval_phase_young
    {q0 c_curv phi_var eta_v M_e X : ℝ}
    (hq0_pos : 0 < q0) (hc_pos : 0 < c_curv) (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_pos : 0 < phi_var) (heta0 : 0 < eta_v)
    (hMe_nn : 0 ≤ M_e) (hMe_le : M_e ≤ (deltaHi / 2) / phi_var) :
    let gamma0 := (q0 / (2 * targetM)) ^ 2 / 3
    let c_err := (freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)
    c_curv * (X * M_e / (4 * targetM ^ 2)) ≤
      eta_v * c_curv * (X ^ 2 / (12 * targetM ^ 2)) + c_err ^ 2 / (4 * eta_v * c_curv * gamma0) := by
  intro gamma0 c_err
  have htm := targetM_pos
  have h1 : c_curv * (X * M_e / (4 * targetM ^ 2)) ≤
      eta_v * c_curv * (X ^ 2 / (12 * targetM ^ 2)) + 3 * c_curv * M_e ^ 2 / (16 * eta_v * targetM ^ 2) := by
    set A := eta_v * c_curv / (12 * targetM ^ 2)
    set B := c_curv * M_e / (4 * targetM ^ 2)
    have ha_pos : 0 < A := by dsimp only [A]; positivity
    have hsqa : Real.sqrt A ^ 2 = A := Real.sq_sqrt ha_pos.le
    have hr_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr ha_pos
    have hsq : 0 ≤ (Real.sqrt A * X - B / (2 * Real.sqrt A)) ^ 2 := sq_nonneg _
    have hexp1 : (Real.sqrt A * X - B / (2 * Real.sqrt A)) ^ 2 =
        A * X ^ 2 - B * X + B ^ 2 / (4 * A) := by
      have h1 : (Real.sqrt A * X - B / (2 * Real.sqrt A)) ^ 2 =
          Real.sqrt A ^ 2 * X ^ 2 - B * X + B ^ 2 / (4 * Real.sqrt A ^ 2) := by
        field_simp [hr_pos.ne']; ring
      rw [h1, hsqa]
    have hterm1 : A * X ^ 2 = eta_v * c_curv * (X ^ 2 / (12 * targetM ^ 2)) := by dsimp only [A]; ring
    have hterm2 : B * X = c_curv * (X * M_e / (4 * targetM ^ 2)) := by dsimp only [B]; ring
    have hterm3 : B ^ 2 / (4 * A) = 3 * c_curv * M_e ^ 2 / (16 * eta_v * targetM ^ 2) := by
      dsimp only [A, B]; field_simp [heta0.ne', hc_pos.ne', htm.ne']; ring
    rw [hexp1, hterm1, hterm2, hterm3] at hsq; linarith only [hsq]
  have h2 : 3 * c_curv * M_e ^ 2 / (16 * eta_v * targetM ^ 2) ≤ c_err ^ 2 / (4 * eta_v * c_curv * gamma0) := by
    have hMe_sq : M_e ^ 2 ≤ ((deltaHi / 2) / phi_var) ^ 2 := sq_le_sq' (by linarith only [hMe_nn, hMe_le]) hMe_le
    have hcc_sq : c_curv ^ 2 ≤ (freqX0 ^ 2 / 2) ^ 2 := sq_le_sq' (by linarith only [hc_pos, hc_ub]) hc_ub
    have hid_eps : c_err ^ 2 / (4 * eta_v * c_curv * gamma0) =
        3 * (freqX0 ^ 2 / 2) ^ 2 * ((deltaHi / 2) / phi_var) ^ 2 / (16 * eta_v * c_curv * targetM ^ 2) := by
      dsimp only [c_err, gamma0]; field_simp [heta0.ne', hc_pos.ne', hq0_pos.ne', htm.ne', hphi_pos.ne']; ring
    rw [hid_eps]
    have hnum : 3 * c_curv ^ 2 * M_e ^ 2 ≤ 3 * (freqX0 ^ 2 / 2) ^ 2 * ((deltaHi / 2) / phi_var) ^ 2 := by
      have h3 : c_curv ^ 2 * M_e ^ 2 ≤ (freqX0 ^ 2 / 2) ^ 2 * ((deltaHi / 2) / phi_var) ^ 2 :=
        mul_le_mul hcc_sq hMe_sq (sq_nonneg _) (by positivity)
      linarith only [h3]
    have hden_pos : 0 < 16 * eta_v * c_curv * targetM ^ 2 := by positivity
    have hrew : 3 * c_curv * M_e ^ 2 / (16 * eta_v * targetM ^ 2) =
        3 * c_curv ^ 2 * M_e ^ 2 / (16 * eta_v * c_curv * targetM ^ 2) := by
      field_simp [heta0.ne', hc_pos.ne', htm.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  linarith only [h1, h2]

private lemma interval_phase_finish
    {q0 q_mass pI sI var_phi R_test c_curv phi_var eta_v p_tilde_max b M_b M_e bath_val : ℝ}
    (hq0_pos : 0 < q0) (hq0_le : q0 ≤ q_mass) (hp_I_pos : 0 < pI)
    (hR_test : 0 < R_test) (hc_pos : 0 < c_curv) (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_pos : 0 < phi_var) (heta0 : 0 < eta_v) (heta1 : eta_v < 1)
    (hp_tm_nn : 0 ≤ p_tilde_max) (hptm_le : p_tilde_max ≤ R_test * (2 * targetM) / q0)
    (hM_split : q_mass * pI = M_b + M_e) (hMb_nn : 0 ≤ M_b) (hMe_nn : 0 ≤ M_e)
    (hMe_le : M_e ≤ (deltaHi / 2) / phi_var)
    (hcurv_comb : c_curv * bath_val ≤ (q_mass * pI) * (sI + var_phi))
    (hbath1 : M_b ≤ 2 * targetM * R_test → M_b ^ 3 / (12 * targetM ^ 2) ≤ bath_val)
    (hbath2 : 2 * targetM * R_test ≤ M_b → M_b * R_test ^ 2 - (4 / 3 : ℝ) * targetM * R_test ^ 3 ≤ bath_val)
    (hptm_big : b < (1 - eta_v) * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3) * p_tilde_max ^ 2 -
      (var_phi + ((freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)) ^ 2 /
        (4 * eta_v * c_curv * ((q0 / (2 * targetM)) ^ 2 / 3))))
    (hsI_lt : sI < b) :
    let gamma0 := (q0 / (2 * targetM)) ^ 2 / 3
    let c_err := (freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)
    let K_v := (1 - eta_v) * c_curv * gamma0
    let w_phi := var_phi + c_err ^ 2 / (4 * eta_v * c_curv * gamma0)
    K_v * pI ^ 2 ≤ sI + w_phi := by
  intro gamma0 c_err K_v w_phi
  have hqm_pos : 0 < q_mass := lt_of_lt_of_le hq0_pos hq0_le
  set M_tot := q_mass * pI
  have hM_pos : 0 < M_tot := mul_pos hqm_pos hp_I_pos
  have htm := targetM_pos
  rcases le_or_gt M_b (2 * targetM * R_test) with hMb_le | hMb_gt
  · have hbt := hbath1 hMb_le
    have hcomb : c_curv * (M_b ^ 3 / (12 * targetM ^ 2)) ≤ M_tot * (sI + var_phi) :=
      le_trans (mul_le_mul_of_nonneg_left hbt hc_pos.le) hcurv_comb
    have hcube : M_tot ^ 3 - 3 * M_tot ^ 2 * M_e ≤ M_b ^ 3 := by
      have hsub : M_b = M_tot - M_e := by linarith only [hM_split]
      have hid : M_b ^ 3 - (M_tot ^ 3 - 3 * M_tot ^ 2 * M_e) = M_e ^ 2 * (3 * M_tot - M_e) := by rw [hsub]; ring
      have h3m : 0 ≤ 3 * M_tot - M_e := by linarith only [hMb_nn, hM_split, hMe_nn]
      nlinarith only [hid, h3m, sq_nonneg M_e]
    have hdiv_M : c_curv * (M_tot ^ 2 / (12 * targetM ^ 2) - M_tot * M_e / (4 * targetM ^ 2)) ≤ sI + var_phi := by
      have h1 : M_tot * (c_curv * (M_tot ^ 2 / (12 * targetM ^ 2) - M_tot * M_e / (4 * targetM ^ 2))) ≤
          c_curv * (M_b ^ 3 / (12 * targetM ^ 2)) := by
        have hid : M_tot * (c_curv * (M_tot ^ 2 / (12 * targetM ^ 2) - M_tot * M_e / (4 * targetM ^ 2))) =
            c_curv * ((M_tot ^ 3 - 3 * M_tot ^ 2 * M_e) / (12 * targetM ^ 2)) := by
          field_simp [htm.ne']; ring
        rw [hid]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcube (by positivity)) hc_pos.le
      exact le_of_mul_le_mul_left (le_trans h1 hcomb) hM_pos
    have hy := interval_phase_young (X := M_tot) hq0_pos hc_pos hc_ub hphi_pos heta0 hMe_nn hMe_le
    have hmain : (1 - eta_v) * c_curv * (M_tot ^ 2 / (12 * targetM ^ 2)) ≤ sI + w_phi := by
      have hlin : (1 - eta_v) * c_curv * (M_tot ^ 2 / (12 * targetM ^ 2)) =
          c_curv * (M_tot ^ 2 / (12 * targetM ^ 2) - M_tot * M_e / (4 * targetM ^ 2)) +
          (c_curv * (M_tot * M_e / (4 * targetM ^ 2)) - eta_v * c_curv * (M_tot ^ 2 / (12 * targetM ^ 2))) := by ring
      dsimp only [w_phi, c_err, gamma0] at hy ⊢; linarith only [hlin, hdiv_M, hy]
    refine le_trans ?_ hmain
    have hq_sq : q0 ^ 2 ≤ q_mass ^ 2 := sq_le_sq' (by linarith only [hq0_pos, hq0_le]) hq0_le
    have hKv_le : K_v * pI ^ 2 = (1 - eta_v) * c_curv * ((q0 * pI) ^ 2 / (12 * targetM ^ 2)) := by
      dsimp only [K_v, gamma0]; field_simp [htm.ne']; ring
    rw [hKv_le]
    have hnum : (q0 * pI) ^ 2 ≤ M_tot ^ 2 := by dsimp only [M_tot]; rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right hq_sq (sq_nonneg pI)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity))
      (mul_nonneg (by linarith only [heta1]) hc_pos.le)
  · exfalso
    have hbt := hbath2 hMb_gt.le
    have hcomb : c_curv * (M_b * R_test ^ 2 - (4 / 3 : ℝ) * targetM * R_test ^ 3) ≤ M_tot * (sI + var_phi) :=
      le_trans (mul_le_mul_of_nonneg_left hbt hc_pos.le) hcurv_comb
    set X0 := 2 * targetM * R_test
    have hM_ge : X0 ≤ M_tot := by linarith only [hMb_gt, hMe_nn, hM_split]
    have hdiv_M : c_curv * (X0 ^ 2 / (12 * targetM ^ 2) - X0 * M_e / (4 * targetM ^ 2)) ≤ sI + var_phi := by
      have h1 : M_tot * (X0 ^ 2 / (12 * targetM ^ 2) - X0 * M_e / (4 * targetM ^ 2)) ≤
          M_b * R_test ^ 2 - (4 / 3 : ℝ) * targetM * R_test ^ 3 := by
        have heq1 : X0 ^ 2 / (12 * targetM ^ 2) = R_test ^ 2 / 3 := by dsimp only [X0]; field_simp [htm.ne']; ring
        have heq2 : X0 * M_e / (4 * targetM ^ 2) = M_e * R_test / (2 * targetM) := by dsimp only [X0]; field_simp [htm.ne']; ring
        rw [heq1, heq2, show M_b = M_tot - M_e by linarith only [hM_split]]
        have hstep1 : (4 / 3 : ℝ) * targetM * R_test ^ 3 ≤ (2 / 3 : ℝ) * M_tot * R_test ^ 2 := by
          have hge2 : 2 * targetM * R_test ≤ M_tot := hM_ge
          nlinarith only [hge2, sq_pos_of_pos hR_test]
        have hstep2 : M_e * R_test ^ 2 ≤ M_tot * (M_e * R_test / (2 * targetM)) := by
          rw [show M_tot * (M_e * R_test / (2 * targetM)) = (M_tot / (2 * targetM)) * (M_e * R_test) by ring]
          have hr_le : R_test ≤ M_tot / (2 * targetM) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hM_ge])
          nlinarith only [hr_le, mul_nonneg hMe_nn hR_test.le]
        linarith only [hstep1, hstep2]
      have h2 : M_tot * (c_curv * (X0 ^ 2 / (12 * targetM ^ 2) - X0 * M_e / (4 * targetM ^ 2))) ≤
          c_curv * (M_b * R_test ^ 2 - (4 / 3 : ℝ) * targetM * R_test ^ 3) := by
        rw [← mul_assoc, mul_comm M_tot c_curv, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hc_pos.le
      exact le_of_mul_le_mul_left (le_trans h2 hcomb) hM_pos
    have hy := interval_phase_young (X := X0) hq0_pos hc_pos hc_ub hphi_pos heta0 hMe_nn hMe_le
    have hmain : (1 - eta_v) * c_curv * (X0 ^ 2 / (12 * targetM ^ 2)) ≤ sI + w_phi := by
      have hlin : (1 - eta_v) * c_curv * (X0 ^ 2 / (12 * targetM ^ 2)) =
          c_curv * (X0 ^ 2 / (12 * targetM ^ 2) - X0 * M_e / (4 * targetM ^ 2)) +
          (c_curv * (X0 * M_e / (4 * targetM ^ 2)) - eta_v * c_curv * (X0 ^ 2 / (12 * targetM ^ 2))) := by ring
      dsimp only [w_phi, c_err, gamma0] at hy ⊢; linarith only [hlin, hdiv_M, hy]
    have hptm_sq : K_v * p_tilde_max ^ 2 ≤ (1 - eta_v) * c_curv * (X0 ^ 2 / (12 * targetM ^ 2)) := by
      have hqp : q0 * p_tilde_max ≤ X0 := by
        have h1 := mul_le_mul_of_nonneg_left hptm_le hq0_pos.le
        rw [mul_div_cancel₀ _ hq0_pos.ne'] at h1
        have h2 : R_test * (2 * targetM) = X0 := by dsimp only [X0]; ring
        linarith only [h1, h2]
      have hqp_nn : 0 ≤ q0 * p_tilde_max := mul_nonneg hq0_pos.le hp_tm_nn
      have hqp_sq : (q0 * p_tilde_max) ^ 2 ≤ X0 ^ 2 :=
        sq_le_sq' (by linarith only [hqp_nn, hqp]) hqp
      have hKv_eq : K_v * p_tilde_max ^ 2 = (1 - eta_v) * c_curv * ((q0 * p_tilde_max) ^ 2 / (12 * targetM ^ 2)) := by
        dsimp only [K_v, gamma0]; field_simp [htm.ne']; ring
      rw [hKv_eq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqp_sq (by positivity))
        (mul_nonneg (by linarith only [heta1]) hc_pos.le)
    have hbig : b < K_v * p_tilde_max ^ 2 - w_phi := hptm_big
    linarith only [hmain, hptm_sq, hbig, hsI_lt]

theorem interval_phase_bathtub_bound (P : DoubledDensity) {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_sub : I ⊆ period2Dom) {r q0 V0 R_test c_curv phi_var eta_v p_tilde_max b : ℝ}
    (hr : 0 < r) (hrL : r < periodL0 / 2)
    (hq0_pos : 0 < q0) (hq0_le : q0 ≤ ∫ v in Set.Icc (-r) r, P.F2 v)
    (hV0_le : ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2 ≤ V0)
    (hR_test : 0 < R_test) (hR_pi : freqX0 * R_test ≤ Real.pi / 2)
    (hc_pos : 0 < c_curv) (hc_le : c_curv ≤ (1 - Real.cos (freqX0 * R_test)) / R_test ^ 2)
    (hc_ub : c_curv ≤ freqX0 ^ 2 / 2)
    (hphi_pos : 0 < phi_var) (heta0 : 0 < eta_v) (heta1 : eta_v < 1)
    (hp_tm_nn : 0 ≤ p_tilde_max) (hptm_le : p_tilde_max ≤ R_test * (2 * targetM) / q0)
    (_hb_pos : 0 < b)
    {H_dom : Set ℝ} (hH_meas : MeasurableSet H_dom)
    (hH_half : H_dom ⊆ Set.Ioc 0 periodL0 ∨ H_dom ⊆ Set.Ioc (-periodL0) 0)
    (hH_supp : ∀ x ∈ I, ∀ v ∈ Set.Icc (-r) r, x - v ∈ H_dom)
    (hH_phi : ∀ t ∈ H_dom, phi_var ≤ 1 - Real.cos (freqX0 * t))
    {a_H b_H : ℝ} (hab_le : a_H ≤ b_H) (hH_Icc : H_dom ⊆ Set.Icc a_H b_H)
    (hdiam : b_H - a_H ≤ periodL0 - R_test) (hdiam_pi : freqX0 * (b_H - a_H) < Real.pi)
    (hp_I_pos : 0 < ∫ x in I, P.F2 x) :
    let pI := ∫ x in I, P.F2 x
    let CI := ∫ x in I, P.F2 x * Real.cos (freqX0 * x)
    let SI := ∫ x in I, P.F2 x * Real.sin (freqX0 * x)
    let sI := 1 - Real.sqrt (CI ^ 2 + SI ^ 2) / pI
    let var_phi := (freqX0 ^ 2 / 2) * (V0 / q0)
    let gamma0 := (q0 / (2 * targetM)) ^ 2 / 3
    let c_err := (freqX0 ^ 2 / 2) * q0 * (deltaHi / 2) / (4 * targetM ^ 2 * phi_var)
    let K_v := (1 - eta_v) * c_curv * gamma0
    let w_phi := var_phi + c_err ^ 2 / (4 * eta_v * c_curv * gamma0)
    (b < K_v * p_tilde_max ^ 2 - w_phi) →
    sI < b →
    K_v * pI ^ 2 ≤ sI + w_phi := by
  intro pI CI SI sI var_phi gamma0 c_err K_v w_phi hptm_big hsI_lt
  have hI_int : IntegrableOn P.F2 I := P.F2_int.mono_set hI_sub
  have hsub_r : Set.Icc (-r) r ⊆ period2Dom := fun v hv =>
    ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩
  have hF2_r : IntegrableOn P.F2 (Set.Icc (-r) r) := P.F2_int.mono_set hsub_r
  set q_mass := ∫ v in Set.Icc (-r) r, P.F2 v
  have hqm_pos : 0 < q_mass := lt_of_lt_of_le hq0_pos hq0_le
  set M_tot := q_mass * pI
  have hM_pos : 0 < M_tot := mul_pos hqm_pos hp_I_pos
  have hI_Icc : I ⊆ Set.Icc a_H b_H := fun x hx =>
    hH_Icc (by simpa using hH_supp x hx 0 ⟨by linarith, by linarith⟩)
  obtain ⟨t0, ht0_mem, hC0_eq, hS0_eq⟩ := interval_phase_t0_ex P hI_meas hI_sub hab_le hI_Icc hdiam_pi
  let fI : ℝ → ℝ := Set.indicator I P.F2
  have hfI_meas : Measurable fI := P.F2_meas.indicator hI_meas
  have hfI_nn : ∀ x, 0 ≤ fI x := fun x => Set.indicator_nonneg (fun y _ => P.F2_nn y) x
  have hfI_int : Integrable fI := hI_int.integrable_indicator hI_meas
  have hprod_int : Integrable (fun p : ℝ × ℝ => P.F2 p.1 * fI (p.2 + p.1))
      ((volume.restrict (Set.Icc (-r) r)).prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ => P.F2 p.1 * fI (p.2 + p.1)) :=
      (P.F2_meas.comp measurable_fst).mul (hfI_meas.comp (measurable_snd.add measurable_fst))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun v => (Integrable.comp_add_right hfI_int v).const_mul (P.F2 v), ?_⟩
    have hnorm : (fun v => ∫ t, ‖P.F2 v * fI (t + v)‖) = fun v => P.F2 v * pI := by
      ext v
      have h1 : (fun t => ‖P.F2 v * fI (t + v)‖) = fun t => P.F2 v * fI (t + v) := by
        ext t; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (hfI_nn _)]
      rw [h1, integral_const_mul, MeasureTheory.integral_add_right_eq_self fI v, integral_indicator hI_meas]
    rw [hnorm]; exact hF2_r.mul_const pI
  let g : ℝ → ℝ := fun t => ∫ v in Set.Icc (-r) r, P.F2 v * fI (t + v)
  have hg_meas : Measurable g :=
    (show Measurable (Function.uncurry fun t v => P.F2 v * fI (t + v)) from
      (P.F2_meas.comp measurable_snd).mul (hfI_meas.comp (measurable_fst.add measurable_snd))).stronglyMeasurable.integral_prod_right.measurable
  have hg_nn : ∀ t, 0 ≤ g t := fun t => integral_nonneg fun v => mul_nonneg (P.F2_nn v) (hfI_nn _)
  have hg_int : Integrable g := hprod_int.integral_prod_right
  have hg_supp : ∀ t, t ∉ H_dom → g t = 0 := fun t ht => by
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
    have hnot : t + v ∉ I := fun hmem => ht (by simpa [add_sub_cancel_right] using hH_supp (t + v) hmem v hv)
    simp [fI, hnot]
  have hg_mass : ∫ t in H_dom, g t = M_tot := by
    have h1 : ∫ t in H_dom, g t = ∫ t, g t := by
      rw [← integral_indicator hH_meas]; congr 1; ext t
      by_cases ht : t ∈ H_dom <;> simp [ht, hg_supp]
    rw [h1]; dsimp only [g]
    rw [← integral_integral_swap hprod_int]
    have hinner : ∀ v, ∫ t, P.F2 v * fI (t + v) = P.F2 v * pI := fun v => by
      rw [integral_const_mul, MeasureTheory.integral_add_right_eq_self fI v, integral_indicator hI_meas]
    simp_rw [hinner]
    rw [integral_mul_const]
  have hH_sub_dom : H_dom ⊆ period2Dom := by
    rcases hH_half with h | h
    · exact fun t ht => ⟨by linarith [(h ht).1, periodL0_pos], (h ht).2⟩
    · exact fun t ht => ⟨(h ht).1, by linarith [(h ht).2, periodL0_pos]⟩
  have hg_le_G2 : ∀ᵐ t ∂(volume.restrict H_dom), g t ≤ targetM + P.H2 t :=
    interval_phase_g_le_H2 P hI_meas hI_sub hH_meas hH_sub_dom hsub_r hH_supp hprod_int hg_meas hg_int
  let g_b : ℝ → ℝ := fun t => min (g t) targetM
  let g_e : ℝ → ℝ := fun t => max 0 (g t - targetM)
  have hgb_meas : Measurable g_b := hg_meas.min measurable_const
  have hgb_nn : ∀ t, 0 ≤ g_b t := fun t => le_min (hg_nn t) targetM_pos.le
  have hgb_le : ∀ t, g_b t ≤ targetM := fun t => min_le_right _ _
  have hgb_int : IntegrableOn g_b H_dom :=
    hg_int.integrableOn.mono' hgb_meas.aestronglyMeasurable
      (ae_of_all _ fun t => by simp only [Real.norm_eq_abs, abs_of_nonneg (hgb_nn t)]; exact min_le_left _ _)
  have hge_meas : Measurable g_e := measurable_const.max (hg_meas.sub measurable_const)
  have hge_nn : ∀ t, 0 ≤ g_e t := fun t => le_max_left 0 _
  have hge_int : IntegrableOn g_e H_dom :=
    hg_int.integrableOn.mono' hge_meas.aestronglyMeasurable
      (ae_of_all _ fun t => by
        simp only [Real.norm_eq_abs, abs_of_nonneg (hge_nn t)]
        exact max_le (hg_nn t) (by linarith [targetM_pos]))
  have hsplit_g : ∀ t, g t = g_b t + g_e t := fun t => by
    dsimp only [g_b, g_e]; rcases le_total (g t) targetM with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  set M_b := ∫ t in H_dom, g_b t
  set M_e := ∫ t in H_dom, g_e t
  have hM_split : M_tot = M_b + M_e := by
    rw [← hg_mass, ← integral_add hgb_int hge_int]; congr 1; ext t; exact hsplit_g t
  have hMb_nn : 0 ≤ M_b := integral_nonneg fun t => hgb_nn t
  have hMe_nn : 0 ≤ M_e := integral_nonneg fun t => hge_nn t
  have hMe_le : M_e ≤ (deltaHi / 2) / phi_var :=
    interval_phase_Me_le P hH_meas hH_half hH_sub_dom hH_phi hphi_pos hg_le_G2 hge_int
  have hcos_conv : ∫ t in H_dom, g t * (1 - Real.cos (freqX0 * (t - t0))) ≤ M_tot * (sI + var_phi) :=
    interval_phase_cos_conv P hI_meas hI_sub hH_meas hsub_r hq0_pos hq0_le hV0_le hp_I_pos
      hC0_eq hS0_eq hprod_int hg_meas hg_nn hg_int hg_supp hg_mass
  have hcurv_lo : c_curv * (∫ t in H_dom, g_b t * min ((t - t0) ^ 2) (R_test ^ 2)) ≤
      ∫ t in H_dom, g t * (1 - Real.cos (freqX0 * (t - t0))) := by
    have hK_m : Measurable (fun t => min ((t - t0) ^ 2) (R_test ^ 2)) :=
      ((measurable_id.sub measurable_const).pow_const 2).min measurable_const
    have hgbK_int : IntegrableOn (fun t => g_b t * min ((t - t0) ^ 2) (R_test ^ 2)) H_dom :=
      (hgb_int.const_mul (R_test ^ 2)).mono' (hgb_meas.mul hK_m).aestronglyMeasurable <|
        ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgb_nn t), abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
          have h1 := mul_le_mul_of_nonneg_left (min_le_right ((t - t0) ^ 2) (R_test ^ 2)) (hgb_nn t)
          linarith only [h1]
    have hg1mc_int : IntegrableOn (fun t => g t * (1 - Real.cos (freqX0 * (t - t0)))) H_dom :=
      (hg_int.integrableOn.const_mul 2).mono'
        (hg_meas.mul (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable)).aestronglyMeasurable <|
        ae_of_all _ fun t => by
          have h1 : 0 ≤ 1 - Real.cos (freqX0 * (t - t0)) := by linarith only [Real.cos_le_one (freqX0 * (t - t0))]
          have h2 : 1 - Real.cos (freqX0 * (t - t0)) ≤ 2 := by linarith only [Real.neg_one_le_cos (freqX0 * (t - t0))]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn t), abs_of_nonneg h1]
          have h3 := mul_le_mul_of_nonneg_left h2 (hg_nn t)
          linarith only [h3]
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hgbK_int.const_mul c_curv) hg1mc_int hH_meas fun t ht => ?_
    have hdist : |t - t0| ≤ periodL0 - R_test := by
      have h1 := hH_Icc ht
      exact le_trans (abs_le.mpr ⟨by linarith only [h1.1, ht0_mem.2], by linarith only [h1.2, ht0_mem.1]⟩) hdiam
    have hcurv := one_sub_cos_ge_curv_min hR_test hR_pi hc_pos.le hc_le hdist
    have hgb_le_g : g_b t ≤ g t := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_left hcurv (hgb_nn t)
    have h2 := mul_le_mul_of_nonneg_right hgb_le_g (show 0 ≤ 1 - Real.cos (freqX0 * (t - t0)) by linarith only [Real.cos_le_one (freqX0 * (t - t0))])
    linarith only [h1, h2]
  have hbath := bathtub_truncated_sq hH_meas targetM_pos hR_test hgb_meas hgb_nn hgb_le hgb_int (t0 := t0)
  exact interval_phase_finish hq0_pos hq0_le hp_I_pos hR_test hc_pos hc_ub hphi_pos heta0 heta1
    hp_tm_nn hptm_le hM_split hMb_nn hMe_nn hMe_le (le_trans hcurv_lo hcos_conv) hbath.1 hbath.2
    hptm_big hsI_lt


private noncomputable def dualGuardPhi (t : ℝ) : ℝ :=
  if 1 < |wrap2 t| then 1 - Real.cos (freqX0 * t) else 0

private lemma dualGuardPhi_meas : Measurable dualGuardPhi :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp wrap2_meas))
    (measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)
    measurable_const

private lemma dualGuardPhi_per : Function.Periodic dualGuardPhi period2L0 := fun t => by
  unfold dualGuardPhi; rw [wrap2_periodic t]
  have hx : freqX0 * (t + period2L0) = freqX0 * t + 4 * Real.pi := by
    unfold period2L0 periodL0; field_simp [freqX0_pos.ne']; ring
  rw [hx, show freqX0 * t + 4 * Real.pi = (freqX0 * t + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]

private lemma dualGuardPhi_nn (t : ℝ) : 0 ≤ dualGuardPhi t := by
  unfold dualGuardPhi; split_ifs
  · linarith [Real.cos_le_one (freqX0 * t)]
  · exact le_rfl

private lemma dualGuardPhi_le2 (t : ℝ) : dualGuardPhi t ≤ 2 := by
  unfold dualGuardPhi; split_ifs
  · linarith [Real.neg_one_le_cos (freqX0 * t)]
  · norm_num

private lemma dualGuard_phiGap_eq (P : DoubledDensity) :
    P.phiGap = ∫ x in period2Dom, P.F2 x * (∫ y in period2Dom, P.F2 y * dualGuardPhi (y - x)) := by
  have hΦ_bd : ∃ C : ℝ, ∀ t, |dualGuardPhi t| ≤ C :=
    ⟨2, fun t => by rw [abs_of_nonneg (dualGuardPhi_nn t)]; exact dualGuardPhi_le2 t⟩
  rw [← P.bilinear_corr2 dualGuardPhi dualGuardPhi_meas dualGuardPhi_per hΦ_bd]
  unfold DoubledDensity.phiGap
  have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun t ht =>
    ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
  have hG2Φ : IntegrableOn (fun t => P.G2 t * dualGuardPhi t) period2Dom :=
    (P.G2_int.const_mul 2).mono' (P.G2_meas.mul dualGuardPhi_meas).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.G2_nn t), abs_of_nonneg (dualGuardPhi_nn t)]
      nlinarith [P.G2_nn t, dualGuardPhi_le2 t]
  conv_rhs => rw [← Set.union_sdiff_cancel hsub]
  rw [setIntegral_union disjoint_sdiff_self_right (period2Dom_meas.diff measurableSet_Ioc)
    (hG2Φ.mono_set hsub) (hG2Φ.mono_set Set.sdiff_subset)]
  have hz : ∫ t in Set.Ioc (-1 : ℝ) 1, P.G2 t * dualGuardPhi t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      have hmem : t ∈ period2Dom := hsub ht
      have hab : |t| ≤ 1 := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
      unfold dualGuardPhi; rw [wrap2_eq_self hmem]; simp only [not_lt.mpr hab, ↓reduceIte, mul_zero]
  rw [hz, zero_add]
  refine integral_congr_ae ?_
  have hae := MeasureTheory.ae_restrict_of_ae_restrict_of_subset (s := period2Dom \ Set.Ioc (-1) 1) Set.sdiff_subset P.H2_ae_eq
  have hne_neg1 : ∀ᵐ t ∂(volume.restrict (period2Dom \ Set.Ioc (-1) 1)), t ≠ (-1 : ℝ) :=
    ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem (period2Dom_meas.diff measurableSet_Ioc), hae, hne_neg1] with t ⟨ht_dom, ht_not⟩ hg hne1
  have hgt1 : 1 < |t| := by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht_not
    rcases ht_not with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; exact lt_of_le_of_ne (by linarith) (by intro heq; exact hne1 (by linarith))
    · rw [abs_of_pos (by linarith)]; linarith
  have hw0 : win2 t = 0 := by rw [win2_eq_on_dom ht_dom]; simp only [not_le.mpr hgt1, ↓reduceIte]
  rw [hg, hw0, mul_zero, zero_add]; unfold dualGuardPhi; rw [wrap2_eq_self ht_dom]; simp only [hgt1, ↓reduceIte]

private lemma dual_guard_step1 (P : DoubledDensity) {w : List ℝ} {r h guard CD : ℝ}
    (hlen : w.length = 37) (hr : 0 < r) (hh_nn : 0 ≤ h)
    (hD_meas : Measurable (trigKernel w)) (hCD : ∀ u, |trigKernel w u| ≤ CD)
    (hguard : guard ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) +
      h * T1 P r 0) :
    guard ≤ ∫ u in periodDom, P.F1 u * max 0 (trigKernel w u + h * tauPer r u) := by
  let ψ : ℝ → ℝ := fun u => max 0 (trigKernel w u + h * tauPer r u)
  have hψ_meas : Measurable ψ := measurable_const.max (hD_meas.add (measurable_const.mul (tauPer_meas r)))
  have hψ_nn : ∀ u, 0 ≤ ψ u := fun _ => le_max_left 0 _
  have hψ_le : ∀ u, ψ u ≤ CD + h := fun u => max_le (by linarith [abs_nonneg (trigKernel w 0), hCD 0])
    (by linarith [(abs_le.mp (hCD u)).2, mul_le_of_le_one_right hh_nn (tauPer_le_one hr u)])
  have hD_int : IntegrableOn (fun u => P.F1 u * trigKernel w u) periodDom :=
    (P.F1_int.const_mul CD).mono' (P.F1_meas.mul hD_meas).aestronglyMeasurable <|
      ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u)]; nlinarith [P.F1_nn u, hCD u]
  have hτ_int : IntegrableOn (fun u => P.F1 u * (h * tauPer r u)) periodDom :=
    (P.F1_int.const_mul h).mono' (P.F1_meas.mul (measurable_const.mul (tauPer_meas r))).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg hh_nn, abs_of_nonneg (tauPer_nonneg r u)]
        nlinarith [mul_nonneg (P.F1_nn u) hh_nn, tauPer_le_one hr u]
  have hψ_int : IntegrableOn (fun u => P.F1 u * ψ u) periodDom :=
    (P.F1_int.const_mul (CD + h)).mono' (P.F1_meas.mul hψ_meas).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg (hψ_nn u)]
        nlinarith [P.F1_nn u, hψ_le u]
  have hmono : ∫ u in periodDom, P.F1 u * (trigKernel w u + h * tauPer r u) ≤ ∫ u in periodDom, P.F1 u * ψ u :=
    setIntegral_mono_on (by
      rw [show (fun u => P.F1 u * (trigKernel w u + h * tauPer r u)) =
        (fun u => P.F1 u * trigKernel w u + P.F1 u * (h * tauPer r u)) by ext u; ring]
      exact hD_int.add hτ_int) hψ_int periodDom_meas fun u _ =>
        mul_le_mul_of_nonneg_left (le_max_right 0 _) (P.F1_nn u)
  refine le_trans ?_ hmono
  have hτ_int' : IntegrableOn (fun u => h * (P.F1 u * tauPer r (u - 0))) periodDom := by
    simpa [sub_zero, mul_left_comm, mul_assoc] using hτ_int
  rw [show (fun u => P.F1 u * (trigKernel w u + h * tauPer r u)) =
    (fun u => P.F1 u * trigKernel w u + h * (P.F1 u * tauPer r (u - 0))) by ext u; simp [sub_zero]; ring,
    integral_add hD_int hτ_int', integral_const_mul]
  have hT0 : ∫ u in periodDom, P.F1 u * tauPer r (u - 0) = T1 P r 0 := rfl
  rw [hT0]
  have hterm_int : ∀ j : Nat, IntegrableOn (fun u => P.F1 u * (w.getD j 0 * Real.cos ((j : ℝ) * freqX0 * u))) periodDom := fun j =>
    (P.F1_int.const_mul |w.getD j 0|).mono'
      (P.F1_meas.mul (measurable_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable <|
      ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F1_nn u)]
        nlinarith [mul_nonneg (P.F1_nn u) (abs_nonneg (w.getD j 0)), Real.abs_cos_le_one ((j : ℝ) * freqX0 * u)]
  have hexp : ∫ u in periodDom, P.F1 u * trigKernel w u =
      w.getD 0 0 + ∑ j ∈ Finset.Icc 1 36, w.getD j 0 * ∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u) := by
    unfold trigKernel; rw [hlen]
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun j _ => hterm_int j]
    have hsp : Finset.range 37 = insert 0 (Finset.Icc 1 36) := by decide
    rw [hsp, Finset.sum_insert (by decide)]
    have h0 : ∫ u in periodDom, P.F1 u * (w.getD 0 0 * Real.cos ((0 : Nat) * freqX0 * u)) = w.getD 0 0 := by
      simp [integral_mul_const, P.F1_one]
    rw [h0]; congr 1; apply Finset.sum_congr rfl; intro j _
    rw [show (fun u => P.F1 u * (w.getD j 0 * Real.cos ((j : ℝ) * freqX0 * u))) =
      (fun u => w.getD j 0 * (P.F1 u * Real.cos ((j : ℝ) * freqX0 * u))) by ext u; ring, integral_const_mul]
  rw [hexp]
  have hsum_ge : -∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 36, w.getD j 0 * ∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj36 : j ≤ 36 := (Finset.mem_Icc.mp hj).2
    have hcap := cap_bound_at j hj1 hj36
    have hmode := P.fourier_mode_cap j hj1
    have habs_le : |∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)| ≤ (capInt j : ℝ) / (capScale : ℝ) := by
      have hsq : (∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)) ^ 2 ≤ ((capInt j : ℝ) / (capScale : ℝ)) ^ 2 :=
        le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_trans hmode hcap.2)
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_left hcap.1]; exact hsq
    have h1 : |w.getD j 0 * ∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)| ≤
        |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
    exact (abs_le.mp h1).1
  linarith

private lemma dual_guard_R12_ge (P : DoubledDensity) {ψ : ℝ → ℝ} {r z_cut B : ℝ}
    (hr : 0 < r) (hrz : r < z_cut) (hzL : z_cut < periodL0 / 2)
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ u, 0 ≤ ψ u) (hψ_le : ∀ u, ψ u ≤ B)
    (hψ_zero_out : ∀ u ∈ periodDom, (|u| ≤ r ∨ z_cut < |u|) → ψ u = 0)
    (hψ_le_Φ : ∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r,
      ψ u ≤ dualGuardPhi (u + periodL0 - v) ∧ ψ u ≤ dualGuardPhi (v - (u + periodL0)) ∧
      ψ u ≤ dualGuardPhi (u - (v + periodL0)) ∧ ψ u ≤ dualGuardPhi (v + periodL0 - u))
    (hK2_int : IntegrableOn (fun x => P.F2 x * ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - x)) period2Dom) :
    let q0 := ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v
    let q1 := ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v
    let I0 := ∫ u in periodDom, P.F2 u * ψ u
    let I1 := ∫ u in periodDom, P.F2 (u + periodL0) * ψ u
    let K2 : ℝ → ℝ := fun x => P.F2 x * ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - x)
    q0 * I1 ≤ ∫ x in {x ∈ period2Dom | |x| ≤ r}, K2 x ∧
    q1 * I0 ≤ ∫ x in {x ∈ period2Dom | r < |x| ∧ |x| ≤ z_cut}, K2 x := by
  intro q0 q1 I0 I1 K2
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun u => mul_nonneg (P.F2_nn _) (hψ_nn u)
  let R1 := {x ∈ period2Dom | |x| ≤ r}
  let R2 := {x ∈ period2Dom | r < |x| ∧ |x| ≤ z_cut}
  have hR2_m : MeasurableSet R2 := period2Dom_meas.inter ((measurableSet_lt measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const))
  have hshift_y : ∀ x : ℝ, ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - x) =
      ∫ u in periodDom, (P.F2 u * dualGuardPhi (u - x) + P.F2 (u + periodL0) * dualGuardPhi (u + periodL0 - x)) := fun x => by
    have hm : Measurable (fun y => P.F2 y * dualGuardPhi (y - x)) := P.F2_meas.mul (dualGuardPhi_meas.comp (measurable_id.sub measurable_const))
    have hp : Function.Periodic (fun y => P.F2 y * dualGuardPhi (y - x)) period2L0 := fun y => by
      dsimp only; rw [P.F2_per y, show y + period2L0 - x = (y - x) + period2L0 by ring, dualGuardPhi_per]
    have hi : IntegrableOn (fun y => P.F2 y * dualGuardPhi (y - x)) period2Dom :=
      (P.F2_int.const_mul 2).mono' hm.aestronglyMeasurable <| ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y), abs_of_nonneg (dualGuardPhi_nn _)]
        nlinarith [P.F2_nn y, dualGuardPhi_le2 (y - x)]
    exact (setIntegral_period2Dom_fold hm hp hi).2.2
  constructor
  · have hR1_eq : R1 = Set.Icc (-r) r := by
      ext x; simp only [R1, Set.mem_ofPred_eq, Set.mem_Icc, period2Dom, Set.mem_Ioc, abs_le]
      exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [periodL0_pos], by linarith [periodL0_pos]⟩, h⟩⟩
    change q0 * I1 ≤ ∫ x in R1, K2 x
    rw [hR1_eq]
    have hinner : ∀ v ∈ Set.Icc (-r) r, tauR r v * I1 ≤ ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - v) := fun v hv => by
      refine le_trans (mul_le_of_le_one_left hI1_nn (tauR_le_one hr v)) ?_
      rw [hshift_y v]
      have h0_i : IntegrableOn (fun u => P.F2 u * dualGuardPhi (u - v)) periodDom :=
        ((P.F2_int.mono_set fun u hu => ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩).const_mul 2).mono'
          (P.F2_meas.mul (dualGuardPhi_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <| ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u), abs_of_nonneg (dualGuardPhi_nn _)]
            nlinarith [P.F2_nn u, dualGuardPhi_le2 (u - v)]
      have h1_i : IntegrableOn (fun u => P.F2 (u + periodL0) * dualGuardPhi (u + periodL0 - v)) periodDom :=
        ((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.const_mul 2).mono'
          ((P.F2_meas.comp (measurable_id.add measurable_const)).mul (dualGuardPhi_meas.comp ((measurable_id.add measurable_const).sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (dualGuardPhi_nn _)]
            nlinarith [P.F2_nn (u + periodL0), dualGuardPhi_le2 (u + periodL0 - v)]
      have hψ1_i : IntegrableOn (fun u => P.F2 (u + periodL0) * ψ u) periodDom :=
        ((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.const_mul B).mono'
          ((P.F2_meas.comp (measurable_id.add measurable_const)).mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn (u + periodL0), hψ_le u]
      refine setIntegral_mono_on hψ1_i (h0_i.add h1_i) periodDom_meas fun u hu => ?_
      have h0nn : 0 ≤ P.F2 u * dualGuardPhi (u - v) := mul_nonneg (P.F2_nn u) (dualGuardPhi_nn _)
      by_cases hmid : r < |u| ∧ |u| ≤ z_cut
      · have hle := (hψ_le_Φ u hu hmid.1 hmid.2 v hv).1
        nlinarith [P.F2_nn (u + periodL0)]
      · have hor : |u| ≤ r ∨ z_cut < |u| := by
          by_cases h1 : |u| ≤ r; · exact Or.inl h1
          · exact Or.inr (lt_of_not_ge fun h2 => hmid ⟨lt_of_not_ge h1, h2⟩)
        rw [hψ_zero_out u hu hor, mul_zero]
        exact add_nonneg h0nn (mul_nonneg (P.F2_nn _) (dualGuardPhi_nn _))
    have hq0_int : IntegrableOn (fun v => P.F2 v * tauR r v * I1) (Set.Icc (-r) r) :=
      ((P.F2_int.mono_set fun v hv => ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩).mono'
        (P.F2_meas.mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tauR_nonneg r v)]
          nlinarith [P.F2_nn v, tauR_le_one hr v]).mul_const I1
    rw [show q0 * I1 = ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v * I1 by rw [integral_mul_const]]
    refine setIntegral_mono_on hq0_int (hK2_int.mono_set fun v hv => ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩)
      measurableSet_Icc fun v hv => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hinner v hv) (P.F2_nn v)
  · change q1 * I0 ≤ ∫ x in R2, K2 x
    have hinner : ∀ u ∈ R2, ψ u * q1 ≤ ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - u) := fun u hu => by
      have hu_dom : u ∈ periodDom := ⟨by linarith [(abs_le.mp hu.2.2).1], by linarith [(abs_le.mp hu.2.2).2]⟩
      rw [hshift_y u]
      have h0_i : IntegrableOn (fun v => P.F2 v * dualGuardPhi (v - u)) periodDom :=
        ((P.F2_int.mono_set fun v hv => ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩).const_mul 2).mono'
          (P.F2_meas.mul (dualGuardPhi_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <| ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (dualGuardPhi_nn _)]
            nlinarith [P.F2_nn v, dualGuardPhi_le2 (v - u)]
      have h1_i : IntegrableOn (fun v => P.F2 (v + periodL0) * dualGuardPhi (v + periodL0 - u)) periodDom :=
        ((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.const_mul 2).mono'
          ((P.F2_meas.comp (measurable_id.add measurable_const)).mul (dualGuardPhi_meas.comp ((measurable_id.add measurable_const).sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (dualGuardPhi_nn _)]
            nlinarith [P.F2_nn (v + periodL0), dualGuardPhi_le2 (v + periodL0 - u)]
      have hsub_r : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
      refine le_trans ?_ (setIntegral_mono_set (h0_i.add h1_i)
        (ae_of_all _ fun v => add_nonneg (mul_nonneg (P.F2_nn v) (dualGuardPhi_nn _)) (mul_nonneg (P.F2_nn _) (dualGuardPhi_nn _))) (subset_ae_le hsub_r))
      rw [show ψ u * q1 = ∫ v in Set.Icc (-r) r, ψ u * (P.F2 (v + periodL0) * tauR r v) by rw [integral_const_mul]]
      have hq1_i : IntegrableOn (fun v => ψ u * (P.F2 (v + periodL0) * tauR r v)) (Set.Icc (-r) r) :=
        (((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.mono_set hsub_r).mono'
          ((P.F2_meas.comp (measurable_id.add measurable_const)).mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
            dsimp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, id_eq]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (tauR_nonneg r v)]
            nlinarith [P.F2_nn (v + periodL0), tauR_le_one hr v]).const_mul (ψ u)
      refine setIntegral_mono_on hq1_i ((h0_i.add h1_i).mono_set hsub_r) measurableSet_Icc fun v hv => ?_
      have hle := (hψ_le_Φ u hu_dom hu.2.1 hu.2.2 v hv).2.2.2
      have hτ := tauR_le_one hr v
      have h1 : ψ u * tauR r v ≤ dualGuardPhi (v + periodL0 - u) := le_trans (mul_le_of_le_one_right (hψ_nn u) hτ) hle
      have h2 := mul_le_mul_of_nonneg_left h1 (P.F2_nn (v + periodL0))
      have h3 := mul_nonneg (P.F2_nn v) (dualGuardPhi_nn (v - u))
      linarith only [h2, h3]
    have hI0_eq : I0 = ∫ u in R2, P.F2 u * ψ u := by
      have hR2_sub : R2 ⊆ periodDom := fun u hu => ⟨by linarith [(abs_le.mp hu.2.2).1], by linarith [(abs_le.mp hu.2.2).2]⟩
      have h0_i : IntegrableOn (fun u => P.F2 u * ψ u) periodDom :=
        ((P.F2_int.mono_set fun u hu => ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩).const_mul B).mono'
          (P.F2_meas.mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn u, hψ_le u]
      dsimp only [I0]
      conv_lhs => rw [← Set.union_sdiff_cancel hR2_sub]
      rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff hR2_m) (h0_i.mono_set hR2_sub) (h0_i.mono_set Set.sdiff_subset)]
      have hz : ∫ u in periodDom \ R2, P.F2 u * ψ u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u ⟨hu, hnot⟩ => by
          have hor : |u| ≤ r ∨ z_cut < |u| := by
            by_cases h1 : |u| ≤ r
            · exact Or.inl h1
            · exact Or.inr (lt_of_not_ge fun h2 => hnot ⟨⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩, lt_of_not_ge h1, h2⟩)
          rw [hψ_zero_out u hu hor, mul_zero]
      rw [hz, add_zero]
    rw [hI0_eq, mul_comm, ← integral_mul_const]
    have h0_i : IntegrableOn (fun u => P.F2 u * ψ u * q1) R2 :=
      (((P.F2_int.mono_set (show R2 ⊆ period2Dom from fun _ hu => hu.1)).const_mul B).mono'
        (P.F2_meas.mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn u, hψ_le u]).mul_const q1
    refine setIntegral_mono_on h0_i (hK2_int.mono_set fun u hu => hu.1) hR2_m fun u hu => ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hinner u hu) (P.F2_nn u)

private lemma dual_guard_R34_ge (P : DoubledDensity) {ψ : ℝ → ℝ} {r z_cut B : ℝ}
    (hr : 0 < r) (hrz : r < z_cut) (hzL : z_cut < periodL0 / 2)
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ u, 0 ≤ ψ u) (hψ_le : ∀ u, ψ u ≤ B)
    (hψ_zero_out : ∀ u ∈ periodDom, (|u| ≤ r ∨ z_cut < |u|) → ψ u = 0)
    (hψ_le_Φ : ∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r,
      ψ u ≤ dualGuardPhi (u + periodL0 - v) ∧ ψ u ≤ dualGuardPhi (v - (u + periodL0)) ∧
      ψ u ≤ dualGuardPhi (u - (v + periodL0)) ∧ ψ u ≤ dualGuardPhi (v + periodL0 - u))
    (hK2_int : IntegrableOn (fun x => P.F2 x * ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - x)) period2Dom) :
    let q0 := ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v
    let q1 := ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v
    let I0 := ∫ u in periodDom, P.F2 u * ψ u
    let I1 := ∫ u in periodDom, P.F2 (u + periodL0) * ψ u
    let K2 : ℝ → ℝ := fun x => P.F2 x * ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - x)
    q0 * I1 ≤ ∫ x in {x ∈ period2Dom | periodL0 - z_cut ≤ |x| ∧ |x| < periodL0 - r}, K2 x ∧
    q1 * I0 ≤ ∫ x in {x ∈ period2Dom | periodL0 - r ≤ |x|}, K2 x := by
  intro q0 q1 I0 I1 K2
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun u => mul_nonneg (P.F2_nn u) (hψ_nn u)
  let R3 := {x ∈ period2Dom | periodL0 - z_cut ≤ |x| ∧ |x| < periodL0 - r}
  let R4 := {x ∈ period2Dom | periodL0 - r ≤ |x|}
  have hR3_m : MeasurableSet R3 := period2Dom_meas.inter ((measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_lt continuous_abs.measurable measurable_const))
  have hR4_m : MeasurableSet R4 := period2Dom_meas.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hK2_nn : ∀ x, 0 ≤ K2 x := fun x => mul_nonneg (P.F2_nn x) (integral_nonneg fun y => mul_nonneg (P.F2_nn y) (dualGuardPhi_nn _))
  have hK2_m_global : Measurable K2 := P.F2_meas.mul (by
    have hm : Measurable (Function.uncurry fun x y : ℝ => P.F2 y * dualGuardPhi (y - x)) :=
      (P.F2_meas.comp measurable_snd).mul (dualGuardPhi_meas.comp (measurable_snd.sub measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right.measurable)
  have hK2_per_global : Function.Periodic K2 period2L0 := fun x => by
    dsimp only [K2]; rw [P.F2_per x]; congr 1
    refine setIntegral_congr_fun period2Dom_meas fun y _ => ?_
    rw [show y - (x + period2L0) = (y - x) + ((-1 : ℤ) : ℝ) * period2L0 by push_cast; ring]
    have hp := dualGuardPhi_per.zsmul (-1) (y - x); simp only [zsmul_eq_mul] at hp; rw [hp]
  constructor
  · change q0 * I1 ≤ ∫ x in R3, K2 x
    have hK2_fold : ∫ x in R3, K2 x = ∫ u in {u ∈ periodDom | r < |u| ∧ |u| ≤ z_cut}, K2 (u + periodL0) := by
      classical
      let R2' := {u ∈ periodDom | r < |u| ∧ |u| ≤ z_cut}
      let f3 : ℝ → ℝ := fun x => if wrap2 x ∈ R3 then K2 x else 0
      have hf3_m : Measurable f3 := Measurable.ite (wrap2_meas hR3_m) hK2_m_global measurable_const
      have hf3_per : Function.Periodic f3 period2L0 := fun x => by dsimp only [f3]; rw [wrap2_periodic x, hK2_per_global x]
      have hf3_int : IntegrableOn f3 period2Dom :=
        hK2_int.mono' hf3_m.aestronglyMeasurable <| ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]; dsimp only [f3]; split_ifs
          · rw [abs_of_nonneg (hK2_nn x)]
          · rw [abs_zero]; exact hK2_nn x
      have hL : ∫ x in R3, K2 x = ∫ x in period2Dom, f3 x := by
        rw [show ∫ x in R3, K2 x = ∫ x in period2Dom, R3.indicator K2 x by
          rw [setIntegral_indicator hR3_m, Set.inter_eq_right.mpr (show R3 ⊆ period2Dom from fun _ h => h.1)]]
        refine setIntegral_congr_fun period2Dom_meas fun x hx => ?_
        dsimp only [f3]; rw [wrap2_eq_self hx]; by_cases h : x ∈ R3 <;> simp [h]
      rw [hL, (setIntegral_period2Dom_fold hf3_m hf3_per hf3_int).2.2]
      have hR2'_m : MeasurableSet R2' := periodDom_meas.inter ((measurableSet_lt measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const))
      have hR2'_sub : R2' ⊆ periodDom := fun _ h => h.1
      have hfold_int : IntegrableOn (fun u => f3 u + f3 (u + periodL0)) periodDom :=
        (hf3_int.mono_set fun u hu => ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩).add
          (setIntegral_period2Dom_fold hf3_m hf3_per hf3_int).2.1
      conv_lhs => rw [← Set.union_sdiff_cancel hR2'_sub]
      rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff hR2'_m) (hfold_int.mono_set hR2'_sub) (hfold_int.mono_set Set.sdiff_subset)]
      have hmem_iff : ∀ u ∈ periodDom, wrap2 u ∉ R3 ∧ (wrap2 (u + periodL0) ∈ R3 ↔ u ∈ R2') := fun u hu => by
        have hu_abs : |u| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        have hu2 : u ∈ period2Dom := ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩
        have hnot1 : wrap2 u ∉ R3 := fun h => by rw [wrap2_eq_self hu2] at h; linarith [h.2.1]
        refine ⟨hnot1, ?_⟩
        have hab_shift : |wrap2 (u + periodL0)| = periodL0 - |u| := by
          rcases le_or_gt u 0 with hle | hgt
          · have hm : u + periodL0 ∈ period2Dom := ⟨by linarith [hu.1], by linarith⟩
            rw [wrap2_eq_self hm, abs_of_pos (by linarith [hu.1]), abs_of_nonpos hle]; ring
          · have hm : u - periodL0 ∈ period2Dom := ⟨by linarith, by linarith [hu.2]⟩
            have hw : wrap2 (u + periodL0) = u - periodL0 := by
              rw [show u + periodL0 = (u - periodL0) + ((1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring,
                wrap2_add_int, wrap2_eq_self hm]
            rw [hw, abs_of_neg (by linarith [hu.2]), abs_of_pos hgt]; ring
        constructor
        · intro h; exact ⟨hu, by linarith [h.2.2, hab_shift], by linarith [h.2.1, hab_shift]⟩
        · intro h; exact ⟨wrap2_mem _, by linarith [h.2.2, hab_shift], by linarith [h.2.1, hab_shift]⟩
      have hz : ∫ u in periodDom \ R2', (f3 u + f3 (u + periodL0)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u ⟨hu, hnot⟩ => by
          have hm := hmem_iff u hu
          dsimp only [f3]; simp only [hm.1, show wrap2 (u + periodL0) ∉ R3 from fun h => hnot (hm.2.mp h), ↓reduceIte, add_zero]
      rw [hz, add_zero]
      refine setIntegral_congr_fun hR2'_m fun u hu => ?_
      have hm := hmem_iff u hu.1
      dsimp only [f3]; simp only [hm.1, hm.2.mpr hu, ↓reduceIte, zero_add]
    rw [hK2_fold]
    let R2' := {u ∈ periodDom | r < |u| ∧ |u| ≤ z_cut}
    have hR2'_m : MeasurableSet R2' := periodDom_meas.inter ((measurableSet_lt measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const))
    have hR2'_sub : R2' ⊆ periodDom := fun _ h => h.1
    have hinner : ∀ u ∈ R2', ψ u * q0 ≤ ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - (u + periodL0)) := fun u hu => by
      have hsub_r : Set.Icc (-r) r ⊆ period2Dom := fun v hv => ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩
      have hFΦ : IntegrableOn (fun y => P.F2 y * dualGuardPhi (y - (u + periodL0))) period2Dom :=
        (P.F2_int.const_mul 2).mono' (P.F2_meas.mul (dualGuardPhi_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y), abs_of_nonneg (dualGuardPhi_nn _)]
            nlinarith [P.F2_nn y, dualGuardPhi_le2 (y - (u + periodL0))]
      refine le_trans ?_ (setIntegral_mono_set hFΦ (ae_of_all _ fun y => mul_nonneg (P.F2_nn y) (dualGuardPhi_nn _)) (subset_ae_le hsub_r))
      rw [show ψ u * q0 = ∫ v in Set.Icc (-r) r, ψ u * (P.F2 v * tauR r v) by rw [integral_const_mul]]
      have hq0_i : IntegrableOn (fun v => ψ u * (P.F2 v * tauR r v)) (Set.Icc (-r) r) :=
        ((P.F2_int.mono_set hsub_r).mono' (P.F2_meas.mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tauR_nonneg r v)]
          nlinarith [P.F2_nn v, tauR_le_one hr v]).const_mul (ψ u)
      refine setIntegral_mono_on hq0_i (hFΦ.mono_set hsub_r) measurableSet_Icc fun v hv => ?_
      have hle := (hψ_le_Φ u hu.1 hu.2.1 hu.2.2 v hv).2.1
      have hτ := tauR_le_one hr v
      have h1 : ψ u * tauR r v ≤ dualGuardPhi (v - (u + periodL0)) := le_trans (mul_le_of_le_one_right (hψ_nn u) hτ) hle
      have h2 := mul_le_mul_of_nonneg_left h1 (P.F2_nn v)
      linarith only [h2]
    have hI1_eq : I1 = ∫ u in R2', P.F2 (u + periodL0) * ψ u := by
      have h1_i : IntegrableOn (fun u => P.F2 (u + periodL0) * ψ u) periodDom :=
        ((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.const_mul B).mono'
          ((P.F2_meas.comp (measurable_id.add measurable_const)).mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn (u + periodL0), hψ_le u]
      dsimp only [I1]
      conv_lhs => rw [← Set.union_sdiff_cancel hR2'_sub]
      rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff hR2'_m) (h1_i.mono_set hR2'_sub) (h1_i.mono_set Set.sdiff_subset)]
      have hz : ∫ u in periodDom \ R2', P.F2 (u + periodL0) * ψ u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u ⟨hu, hnot⟩ => by
          have hor : |u| ≤ r ∨ z_cut < |u| := by
            by_cases h1 : |u| ≤ r
            · exact Or.inl h1
            · exact Or.inr (lt_of_not_ge fun h2 => hnot ⟨hu, lt_of_not_ge h1, h2⟩)
          rw [hψ_zero_out u hu hor, mul_zero]
      rw [hz, add_zero]
    rw [hI1_eq, mul_comm, ← integral_mul_const]
    have h1_i : IntegrableOn (fun u => P.F2 (u + periodL0) * ψ u * q0) R2' :=
      (((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.mono_set hR2'_sub).const_mul B |>.mono'
        ((P.F2_meas.comp (measurable_id.add measurable_const)).mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, id_eq]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn (u + periodL0), hψ_le u]).mul_const q0
    have hK2_sh_int : IntegrableOn (fun u => K2 (u + periodL0)) R2' :=
      (setIntegral_period2Dom_fold hK2_m_global hK2_per_global hK2_int).2.1.mono_set hR2'_sub
    refine setIntegral_mono_on h1_i hK2_sh_int hR2'_m fun u hu => ?_
    dsimp only [K2]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hinner u hu) (P.F2_nn _)
  · change q1 * I0 ≤ ∫ x in R4, K2 x
    have hK2_fold4 : ∫ x in R4, K2 x = ∫ v in Set.Icc (-r) r, K2 (v + periodL0) := by
      classical
      let f4 : ℝ → ℝ := fun x => if wrap2 x ∈ R4 then K2 x else 0
      have hf4_m : Measurable f4 := Measurable.ite (wrap2_meas hR4_m) hK2_m_global measurable_const
      have hf4_per : Function.Periodic f4 period2L0 := fun x => by dsimp only [f4]; rw [wrap2_periodic x, hK2_per_global x]
      have hf4_int : IntegrableOn f4 period2Dom :=
        hK2_int.mono' hf4_m.aestronglyMeasurable <| ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]; dsimp only [f4]; split_ifs
          · rw [abs_of_nonneg (hK2_nn x)]
          · rw [abs_zero]; exact hK2_nn x
      have hL : ∫ x in R4, K2 x = ∫ x in period2Dom, f4 x := by
        rw [show ∫ x in R4, K2 x = ∫ x in period2Dom, R4.indicator K2 x by
          rw [setIntegral_indicator hR4_m, Set.inter_eq_right.mpr (show R4 ⊆ period2Dom from fun _ h => h.1)]]
        refine setIntegral_congr_fun period2Dom_meas fun x hx => ?_
        dsimp only [f4]; rw [wrap2_eq_self hx]; by_cases h : x ∈ R4 <;> simp [h]
      rw [hL, (setIntegral_period2Dom_fold hf4_m hf4_per hf4_int).2.2]
      have hsub_r : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hfold_int : IntegrableOn (fun v => f4 v + f4 (v + periodL0)) periodDom :=
        (hf4_int.mono_set fun v hv => ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩).add
          (setIntegral_period2Dom_fold hf4_m hf4_per hf4_int).2.1
      conv_lhs => rw [← Set.union_sdiff_cancel hsub_r]
      rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Icc) (hfold_int.mono_set hsub_r) (hfold_int.mono_set Set.sdiff_subset)]
      have hmem_iff : ∀ v ∈ periodDom, wrap2 v ∉ R4 ∧ (wrap2 (v + periodL0) ∈ R4 ↔ v ∈ Set.Icc (-r) r) := fun v hv => by
        have hv_abs : |v| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
        have hv2 : v ∈ period2Dom := ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩
        have hnot1 : wrap2 v ∉ R4 := fun h => by rw [wrap2_eq_self hv2] at h; linarith [h.2]
        refine ⟨hnot1, ?_⟩
        have hab_shift : |wrap2 (v + periodL0)| = periodL0 - |v| := by
          rcases le_or_gt v 0 with hle | hgt
          · have hm : v + periodL0 ∈ period2Dom := ⟨by linarith [hv.1], by linarith⟩
            rw [wrap2_eq_self hm, abs_of_pos (by linarith [hv.1]), abs_of_nonpos hle]; ring
          · have hm : v - periodL0 ∈ period2Dom := ⟨by linarith, by linarith [hv.2]⟩
            have hw : wrap2 (v + periodL0) = v - periodL0 := by
              rw [show v + periodL0 = (v - periodL0) + ((1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring,
                wrap2_add_int, wrap2_eq_self hm]
            rw [hw, abs_of_neg (by linarith [hv.2]), abs_of_pos hgt]; ring
        constructor
        · intro h; exact abs_le.mp (by linarith [h.2, hab_shift])
        · intro h; exact ⟨wrap2_mem _, by linarith [abs_le.mpr h, hab_shift]⟩
      have hz : ∫ v in periodDom \ Set.Icc (-r) r, (f4 v + f4 (v + periodL0)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun v ⟨hv, hnot⟩ => by
          have hm := hmem_iff v hv
          dsimp only [f4]; simp only [hm.1, show wrap2 (v + periodL0) ∉ R4 from fun h => hnot (hm.2.mp h), ↓reduceIte, add_zero]
      rw [hz, add_zero]
      refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
      have hm := hmem_iff v (hsub_r hv)
      dsimp only [f4]; simp only [hm.1, hm.2.mpr hv, ↓reduceIte, zero_add]
    rw [hK2_fold4]
    have hinner : ∀ v ∈ Set.Icc (-r) r, tauR r v * I0 ≤ ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - (v + periodL0)) := fun v hv => by
      refine le_trans (mul_le_of_le_one_left hI0_nn (tauR_le_one hr v)) ?_
      have hsub_dom : periodDom ⊆ period2Dom := fun u hu => ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩
      have hFΦ : IntegrableOn (fun y => P.F2 y * dualGuardPhi (y - (v + periodL0))) period2Dom :=
        (P.F2_int.const_mul 2).mono' (P.F2_meas.mul (dualGuardPhi_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn y), abs_of_nonneg (dualGuardPhi_nn _)]
            nlinarith [P.F2_nn y, dualGuardPhi_le2 (y - (v + periodL0))]
      refine le_trans ?_ (setIntegral_mono_set hFΦ (ae_of_all _ fun y => mul_nonneg (P.F2_nn y) (dualGuardPhi_nn _)) (subset_ae_le hsub_dom))
      have hψ0_i : IntegrableOn (fun u => P.F2 u * ψ u) periodDom :=
        ((P.F2_int.mono_set hsub_dom).const_mul B).mono' (P.F2_meas.mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn u, hψ_le u]
      refine setIntegral_mono_on hψ0_i (hFΦ.mono_set hsub_dom) periodDom_meas fun u hu => ?_
      by_cases hmid : r < |u| ∧ |u| ≤ z_cut
      · exact mul_le_mul_of_nonneg_left (hψ_le_Φ u hu hmid.1 hmid.2 v hv).2.2.1 (P.F2_nn u)
      · have hor : |u| ≤ r ∨ z_cut < |u| := by
          by_cases h1 : |u| ≤ r
          · exact Or.inl h1
          · exact Or.inr (lt_of_not_ge fun h2 => hmid ⟨lt_of_not_ge h1, h2⟩)
        rw [hψ_zero_out u hu hor, mul_zero]; exact mul_nonneg (P.F2_nn u) (dualGuardPhi_nn _)
    have hsub_r : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hq1_i : IntegrableOn (fun v => P.F2 (v + periodL0) * tauR r v * I0) (Set.Icc (-r) r) :=
      (((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.mono_set hsub_r).mono'
        ((P.F2_meas.comp (measurable_id.add measurable_const)).mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, id_eq]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (tauR_nonneg r v)]
          nlinarith [P.F2_nn (v + periodL0), tauR_le_one hr v]).mul_const I0
    have hK2_sh_int : IntegrableOn (fun v => K2 (v + periodL0)) (Set.Icc (-r) r) :=
      (setIntegral_period2Dom_fold hK2_m_global hK2_per_global hK2_int).2.1.mono_set hsub_r
    rw [show q1 * I0 = ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v * I0 by rw [integral_mul_const]]
    refine setIntegral_mono_on hq1_i hK2_sh_int measurableSet_Icc fun v hv => ?_
    dsimp only [K2]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hinner v hv) (P.F2_nn _)

theorem dual_guard_bound (P : DoubledDensity) {w : List ℝ} {r z_cut h guard : ℝ}
    (hlen : w.length = 37) (hr : 0 < r) (hrz : r < z_cut) (hzL : z_cut < periodL0 / 2)
    (hgap : 1 < periodL0 - z_cut - r) (hh_nn : 0 ≤ h)
    (hguard : guard ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) +
      h * T1 P r 0)
    (hD_core : ∀ u ∈ periodDom, |u| ≤ r → trigKernel w u + h * tauR r u ≤ 0)
    (hD_mid : ∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut →
      ∀ v ∈ Set.Icc (-r) r, trigKernel w u ≤ 1 - Real.cos (freqX0 * (u - v)))
    (hD_out : ∀ u ∈ periodDom, z_cut < |u| → trigKernel w u ≤ 0)
    (hq1_le_q0 : ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v ≤
                 ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v) :
    2 * (∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v) * guard ≤ P.phiGap := by
  set q0 := ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v
  set q1 := ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v
  have hq1_nn : 0 ≤ q1 := integral_nonneg fun v => mul_nonneg (P.F2_nn _) (tauR_nonneg r v)
  by_cases hgn : guard ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hgn)
      (setIntegral_nonneg (period2Dom_meas.diff measurableSet_Ioc) fun t _ =>
        mul_nonneg (P.H2_nn t) (by linarith [Real.cos_le_one (freqX0 * t)]))
  push Not at hgn
  let ψ : ℝ → ℝ := fun u => max 0 (trigKernel w u + h * tauPer r u)
  have hD_meas : Measurable (trigKernel w) := by
    unfold trigKernel
    refine Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hψ_meas : Measurable ψ := measurable_const.max (hD_meas.add (measurable_const.mul (tauPer_meas r)))
  have hψ_nn : ∀ u, 0 ≤ ψ u := fun _ => le_max_left 0 _
  have hD_bd : ∃ C : ℝ, ∀ u, |trigKernel w u| ≤ C := by
    refine ⟨∑ j ∈ Finset.range w.length, |w.getD j 0|, fun u => ?_⟩
    unfold trigKernel
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨CD, hCD⟩ := hD_bd
  have hψ_le : ∀ u, ψ u ≤ CD + h := fun u => max_le (by linarith [abs_nonneg (trigKernel w 0), hCD 0])
    (by linarith [(abs_le.mp (hCD u)).2, mul_le_of_le_one_right hh_nn (tauPer_le_one hr u)])
  have hψ_zero_out : ∀ u ∈ periodDom, (|u| ≤ r ∨ z_cut < |u|) → ψ u = 0 := fun u hu hor => by
    dsimp only [ψ]; apply max_eq_left
    rw [tauPer_eq_on_dom r hu]
    rcases hor with h1 | h2
    · exact hD_core u hu h1
    · rw [tauR_eq_zero_of_abs_ge hr (by linarith), mul_zero, add_zero]; exact hD_out u hu h2
  have hI_ge_guard : guard ≤ ∫ u in periodDom, P.F1 u * ψ u :=
    dual_guard_step1 P hlen hr hh_nn hD_meas hCD hguard
  set I0 := ∫ u in periodDom, P.F2 u * ψ u
  set I1 := ∫ u in periodDom, P.F2 (u + periodL0) * ψ u
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun u => mul_nonneg (P.F2_nn _) (hψ_nn u)
  have hI_split : ∫ u in periodDom, P.F1 u * ψ u = I0 + I1 := by
    have h0_int : IntegrableOn (fun u => P.F2 u * ψ u) periodDom :=
      ((P.F2_int.mono_set fun u hu => ⟨by linarith [hu.1, periodL0_pos], by linarith [hu.2, periodL0_pos]⟩).const_mul (CD + h)).mono'
        (P.F2_meas.mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn u, hψ_le u]
    have h1_int : IntegrableOn (fun u => P.F2 (u + periodL0) * ψ u) periodDom :=
      ((setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int).2.1.const_mul (CD + h)).mono'
        ((P.F2_meas.comp (measurable_id.add measurable_const)).mul hψ_meas).aestronglyMeasurable <| ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn _), abs_of_nonneg (hψ_nn u)]; nlinarith [P.F2_nn (u + periodL0), hψ_le u]
    rw [show (fun u => P.F1 u * ψ u) = (fun u => P.F2 u * ψ u + P.F2 (u + periodL0) * ψ u) by ext u; unfold DoubledDensity.F1; ring,
      integral_add h0_int h1_int]
  have hstep1 : 2 * q1 * guard ≤ 2 * (q0 * I1 + q1 * I0) := by nlinarith [hI_ge_guard, hI_split, hq1_le_q0, hI1_nn, hq1_nn]
  refine le_trans hstep1 ?_
  rw [dualGuard_phiGap_eq P]
  let R1 := {x ∈ period2Dom | |x| ≤ r}
  let R2 := {x ∈ period2Dom | r < |x| ∧ |x| ≤ z_cut}
  let R3 := {x ∈ period2Dom | periodL0 - z_cut ≤ |x| ∧ |x| < periodL0 - r}
  let R4 := {x ∈ period2Dom | periodL0 - r ≤ |x|}
  have hR2_m : MeasurableSet R2 := period2Dom_meas.inter ((measurableSet_lt measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const))
  have hR3_m : MeasurableSet R3 := period2Dom_meas.inter ((measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_lt continuous_abs.measurable measurable_const))
  have hR4_m : MeasurableSet R4 := period2Dom_meas.inter (measurableSet_le measurable_const continuous_abs.measurable)
  let K2 : ℝ → ℝ := fun x => P.F2 x * ∫ y in period2Dom, P.F2 y * dualGuardPhi (y - x)
  have hK2_int : IntegrableOn K2 period2Dom := by
    have hF2_p : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * (P.F2 p.2 * dualGuardPhi (p.2 - p.1))) (period2Dom ×ˢ period2Dom) := by
      have hm : Measurable (fun p : ℝ × ℝ => P.F2 p.1 * (P.F2 p.2 * dualGuardPhi (p.2 - p.1))) :=
        (P.F2_meas.comp measurable_fst).mul ((P.F2_meas.comp measurable_snd).mul (dualGuardPhi_meas.comp (measurable_snd.sub measurable_fst)))
      have hprod : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * P.F2 p.2) (period2Dom ×ˢ period2Dom) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact P.F2_int.mul_prod P.F2_int
      exact (hprod.const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F2_nn p.1), abs_of_nonneg (P.F2_nn p.2),
          abs_of_nonneg (dualGuardPhi_nn _)]
        nlinarith [mul_nonneg (P.F2_nn p.1) (P.F2_nn p.2), dualGuardPhi_le2 (p.2 - p.1)])
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF2_p
    unfold IntegrableOn
    simpa [K2, integral_const_mul] using hF2_p.integral_prod_left
  have hK2_nn : ∀ x, 0 ≤ K2 x := fun x => mul_nonneg (P.F2_nn x) (integral_nonneg fun y => mul_nonneg (P.F2_nn y) (dualGuardPhi_nn _))
  have hdisj12 : Disjoint R1 R2 := Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.2.1]
  have hdisj13 : Disjoint R1 R3 := Set.disjoint_left.mpr fun _ h1 h3 => by linarith [h1.2, h3.2.1]
  have hdisj14 : Disjoint R1 R4 := Set.disjoint_left.mpr fun _ h1 h4 => by linarith [h1.2, h4.2]
  have hdisj23 : Disjoint R2 R3 := Set.disjoint_left.mpr fun _ h2 h3 => by linarith [h2.2.2, h3.2.1]
  have hdisj24 : Disjoint R2 R4 := Set.disjoint_left.mpr fun _ h2 h4 => by linarith [h2.2.2, h4.2]
  have hdisj34 : Disjoint R3 R4 := Set.disjoint_left.mpr fun _ h3 h4 => by linarith [h3.2.2, h4.2]
  have hsum4_le : (∫ x in R1, K2 x) + (∫ x in R2, K2 x) + (∫ x in R3, K2 x) + (∫ x in R4, K2 x) ≤ ∫ x in period2Dom, K2 x := by
    have hU : R1 ∪ R2 ∪ R3 ∪ R4 ⊆ period2Dom := by
      rintro x (((h | h) | h) | h) <;> exact h.1
    rw [← setIntegral_union hdisj12 hR2_m (hK2_int.mono_set fun _ h => h.1) (hK2_int.mono_set fun _ h => h.1),
      ← setIntegral_union (Disjoint.union_left hdisj13 hdisj23) hR3_m (hK2_int.mono_set (by rintro _ (h | h) <;> exact h.1)) (hK2_int.mono_set fun _ h => h.1),
      ← setIntegral_union (Disjoint.union_left (Disjoint.union_left hdisj14 hdisj24) hdisj34) hR4_m
        (hK2_int.mono_set (by rintro _ ((h | h) | h) <;> exact h.1)) (hK2_int.mono_set fun _ h => h.1)]
    exact setIntegral_mono_set hK2_int (ae_of_all _ hK2_nn) (subset_ae_le hU)
  have hψ_le_Φ : ∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r,
      ψ u ≤ dualGuardPhi (u + periodL0 - v) ∧ ψ u ≤ dualGuardPhi (v - (u + periodL0)) ∧
      ψ u ≤ dualGuardPhi (u - (v + periodL0)) ∧ ψ u ≤ dualGuardPhi (v + periodL0 - u) := fun u hu hru huz v hv => by
    have hD_le := hD_mid u hu hru huz v hv
    have hψ_eq : ψ u = max 0 (trigKernel w u) := by
      dsimp only [ψ]; rw [tauPer_eq_on_dom r hu, tauR_eq_zero_of_abs_ge hr hru.le, mul_zero, add_zero]
    have hψ_le_c : ψ u ≤ 1 - Real.cos (freqX0 * (u - v)) := by
      rw [hψ_eq]; exact max_le (by linarith [Real.cos_le_one (freqX0 * (u - v))]) hD_le
    have huv_abs : |u - v| ≤ z_cut + r := le_trans (abs_sub u v) (by linarith [(abs_le.mp (abs_le.mpr hv)).2, abs_le.mpr hv])
    have hwrap_gt1 : ∀ s : ℝ, |s| ≤ z_cut + r → 1 < |wrap2 (s + periodL0)| := fun s hs => by
      by_cases hs0 : s ≤ 0
      · have hmem : s + periodL0 ∈ period2Dom := ⟨by linarith [(abs_le.mp hs).1], by linarith⟩
        rw [wrap2_eq_self hmem, abs_of_pos (by linarith [(abs_le.mp hs).1])]
        linarith [(abs_le.mp hs).1]
      · push Not at hs0
        have hmem : s - periodL0 ∈ period2Dom := ⟨by linarith, by linarith [(abs_le.mp hs).2]⟩
        have hw : wrap2 (s + periodL0) = s - periodL0 := by
          rw [show s + periodL0 = (s - periodL0) + ((1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring,
            wrap2_add_int, wrap2_eq_self hmem]
        rw [hw, abs_of_neg (by linarith [(abs_le.mp hs).2])]; linarith [(abs_le.mp hs).2]
    have hcos_L : ∀ s : ℝ, Real.cos (freqX0 * (s + periodL0)) = Real.cos (freqX0 * s) := fun s => by
      have hx : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
      rw [mul_add, hx, Real.cos_add_two_pi]
    have h1 : dualGuardPhi (u + periodL0 - v) = 1 - Real.cos (freqX0 * (u - v)) := by
      rw [show u + periodL0 - v = (u - v) + periodL0 by ring]
      unfold dualGuardPhi; simp only [hwrap_gt1 (u - v) huv_abs, ↓reduceIte, hcos_L]
    have h2 : dualGuardPhi (v - (u + periodL0)) = 1 - Real.cos (freqX0 * (u - v)) := by
      have hev : ∀ t, dualGuardPhi (-t) = dualGuardPhi t := fun t => by unfold dualGuardPhi; rw [abs_wrap2_neg, mul_neg, Real.cos_neg]
      rw [show v - (u + periodL0) = -(u + periodL0 - v) by ring, hev, h1]
    have h3 : dualGuardPhi (u - (v + periodL0)) = 1 - Real.cos (freqX0 * (u - v)) := by
      rw [show u - (v + periodL0) = (u + periodL0 - v) + ((-1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring]
      have hp := dualGuardPhi_per.zsmul (-1) (u + periodL0 - v); simp only [zsmul_eq_mul] at hp; rw [hp, h1]
    have h4 : dualGuardPhi (v + periodL0 - u) = 1 - Real.cos (freqX0 * (u - v)) := by
      have hev : ∀ t, dualGuardPhi (-t) = dualGuardPhi t := fun t => by unfold dualGuardPhi; rw [abs_wrap2_neg, mul_neg, Real.cos_neg]
      rw [show v + periodL0 - u = -(u - (v + periodL0)) by ring, hev, h3]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ⟨hR1_ge, hR2_ge⟩ := dual_guard_R12_ge P hr hrz hzL hψ_meas hψ_nn hψ_le hψ_zero_out hψ_le_Φ hK2_int
  have ⟨hR3_ge, hR4_ge⟩ := dual_guard_R34_ge P hr hrz hzL hψ_meas hψ_nn hψ_le hψ_zero_out hψ_le_Φ hK2_int
  linarith


theorem geff_master_algebra {M0 a0 u p1 c1 cap lam_c b : ℝ}
    (ha0_nn : 0 ≤ a0) (hcap_lt : cap < a0) (ha0_le_M0 : a0 ≤ M0)
    (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c ≤ 1)
    (_hp1_nn : 0 ≤ p1) (_hc1_nn : 0 ≤ c1) (hb_pos : 0 < b)
    (hden_pos : 0 < 1 / b - p1 ^ 2)
    (hM0_le : M0 ≤ u + p1 * c1) :
    let g_eff := max (M0 - a0) (u - a0)
    let c_sq := ((u - cap / 2) * p1) ^ 2 / (1 / b - p1 ^ 2)
    M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap ≤
      u ^ 2 - (1 - lam_c) * u * g_eff + (1 - u) * cap + c_sq + c1 ^ 2 / b := by
  intro g_eff c_sq
  have hcsq_nn : 0 ≤ c_sq := div_nonneg (sq_nonneg _) hden_pos.le
  have hc1b_nn : 0 ≤ c1 ^ 2 / b := div_nonneg (sq_nonneg _) hb_pos.le
  rcases le_or_gt M0 u with hle | hgt
  · have hgeff : g_eff = u - a0 := max_eq_right (by linarith)
    rw [hgeff]
    have hdiff : (u ^ 2 - (1 - lam_c) * u * (u - a0) + (1 - u) * cap) -
        (M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap) =
        (u - M0) * (lam_c * (u + M0) + (1 - lam_c) * a0 - cap) := by ring
    have hfac : 0 ≤ lam_c * (u + M0) + (1 - lam_c) * a0 - cap := by nlinarith
    have hmon : 0 ≤ (u - M0) * (lam_c * (u + M0) + (1 - lam_c) * a0 - cap) := mul_nonneg (by linarith) hfac
    linarith
  · have hgeff : g_eff = M0 - a0 := max_eq_left (by linarith)
    rw [hgeff]
    set Δ := M0 - u
    have hΔ0 : 0 < Δ := by dsimp only [Δ]; linarith
    have hΔ_le : Δ ≤ p1 * c1 := by dsimp only [Δ]; linarith
    have hid : (M0 ^ 2 - (1 - lam_c) * M0 * (M0 - a0) + (1 - M0) * cap) -
        (u ^ 2 - (1 - lam_c) * u * (M0 - a0) + (1 - u) * cap) =
        (2 * u - cap) * Δ + Δ ^ 2 - (1 - lam_c) * Δ * (M0 - a0) := by
      dsimp only [Δ]; ring
    have hneg : 0 ≤ (1 - lam_c) * Δ * (M0 - a0) := mul_nonneg (mul_nonneg (by linarith) hΔ0.le) (by linarith)
    have hcomp : (2 * u - cap) * (p1 * c1) + (p1 * c1) ^ 2 ≤ c_sq + c1 ^ 2 / b := by
      have hsq : 0 ≤ ((1 / b - p1 ^ 2) * c1 - (u - cap / 2) * p1) ^ 2 := sq_nonneg _
      have hexp : ((1 / b - p1 ^ 2) * c1 - (u - cap / 2) * p1) ^ 2 =
          (1 / b - p1 ^ 2) * ((1 / b - p1 ^ 2) * c1 ^ 2 - (2 * u - cap) * (p1 * c1)) +
          ((u - cap / 2) * p1) ^ 2 := by ring
      rw [hexp] at hsq
      have hdiv := div_nonneg hsq hden_pos.le
      have h2 : (1 / b - p1 ^ 2) * c1 ^ 2 - (2 * u - cap) * (p1 * c1) + c_sq ≥ 0 := by
        dsimp only [c_sq]
        have : ((1 / b - p1 ^ 2) * ((1 / b - p1 ^ 2) * c1 ^ 2 - (2 * u - cap) * (p1 * c1)) +
            ((u - cap / 2) * p1) ^ 2) / (1 / b - p1 ^ 2) =
            ((1 / b - p1 ^ 2) * c1 ^ 2 - (2 * u - cap) * (p1 * c1)) +
            ((u - cap / 2) * p1) ^ 2 / (1 / b - p1 ^ 2) := by
          rw [add_div, mul_div_cancel_left₀ _ hden_pos.ne']
        linarith
      have h3 : (1 / b - p1 ^ 2) * c1 ^ 2 = c1 ^ 2 / b - (p1 * c1) ^ 2 := by ring
      linarith
    have hquad_le : (2 * u - cap) * Δ + Δ ^ 2 ≤ c_sq + c1 ^ 2 / b := by
      rcases le_or_gt (2 * u - cap + Δ) 0 with hneg2 | hpos2
      · have hle0 : (2 * u - cap) * Δ + Δ ^ 2 ≤ 0 := by nlinarith
        linarith
      · have hdiff2 : ((2 * u - cap) * (p1 * c1) + (p1 * c1) ^ 2) - ((2 * u - cap) * Δ + Δ ^ 2) =
            (p1 * c1 - Δ) * ((2 * u - cap + Δ) + p1 * c1) := by ring
        have hnn2 : 0 ≤ (p1 * c1 - Δ) * ((2 * u - cap + Δ) + p1 * c1) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    linarith

private lemma T1_eq_Icc (P : DoubledDensity) {r u : ℝ} (hr : 0 < r)
    (hu_add : |u| + r < periodL0 / 2) :
    T1 P r u = ∫ v in Set.Icc (u - r) (u + r), P.F1 v * tauR r (v - u) := by
  have hsub_u : Set.Icc (u - r) (u + r) ⊆ periodDom := fun v hv =>
    ⟨by linarith [hv.1, (abs_lt.mp (show |u| < periodL0 / 2 - r by linarith)).1],
     by linarith [hv.2, (abs_lt.mp (show |u| < periodL0 / 2 - r by linarith)).2]⟩
  unfold T1
  have hsub_oc : Set.Ioc (u - r) (u + r) ⊆ periodDom := fun v hv => hsub_u ⟨le_of_lt hv.1, hv.2⟩
  have hi : IntegrableOn (fun v => P.F1 v * tauPer r (v - u)) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
        nlinarith [P.F1_nn v, tauPer_le_one hr (v - u)]
  conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
  rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
    (hi.mono_set hsub_oc) (hi.mono_set Set.sdiff_subset)]
  have hz : ∫ v in periodDom \ Set.Ioc (u - r) (u + r), P.F1 v * tauPer r (v - u) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun v ⟨hv, hnot⟩ => by
      have hab : r ≤ |wrap1 (v - u)| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
        by_cases hdom : -periodL0 / 2 < v - u ∧ v - u ≤ periodL0 / 2
        · rw [wrap1_eq_self hdom]
          rcases hnot with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        · by_cases hlo : v - u ≤ -periodL0 / 2
          · have hm : v - u + periodL0 ∈ periodDom := ⟨by linarith [hv.1, (abs_le.mp (le_of_lt (show |u| < periodL0 / 2 - r by linarith))).2], by linarith⟩
            rw [← wrap1_periodic (v - u), wrap1_eq_self hm, abs_of_pos (by linarith [hv.1, (abs_le.mp (le_of_lt (show |u| < periodL0 / 2 - r by linarith))).2])]
            linarith [hv.1, (abs_le.mp (le_of_lt (show |u| < periodL0 / 2 - r by linarith))).2]
          · push Not at hlo
            have hhi : periodL0 / 2 < v - u := lt_of_not_ge fun h => hdom ⟨hlo, h⟩
            have hm : v - u - periodL0 ∈ periodDom := ⟨by linarith, by linarith [hv.2, (abs_le.mp (le_of_lt (show |u| < periodL0 / 2 - r by linarith))).1]⟩
            have hw : wrap1 (v - u) = v - u - periodL0 := by
              conv_lhs => rw [show v - u = (v - u - periodL0) + periodL0 by ring]
              rw [wrap1_periodic, wrap1_eq_self hm]
            rw [hw, abs_of_neg (by linarith [hv.2, (abs_le.mp (le_of_lt (show |u| < periodL0 / 2 - r by linarith))).1])]
            linarith [hv.2, (abs_le.mp (le_of_lt (show |u| < periodL0 / 2 - r by linarith))).1]
      unfold tauPer; rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
  rw [hz, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => by
    have hmem : v - u ∈ periodDom := ⟨by linarith [hv.1, abs_nonneg u], by linarith [hv.2, abs_nonneg u]⟩
    rw [tauPer_eq_on_dom r hmem]

private lemma lemma1_mid_dom_disj (P : DoubledDensity) {p : List ℝ} {r s_mid a_mid U u : ℝ}
    (hr : 0 < r) (hB_m : paramB * (r + s_mid / 2) ^ 2 < 1) (hB_s : paramB * s_mid ^ 2 ≤ 1)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hK_int : IntegrableOn (fun v => P.F1 v * trigKernel p (v - u / 2)) periodDom)
    (hM_mid : ∫ v in periodDom, P.F1 v * trigKernel p (v - u / 2) ≤ U)
    (ha_ge : a_mid ≤ T1 P r 0)
    (hchk2 : U / (1 - paramB * (r + s_mid / 2) ^ 2) - a_mid ≤ a_mid * (1 - paramB * s_mid ^ 2))
    (hsub_0 : Set.Icc (-r) r ⊆ periodDom) (hsub_u : Set.Icc (u - r) (u + r) ⊆ periodDom)
    (hT0_eq : T1 P r 0 = ∫ v in Set.Icc (-r) r, P.F1 v * tauR r v)
    (hTu_eq : T1 P r u = ∫ v in Set.Icc (u - r) (u + r), P.F1 v * tauR r (v - u))
    (hdisj : 2 * r ≤ |u|) (hu_hi : |u| ≤ s_mid) :
    T1 P r u ≤ T1 P r 0 * (1 - paramB * u ^ 2) := by
  set a0 := T1 P r 0
  have h2_pos : 0 < 1 - paramB * (r + s_mid / 2) ^ 2 := by linarith
  have hdisj_io : Disjoint (Set.Ioo (-r) r) (Set.Ioo (u - r) (u + r)) := by
    rw [Set.disjoint_left]; intro v h1 h2
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hdisj; linarith [h1.2, h2.1]
    · rw [abs_of_neg hu] at hdisj; linarith [h1.1, h2.2]
  have hsub_U : Set.Ioo (-r) r ∪ Set.Ioo (u - r) (u + r) ⊆ periodDom :=
    Set.union_subset (fun v hv => hsub_0 ⟨hv.1.le, hv.2.le⟩) (fun v hv => hsub_u ⟨hv.1.le, hv.2.le⟩)
  have hsum_le : (1 - paramB * (r + s_mid / 2) ^ 2) * (a0 + T1 P r u) ≤ U := by
    have ha0_le : a0 ≤ ∫ v in Set.Ioo (-r) r, P.F1 v := by
      rw [hT0_eq, MeasureTheory.integral_Icc_eq_integral_Ioo]
      exact setIntegral_mono_on ((P.F1_int.mono_set (fun v (hv : v ∈ Set.Ioo (-r) r) => hsub_0 ⟨hv.1.le, hv.2.le⟩)).mono'
        (P.F1_meas.mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauR_nonneg r v)]
          nlinarith [P.F1_nn v, tauR_le_one hr v])
        (P.F1_int.mono_set (fun v (hv : v ∈ Set.Ioo (-r) r) => hsub_0 ⟨hv.1.le, hv.2.le⟩)) measurableSet_Ioo fun v _ =>
          mul_le_of_le_one_right (P.F1_nn v) (tauR_le_one hr v)
    have hTu_le : T1 P r u ≤ ∫ v in Set.Ioo (u - r) (u + r), P.F1 v := by
      rw [hTu_eq, MeasureTheory.integral_Icc_eq_integral_Ioo]
      exact setIntegral_mono_on ((P.F1_int.mono_set (fun v (hv : v ∈ Set.Ioo (u - r) (u + r)) => hsub_u ⟨hv.1.le, hv.2.le⟩)).mono'
        (P.F1_meas.mul ((tauR_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauR_nonneg r _)]
          nlinarith [P.F1_nn v, tauR_le_one hr (v - u)])
        (P.F1_int.mono_set (fun v (hv : v ∈ Set.Ioo (u - r) (u + r)) => hsub_u ⟨hv.1.le, hv.2.le⟩)) measurableSet_Ioo fun v _ =>
          mul_le_of_le_one_right (P.F1_nn v) (tauR_le_one hr (v - u))
    have hK_ge : ∀ v ∈ Set.Ioo (-r) r ∪ Set.Ioo (u - r) (u + r),
        1 - paramB * (r + s_mid / 2) ^ 2 ≤ trigKernel p (v - u / 2) := fun v hv => by
      have hab : |v - u / 2| ≤ r + s_mid / 2 := by
        rcases hv with h1 | h2
        · exact le_trans (abs_sub v (u / 2)) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_lt.mpr h1, hu_hi])
        · rw [show v - u / 2 = (v - u) + u / 2 by ring]
          exact le_trans (abs_add_le (v - u) (u / 2)) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_lt.mpr (show -r < v - u ∧ v - u < r by constructor <;> linarith [h2.1, h2.2]), hu_hi])
      have hsq : (v - u / 2) ^ 2 ≤ (r + s_mid / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (v - u / 2)]) hab
      have hBp : 0 ≤ paramB := by unfold paramB; norm_num
      linarith [hp_quad (v - u / 2), mul_le_mul_of_nonneg_left hsq hBp]
    have hint_U : (1 - paramB * (r + s_mid / 2) ^ 2) * ((∫ v in Set.Ioo (-r) r, P.F1 v) + (∫ v in Set.Ioo (u - r) (u + r), P.F1 v)) ≤ U := by
      rw [← setIntegral_union hdisj_io measurableSet_Ioo (P.F1_int.mono_set fun v hv => hsub_0 ⟨hv.1.le, hv.2.le⟩)
        (P.F1_int.mono_set fun v hv => hsub_u ⟨hv.1.le, hv.2.le⟩), ← integral_const_mul]
      refine le_trans (setIntegral_mono_on ((P.F1_int.mono_set hsub_U).const_mul _) (hK_int.mono_set hsub_U)
        (measurableSet_Ioo.union measurableSet_Ioo) fun v hv => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hK_ge v hv) (P.F1_nn v)) ?_
      exact le_trans (setIntegral_mono_set hK_int (ae_of_all _ fun v => mul_nonneg (P.F1_nn v) (hp_nn _)) (subset_ae_le hsub_U)) hM_mid
    nlinarith
  have hdiv : a0 + T1 P r u ≤ U / (1 - paramB * (r + s_mid / 2) ^ 2) := (le_div_iff₀ h2_pos).mpr (by linarith)
  have hsq_u : u ^ 2 ≤ s_mid ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg u]) hu_hi
  have hBp : 0 ≤ paramB := by unfold paramB; norm_num
  have h1m : 1 - paramB * s_mid ^ 2 ≤ 1 - paramB * u ^ 2 := by nlinarith
  have h1m_nn : 0 ≤ 1 - paramB * s_mid ^ 2 := by linarith only [hB_s]
  have ha0_nn : 0 ≤ a0 := by rw [hT0_eq]; exact integral_nonneg fun v => mul_nonneg (P.F1_nn v) (tauR_nonneg r v)
  nlinarith

private lemma lemma1_mid_dom_ov (P : DoubledDensity) {p : List ℝ} {r a_mid U u : ℝ}
    (hr : 0 < r) (hB_r : paramB * (2 * r) ^ 2 < 1)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hK_int : IntegrableOn (fun v => P.F1 v * trigKernel p (v - u / 2)) periodDom)
    (hM_mid : ∫ v in periodDom, P.F1 v * trigKernel p (v - u / 2) ≤ U)
    (ha_ge : a_mid ≤ T1 P r 0)
    (hchk1 : (3 / 2 : ℝ) * U / (1 - paramB * (2 * r) ^ 2) - a_mid ≤ a_mid * (1 - paramB * (2 * r) ^ 2))
    (hsub_0 : Set.Icc (-r) r ⊆ periodDom) (hsub_u : Set.Icc (u - r) (u + r) ⊆ periodDom)
    (hT0_eq : T1 P r 0 = ∫ v in Set.Icc (-r) r, P.F1 v * tauR r v)
    (hTu_eq : T1 P r u = ∫ v in Set.Icc (u - r) (u + r), P.F1 v * tauR r (v - u))
    (hu_lo : r < |u|) (hov : |u| < 2 * r) :
    T1 P r u ≤ T1 P r 0 * (1 - paramB * u ^ 2) := by
  set a0 := T1 P r 0
  have h1_pos : 0 < 1 - paramB * (2 * r) ^ 2 := by linarith
  have htau_sum : ∀ v : ℝ, tauR r v + tauR r (v - u) ≤ 3 / 2 := fun v => by
    by_cases h1 : |v| ≤ r
    · by_cases h2 : |v - u| ≤ r
      · rw [tauR_eq_of_abs_le hr h1, tauR_eq_of_abs_le hr h2]
        have hsq : u ^ 2 / 2 ≤ v ^ 2 + (v - u) ^ 2 := by nlinarith [sq_nonneg (2 * v - u)]
        have hu2 : r ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact sq_le_sq' (by linarith [abs_nonneg u]) hu_lo.le
        have hdiv : (1 : ℝ) / 2 ≤ (v ^ 2 + (v - u) ^ 2) / r ^ 2 := by
          rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hr)]; linarith
        linarith [show 1 - v ^ 2 / r ^ 2 + (1 - (v - u) ^ 2 / r ^ 2) = 2 - (v ^ 2 + (v - u) ^ 2) / r ^ 2 by ring]
      · push Not at h2; rw [tauR_eq_zero_of_abs_ge hr h2.le, add_zero]; linarith [tauR_le_one hr v]
    · push Not at h1; rw [tauR_eq_zero_of_abs_ge hr h1.le, zero_add]; linarith [tauR_le_one hr (v - u)]
  let S := Set.Icc (-r) r ∪ Set.Icc (u - r) (u + r)
  have hS_m : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hS_sub : S ⊆ periodDom := Set.union_subset hsub_0 hsub_u
  have hK_ge : ∀ v ∈ S, 1 - paramB * (2 * r) ^ 2 ≤ trigKernel p (v - u / 2) := fun v hv => by
    have hab : |v - u / 2| ≤ 2 * r := by
      rcases hv with h1 | h2
      · exact le_trans (abs_sub v (u / 2)) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_le.mpr h1, hov])
      · rw [show v - u / 2 = (v - u) + u / 2 by ring]
        exact le_trans (abs_add_le (v - u) (u / 2)) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_le.mpr (show -r ≤ v - u ∧ v - u ≤ r by constructor <;> linarith [h2.1, h2.2]), hov])
    have hsq : (v - u / 2) ^ 2 ≤ (2 * r) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (v - u / 2)]) hab
    have hBp : 0 ≤ paramB := by unfold paramB; norm_num
    linarith [hp_quad (v - u / 2), mul_le_mul_of_nonneg_left hsq hBp]
  have hsum_le : a0 + T1 P r u ≤ (3 / 2 : ℝ) * U / (1 - paramB * (2 * r) ^ 2) := by
    have h1 : a0 + T1 P r u = ∫ v in S, P.F1 v * (tauR r v + tauR r (v - u)) := by
      have hi0 : IntegrableOn (fun v => P.F1 v * tauR r v) S :=
        (P.F1_int.mono_set hS_sub).mono' (P.F1_meas.mul (tauR_meas r)).aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauR_nonneg r v)]
          nlinarith [P.F1_nn v, tauR_le_one hr v]
      have hiu : IntegrableOn (fun v => P.F1 v * tauR r (v - u)) S :=
        (P.F1_int.mono_set hS_sub).mono' (P.F1_meas.mul ((tauR_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauR_nonneg r _)]
          nlinarith [P.F1_nn v, tauR_le_one hr (v - u)]
      have ha0_S : a0 = ∫ v in S, P.F1 v * tauR r v := by
        rw [hT0_eq]
        have hsub1 : Set.Icc (-r) r ⊆ S := Set.subset_union_left
        conv_rhs => rw [← Set.union_sdiff_cancel hsub1]
        rw [setIntegral_union disjoint_sdiff_self_right (hS_m.diff measurableSet_Icc) (hi0.mono_set hsub1) (hi0.mono_set Set.sdiff_subset)]
        have hz : ∫ v in S \ Set.Icc (-r) r, P.F1 v * tauR r v = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun v ⟨_, hnot⟩ => by
            have hab : r ≤ |v| := by
              simp only [Set.mem_Icc, not_and_or, not_le] at hnot
              rcases hnot with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
        rw [hz, add_zero]
      have hTu_S : T1 P r u = ∫ v in S, P.F1 v * tauR r (v - u) := by
        rw [hTu_eq]
        have hsub2 : Set.Icc (u - r) (u + r) ⊆ S := Set.subset_union_right
        conv_rhs => rw [← Set.union_sdiff_cancel hsub2]
        rw [setIntegral_union disjoint_sdiff_self_right (hS_m.diff measurableSet_Icc) (hiu.mono_set hsub2) (hiu.mono_set Set.sdiff_subset)]
        have hz : ∫ v in S \ Set.Icc (u - r) (u + r), P.F1 v * tauR r (v - u) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun v ⟨_, hnot⟩ => by
            have hab : r ≤ |v - u| := by
              simp only [Set.mem_Icc, not_and_or, not_le] at hnot
              rcases hnot with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
        rw [hz, add_zero]
      rw [ha0_S, hTu_S, ← integral_add hi0 hiu]; congr 1; ext v; ring
    rw [h1, le_div_iff₀ h1_pos]
    have h2 : ∫ v in S, P.F1 v * (tauR r v + tauR r (v - u)) ≤ (3 / 2 : ℝ) * ∫ v in S, P.F1 v := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (((P.F1_int.mono_set hS_sub).const_mul (3 / 2 : ℝ)).mono'
        (P.F1_meas.mul ((tauR_meas r).add ((tauR_meas r).comp (measurable_id.sub measurable_const)))).aestronglyMeasurable <|
          ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v),
              abs_of_nonneg (add_nonneg (tauR_nonneg r v) (tauR_nonneg r (v - u)))]
            nlinarith [P.F1_nn v, htau_sum v])
        ((P.F1_int.mono_set hS_sub).const_mul (3 / 2 : ℝ)) hS_m fun v _ => by
          nlinarith [P.F1_nn v, htau_sum v]
    have h3 : (1 - paramB * (2 * r) ^ 2) * ∫ v in S, P.F1 v ≤ U := by
      rw [← integral_const_mul]
      refine le_trans (setIntegral_mono_on ((P.F1_int.mono_set hS_sub).const_mul _) (hK_int.mono_set hS_sub) hS_m fun v hv => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hK_ge v hv) (P.F1_nn v)) ?_
      exact le_trans (setIntegral_mono_set hK_int (ae_of_all _ fun v => mul_nonneg (P.F1_nn v) (hp_nn _)) (subset_ae_le hS_sub)) hM_mid
    nlinarith
  have hsq_u : u ^ 2 ≤ (2 * r) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg u]) hov.le
  have hBp : 0 ≤ paramB := by unfold paramB; norm_num
  have h1m_r : 1 - paramB * (2 * r) ^ 2 ≤ 1 - paramB * u ^ 2 := by nlinarith
  have ha0_nn : 0 ≤ a0 := by rw [hT0_eq]; exact integral_nonneg fun v => mul_nonneg (P.F1_nn v) (tauR_nonneg r v)
  nlinarith

theorem lemma1_mid_dom (P : DoubledDensity) {p : List ℝ} {r s_mid a_mid U : ℝ}
    (hr : 0 < r) (hr_mid : 2 * r < s_mid) (hsmidL : s_mid + r < periodL0 / 2)
    (hB_r : paramB * (2 * r) ^ 2 < 1) (hB_m : paramB * (r + s_mid / 2) ^ 2 < 1)
    (hB_s : paramB * s_mid ^ 2 ≤ 1)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t)
    (hM_U : ∀ u0 : ℝ, ∫ v in periodDom, P.F1 v * trigKernel p (v - u0) ≤ U)
    (ha_ge : a_mid ≤ T1 P r 0)
    (hchk1 : (3 / 2 : ℝ) * U / (1 - paramB * (2 * r) ^ 2) - a_mid ≤ a_mid * (1 - paramB * (2 * r) ^ 2))
    (hchk2 : U / (1 - paramB * (r + s_mid / 2) ^ 2) - a_mid ≤ a_mid * (1 - paramB * s_mid ^ 2))
    {u : ℝ} (hu_lo : r < |u|) (hu_hi : |u| ≤ s_mid) :
    T1 P r u ≤ T1 P r 0 * (1 - paramB * u ^ 2) := by
  have hsub_u : Set.Icc (u - r) (u + r) ⊆ periodDom := fun v hv =>
    ⟨by linarith [hv.1, (abs_le.mp hu_hi).1], by linarith [hv.2, (abs_le.mp hu_hi).2]⟩
  have hsub_0 : Set.Icc (-r) r ⊆ periodDom := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hTu_eq : T1 P r u = ∫ v in Set.Icc (u - r) (u + r), P.F1 v * tauR r (v - u) :=
    T1_eq_Icc P hr (by linarith)
  have hT0_eq : T1 P r 0 = ∫ v in Set.Icc (-r) r, P.F1 v * tauR r v := by
    simpa [zero_sub, zero_add, sub_zero] using T1_eq_Icc P (u := 0) hr (by rw [abs_zero]; linarith)
  have hK_meas : Measurable (fun v => trigKernel p (v - u / 2)) := by
    unfold trigKernel
    refine Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable
  have hK_int : IntegrableOn (fun v => P.F1 v * trigKernel p (v - u / 2)) periodDom := by
    have hbd : ∃ C : ℝ, ∀ t, |trigKernel p t| ≤ C := by
      refine ⟨∑ j ∈ Finset.range p.length, |p.getD j 0|, fun t => ?_⟩
      unfold trigKernel
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    obtain ⟨C, hC⟩ := hbd
    exact (P.F1_int.const_mul C).mono' (P.F1_meas.mul hK_meas).aestronglyMeasurable <| ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v)]; nlinarith [P.F1_nn v, hC (v - u / 2)]
  rcases le_or_gt (2 * r) |u| with hdisj | hov
  · exact lemma1_mid_dom_disj P hr hB_m hB_s hp_nn hp_quad hK_int (hM_U (u / 2)) ha_ge hchk2 hsub_0 hsub_u hT0_eq hTu_eq hdisj hu_hi
  · exact lemma1_mid_dom_ov P hr hB_r hp_nn hp_quad hK_int (hM_U (u / 2)) ha_ge hchk1 hsub_0 hsub_u hT0_eq hTu_eq hu_lo hov

theorem energy_lower_split_ge1 (P : DoubledDensity) {r b lv : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hrL : r < periodL0 - 1)
    (hb_pos : 0 < b) (hb_le : b ≤ 1 - Real.cos (freqX0 * r))
    (hr_pi : freqX0 * r ≤ Real.pi / 2)
    (hlv : 1 ≤ lv)
    {H_sub : ℝ → ℝ} (hHs_meas : Measurable H_sub)
    (hHs_nn : ∀ t, 0 ≤ H_sub t)
    (hHs_le : ∀ᵐ t ∂(volume.restrict (period2Dom \ Set.Ioc (-1) 1)), H_sub t ≤ P.H2 t) :
    let e := (4 / 3 : ℝ) * targetM * r
    let J := 1 - 2 * targetM + e - deltaHi / b
    let C1 := ∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)
    let S1 := ∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)
    let gap := period2Dom \ Set.Ioc (-1 : ℝ) 1
    J + (C1 ^ 2 + S1 ^ 2) / b ≤
      (∫ u in periodDom, P.F1 u * T1 P r u) -
      (∫ t in gap, H_sub t * tauPer r t) +
      (∫ t in gap, H_sub t * (1 - (lv / b) * (1 - Real.cos (freqX0 * t)))) +
      (lv - 1) * (P.phiGap / b) := by
  intro e J C1 S1 gap
  have hgap_m : MeasurableSet gap := period2Dom_meas.diff measurableSet_Ioc
  have hsub_core : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun t ht =>
    ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
  have h1mt_le : ∀ t : ℝ, 1 - tauPer r t ≤ (1 - Real.cos (freqX0 * t)) / b := fun t => by
    rw [le_div_iff₀ hb_pos]
    set w := wrap1 t
    have hcos_eq : Real.cos (freqX0 * t) = Real.cos (freqX0 * w) := by
      let k : ℤ := Int.ceil ((t - periodL0 / 2) / periodL0)
      have ht : t = w + (k : ℝ) * periodL0 := by dsimp only [w, wrap1]; linarith
      have hx : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
      rw [ht, mul_add, show freqX0 * ((k : ℝ) * periodL0) = (k : ℝ) * (2 * Real.pi) by rw [← mul_assoc, mul_comm freqX0, mul_assoc, hx]]
      exact Real.cos_add_int_mul_two_pi (freqX0 * w) k
    rw [hcos_eq]
    have hw_abs : |w| ≤ periodL0 / 2 := abs_wrap1_le t
    have hw_lt : |w| ≤ periodL0 - r := by linarith [periodL0_pos]
    have hcurv := one_sub_cos_ge_curv_min hr hr_pi (by positivity : 0 ≤ b / r ^ 2)
      (div_le_div_of_nonneg_right hb_le (sq_nonneg r)) hw_lt
    by_cases hwr : |w| ≤ r
    · have hsq : w ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg w]) hwr
      rw [min_eq_left hsq] at hcurv
      unfold tauPer; rw [tauR_eq_of_abs_le hr hwr]
      have : (1 - (1 - w ^ 2 / r ^ 2)) * b = (b / r ^ 2) * w ^ 2 := by ring
      linarith
    · push Not at hwr
      have hsq : r ^ 2 ≤ w ^ 2 := by rw [← sq_abs w]; exact sq_le_sq' (by linarith [abs_nonneg w]) hwr.le
      rw [min_eq_right hsq] at hcurv
      unfold tauPer; rw [tauR_eq_zero_of_abs_ge hr hwr.le, sub_zero, one_mul]
      have : (b / r ^ 2) * r ^ 2 = b := by field_simp [hr.ne']
      linarith
  have hI1_eq : ∫ u in periodDom, P.F1 u * T1 P r u = ∫ t in period2Dom, P.G2 t * tauPer r t := by
    rw [← energy_eq_integral_T1 P hr]
    have hm : Measurable (fun t => P.G2 t * tauPer r t) := P.G2_meas.mul (tauPer_meas r)
    have hp : Function.Periodic (fun t => P.G2 t * tauPer r t) period2L0 := fun t => by
      dsimp only; rw [P.G2_per t]
      have h2 : tauPer r (t + period2L0) = tauPer r t := by
        unfold period2L0; rw [show t + 2 * periodL0 = (t + periodL0) + periodL0 by ring, tauPer_per, tauPer_per]
      rw [h2]
    have hi : IntegrableOn (fun t => P.G2 t * tauPer r t) period2Dom :=
      P.G2_int.mono' hm.aestronglyMeasurable <| ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.G2_nn t), abs_of_nonneg (tauPer_nonneg r t)]
        nlinarith [P.G2_nn t, tauPer_le_one hr t]
    rw [(setIntegral_period2Dom_fold hm hp hi).2.2]
    refine setIntegral_congr_fun periodDom_meas fun t _ => ?_
    rw [tauPer_per r t]; unfold DoubledDensity.G1; ring
  have hW_int : IntegrableOn (fun t => targetM * win2 t * tauPer r t) period2Dom :=
    (integrableOn_const (C := (1 : ℝ)) (by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      ((measurable_const.mul win2_meas).mul (tauPer_meas r)).aestronglyMeasurable <| ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tauPer_nonneg r t)]
        have hm : |targetM| ≤ 1 := by unfold targetM; norm_num
        have hw : |win2 t| ≤ 1 := by unfold win2; split_ifs <;> norm_num
        have h1 : |targetM| * |win2 t| ≤ 1 := by nlinarith [abs_nonneg targetM, abs_nonneg (win2 t)]
        nlinarith [tauPer_nonneg r t, tauPer_le_one hr t]
  have hH_tau_int : IntegrableOn (fun t => P.H2 t * tauPer r t) period2Dom :=
    P.H2_int.mono' (P.H2_meas.mul (tauPer_meas r)).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg (tauPer_nonneg r t)]
      nlinarith [P.H2_nn t, tauPer_le_one hr t]
  have hW_eval : ∫ t in period2Dom, targetM * win2 t * tauPer r t = e := by
    have hsub_r : Set.Ioc (-r) r ⊆ period2Dom := fun t ht => ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_r]
    rw [setIntegral_union disjoint_sdiff_self_right (period2Dom_meas.diff measurableSet_Ioc)
      (hW_int.mono_set hsub_r) (hW_int.mono_set Set.sdiff_subset)]
    have hz : ∫ t in period2Dom \ Set.Ioc (-r) r, targetM * win2 t * tauPer r t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ⟨ht, hnot⟩ => by
        by_cases h1 : |t| ≤ 1
        ·
          have hab : r ≤ |wrap1 t| := by
            by_cases hd : t ∈ periodDom
            · rw [wrap1_eq_self hd]
              simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
              rcases hnot with hlo | hhi
              · rw [abs_of_nonpos (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            ·
              by_cases hpos : 0 < t
              · have hgt : periodL0 / 2 < t := by
                  simp only [periodDom, Set.mem_Ioc, not_and_or, not_lt, not_le] at hd
                  rcases hd with h | h
                  · linarith [periodL0_pos]
                  · exact h
                have hm : t - periodL0 ∈ periodDom := ⟨by linarith [hgt], by linarith [periodL0_gt_one, (abs_le.mp h1).2]⟩
                have hw : wrap1 t = t - periodL0 := by
                  conv_lhs => rw [show t = (t - periodL0) + periodL0 by ring]
                  rw [wrap1_periodic, wrap1_eq_self hm]
                rw [hw, abs_of_neg (by linarith [(abs_le.mp h1).2, periodL0_gt_one])]; linarith [(abs_le.mp h1).2]
              · push Not at hpos
                have hlt : t ≤ -periodL0 / 2 := by
                  simp only [periodDom, Set.mem_Ioc, not_and_or, not_lt, not_le] at hd
                  rcases hd with h | h
                  · exact h
                  · linarith [periodL0_pos]
                have hm : t + periodL0 ∈ periodDom := ⟨by linarith [periodL0_gt_one, (abs_le.mp h1).1], by linarith [hlt]⟩
                rw [← wrap1_periodic t, wrap1_eq_self hm, abs_of_pos (by linarith [(abs_le.mp h1).1, periodL0_gt_one])]
                linarith [(abs_le.mp h1).1]
          unfold tauPer; rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
        · rw [win2_eq_on_dom ht]; simp only [h1, ↓reduceIte, mul_zero, zero_mul]
    rw [hz, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hcongr : ∫ t in Set.Icc (-r) r, targetM * win2 t * tauPer r t = targetM * ∫ t in Set.Icc (-r) r, tauR r t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have ht_dom : t ∈ periodDom := ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
      have ht_dom2 : t ∈ period2Dom := ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [win2_eq_on_dom ht_dom2]; simp only [ht1, ↓reduceIte, mul_one]; rw [tauPer_eq_on_dom r ht_dom]
    rw [hcongr, integral_tauR_Icc hr]; dsimp only [e]; ring
  have hH2_mass : ∫ t in period2Dom, P.H2 t = 1 - 2 * targetM := by
    have hW_mass : ∫ t in period2Dom, targetM * win2 t = 2 * targetM := by
      have hWi : IntegrableOn (fun t => targetM * win2 t) period2Dom :=
        (integrableOn_const (C := (1 : ℝ)) (by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
          (measurable_const.mul win2_meas).aestronglyMeasurable <| ae_of_all _ fun t => by
            rw [Real.norm_eq_abs]; unfold targetM win2; split_ifs <;> norm_num
      have hsub_core_cc : Set.Icc (-1 : ℝ) 1 ⊆ period2Dom := fun t ht =>
        ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
      conv_lhs => rw [← Set.union_sdiff_cancel hsub_core_cc]
      rw [setIntegral_union disjoint_sdiff_self_right (period2Dom_meas.diff measurableSet_Icc)
        (hWi.mono_set hsub_core_cc) (hWi.mono_set Set.sdiff_subset)]
      have hz : ∫ t in period2Dom \ Set.Icc (-1 : ℝ) 1, targetM * win2 t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ⟨ht, hnot⟩ => by
          have hgt1 : ¬ |t| ≤ 1 := by
            simp only [Set.mem_Icc, not_and_or, not_le] at hnot
            intro h; rcases abs_le.mp h with ⟨h1, h2⟩
            rcases hnot with ha | hb
            · linarith
            · linarith
          rw [win2_eq_on_dom ht]; simp only [hgt1, ↓reduceIte, mul_zero]
      rw [hz, add_zero]
      have hc : ∫ t in Set.Icc (-1 : ℝ) 1, targetM * win2 t = ∫ _ in Set.Icc (-1 : ℝ) 1, targetM :=
        setIntegral_congr_fun measurableSet_Icc fun t ht => by
          rw [win2_eq_on_dom (hsub_core_cc ht)]; simp only [abs_le.mpr ⟨ht.1, ht.2⟩, ↓reduceIte, mul_one]
      rw [hc, setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
    have hG2_split : ∫ t in period2Dom, P.G2 t = (∫ t in period2Dom, targetM * win2 t) + (∫ t in period2Dom, P.H2 t) := by
      have hWi : IntegrableOn (fun t => targetM * win2 t) period2Dom :=
        (integrableOn_const (C := (1 : ℝ)) (by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
          (measurable_const.mul win2_meas).aestronglyMeasurable <| ae_of_all _ fun t => by
            rw [Real.norm_eq_abs]; unfold targetM win2; split_ifs <;> norm_num
      rw [← integral_add hWi P.H2_int]
      exact integral_congr_ae P.H2_ae_eq
    linarith [P.G2_one]
  have hI1_decomp : ∫ u in periodDom, P.F1 u * T1 P r u =
      1 - 2 * targetM + e - ∫ t in period2Dom, P.H2 t * (1 - tauPer r t) := by
    rw [hI1_eq]
    have hae : ∀ᵐ t ∂(volume.restrict period2Dom), P.G2 t * tauPer r t = targetM * win2 t * tauPer r t + P.H2 t * tauPer r t := by
      filter_upwards [P.H2_ae_eq] with t ht; rw [ht]; ring
    rw [integral_congr_ae hae, integral_add hW_int hH_tau_int, hW_eval]
    have h1 : ∫ t in period2Dom, P.H2 t * (1 - tauPer r t) = (∫ t in period2Dom, P.H2 t) - ∫ t in period2Dom, P.H2 t * tauPer r t := by
      rw [show (fun t => P.H2 t * (1 - tauPer r t)) = (fun t => P.H2 t - P.H2 t * tauPer r t) by ext t; ring,
        integral_sub P.H2_int hH_tau_int]
    linarith
  have hHs_int : IntegrableOn H_sub gap :=
    (P.H2_int.mono_set Set.sdiff_subset).mono' hHs_meas.aestronglyMeasurable (by
      filter_upwards [hHs_le] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hHs_nn t)]; exact ht)
  have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
    measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hHs_cos_int : IntegrableOn (fun t => H_sub t * (1 - Real.cos (freqX0 * t))) gap :=
    (hHs_int.const_mul 2).mono' (hHs_meas.mul hcos_m).aestronglyMeasurable <| ae_of_all _ fun t => by
      have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
      have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hHs_nn t), abs_of_nonneg h1]; nlinarith [hHs_nn t]
  have hHs_tau_int : IntegrableOn (fun t => H_sub t * tauPer r t) gap :=
    hHs_int.mono' (hHs_meas.mul (tauPer_meas r)).aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hHs_nn t), abs_of_nonneg (tauPer_nonneg r t)]
      nlinarith [hHs_nn t, tauPer_le_one hr t]
  have hH2_1mt_int : IntegrableOn (fun t => P.H2 t * (1 - tauPer r t)) period2Dom := by
    rw [show (fun t => P.H2 t * (1 - tauPer r t)) = (fun t => P.H2 t - P.H2 t * tauPer r t) by ext t; ring]
    exact P.H2_int.sub hH_tau_int
  have hH2_cos_int : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) period2Dom :=
    (P.H2_int.const_mul 2).mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <| ae_of_all _ fun t => by
      have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
      have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg h1]; nlinarith [P.H2_nn t]
  have hsplit_1mt : ∫ t in period2Dom, P.H2 t * (1 - tauPer r t) =
      (∫ t in Set.Ioc (-1 : ℝ) 1, P.H2 t * (1 - tauPer r t)) +
      (∫ t in gap, P.H2 t * (1 - tauPer r t)) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_core]
    exact setIntegral_union disjoint_sdiff_self_right hgap_m (hH2_1mt_int.mono_set hsub_core) (hH2_1mt_int.mono_set Set.sdiff_subset)
  have hcore_le : ∫ t in Set.Ioc (-1 : ℝ) 1, P.H2 t * (1 - tauPer r t) ≤ P.phiCore / b := by
    unfold DoubledDensity.phiCore; rw [← integral_div]
    exact setIntegral_mono_on (hH2_1mt_int.mono_set hsub_core) ((hH2_cos_int.mono_set hsub_core).div_const b) measurableSet_Ioc fun t _ => by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (h1mt_le t) (P.H2_nn t)
  have hgap_le : ∫ t in gap, P.H2 t * (1 - tauPer r t) ≤
      (∫ t in gap, H_sub t) - (∫ t in gap, H_sub t * tauPer r t) +
      (P.phiGap - ∫ t in gap, H_sub t * (1 - Real.cos (freqX0 * t))) / b := by
    have hrem : ∫ t in gap, (P.H2 t - H_sub t) * (1 - tauPer r t) ≤
        (P.phiGap - ∫ t in gap, H_sub t * (1 - Real.cos (freqX0 * t))) / b := by
      unfold DoubledDensity.phiGap
      rw [← integral_sub (hH2_cos_int.mono_set Set.sdiff_subset) hHs_cos_int, ← integral_div]
      have hL_int : IntegrableOn (fun t => (P.H2 t - H_sub t) * (1 - tauPer r t)) gap := by
        rw [show (fun t => (P.H2 t - H_sub t) * (1 - tauPer r t)) =
          (fun t => P.H2 t * (1 - tauPer r t) - (H_sub t - H_sub t * tauPer r t)) by ext t; ring]
        exact (hH2_1mt_int.mono_set Set.sdiff_subset).sub (hHs_int.sub hHs_tau_int)
      refine integral_mono_ae hL_int (((hH2_cos_int.mono_set Set.sdiff_subset).sub hHs_cos_int).div_const b) ?_
      filter_upwards [hHs_le] with t ht
      have h1 : P.H2 t * (1 - Real.cos (freqX0 * t)) - H_sub t * (1 - Real.cos (freqX0 * t)) =
          (P.H2 t - H_sub t) * (1 - Real.cos (freqX0 * t)) := by ring
      rw [h1, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h1mt_le t) (by linarith)
    have hsplit_Hs : ∫ t in gap, P.H2 t * (1 - tauPer r t) =
        (∫ t in gap, H_sub t) - (∫ t in gap, H_sub t * tauPer r t) +
        ∫ t in gap, (P.H2 t - H_sub t) * (1 - tauPer r t) := by
      have h1 : IntegrableOn (fun t => H_sub t - H_sub t * tauPer r t) gap := hHs_int.sub hHs_tau_int
      have h2 : IntegrableOn (fun t => (P.H2 t - H_sub t) * (1 - tauPer r t)) gap := by
        rw [show (fun t => (P.H2 t - H_sub t) * (1 - tauPer r t)) =
          (fun t => P.H2 t * (1 - tauPer r t) - (H_sub t - H_sub t * tauPer r t)) by ext t; ring]
        exact (hH2_1mt_int.mono_set Set.sdiff_subset).sub h1
      rw [← integral_sub hHs_int hHs_tau_int, ← integral_add h1 h2]
      congr 1; ext t; ring
    linarith
  set Φ_sub := ∫ t in gap, H_sub t * (1 - Real.cos (freqX0 * t))
  have hΦ_sub_le : Φ_sub ≤ P.phiGap := by
    unfold DoubledDensity.phiGap
    refine integral_mono_ae hHs_cos_int (hH2_cos_int.mono_set Set.sdiff_subset) ?_
    filter_upwards [hHs_le] with t ht
    exact mul_le_mul_of_nonneg_right ht (by linarith [Real.cos_le_one (freqX0 * t)])
  have hHs_pen : (∫ t in gap, H_sub t) - Φ_sub / b =
      (∫ t in gap, H_sub t * (1 - (lv / b) * (1 - Real.cos (freqX0 * t)))) + (lv - 1) * (Φ_sub / b) := by
    rw [show (fun t => H_sub t * (1 - (lv / b) * (1 - Real.cos (freqX0 * t)))) =
      (fun t => H_sub t - (lv / b) * (H_sub t * (1 - Real.cos (freqX0 * t)))) by ext t; ring,
      integral_sub hHs_int (hHs_cos_int.const_mul _), integral_const_mul]
    dsimp only [Φ_sub]; ring
  have hlv_le : (lv - 1) * (Φ_sub / b) ≤ (lv - 1) * (P.phiGap / b) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΦ_sub_le hb_pos.le) (by linarith)
  have hdef := P.fourier_deficit_split
  have hdhi := delta_le_deltaHi
  have htot_phi : (C1 ^ 2 + S1 ^ 2) / b + P.phiCore / b + P.phiGap / b ≤ deltaHi / b := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by dsimp only [C1, S1]; linarith) hb_pos.le
  have hdiv_sub : (P.phiGap - Φ_sub) / b = P.phiGap / b - Φ_sub / b := sub_div _ _ _
  dsimp only [J]
  linarith

theorem energy_lower_simple (P : DoubledDensity) {r b : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hrL : r < periodL0 - 1)
    (hb_pos : 0 < b) (hb_le : b ≤ 1 - Real.cos (freqX0 * r))
    (hr_pi : freqX0 * r ≤ Real.pi / 2) :
    let e := (4 / 3 : ℝ) * targetM * r
    let J := 1 - 2 * targetM + e - deltaHi / b
    let C1 := ∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)
    let S1 := ∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)
    J + (C1 ^ 2 + S1 ^ 2) / b ≤ ∫ u in periodDom, P.F1 u * T1 P r u := by
  have h := energy_lower_split_ge1 P hr hr1 hrL hb_pos hb_le hr_pi (lv := 1) le_rfl
    (H_sub := fun _ => 0) measurable_const (fun _ => le_rfl) (ae_of_all _ fun t => P.H2_nn t)
  simpa using h

theorem peak_ge_J (P : DoubledDensity) {r b : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hrL : r < periodL0 - 1)
    (hb_pos : 0 < b) (hb_le : b ≤ 1 - Real.cos (freqX0 * r))
    (hr_pi : freqX0 * r ≤ Real.pi / 2)
    (hmax : ∀ u : ℝ, T1 P r u ≤ T1 P r 0) :
    1 - 2 * targetM + (4 / 3 : ℝ) * targetM * r - deltaHi / b ≤ T1 P r 0 := by
  have hlo := energy_lower_simple P hr hr1 hrL hb_pos hb_le hr_pi
  have hhi : ∫ u in periodDom, P.F1 u * T1 P r u ≤ T1 P r 0 := by
    have hT_int : IntegrableOn (fun u => P.F1 u * T1 P r u) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul (T1_continuous P hr (by linarith [periodL0_gt_one])).measurable).aestronglyMeasurable <|
        ae_of_all _ fun u => by
          have hnn : 0 ≤ T1 P r u := integral_nonneg fun v => mul_nonneg (P.F1_nn v) (tauPer_nonneg r _)
          have hle1 : T1 P r u ≤ 1 := by
            calc T1 P r u ≤ ∫ v in periodDom, P.F1 v :=
                setIntegral_mono_on (P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
                  ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]; nlinarith [P.F1_nn v, tauPer_le_one hr (v - u)])
                  P.F1_int periodDom_meas fun v _ => mul_le_of_le_one_right (P.F1_nn v) (tauPer_le_one hr _)
              _ = 1 := P.F1_one
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u), abs_of_nonneg hnn]; nlinarith [P.F1_nn u]
    calc ∫ u in periodDom, P.F1 u * T1 P r u
        ≤ ∫ u in periodDom, P.F1 u * T1 P r 0 :=
          setIntegral_mono_on hT_int (P.F1_int.mul_const _) periodDom_meas fun u _ =>
            mul_le_mul_of_nonneg_left (hmax u) (P.F1_nn u)
      _ = T1 P r 0 := by rw [integral_mul_const, P.F1_one, one_mul]
  have hsq : 0 ≤ ((∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)) ^ 2 +
      (∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)) ^ 2) / b := by positivity
  linarith

end AutocorrelationC1c
