module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import AutocorrelationC1c.TrigCore

@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

noncomputable def period2L0 : ℝ := 2 * periodL0
noncomputable def periodDom : Set ℝ := Set.Ioc (-periodL0 / 2) (periodL0 / 2)
noncomputable def period2Dom : Set ℝ := Set.Ioc (-periodL0) periodL0

theorem period2L0_pos : 0 < period2L0 := by unfold period2L0; linarith [periodL0_pos]
theorem period2L0_gt_two : 2 < period2L0 := by unfold period2L0; exact two_mul_periodL0_gt_two
theorem periodDom_meas : MeasurableSet periodDom := measurableSet_Ioc
theorem period2Dom_meas : MeasurableSet period2Dom := measurableSet_Ioc

theorem measurable_int_ceil : Measurable (Int.ceil : ℝ → ℤ) :=
  measurable_to_countable' fun k => by
    rw [show (Int.ceil : ℝ → ℤ) ⁻¹' {k} = Set.Ioc ((k : ℝ) - 1) (k : ℝ) by ext x; simp]
    exact measurableSet_Ioc

noncomputable def wrap1 (t : ℝ) : ℝ :=
  t - (Int.ceil ((t - periodL0 / 2) / periodL0) : ℝ) * periodL0

noncomputable def wrap2 (t : ℝ) : ℝ :=
  t - (Int.ceil ((t - periodL0) / period2L0) : ℝ) * period2L0

theorem wrap1_meas : Measurable wrap1 :=
  measurable_id.sub
    ((measurable_from_top.comp (measurable_int_ceil.comp
      ((measurable_id.sub measurable_const).div_const periodL0))).mul measurable_const)

theorem wrap2_meas : Measurable wrap2 :=
  measurable_id.sub
    ((measurable_from_top.comp (measurable_int_ceil.comp
      ((measurable_id.sub measurable_const).div_const period2L0))).mul measurable_const)

theorem wrap1_mem (t : ℝ) : wrap1 t ∈ periodDom := by
  unfold wrap1 periodDom
  have hL := periodL0_pos
  have hm1 := mul_le_mul_of_nonneg_right (Int.le_ceil ((t - periodL0 / 2) / periodL0)) hL.le
  have hm2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((t - periodL0 / 2) / periodL0)) hL
  rw [div_mul_cancel₀ _ hL.ne'] at hm1
  rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hm2
  exact ⟨by linarith, by linarith⟩

theorem wrap2_mem (t : ℝ) : wrap2 t ∈ period2Dom := by
  unfold wrap2 period2Dom
  have hL := period2L0_pos
  have hm1 := mul_le_mul_of_nonneg_right (Int.le_ceil ((t - periodL0) / period2L0)) hL.le
  have hm2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((t - periodL0) / period2L0)) hL
  rw [div_mul_cancel₀ _ hL.ne'] at hm1
  rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hm2
  unfold period2L0 at hm1 hm2 ⊢
  exact ⟨by linarith, by linarith⟩

theorem wrap1_eq_self {t : ℝ} (ht : t ∈ periodDom) : wrap1 t = t := by
  unfold wrap1
  have hL := periodL0_pos
  have hc : Int.ceil ((t - periodL0 / 2) / periodL0) = 0 := by
    rw [Int.ceil_eq_iff]; exact ⟨by rw [lt_div_iff₀ hL]; linarith [ht.1], by rw [div_le_iff₀ hL]; linarith [ht.2]⟩
  rw [hc]; simp

theorem wrap2_eq_self {t : ℝ} (ht : t ∈ period2Dom) : wrap2 t = t := by
  unfold wrap2
  have hL := period2L0_pos
  have hc : Int.ceil ((t - periodL0) / period2L0) = 0 := by
    rw [Int.ceil_eq_iff]
    exact ⟨by rw [lt_div_iff₀ hL]; unfold period2L0; push_cast; linarith [ht.1],
           by rw [div_le_iff₀ hL]; unfold period2L0; push_cast; linarith [ht.2]⟩
  rw [hc]; simp

theorem wrap1_periodic : Function.Periodic wrap1 periodL0 := fun t => by
  unfold wrap1
  have hL := periodL0_pos.ne'
  rw [show (t + periodL0 - periodL0 / 2) / periodL0 = (t - periodL0 / 2) / periodL0 + 1 by field_simp [hL]; ring]
  have hceil : Int.ceil ((t - periodL0 / 2) / periodL0 + 1) = Int.ceil ((t - periodL0 / 2) / periodL0) + 1 := by
    rw [Int.ceil_eq_iff]; push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one ((t - periodL0 / 2) / periodL0)],
           by linarith [Int.le_ceil ((t - periodL0 / 2) / periodL0)]⟩
  rw [hceil]; push_cast; ring

theorem wrap2_periodic : Function.Periodic wrap2 period2L0 := fun t => by
  unfold wrap2
  have hL := period2L0_pos.ne'
  rw [show (t + period2L0 - periodL0) / period2L0 = (t - periodL0) / period2L0 + 1 by field_simp [hL]; ring]
  have hceil : Int.ceil ((t - periodL0) / period2L0 + 1) = Int.ceil ((t - periodL0) / period2L0) + 1 := by
    rw [Int.ceil_eq_iff]; push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one ((t - periodL0) / period2L0)],
           by linarith [Int.le_ceil ((t - periodL0) / period2L0)]⟩
  rw [hceil]; push_cast; ring

theorem wrap1_add_int (t : ℝ) (k : ℤ) : wrap1 (t + (k : ℝ) * periodL0) = wrap1 t := by
  simpa [zsmul_eq_mul] using wrap1_periodic.zsmul k t

theorem wrap2_add_int (t : ℝ) (k : ℤ) : wrap2 (t + (k : ℝ) * period2L0) = wrap2 t := by
  simpa [zsmul_eq_mul] using wrap2_periodic.zsmul k t

theorem abs_wrap1_le (t : ℝ) : |wrap1 t| ≤ periodL0 / 2 := by
  have hm := wrap1_mem t; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩

theorem abs_wrap2_le (t : ℝ) : |wrap2 t| ≤ periodL0 := by
  have hm := wrap2_mem t; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩

theorem abs_wrap1_le_abs (t : ℝ) : |wrap1 t| ≤ |t| := by
  by_cases h : |t| ≤ periodL0 / 2
  · by_cases hneg : t = -periodL0 / 2
    · rw [hneg]
      have h1 : wrap1 (-periodL0 / 2) = periodL0 / 2 := by
        rw [← wrap1_add_int (-periodL0 / 2) 1, show -periodL0 / 2 + ((1 : ℤ) : ℝ) * periodL0 = periodL0 / 2 by push_cast; ring]
        exact wrap1_eq_self ⟨by linarith [periodL0_pos], le_rfl⟩
      rw [h1, abs_of_pos (by linarith [periodL0_pos]), abs_of_neg (by linarith [periodL0_pos])]; linarith
    · have hle := abs_le.mp h
      rw [wrap1_eq_self ⟨lt_of_le_of_ne (by linarith [hle.1]) (Ne.symm hneg), hle.2⟩]
  · exact le_trans (abs_wrap1_le t) (le_of_not_ge h)

theorem abs_wrap2_le_abs (t : ℝ) : |wrap2 t| ≤ |t| := by
  by_cases h : |t| ≤ periodL0
  · by_cases hneg : t = -periodL0
    · rw [hneg]
      have h1 : wrap2 (-periodL0) = periodL0 := by
        rw [← wrap2_add_int (-periodL0) 1, show -periodL0 + ((1 : ℤ) : ℝ) * period2L0 = periodL0 by unfold period2L0; push_cast; ring]
        exact wrap2_eq_self ⟨by linarith [periodL0_pos], le_rfl⟩
      rw [h1, abs_of_pos periodL0_pos, abs_of_neg (by linarith [periodL0_pos])]; linarith
    · have hle := abs_le.mp h
      rw [wrap2_eq_self ⟨lt_of_le_of_ne hle.1 (Ne.symm hneg), hle.2⟩]
  · exact le_trans (abs_wrap2_le t) (le_of_not_ge h)

theorem abs_wrap1_neg (t : ℝ) : |wrap1 (-t)| = |wrap1 t| := by
  by_cases h : wrap1 t = periodL0 / 2
  · have h1 : wrap1 (-t) = periodL0 / 2 := by
      let k : ℤ := Int.ceil ((t - periodL0 / 2) / periodL0)
      have ht : t = periodL0 / 2 + (k : ℝ) * periodL0 := by unfold wrap1 at h; dsimp only [k]; linarith
      rw [ht, show -(periodL0 / 2 + (k : ℝ) * periodL0) = periodL0 / 2 + (((-k - 1 : ℤ) : ℝ)) * periodL0 by push_cast; ring,
        wrap1_add_int, wrap1_eq_self ⟨by linarith [periodL0_pos], le_rfl⟩]
    rw [h, h1]
  · have hm := wrap1_mem t
    have hlt : wrap1 t < periodL0 / 2 := lt_of_le_of_ne hm.2 h
    have hneg_mem : -wrap1 t ∈ periodDom := ⟨by linarith, by linarith [hm.1]⟩
    let k : ℤ := Int.ceil ((t - periodL0 / 2) / periodL0)
    have ht : -t = -wrap1 t + ((-k : ℤ) : ℝ) * periodL0 := by unfold wrap1; dsimp only [k]; push_cast; ring
    rw [ht, wrap1_add_int, wrap1_eq_self hneg_mem, abs_neg]

theorem abs_wrap2_neg (t : ℝ) : |wrap2 (-t)| = |wrap2 t| := by
  by_cases h : wrap2 t = periodL0
  · have h1 : wrap2 (-t) = periodL0 := by
      let k : ℤ := Int.ceil ((t - periodL0) / period2L0)
      have ht : t = periodL0 + (k : ℝ) * period2L0 := by unfold wrap2 at h; dsimp only [k]; linarith
      rw [ht, show -(periodL0 + (k : ℝ) * period2L0) = periodL0 + (((-k - 1 : ℤ) : ℝ)) * period2L0 by unfold period2L0; push_cast; ring,
        wrap2_add_int, wrap2_eq_self ⟨by linarith [periodL0_pos], le_rfl⟩]
    rw [h, h1]
  · have hm := wrap2_mem t
    have hlt : wrap2 t < periodL0 := lt_of_le_of_ne hm.2 h
    have hneg_mem : -wrap2 t ∈ period2Dom := ⟨by linarith, by linarith [hm.1]⟩
    let k : ℤ := Int.ceil ((t - periodL0) / period2L0)
    have ht : -t = -wrap2 t + ((-k : ℤ) : ℝ) * period2L0 := by unfold wrap2; dsimp only [k]; push_cast; ring
    rw [ht, wrap2_add_int, wrap2_eq_self hneg_mem, abs_neg]

noncomputable def win2 (t : ℝ) : ℝ :=
  if |wrap2 t| ≤ 1 then 1 else 0

theorem win2_meas : Measurable win2 :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp wrap2_meas) measurable_const)
    measurable_const measurable_const

theorem win2_periodic : Function.Periodic win2 period2L0 := fun t => by
  unfold win2; rw [wrap2_periodic t]

theorem win2_even (t : ℝ) : win2 (-t) = win2 t := by
  unfold win2; rw [abs_wrap2_neg]

theorem win2_eq_on_dom {t : ℝ} (ht : t ∈ period2Dom) :
    win2 t = if |t| ≤ 1 then 1 else 0 := by
  unfold win2; rw [wrap2_eq_self ht]

noncomputable def doubleWindow (t : ℝ) : ℝ :=
  if |wrap1 t| < periodL0 - 1 then 1 else 2

theorem doubleWindow_meas : Measurable doubleWindow :=
  Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp wrap1_meas) measurable_const)
    measurable_const measurable_const

theorem doubleWindow_periodic : Function.Periodic doubleWindow periodL0 := fun t => by
  unfold doubleWindow; rw [wrap1_periodic t]

theorem doubleWindow_even (t : ℝ) : doubleWindow (-t) = doubleWindow t := by
  unfold doubleWindow; rw [abs_wrap1_neg]

theorem doubleWindow_eq_win2_sum {t : ℝ} (ht : t ∈ periodDom) :
    doubleWindow t = win2 t + win2 (t + periodL0) := by
  have hL1 := periodL0_gt_one
  have hL2 := periodL0_lt_two
  have ht2 : t ∈ period2Dom := ⟨by linarith [ht.1, periodL0_pos], by linarith [ht.2, periodL0_pos]⟩
  have habs_le1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hw0 : win2 t = 1 := by rw [win2_eq_on_dom ht2]; simp [habs_le1]
  have hw1 : win2 (t + periodL0) = if |t| < periodL0 - 1 then 0 else 1 := by
    by_cases ht0 : 0 < t
    · have hmem : t - periodL0 ∈ period2Dom := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hwrap : wrap2 (t + periodL0) = t - periodL0 := by
        rw [show t + periodL0 = (t - periodL0) + ((1 : ℤ) : ℝ) * period2L0 by unfold period2L0; push_cast; ring,
          wrap2_add_int, wrap2_eq_self hmem]
      unfold win2; rw [hwrap, abs_of_neg (by linarith [ht.2]), abs_of_pos ht0]
      split_ifs with h1 h2 <;> try rfl
      · linarith
      · linarith
    · have ht_le0 : t ≤ 0 := le_of_not_gt ht0
      have hmem : t + periodL0 ∈ period2Dom := ⟨by linarith [ht.1, periodL0_pos], by linarith [ht.2]⟩
      rw [win2_eq_on_dom hmem, abs_of_pos (by linarith [ht.1, periodL0_pos]), abs_of_nonpos ht_le0]
      split_ifs with h1 h2 <;> try rfl
      · linarith
      · linarith
  unfold doubleWindow; rw [wrap1_eq_self ht, hw0, hw1]; split_ifs <;> norm_num

theorem setLIntegral_Ioc_periodic_shift {P : ℝ} (hP : 0 < P) {g : ℝ → ENNReal}
    (hg_meas : Measurable g) (hg_per : Function.Periodic g P) (c : ℝ) :
    ∫⁻ u in Set.Ioc (-P / 2) (P / 2), g (u + c) = ∫⁻ u in Set.Ioc (-P / 2) (P / 2), g u := by
  let k : ℤ := Int.floor (c / P)
  let r : ℝ := c - (k : ℝ) * P
  have hr0 : 0 ≤ r := by
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (c / P)) hP.le
    rw [div_mul_cancel₀ _ hP.ne'] at hfl; dsimp only [r, k]; linarith
  have hrP : r < P := by
    have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (c / P)) hP
    rw [div_mul_cancel₀ _ hP.ne'] at hfl; dsimp only [r, k]; linarith
  have hshift : ∀ u, g (u + c) = g (u + r) := fun u => by
    rw [show u + c = (u + r) + k • P by dsimp only [r]; simp [zsmul_eq_mul]; ring, hg_per.zsmul k]
  simp_rw [hshift]
  let a : ℝ := -P / 2
  let b : ℝ := P / 2
  have hsplit1 : Set.Ioc a b = Set.Ioc a (b - r) ∪ Set.Ioc (b - r) b :=
    (Set.Ioc_union_Ioc_eq_Ioc (show a ≤ b - r by dsimp only [a, b]; linarith [hrP]) (sub_le_self b hr0)).symm
  have hsplit2 : Set.Ioc a b = Set.Ioc a (a + r) ∪ Set.Ioc (a + r) b :=
    (Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right hr0) (show a + r ≤ b by dsimp only [a, b]; linarith [hrP])).symm
  have hsub : ∀ p q s : ℝ, ∫⁻ u in Set.Ioc p q, g (u + s) = ∫⁻ x in Set.Ioc (p + s) (q + s), g x := by
    intro p q s
    have hpre : (fun u => u + s) ⁻¹' Set.Ioc (p + s) (q + s) = Set.Ioc p q := by ext u; simp [Set.mem_Ioc]
    rw [← hpre, ← MeasureTheory.setLIntegral_map measurableSet_Ioc hg_meas (measurable_add_const s),
      (measurePreserving_add_right volume s).map_eq]
  change ∫⁻ u in Set.Ioc a b, g (u + r) = ∫⁻ u in Set.Ioc a b, g u
  conv_lhs => rw [hsplit1]
  rw [lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), hsub a (b - r) r, hsub (b - r) b r]
  have heq2 : ∫⁻ x in Set.Ioc b (b + r), g x = ∫⁻ x in Set.Ioc a (a + r), g x := by
    have hsubP := hsub a (a + r) P
    rw [show a + P = b by dsimp only [a, b]; ring,
      show a + r + P = b + r by dsimp only [a, b]; ring] at hsubP
    rw [← hsubP]; congr 1; ext x; exact hg_per x
  rw [show b - r + r = b by ring, heq2, add_comm,
    ← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), ← hsplit2]

theorem setLIntegral_period2Dom_shift {g : ℝ → ENNReal} (hg_meas : Measurable g)
    (hg_per : Function.Periodic g period2L0) (c : ℝ) :
    ∫⁻ u in period2Dom, g (u + c) = ∫⁻ u in period2Dom, g u := by
  have hdom : period2Dom = Set.Ioc (-period2L0 / 2) (period2L0 / 2) := by
    unfold period2Dom period2L0; congr 1 <;> ring
  rw [hdom]
  exact setLIntegral_Ioc_periodic_shift period2L0_pos hg_meas hg_per c

theorem setLIntegral_periodDom_shift {g : ℝ → ENNReal} (hg_meas : Measurable g)
    (hg_per : Function.Periodic g periodL0) (c : ℝ) :
    ∫⁻ u in periodDom, g (u + c) = ∫⁻ u in periodDom, g u :=
  setLIntegral_Ioc_periodic_shift periodL0_pos hg_meas hg_per c

theorem setIntegral_Ioc_periodic_shift_nonneg {P : ℝ} (hP : 0 < P) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u) (hg_per : Function.Periodic g P)
    (hg_int : IntegrableOn g (Set.Ioc (-P / 2) (P / 2))) (c : ℝ) :
    IntegrableOn (fun u => g (u + c)) (Set.Ioc (-P / 2) (P / 2)) ∧
    ∫ u in Set.Ioc (-P / 2) (P / 2), g (u + c) = ∫ u in Set.Ioc (-P / 2) (P / 2), g u := by
  have hmeas_c : Measurable (fun u => g (u + c)) := hg_meas.comp (measurable_id.add measurable_const)
  have hm_of : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hg_meas
  have hlin := setLIntegral_Ioc_periodic_shift hP hm_of (fun u => by dsimp only; rw [hg_per u]) c
  have hfin : ∫⁻ u in Set.Ioc (-P / 2) (P / 2), ENNReal.ofReal (g u) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun u => by rw [Real.eNorm_eq_ofReal (hg_nn u)]) hg_int.2
  have hint_c : IntegrableOn (fun u => g (u + c)) (Set.Ioc (-P / 2) (P / 2)) :=
    ⟨hmeas_c.aestronglyMeasurable, by
      show ∫⁻ u in Set.Ioc (-P / 2) (P / 2), ‖g (u + c)‖ₑ < ⊤
      rw [show (fun u => ‖g (u + c)‖ₑ) = (fun u => ENNReal.ofReal (g (u + c))) by
        ext u; exact Real.eNorm_eq_ofReal (hg_nn _), hlin]
      exact hfin⟩
  exact ⟨hint_c, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => hg_nn (u + c)) hmeas_c.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => hg_nn u) hg_meas.aestronglyMeasurable, hlin]⟩

theorem setIntegral_Ioc_periodic_shift {P : ℝ} (hP : 0 < P) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_per : Function.Periodic g P)
    (hg_int : IntegrableOn g (Set.Ioc (-P / 2) (P / 2))) (c : ℝ) :
    IntegrableOn (fun u => g (u + c)) (Set.Ioc (-P / 2) (P / 2)) ∧
    ∫ u in Set.Ioc (-P / 2) (P / 2), g (u + c) = ∫ u in Set.Ioc (-P / 2) (P / 2), g u := by
  let gp : ℝ → ℝ := fun u => max 0 (g u)
  let gn : ℝ → ℝ := fun u => max 0 (-g u)
  have hgp_m : Measurable gp := measurable_const.max hg_meas
  have hgn_m : Measurable gn := measurable_const.max hg_meas.neg
  have hgp_int : IntegrableOn gp (Set.Ioc (-P / 2) (P / 2)) :=
    hg_int.norm.mono' hgp_m.aestronglyMeasurable <| ae_of_all _ fun u => by
      dsimp only [gp]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
  have hgn_int : IntegrableOn gn (Set.Ioc (-P / 2) (P / 2)) :=
    hg_int.norm.mono' hgn_m.aestronglyMeasurable <| ae_of_all _ fun u => by
      dsimp only [gn]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le (abs_nonneg _) (neg_le_abs _)
  have hp := setIntegral_Ioc_periodic_shift_nonneg hP hgp_m (fun _ => le_max_left 0 _)
    (fun u => by dsimp only [gp]; rw [hg_per u]) hgp_int c
  have hn := setIntegral_Ioc_periodic_shift_nonneg hP hgn_m (fun _ => le_max_left 0 _)
    (fun u => by dsimp only [gn]; rw [hg_per u]) hgn_int c
  have hdec : ∀ x : ℝ, g x = gp x - gn x := fun x => by
    dsimp only [gp, gn]; by_cases h : 0 ≤ g x
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left (le_of_not_ge h), max_eq_right (by linarith)]; ring
  refine ⟨by rw [show (fun u => g (u + c)) = (fun u => gp (u + c) - gn (u + c)) by ext u; exact hdec _]; exact hp.1.sub hn.1, ?_⟩
  conv_lhs => rw [show (fun u => g (u + c)) = (fun u => gp (u + c) - gn (u + c)) by ext u; exact hdec _]
  conv_rhs => rw [show g = (fun u => gp u - gn u) by ext u; exact hdec _]
  rw [integral_sub hp.1 hn.1, integral_sub hgp_int hgn_int, hp.2, hn.2]

theorem setIntegral_period2Dom_shift {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_per : Function.Periodic g period2L0) (hg_int : IntegrableOn g period2Dom) (c : ℝ) :
    IntegrableOn (fun u => g (u + c)) period2Dom ∧
    ∫ u in period2Dom, g (u + c) = ∫ u in period2Dom, g u := by
  have hdom : period2Dom = Set.Ioc (-period2L0 / 2) (period2L0 / 2) := by
    unfold period2Dom period2L0; congr 1 <;> ring
  rw [hdom] at hg_int ⊢
  exact setIntegral_Ioc_periodic_shift period2L0_pos hg_meas hg_per hg_int c

theorem setIntegral_periodDom_shift {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_per : Function.Periodic g periodL0) (hg_int : IntegrableOn g periodDom) (c : ℝ) :
    IntegrableOn (fun u => g (u + c)) periodDom ∧
    ∫ u in periodDom, g (u + c) = ∫ u in periodDom, g u :=
  setIntegral_Ioc_periodic_shift periodL0_pos hg_meas hg_per hg_int c

theorem setIntegral_period2Dom_fold {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_per : Function.Periodic g period2L0) (hg_int : IntegrableOn g period2Dom) :
    IntegrableOn g periodDom ∧
    IntegrableOn (fun u => g (u + periodL0)) periodDom ∧
    ∫ u in period2Dom, g u = ∫ u in periodDom, (g u + g (u + periodL0)) := by
  have hL := periodL0_pos
  have hsub_mid : periodDom ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_mid : IntegrableOn g periodDom := hg_int.mono_set hsub_mid
  have hsh := setIntegral_period2Dom_shift hg_meas hg_per hg_int periodL0
  have hint_sh : IntegrableOn (fun u => g (u + periodL0)) periodDom := hsh.1.mono_set hsub_mid
  have hsplit : period2Dom = (Set.Ioc (-periodL0) (-periodL0 / 2) ∪ periodDom) ∪ Set.Ioc (periodL0 / 2) periodL0 := by
    unfold period2Dom periodDom
    rw [Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith), Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hsubL : Set.Ioc (-periodL0) (-periodL0 / 2) ⊆ period2Dom := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsubR : Set.Ioc (periodL0 / 2) periodL0 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hL_eq : ∫ x in Set.Ioc (-periodL0) (-periodL0 / 2), g x = ∫ u in Set.Ioc (0 : ℝ) (periodL0 / 2), g (u + periodL0) := by
    have hpre : (fun u => u - periodL0) ⁻¹' Set.Ioc (-periodL0) (-periodL0 / 2) = Set.Ioc (0 : ℝ) (periodL0 / 2) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have hmp := (measurePreserving_sub_right volume periodL0).setIntegral_preimage_emb (measurableEmbedding_subRight periodL0) g (Set.Ioc (-periodL0) (-periodL0 / 2))
    rw [hpre] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    have hp := hg_per (u - periodL0)
    rw [show u - periodL0 + period2L0 = u + periodL0 by unfold period2L0; ring] at hp
    exact hp.symm
  have hR_eq : ∫ x in Set.Ioc (periodL0 / 2) periodL0, g x = ∫ u in Set.Ioc (-periodL0 / 2) (0 : ℝ), g (u + periodL0) := by
    have hpre : (fun u => u + periodL0) ⁻¹' Set.Ioc (periodL0 / 2) periodL0 = Set.Ioc (-periodL0 / 2) (0 : ℝ) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have hmp := (measurePreserving_add_right volume periodL0).setIntegral_preimage_emb (measurableEmbedding_addRight periodL0) g (Set.Ioc (periodL0 / 2) periodL0)
    rw [hpre] at hmp
    exact hmp.symm
  have hsh_split : ∫ u in periodDom, g (u + periodL0) =
      (∫ u in Set.Ioc (-periodL0 / 2) (0 : ℝ), g (u + periodL0)) +
      (∫ u in Set.Ioc (0 : ℝ) (periodL0 / 2), g (u + periodL0)) := by
    have hsp : periodDom = Set.Ioc (-periodL0 / 2) 0 ∪ Set.Ioc 0 (periodL0 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    conv_lhs => rw [hsp]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_sh.mono_set (by rw [hsp]; exact Set.subset_union_left))
      (hint_sh.mono_set (by rw [hsp]; exact Set.subset_union_right))
  refine ⟨hint_mid, hint_sh, ?_⟩
  have hdisj1 : Disjoint (Set.Ioc (-periodL0) (-periodL0 / 2)) periodDom :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hdisj2 : Disjoint (Set.Ioc (-periodL0) (-periodL0 / 2) ∪ periodDom) (Set.Ioc (periodL0 / 2) periodL0) := by
    rw [Set.disjoint_union_left]
    exact ⟨Set.Ioc_disjoint_Ioc_of_le (by linarith), Set.Ioc_disjoint_Ioc_of_le le_rfl⟩
  have htot : ∫ u in period2Dom, g u =
      ((∫ u in Set.Ioc (-periodL0) (-periodL0 / 2), g u) + (∫ u in periodDom, g u)) +
      (∫ u in Set.Ioc (periodL0 / 2) periodL0, g u) := by
    conv_lhs => rw [hsplit]
    rw [setIntegral_union hdisj2 measurableSet_Ioc
        ((hg_int.mono_set hsubL).union hint_mid) (hg_int.mono_set hsubR),
      setIntegral_union hdisj1 measurableSet_Ioc (hg_int.mono_set hsubL) hint_mid]
  rw [htot, hL_eq, hR_eq, integral_add hint_mid hint_sh, hsh_split]; ring

theorem win2_ae_eq_zero_left :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (-periodL0) (-1 : ℝ))), win2 t = 0 := by
  have hne : ∀ᵐ t ∂volume, t ≠ (-1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htne
  have ht2 : t ∈ period2Dom := ⟨ht.1, by linarith [ht.2, periodL0_gt_one]⟩
  rw [win2_eq_on_dom ht2]
  have hlt : t < -1 := lt_of_le_of_ne ht.2 htne
  have hgt : 1 < |t| := by rw [abs_of_neg (by linarith)]; linarith
  simp [not_le_of_gt hgt]

theorem win2_eq_one_mid :
    Set.EqOn win2 (fun _ => (1 : ℝ)) (Set.Ioc (-1 : ℝ) 1) := by
  intro t ht
  have ht2 : t ∈ period2Dom := ⟨by linarith [ht.1, periodL0_gt_one], by linarith [ht.2, periodL0_gt_one]⟩
  rw [win2_eq_on_dom ht2]
  have hle : |t| ≤ 1 := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
  simp [hle]

theorem win2_eq_zero_right :
    Set.EqOn win2 (fun _ => (0 : ℝ)) (Set.Ioc (1 : ℝ) periodL0) := by
  intro t ht
  have ht2 : t ∈ period2Dom := ⟨by linarith [ht.1, periodL0_gt_one], ht.2⟩
  rw [win2_eq_on_dom ht2]
  have hgt : 1 < |t| := by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1
  simp [not_le_of_gt hgt]

theorem integral_win2 : ∫ t in period2Dom, win2 t = 2 := by
  have hL1 := periodL0_gt_one
  have hsplit : period2Dom = (Set.Ioc (-periodL0) (-1) ∪ Set.Ioc (-1) 1) ∪ Set.Ioc 1 periodL0 := by
    unfold period2Dom
    rw [Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith), Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hint : IntegrableOn win2 period2Dom := by
    have hfin : volume period2Dom ≠ ⊤ := by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    exact (integrableOn_const (C := (1 : ℝ)) hfin).mono' win2_meas.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; unfold win2; split_ifs <;> norm_num)
  have hsub1 : Set.Ioc (-periodL0) (-1) ⊆ period2Dom := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub2 : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub3 : Set.Ioc 1 periodL0 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hdisj1 : Disjoint (Set.Ioc (-periodL0) (-1 : ℝ)) (Set.Ioc (-1) 1) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hdisj2 : Disjoint (Set.Ioc (-periodL0) (-1 : ℝ) ∪ Set.Ioc (-1) 1) (Set.Ioc 1 periodL0) := by
    rw [Set.disjoint_union_left]
    exact ⟨Set.Ioc_disjoint_Ioc_of_le (by linarith), Set.Ioc_disjoint_Ioc_of_le le_rfl⟩
  have h1 : ∫ t in Set.Ioc (-periodL0) (-1 : ℝ), win2 t = 0 := by
    rw [integral_congr_ae win2_ae_eq_zero_left, integral_zero]
  have h2 : ∫ t in Set.Ioc (-1 : ℝ) 1, win2 t = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc win2_eq_one_mid, setIntegral_const,
      Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
  have h3 : ∫ t in Set.Ioc (1 : ℝ) periodL0, win2 t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc win2_eq_zero_right, integral_zero]
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj2 measurableSet_Ioc ((hint.mono_set hsub1).union (hint.mono_set hsub2)) (hint.mono_set hsub3),
    setIntegral_union hdisj1 measurableSet_Ioc (hint.mono_set hsub1) (hint.mono_set hsub2), h1, h2, h3]
  ring

theorem integral_win2_cos (j : Nat) (hj : 1 ≤ j) :
    ∫ t in period2Dom, win2 t * Real.cos ((j : ℝ) * freqX0 * t) =
      2 * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) := by
  have hL1 := periodL0_gt_one
  have hjx : 0 < (j : ℝ) * freqX0 := mul_pos (by exact_mod_cast (by omega : 0 < j)) freqX0_pos
  have hsplit : period2Dom = (Set.Ioc (-periodL0) (-1) ∪ Set.Ioc (-1) 1) ∪ Set.Ioc 1 periodL0 := by
    unfold period2Dom
    rw [Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith), Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hcm : Measurable (fun t => Real.cos ((j : ℝ) * freqX0 * t)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hint : IntegrableOn (fun t => win2 t * Real.cos ((j : ℝ) * freqX0 * t)) period2Dom := by
    have hfin : volume period2Dom ≠ ⊤ := by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    exact (integrableOn_const (C := (1 : ℝ)) hfin).mono' (win2_meas.mul hcm).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul]
        have hw : |win2 t| ≤ 1 := by unfold win2; split_ifs <;> norm_num
        nlinarith [abs_nonneg (win2 t), abs_nonneg (Real.cos ((j : ℝ) * freqX0 * t)), Real.abs_cos_le_one ((j : ℝ) * freqX0 * t)])
  have hsub1 : Set.Ioc (-periodL0) (-1) ⊆ period2Dom := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub2 : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub3 : Set.Ioc 1 periodL0 ⊆ period2Dom := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hdisj1 : Disjoint (Set.Ioc (-periodL0) (-1 : ℝ)) (Set.Ioc (-1) 1) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hdisj2 : Disjoint (Set.Ioc (-periodL0) (-1 : ℝ) ∪ Set.Ioc (-1) 1) (Set.Ioc 1 periodL0) := by
    rw [Set.disjoint_union_left]
    exact ⟨Set.Ioc_disjoint_Ioc_of_le (by linarith), Set.Ioc_disjoint_Ioc_of_le le_rfl⟩
  have h1 : ∫ t in Set.Ioc (-periodL0) (-1 : ℝ), win2 t * Real.cos ((j : ℝ) * freqX0 * t) = 0 := by
    rw [integral_congr_ae (by filter_upwards [win2_ae_eq_zero_left] with t ht; rw [ht, zero_mul]), integral_zero]
  have h3 : ∫ t in Set.Ioc (1 : ℝ) periodL0, win2 t * Real.cos ((j : ℝ) * freqX0 * t) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
      (fun t ht => by dsimp only; rw [win2_eq_zero_right ht, zero_mul]), integral_zero]
  have h2 : ∫ t in Set.Ioc (-1 : ℝ) 1, win2 t * Real.cos ((j : ℝ) * freqX0 * t) =
      2 * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t => Real.cos ((j : ℝ) * freqX0 * t))
      (fun t ht => by dsimp only; rw [win2_eq_one_mid ht, one_mul]),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.sin ((j : ℝ) * freqX0 * t) / ((j : ℝ) * freqX0))
      (f' := fun t => Real.cos ((j : ℝ) * freqX0 * t))
      (fun t _ => (((Real.hasDerivAt_sin ((j : ℝ) * freqX0 * t)).comp t
          ((hasDerivAt_id t).const_mul ((j : ℝ) * freqX0))).div_const ((j : ℝ) * freqX0)).congr_deriv
        (by field_simp [freqX0_pos.ne', hjx.ne']))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1)
    rw [hftc, mul_one, mul_neg, mul_one, Real.sin_neg]; ring
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj2 measurableSet_Ioc ((hint.mono_set hsub1).union (hint.mono_set hsub2)) (hint.mono_set hsub3),
    setIntegral_union hdisj1 measurableSet_Ioc (hint.mono_set hsub1) (hint.mono_set hsub2), h1, h2, h3]
  ring

structure DoubledDensity where
  F2 : ℝ → ℝ
  G2 : ℝ → ℝ
  H2 : ℝ → ℝ
  F2_meas : Measurable F2
  F2_nn : ∀ u, 0 ≤ F2 u
  F2_per : Function.Periodic F2 period2L0
  F2_int : IntegrableOn F2 period2Dom
  F2_one : ∫ u in period2Dom, F2 u = 1
  G2_meas : Measurable G2
  G2_nn : ∀ t, 0 ≤ G2 t
  G2_per : Function.Periodic G2 period2L0
  G2_even : ∀ t, G2 (-t) = G2 t
  G2_int : IntegrableOn G2 period2Dom
  G2_one : ∫ t in period2Dom, G2 t = 1
  H2_meas : Measurable H2
  H2_nn : ∀ t, 0 ≤ H2 t
  H2_per : Function.Periodic H2 period2L0
  H2_even : ∀ t, H2 (-t) = H2 t
  H2_int : IntegrableOn H2 period2Dom
  H2_ae_eq : ∀ᵐ t ∂(volume.restrict period2Dom), G2 t = targetM * win2 t + H2 t
  bilinear_corr2 : ∀ ψ : ℝ → ℝ, Measurable ψ → Function.Periodic ψ period2L0 →
    (∃ C : ℝ, ∀ t, |ψ t| ≤ C) →
    ∫ t in period2Dom, G2 t * ψ t =
      ∫ u in period2Dom, F2 u * (∫ v in period2Dom, F2 v * ψ (v - u))

namespace DoubledDensity

noncomputable def F1 (P : DoubledDensity) (u : ℝ) : ℝ := P.F2 u + P.F2 (u + periodL0)
noncomputable def G1 (P : DoubledDensity) (t : ℝ) : ℝ := P.G2 t + P.G2 (t + periodL0)
noncomputable def H1 (P : DoubledDensity) (t : ℝ) : ℝ := P.H2 t + P.H2 (t + periodL0)

theorem F1_meas (P : DoubledDensity) : Measurable P.F1 :=
  P.F2_meas.add (P.F2_meas.comp (measurable_id.add measurable_const))

theorem G1_meas (P : DoubledDensity) : Measurable P.G1 :=
  P.G2_meas.add (P.G2_meas.comp (measurable_id.add measurable_const))

theorem H1_meas (P : DoubledDensity) : Measurable P.H1 :=
  P.H2_meas.add (P.H2_meas.comp (measurable_id.add measurable_const))

theorem F1_nn (P : DoubledDensity) (u : ℝ) : 0 ≤ P.F1 u := add_nonneg (P.F2_nn u) (P.F2_nn _)
theorem G1_nn (P : DoubledDensity) (t : ℝ) : 0 ≤ P.G1 t := add_nonneg (P.G2_nn t) (P.G2_nn _)
theorem H1_nn (P : DoubledDensity) (t : ℝ) : 0 ≤ P.H1 t := add_nonneg (P.H2_nn t) (P.H2_nn _)

theorem F1_per (P : DoubledDensity) : Function.Periodic P.F1 periodL0 := fun u => by
  unfold F1
  have hp := P.F2_per u
  rw [show u + periodL0 + periodL0 = u + period2L0 by unfold period2L0; ring, hp, add_comm]

theorem G1_per (P : DoubledDensity) : Function.Periodic P.G1 periodL0 := fun t => by
  unfold G1
  have hp := P.G2_per t
  rw [show t + periodL0 + periodL0 = t + period2L0 by unfold period2L0; ring, hp, add_comm]

theorem H1_per (P : DoubledDensity) : Function.Periodic P.H1 periodL0 := fun t => by
  unfold H1
  have hp := P.H2_per t
  rw [show t + periodL0 + periodL0 = t + period2L0 by unfold period2L0; ring, hp, add_comm]

theorem G1_even (P : DoubledDensity) (t : ℝ) : P.G1 (-t) = P.G1 t := by
  unfold G1
  have h1 := P.G2_even t
  have h2 : P.G2 (-t + periodL0) = P.G2 (t + periodL0) := by
    rw [← P.G2_even (-t + periodL0)]
    have hp := P.G2_per (t - periodL0)
    rw [show -(-t + periodL0) = t - periodL0 by ring]
    rw [show t - periodL0 + period2L0 = t + periodL0 by unfold period2L0; ring] at hp
    exact hp.symm
  rw [h1, h2]

theorem H1_even (P : DoubledDensity) (t : ℝ) : P.H1 (-t) = P.H1 t := by
  unfold H1
  have h1 := P.H2_even t
  have h2 : P.H2 (-t + periodL0) = P.H2 (t + periodL0) := by
    rw [← P.H2_even (-t + periodL0)]
    have hp := P.H2_per (t - periodL0)
    rw [show -(-t + periodL0) = t - periodL0 by ring]
    rw [show t - periodL0 + period2L0 = t + periodL0 by unfold period2L0; ring] at hp
    exact hp.symm
  rw [h1, h2]

theorem F1_int (P : DoubledDensity) : IntegrableOn P.F1 periodDom := by
  obtain ⟨h1, h2, _⟩ := setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int
  exact h1.add h2

theorem F1_one (P : DoubledDensity) : ∫ u in periodDom, P.F1 u = 1 := by
  obtain ⟨_, _, hfold⟩ := setIntegral_period2Dom_fold P.F2_meas P.F2_per P.F2_int
  unfold F1; rw [← hfold, P.F2_one]

theorem G1_int (P : DoubledDensity) : IntegrableOn P.G1 periodDom := by
  obtain ⟨h1, h2, _⟩ := setIntegral_period2Dom_fold P.G2_meas P.G2_per P.G2_int
  exact h1.add h2

theorem G1_one (P : DoubledDensity) : ∫ t in periodDom, P.G1 t = 1 := by
  obtain ⟨_, _, hfold⟩ := setIntegral_period2Dom_fold P.G2_meas P.G2_per P.G2_int
  unfold G1; rw [← hfold, P.G2_one]

theorem H1_int (P : DoubledDensity) : IntegrableOn P.H1 periodDom := by
  obtain ⟨h1, h2, _⟩ := setIntegral_period2Dom_fold P.H2_meas P.H2_per P.H2_int
  exact h1.add h2

theorem H2_integral (P : DoubledDensity) : ∫ t in period2Dom, P.H2 t = 1 - 2 * targetM := by
  have hfin : volume period2Dom ≠ ⊤ := by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hMW : IntegrableOn (fun t => targetM * win2 t) period2Dom :=
    (integrableOn_const (C := (1 : ℝ)) hfin).mono' (measurable_const.mul win2_meas).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; unfold targetM win2; split_ifs <;> norm_num)
  have hsum : ∫ t in period2Dom, P.G2 t = (∫ t in period2Dom, targetM * win2 t) + (∫ t in period2Dom, P.H2 t) := by
    rw [← integral_add hMW P.H2_int]; exact integral_congr_ae P.H2_ae_eq
  rw [P.G2_one, integral_const_mul, integral_win2] at hsum; linarith

theorem H1_integral (P : DoubledDensity) : ∫ t in periodDom, P.H1 t = 1 - 2 * targetM := by
  obtain ⟨_, _, hfold⟩ := setIntegral_period2Dom_fold P.H2_meas P.H2_per P.H2_int
  unfold H1; rw [← hfold, P.H2_integral]

theorem H2_ae_eq_all (P : DoubledDensity) :
    ∀ᵐ t ∂volume, P.G2 t = targetM * win2 t + P.H2 t := by
  have h0 : ∀ᵐ u ∂volume, u ∈ period2Dom → P.G2 u = targetM * win2 u + P.H2 u :=
    (ae_restrict_iff' period2Dom_meas).mp P.H2_ae_eq
  have hall : ∀ᵐ t ∂volume, ∀ k : ℤ,
      t - (k : ℝ) * period2L0 ∈ period2Dom → P.G2 t = targetM * win2 t + P.H2 t := by
    rw [ae_all_iff]
    intro k
    filter_upwards [(measurePreserving_sub_right volume ((k : ℝ) * period2L0)).quasiMeasurePreserving.ae h0] with t ht hmem
    have hg := P.G2_per.zsmul (-k) t
    have hw := win2_periodic.zsmul (-k) t
    have hh := P.H2_per.zsmul (-k) t
    simp only [zsmul_eq_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hg hw hh
    rw [← hg, ← hw, ← hh]; exact ht hmem
  filter_upwards [hall] with t ht
  have hL := period2L0_pos
  let k : ℤ := Int.ceil ((t - periodL0) / period2L0)
  apply ht k
  constructor
  · have h2 := mul_lt_mul_of_pos_right (show (k : ℝ) - 1 < (t - periodL0) / period2L0 by
      dsimp only [k]; linarith [Int.ceil_lt_add_one ((t - periodL0) / period2L0)]) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h2; unfold period2L0 at h2 ⊢; linarith
  · have h2 := mul_le_mul_of_nonneg_right (Int.le_ceil ((t - periodL0) / period2L0)) hL.le
    rw [div_mul_cancel₀ _ hL.ne'] at h2; linarith

theorem G1_ae_eq (P : DoubledDensity) :
    ∀ᵐ t ∂(volume.restrict periodDom), P.G1 t = targetM * doubleWindow t + P.H1 t := by
  have hall := P.H2_ae_eq_all
  have hsh : ∀ᵐ t ∂volume, P.G2 (t + periodL0) = targetM * win2 (t + periodL0) + P.H2 (t + periodL0) :=
    (measurePreserving_add_right volume periodL0).quasiMeasurePreserving.ae_eq_comp hall
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hall, ae_restrict_of_ae hsh] with t ht h1 h2
  unfold G1 H1; rw [h1, h2, doubleWindow_eq_win2_sum ht]; ring

theorem bilinear_corr1 (P : DoubledDensity) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_per : Function.Periodic ψ periodL0) (hψ_bd : ∃ C : ℝ, ∀ t, |ψ t| ≤ C) :
    ∫ t in periodDom, P.G1 t * ψ t =
      ∫ u in periodDom, P.F1 u * (∫ v in periodDom, P.F1 v * ψ (v - u)) := by
  obtain ⟨C, hC⟩ := hψ_bd
  have hψ_per2 : Function.Periodic ψ period2L0 := fun t => by
    unfold period2L0; rw [show t + 2 * periodL0 = (t + periodL0) + periodL0 by ring, hψ_per, hψ_per]
  have hG2ψ_int : IntegrableOn (fun t => P.G2 t * ψ t) period2Dom :=
    (P.G2_int.const_mul C).mono' (P.G2_meas.mul hψ_meas).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.G2_nn t)]; nlinarith [P.G2_nn t, hC t]
  have hfold_lhs := (setIntegral_period2Dom_fold (g := fun t => P.G2 t * ψ t) (P.G2_meas.mul hψ_meas)
    (fun t => by dsimp only; rw [P.G2_per t, hψ_per2 t]) hG2ψ_int).2.2
  have hlhs_eq : ∫ t in periodDom, P.G1 t * ψ t = ∫ t in period2Dom, P.G2 t * ψ t := by
    rw [hfold_lhs]; refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp only [G1]; rw [hψ_per t]; ring
  rw [hlhs_eq, P.bilinear_corr2 ψ hψ_meas hψ_per2 ⟨C, hC⟩]
  have hinner_fold : ∀ u, ∫ v in period2Dom, P.F2 v * ψ (v - u) =
      ∫ v in periodDom, P.F1 v * ψ (v - u) := fun u => by
    have hm : Measurable (fun v => P.F2 v * ψ (v - u)) :=
      P.F2_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))
    have hp : Function.Periodic (fun v => P.F2 v * ψ (v - u)) period2L0 := fun v => by
      dsimp only; rw [P.F2_per v, show v + period2L0 - u = (v - u) + period2L0 by ring, hψ_per2]
    have hi : IntegrableOn (fun v => P.F2 v * ψ (v - u)) period2Dom :=
      (P.F2_int.const_mul C).mono' hm.aestronglyMeasurable <|
        ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v)]; nlinarith [P.F2_nn v, hC (v - u)]
    rw [(setIntegral_period2Dom_fold hm hp hi).2.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    dsimp only [F1]; rw [show v + periodL0 - u = (v - u) + periodL0 by ring, hψ_per]; ring
  simp_rw [hinner_fold]
  let I : ℝ → ℝ := fun u => ∫ v in periodDom, P.F1 v * ψ (v - u)
  have hI_meas : Measurable I :=
    ((P.F1_meas.comp measurable_snd).mul (hψ_meas.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right.measurable
  have hI_per : Function.Periodic I periodL0 := fun u => by
    dsimp only [I]; refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    have hp := hψ_per.zsmul (-1 : ℤ) (v - u)
    simpa [zsmul_eq_mul, show v - (u + periodL0) = (v - u) + ((-1 : ℤ) : ℝ) * periodL0 by push_cast; ring] using
      congrArg (P.F1 v * ·) hp
  have hI_per2 : Function.Periodic I period2L0 := fun u => by
    unfold period2L0; rw [show u + 2 * periodL0 = (u + periodL0) + periodL0 by ring, hI_per, hI_per]
  have hI_bd : ∀ u, |I u| ≤ C := fun u => by
    have h1 := norm_integral_le_integral_norm (f := fun v => P.F1 v * ψ (v - u)) (μ := volume.restrict periodDom)
    have h2 : ∫ v in periodDom, ‖P.F1 v * ψ (v - u)‖ ≤ ∫ v in periodDom, C * P.F1 v :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (P.F1_int.const_mul C) <|
        ae_of_all _ fun v => by dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v)]; nlinarith [P.F1_nn v, hC (v - u)]
    rw [integral_const_mul, P.F1_one, mul_one] at h2; rw [Real.norm_eq_abs] at h1; exact le_trans h1 h2
  have houter_int : IntegrableOn (fun u => P.F2 u * I u) period2Dom :=
    (P.F2_int.const_mul C).mono' (P.F2_meas.mul hI_meas).aestronglyMeasurable <|
      ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u)]; nlinarith [P.F2_nn u, hI_bd u]
  rw [(setIntegral_period2Dom_fold (g := fun u => P.F2 u * I u) (P.F2_meas.mul hI_meas)
    (fun u => by dsimp only; rw [P.F2_per u, hI_per2 u]) houter_int).2.2]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  rw [hI_per u]
  change P.F2 u * I u + P.F2 (u + periodL0) * I u = (P.F2 u + P.F2 (u + periodL0)) * I u
  ring

theorem fourier_mode_identity (P : DoubledDensity) (j : Nat) (hj : 1 ≤ j) :
    (∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)) ^ 2 +
    (∫ u in periodDom, P.F1 u * Real.sin ((j : ℝ) * freqX0 * u)) ^ 2 =
      2 * targetM * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) +
      ∫ t in period2Dom, P.H2 t * Real.cos ((j : ℝ) * freqX0 * t) := by
  have hx0L : freqX0 * periodL0 = 2 * Real.pi := by
    unfold periodL0; field_simp [freqX0_pos.ne']
  have hcos_m : Measurable (fun t => Real.cos ((j : ℝ) * freqX0 * t)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hsin_m : Measurable (fun t => Real.sin ((j : ℝ) * freqX0 * t)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable
  have hcos_p : Function.Periodic (fun t => Real.cos ((j : ℝ) * freqX0 * t)) periodL0 := fun t => by
    dsimp only
    rw [show (j : ℝ) * freqX0 * (t + periodL0) = (j : ℝ) * freqX0 * t + (j : ℕ) * (2 * Real.pi) by
      rw [mul_add, mul_assoc (j : ℝ) freqX0 periodL0, hx0L]]
    exact Real.cos_add_nat_mul_two_pi _ j
  have hcos_p2 : Function.Periodic (fun t => Real.cos ((j : ℝ) * freqX0 * t)) period2L0 := fun t => by
    unfold period2L0; rw [show t + 2 * periodL0 = (t + periodL0) + periodL0 by ring, hcos_p, hcos_p]
  have hFcos : IntegrableOn (fun u => P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u)]; nlinarith [P.F1_nn u, Real.abs_cos_le_one ((j : ℝ) * freqX0 * u)]
  have hFsin : IntegrableOn (fun u => P.F1 u * Real.sin ((j : ℝ) * freqX0 * u)) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul hsin_m).aestronglyMeasurable <|
      ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn u)]; nlinarith [P.F1_nn u, Real.abs_sin_le_one ((j : ℝ) * freqX0 * u)]
  have hlhs : ∫ t in periodDom, P.G1 t * Real.cos ((j : ℝ) * freqX0 * t) =
      (∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)) ^ 2 +
      (∫ u in periodDom, P.F1 u * Real.sin ((j : ℝ) * freqX0 * u)) ^ 2 := by
    rw [P.bilinear_corr1 hcos_m hcos_p ⟨1, fun _ => Real.abs_cos_le_one _⟩]
    have hinner : ∀ u, ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u)) =
        Real.cos ((j : ℝ) * freqX0 * u) * (∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * v)) +
        Real.sin ((j : ℝ) * freqX0 * u) * (∫ v in periodDom, P.F1 v * Real.sin ((j : ℝ) * freqX0 * v)) := fun u => by
      rw [show (fun v => P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u))) =
          (fun v => Real.cos ((j : ℝ) * freqX0 * u) * (P.F1 v * Real.cos ((j : ℝ) * freqX0 * v)) +
                    Real.sin ((j : ℝ) * freqX0 * u) * (P.F1 v * Real.sin ((j : ℝ) * freqX0 * v))) by
            ext v; rw [mul_sub, Real.cos_sub]; ring,
        integral_add (hFcos.const_mul _) (hFsin.const_mul _), integral_const_mul, integral_const_mul]
    simp_rw [hinner]
    let Cj := ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * v)
    let Sj := ∫ v in periodDom, P.F1 v * Real.sin ((j : ℝ) * freqX0 * v)
    rw [show (fun u => P.F1 u * (Real.cos ((j : ℝ) * freqX0 * u) * Cj + Real.sin ((j : ℝ) * freqX0 * u) * Sj)) =
        (fun u => Cj * (P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)) + Sj * (P.F1 u * Real.sin ((j : ℝ) * freqX0 * u))) by ext u; ring,
      integral_add (hFcos.const_mul Cj) (hFsin.const_mul Sj), integral_const_mul, integral_const_mul]; ring
  have hG2cos_int : IntegrableOn (fun t => P.G2 t * Real.cos ((j : ℝ) * freqX0 * t)) period2Dom :=
    P.G2_int.mono' (P.G2_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.G2_nn t)]; nlinarith [P.G2_nn t, Real.abs_cos_le_one ((j : ℝ) * freqX0 * t)]
  have hfold := (setIntegral_period2Dom_fold (g := fun t => P.G2 t * Real.cos ((j : ℝ) * freqX0 * t)) (P.G2_meas.mul hcos_m)
    (fun t => by
      dsimp only
      rw [P.G2_per t, show Real.cos ((j : ℝ) * freqX0 * (t + period2L0)) = Real.cos ((j : ℝ) * freqX0 * t) from hcos_p2 t]) hG2cos_int).2.2
  have heq_fold : ∫ t in periodDom, P.G1 t * Real.cos ((j : ℝ) * freqX0 * t) =
      ∫ t in period2Dom, P.G2 t * Real.cos ((j : ℝ) * freqX0 * t) := by
    rw [hfold]; refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp only [G1]
    rw [show Real.cos ((j : ℝ) * freqX0 * (t + periodL0)) = Real.cos ((j : ℝ) * freqX0 * t) from hcos_p t]; ring
  have hfin : volume period2Dom ≠ ⊤ := by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hW_int : IntegrableOn (fun t => targetM * win2 t * Real.cos ((j : ℝ) * freqX0 * t)) period2Dom :=
    (integrableOn_const (C := (1 : ℝ)) hfin).mono' ((measurable_const.mul win2_meas).mul hcos_m).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul]
        have hm1 : |targetM * win2 t| ≤ 1 := by unfold targetM win2; split_ifs <;> norm_num
        nlinarith [abs_nonneg (targetM * win2 t), abs_nonneg (Real.cos ((j : ℝ) * freqX0 * t)), Real.abs_cos_le_one ((j : ℝ) * freqX0 * t)])
  have hH_int : IntegrableOn (fun t => P.H2 t * Real.cos ((j : ℝ) * freqX0 * t)) period2Dom :=
    P.H2_int.mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t)]; nlinarith [P.H2_nn t, Real.abs_cos_le_one ((j : ℝ) * freqX0 * t)]
  have hrhs : ∫ t in period2Dom, P.G2 t * Real.cos ((j : ℝ) * freqX0 * t) =
      2 * targetM * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) +
      ∫ t in period2Dom, P.H2 t * Real.cos ((j : ℝ) * freqX0 * t) := by
    rw [integral_congr_ae (g := fun t => targetM * win2 t * Real.cos ((j : ℝ) * freqX0 * t) + P.H2 t * Real.cos ((j : ℝ) * freqX0 * t))
        (by filter_upwards [P.H2_ae_eq] with t ht; rw [ht]; ring),
      integral_add hW_int hH_int,
      show (fun t => targetM * win2 t * Real.cos ((j : ℝ) * freqX0 * t)) =
        (fun t => targetM * (win2 t * Real.cos ((j : ℝ) * freqX0 * t))) by ext t; ring,
      integral_const_mul, integral_win2_cos j hj]; ring
  rw [← hlhs, heq_fold, hrhs]

theorem fourier_mode_cap (P : DoubledDensity) (j : Nat) (hj : 1 ≤ j) :
    (∫ u in periodDom, P.F1 u * Real.cos ((j : ℝ) * freqX0 * u)) ^ 2 +
    (∫ u in periodDom, P.F1 u * Real.sin ((j : ℝ) * freqX0 * u)) ^ 2 ≤
      1 - 2 * targetM + 2 * targetM * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) := by
  rw [P.fourier_mode_identity j hj]
  have hcos_m : Measurable (fun t => Real.cos ((j : ℝ) * freqX0 * t)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hH_int : IntegrableOn (fun t => P.H2 t * Real.cos ((j : ℝ) * freqX0 * t)) period2Dom :=
    P.H2_int.mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t)]; nlinarith [P.H2_nn t, Real.abs_cos_le_one ((j : ℝ) * freqX0 * t)]
  have hle : ∫ t in period2Dom, P.H2 t * Real.cos ((j : ℝ) * freqX0 * t) ≤ ∫ t in period2Dom, P.H2 t :=
    setIntegral_mono_on hH_int P.H2_int period2Dom_meas fun t _ => by
      nlinarith [P.H2_nn t, Real.cos_le_one ((j : ℝ) * freqX0 * t)]
  rw [P.H2_integral] at hle; linarith

noncomputable def phiCore (P : DoubledDensity) : ℝ :=
  ∫ t in Set.Ioc (-1 : ℝ) 1, P.H2 t * (1 - Real.cos (freqX0 * t))

noncomputable def phiGap (P : DoubledDensity) : ℝ :=
  ∫ t in (period2Dom \ Set.Ioc (-1 : ℝ) 1), P.H2 t * (1 - Real.cos (freqX0 * t))

theorem phiCore_nonneg (P : DoubledDensity) : 0 ≤ P.phiCore :=
  integral_nonneg fun t => mul_nonneg (P.H2_nn t) (by linarith [Real.cos_le_one (freqX0 * t)])

theorem phiGap_nonneg (P : DoubledDensity) : 0 ≤ P.phiGap :=
  integral_nonneg fun t => mul_nonneg (P.H2_nn t) (by linarith [Real.cos_le_one (freqX0 * t)])

theorem fourier_deficit_split (P : DoubledDensity) :
    P.phiCore + P.phiGap +
      ((∫ u in periodDom, P.F1 u * Real.cos (freqX0 * u)) ^ 2 +
       (∫ u in periodDom, P.F1 u * Real.sin (freqX0 * u)) ^ 2) =
      1 - 2 * targetM + 2 * targetM * Real.sin freqX0 / freqX0 := by
  have hid := P.fourier_mode_identity 1 le_rfl
  simp only [Nat.cast_one, one_mul] at hid
  have hcos_m : Measurable (fun t => Real.cos (freqX0 * t)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hHc_int : IntegrableOn (fun t => P.H2 t * Real.cos (freqX0 * t)) period2Dom :=
    P.H2_int.mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t)]; nlinarith [P.H2_nn t, Real.abs_cos_le_one (freqX0 * t)]
  have hH1mc_int : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) period2Dom := by
    rw [show (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) = (fun t => P.H2 t - P.H2 t * Real.cos (freqX0 * t)) by ext t; ring]
    exact P.H2_int.sub hHc_int
  have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun x hx =>
    ⟨by linarith [hx.1, periodL0_gt_one], by linarith [hx.2, periodL0_gt_one]⟩
  have htot : P.phiCore + P.phiGap = ∫ t in period2Dom, P.H2 t * (1 - Real.cos (freqX0 * t)) := by
    unfold phiCore phiGap
    rw [← setIntegral_union disjoint_sdiff_self_right (period2Dom_meas.diff measurableSet_Ioc)
      (hH1mc_int.mono_set hsub) (hH1mc_int.mono_set Set.sdiff_subset),
      Set.union_sdiff_cancel hsub]
  rw [htot,
    show (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) = (fun t => P.H2 t - P.H2 t * Real.cos (freqX0 * t)) by ext t; ring,
    integral_sub P.H2_int hHc_int, P.H2_integral, hid]
  ring

noncomputable def shift (P : DoubledDensity) (c : ℝ) : DoubledDensity where
  F2 := fun u => P.F2 (u + c)
  G2 := P.G2
  H2 := P.H2
  F2_meas := P.F2_meas.comp (measurable_id.add measurable_const)
  F2_nn := fun u => P.F2_nn (u + c)
  F2_per := fun u => by dsimp only; rw [show u + period2L0 + c = (u + c) + period2L0 by ring]; exact P.F2_per (u + c)
  F2_int := (setIntegral_period2Dom_shift P.F2_meas P.F2_per P.F2_int c).1
  F2_one := by rw [(setIntegral_period2Dom_shift P.F2_meas P.F2_per P.F2_int c).2, P.F2_one]
  G2_meas := P.G2_meas
  G2_nn := P.G2_nn
  G2_per := P.G2_per
  G2_even := P.G2_even
  G2_int := P.G2_int
  G2_one := P.G2_one
  H2_meas := P.H2_meas
  H2_nn := P.H2_nn
  H2_per := P.H2_per
  H2_even := P.H2_even
  H2_int := P.H2_int
  H2_ae_eq := P.H2_ae_eq
  bilinear_corr2 := fun ψ hψ_meas hψ_per ⟨C, hC⟩ => by
    rw [P.bilinear_corr2 ψ hψ_meas hψ_per ⟨C, hC⟩]
    have hinner : ∀ u, ∫ v in period2Dom, P.F2 (v + c) * ψ (v - u) =
        ∫ v in period2Dom, P.F2 v * ψ (v - (u + c)) := fun u => by
      have hm : Measurable (fun v => P.F2 v * ψ (v - (u + c))) :=
        P.F2_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))
      have hp : Function.Periodic (fun v => P.F2 v * ψ (v - (u + c))) period2L0 := fun v => by
        dsimp only; rw [P.F2_per v, show v + period2L0 - (u + c) = (v - (u + c)) + period2L0 by ring, hψ_per]
      have hi : IntegrableOn (fun v => P.F2 v * ψ (v - (u + c))) period2Dom :=
        (P.F2_int.const_mul C).mono' hm.aestronglyMeasurable <| ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v)]; nlinarith [P.F2_nn v, hC (v - (u + c))]
      simpa [show ∀ v, v + c - (u + c) = v - u by intro v; ring] using (setIntegral_period2Dom_shift hm hp hi c).2
    simp_rw [hinner]
    let outer : ℝ → ℝ := fun u => P.F2 u * ∫ v in period2Dom, P.F2 v * ψ (v - u)
    have houter_per : Function.Periodic outer period2L0 := fun u => by
      dsimp only [outer]; rw [P.F2_per u]; congr 1; congr 1; ext v
      have hpz := hψ_per.zsmul (-1 : ℤ) (v - u)
      simpa [zsmul_eq_mul, show v - (u + period2L0) = (v - u) + ((-1 : ℤ) : ℝ) * period2L0 by push_cast; ring] using
        congrArg (P.F2 v * ·) hpz
    have houter_meas : Measurable (fun u => ∫ v in period2Dom, P.F2 v * ψ (v - u)) :=
      ((P.F2_meas.comp measurable_snd).mul (hψ_meas.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right.measurable
    have houter_int : IntegrableOn outer period2Dom := by
      refine (P.F2_int.const_mul C).mono' (P.F2_meas.mul houter_meas).aestronglyMeasurable ?_
      filter_upwards with u; dsimp only [outer]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn u)]
      have hbd : |∫ v in period2Dom, P.F2 v * ψ (v - u)| ≤ C := by
        have h1 := norm_integral_le_integral_norm (f := fun v => P.F2 v * ψ (v - u)) (μ := volume.restrict period2Dom)
        have h2 : ∫ v in period2Dom, ‖P.F2 v * ψ (v - u)‖ ≤ ∫ v in period2Dom, C * P.F2 v :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (P.F2_int.const_mul C) <|
            ae_of_all _ fun v => by dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v)]; nlinarith [P.F2_nn v, hC (v - u)]
        rw [integral_const_mul, P.F2_one, mul_one] at h2; rw [Real.norm_eq_abs] at h1; exact le_trans h1 h2
      nlinarith [P.F2_nn u, hbd]
    exact (setIntegral_period2Dom_shift (g := outer) (P.F2_meas.mul houter_meas) houter_per houter_int c).2.symm

end DoubledDensity

private theorem period2_strip_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint fun k : ℤ =>
      Set.Ioc (-periodL0 + (k : ℝ) * period2L0) (periodL0 + (k : ℝ) * period2L0)) := by
  have hL := period2L0_pos
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  simp only [Set.mem_Ioc] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    unfold period2L0 at *; nlinarith
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    unfold period2L0 at *; nlinarith

private theorem period2_strip_iUnion_univ :
    (⋃ k : ℤ, Set.Ioc (-periodL0 + (k : ℝ) * period2L0) (periodL0 + (k : ℝ) * period2L0)) = Set.univ := by
  have hL := period2L0_pos
  ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  let k : ℤ := Int.ceil ((x - periodL0) / period2L0)
  refine ⟨k, ?_, ?_⟩
  · have h2 := mul_lt_mul_of_pos_right (show (k : ℝ) - 1 < (x - periodL0) / period2L0 by
      dsimp only [k]; linarith [Int.ceil_lt_add_one ((x - periodL0) / period2L0)]) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h2; unfold period2L0 at h2 ⊢; linarith
  · have h2 := mul_le_mul_of_nonneg_right (Int.le_ceil ((x - periodL0) / period2L0)) hL.le
    rw [div_mul_cancel₀ _ hL.ne'] at h2; linarith

private theorem lintegral_period2_fold {g : ℝ → ENNReal} (hg : Measurable g) :
    ∑' k : ℤ, ∫⁻ u in period2Dom, g (u + (k : ℝ) * period2L0) = ∫⁻ x, g x := by
  have hshift : ∀ k : ℤ, ∫⁻ u in period2Dom, g (u + (k : ℝ) * period2L0) =
      ∫⁻ x in Set.Ioc (-periodL0 + (k : ℝ) * period2L0) (periodL0 + (k : ℝ) * period2L0), g x := fun k => by
    have hpre : (fun u => u + (k : ℝ) * period2L0) ⁻¹'
        Set.Ioc (-periodL0 + (k : ℝ) * period2L0) (periodL0 + (k : ℝ) * period2L0) = period2Dom := by
      ext u; simp [period2Dom, Set.mem_Ioc]
    rw [← hpre, ← MeasureTheory.setLIntegral_map measurableSet_Ioc hg (measurable_add_const _),
      (measurePreserving_add_right volume ((k : ℝ) * period2L0)).map_eq]
  simp_rw [hshift]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) period2_strip_pairwise_disjoint,
    period2_strip_iUnion_univ, Measure.restrict_univ]

private theorem integrableOn_toReal_of_lintegral_one2 {A : ℝ → ENNReal}
    (hA_meas : Measurable A) (hA_one : ∫⁻ u in period2Dom, A u = 1) :
    (∀ᵐ u ∂(volume.restrict period2Dom), A u < ⊤) ∧
    (∀ᵐ u ∂(volume.restrict period2Dom), ENNReal.ofReal (A u).toReal = A u) ∧
    IntegrableOn (fun u => (A u).toReal) period2Dom ∧
    ∫ u in period2Dom, (A u).toReal = 1 := by
  have hlt : ∀ᵐ u ∂(volume.restrict period2Dom), A u < ⊤ :=
    ae_lt_top hA_meas (by rw [hA_one]; exact ENNReal.one_ne_top)
  have hof : ∀ᵐ u ∂(volume.restrict period2Dom), ENNReal.ofReal (A u).toReal = A u := by
    filter_upwards [hlt] with u hu; exact ENNReal.ofReal_toReal hu.ne
  have hint : IntegrableOn (fun u => (A u).toReal) period2Dom := by
    refine ⟨hA_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ u in period2Dom, ‖(A u).toReal‖ₑ = ∫⁻ u in period2Dom, A u := by
      refine lintegral_congr_ae ?_
      filter_upwards [hof] with u hu
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, hu]
    rw [hnorm, hA_one]; exact ENNReal.one_lt_top
  have hone : ∫ u in period2Dom, (A u).toReal = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    rw [lintegral_congr_ae hof, hA_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => ENNReal.toReal_nonneg) zero_le_one).mp (by simpa using h1)
  exact ⟨hlt, hof, hint, hone⟩

private theorem period2_bilinear_nonneg {E : ℝ → ENNReal} (hE_meas : Measurable E)
    (hE_per : Function.Periodic E period2L0) (hE_one : ∫⁻ u in period2Dom, E u = 1)
    {D : ℝ} {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_per : Function.Periodic φ period2L0)
    (hφ_nn : ∀ t, 0 ≤ φ t) (hφ_le : ∀ t, φ t ≤ D) :
    let F := fun u => (E u).toReal
    let G := fun t => (∫⁻ u in period2Dom, E u * E (u + t)).toReal
    ∫ t in period2Dom, G t * φ t = ∫ u in period2Dom, F u * (∫ v in period2Dom, F v * φ (v - u)) := by
  intro F G
  let Genn : ℝ → ENNReal := fun t => ∫⁻ u in period2Dom, E u * E (u + t)
  have hGenn_meas : Measurable Genn :=
    ((hE_meas.comp measurable_snd).mul (hE_meas.comp (measurable_snd.add measurable_fst))).lintegral_prod_right'
  have hGenn_one : ∫⁻ t in period2Dom, Genn t = 1 := by
    dsimp only [Genn]
    rw [lintegral_lintegral_swap ((hE_meas.comp measurable_snd).mul (hE_meas.comp (measurable_snd.add measurable_fst))).aemeasurable]
    have hinner : ∀ u, ∫⁻ t in period2Dom, E u * E (u + t) = E u := fun u => by
      have hm : Measurable (fun t => E (u + t)) := hE_meas.comp (measurable_const.add measurable_id)
      rw [lintegral_const_mul (E u) hm,
        show (fun t => E (u + t)) = (fun t => E (t + u)) by ext t; rw [add_comm],
        setLIntegral_period2Dom_shift hE_meas hE_per u, hE_one, mul_one]
    simp_rw [hinner, hE_one]
  obtain ⟨_, hF_of, hF_int, hF_one⟩ := integrableOn_toReal_of_lintegral_one2 hE_meas hE_one
  obtain ⟨_, hG_of, hG_int, _⟩ := integrableOn_toReal_of_lintegral_one2 hGenn_meas hGenn_one
  have hF_meas : Measurable F := hE_meas.ennreal_toReal
  have hG_meas : Measurable G := hGenn_meas.ennreal_toReal
  have hF_nn : ∀ u, 0 ≤ F u := fun _ => ENNReal.toReal_nonneg
  have hG_nn : ∀ t, 0 ≤ G t := fun _ => ENNReal.toReal_nonneg
  have hGφ_int : IntegrableOn (fun t => G t * φ t) period2Dom :=
    (hG_int.const_mul D).mono' (hG_meas.mul hφ_meas).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn t), abs_of_nonneg (hφ_nn t)]
        nlinarith [hG_nn t, hφ_le t]
  have hof1 : ENNReal.ofReal (∫ t in period2Dom, G t * φ t) = ∫⁻ t in period2Dom, Genn t * ENNReal.ofReal (φ t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGφ_int (ae_of_all _ fun t => mul_nonneg (hG_nn t) (hφ_nn t))]
    refine lintegral_congr_ae ?_
    filter_upwards [hG_of] with t ht; rw [ENNReal.ofReal_mul (hG_nn t), ht]
  have hswap : ∫⁻ t in period2Dom, Genn t * ENNReal.ofReal (φ t) =
      ∫⁻ u in period2Dom, E u * (∫⁻ v in period2Dom, E v * ENNReal.ofReal (φ (v - u))) := by
    dsimp only [Genn]
    have hpush : ∀ t, (∫⁻ u in period2Dom, E u * E (u + t)) * ENNReal.ofReal (φ t) =
        ∫⁻ u in period2Dom, E u * (E (u + t) * ENNReal.ofReal (φ t)) := fun t => by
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
    have hsh := setLIntegral_period2Dom_shift hm3
      (fun v => by dsimp only; rw [hE_per v, show v + period2L0 - u = (v - u) + period2L0 by ring, hφ_per]) u
    simpa [add_comm, add_sub_cancel_right] using hsh
  have hinner_eq : ∀ u, ENNReal.ofReal (∫ v in period2Dom, F v * φ (v - u)) =
      ∫⁻ v in period2Dom, E v * ENNReal.ofReal (φ (v - u)) := fun u => by
    have hint_v : IntegrableOn (fun v => F v * φ (v - u)) period2Dom :=
      (hF_int.const_mul D).mono' (hF_meas.mul (hφ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn v), abs_of_nonneg (hφ_nn _)]
          nlinarith [hF_nn v, hφ_le (v - u)]
    rw [ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun v => mul_nonneg (hF_nn v) (hφ_nn _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hF_of] with v hv; rw [ENNReal.ofReal_mul (hF_nn v), hv]
  have houter_meas : Measurable (fun u => F u * ∫ v in period2Dom, F v * φ (v - u)) := by
    have h1 : ∀ u, ∫ v in period2Dom, F v * φ (v - u) =
        (∫⁻ v in period2Dom, E v * ENNReal.ofReal (φ (v - u))).toReal := fun u => by
      rw [← hinner_eq u, ENNReal.toReal_ofReal (integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _))]
    simp_rw [h1]
    exact hF_meas.mul ((hE_meas.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (hφ_meas.comp (measurable_snd.sub measurable_fst)))).lintegral_prod_right'.ennreal_toReal
  have houter_int : IntegrableOn (fun u => F u * ∫ v in period2Dom, F v * φ (v - u)) period2Dom := by
    refine (hF_int.const_mul D).mono' houter_meas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have hinner_nn : 0 ≤ ∫ v in period2Dom, F v * φ (v - u) :=
      integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _)
    have hinner_le : ∫ v in period2Dom, F v * φ (v - u) ≤ D := by
      calc ∫ v in period2Dom, F v * φ (v - u)
          ≤ ∫ v in period2Dom, D * F v := by
            refine setIntegral_mono_on ?_ (hF_int.const_mul D) measurableSet_Ioc fun v _ => ?_
            · exact (hF_int.const_mul D).mono' (hF_meas.mul (hφ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
                (ae_of_all _ fun w => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn w), abs_of_nonneg (hφ_nn _)]
                  nlinarith [hF_nn w, hφ_le (w - u)])
            · nlinarith [hF_nn v, hφ_le (v - u)]
        _ = D * ∫ v in period2Dom, F v := integral_const_mul D F
        _ = D := by rw [hF_one, mul_one]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn u), abs_of_nonneg hinner_nn]; nlinarith [hF_nn u]
  have hof2 : ENNReal.ofReal (∫ u in period2Dom, F u * ∫ v in period2Dom, F v * φ (v - u)) =
      ∫⁻ u in period2Dom, E u * ∫⁻ v in period2Dom, E v * ENNReal.ofReal (φ (v - u)) := by
    rw [ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun u => mul_nonneg (hF_nn u) (integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hF_of] with u hu; rw [ENNReal.ofReal_mul (hF_nn u), hu, hinner_eq u]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => mul_nonneg (hG_nn t) (hφ_nn t))
    (integral_nonneg fun u => mul_nonneg (hF_nn u) (integral_nonneg fun v => mul_nonneg (hF_nn v) (hφ_nn _)))).mp
    (by rw [hof1, hswap, ← hof2])

theorem construct_doubled_density (f : ℝ → ℝ)
    (hf_int : Integrable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hf_one : ∫ x : ℝ, f x = 1)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x : ℝ => f x * f (x + t)) →
      targetM ≤ ∫ x : ℝ, f x * f (x + t)) :
    Nonempty DoubledDensity := by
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
  let E2 : ℝ → ENNReal := fun u => ∑' k : ℤ, e (u + (k : ℝ) * period2L0)
  have hE2_meas : Measurable E2 := by
    rw [show E2 = fun u => ⨆ s : Finset ℤ, ∑ k ∈ s, e (u + (k : ℝ) * period2L0) by ext u; exact tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun _ _ => he_meas.comp (measurable_id.add measurable_const)
  have hE2_per : Function.Periodic E2 period2L0 := fun u => by
    dsimp only [E2]
    rw [show (fun k : ℤ => e (u + period2L0 + (k : ℝ) * period2L0)) =
        (fun k : ℤ => e (u + ((k + 1 : ℤ) : ℝ) * period2L0)) by ext k; congr 1; push_cast; ring]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k => e (u + (k : ℝ) * period2L0))
  have hE2_one : ∫⁻ u in period2Dom, E2 u = 1 := by
    dsimp only [E2]
    have hmk : ∀ k : ℤ, AEMeasurable (fun u => e (u + (k : ℝ) * period2L0)) (volume.restrict period2Dom) :=
      fun _ => (he_meas.comp (measurable_id.add measurable_const)).aemeasurable
    rw [lintegral_tsum hmk, lintegral_period2_fold he_meas, he_one]
  let F2 : ℝ → ℝ := fun u => (E2 u).toReal
  have hF2_meas : Measurable F2 := hE2_meas.ennreal_toReal
  have hF2_nn : ∀ u, 0 ≤ F2 u := fun _ => ENNReal.toReal_nonneg
  have hF2_per : Function.Periodic F2 period2L0 := fun u => by dsimp only [F2]; rw [hE2_per u]
  obtain ⟨_, hF2_of, hF2_int, hF2_one⟩ := integrableOn_toReal_of_lintegral_one2 hE2_meas hE2_one
  let G2enn : ℝ → ENNReal := fun t => ∫⁻ u in period2Dom, E2 u * E2 (u + t)
  have hG2enn_meas : Measurable G2enn :=
    ((hE2_meas.comp measurable_snd).mul (hE2_meas.comp (measurable_snd.add measurable_fst))).lintegral_prod_right'
  have hG2enn_per : Function.Periodic G2enn period2L0 := fun t => by
    dsimp only [G2enn]; congr 1; ext u; rw [← add_assoc, hE2_per]
  have hG2enn_even : ∀ t, G2enn (-t) = G2enn t := fun t => by
    dsimp only [G2enn]
    have hm : Measurable (fun v => E2 (v + t) * E2 v) := (hE2_meas.comp (measurable_id.add measurable_const)).mul hE2_meas
    rw [show ∫⁻ u in period2Dom, E2 u * E2 (u + -t) = ∫⁻ u in period2Dom, (fun v => E2 (v + t) * E2 v) (u + -t) by
        congr 1; ext u; simp [add_assoc],
      setLIntegral_period2Dom_shift hm (fun v => by rw [add_right_comm, hE2_per, hE2_per]) (-t)]
    congr 1; ext u; rw [mul_comm]
  have hG2enn_one : ∫⁻ t in period2Dom, G2enn t = 1 := by
    dsimp only [G2enn]
    rw [lintegral_lintegral_swap ((hE2_meas.comp measurable_snd).mul (hE2_meas.comp (measurable_snd.add measurable_fst))).aemeasurable]
    have hinner : ∀ u, ∫⁻ t in period2Dom, E2 u * E2 (u + t) = E2 u := fun u => by
      have hm : Measurable (fun t => E2 (u + t)) := hE2_meas.comp (measurable_const.add measurable_id)
      rw [lintegral_const_mul (E2 u) hm,
        show (fun t => E2 (u + t)) = (fun t => E2 (t + u)) by ext t; rw [add_comm],
        setLIntegral_period2Dom_shift hE2_meas hE2_per u, hE2_one, mul_one]
    simp_rw [hinner, hE2_one]
  let G2 : ℝ → ℝ := fun t => (G2enn t).toReal
  have hG2_meas : Measurable G2 := hG2enn_meas.ennreal_toReal
  have hG2_nn : ∀ t, 0 ≤ G2 t := fun _ => ENNReal.toReal_nonneg
  have hG2_per : Function.Periodic G2 period2L0 := fun t => by dsimp only [G2]; rw [hG2enn_per t]
  have hG2_even : ∀ t, G2 (-t) = G2 t := fun t => by dsimp only [G2]; rw [hG2enn_even t]
  obtain ⟨hG2enn_lt, _, hG2_int, hG2_one⟩ := integrableOn_toReal_of_lintegral_one2 hG2enn_meas hG2enn_one
  have hcorr_le_G2 : ∀ t : ℝ, ∫⁻ x, e x * e (x + t) ≤ G2enn t := fun t => by
    have hm : Measurable (fun x => e x * e (x + t)) := he_meas.mul (he_meas.comp (measurable_id.add measurable_const))
    have hmk : ∀ k : ℤ, AEMeasurable (fun u => e (u + (k : ℝ) * period2L0) * e (u + (k : ℝ) * period2L0 + t)) (volume.restrict period2Dom) :=
      fun _ => ((he_meas.comp (measurable_id.add measurable_const)).mul
        (he_meas.comp ((measurable_id.add measurable_const).add measurable_const))).aemeasurable
    rw [← lintegral_period2_fold hm, ← lintegral_tsum hmk]
    refine lintegral_mono fun u => ?_
    dsimp only [E2]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k => ?_
    have hterm : e (u + (k : ℝ) * period2L0 + t) ≤ ∑' j : ℤ, e (u + t + (j : ℝ) * period2L0) := by
      have h1 : e (u + (k : ℝ) * period2L0 + t) = e (u + t + (k : ℝ) * period2L0) := by congr 1; ring
      rw [h1]; exact le_tsum (fun j : ℤ => e (u + t + (j : ℝ) * period2L0)) k
    exact mul_le_mul_of_nonneg_left hterm bot_le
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
  have hG2enn_ge : ∀ t ∈ period2Dom, ENNReal.ofReal (targetM * win2 t) ≤ G2enn t := by
    intro t ht
    rw [win2_eq_on_dom ht]
    split_ifs with h1
    · rw [mul_one]; exact le_trans (hcorr_ge t h1) (hcorr_le_G2 t)
    · rw [mul_zero, ENNReal.ofReal_zero]; exact bot_le
  let H2 : ℝ → ℝ := fun t => max 0 (G2 t - targetM * win2 t)
  have hH2_meas : Measurable H2 := measurable_const.max (hG2_meas.sub (measurable_const.mul win2_meas))
  have hH2_nn : ∀ t, 0 ≤ H2 t := fun _ => le_max_left 0 _
  have hH2_per : Function.Periodic H2 period2L0 := fun t => by dsimp only [H2]; rw [hG2_per t, win2_periodic t]
  have hH2_even : ∀ t, H2 (-t) = H2 t := fun t => by dsimp only [H2]; rw [hG2_even t, win2_even t]
  have hH2_ae_eq : ∀ᵐ t ∂(volume.restrict period2Dom), G2 t = targetM * win2 t + H2 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hG2enn_lt] with t ht hfin
    have hG_ge : targetM * win2 t ≤ G2 t := by
      have hm_nn : 0 ≤ targetM * win2 t := by unfold targetM win2; split_ifs <;> norm_num
      rw [← ENNReal.toReal_ofReal hm_nn]; exact ENNReal.toReal_mono hfin.ne (hG2enn_ge t ht)
    dsimp only [H2]; rw [max_eq_right (sub_nonneg.mpr hG_ge)]; ring
  have hdom_fin : volume period2Dom ≠ ⊤ := by rw [period2Dom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hMW_int : IntegrableOn (fun t => targetM * win2 t) period2Dom :=
    (integrableOn_const (C := (1 : ℝ)) hdom_fin).mono' (measurable_const.mul win2_meas).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; unfold targetM win2; split_ifs <;> norm_num)
  have hH2_int : IntegrableOn H2 period2Dom :=
    (hG2_int.sub hMW_int).congr_fun_ae (by filter_upwards [hH2_ae_eq] with t ht; dsimp only [Pi.sub_apply]; linarith)
  have hbilin2 : ∀ ψ : ℝ → ℝ, Measurable ψ → Function.Periodic ψ period2L0 → (∃ C : ℝ, ∀ t, |ψ t| ≤ C) →
      ∫ t in period2Dom, G2 t * ψ t = ∫ u in period2Dom, F2 u * (∫ v in period2Dom, F2 v * ψ (v - u)) := by
    intro ψ hψ_meas hψ_per ⟨C, hC⟩
    have hshift := period2_bilinear_nonneg hE2_meas hE2_per hE2_one (D := 2 * C) (φ := fun t => ψ t + C)
      (hψ_meas.add measurable_const) (fun t => by simp [hψ_per t])
      (fun t => by linarith [(abs_le.mp (hC t)).1]) (fun t => by linarith [(abs_le.mp (hC t)).2])
    have hψ_intG : IntegrableOn (fun t => G2 t * ψ t) period2Dom :=
      (hG2_int.const_mul C).mono' (hG2_meas.mul hψ_meas).aestronglyMeasurable <|
        ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG2_nn t)]; nlinarith [hG2_nn t, hC t]
    have hlhs : ∫ t in period2Dom, G2 t * (ψ t + C) = (∫ t in period2Dom, G2 t * ψ t) + C := by
      rw [show (fun t => G2 t * (ψ t + C)) = (fun t => G2 t * ψ t + G2 t * C) by ext t; ring,
        integral_add hψ_intG (hG2_int.mul_const C), integral_mul_const, hG2_one, one_mul]
    have hinner_add : ∀ u, ∫ v in period2Dom, F2 v * (ψ (v - u) + C) = (∫ v in period2Dom, F2 v * ψ (v - u)) + C := fun u => by
      have hψu : IntegrableOn (fun v => F2 v * ψ (v - u)) period2Dom :=
        (hF2_int.const_mul C).mono' (hF2_meas.mul (hψ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF2_nn v)]; nlinarith [hF2_nn v, hC (v - u)]
      rw [show (fun v => F2 v * (ψ (v - u) + C)) = (fun v => F2 v * ψ (v - u) + F2 v * C) by ext v; ring,
        integral_add hψu (hF2_int.mul_const C), integral_mul_const, hF2_one, one_mul]
    have h1 : IntegrableOn (fun u => F2 u * (∫ v in period2Dom, F2 v * (ψ (v - u) + C))) period2Dom := by
      have hinner_eq2 : ∀ u, ∫ v in period2Dom, F2 v * (ψ (v - u) + C) =
          (∫⁻ v in period2Dom, E2 v * ENNReal.ofReal (ψ (v - u) + C)).toReal := fun u => by
        have hint_v : IntegrableOn (fun v => F2 v * (ψ (v - u) + C)) period2Dom :=
          (hF2_int.const_mul (2 * C)).mono'
            (hF2_meas.mul ((hψ_meas.comp (measurable_id.sub measurable_const)).add measurable_const)).aestronglyMeasurable <|
            ae_of_all _ fun v => by
              have hnn : 0 ≤ ψ (v - u) + C := by linarith [(abs_le.mp (hC (v - u))).1]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF2_nn v), abs_of_nonneg hnn]
              nlinarith [hF2_nn v, (abs_le.mp (hC (v - u))).2]
        have hof := ofReal_integral_eq_lintegral_ofReal hint_v
          (ae_of_all _ fun v => mul_nonneg (hF2_nn v) (by linarith [(abs_le.mp (hC (v - u))).1]))
        rw [lintegral_congr_ae (by filter_upwards [hF2_of] with v hv; rw [ENNReal.ofReal_mul (hF2_nn v), hv])] at hof
        rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun v => mul_nonneg (hF2_nn v) (by linarith [(abs_le.mp (hC (v - u))).1]))]
      have hm2 : Measurable (fun u => ∫ v in period2Dom, F2 v * (ψ (v - u) + C)) := by
        simp_rw [hinner_eq2]
        exact ((hE2_meas.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp ((hψ_meas.comp (measurable_snd.sub measurable_fst)).add measurable_const))).lintegral_prod_right'.ennreal_toReal
      refine (hF2_int.const_mul (2 * C)).mono' (hF2_meas.mul hm2).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      have hnn : 0 ≤ ∫ v in period2Dom, F2 v * (ψ (v - u) + C) :=
        integral_nonneg fun v => mul_nonneg (hF2_nn v) (by linarith [(abs_le.mp (hC (v - u))).1])
      have hub : ∫ v in period2Dom, F2 v * (ψ (v - u) + C) ≤ 2 * C := by
        calc ∫ v in period2Dom, F2 v * (ψ (v - u) + C)
            ≤ ∫ v in period2Dom, (2 * C) * F2 v := by
              refine setIntegral_mono_on ?_ (hF2_int.const_mul (2 * C)) measurableSet_Ioc fun v _ => ?_
              · exact (hF2_int.const_mul (2 * C)).mono'
                  (hF2_meas.mul ((hψ_meas.comp (measurable_id.sub measurable_const)).add measurable_const)).aestronglyMeasurable
                  (ae_of_all _ fun w => by
                    have hnn' : 0 ≤ ψ (w - u) + C := by linarith [(abs_le.mp (hC (w - u))).1]
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF2_nn w), abs_of_nonneg hnn']
                    nlinarith [hF2_nn w, (abs_le.mp (hC (w - u))).2])
              · nlinarith [hF2_nn v, (abs_le.mp (hC (v - u))).2]
          _ = 2 * C := by rw [integral_const_mul, hF2_one, mul_one]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF2_nn u), abs_of_nonneg hnn]; nlinarith [hF2_nn u]
    have h2 : IntegrableOn (fun u => F2 u * ∫ v in period2Dom, F2 v * ψ (v - u)) period2Dom := by
      rw [show (fun u => F2 u * ∫ v in period2Dom, F2 v * ψ (v - u)) =
          (fun u => F2 u * (∫ v in period2Dom, F2 v * (ψ (v - u) + C)) - F2 u * C) by ext u; rw [hinner_add u]; ring]
      exact h1.sub (hF2_int.mul_const C)
    have hrhs : ∫ u in period2Dom, F2 u * (∫ v in period2Dom, F2 v * (ψ (v - u) + C)) =
        (∫ u in period2Dom, F2 u * ∫ v in period2Dom, F2 v * ψ (v - u)) + C := by
      simp_rw [hinner_add]
      rw [show (fun u => F2 u * ((∫ v in period2Dom, F2 v * ψ (v - u)) + C)) =
          (fun u => F2 u * (∫ v in period2Dom, F2 v * ψ (v - u)) + F2 u * C) by ext u; ring,
        integral_add h2 (hF2_int.mul_const C), integral_mul_const, hF2_one, one_mul]
    dsimp only [F2, G2] at hshift hlhs hrhs ⊢; linarith
  exact ⟨⟨F2, G2, H2, hF2_meas, hF2_nn, hF2_per, hF2_int, hF2_one,
          hG2_meas, hG2_nn, hG2_per, hG2_even, hG2_int, hG2_one,
          hH2_meas, hH2_nn, hH2_per, hH2_even, hH2_int, hH2_ae_eq, hbilin2⟩⟩

end AutocorrelationC1c
