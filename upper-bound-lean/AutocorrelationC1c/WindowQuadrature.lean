module

public import Mathlib.Topology.Order.Compact
public import AutocorrelationC1c.ConcentrationExclusion
public import AutocorrelationC1c.EnvelopeSoundness


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

noncomputable def regionQPoly (R : DualRegion) (θ : ℝ) : ℝ :=
  regQ R 0 + 2 * sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * θ)) degN

theorem continuous_sumRangeR (f : Nat → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (N : Nat) :
    Continuous (fun x => sumRangeR (fun n => f n x) N) := by
  induction N with
  | zero => simp only [sumRangeR]; exact continuous_const
  | succ n ih => simp only [sumRangeR]; exact Continuous.add ih (hf (n + 1))

theorem regionPhi_cont (R : DualRegion) : Continuous (regionPhi R) := by
  unfold regionPhi
  have hsum := continuous_sumRangeR (fun n θ => regW R n * Real.cos ((n : ℝ) * θ)) (fun n => by fun_prop) degN
  fun_prop

theorem regionQPoly_cont (R : DualRegion) : Continuous (regionQPoly R) := by
  unfold regionQPoly
  have hsum := continuous_sumRangeR (fun n θ => regQ R n * Real.cos ((n : ℝ) * θ)) (fun n => by fun_prop) degN
  fun_prop

theorem regionNegPhiDD_cont (R : DualRegion) : Continuous (regionNegPhiDD R) := by
  unfold regionNegPhiDD
  have hsum := continuous_sumRangeR (fun n θ => ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * θ)) (fun n => by fun_prop) degN
  fun_prop

theorem regionPhi_even (R : DualRegion) (θ : ℝ) : regionPhi R (-θ) = regionPhi R θ := by
  unfold regionPhi
  have hsum : ∀ N : Nat, sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (-θ))) N =
      sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * θ)) N := by
    intro N; induction N with
    | zero => simp [sumRangeR]
    | succ n ih => simp only [sumRangeR]; rw [ih, mul_neg, Real.cos_neg]
  rw [hsum]

theorem regionPhi_periodic_L0 (R : DualRegion) : Function.Periodic (fun t => regionPhi R (freqX0 * t)) periodL0 := by
  intro t
  have hx0_ne : freqX0 ≠ 0 := by unfold freqX0; norm_num
  have h2pi : freqX0 * (t + periodL0) = freqX0 * t + 2 * Real.pi := by unfold periodL0; field_simp [hx0_ne]
  dsimp only; unfold regionPhi
  have hsum : ∀ N : Nat, sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * (t + periodL0)))) N =
      sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * t))) N := by
    intro N; induction N with
    | zero => simp [sumRangeR]
    | succ n ih =>
      simp only [sumRangeR, ih]
      rw [show ((n + 1 : Nat) : ℝ) * (freqX0 * (t + periodL0)) =
          ((n + 1 : Nat) : ℝ) * (freqX0 * t) + (((n + 1 : Nat) : ℤ) : ℝ) * (2 * Real.pi) by rw [h2pi]; push_cast; ring,
        Real.cos_add_int_mul_two_pi]
  rw [hsum]

theorem regionPhi_abs_le_one (idx : Fin 7) (θ : ℝ) : |regionPhi (dualRegions[idx.1]!) θ| ≤ 1 := by
  let R := dualRegions[idx.1]!
  have hw0 : 0 < regW R 0 := region_w_pos idx 0 (Nat.zero_le _)
  have hsum_le : |sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * θ)) degN| ≤ sumRangeR (fun n => regW R n) degN := by
    refine le_trans (abs_sumRangeR_le _ _) (sumRangeR_mono _ _ degN fun n _ hn => ?_)
    rw [abs_mul, abs_of_pos (region_w_pos idx n hn)]; nlinarith [region_w_pos idx n hn, Real.abs_cos_le_one ((n : ℝ) * θ)]
  unfold regionPhi
  have htri := abs_add_le (regW R 0) (2 * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * θ)) degN)
  rw [abs_of_pos hw0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith [region_w_sum idx]

theorem regionG_decomp (R : DualRegion) (a θ : ℝ) :
    regionG R a θ = a * regionPhi R θ + regionQPoly R θ + regU1 R * Real.cos θ := by
  unfold regionG regionPhi regionQPoly
  have hsum : ∀ N : Nat, 1 ≤ N →
      sumRangeR (fun n => (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * θ)) N =
      2 * a * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * θ)) N +
      2 * sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * θ)) N + regU1 R * Real.cos θ := by
    intro N hN; induction N with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp only [sumRangeR, ↓reduceIte]; norm_num; ring
      | succ k =>
        have hne : k + 2 ≠ 1 := by omega
        change sumRangeR (fun n => (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) * Real.cos ((n : ℝ) * θ)) (k + 1) +
            (2 * (a * regW R (k + 2) + regQ R (k + 2)) + if k + 2 = 1 then regU1 R else 0) * Real.cos (((k + 2 : Nat) : ℝ) * θ) =
          2 * a * (sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * θ)) (k + 1) + regW R (k + 2) * Real.cos (((k + 2 : Nat) : ℝ) * θ)) +
          2 * (sumRangeR (fun n => regQ R n * Real.cos ((n : ℝ) * θ)) (k + 1) + regQ R (k + 2) * Real.cos (((k + 2 : Nat) : ℝ) * θ)) +
          regU1 R * Real.cos θ
        rw [ih (by omega)]; simp only [hne, ↓reduceIte]; ring
  rw [hsum degN (by unfold degN; omega)]; ring

noncomputable def extTestKernel (R : DualRegion) (t : ℝ) : ℝ :=
  if |wrapDom t| ≤ 2 * paramS then 1 else regionPhi R (freqX0 * t)

theorem extTestKernel_meas (R : DualRegion) : Measurable (extTestKernel R) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp wrapDom_meas) measurable_const)
    measurable_const ((regionPhi_cont R).comp (continuous_const.mul continuous_id)).measurable

theorem extTestKernel_periodic (R : DualRegion) : Function.Periodic (extTestKernel R) periodL0 := fun t => by
  unfold extTestKernel
  have hp := regionPhi_periodic_L0 R t
  dsimp only at hp
  rw [wrapDom_periodic t, hp]

theorem extTestKernel_abs_le_one (idx : Fin 7) (t : ℝ) : |extTestKernel (dualRegions[idx.1]!) t| ≤ 1 := by
  unfold extTestKernel; split_ifs
  · norm_num
  · exact regionPhi_abs_le_one idx (freqX0 * t)

theorem regionPhi_le_extTestKernel (idx : Fin 7) (t : ℝ) :
    regionPhi (dualRegions[idx.1]!) (freqX0 * t) ≤ extTestKernel (dualRegions[idx.1]!) t := by
  unfold extTestKernel; split_ifs
  · exact (abs_le.mp (regionPhi_abs_le_one idx (freqX0 * t))).2
  · exact le_rfl

private theorem integral_regionPhi_scaled (R : DualRegion) (u v : ℝ) :
    ∫ t in u..v, regionPhi R (freqX0 * t) =
      regW R 0 * (v - u) +
      2 * sumRangeR (fun n => regW R n * (Real.sin ((n : ℝ) * freqX0 * v) - Real.sin ((n : ℝ) * freqX0 * u)) / ((n : ℝ) * freqX0)) degN := by
  have hx0_ne : freqX0 ≠ 0 := by unfold freqX0; norm_num
  have hcos_n : ∀ n : Nat, 1 ≤ n →
      ∫ t in u..v, regW R n * Real.cos ((n : ℝ) * (freqX0 * t)) =
      regW R n * (Real.sin ((n : ℝ) * freqX0 * v) - Real.sin ((n : ℝ) * freqX0 * u)) / ((n : ℝ) * freqX0) := by
    intro n hn
    have hnx_ne : (n : ℝ) * freqX0 ≠ 0 := mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) hx0_ne
    have hd : ∀ t ∈ Set.uIcc u v,
        HasDerivAt (fun r => regW R n * Real.sin ((n : ℝ) * freqX0 * r) / ((n : ℝ) * freqX0))
          (regW R n * Real.cos ((n : ℝ) * (freqX0 * t))) t := fun t _ =>
      ((((Real.hasDerivAt_sin ((n : ℝ) * freqX0 * t)).comp t ((hasDerivAt_id t).const_mul ((n : ℝ) * freqX0))).const_mul (regW R n)).div_const _).congr_deriv
        (by rw [mul_assoc]; field_simp [hnx_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t => regW R n * Real.cos ((n : ℝ) * (freqX0 * t))).intervalIntegrable u v)]; ring
  have hsum_int : ∀ N : Nat, ∫ t in u..v, sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * t))) N =
      sumRangeR (fun n => regW R n * (Real.sin ((n : ℝ) * freqX0 * v) - Real.sin ((n : ℝ) * freqX0 * u)) / ((n : ℝ) * freqX0)) N := by
    intro N; induction N with
    | zero => simp [sumRangeR]
    | succ n ih =>
      have hc1 : Continuous (fun t => sumRangeR (fun k => regW R k * Real.cos ((k : ℝ) * (freqX0 * t))) n) :=
        continuous_sumRangeR (fun k t => regW R k * Real.cos ((k : ℝ) * (freqX0 * t))) (fun k => by fun_prop) n
      have hc2 : Continuous (fun t => regW R (n + 1) * Real.cos (((n + 1 : Nat) : ℝ) * (freqX0 * t))) := by fun_prop
      simp only [sumRangeR]
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable u v) (hc2.intervalIntegrable u v), ih, hcos_n (n + 1) (by omega)]
  unfold regionPhi
  have hcsum : Continuous (fun t => 2 * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * t))) degN) := by
    have hinner := continuous_sumRangeR (fun n t => regW R n * Real.cos ((n : ℝ) * (freqX0 * t))) (fun n => by fun_prop) degN
    fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcsum.intervalIntegrable u v),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (v - u), intervalIntegral.integral_const_mul, hsum_int degN]

theorem integral_doubleWindow_extTestKernel (R : DualRegion) :
    ∫ t in periodDom, doubleWindow t * extTestKernel R t = 4 * paramS + regionWExt R := by
  have hx0_ne : freqX0 ≠ 0 := by unfold freqX0; norm_num
  have hS_pos : 0 < paramS := by unfold paramS; norm_num
  have hL_lo := periodL0_bracket.1
  have hL_hi := periodL0_bracket.2
  have h2S_lt : 2 * paramS < periodL0 - 1 := by unfold paramS; linarith
  have hL1_lt : periodL0 - 1 < periodL0 / 2 := by linarith
  let Cphi : ℝ := |regW R 0| + 2 * sumRangeR (fun n => |regW R n|) degN
  have hCphi : ∀ t, |regionPhi R (freqX0 * t)| ≤ Cphi := fun t => by
    unfold regionPhi
    have htri := abs_add_le (regW R 0) (2 * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * t))) degN)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have hle : |sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (freqX0 * t))) degN| ≤ sumRangeR (fun n => |regW R n|) degN :=
      le_trans (abs_sumRangeR_le _ _) (sumRangeR_mono _ _ degN fun n _ _ => by
        rw [abs_mul]; nlinarith [abs_nonneg (regW R n), Real.abs_cos_le_one ((n : ℝ) * (freqX0 * t))])
    dsimp only [Cphi]; linarith
  have hint_all : ∀ u v : ℝ, IntervalIntegrable (fun t => doubleWindow t * regionPhi R (freqX0 * t)) volume u v := fun u v =>
    IntervalIntegrable.mono_fun' (g := fun _ => 2 * Cphi) intervalIntegrable_const
      (doubleWindow_meas.mul ((regionPhi_cont R).comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        dsimp only; rw [Real.norm_eq_abs, abs_mul]
        have hw : |doubleWindow x| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        nlinarith [abs_nonneg (doubleWindow x), abs_nonneg (regionPhi R (freqX0 * x)), hCphi x])
  have hint_psi : ∀ u v : ℝ, IntervalIntegrable (fun t => doubleWindow t * extTestKernel R t) volume u v := fun u v =>
    IntervalIntegrable.mono_fun' (g := fun _ => 2 * max 1 Cphi) intervalIntegrable_const
      (doubleWindow_meas.mul (extTestKernel_meas R)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        dsimp only; rw [Real.norm_eq_abs, abs_mul]
        have hw : |doubleWindow x| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        have hp : |extTestKernel R x| ≤ max 1 Cphi := by
          unfold extTestKernel; split_ifs
          · exact le_trans (by norm_num) (le_max_left 1 Cphi)
          · exact le_trans (hCphi x) (le_max_right 1 Cphi)
        nlinarith [abs_nonneg (doubleWindow x), abs_nonneg (extTestKernel R x)])
  rw [show ∫ t in periodDom, doubleWindow t * extTestKernel R t = ∫ t in (-periodL0 / 2)..(periodL0 / 2), doubleWindow t * extTestKernel R t from
    (intervalIntegral.integral_of_le (by linarith)).symm,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_psi (-periodL0 / 2) (-2 * paramS)) (hint_psi (-2 * paramS) (periodL0 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_psi (-2 * paramS) (2 * paramS)) (hint_psi (2 * paramS) (periodL0 / 2))]
  have iMid : ∫ t in (-2 * paramS)..(2 * paramS), doubleWindow t * extTestKernel R t = 4 * paramS := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hc : Set.EqOn (fun t => doubleWindow t * extTestKernel R t) (fun _ => (1 : ℝ)) (Set.Ioc (-2 * paramS) (2 * paramS)) := fun t ht => by
      have habs : |t| ≤ 2 * paramS := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      dsimp only; unfold doubleWindow extTestKernel
      rw [wrapDom_eq_self ⟨by linarith [ht.1], by linarith [ht.2]⟩]; simp [lt_of_le_of_lt habs h2S_lt, habs]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
  have iRight : ∫ t in (2 * paramS)..(periodL0 / 2), doubleWindow t * extTestKernel R t =
      ∫ t in (2 * paramS)..(periodL0 / 2), doubleWindow t * regionPhi R (freqX0 * t) := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    have hc : Set.EqOn (fun t => doubleWindow t * extTestKernel R t) (fun t => doubleWindow t * regionPhi R (freqX0 * t))
        (Set.Ioc (2 * paramS) (periodL0 / 2)) := fun t ht => by
      have hgt : ¬ |t| ≤ 2 * paramS := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      dsimp only; unfold extTestKernel; rw [wrapDom_eq_self ⟨by linarith [ht.1], ht.2⟩]; simp [hgt]
    exact setIntegral_congr_fun measurableSet_Ioc hc
  have iLeft : ∫ t in (-periodL0 / 2)..(-2 * paramS), doubleWindow t * extTestKernel R t =
      ∫ t in (2 * paramS)..(periodL0 / 2), doubleWindow t * regionPhi R (freqX0 * t) := by
    have h1 : ∫ t in (-periodL0 / 2)..(-2 * paramS), doubleWindow t * extTestKernel R t =
        ∫ t in (-periodL0 / 2)..(-2 * paramS), doubleWindow t * regionPhi R (freqX0 * t) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      have hne : ∀ᵐ t ∂volume, t ≠ -2 * paramS := by rw [ae_iff]; simp
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htne
      have hlt : t < -2 * paramS := lt_of_le_of_ne ht.2 htne
      have hgt : ¬ |t| ≤ 2 * paramS := by rw [abs_of_neg (by linarith)]; linarith
      unfold extTestKernel; rw [wrapDom_eq_self ⟨ht.1, by linarith [ht.2]⟩]; simp [hgt]
    rw [h1]
    have hcomp := intervalIntegral.integral_comp_neg (a := (-periodL0 / 2 : ℝ)) (b := (-2 * paramS))
      (fun t => doubleWindow t * regionPhi R (freqX0 * t))
    have hev : ∀ t, doubleWindow (-t) * regionPhi R (freqX0 * (-t)) = doubleWindow t * regionPhi R (freqX0 * t) := fun t => by
      rw [doubleWindow_even, mul_neg, regionPhi_even]
    simp only [hev, show -(-2 * paramS) = 2 * paramS by ring, show -(-periodL0 / 2) = periodL0 / 2 by ring] at hcomp
    exact hcomp
  have iTail : 2 * ∫ t in (2 * paramS)..(periodL0 / 2), doubleWindow t * regionPhi R (freqX0 * t) = regionWExt R := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (2 * paramS) (periodL0 - 1)) (hint_all (periodL0 - 1) (periodL0 / 2))]
    have hpart1 : ∫ t in (2 * paramS)..(periodL0 - 1), doubleWindow t * regionPhi R (freqX0 * t) =
        ∫ t in (2 * paramS)..(periodL0 - 1), regionPhi R (freqX0 * t) := by
      rw [intervalIntegral.integral_of_le h2S_lt.le, intervalIntegral.integral_of_le h2S_lt.le]
      have hne : ∀ᵐ t ∂volume, t ≠ periodL0 - 1 := by rw [ae_iff]; simp
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htne
      unfold doubleWindow; simp [show |t| < periodL0 - 1 by rw [abs_of_pos (by linarith [ht.1])]; exact lt_of_le_of_ne ht.2 htne]
    have hpart2 : ∫ t in (periodL0 - 1)..(periodL0 / 2), doubleWindow t * regionPhi R (freqX0 * t) =
        2 * ∫ t in (periodL0 - 1)..(periodL0 / 2), regionPhi R (freqX0 * t) := by
      rw [intervalIntegral.integral_of_le hL1_lt.le, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hL1_lt.le]
      have hc : Set.EqOn (fun t => doubleWindow t * regionPhi R (freqX0 * t)) (fun t => 2 * regionPhi R (freqX0 * t))
          (Set.Ioc (periodL0 - 1) (periodL0 / 2)) := fun t ht => by
        dsimp only; unfold doubleWindow; simp [show ¬ |t| < periodL0 - 1 by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]]
      exact setIntegral_congr_fun measurableSet_Ioc hc
    rw [hpart1, hpart2, integral_regionPhi_scaled R (2 * paramS) (periodL0 - 1), integral_regionPhi_scaled R (periodL0 - 1) (periodL0 / 2)]
    have hcomb : ∀ n : Nat, 1 ≤ n →
        regW R n * (Real.sin ((n : ℝ) * freqX0 * (periodL0 - 1)) - Real.sin ((n : ℝ) * freqX0 * (2 * paramS))) / ((n : ℝ) * freqX0) +
        2 * (regW R n * (Real.sin ((n : ℝ) * freqX0 * (periodL0 / 2)) - Real.sin ((n : ℝ) * freqX0 * (periodL0 - 1))) / ((n : ℝ) * freqX0)) =
        regW R n * (Real.sin ((n : ℝ) * freqX0) - Real.sin ((n : ℝ) * (2 * freqX0 * paramS))) / ((n : ℝ) * freqX0) := by
      intro n _
      have hsin_pi : Real.sin ((n : ℝ) * freqX0 * (periodL0 / 2)) = 0 := by
        rw [show (n : ℝ) * freqX0 * (periodL0 / 2) = (n : ℝ) * Real.pi by unfold periodL0; field_simp [hx0_ne]]; exact Real.sin_nat_mul_pi n
      have hsin_L1 : Real.sin ((n : ℝ) * freqX0 * (periodL0 - 1)) = -Real.sin ((n : ℝ) * freqX0) := by
        rw [show (n : ℝ) * freqX0 * (periodL0 - 1) = -((n : ℝ) * freqX0) + ((n : ℤ) : ℝ) * (2 * Real.pi) by unfold periodL0; push_cast; field_simp [hx0_ne]; ring,
          Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rw [hsin_pi, hsin_L1, show (n : ℝ) * freqX0 * (2 * paramS) = (n : ℝ) * (2 * freqX0 * paramS) by ring]; ring
    have hsum_comb :
        sumRangeR (fun n => regW R n * (Real.sin ((n : ℝ) * freqX0 * (periodL0 - 1)) - Real.sin ((n : ℝ) * freqX0 * (2 * paramS))) / ((n : ℝ) * freqX0)) degN +
        2 * sumRangeR (fun n => regW R n * (Real.sin ((n : ℝ) * freqX0 * (periodL0 / 2)) - Real.sin ((n : ℝ) * freqX0 * (periodL0 - 1))) / ((n : ℝ) * freqX0)) degN =
        sumRangeR (fun n => regW R n * (Real.sin ((n : ℝ) * freqX0) - Real.sin ((n : ℝ) * (2 * freqX0 * paramS))) / ((n : ℝ) * freqX0)) degN := by
      rw [← sumRangeR_mul_left, ← sumRangeR_add]
      have hf : ∀ N : Nat,
          sumRangeR (fun n =>
            regW R n * (Real.sin ((n : ℝ) * freqX0 * (periodL0 - 1)) - Real.sin ((n : ℝ) * freqX0 * (2 * paramS))) / ((n : ℝ) * freqX0) +
            2 * (regW R n * (Real.sin ((n : ℝ) * freqX0 * (periodL0 / 2)) - Real.sin ((n : ℝ) * freqX0 * (periodL0 - 1))) / ((n : ℝ) * freqX0))) N =
          sumRangeR (fun n => regW R n * (Real.sin ((n : ℝ) * freqX0) - Real.sin ((n : ℝ) * (2 * freqX0 * paramS))) / ((n : ℝ) * freqX0)) N := by
        intro N; induction N with | zero => simp [sumRangeR] | succ k ih => simp only [sumRangeR, ih, hcomb (k + 1) (by omega)]
      exact hf degN
    unfold regionWExt; linarith [hsum_comb]
  rw [iMid, iRight, iLeft]; linarith

theorem corr_extTestKernel_upper (P1 : PeriodizedDensity) (idx : Fin 7) :
    let R := dualRegions[idx.1]!
    ∫ t in periodDom, P1.G t * extTestKernel R t ≤ targetM * (4 * paramS + regionWExt R) + (1 - 2 * targetM) := by
  intro R
  have hdom_fin : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hMW_int : IntegrableOn (fun t => targetM * doubleWindow t * extTestKernel R t) periodDom :=
    (integrableOn_const (C := 2 * targetM) hdom_fin).mono'
      ((measurable_const.mul doubleWindow_meas).mul (extTestKernel_meas R)).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hm : 0 ≤ targetM := by unfold targetM; norm_num
        have hw : |doubleWindow t| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        rw [abs_of_nonneg hm]
        have h1 : |doubleWindow t| * |extTestKernel R t| ≤ 2 := by nlinarith [abs_nonneg (doubleWindow t), abs_nonneg (extTestKernel R t), extTestKernel_abs_le_one idx t]
        nlinarith)
  have hH_int : IntegrableOn (fun t => P1.H t * extTestKernel R t) periodDom :=
    P1.H_int.mono' (P1.H_meas.mul (extTestKernel_meas R)).aestronglyMeasurable <|
      ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P1.H_nn t)]; nlinarith [P1.H_nn t, extTestKernel_abs_le_one idx t]
  have hsplit : ∫ t in periodDom, P1.G t * extTestKernel R t =
      (∫ t in periodDom, targetM * doubleWindow t * extTestKernel R t) + (∫ t in periodDom, P1.H t * extTestKernel R t) := by
    rw [← integral_add hMW_int hH_int]; exact integral_congr_ae (by filter_upwards [P1.H_ae_eq] with t ht; rw [ht]; ring)
  have hMW_eq : ∫ t in periodDom, targetM * doubleWindow t * extTestKernel R t = targetM * (4 * paramS + regionWExt R) := by
    rw [show (fun t => targetM * doubleWindow t * extTestKernel R t) = fun t => targetM * (doubleWindow t * extTestKernel R t) by ext t; ring,
      integral_const_mul, integral_doubleWindow_extTestKernel R]
  have hH_le : ∫ t in periodDom, P1.H t * extTestKernel R t ≤ 1 - 2 * targetM := by
    rw [← P1.H_integral]
    exact setIntegral_mono_on hH_int P1.H_int periodDom_meas fun t _ => by
      nlinarith [P1.H_nn t, (abs_le.mp (extTestKernel_abs_le_one idx t)).2]
  linarith

theorem regionPhi_second_order_lb (R : DualRegion) (θ : ℝ) :
    ∃ sStar ∈ Set.Icc (-(2 * freqX0 * paramS)) (2 * freqX0 * paramS),
      ∃ c1 : ℝ, ∀ r : ℝ, |r| ≤ 2 * paramS →
        regionPhi R θ + c1 * r - (max 0 (regionNegPhiDD R (θ - sStar)) / 2) * r ^ 2 ≤ regionPhi R (θ - freqX0 * r) := by
  have hx0_pos : 0 < freqX0 := by unfold freqX0; norm_num
  have hS_pos : 0 < paramS := by unfold paramS; norm_num
  obtain ⟨sStar, hsStar_mem, hsStar_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by linarith [mul_pos hx0_pos hS_pos], by linarith [mul_pos hx0_pos hS_pos]⟩ :
      (Set.Icc (-(2 * freqX0 * paramS)) (2 * freqX0 * paramS)).Nonempty)
    (continuous_const.max ((regionNegPhiDD_cont R).comp (continuous_const.sub continuous_id))).continuousOn
  let M : ℝ := max 0 (regionNegPhiDD R (θ - sStar))
  let f : ℝ → ℝ := fun r => regionPhi R (θ - freqX0 * r)
  let f' : ℝ → ℝ := fun r => 2 * freqX0 * sumRangeR (fun n => ((n : ℝ) * regW R n) * Real.sin ((n : ℝ) * (θ - freqX0 * r))) degN
  let f'' : ℝ → ℝ := fun r => -regionNegPhiDD R (θ - freqX0 * r)
  have hf_deriv : ∀ r, HasDerivAt f (f' r) r := fun r => by
    have hsum_d : ∀ N : Nat,
        HasDerivAt (fun t => sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * (θ - freqX0 * t))) N)
          (freqX0 * sumRangeR (fun n => ((n : ℝ) * regW R n) * Real.sin ((n : ℝ) * (θ - freqX0 * r))) N) r := by
      intro N; induction N with
      | zero => simpa [sumRangeR] using hasDerivAt_const r (0 : ℝ)
      | succ n ih =>
        simp only [sumRangeR]
        have hd_arg : HasDerivAt (fun t => ((n + 1 : Nat) : ℝ) * (θ - freqX0 * t)) (-(((n + 1 : Nat) : ℝ) * freqX0)) r :=
          (((hasDerivAt_const r θ).sub ((hasDerivAt_id r).const_mul freqX0)).const_mul ((n + 1 : Nat) : ℝ)).congr_deriv (by ring)
        exact (ih.add (((Real.hasDerivAt_cos _).comp r hd_arg).const_mul (regW R (n + 1)))).congr_deriv (by ring)
    exact ((hasDerivAt_const r (regW R 0)).add ((hsum_d degN).const_mul 2)).congr_deriv (by dsimp only [f']; ring)
  have hf'_deriv : ∀ r, HasDerivAt f' (f'' r) r := fun r => by
    have hsum_d : ∀ N : Nat,
        HasDerivAt (fun t => sumRangeR (fun n => ((n : ℝ) * regW R n) * Real.sin ((n : ℝ) * (θ - freqX0 * t))) N)
          (-freqX0 * sumRangeR (fun n => ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * (θ - freqX0 * r))) N) r := by
      intro N; induction N with
      | zero => simpa [sumRangeR] using hasDerivAt_const r (0 : ℝ)
      | succ n ih =>
        simp only [sumRangeR]
        have hd_arg : HasDerivAt (fun t => ((n + 1 : Nat) : ℝ) * (θ - freqX0 * t)) (-(((n + 1 : Nat) : ℝ) * freqX0)) r :=
          (((hasDerivAt_const r θ).sub ((hasDerivAt_id r).const_mul freqX0)).const_mul ((n + 1 : Nat) : ℝ)).congr_deriv (by ring)
        exact (ih.add (((Real.hasDerivAt_sin _).comp r hd_arg).const_mul (((n + 1 : Nat) : ℝ) * regW R (n + 1)))).congr_deriv (by ring)
    exact ((hsum_d degN).const_mul (2 * freqX0)).congr_deriv (by dsimp only [f'']; unfold regionNegPhiDD; ring)
  let h : ℝ → ℝ := fun r => f r - f 0 - f' 0 * r + (M / 2) * r ^ 2
  let h' : ℝ → ℝ := fun r => f' r - f' 0 + M * r
  let h'' : ℝ → ℝ := fun r => f'' r + M
  have hh_d : ∀ r, HasDerivAt h (h' r) r := fun r =>
    ((((hf_deriv r).sub (hasDerivAt_const r (f 0))).sub ((hasDerivAt_id r).const_mul (f' 0))).add ((hasDerivAt_pow 2 r).const_mul (M / 2))).congr_deriv (by dsimp only [h']; ring)
  have hh'_d : ∀ r, HasDerivAt h' (h'' r) r := fun r =>
    (((hf'_deriv r).sub (hasDerivAt_const r (f' 0))).add ((hasDerivAt_id r).const_mul M)).congr_deriv (by dsimp only [h'']; ring)
  have hh''_nn : ∀ r, |r| ≤ 2 * paramS → 0 ≤ h'' r := fun r hr => by
    have hmem : freqX0 * r ∈ Set.Icc (-(2 * freqX0 * paramS)) (2 * freqX0 * paramS) :=
      abs_le.mp (by rw [abs_mul, abs_of_pos hx0_pos]; nlinarith)
    have hle : regionNegPhiDD R (θ - freqX0 * r) ≤ M := le_trans (le_max_right 0 _) (hsStar_max hmem)
    dsimp only [h'', f'']; linarith
  have hh0 : h 0 = 0 := by dsimp only [h]; ring
  have hh'0 : h' 0 = 0 := by dsimp only [h']; ring
  refine ⟨sStar, hsStar_mem, f' 0, fun r hr => ?_⟩
  have hge : 0 ≤ h r := by
    by_cases hr0 : 0 ≤ r
    · have h1 : ∀ t ∈ Set.Icc (0 : ℝ) r, 0 ≤ h' t := fun t ht => by
        linarith [mono_of_hasDerivAt_nonneg ht.1 (fun u _ => hh'_d u)
          (fun u hu => hh''_nn u (by rw [abs_of_nonneg hu.1]; linarith [ht.2, hu.2, (abs_le.mp hr).2])), hh'0]
      linarith [mono_of_hasDerivAt_nonneg hr0 (fun t _ => hh_d t) h1, hh0]
    · have hr_le := le_of_not_ge hr0
      have h1 : ∀ t ∈ Set.Icc r 0, h' t ≤ 0 := fun t ht => by
        linarith [mono_of_hasDerivAt_nonneg ht.2 (fun u _ => hh'_d u)
          (fun u hu => hh''_nn u (by rw [abs_of_nonpos hu.2]; linarith [ht.1, hu.1, (abs_le.mp hr).1])), hh'0]
      linarith [mono_of_hasDerivAt_nonneg (f := fun t => -h t) (f' := fun t => -h' t) hr_le
        (fun t _ => (hh_d t).neg) (fun t ht => by linarith [h1 t ht]), hh0]
  dsimp only [h, f] at hge
  rw [show regionPhi R (θ - freqX0 * 0) = regionPhi R θ by ring_nf] at hge; linarith

end AutocorrelationC1c
