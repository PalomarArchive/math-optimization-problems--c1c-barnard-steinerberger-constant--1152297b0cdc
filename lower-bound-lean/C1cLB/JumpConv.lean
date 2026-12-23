module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set

namespace C1cLB

noncomputable def tp (r : Nat) (u : ℝ) : ℝ :=
  if 0 < u then u ^ r / (Nat.factorial r : ℝ) else 0

lemma tp_of_pos {r : Nat} {u : ℝ} (hu : 0 < u) :
    tp r u = u ^ r / (Nat.factorial r : ℝ) := by
  simp [tp, hu]

lemma tp_of_nonpos {r : Nat} {u : ℝ} (hu : u ≤ 0) :
    tp r u = 0 := by
  simp [tp, not_lt.mpr hu]

lemma tp_nonneg (r : Nat) (u : ℝ) : 0 ≤ tp r u := by
  unfold tp; split_ifs with h
  · exact div_nonneg (pow_nonneg h.le _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma beta_integral_pow (p q : Nat) (a b : ℝ) (_hab : a ≤ b) :
    ∫ x in a..b, ((x - a) ^ p / (Nat.factorial p : ℝ)) * ((b - x) ^ q / (Nat.factorial q : ℝ)) =
      (b - a) ^ (p + q + 1) / (Nat.factorial (p + q + 1) : ℝ) := by
  induction q generalizing p with
  | zero =>
    have hd : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => (t - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ))
          ((x - a) ^ p / (Nat.factorial p : ℝ)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => (t - a) ^ (p + 1)) (((p + 1 : Nat) : ℝ) * (x - a) ^ p * 1) x :=
        ((hasDerivAt_id' x).sub_const a).pow (p + 1)
      have h2 := h1.div_const (Nat.factorial (p + 1) : ℝ)
      have hp1 : ((p + 1 : Nat) : ℝ) ≠ 0 := by positivity
      have hfac : (Nat.factorial (p + 1) : ℝ) = ((p + 1 : Nat) : ℝ) * (Nat.factorial p : ℝ) := by
        exact_mod_cast Nat.factorial_succ p
      convert h2 using 1
      rw [hfac]; field_simp [hp1]
    have hcont : ContinuousOn (fun x => (x - a) ^ p / (Nat.factorial p : ℝ)) (Set.uIcc a b) := by
      fun_prop
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp [sub_self, zero_pow (Nat.succ_ne_zero p)]
  | succ q ih =>
    have hd : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => ((t - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) *
                              ((b - t) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)))
          (((x - a) ^ p / (Nat.factorial p : ℝ)) * ((b - x) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) -
           ((x - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) * ((b - x) ^ q / (Nat.factorial q : ℝ))) x := by
      intro x _
      have hL : HasDerivAt (fun t => (t - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ))
          ((x - a) ^ p / (Nat.factorial p : ℝ)) x := by
        have h1 : HasDerivAt (fun t => (t - a) ^ (p + 1)) (((p + 1 : Nat) : ℝ) * (x - a) ^ p * 1) x :=
          ((hasDerivAt_id' x).sub_const a).pow (p + 1)
        have h2 := h1.div_const (Nat.factorial (p + 1) : ℝ)
        have hp1 : ((p + 1 : Nat) : ℝ) ≠ 0 := by positivity
        have hfac : (Nat.factorial (p + 1) : ℝ) = ((p + 1 : Nat) : ℝ) * (Nat.factorial p : ℝ) := by
          exact_mod_cast Nat.factorial_succ p
        convert h2 using 1
        rw [hfac]; field_simp [hp1]
      have hR : HasDerivAt (fun t => (b - t) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ))
          (-((b - x) ^ q / (Nat.factorial q : ℝ))) x := by
        have h1 : HasDerivAt (fun t => (b - t) ^ (q + 1))
            (((q + 1 : Nat) : ℝ) * (b - x) ^ q * (-1)) x := by
          have hsub : HasDerivAt (fun t => b - t) (-1) x := by
            have := (hasDerivAt_const x b).sub (hasDerivAt_id' x)
            have heq : (fun t => b - t) = (fun _ => b) - (fun t => t) := rfl
            rw [heq]; convert this using 1; ring
          exact hsub.pow (q + 1)
        have h2 := h1.div_const (Nat.factorial (q + 1) : ℝ)
        have hq1 : ((q + 1 : Nat) : ℝ) ≠ 0 := by positivity
        have hfac : (Nat.factorial (q + 1) : ℝ) = ((q + 1 : Nat) : ℝ) * (Nat.factorial q : ℝ) := by
          exact_mod_cast Nat.factorial_succ q
        convert h2 using 1
        rw [hfac]; field_simp [hq1]
      convert hL.mul hR using 1; ring
    have hc1 : IntervalIntegrable (fun x => ((x - a) ^ p / (Nat.factorial p : ℝ)) *
        ((b - x) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ))) volume a b := by
      exact (by fun_prop : Continuous _).intervalIntegrable a b
    have hc2 : IntervalIntegrable (fun x => ((x - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) *
        ((b - x) ^ q / (Nat.factorial q : ℝ))) volume a b := by
      exact (by fun_prop : Continuous _).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.sub hc2)
    rw [intervalIntegral.integral_sub hc1 hc2] at hftc
    simp only [sub_self, zero_pow (Nat.succ_ne_zero p), zero_pow (Nat.succ_ne_zero q),
      zero_div, zero_mul, mul_zero, sub_self] at hftc
    have hstep := sub_eq_zero.mp hftc
    rw [hstep, ih (p + 1)]
    have hidx : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
    rw [hidx]

lemma integrable_tp_mul_tp (p q : Nat) (a b : ℝ) :
    Integrable (fun x : ℝ => tp p (x - a) * tp q (b - x)) volume := by
  by_cases hab : a < b
  · have heq : (fun x : ℝ => tp p (x - a) * tp q (b - x)) =
        Set.indicator (Ioo a b) (fun x => ((x - a) ^ p / (Nat.factorial p : ℝ)) *
          ((b - x) ^ q / (Nat.factorial q : ℝ))) := by
      funext x
      by_cases hx : x ∈ Ioo a b
      · have h1 : 0 < x - a := sub_pos.mpr hx.1
        have h2 : 0 < b - x := sub_pos.mpr hx.2
        simp [Set.indicator_of_mem hx, tp, h1, h2]
      · simp only [Set.indicator_of_notMem hx]
        by_cases h1 : 0 < x - a
        · have h2 : ¬ (0 < b - x) := by intro hh; exact hx ⟨by linarith, by linarith⟩
          simp [tp, h1, h2]
        · simp [tp, h1]
    rw [heq]
    refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_
    have hc : ContinuousOn (fun x => ((x - a) ^ p / (Nat.factorial p : ℝ)) *
        ((b - x) ^ q / (Nat.factorial q : ℝ))) (Icc a b) := by fun_prop
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · have heq : (fun x : ℝ => tp p (x - a) * tp q (b - x)) = fun _ => 0 := by
      funext x
      by_cases h1 : 0 < x - a
      · have h2 : ¬ (0 < b - x) := by linarith
        simp [tp, h1, h2]
      · simp [tp, h1]
    rw [heq]; exact integrable_zero ℝ ℝ volume

lemma integral_tp_mul_tp (p q : Nat) (a b : ℝ) :
    ∫ x : ℝ, tp p (x - a) * tp q (b - x) = tp (p + q + 1) (b - a) := by
  by_cases hab : a < b
  · have heq : (fun x : ℝ => tp p (x - a) * tp q (b - x)) =
        Set.indicator (Ioo a b) (fun x => ((x - a) ^ p / (Nat.factorial p : ℝ)) *
          ((b - x) ^ q / (Nat.factorial q : ℝ))) := by
      funext x
      by_cases hx : x ∈ Ioo a b
      · have h1 : 0 < x - a := sub_pos.mpr hx.1
        have h2 : 0 < b - x := sub_pos.mpr hx.2
        simp [Set.indicator_of_mem hx, tp, h1, h2]
      · simp only [Set.indicator_of_notMem hx]
        by_cases h1 : 0 < x - a
        · have h2 : ¬ (0 < b - x) := by intro hh; exact hx ⟨by linarith, by linarith⟩
          simp [tp, h1, h2]
        · simp [tp, h1]
    rw [heq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le, beta_integral_pow p q a b hab.le]
    simp [tp, sub_pos.mpr hab]
  · have heq : (fun x : ℝ => tp p (x - a) * tp q (b - x)) = fun _ => 0 := by
      funext x
      by_cases h1 : 0 < x - a
      · have h2 : ¬ (0 < b - x) := by linarith
        simp [tp, h1, h2]
      · simp [tp, h1]
    rw [heq, integral_zero]
    simp [tp, show ¬ (0 < b - a) by linarith]

end C1cLB
