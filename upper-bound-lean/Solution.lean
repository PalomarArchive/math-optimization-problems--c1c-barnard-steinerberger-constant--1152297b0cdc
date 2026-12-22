module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import AutocorrelationC1c.CertVerify


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory

noncomputable def autocorrBound : ℝ := (41075343 : ℝ) / (100000000 : ℝ)

theorem autocorrelation_upper_bound (f : ℝ → ℝ)
    (hf_int : Integrable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x : ℝ => f x * f (x + t)) ∧
      (∫ x : ℝ, f x * f (x + t)) ≤ autocorrBound * (∫ x : ℝ, f x) ^ 2 := by
  set I := ∫ x : ℝ, f x
  have hI_nn : 0 ≤ I := integral_nonneg hf_nn
  by_cases hI0 : I = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have hf0 : f =ᵐ[volume] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => hf_nn x) hf_int).mp hI0
      have hprod0 : (fun x : ℝ => f x * f (x + 0)) =ᵐ[volume] (0 : ℝ → ℝ) := by
        filter_upwards [hf0] with x hx
        simp [hx]
      exact (integrable_zero ℝ ℝ volume).congr hprod0.symm
    · have hf0 : f =ᵐ[volume] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => hf_nn x) hf_int).mp hI0
      have hprod0 : (fun x : ℝ => f x * f (x + 0)) =ᵐ[volume] (0 : ℝ → ℝ) := by
        filter_upwards [hf0] with x hx
        simp [hx]
      rw [integral_congr_ae hprod0]; simp only [Pi.zero_apply, integral_zero, hI0]; norm_num
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    by_contra hnot
    push Not at hnot
    let g : ℝ → ℝ := fun x => f x / I
    have hg_int : Integrable g := hf_int.div_const I
    have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x => div_nonneg (hf_nn x) hI_pos.le
    have hg_one : ∫ x : ℝ, g x = 1 := by
      dsimp only [g]; rw [integral_div, div_self hI_pos.ne']
    have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x : ℝ => g x * g (x + t)) →
        targetM ≤ ∫ x : ℝ, g x * g (x + t) := fun t ht hint_g => by
      have heq_f : (fun x : ℝ => f x * f (x + t)) = fun x : ℝ => I ^ 2 * (g x * g (x + t)) := by
        ext x; dsimp only [g]; field_simp [hI_pos.ne']
      have hint_f : Integrable (fun x : ℝ => f x * f (x + t)) := by
        rw [heq_f]; exact hint_g.const_mul (I ^ 2)
      have hlt := hnot t ht hint_f
      rw [heq_f, integral_const_mul] at hlt
      have hbd : autocorrBound = targetM := rfl
      rw [hbd] at hlt
      have hsq_pos : 0 < I ^ 2 := sq_pos_of_pos hI_pos
      nlinarith
    obtain ⟨P⟩ := construct_doubled_density g hg_int hg_nn hg_one hM
    exact doubled_density_false P

end AutocorrelationC1c
