module

public import AutocorrelationC1c.DualityContradiction


@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory Set

noncomputable def autocorrBound : ℝ := (8215343 : ℝ) / (20000000 : ℝ)

theorem autocorrelation_upper_bound (f : ℝ → ℝ)
    (hf_int : Integrable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x : ℝ => f x * f (x + t)) ∧
      (∫ x : ℝ, f x * f (x + t)) ≤ autocorrBound * (∫ x : ℝ, f x) ^ 2 := by
  have hI_nn : 0 ≤ ∫ x : ℝ, f x := integral_nonneg hf_nn
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hf0 : f =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hI0.symm
    have hprod0 : (fun x : ℝ => f x * f (x + 0)) =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [hf0] with x hx; simp [hx]
    refine ⟨(integrable_zero ℝ ℝ volume).congr hprod0.symm, ?_⟩
    rw [integral_congr_ae hprod0, integral_zero, ← hI0]; norm_num
  · by_contra hcontra
    have hbad : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x : ℝ => f x * f (x + t)) →
        autocorrBound * (∫ x : ℝ, f x) ^ 2 < ∫ x : ℝ, f x * f (x + t) :=
      fun t ht hi => lt_of_not_ge (fun hle => hcontra ⟨t, ht, hi, hle⟩)
    let I : ℝ := ∫ x : ℝ, f x
    let g : ℝ → ℝ := fun x => f x / I
    have hg_int : Integrable g := hf_int.div_const I
    have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x => div_nonneg (hf_nn x) hI_pos.le
    have hg_one : ∫ x : ℝ, g x = 1 := by dsimp only [g]; rw [integral_div, div_self hI_pos.ne']
    have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x : ℝ => g x * g (x + t)) →
        targetM ≤ ∫ x : ℝ, g x * g (x + t) := fun t ht hi => by
      have hp : Integrable (fun x : ℝ => f x * f (x + t)) := by
        have hid : (fun x : ℝ => f x * f (x + t)) =
            fun x : ℝ => g x * g (x + t) * I ^ 2 := by
          ext x
          have hne : I ≠ 0 := hI_pos.ne'
          dsimp only [g]
          field_simp
        rw [hid]
        exact hi.mul_const _
      have hgt : autocorrBound * I ^ 2 < ∫ x : ℝ, f x * f (x + t) := hbad t ht hp
      rw [show (fun x : ℝ => g x * g (x + t)) = fun x : ℝ => (f x * f (x + t)) / I ^ 2 by ext x; dsimp only [g]; ring,
        integral_div, show targetM = autocorrBound from rfl, le_div_iff₀ (sq_pos_of_pos hI_pos)]
      exact hgt.le
    obtain ⟨P⟩ := construct_periodized_density g hg_int hg_nn hg_one hM
    exact periodized_density_contradiction P

end AutocorrelationC1c
