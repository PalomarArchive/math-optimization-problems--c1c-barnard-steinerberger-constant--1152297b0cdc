module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Barnard-Steinerberger Autocorrelation Constant (`C_{1c}`) — Lower Bound Challenge

Formal statement of the lower bound
`C_{1c} >= 410378195722515456620959705443425185743805 / 10 ^ 42`
for the Barnard-Steinerberger autocorrelation constant (`teorth/optimizationproblems` constant `1c`):
for every nonnegative `f ∈ L^1(ℝ)` with `∫ x, f x * f (x + t)` integrable for `t ∈ [0, 1]`,
`min_{t ∈ [0, 1]} ∫ x, f x * f (x + t) dx ≤ C * (∫ x, f x dx)^2`.
-/

@[expose] public section

open MeasureTheory Set

namespace C1cLB

/-- Lower bound admissibility for constants `C : ℝ` in the Barnard-Steinerberger
autocorrelation inequality. -/
def AdmissibleC1c (C : ℝ) : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ x, 0 ≤ f x) →
    Integrable f volume →
    (∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x => f x * f (x + t)) volume) →
    ∃ t ∈ Icc (0 : ℝ) 1, ∫ x, f x * f (x + t) ≤ C * (∫ x, f x) ^ 2

/-- Certified lower bound: `410378195722515456620959705443425185743805 / 10^42 ≤ C`. -/
theorem c1c_lower_bound (C : ℝ) (hC : AdmissibleC1c C) :
    (410378195722515456620959705443425185743805 : ℝ) / 10 ^ 42 ≤ C := by
  sorry

end C1cLB
