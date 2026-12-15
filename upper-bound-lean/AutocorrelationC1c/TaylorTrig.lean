module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import AutocorrelationC1c.TrigTables


@[expose] public section

namespace AutocorrelationC1c

noncomputable def freqX0 : ℝ := (4493409458 : ℝ) / (1000000000 : ℝ)
noncomputable def targetM : ℝ := (8215343 : ℝ) / (20000000 : ℝ)
noncomputable def paramR : ℝ := (443 : ℝ) / (100000 : ℝ)
noncomputable def paramAlpha : ℝ := (67 : ℝ) / (200 : ℝ)
noncomputable def paramR1 : ℝ := (1 + paramAlpha) * paramR / 2
noncomputable def paramR2 : ℝ := (1 - paramAlpha) * paramR / 2
noncomputable def paramS : ℝ := (269 : ℝ) / (20000 : ℝ)
noncomputable def paramRho : ℝ := (21 : ℝ) / (12500 : ℝ)

noncomputable def periodL0 : ℝ := 2 * Real.pi / freqX0
noncomputable def thetaZero : ℝ := -Real.sin freqX0 / freqX0
noncomputable def deficitDelta : ℝ := 1 - 2 * targetM * (1 + thetaZero)
noncomputable def gridStep : ℝ := Real.pi / (768 : ℝ)

theorem mono_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hslope : 0 ≤ (f b - f a) / (b - a) := heq ▸ hnn c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hdiff : 0 ≤ f b - f a := by
      have := mul_nonneg hslope (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    linarith

noncomputable def cosTaylorPoly : Nat → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x =>
    cosTaylorPoly n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 2) / ((Nat.factorial (2 * n + 2) : Nat) : ℝ)

noncomputable def sinTaylorPoly : Nat → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
    sinTaylorPoly n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 3) / ((Nat.factorial (2 * n + 3) : Nat) : ℝ)

private theorem cosTaylorPoly_zero (n : Nat) : cosTaylorPoly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cosTaylorPoly, ih]

private theorem sinTaylorPoly_zero (n : Nat) : sinTaylorPoly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sinTaylorPoly, ih]

private theorem hasDerivAt_sinTaylorPoly (n : Nat) (x : ℝ) :
    HasDerivAt (sinTaylorPoly n) (cosTaylorPoly n x) x := by
  induction n with
  | zero =>
    simpa [sinTaylorPoly, cosTaylorPoly] using hasDerivAt_id' x
  | succ n ih =>
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (2 * n + 3) / ((Nat.factorial (2 * n + 3) : Nat) : ℝ))
        ((-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 2) / ((Nat.factorial (2 * n + 2) : Nat) : ℝ)) x := by
      have hp := ((hasDerivAt_pow (2 * n + 3) x).const_mul ((-1 : ℝ) ^ (n + 1))).div_const
        ((Nat.factorial (2 * n + 3) : Nat) : ℝ)
      refine hp.congr_deriv ?_
      have hfac : (Nat.factorial (2 * n + 3) : ℝ) = ((2 * n + 3 : Nat) : ℝ) * (Nat.factorial (2 * n + 2) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * n + 2)
      have hne1 : ((2 * n + 3 : Nat) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * n + 2) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * n + 2)
      rw [show 2 * n + 3 - 1 = 2 * n + 2 by omega, hfac]; field_simp [hne1, hne2]
    exact ih.add hterm

private theorem hasDerivAt_cosTaylorPoly_succ (n : Nat) (x : ℝ) :
    HasDerivAt (cosTaylorPoly (n + 1)) (-sinTaylorPoly n x) x := by
  induction n with
  | zero =>
    have h0 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-1 : ℝ) * t ^ 2 / (2 : ℝ)) (-x) x := by
      have hp := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_pow 2 x).const_mul (-1 : ℝ)).div_const 2)
      refine hp.congr_deriv ?_; ring
    simpa [cosTaylorPoly, sinTaylorPoly, Nat.factorial] using h0
  | succ n ih =>
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 2) * t ^ (2 * n + 4) / ((Nat.factorial (2 * n + 4) : Nat) : ℝ))
        (-((-1 : ℝ) ^ (n + 1) * x ^ (2 * n + 3) / ((Nat.factorial (2 * n + 3) : Nat) : ℝ))) x := by
      have hp := ((hasDerivAt_pow (2 * n + 4) x).const_mul ((-1 : ℝ) ^ (n + 2))).div_const
        ((Nat.factorial (2 * n + 4) : Nat) : ℝ)
      refine hp.congr_deriv ?_
      have hfac : (Nat.factorial (2 * n + 4) : ℝ) = ((2 * n + 4 : Nat) : ℝ) * (Nat.factorial (2 * n + 3) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * n + 3)
      have hne1 : ((2 * n + 4 : Nat) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * n + 3) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * n + 3)
      rw [show 2 * n + 4 - 1 = 2 * n + 3 by omega, hfac, pow_succ]; field_simp [hne1, hne2]
    have hsum := ih.add hterm
    refine hsum.congr_deriv ?_
    simp [sinTaylorPoly]; ring

theorem alternating_trig_taylor (k : Nat) :
    (∀ x ≥ 0, Real.cos x ≤ cosTaylorPoly (2 * k) x) ∧
    (∀ x ≥ 0, Real.sin x ≤ sinTaylorPoly (2 * k) x) ∧
    (∀ x ≥ 0, cosTaylorPoly (2 * k + 1) x ≤ Real.cos x) ∧
    (∀ x ≥ 0, sinTaylorPoly (2 * k + 1) x ≤ Real.sin x) := by
  induction k with
  | zero =>
    have hcos0 : ∀ x ≥ 0, Real.cos x ≤ cosTaylorPoly 0 x := fun x _ => by
      simpa [cosTaylorPoly] using Real.cos_le_one x
    have hsin0 : ∀ x ≥ 0, Real.sin x ≤ sinTaylorPoly 0 x := fun x hx => by
      have h := mono_of_hasDerivAt_nonneg (f := fun t => sinTaylorPoly 0 t - Real.sin t)
        (f' := fun t => cosTaylorPoly 0 t - Real.cos t) hx
        (fun t _ => (hasDerivAt_sinTaylorPoly 0 t).sub (Real.hasDerivAt_sin t))
        (fun t ht => by linarith [hcos0 t ht.1])
      simp only [sinTaylorPoly_zero, Real.sin_zero, sub_self] at h; linarith
    have hcos1 : ∀ x ≥ 0, cosTaylorPoly 1 x ≤ Real.cos x := fun x hx => by
      have h := mono_of_hasDerivAt_nonneg (f := fun t => Real.cos t - cosTaylorPoly 1 t)
        (f' := fun t => sinTaylorPoly 0 t - Real.sin t) hx
        (fun t _ => ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosTaylorPoly_succ 0 t)).congr_deriv (by ring))
        (fun t ht => by linarith [hsin0 t ht.1])
      simp only [cosTaylorPoly_zero, Real.cos_zero, sub_self] at h; linarith
    have hsin1 : ∀ x ≥ 0, sinTaylorPoly 1 x ≤ Real.sin x := fun x hx => by
      have h := mono_of_hasDerivAt_nonneg (f := fun t => Real.sin t - sinTaylorPoly 1 t)
        (f' := fun t => Real.cos t - cosTaylorPoly 1 t) hx
        (fun t _ => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinTaylorPoly 1 t))
        (fun t ht => by linarith [hcos1 t ht.1])
      simp only [sinTaylorPoly_zero, Real.sin_zero, sub_self] at h; linarith
    exact ⟨hcos0, hsin0, hcos1, hsin1⟩
  | succ k ih =>
    have hcosE : ∀ x ≥ 0, Real.cos x ≤ cosTaylorPoly (2 * (k + 1)) x := fun x hx => by
      have h := mono_of_hasDerivAt_nonneg (f := fun t => cosTaylorPoly (2 * k + 2) t - Real.cos t)
        (f' := fun t => Real.sin t - sinTaylorPoly (2 * k + 1) t) hx
        (fun t _ => ((hasDerivAt_cosTaylorPoly_succ (2 * k + 1) t).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
        (fun t ht => by linarith [ih.2.2.2 t ht.1])
      simp only [cosTaylorPoly_zero, Real.cos_zero, sub_self] at h
      simpa [Nat.mul_add] using show Real.cos x ≤ cosTaylorPoly (2 * k + 2) x by linarith
    have hsinE : ∀ x ≥ 0, Real.sin x ≤ sinTaylorPoly (2 * (k + 1)) x := fun x hx => by
      have h := mono_of_hasDerivAt_nonneg (f := fun t => sinTaylorPoly (2 * (k + 1)) t - Real.sin t)
        (f' := fun t => cosTaylorPoly (2 * (k + 1)) t - Real.cos t) hx
        (fun t _ => (hasDerivAt_sinTaylorPoly (2 * (k + 1)) t).sub (Real.hasDerivAt_sin t))
        (fun t ht => by linarith [hcosE t ht.1])
      simp only [sinTaylorPoly_zero, Real.sin_zero, sub_self] at h; linarith
    have hcosO : ∀ x ≥ 0, cosTaylorPoly (2 * (k + 1) + 1) x ≤ Real.cos x := fun x hx => by
      have h := mono_of_hasDerivAt_nonneg (f := fun t => Real.cos t - cosTaylorPoly (2 * (k + 1) + 1) t)
        (f' := fun t => sinTaylorPoly (2 * (k + 1)) t - Real.sin t) hx
        (fun t _ => ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosTaylorPoly_succ (2 * (k + 1)) t)).congr_deriv (by ring))
        (fun t ht => by linarith [hsinE t ht.1])
      simp only [cosTaylorPoly_zero, Real.cos_zero, sub_self] at h; linarith
    have hsinO : ∀ x ≥ 0, sinTaylorPoly (2 * (k + 1) + 1) x ≤ Real.sin x := fun x hx => by
      have h := mono_of_hasDerivAt_nonneg (f := fun t => Real.sin t - sinTaylorPoly (2 * (k + 1) + 1) t)
        (f' := fun t => Real.cos t - cosTaylorPoly (2 * (k + 1) + 1) t) hx
        (fun t _ => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinTaylorPoly (2 * (k + 1) + 1) t))
        (fun t ht => by linarith [hcosO t ht.1])
      simp only [sinTaylorPoly_zero, Real.sin_zero, sub_self] at h; linarith
    exact ⟨hcosE, hsinE, hcosO, hsinO⟩

theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := (alternating_trig_taylor 1).1 x hx
  simp only [cosTaylorPoly, Nat.factorial] at h
  norm_num at h; linarith

private theorem hasDerivAt_shifted_sin (b t : ℝ) :
    HasDerivAt (fun r => Real.sin (b + r)) (Real.cos (b + t)) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (b + t)).comp t ((hasDerivAt_const t b).add (hasDerivAt_id t))

private theorem hasDerivAt_shifted_cos (b t : ℝ) :
    HasDerivAt (fun r => Real.cos (b + r)) (-Real.sin (b + t)) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (b + t)).comp t ((hasDerivAt_const t b).add (hasDerivAt_id t))

theorem cos_taylor_rem2 (a u : ℝ) :
    |Real.cos (a + u) - (Real.cos a - Real.sin a * u)| ≤ u ^ 2 / 2 := by
  have hpos : ∀ (b t : ℝ), 0 ≤ t →
      |Real.cos (b + t) - (Real.cos b - Real.sin b * t)| ≤ t ^ 2 / 2 := by
    intro b t ht
    have hsin : ∀ s ≥ 0, |Real.sin (b + s) - Real.sin b| ≤ s := by
      intro s hs; rw [abs_le]; constructor
      · have h := mono_of_hasDerivAt_nonneg (f := fun r => r + Real.sin (b + r) - Real.sin b)
          (f' := fun r => 1 + Real.cos (b + r)) hs
          (fun r _ => (((hasDerivAt_id r).add (hasDerivAt_shifted_sin b r)).sub
            (hasDerivAt_const r (Real.sin b))).congr_deriv (by ring))
          (fun r _ => by linarith [Real.neg_one_le_cos (b + r)])
        simp only [add_zero] at h; linarith
      · have h := mono_of_hasDerivAt_nonneg (f := fun r => r - Real.sin (b + r) + Real.sin b)
          (f' := fun r => 1 - Real.cos (b + r)) hs
          (fun r _ => (((hasDerivAt_id r).sub (hasDerivAt_shifted_sin b r)).add
            (hasDerivAt_const r (Real.sin b))).congr_deriv (by ring))
          (fun r _ => by linarith [Real.cos_le_one (b + r)])
        simp only [add_zero] at h; linarith
    rw [abs_le]; constructor
    · have h := mono_of_hasDerivAt_nonneg
        (f := fun s => Real.cos (b + s) - (Real.cos b - Real.sin b * s) + s ^ 2 / 2)
        (f' := fun s => -(Real.sin (b + s) - Real.sin b) + s) ht
        (fun s _ => (((hasDerivAt_shifted_cos b s).sub
          ((hasDerivAt_const s (Real.cos b)).sub ((hasDerivAt_const s (Real.sin b)).mul (hasDerivAt_id s)))).add
          ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring))
        (fun s hs => by linarith [(abs_le.mp (hsin s hs.1)).2])
      simp only [add_zero] at h; linarith
    · have h := mono_of_hasDerivAt_nonneg
        (f := fun s => s ^ 2 / 2 - (Real.cos (b + s) - (Real.cos b - Real.sin b * s)))
        (f' := fun s => s + (Real.sin (b + s) - Real.sin b)) ht
        (fun s _ => (((hasDerivAt_pow 2 s).div_const 2).sub
          ((hasDerivAt_shifted_cos b s).sub
          ((hasDerivAt_const s (Real.cos b)).sub ((hasDerivAt_const s (Real.sin b)).mul (hasDerivAt_id s))))).congr_deriv (by ring))
        (fun s hs => by linarith [(abs_le.mp (hsin s hs.1)).1])
      simp only [add_zero] at h; linarith
  by_cases hu : 0 ≤ u
  · exact hpos a u hu
  · have h := hpos (-a) (-u) (by linarith)
    rw [show -a + -u = -(a + u) by ring, Real.cos_neg, Real.cos_neg, Real.sin_neg] at h
    simpa [show Real.cos (a + u) - (Real.cos a - -Real.sin a * -u) =
        Real.cos (a + u) - (Real.cos a - Real.sin a * u) by ring,
      show (-u) ^ 2 / 2 = u ^ 2 / 2 by ring] using h

theorem cos_taylor_rem3 (a u : ℝ) :
    |Real.cos (a + u) - (Real.cos a - Real.sin a * u - Real.cos a * u ^ 2 / 2)| ≤ |u| ^ 3 / 6 := by
  have hpos : ∀ (b t : ℝ), 0 ≤ t →
      |Real.cos (b + t) - (Real.cos b - Real.sin b * t - Real.cos b * t ^ 2 / 2)| ≤ t ^ 3 / 6 := by
    intro b t ht
    have hsin2 : ∀ s ≥ 0, |(-Real.sin (b + s)) - (-Real.sin b - Real.cos b * s)| ≤ s ^ 2 / 2 := by
      intro s _
      have h := cos_taylor_rem2 (b + Real.pi / 2) s
      rwa [show b + Real.pi / 2 + s = (b + s) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h
    rw [abs_le]; constructor
    · have h := mono_of_hasDerivAt_nonneg
        (f := fun s => Real.cos (b + s) - (Real.cos b - Real.sin b * s - Real.cos b * s ^ 2 / 2) + s ^ 3 / 6)
        (f' := fun s => (-Real.sin (b + s) - (-Real.sin b - Real.cos b * s)) + s ^ 2 / 2) ht
        (fun s _ => (((hasDerivAt_shifted_cos b s).sub
          (((hasDerivAt_const s (Real.cos b)).sub ((hasDerivAt_const s (Real.sin b)).mul (hasDerivAt_id s))).sub
          (((hasDerivAt_const s (Real.cos b)).mul (hasDerivAt_pow 2 s)).div_const 2))).add
          ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv (by ring))
        (fun s hs => by linarith [(abs_le.mp (hsin2 s hs.1)).1])
      simp only [add_zero] at h; linarith
    · have h := mono_of_hasDerivAt_nonneg
        (f := fun s => s ^ 3 / 6 - (Real.cos (b + s) - (Real.cos b - Real.sin b * s - Real.cos b * s ^ 2 / 2)))
        (f' := fun s => s ^ 2 / 2 - (-Real.sin (b + s) - (-Real.sin b - Real.cos b * s))) ht
        (fun s _ => (((hasDerivAt_pow 3 s).div_const 6).sub
          ((hasDerivAt_shifted_cos b s).sub
          (((hasDerivAt_const s (Real.cos b)).sub ((hasDerivAt_const s (Real.sin b)).mul (hasDerivAt_id s))).sub
          (((hasDerivAt_const s (Real.cos b)).mul (hasDerivAt_pow 2 s)).div_const 2)))).congr_deriv (by ring))
        (fun s hs => by linarith [(abs_le.mp (hsin2 s hs.1)).2])
      simp only [add_zero] at h; linarith
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]; exact hpos a u hu
  · have h := hpos (-a) (-u) (by linarith)
    rw [abs_of_neg (lt_of_not_ge hu)]
    rw [show -a + -u = -(a + u) by ring, Real.cos_neg, Real.cos_neg, Real.sin_neg] at h
    simpa [show Real.cos (a + u) - (Real.cos a - -Real.sin a * -u - Real.cos a * (-u) ^ 2 / 2) =
        Real.cos (a + u) - (Real.cos a - Real.sin a * u - Real.cos a * u ^ 2 / 2) by ring] using h

private theorem euclid2_triangle (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)]))
  have hs1 := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
  have hs2 := Real.sq_sqrt (show 0 ≤ c ^ 2 + d ^ 2 by positivity)
  nlinarith

theorem rotation_table_error_bound (tbl : Nat → Int × Int) (θ : ℝ) (N : Nat)
    (h0 : tbl 0 = (trigScale, 0))
    (h1c : |((tbl 1).1 : ℝ) / (trigScale : ℝ) - Real.cos θ| ≤ 2 / (trigScale : ℝ))
    (h1s : |((tbl 1).2 : ℝ) / (trigScale : ℝ) - Real.sin θ| ≤ 2 / (trigScale : ℝ))
    (hbnd : ∀ k ≤ N, |(tbl k).1| ≤ trigScale ∧ |(tbl k).2| ≤ trigScale)
    (hstep : ∀ k < N,
      |(tbl (k + 1)).1 * trigScale - ((tbl k).1 * (tbl 1).1 - (tbl k).2 * (tbl 1).2)| ≤ 2 * trigScale ∧
      |(tbl (k + 1)).2 * trigScale - ((tbl k).2 * (tbl 1).1 + (tbl k).1 * (tbl 1).2)| ≤ 2 * trigScale) :
    ∀ k ≤ N,
      Real.sqrt ((((tbl k).1 : ℝ) / (trigScale : ℝ) - Real.cos ((k : ℝ) * θ)) ^ 2 +
                 (((tbl k).2 : ℝ) / (trigScale : ℝ) - Real.sin ((k : ℝ) * θ)) ^ 2) ≤
        9 * (k : ℝ) / (trigScale : ℝ) := by
  have hSpos : (0 : ℝ) < (trigScale : ℝ) := by norm_num [trigScale]
  intro k hk
  induction k with
  | zero => rw [h0]; simp [trigScale]
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hk
    have ihm := ih (le_of_lt hm)
    let S : ℝ := (trigScale : ℝ)
    let cm : ℝ := ((tbl m).1 : ℝ) / S
    let sm : ℝ := ((tbl m).2 : ℝ) / S
    let cn : ℝ := ((tbl (m + 1)).1 : ℝ) / S
    let sn : ℝ := ((tbl (m + 1)).2 : ℝ) / S
    let c1 : ℝ := ((tbl 1).1 : ℝ) / S
    let s1 : ℝ := ((tbl 1).2 : ℝ) / S
    have hcm : |cm| ≤ 1 := by
      rw [abs_div, abs_of_pos hSpos, div_le_one hSpos]; exact_mod_cast (hbnd m (le_of_lt hm)).1
    have hsm : |sm| ≤ 1 := by
      rw [abs_div, abs_of_pos hSpos, div_le_one hSpos]; exact_mod_cast (hbnd m (le_of_lt hm)).2
    have hst := hstep m hm
    have hec : |cn - (cm * c1 - sm * s1)| ≤ 2 / S := by
      have h1 : |((tbl (m + 1)).1 : ℝ) * S - (((tbl m).1 : ℝ) * ((tbl 1).1 : ℝ) - ((tbl m).2 : ℝ) * ((tbl 1).2 : ℝ))| ≤ 2 * S := by
        dsimp only [S]; exact_mod_cast hst.1
      have h2 : cn - (cm * c1 - sm * s1) =
          (((tbl (m + 1)).1 : ℝ) * S - (((tbl m).1 : ℝ) * ((tbl 1).1 : ℝ) - ((tbl m).2 : ℝ) * ((tbl 1).2 : ℝ))) / (S * S) := by
        dsimp only [cn, cm, sm, c1, s1]; field_simp [ne_of_gt hSpos]
      rw [h2, abs_div, abs_of_pos (mul_pos hSpos hSpos), div_le_div_iff₀ (mul_pos hSpos hSpos) hSpos]; nlinarith
    have hes : |sn - (sm * c1 + cm * s1)| ≤ 2 / S := by
      have h1 : |((tbl (m + 1)).2 : ℝ) * S - (((tbl m).2 : ℝ) * ((tbl 1).1 : ℝ) + ((tbl m).1 : ℝ) * ((tbl 1).2 : ℝ))| ≤ 2 * S := by
        dsimp only [S]; exact_mod_cast hst.2
      have h2 : sn - (sm * c1 + cm * s1) =
          (((tbl (m + 1)).2 : ℝ) * S - (((tbl m).2 : ℝ) * ((tbl 1).1 : ℝ) + ((tbl m).1 : ℝ) * ((tbl 1).2 : ℝ))) / (S * S) := by
        dsimp only [sn, sm, cm, c1, s1]; field_simp [ne_of_gt hSpos]
      rw [h2, abs_div, abs_of_pos (mul_pos hSpos hSpos), div_le_div_iff₀ (mul_pos hSpos hSpos) hSpos]; nlinarith
    have h6eq : 2 / S + 2 / S + 2 / S = 6 / S := by ring
    have hd1 : |cn - (cm * Real.cos θ - sm * Real.sin θ)| ≤ 6 / S := by
      rw [show cn - (cm * Real.cos θ - sm * Real.sin θ) =
        (cn - (cm * c1 - sm * s1)) + cm * (c1 - Real.cos θ) - sm * (s1 - Real.sin θ) by ring]
      have ha1 : |cm * (c1 - Real.cos θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (c1 - Real.cos θ)]
      have ha2 : |sm * (s1 - Real.sin θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (s1 - Real.sin θ)]
      linarith [abs_sub ((cn - (cm * c1 - sm * s1)) + cm * (c1 - Real.cos θ)) (sm * (s1 - Real.sin θ)),
        abs_add_le (cn - (cm * c1 - sm * s1)) (cm * (c1 - Real.cos θ))]
    have hd2 : |sn - (sm * Real.cos θ + cm * Real.sin θ)| ≤ 6 / S := by
      rw [show sn - (sm * Real.cos θ + cm * Real.sin θ) =
        (sn - (sm * c1 + cm * s1)) + sm * (c1 - Real.cos θ) + cm * (s1 - Real.sin θ) by ring]
      have ha1 : |sm * (c1 - Real.cos θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (c1 - Real.cos θ)]
      have ha2 : |cm * (s1 - Real.sin θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (s1 - Real.sin θ)]
      linarith [abs_add_le ((sn - (sm * c1 + cm * s1)) + sm * (c1 - Real.cos θ)) (cm * (s1 - Real.sin θ)),
        abs_add_le (sn - (sm * c1 + cm * s1)) (sm * (c1 - Real.cos θ))]
    have hstep_norm : Real.sqrt ((cn - (cm * Real.cos θ - sm * Real.sin θ)) ^ 2 +
        (sn - (sm * Real.cos θ + cm * Real.sin θ)) ^ 2) ≤ 9 / S := by
      rw [Real.sqrt_le_left (by positivity)]
      have hs1 : (cn - (cm * Real.cos θ - sm * Real.sin θ)) ^ 2 ≤ (6 / S) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (cn - (cm * Real.cos θ - sm * Real.sin θ))]) hd1
      have hs2 : (sn - (sm * Real.cos θ + cm * Real.sin θ)) ^ 2 ≤ (6 / S) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (sn - (sm * Real.cos θ + cm * Real.sin θ))]) hd2
      have h72 : (6 / S) ^ 2 + (6 / S) ^ 2 ≤ (9 / S) ^ 2 := by
        rw [div_pow, div_pow, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hSpos hSpos]
      linarith
    have hrot :
        ((cm - Real.cos ((m : ℝ) * θ)) * Real.cos θ - (sm - Real.sin ((m : ℝ) * θ)) * Real.sin θ) ^ 2 +
        ((sm - Real.sin ((m : ℝ) * θ)) * Real.cos θ + (cm - Real.cos ((m : ℝ) * θ)) * Real.sin θ) ^ 2 =
        (cm - Real.cos ((m : ℝ) * θ)) ^ 2 + (sm - Real.sin ((m : ℝ) * θ)) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hc_next : Real.cos (((m + 1 : Nat) : ℝ) * θ) =
        Real.cos ((m : ℝ) * θ) * Real.cos θ - Real.sin ((m : ℝ) * θ) * Real.sin θ := by
      push_cast; rw [add_mul, one_mul, Real.cos_add]
    have hs_next : Real.sin (((m + 1 : Nat) : ℝ) * θ) =
        Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ := by
      push_cast; rw [add_mul, one_mul, Real.sin_add]
    have hd_c : cn - Real.cos (((m + 1 : Nat) : ℝ) * θ) =
        (cn - (cm * Real.cos θ - sm * Real.sin θ)) +
        ((cm - Real.cos ((m : ℝ) * θ)) * Real.cos θ - (sm - Real.sin ((m : ℝ) * θ)) * Real.sin θ) := by
      rw [hc_next]; ring
    have hd_s : sn - Real.sin (((m + 1 : Nat) : ℝ) * θ) =
        (sn - (sm * Real.cos θ + cm * Real.sin θ)) +
        ((sm - Real.sin ((m : ℝ) * θ)) * Real.cos θ + (cm - Real.cos ((m : ℝ) * θ)) * Real.sin θ) := by
      rw [hs_next]; ring
    have htri := euclid2_triangle
      (cn - (cm * Real.cos θ - sm * Real.sin θ))
      (sn - (sm * Real.cos θ + cm * Real.sin θ))
      ((cm - Real.cos ((m : ℝ) * θ)) * Real.cos θ - (sm - Real.sin ((m : ℝ) * θ)) * Real.sin θ)
      ((sm - Real.sin ((m : ℝ) * θ)) * Real.cos θ + (cm - Real.cos ((m : ℝ) * θ)) * Real.sin θ)
    rw [hrot] at htri
    calc Real.sqrt ((cn - Real.cos (((m + 1 : Nat) : ℝ) * θ)) ^ 2 + (sn - Real.sin (((m + 1 : Nat) : ℝ) * θ)) ^ 2)
        = Real.sqrt (((cn - (cm * Real.cos θ - sm * Real.sin θ)) +
            ((cm - Real.cos ((m : ℝ) * θ)) * Real.cos θ - (sm - Real.sin ((m : ℝ) * θ)) * Real.sin θ)) ^ 2 +
            ((sn - (sm * Real.cos θ + cm * Real.sin θ)) +
            ((sm - Real.sin ((m : ℝ) * θ)) * Real.cos θ + (cm - Real.cos ((m : ℝ) * θ)) * Real.sin θ)) ^ 2) := by
          rw [hd_c, hd_s]
      _ ≤ 9 / S + 9 * (m : ℝ) / S := by linarith
      _ = 9 * ((m + 1 : Nat) : ℝ) / S := by push_cast; ring

theorem coord_err_of_euclid2 {c s ct st e : ℝ}
    (h : Real.sqrt ((c - ct) ^ 2 + (s - st) ^ 2) ≤ e) :
    |c - ct| ≤ e ∧ |s - st| ≤ e :=
  ⟨le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (s - st)])) h,
   le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (c - ct)])) h⟩

end AutocorrelationC1c
