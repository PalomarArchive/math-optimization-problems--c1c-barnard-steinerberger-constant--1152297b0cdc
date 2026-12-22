module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AutocorrelationC1c

noncomputable def freqX0 : ℝ := (44939095 : ℝ) / (10000000 : ℝ)

noncomputable def targetM : ℝ := (41075343 : ℝ) / (100000000 : ℝ)

noncomputable def paramB : ℝ := (425 : ℝ) / (10 : ℝ)

noncomputable def periodL0 : ℝ := 2 * Real.pi / freqX0

def trigScale : Int := 1000000000000000

theorem freqX0_pos : 0 < freqX0 := by unfold freqX0; norm_num
theorem targetM_pos : 0 < targetM := by unfold targetM; norm_num
theorem paramB_pos : 0 < paramB := by unfold paramB; norm_num

theorem periodL0_bracket :
    (139815572 : ℝ) / 100000000 < periodL0 ∧ periodL0 < (139815574 : ℝ) / 100000000 := by
  have hpi1 : (314159265358979323846 : ℝ) / 100000000000000000000 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi2 : Real.pi < (314159265358979323847 : ℝ) / 100000000000000000000 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  unfold periodL0 freqX0
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 44939095 / 10000000)]; linarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 44939095 / 10000000)]; linarith

theorem periodL0_pos : 0 < periodL0 := by linarith [periodL0_bracket.1]
theorem periodL0_gt_one : 1 < periodL0 := by linarith [periodL0_bracket.1]
theorem periodL0_lt_two : periodL0 < 2 := by linarith [periodL0_bracket.2]
theorem two_mul_periodL0_gt_two : 2 < 2 * periodL0 := by linarith [periodL0_bracket.1]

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
      have := mul_nonneg hslope hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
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
  | zero => simpa [sinTaylorPoly, cosTaylorPoly] using hasDerivAt_id' x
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

theorem one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hpos : ∀ y ≥ 0, 1 - Real.cos y ≤ y ^ 2 / 2 := fun y hy => by
    have h := (alternating_trig_taylor 0).2.2.1 y hy
    simp only [cosTaylorPoly, Nat.factorial] at h; norm_num at h; linarith
  by_cases hx : 0 ≤ x
  · exact hpos x hx
  · have := hpos (-x) (by linarith); rw [Real.cos_neg] at this; linarith

theorem one_sub_cos_ge_chord {R u : ℝ} (hR0 : 0 < R) (hRpi : R ≤ Real.pi) (hu : |u| ≤ R) :
    (1 - Real.cos R) / R ^ 2 * u ^ 2 ≤ 1 - Real.cos u := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ R → (1 - Real.cos R) / R ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
    intro t ht0 htR
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · have hhalf : Real.sin (R / 2) / (R / 2) ≤ Real.sin (t / 2) / (t / 2) := by
        have hderiv_nonpos : ∀ x ∈ Set.Icc (t / 2) (R / 2),
            HasDerivAt (fun s => Real.sin s / s) ((x * Real.cos x - Real.sin x) / x ^ 2) x := fun x hx => by
          have hx0 : x ≠ 0 := by linarith [hx.1, ht_pos]
          exact ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0).congr_deriv (by dsimp [id]; ring)
        have hnum_nonpos : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → x * Real.cos x - Real.sin x ≤ 0 := fun x hx0 hxpi => by
          have hm := mono_of_hasDerivAt_nonneg (f := fun s => Real.sin s - s * Real.cos s)
            (f' := fun s => s * Real.sin s) hx0
            (fun s _ => ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s))).congr_deriv (by dsimp [id]; ring))
            (fun s hs => mul_nonneg hs.1 (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])))
          simp only [Real.sin_zero, zero_mul, sub_self] at hm; linarith
        have hm := mono_of_hasDerivAt_nonneg (f := fun s => -(Real.sin s / s))
          (f' := fun s => -((s * Real.cos s - Real.sin s) / s ^ 2)) (by linarith : t / 2 ≤ R / 2)
          (fun x hx => (hderiv_nonpos x hx).neg)
          (fun x hx => by
            have hn := hnum_nonpos x (by linarith [hx.1, ht_pos]) (by linarith [hx.2, hRpi])
            have hsq : 0 ≤ x ^ 2 := sq_nonneg x
            exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hn hsq))
        linarith
      have hsn_R : 0 ≤ Real.sin (R / 2) / (R / 2) :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (by linarith)
      have hsq : (Real.sin (R / 2) / (R / 2)) ^ 2 ≤ (Real.sin (t / 2) / (t / 2)) ^ 2 :=
        sq_le_sq' (by linarith) hhalf
      have h2R : 1 - Real.cos R = 2 * Real.sin (R / 2) ^ 2 := by
        have := Real.cos_two_mul' (R / 2); rw [show 2 * (R / 2) = R by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq (R / 2)]
      have h2t : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at this
        nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
      rw [h2R, h2t]
      have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ t ^ 2 / 2 by positivity)
      have hRne : R ≠ 0 := hR0.ne'
      have htne : t ≠ 0 := ht_pos.ne'
      have hlhs : (Real.sin (R / 2) / (R / 2)) ^ 2 * (t ^ 2 / 2) = 2 * Real.sin (R / 2) ^ 2 / R ^ 2 * t ^ 2 := by
        field_simp [hRne]
      have hrhs : (Real.sin (t / 2) / (t / 2)) ^ 2 * (t ^ 2 / 2) = 2 * Real.sin (t / 2) ^ 2 := by
        field_simp [htne]
      rw [hlhs, hrhs] at hmul
      exact hmul
  have := hpos |u| (abs_nonneg u) hu
  rwa [sq_abs, Real.cos_abs] at this

def chebT : Nat → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t => 2 * t * chebT (n + 1) t - chebT n t

theorem chebT_cos (j : Nat) (θ : ℝ) : chebT j (Real.cos θ) = Real.cos ((j : ℝ) * θ) := by
  induction j using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | k + 2 =>
      simp only [chebT]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h1 : ((k + 2 : Nat) : ℝ) * θ = ((k + 1 : Nat) : ℝ) * θ + θ := by push_cast; ring
      have h2 : ((k : Nat) : ℝ) * θ = ((k + 1 : Nat) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

theorem pythagorean_tangent_sqrt_le {a b c t : ℝ} (hpyth : a ^ 2 + b ^ 2 = c ^ 2)
    (hb : 0 < b) (hc : 0 ≤ c) (ht : |t| ≤ 1) :
    Real.sqrt (1 - t ^ 2) ≤ (c - a * t) / b := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
  have hca : 0 ≤ c - a * t := by
    have ha : |a| ≤ c := by
      have : a ^ 2 ≤ c ^ 2 := by nlinarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hat : |a * t| ≤ c := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg t]
    linarith [(abs_le.mp hat).2]
  rw [Real.sqrt_le_left (div_nonneg hca hb.le), div_pow, le_div_iff₀ (sq_pos_of_pos hb)]
  nlinarith [sq_nonneg (a - c * t)]

theorem cubic_rect_bound {L w s0 s_cap s : ℝ}
    (hL : 0 ≤ L) (_hs0_lo : 0 ≤ s0) (_hs0_hi : s0 ≤ s_cap)
    (hs_lo : 0 ≤ s) (hs_hi : s ≤ s_cap) (hdom : w + 2 * s0 + s_cap ≤ 2) :
    let F := fun u => (u + w) * (1 - L * (2 * u - u ^ 2))
    let Fp := 1 - 2 * L * w + (2 * L * w - 4 * L) * s0 + 3 * L * s0 ^ 2
    F s ≤ F s0 + max (Fp * (s_cap - s0)) (-Fp * s0) := by
  intro F Fp
  have hid : F s0 + Fp * (s - s0) - F s = L * (s - s0) ^ 2 * (2 - w - 2 * s0 - s) := by
    dsimp only [F, Fp]; ring
  have hrem : 0 ≤ L * (s - s0) ^ 2 * (2 - w - 2 * s0 - s) := by
    have h1 : 0 ≤ 2 - w - 2 * s0 - s := by linarith
    positivity
  have hlin : Fp * (s - s0) ≤ max (Fp * (s_cap - s0)) (-Fp * s0) := by
    rcases le_total 0 Fp with hfp | hfp
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  linarith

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
        dsimp only [cn, cm, sm, c1, s1]; field_simp [hSpos.ne']
      rw [h2, abs_div, abs_of_pos (mul_pos hSpos hSpos), div_le_div_iff₀ (mul_pos hSpos hSpos) hSpos]; nlinarith
    have hes : |sn - (sm * c1 + cm * s1)| ≤ 2 / S := by
      have h1 : |((tbl (m + 1)).2 : ℝ) * S - (((tbl m).2 : ℝ) * ((tbl 1).1 : ℝ) + ((tbl m).1 : ℝ) * ((tbl 1).2 : ℝ))| ≤ 2 * S := by
        dsimp only [S]; exact_mod_cast hst.2
      have h2 : sn - (sm * c1 + cm * s1) =
          (((tbl (m + 1)).2 : ℝ) * S - (((tbl m).2 : ℝ) * ((tbl 1).1 : ℝ) + ((tbl m).1 : ℝ) * ((tbl 1).2 : ℝ))) / (S * S) := by
        dsimp only [sn, sm, cm, c1, s1]; field_simp [hSpos.ne']
      rw [h2, abs_div, abs_of_pos (mul_pos hSpos hSpos), div_le_div_iff₀ (mul_pos hSpos hSpos) hSpos]; nlinarith
    have h6S : 2 / S + 2 / S + 2 / S = 6 / S := by ring
    have hd1 : |cn - (cm * Real.cos θ - sm * Real.sin θ)| ≤ 6 / S := by
      rw [show cn - (cm * Real.cos θ - sm * Real.sin θ) =
        ((cn - (cm * c1 - sm * s1)) + cm * (c1 - Real.cos θ)) + (-(sm * (s1 - Real.sin θ))) by ring]
      have ha1 : |cm * (c1 - Real.cos θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (c1 - Real.cos θ)]
      have ha2 : |sm * (s1 - Real.sin θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (s1 - Real.sin θ)]
      have htr1 := abs_add_le ((cn - (cm * c1 - sm * s1)) + cm * (c1 - Real.cos θ)) (-(sm * (s1 - Real.sin θ)))
      rw [abs_neg] at htr1
      linarith [h6S, htr1, abs_add_le (cn - (cm * c1 - sm * s1)) (cm * (c1 - Real.cos θ))]
    have hd2 : |sn - (sm * Real.cos θ + cm * Real.sin θ)| ≤ 6 / S := by
      rw [show sn - (sm * Real.cos θ + cm * Real.sin θ) =
        (sn - (sm * c1 + cm * s1)) + sm * (c1 - Real.cos θ) + cm * (s1 - Real.sin θ) by ring]
      have ha1 : |sm * (c1 - Real.cos θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (c1 - Real.cos θ)]
      have ha2 : |cm * (s1 - Real.sin θ)| ≤ 2 / S := by rw [abs_mul]; nlinarith [abs_nonneg (s1 - Real.sin θ)]
      linarith [h6S, abs_add_le ((sn - (sm * c1 + cm * s1)) + sm * (c1 - Real.cos θ)) (cm * (s1 - Real.sin θ)),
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
