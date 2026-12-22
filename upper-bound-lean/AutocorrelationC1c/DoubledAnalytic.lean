module

public import AutocorrelationC1c.DoubledPeriod
public import AutocorrelationC1c.TrigData
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory


noncomputable def tauR (r t : ℝ) : ℝ := max 0 (1 - t ^ 2 / r ^ 2)

noncomputable def tauPer (r t : ℝ) : ℝ := tauR r (wrap1 t)

noncomputable def tau2Per (r t : ℝ) : ℝ := tauR r (wrap2 t)

theorem tauR_nonneg (r t : ℝ) : 0 ≤ tauR r t := le_max_left 0 _

theorem tauR_le_one {r : ℝ} (_hr : 0 < r) (t : ℝ) : tauR r t ≤ 1 := by
  unfold tauR; exact max_le zero_le_one (sub_le_self 1 (by positivity))

theorem tauR_zero {r : ℝ} (_hr : 0 < r) : tauR r 0 = 1 := by
  unfold tauR; simp

theorem tauR_even (r t : ℝ) : tauR r (-t) = tauR r t := by
  unfold tauR; rw [neg_sq]

theorem tauR_eq_of_abs_le {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) :
    tauR r t = 1 - t ^ 2 / r ^ 2 := by
  unfold tauR; apply max_eq_right
  have h1 : t ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg t]) ht
  have h2 : t ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr h1
  linarith

theorem tauR_eq_zero_of_abs_ge {r t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) :
    tauR r t = 0 := by
  unfold tauR; apply max_eq_left
  have h1 : r ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact sq_le_sq' (by linarith [abs_nonneg t]) ht
  have h2 : 1 ≤ t ^ 2 / r ^ 2 := (one_le_div (sq_pos_of_pos hr)).mpr h1
  linarith

theorem tauR_mono_r {r1 r2 : ℝ} (hr1 : 0 < r1) (h12 : r1 ≤ r2) (t : ℝ) :
    tauR r1 t ≤ tauR r2 t := by
  unfold tauR; apply max_le_max_left
  have hr2 : 0 < r2 := lt_of_lt_of_le hr1 h12
  have hsq : r1 ^ 2 ≤ r2 ^ 2 := sq_le_sq' (by linarith) h12
  have hdiv : t ^ 2 / r2 ^ 2 ≤ t ^ 2 / r1 ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hr1) hsq
  linarith

theorem tauR_continuous (r : ℝ) : Continuous (tauR r) :=
  continuous_const.max (continuous_const.sub ((continuous_pow 2).div_const _))

theorem tauR_meas (r : ℝ) : Measurable (tauR r) := (tauR_continuous r).measurable

theorem tauPer_nonneg (r t : ℝ) : 0 ≤ tauPer r t := tauR_nonneg r _
theorem tauPer_le_one {r : ℝ} (hr : 0 < r) (t : ℝ) : tauPer r t ≤ 1 := tauR_le_one hr _
theorem tauPer_meas (r : ℝ) : Measurable (tauPer r) := (tauR_meas r).comp wrap1_meas
theorem tauPer_per (r : ℝ) : Function.Periodic (tauPer r) periodL0 := fun t => by
  unfold tauPer; rw [wrap1_periodic t]

theorem tau2Per_nonneg (r t : ℝ) : 0 ≤ tau2Per r t := tauR_nonneg r _
theorem tau2Per_le_one {r : ℝ} (hr : 0 < r) (t : ℝ) : tau2Per r t ≤ 1 := tauR_le_one hr _
theorem tau2Per_meas (r : ℝ) : Measurable (tau2Per r) := (tauR_meas r).comp wrap2_meas
theorem tau2Per_per (r : ℝ) : Function.Periodic (tau2Per r) period2L0 := fun t => by
  unfold tau2Per; rw [wrap2_periodic t]

theorem tauPer_eq_on_dom (r : ℝ) {t : ℝ} (ht : t ∈ periodDom) : tauPer r t = tauR r t := by
  unfold tauPer; rw [wrap1_eq_self ht]

theorem tau2Per_eq_on_dom (r : ℝ) {t : ℝ} (ht : t ∈ period2Dom) : tau2Per r t = tauR r t := by
  unfold tau2Per; rw [wrap2_eq_self ht]

theorem tauPer_even_ae (r : ℝ) : ∀ t : ℝ, wrap1 (-t) = -wrap1 t → tauPer r (-t) = tauPer r t := by
  intro t h; unfold tauPer; rw [h, tauR_even]

theorem tauPer_lipschitz {r : ℝ} (hr : 0 < r) (hrL : r < periodL0 / 2) (a b : ℝ) :
    |tauPer r a - tauPer r b| ≤ (2 / r) * |a - b| := by
  have hR_lip : ∀ x y : ℝ, |tauR r x - tauR r y| ≤ (2 / r) * |x - y| := fun x y => by
    have hq : ∀ u v : ℝ, |u| ≤ r → |v| ≤ r → |(1 - u ^ 2 / r ^ 2) - (1 - v ^ 2 / r ^ 2)| ≤ (2 / r) * |u - v| := by
      intro u v hu hv
      rw [show (1 - u ^ 2 / r ^ 2) - (1 - v ^ 2 / r ^ 2) = -(u + v) * (u - v) / r ^ 2 by ring,
        abs_div, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hr)]
      have huv : |u + v| ≤ 2 * r := le_trans (abs_add_le u v) (by linarith)
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      have h1 := mul_le_mul_of_nonneg_right huv (abs_nonneg (u - v))
      have h2 : (2 / r) * |u - v| * r ^ 2 = 2 * r * |u - v| := by field_simp [hr.ne']
      linarith
    have hclamp : ∀ u : ℝ, tauR r u = 1 - (min r (max (-r) u)) ^ 2 / r ^ 2 := fun u => by
      by_cases h1 : u < -r
      · rw [tauR_eq_zero_of_abs_ge hr (by rw [abs_of_neg (by linarith)]; linarith),
          max_eq_left (by linarith), min_eq_right (by linarith), neg_sq, div_self (sq_pos_of_pos hr).ne', sub_self]
      · by_cases h2 : r < u
        · rw [tauR_eq_zero_of_abs_ge hr (by rw [abs_of_pos (by linarith)]; linarith),
            max_eq_right (by linarith), min_eq_left (by linarith), div_self (sq_pos_of_pos hr).ne', sub_self]
        · have hab : |u| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [tauR_eq_of_abs_le hr hab, max_eq_right (by linarith), min_eq_right (by linarith)]
    rw [hclamp x, hclamp y]
    have hx_bd : |min r (max (-r) x)| ≤ r := abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    have hy_bd : |min r (max (-r) y)| ≤ r := abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    refine le_trans (hq _ _ hx_bd hy_bd) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hmax : ∀ u v : ℝ, |max (-r) u - max (-r) v| ≤ |u - v| := fun u v => by
      have h1 := neg_le_abs (u - v); have h2 := le_abs_self (u - v); have h3 := abs_nonneg (u - v)
      rw [abs_le]
      rcases le_total (-r) u with hu | hu <;> rcases le_total (-r) v with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_right hu, max_eq_left hv]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left hu, max_eq_right hv]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left hu, max_eq_left hv]; exact ⟨by linarith, by linarith⟩
    have hmin : ∀ u v : ℝ, |min r u - min r v| ≤ |u - v| := fun u v => by
      have h1 := neg_le_abs (u - v); have h2 := le_abs_self (u - v); have h3 := abs_nonneg (u - v)
      rw [abs_le]
      rcases le_total r u with hu | hu <;> rcases le_total r v with hv | hv
      · rw [min_eq_left hu, min_eq_left hv]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left hu, min_eq_right hv]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hu, min_eq_left hv]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hu, min_eq_right hv]; exact ⟨by linarith, by linarith⟩
    exact le_trans (hmin _ _) (hmax x y)
  let a' := wrap1 a
  let b' := wrap1 b
  have ha'_mem := wrap1_mem a
  have hb'_mem := wrap1_mem b
  have h1 : ∀ k : ℤ, tauPer r b = tauR r (b' + (k : ℝ) * periodL0) ∨ |b' + (k : ℝ) * periodL0| ≥ r →
      True := fun _ _ => trivial
  have hex : ∃ k : ℤ, |a' - (b' + (k : ℝ) * periodL0)| ≤ |a - b| := by
    let ka : ℤ := Int.ceil ((a - periodL0 / 2) / periodL0)
    let kb : ℤ := Int.ceil ((b - periodL0 / 2) / periodL0)
    refine ⟨kb - ka, ?_⟩
    have ha_eq : a' = a - (ka : ℝ) * periodL0 := rfl
    have hb_eq : b' = b - (kb : ℝ) * periodL0 := rfl
    rw [ha_eq, hb_eq]
    have : a - (ka : ℝ) * periodL0 - (b - (kb : ℝ) * periodL0 + ((kb - ka : ℤ) : ℝ) * periodL0) = a - b := by
      push_cast; ring
    rw [this]
  obtain ⟨k, hk⟩ := hex
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact le_trans (hR_lip a' b') (mul_le_mul_of_nonneg_left hk (by positivity))
  ·
    by_cases hdist : |a - b| ≥ r
    · have hta0 := tauPer_nonneg r a; have hta1 := tauPer_le_one hr a
      have htb0 := tauPer_nonneg r b; have htb1 := tauPer_le_one hr b
      have hdiff : |tauPer r a - tauPer r b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2r : (1 : ℝ) ≤ (2 / r) * |a - b| := by
        rw [show (2 / r) * |a - b| = 2 * |a - b| / r by ring, one_le_div hr]; linarith
      linarith
    · push Not at hdist
      have ha_abs : |a'| ≤ periodL0 / 2 := abs_wrap1_le a
      have hb_abs : |b'| ≤ periodL0 / 2 := abs_wrap1_le b
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have htri : |(k : ℝ) * periodL0| ≤ |a'| + |b'| + |a' - (b' + (k : ℝ) * periodL0)| := by
        calc |(k : ℝ) * periodL0|
            = |(a' - b') - (a' - (b' + (k : ℝ) * periodL0))| := by congr 1; ring
          _ ≤ |a' - b'| + |a' - (b' + (k : ℝ) * periodL0)| := abs_sub _ _
          _ ≤ |a'| + |b'| + |a' - (b' + (k : ℝ) * periodL0)| := by linarith [abs_sub a' b']
      rw [abs_mul, abs_of_pos periodL0_pos] at htri
      by_cases ha_ge : r ≤ |a'|
      · by_cases hb_ge : r ≤ |b'|
        · unfold tauPer; rw [tauR_eq_zero_of_abs_ge hr ha_ge, tauR_eq_zero_of_abs_ge hr hb_ge, sub_self, abs_zero]
          positivity
        · push Not at hb_ge
          have hrb : r - |b'| ≤ |a - b| := by
            have hL : periodL0 ≤ |(k : ℝ)| * periodL0 := le_mul_of_one_le_left periodL0_pos.le hk_abs
            linarith
          have htb : tauR r b' ≤ (2 / r) * (r - |b'|) := by
            rw [tauR_eq_of_abs_le hr hb_ge.le]
            have : 1 - b' ^ 2 / r ^ 2 = (r - |b'|) * (r + |b'|) / r ^ 2 := by rw [← sq_abs b']; field_simp [hr.ne']; ring
            rw [this, show (2 / r) * (r - |b'|) = (r - |b'|) * (2 * r) / r ^ 2 by field_simp [hr.ne']]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sq_nonneg r)
          unfold tauPer
          rw [tauR_eq_zero_of_abs_ge hr ha_ge, zero_sub, abs_neg, abs_of_nonneg (tauR_nonneg r b')]
          exact le_trans htb (mul_le_mul_of_nonneg_left hrb (by positivity))
      · push Not at ha_ge
        by_cases hb_ge : r ≤ |b'|
        · have hra : r - |a'| ≤ |a - b| := by
            have hL : periodL0 ≤ |(k : ℝ)| * periodL0 := le_mul_of_one_le_left periodL0_pos.le hk_abs
            linarith
          have hta : tauR r a' ≤ (2 / r) * (r - |a'|) := by
            rw [tauR_eq_of_abs_le hr ha_ge.le]
            have : 1 - a' ^ 2 / r ^ 2 = (r - |a'|) * (r + |a'|) / r ^ 2 := by rw [← sq_abs a']; field_simp [hr.ne']; ring
            rw [this, show (2 / r) * (r - |a'|) = (r - |a'|) * (2 * r) / r ^ 2 by field_simp [hr.ne']]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sq_nonneg r)
          unfold tauPer
          rw [tauR_eq_zero_of_abs_ge hr hb_ge, sub_zero, abs_of_nonneg (tauR_nonneg r a')]
          exact le_trans hta (mul_le_mul_of_nonneg_left hra (by positivity))
        · push Not at hb_ge
          have hsum : (r - |a'|) + (r - |b'|) ≤ |a - b| := by
            have hL : periodL0 ≤ |(k : ℝ)| * periodL0 := le_mul_of_one_le_left periodL0_pos.le hk_abs
            linarith
          have hta : tauR r a' ≤ (2 / r) * (r - |a'|) := by
            rw [tauR_eq_of_abs_le hr ha_ge.le]
            have : 1 - a' ^ 2 / r ^ 2 = (r - |a'|) * (r + |a'|) / r ^ 2 := by rw [← sq_abs a']; field_simp [hr.ne']; ring
            rw [this, show (2 / r) * (r - |a'|) = (r - |a'|) * (2 * r) / r ^ 2 by field_simp [hr.ne']]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sq_nonneg r)
          have htb : tauR r b' ≤ (2 / r) * (r - |b'|) := by
            rw [tauR_eq_of_abs_le hr hb_ge.le]
            have : 1 - b' ^ 2 / r ^ 2 = (r - |b'|) * (r + |b'|) / r ^ 2 := by rw [← sq_abs b']; field_simp [hr.ne']; ring
            rw [this, show (2 / r) * (r - |b'|) = (r - |b'|) * (2 * r) / r ^ 2 by field_simp [hr.ne']]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sq_nonneg r)
          have hnn_a := tauR_nonneg r a'; have hnn_b := tauR_nonneg r b'
          have hdiff : |tauR r a' - tauR r b'| ≤ tauR r a' + tauR r b' := abs_le.mpr ⟨by linarith, by linarith⟩
          unfold tauPer
          nlinarith [show (2 / r) * (r - |a'|) + (2 / r) * (r - |b'|) = (2 / r) * ((r - |a'|) + (r - |b'|)) by ring,
            mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 / r by positivity)]

theorem integral_tauR_Icc {r : ℝ} (hr : 0 < r) :
    ∫ t in Set.Icc (-r) r, tauR r t = (4 / 3 : ℝ) * r := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have hcongr : ∀ t ∈ Set.uIcc (-r) r, tauR r t = 1 - t ^ 2 / r ^ 2 := fun t ht => by
    rw [Set.uIcc_of_le (by linarith : -r ≤ r)] at ht
    exact tauR_eq_of_abs_le hr (abs_le.mpr ht)
  rw [intervalIntegral.integral_congr hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t - t ^ 3 / (3 * r ^ 2))
    (f' := fun t => 1 - t ^ 2 / r ^ 2)
    (fun t _ => ((hasDerivAt_id t).sub (((hasDerivAt_pow 3 t).div_const (3 * r ^ 2)))).congr_deriv
      (by field_simp [hr.ne']; ring))
    ((continuous_const.sub ((continuous_pow 2).div_const (r ^ 2))).intervalIntegrable (-r) r)
  rw [hftc]; field_simp [hr.ne']; ring

theorem one_sub_tauPer_le {r b : ℝ} (hr : 0 < r) (hrL : r < periodL0 / 2)
    (hb0 : 0 < b) (hb : b ≤ 1 - Real.cos (freqX0 * r)) (t : ℝ) :
    1 - tauPer r t ≤ (1 - Real.cos (freqX0 * t)) / b := by
  have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
  have hcos_eq : Real.cos (freqX0 * t) = Real.cos (freqX0 * wrap1 t) := by
    let k : ℤ := Int.ceil ((t - periodL0 / 2) / periodL0)
    have ht : t = wrap1 t + (k : ℝ) * periodL0 := by dsimp only [wrap1, k]; ring
    conv_lhs => rw [ht]
    rw [mul_add, show freqX0 * ((k : ℝ) * periodL0) = (k : ℝ) * (2 * Real.pi) by
      rw [← mul_assoc, mul_comm freqX0 (k : ℝ), mul_assoc, hx0L]]
    exact Real.cos_add_int_mul_two_pi _ k
  rw [hcos_eq, le_div_iff₀ hb0]
  set u := wrap1 t
  have hu_abs : |u| ≤ periodL0 / 2 := abs_wrap1_le t
  have hxr_pos : 0 < freqX0 * r := mul_pos freqX0_pos hr
  have hxr_pi : freqX0 * r ≤ Real.pi := by
    have : freqX0 * r < freqX0 * (periodL0 / 2) := mul_lt_mul_of_pos_left hrL freqX0_pos
    linarith [show freqX0 * (periodL0 / 2) = Real.pi by linarith]
  have hxu_pi : freqX0 * |u| ≤ Real.pi := by
    have : freqX0 * |u| ≤ freqX0 * (periodL0 / 2) := mul_le_mul_of_nonneg_left hu_abs freqX0_pos.le
    linarith [show freqX0 * (periodL0 / 2) = Real.pi by linarith]
  by_cases hur : |u| ≤ r
  · unfold tauPer
    rw [tauR_eq_of_abs_le hr hur, show 1 - (1 - u ^ 2 / r ^ 2) = u ^ 2 / r ^ 2 by ring]
    have hch := one_sub_cos_ge_chord hxr_pos hxr_pi (u := freqX0 * u)
      (by rw [abs_mul, abs_of_pos freqX0_pos]; exact mul_le_mul_of_nonneg_left hur freqX0_pos.le)
    have heq : (1 - Real.cos (freqX0 * r)) / (freqX0 * r) ^ 2 * (freqX0 * u) ^ 2 =
        (1 - Real.cos (freqX0 * r)) * (u ^ 2 / r ^ 2) := by
      field_simp [freqX0_pos.ne', hr.ne']
    rw [heq] at hch
    have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ u ^ 2 / r ^ 2 by positivity)
    linarith
  · push Not at hur
    unfold tauPer
    rw [tauR_eq_zero_of_abs_ge hr hur.le, sub_zero, one_mul]
    have hcos_le : Real.cos (freqX0 * |u|) ≤ Real.cos (freqX0 * r) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hxr_pos.le, hxr_pi⟩ ⟨mul_nonneg freqX0_pos.le (abs_nonneg u), hxu_pi⟩
        (mul_le_mul_of_nonneg_left hur.le freqX0_pos.le)
    have hca : Real.cos (freqX0 * |u|) = Real.cos (freqX0 * u) := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    rw [hca] at hcos_le; linarith

theorem integral_doubleWindow_tauPer {r : ℝ} (hr : 0 < r) (hr1 : r < periodL0 - 1) :
    ∫ t in periodDom, doubleWindow t * tauPer r t = (4 / 3 : ℝ) * r := by
  have hrL : r < periodL0 / 2 := by linarith [periodL0_lt_two]
  have hsub : Set.Icc (-r) r ⊆ periodDom := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub2 : Set.Ioc (-r) r ⊆ periodDom := fun x hx => hsub ⟨le_of_lt hx.1, hx.2⟩
  have heq_zero : ∀ t ∈ periodDom \ Set.Ioc (-r) r, doubleWindow t * tauPer r t = 0 := by
    intro t ⟨ht, hnot⟩
    rw [tauPer_eq_on_dom r ht]
    have hab : r ≤ |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
  have hdw_int : IntegrableOn (fun t => doubleWindow t * tauPer r t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) (by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      (doubleWindow_meas.mul (tauPer_meas r)).aestronglyMeasurable (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tauPer_nonneg r t)]
        have hw : |doubleWindow t| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        nlinarith [tauPer_nonneg r t, tauPer_le_one hr t])
  conv_lhs => rw [← Set.union_sdiff_cancel hsub2]
  rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
      (hdw_int.mono_set hsub2) (hdw_int.mono_set Set.sdiff_subset)]
  have hzero : ∫ t in periodDom \ Set.Ioc (-r) r, doubleWindow t * tauPer r t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero heq_zero
  rw [hzero, add_zero]
  have hmid : ∫ t in Set.Ioc (-r) r, doubleWindow t * tauPer r t = ∫ t in Set.Ioc (-r) r, tauR r t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have htdom := hsub2 ht
    have hlt : |t| < periodL0 - 1 := by
      have : |t| ≤ r := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
      linarith
    unfold doubleWindow; rw [wrap1_eq_self htdom]; simp only [hlt, ↓reduceIte, one_mul]; rw [tauPer_eq_on_dom r htdom]
  rw [hmid, ← MeasureTheory.integral_Icc_eq_integral_Ioc, integral_tauR_Icc hr]

theorem subset_ae_le {s t : Set ℝ} (h : s ⊆ t) : s ≤ᵐ[volume] t :=
  MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr h, measure_empty])

theorem energy_lower_bound_split (P : DoubledDensity) {r b : ℝ}
    (hr : 0 < r) (hr1 : r < periodL0 - 1) (hb0 : 0 < b) (hb : b ≤ 1 - Real.cos (freqX0 * r))
    (H_sub : ℝ → ℝ) (hHs_meas : Measurable H_sub) (hHs_nn : ∀ t, 0 ≤ H_sub t)
    (hHs_le : ∀ t ∈ period2Dom \ Set.Ioc (-1 : ℝ) 1, H_sub t ≤ P.H2 t) :
    let C1 := ∫ u in periodDom, P.F1 u * Real.cos (freqX0 * u)
    let S1 := ∫ u in periodDom, P.F1 u * Real.sin (freqX0 * u)
    let gap := period2Dom \ Set.Ioc (-1 : ℝ) 1
    1 - 2 * targetM + (4 / 3 : ℝ) * targetM * r - deltaHi / b + (C1 ^ 2 + S1 ^ 2) / b -
      (∫ t in gap, H_sub t * (1 - (1 / b) * (1 - Real.cos (freqX0 * t)))) ≤
    (∫ t in periodDom, P.G1 t * tauPer r t) - (∫ t in gap, H_sub t * tauPer r t) := by
  intro C1 S1 gap
  have hrL : r < periodL0 / 2 := by linarith [periodL0_lt_two]
  have hgap_meas : MeasurableSet gap := period2Dom_meas.diff measurableSet_Ioc
  have hsub_core : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun x hx =>
    ⟨by linarith [hx.1, periodL0_gt_one], by linarith [hx.2, periodL0_gt_one]⟩
  have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
    measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have htau_p2 : Function.Periodic (tauPer r) period2L0 := fun t => by
    unfold period2L0; rw [show t + 2 * periodL0 = (t + periodL0) + periodL0 by ring, tauPer_per, tauPer_per]
  have hH1_tau : IntegrableOn (fun t => P.H1 t * tauPer r t) periodDom :=
    P.H1_int.mono' (P.H1_meas.mul (tauPer_meas r)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H1_nn t), abs_of_nonneg (tauPer_nonneg r t)]
        nlinarith [P.H1_nn t, tauPer_le_one hr t]
  have hH2_tau : IntegrableOn (fun t => P.H2 t * tauPer r t) period2Dom :=
    P.H2_int.mono' (P.H2_meas.mul (tauPer_meas r)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg (tauPer_nonneg r t)]
        nlinarith [P.H2_nn t, tauPer_le_one hr t]
  have hH2_1mt : IntegrableOn (fun t => P.H2 t * (1 - tauPer r t)) period2Dom := by
    rw [show (fun t => P.H2 t * (1 - tauPer r t)) = (fun t => P.H2 t - P.H2 t * tauPer r t) by ext t; ring]
    exact P.H2_int.sub hH2_tau
  have hH2_phi : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) period2Dom :=
    (P.H2_int.const_mul 2).mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
        have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg h1]; nlinarith [P.H2_nn t]
  have hHs_int : IntegrableOn H_sub gap :=
    (P.H2_int.mono_set Set.sdiff_subset).mono' hHs_meas.aestronglyMeasurable <|
      (ae_restrict_iff' hgap_meas).mpr (ae_of_all _ fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hHs_nn t)]; exact hHs_le t ht)
  have hHs_tau : IntegrableOn (fun t => H_sub t * tauPer r t) gap :=
    hHs_int.mono' (hHs_meas.mul (tauPer_meas r)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hHs_nn t), abs_of_nonneg (tauPer_nonneg r t)]
        nlinarith [hHs_nn t, tauPer_le_one hr t]
  have hHs_phi : IntegrableOn (fun t => H_sub t * (1 - Real.cos (freqX0 * t))) gap :=
    (hHs_int.const_mul 2).mono' (hHs_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
        have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hHs_nn t), abs_of_nonneg h1]; nlinarith [hHs_nn t]
  have hfin1 : volume periodDom ≠ ⊤ := by rw [periodDom, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hDW_int : IntegrableOn (fun t => targetM * doubleWindow t * tauPer r t) periodDom :=
    (integrableOn_const (C := (2 : ℝ)) hfin1).mono' ((measurable_const.mul doubleWindow_meas).mul (tauPer_meas r)).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tauPer_nonneg r t)]
        have hm : |targetM| ≤ 1 := by unfold targetM; norm_num
        have hw : |doubleWindow t| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        have h1 : |targetM| * |doubleWindow t| ≤ 2 := by nlinarith [abs_nonneg targetM, abs_nonneg (doubleWindow t)]
        nlinarith [tauPer_nonneg r t, tauPer_le_one hr t]
  have hG1_eq : ∫ t in periodDom, P.G1 t * tauPer r t =
      (4 / 3 : ℝ) * targetM * r + ∫ t in periodDom, P.H1 t * tauPer r t := by
    rw [integral_congr_ae (g := fun t => targetM * doubleWindow t * tauPer r t + P.H1 t * tauPer r t)
        (by filter_upwards [P.G1_ae_eq] with t ht; rw [ht]; ring),
      integral_add hDW_int hH1_tau,
      show (fun t => targetM * doubleWindow t * tauPer r t) = (fun t => targetM * (doubleWindow t * tauPer r t)) by ext t; ring,
      integral_const_mul, integral_doubleWindow_tauPer hr hr1]; ring
  have hH1_fold : ∫ t in periodDom, P.H1 t * tauPer r t = ∫ t in period2Dom, P.H2 t * tauPer r t := by
    have hf := (setIntegral_period2Dom_fold (g := fun t => P.H2 t * tauPer r t) (P.H2_meas.mul (tauPer_meas r))
      (fun t => by dsimp only; rw [P.H2_per t, htau_p2 t]) hH2_tau).2.2
    rw [hf]; refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp only [DoubledDensity.H1]; rw [tauPer_per r t]; ring
  have hH2_split : ∫ t in period2Dom, P.H2 t * tauPer r t =
      (1 - 2 * targetM) - ∫ t in period2Dom, P.H2 t * (1 - tauPer r t) := by
    rw [show (fun t => P.H2 t * (1 - tauPer r t)) = (fun t => P.H2 t - P.H2 t * tauPer r t) by ext t; ring,
      integral_sub P.H2_int hH2_tau, P.H2_integral]; ring
  have h2split : ∫ t in period2Dom, P.H2 t * (1 - tauPer r t) =
      (∫ t in Set.Ioc (-1 : ℝ) 1, P.H2 t * (1 - tauPer r t)) +
      (∫ t in gap, P.H2 t * (1 - tauPer r t)) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_core]
    exact setIntegral_union disjoint_sdiff_self_right hgap_meas
      (hH2_1mt.mono_set hsub_core) (hH2_1mt.mono_set Set.sdiff_subset)
  have hcore_le : ∫ t in Set.Ioc (-1 : ℝ) 1, P.H2 t * (1 - tauPer r t) ≤ P.phiCore / b := by
    unfold DoubledDensity.phiCore; rw [← integral_div]
    refine setIntegral_mono_on (hH2_1mt.mono_set hsub_core) ((hH2_phi.mono_set hsub_core).div_const b) measurableSet_Ioc fun t _ => ?_
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (one_sub_tauPer_le hr hrL hb0 hb t) (P.H2_nn t)
  have hgap_le : (∫ t in gap, P.H2 t * (1 - tauPer r t)) + (∫ t in gap, H_sub t * tauPer r t) ≤
      P.phiGap / b + ∫ t in gap, H_sub t * (1 - (1 / b) * (1 - Real.cos (freqX0 * t))) := by
    unfold DoubledDensity.phiGap
    have hHs_rhs : IntegrableOn (fun t => H_sub t * (1 - (1 / b) * (1 - Real.cos (freqX0 * t)))) gap := by
      rw [show (fun t => H_sub t * (1 - (1 / b) * (1 - Real.cos (freqX0 * t)))) =
        (fun t => H_sub t - (1 / b) * (H_sub t * (1 - Real.cos (freqX0 * t)))) by ext t; ring]
      exact hHs_int.sub (hHs_phi.const_mul (1 / b))
    rw [← integral_add (hH2_1mt.mono_set Set.sdiff_subset) hHs_tau, ← integral_div,
      ← integral_add ((hH2_phi.mono_set Set.sdiff_subset).div_const b) hHs_rhs]
    refine setIntegral_mono_on ((hH2_1mt.mono_set Set.sdiff_subset).add hHs_tau)
      (((hH2_phi.mono_set Set.sdiff_subset).div_const b).add hHs_rhs) hgap_meas fun t ht => ?_
    have hle := hHs_le t ht
    have hdiff_nn : 0 ≤ P.H2 t - H_sub t := sub_nonneg.mpr hle
    have h1mt := one_sub_tauPer_le hr hrL hb0 hb t
    have hmul := mul_le_mul_of_nonneg_left h1mt hdiff_nn
    have hlhs : P.H2 t * (1 - tauPer r t) + H_sub t * tauPer r t =
        H_sub t + (P.H2 t - H_sub t) * (1 - tauPer r t) := by ring
    have hrhs : P.H2 t * (1 - Real.cos (freqX0 * t)) / b + H_sub t * (1 - (1 / b) * (1 - Real.cos (freqX0 * t))) =
        H_sub t + (P.H2 t - H_sub t) * ((1 - Real.cos (freqX0 * t)) / b) := by ring
    linarith
  have hdef := P.fourier_deficit_split
  have hdhi := delta_le_deltaHi
  have hphi_le : (P.phiCore + P.phiGap) / b ≤ (deltaHi - (C1 ^ 2 + S1 ^ 2)) / b :=
    div_le_div_of_nonneg_right (by linarith) hb0.le
  rw [hG1_eq, hH1_fold, hH2_split, h2split]
  have hdiv1 : (P.phiCore + P.phiGap) / b = P.phiCore / b + P.phiGap / b := add_div _ _ _
  have hdiv2 : (deltaHi - (C1 ^ 2 + S1 ^ 2)) / b = deltaHi / b - (C1 ^ 2 + S1 ^ 2) / b := sub_div _ _ _
  linarith

theorem energy_lower_bound (P : DoubledDensity) {r b : ℝ}
    (hr : 0 < r) (hr1 : r < periodL0 - 1) (hb0 : 0 < b) (hb : b ≤ 1 - Real.cos (freqX0 * r)) :
    let C1 := ∫ u in periodDom, P.F1 u * Real.cos (freqX0 * u)
    let S1 := ∫ u in periodDom, P.F1 u * Real.sin (freqX0 * u)
    1 - 2 * targetM + (4 / 3 : ℝ) * targetM * r - deltaHi / b + (C1 ^ 2 + S1 ^ 2) / b ≤
      ∫ t in periodDom, P.G1 t * tauPer r t := by
  have h := energy_lower_bound_split P hr hr1 hb0 hb (fun _ => 0) measurable_const (fun _ => le_rfl) (fun t _ => P.H2_nn t)
  simpa using h


noncomputable def T1 (P : DoubledDensity) (r u : ℝ) : ℝ :=
  ∫ v in periodDom, P.F1 v * tauPer r (v - u)

noncomputable def T2 (P : DoubledDensity) (r u : ℝ) : ℝ :=
  ∫ v in period2Dom, P.F2 v * tau2Per r (v - u)

theorem T1_nonneg (P : DoubledDensity) (r u : ℝ) : 0 ≤ T1 P r u :=
  integral_nonneg fun v => mul_nonneg (P.F1_nn v) (tauPer_nonneg r _)

theorem T2_nonneg (P : DoubledDensity) (r u : ℝ) : 0 ≤ T2 P r u :=
  integral_nonneg fun v => mul_nonneg (P.F2_nn v) (tau2Per_nonneg r _)

theorem T1_periodic (P : DoubledDensity) (r : ℝ) : Function.Periodic (T1 P r) periodL0 := fun u => by
  unfold T1; refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
  have hp := (tauPer_per r).zsmul (-1 : ℤ) (v - u)
  simpa [zsmul_eq_mul, show v - (u + periodL0) = (v - u) + ((-1 : ℤ) : ℝ) * periodL0 by push_cast; ring] using
    congrArg (P.F1 v * ·) hp

theorem T1_mono_r (P : DoubledDensity) {r1 r2 : ℝ} (hr1 : 0 < r1) (h12 : r1 ≤ r2) (u : ℝ) :
    T1 P r1 u ≤ T1 P r2 u := by
  have hr2 : 0 < r2 := lt_of_lt_of_le hr1 h12
  have hi1 : IntegrableOn (fun v => P.F1 v * tauPer r1 (v - u)) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r1).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r1 _)]
        nlinarith [P.F1_nn v, tauPer_le_one hr1 (v - u)]
  have hi2 : IntegrableOn (fun v => P.F1 v * tauPer r2 (v - u)) periodDom :=
    P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r2).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r2 _)]
        nlinarith [P.F1_nn v, tauPer_le_one hr2 (v - u)]
  exact setIntegral_mono_on hi1 hi2 periodDom_meas fun v _ =>
    mul_le_mul_of_nonneg_left (tauR_mono_r hr1 h12 _) (P.F1_nn v)

theorem T1_lipschitz (P : DoubledDensity) {r : ℝ} (hr : 0 < r) (hrL : r < periodL0 / 2) (u1 u2 : ℝ) :
    |T1 P r u1 - T1 P r u2| ≤ (2 / r) * |u1 - u2| := by
  have hi : ∀ u, IntegrableOn (fun v => P.F1 v * tauPer r (v - u)) periodDom := fun u =>
    P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
        nlinarith [P.F1_nn v, tauPer_le_one hr (v - u)]
  unfold T1
  rw [← integral_sub (hi u1) (hi u2)]
  have h1 := norm_integral_le_integral_norm (f := fun v => P.F1 v * tauPer r (v - u1) - P.F1 v * tauPer r (v - u2))
    (μ := volume.restrict periodDom)
  rw [Real.norm_eq_abs] at h1
  refine le_trans h1 ?_
  have h2 : ∫ v in periodDom, ‖P.F1 v * tauPer r (v - u1) - P.F1 v * tauPer r (v - u2)‖ ≤
      ∫ v in periodDom, ((2 / r) * |u1 - u2|) * P.F1 v := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (P.F1_int.const_mul _) (ae_of_all _ fun v => ?_)
    dsimp only
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (P.F1_nn v)]
    have hlip := tauPer_lipschitz hr hrL (v - u1) (v - u2)
    rw [show (v - u1) - (v - u2) = -(u1 - u2) by ring, abs_neg] at hlip
    nlinarith [P.F1_nn v]
  rw [integral_const_mul, P.F1_one, mul_one] at h2; exact h2

theorem T1_continuous (P : DoubledDensity) {r : ℝ} (hr : 0 < r) (hrL : r < periodL0 / 2) :
    Continuous (T1 P r) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε * r / 2, by positivity, fun v huv => ?_⟩
  rw [Real.dist_eq] at huv ⊢
  have h := T1_lipschitz P hr hrL v u
  have h2 : (2 / r) * |v - u| < ε := by
    rw [show (2 / r) * |v - u| = 2 * |v - u| / r by ring, div_lt_iff₀ hr]
    have : |v - u| * 2 < ε * r := by
      have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp huv; linarith
    linarith
  linarith

theorem T1_shift (P : DoubledDensity) (r c u : ℝ) :
    T1 (P.shift c) r u = T1 P r (u + c) := by
  unfold T1
  have hF1 : ∀ v, (P.shift c).F1 v = P.F1 (v + c) := fun v => by
    simp only [DoubledDensity.F1, DoubledDensity.shift]; ring_nf
  simp_rw [hF1]
  have hm : Measurable (fun v => P.F1 v * tauPer r (v - (u + c))) :=
    P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))
  have hp : Function.Periodic (fun v => P.F1 v * tauPer r (v - (u + c))) periodL0 := fun v => by
    dsimp only; rw [P.F1_per v, show v + periodL0 - (u + c) = (v - (u + c)) + periodL0 by ring, tauPer_per]
  have hi : IntegrableOn (fun v => P.F1 v * tauPer r (v - (u + c))) periodDom :=
    P.F1_int.mono' hm.aestronglyMeasurable <| ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
      have hle : tauPer r (v - (u + c)) ≤ 1 := by
        unfold tauPer tauR; exact max_le zero_le_one (sub_le_self 1 (by positivity))
      nlinarith [P.F1_nn v]
  simpa [show ∀ v, v + c - (u + c) = v - u by intro v; ring] using (setIntegral_periodDom_shift hm hp hi c).2

theorem energy_eq_integral_T1 (P : DoubledDensity) {r : ℝ} (hr : 0 < r) :
    ∫ t in periodDom, P.G1 t * tauPer r t = ∫ u in periodDom, P.F1 u * T1 P r u :=
  P.bilinear_corr1 (tauPer_meas r) (tauPer_per r)
    ⟨1, fun t => by rw [abs_of_nonneg (tauPer_nonneg r t)]; exact tauPer_le_one hr t⟩

theorem exists_centered_peak (P : DoubledDensity) {r : ℝ} (hr : 0 < r) (hrL : r < periodL0 / 4) :
    ∃ c : ℝ,
      (∀ u : ℝ, T1 (P.shift c) r u ≤ T1 (P.shift c) r 0) ∧
      (∫ v in Set.Icc (-r) r, (P.shift c).F1 v * v = 0) ∧
      (∫ v in Set.Icc (-r) r, (P.shift c).F2 (v + periodL0) * tauR r v ≤
       ∫ v in Set.Icc (-r) r, (P.shift c).F2 v * tauR r v) := by
  have hcont := T1_continuous P hr (by linarith)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) periodL0) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) periodL0).Nonempty := ⟨0, le_rfl, periodL0_pos.le⟩
  obtain ⟨u0, _, hu0_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hmax_all : ∀ u : ℝ, T1 P r u ≤ T1 P r u0 := fun u => by
    let k : ℤ := Int.floor (u / periodL0)
    have hu' : u - (k : ℝ) * periodL0 ∈ Set.Icc (0 : ℝ) periodL0 := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (u / periodL0)) periodL0_pos.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / periodL0)) periodL0_pos
      rw [div_mul_cancel₀ _ periodL0_pos.ne'] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hper := (T1_periodic P r).zsmul (-k) u
    simp only [zsmul_eq_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hper
    rw [← hper]; exact hu0_max hu'
  let c : ℝ :=
    if ∫ v in Set.Icc (-r) r, (P.shift u0).F2 (v + periodL0) * tauR r v ≤
       ∫ v in Set.Icc (-r) r, (P.shift u0).F2 v * tauR r v
    then u0 else u0 + periodL0
  have hmax_c : ∀ u : ℝ, T1 (P.shift c) r u ≤ T1 (P.shift c) r 0 := fun u => by
    rw [T1_shift, T1_shift, zero_add]
    dsimp only [c]; split_ifs
    · exact hmax_all (u + u0)
    · rw [T1_periodic P r u0]; exact hmax_all (u + (u0 + periodL0))
  have hq0_ge : ∫ v in Set.Icc (-r) r, (P.shift c).F2 (v + periodL0) * tauR r v ≤
      ∫ v in Set.Icc (-r) r, (P.shift c).F2 v * tauR r v := by
    dsimp only [c]; split_ifs with h
    · exact h
    · push Not at h
      have h1 : (fun v => (P.shift (u0 + periodL0)).F2 (v + periodL0) * tauR r v) =
          (fun v => (P.shift u0).F2 v * tauR r v) := by
        ext v; dsimp only [DoubledDensity.shift]
        rw [show v + periodL0 + (u0 + periodL0) = (v + u0) + period2L0 by unfold period2L0; ring, P.F2_per]
      have h2 : (fun v => (P.shift (u0 + periodL0)).F2 v * tauR r v) =
          (fun v => (P.shift u0).F2 (v + periodL0) * tauR r v) := by
        ext v; dsimp only [DoubledDensity.shift]; congr 2; ring
      rw [h1, h2]; exact h.le
  have hcenter : ∫ v in Set.Icc (-r) r, (P.shift c).F1 v * v = 0 := by
    set Q := P.shift c
    have hsub : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hsub_oc : Set.Ioc (-r) r ⊆ periodDom := fun v hv => hsub ⟨le_of_lt hv.1, hv.2⟩
    have hF1_Icc : IntegrableOn Q.F1 (Set.Icc (-r) r) := Q.F1_int.mono_set hsub
    have hF1v_Icc : IntegrableOn (fun v => Q.F1 v * v) (Set.Icc (-r) r) :=
      (hF1_Icc.const_mul r).mono' (Q.F1_meas.mul measurable_id).aestronglyMeasurable <|
        (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.F1_nn v)]
          have : |v| ≤ r := abs_le.mpr hv
          nlinarith [Q.F1_nn v])
    have hF1v2_Icc : IntegrableOn (fun v => Q.F1 v * (v ^ 2 / r ^ 2)) (Set.Icc (-r) r) :=
      hF1_Icc.mono' (Q.F1_meas.mul ((measurable_id.pow_const 2).div_const _)).aestronglyMeasurable <|
        (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.F1_nn v), abs_of_nonneg (by positivity)]
          have h1 : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg v]) (abs_le.mpr hv)
          have h2 : v ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr h1
          nlinarith [Q.F1_nn v])
    have hT0 : T1 Q r 0 = ∫ v in Set.Icc (-r) r, Q.F1 v * (1 - v ^ 2 / r ^ 2) := by
      unfold T1
      have hi : IntegrableOn (fun v => Q.F1 v * tauPer r (v - 0)) periodDom :=
        Q.F1_int.mono' (Q.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
            nlinarith [Q.F1_nn v, tauPer_le_one hr (v - 0)]
      conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
      rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
        (hi.mono_set hsub_oc) (hi.mono_set Set.sdiff_subset)]
      have hz : ∫ v in periodDom \ Set.Ioc (-r) r, Q.F1 v * tauPer r (v - 0) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun v ⟨hv, hnot⟩ => by
          rw [sub_zero, tauPer_eq_on_dom r hv]
          have hab : r ≤ |v| := by
            simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
            rcases hnot with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
      rw [hz, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
      rw [sub_zero, tauPer_eq_on_dom r (hsub hv), tauR_eq_of_abs_le hr (abs_le.mpr hv)]
    have hquad : ∀ ε : ℝ, |ε| ≤ r / 2 →
        (2 * ε / r ^ 2) * (∫ v in Set.Icc (-r) r, Q.F1 v * v) ≤
        (ε ^ 2 / r ^ 2) * (∫ v in Set.Icc (-r) r, Q.F1 v) := fun ε hε => by
      have hmax := hmax_c ε
      have hi_ε : IntegrableOn (fun v => Q.F1 v * tauPer r (v - ε)) periodDom :=
        Q.F1_int.mono' (Q.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
          ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
            nlinarith [Q.F1_nn v, tauPer_le_one hr (v - ε)]
      have hlo1 : ∫ v in Set.Icc (-r) r, Q.F1 v * tauPer r (v - ε) ≤ T1 Q r ε :=
        setIntegral_mono_set hi_ε (ae_of_all _ fun v => mul_nonneg (Q.F1_nn v) (tauPer_nonneg r _)) (subset_ae_le hsub)
      have hlo2 : ∫ v in Set.Icc (-r) r, Q.F1 v * (1 - (v - ε) ^ 2 / r ^ 2) ≤
          ∫ v in Set.Icc (-r) r, Q.F1 v * tauPer r (v - ε) := by
        have hi_poly : IntegrableOn (fun v => Q.F1 v * (1 - (v - ε) ^ 2 / r ^ 2)) (Set.Icc (-r) r) := by
          rw [show (fun v => Q.F1 v * (1 - (v - ε) ^ 2 / r ^ 2)) =
            (fun v => (Q.F1 v - Q.F1 v * (v ^ 2 / r ^ 2)) + ((2 * ε / r ^ 2) * (Q.F1 v * v) - (ε ^ 2 / r ^ 2) * Q.F1 v)) by
              ext v; ring]
          exact (hF1_Icc.sub hF1v2_Icc).add ((hF1v_Icc.const_mul _).sub (hF1_Icc.const_mul _))
        refine setIntegral_mono_on hi_poly (hi_ε.mono_set hsub) measurableSet_Icc fun v hv => ?_
        have hdom_ve : v - ε ∈ periodDom := by
          rcases abs_le.mp hε with ⟨h1, h2⟩
          exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [tauPer_eq_on_dom r hdom_ve]
        exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (Q.F1_nn v)
      have hexpand : ∫ v in Set.Icc (-r) r, Q.F1 v * (1 - (v - ε) ^ 2 / r ^ 2) =
          (∫ v in Set.Icc (-r) r, Q.F1 v * (1 - v ^ 2 / r ^ 2)) +
          (2 * ε / r ^ 2) * (∫ v in Set.Icc (-r) r, Q.F1 v * v) -
          (ε ^ 2 / r ^ 2) * (∫ v in Set.Icc (-r) r, Q.F1 v) := by
        rw [show (fun v => Q.F1 v * (1 - (v - ε) ^ 2 / r ^ 2)) =
          (fun v => (Q.F1 v * (1 - v ^ 2 / r ^ 2) + (2 * ε / r ^ 2) * (Q.F1 v * v)) - (ε ^ 2 / r ^ 2) * Q.F1 v) by
            ext v; ring]
        have h1m : IntegrableOn (fun v => Q.F1 v * (1 - v ^ 2 / r ^ 2)) (Set.Icc (-r) r) := by
          rw [show (fun v => Q.F1 v * (1 - v ^ 2 / r ^ 2)) = (fun v => Q.F1 v - Q.F1 v * (v ^ 2 / r ^ 2)) by ext v; ring]
          exact hF1_Icc.sub hF1v2_Icc
        have hsum : IntegrableOn (fun v => Q.F1 v * (1 - v ^ 2 / r ^ 2) + (2 * ε / r ^ 2) * (Q.F1 v * v)) (Set.Icc (-r) r) :=
          h1m.add (hF1v_Icc.const_mul _)
        rw [integral_sub hsum (hF1_Icc.const_mul _),
          integral_add h1m (hF1v_Icc.const_mul _), integral_const_mul, integral_const_mul]
      linarith
    set M := ∫ v in Set.Icc (-r) r, Q.F1 v * v
    set A := ∫ v in Set.Icc (-r) r, Q.F1 v
    have hA_nn : 0 ≤ A := integral_nonneg fun v => Q.F1_nn v
    change M = 0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · let ε := -min (r / 2) ((-M) / (A + 1))
      have hmin_pos : 0 < min (r / 2) ((-M) / (A + 1)) := lt_min (by positivity) (div_pos (by linarith) (by linarith))
      have hε_neg : ε < 0 := by dsimp only [ε]; linarith
      have hε_abs : |ε| ≤ r / 2 := by rw [abs_of_neg hε_neg]; dsimp only [ε]; linarith [min_le_left (r / 2) ((-M) / (A + 1))]
      have hq := hquad ε hε_abs
      have h1 : 2 * ε * M ≤ ε ^ 2 * A := by
        have := mul_le_mul_of_nonneg_right hq (sq_pos_of_pos hr).le
        have hl : (2 * ε / r ^ 2) * M * r ^ 2 = 2 * ε * M := by field_simp [hr.ne']
        have hr' : (ε ^ 2 / r ^ 2) * A * r ^ 2 = ε ^ 2 * A := by field_simp [hr.ne']
        linarith
      have h2 : -ε ≤ (-M) / (A + 1) := by dsimp only [ε]; linarith [min_le_right (r / 2) ((-M) / (A + 1))]
      have h3 : (-ε) * (A + 1) ≤ -M := (le_div_iff₀ (by linarith)).mp h2
      nlinarith
    · let ε := min (r / 2) (M / (A + 1))
      have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hpos (by linarith))
      have hε_abs : |ε| ≤ r / 2 := by rw [abs_of_pos hε_pos]; exact min_le_left _ _
      have hq := hquad ε hε_abs
      have h1 : 2 * ε * M ≤ ε ^ 2 * A := by
        have := mul_le_mul_of_nonneg_right hq (sq_pos_of_pos hr).le
        have hl : (2 * ε / r ^ 2) * M * r ^ 2 = 2 * ε * M := by field_simp [hr.ne']
        have hr' : (ε ^ 2 / r ^ 2) * A * r ^ 2 = ε ^ 2 * A := by field_simp [hr.ne']
        linarith
      have h2 : ε * (A + 1) ≤ M := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      nlinarith
  exact ⟨c, hmax_c, hcenter, hq0_ge⟩


noncomputable def trigKernel (p : List ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p.length, p.getD j 0 * Real.cos ((j : ℝ) * freqX0 * t)

theorem trigKernel_meas (p : List ℝ) : Measurable (trigKernel p) := by
  unfold trigKernel
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable

theorem trigKernel_even (p : List ℝ) (t : ℝ) : trigKernel p (-t) = trigKernel p t := by
  unfold trigKernel; apply Finset.sum_congr rfl; intro j _; rw [mul_neg, Real.cos_neg]

theorem trigKernel_le_one {p : List ℝ} (hnn : ∀ j, 0 ≤ p.getD j 0)
    (hsum : ∑ j ∈ Finset.range p.length, p.getD j 0 = 1) (t : ℝ) :
    trigKernel p t ≤ 1 := by
  unfold trigKernel
  calc ∑ j ∈ Finset.range p.length, p.getD j 0 * Real.cos ((j : ℝ) * freqX0 * t)
      ≤ ∑ j ∈ Finset.range p.length, p.getD j 0 :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hnn j) (Real.cos_le_one _)
    _ = 1 := hsum

theorem trigKernel_ge_quad {p : List ℝ} (hnn : ∀ j, 0 ≤ p.getD j 0)
    (hsum : ∑ j ∈ Finset.range p.length, p.getD j 0 = 1)
    (hcurv : ∑ j ∈ Finset.range p.length, p.getD j 0 * ((j : ℝ) * freqX0) ^ 2 ≤ 2 * paramB) (t : ℝ) :
    1 - paramB * t ^ 2 ≤ trigKernel p t := by
  have h1 : 1 - trigKernel p t = ∑ j ∈ Finset.range p.length, p.getD j 0 * (1 - Real.cos ((j : ℝ) * freqX0 * t)) := by
    conv_lhs => rw [← hsum]
    unfold trigKernel; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have h2 : ∑ j ∈ Finset.range p.length, p.getD j 0 * (1 - Real.cos ((j : ℝ) * freqX0 * t)) ≤
      ∑ j ∈ Finset.range p.length, p.getD j 0 * (((j : ℝ) * freqX0 * t) ^ 2 / 2) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (one_sub_cos_le_sq_div_two _) (hnn j)
  have h3 : ∑ j ∈ Finset.range p.length, p.getD j 0 * (((j : ℝ) * freqX0 * t) ^ 2 / 2) =
      (t ^ 2 / 2) * ∑ j ∈ Finset.range p.length, p.getD j 0 * ((j : ℝ) * freqX0) ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have h4 : (t ^ 2 / 2) * ∑ j ∈ Finset.range p.length, p.getD j 0 * ((j : ℝ) * freqX0) ^ 2 ≤ paramB * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcurv (show 0 ≤ t ^ 2 / 2 by positivity); linarith
  linarith

theorem kernel_conv_le (P : DoubledDensity) {p : List ℝ} (hlen : p.length = 37)
    (hnn : ∀ j, 0 ≤ p.getD j 0) (u0 : ℝ) :
    let C1 := ∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)
    let S1 := ∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)
    ∫ v in periodDom, P.F1 v * trigKernel p (v - u0) ≤
      p.getD 0 0 + p.getD 1 0 * Real.sqrt (C1 ^ 2 + S1 ^ 2) +
      ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ((capInt j : ℝ) / (capScale : ℝ)) := by
  intro C1 S1
  have hterm_int : ∀ j : Nat, IntegrableOn (fun v => P.F1 v * (p.getD j 0 * Real.cos ((j : ℝ) * freqX0 * (v - u0)))) periodDom := fun j =>
    (P.F1_int.const_mul (p.getD j 0)).mono'
      (P.F1_meas.mul (measurable_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable)).aestronglyMeasurable <|
      ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (hnn j)]
        have h1 : p.getD j 0 * |Real.cos ((j : ℝ) * freqX0 * (v - u0))| ≤ p.getD j 0 :=
          mul_le_of_le_one_right (hnn j) (Real.abs_cos_le_one _)
        nlinarith [P.F1_nn v]
  have hexp : ∫ v in periodDom, P.F1 v * trigKernel p (v - u0) =
      ∑ j ∈ Finset.range 37, p.getD j 0 * ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u0)) := by
    unfold trigKernel; rw [hlen]
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun j _ => hterm_int j]
    apply Finset.sum_congr rfl; intro j _
    rw [show (fun v => P.F1 v * (p.getD j 0 * Real.cos ((j : ℝ) * freqX0 * (v - u0)))) =
      (fun v => p.getD j 0 * (P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u0)))) by ext v; ring, integral_const_mul]
  rw [hexp]
  have hsplit : ∑ j ∈ Finset.range 37, p.getD j 0 * ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u0)) =
      p.getD 0 0 * (∫ v in periodDom, P.F1 v * Real.cos ((0 : ℝ) * freqX0 * (v - u0))) +
      p.getD 1 0 * (∫ v in periodDom, P.F1 v * Real.cos ((1 : ℝ) * freqX0 * (v - u0))) +
      ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u0)) := by
    have h1 : Finset.range 37 = insert 0 (insert 1 (Finset.Icc 2 36)) := by decide
    rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]; simp only [Nat.cast_zero, Nat.cast_one]; ring
  rw [hsplit]
  have h0 : ∫ v in periodDom, P.F1 v * Real.cos ((0 : ℝ) * freqX0 * (v - u0)) = 1 := by
    simp [P.F1_one]
  have hcs_mode : ∀ j : Nat,
      ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u0)) ≤
        Real.sqrt ((∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * v)) ^ 2 +
                   (∫ v in periodDom, P.F1 v * Real.sin ((j : ℝ) * freqX0 * v)) ^ 2) := fun j => by
    have hFc : IntegrableOn (fun v => P.F1 v * Real.cos ((j : ℝ) * freqX0 * v)) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
        ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v)]; nlinarith [P.F1_nn v, Real.abs_cos_le_one ((j : ℝ) * freqX0 * v)]
    have hFs : IntegrableOn (fun v => P.F1 v * Real.sin ((j : ℝ) * freqX0 * v)) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable <|
        ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v)]; nlinarith [P.F1_nn v, Real.abs_sin_le_one ((j : ℝ) * freqX0 * v)]
    rw [show (fun v => P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u0))) =
      (fun v => Real.cos ((j : ℝ) * freqX0 * u0) * (P.F1 v * Real.cos ((j : ℝ) * freqX0 * v)) +
                Real.sin ((j : ℝ) * freqX0 * u0) * (P.F1 v * Real.sin ((j : ℝ) * freqX0 * v))) by
        ext v; rw [mul_sub, Real.cos_sub]; ring,
      integral_add (hFc.const_mul _) (hFs.const_mul _), integral_const_mul, integral_const_mul]
    set a := ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * v)
    set b := ∫ v in periodDom, P.F1 v * Real.sin ((j : ℝ) * freqX0 * v)
    set θ := (j : ℝ) * freqX0 * u0
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (a * Real.sin θ - b * Real.cos θ)])
  have h1_le : ∫ v in periodDom, P.F1 v * Real.cos ((1 : ℝ) * freqX0 * (v - u0)) ≤ Real.sqrt (C1 ^ 2 + S1 ^ 2) := by
    simpa [C1, S1] using hcs_mode 1
  have hhigh_le : ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ∫ v in periodDom, P.F1 v * Real.cos ((j : ℝ) * freqX0 * (v - u0)) ≤
      ∑ j ∈ Finset.Icc 2 36, p.getD j 0 * ((capInt j : ℝ) / (capScale : ℝ)) := by
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hnn j)
    have hj1 : 1 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
    have hj36 : j ≤ 36 := by simp only [Finset.mem_Icc] at hj; omega
    have hcap := cap_bound_at j hj1 hj36
    have hmode := P.fourier_mode_cap j hj1
    refine le_trans (hcs_mode j) ?_
    rw [Real.sqrt_le_left hcap.1]
    exact le_trans hmode hcap.2
  rw [h0, mul_one]
  linarith [mul_le_mul_of_nonneg_left h1_le (hnn 1)]

theorem gap_variance_bound (P : DoubledDensity) {p : List ℝ} {r : ℝ}
    (hr : 0 < r) (hrL : r < periodL0 / 2) (hBr : paramB * r ^ 2 < 1)
    (hp_nn : ∀ t, 0 ≤ trigKernel p t) (hp_quad : ∀ t, 1 - paramB * t ^ 2 ≤ trigKernel p t) :
    let a0 := T1 P r 0
    let M0 := ∫ v in periodDom, P.F1 v * trigKernel p v
    let a_mass := ∫ v in Set.Icc (-r) r, P.F1 v
    let V1 := ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2
    a_mass = a0 + V1 / r ^ 2 ∧
    0 ≤ M0 - a0 ∧
    V1 ≤ r ^ 2 * (M0 - a0) / (1 - paramB * r ^ 2) := by
  intro a0 M0 a_mass V1
  have hsub : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hsub_oc : Set.Ioc (-r) r ⊆ periodDom := fun v hv => hsub ⟨le_of_lt hv.1, hv.2⟩
  have hF1_Icc : IntegrableOn P.F1 (Set.Icc (-r) r) := P.F1_int.mono_set hsub
  have hV1_int : IntegrableOn (fun v => P.F1 v * v ^ 2) (Set.Icc (-r) r) :=
    (hF1_Icc.const_mul (r ^ 2)).mono' (P.F1_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable <|
      (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (sq_nonneg v)]
        have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg v]) (abs_le.mpr hv)
        nlinarith [P.F1_nn v])
  have ha0_eq : a0 = a_mass - V1 / r ^ 2 := by
    dsimp only [a0, T1, a_mass, V1]
    have hi : IntegrableOn (fun v => P.F1 v * tauPer r (v - 0)) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
          nlinarith [P.F1_nn v, tauPer_le_one hr (v - 0)]
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
    rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
      (hi.mono_set hsub_oc) (hi.mono_set Set.sdiff_subset)]
    have hz : ∫ v in periodDom \ Set.Ioc (-r) r, P.F1 v * tauPer r (v - 0) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun v ⟨hv, hnot⟩ => by
        rw [sub_zero, tauPer_eq_on_dom r hv]
        have hab : r ≤ |v| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
    rw [hz, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun v => P.F1 v - (P.F1 v * v ^ 2) / r ^ 2)
      fun v hv => by rw [sub_zero, tauPer_eq_on_dom r (hsub hv), tauR_eq_of_abs_le hr (abs_le.mpr hv)]; ring,
      integral_sub hF1_Icc (hV1_int.div_const (r ^ 2)), integral_div]
  have hM0_int : IntegrableOn (fun v => P.F1 v * trigKernel p v) periodDom := by
    refine (P.F1_int.const_mul (∑ j ∈ Finset.range p.length, |p.getD j 0|)).mono'
      (P.F1_meas.mul (trigKernel_meas p)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (hp_nn v)]
    have htk : trigKernel p v ≤ ∑ j ∈ Finset.range p.length, |p.getD j 0| := by
      unfold trigKernel
      refine Finset.sum_le_sum fun j _ => le_trans (le_abs_self _) ?_
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    nlinarith [P.F1_nn v]
  have hM0_ge : a_mass - paramB * V1 ≤ M0 := by
    have h1 : ∫ v in Set.Icc (-r) r, P.F1 v * trigKernel p v ≤ M0 :=
      setIntegral_mono_set hM0_int (ae_of_all _ fun v => mul_nonneg (P.F1_nn v) (hp_nn v)) (subset_ae_le hsub)
    have h2 : ∫ v in Set.Icc (-r) r, P.F1 v * (1 - paramB * v ^ 2) ≤ ∫ v in Set.Icc (-r) r, P.F1 v * trigKernel p v := by
      have hi_q : IntegrableOn (fun v => P.F1 v * (1 - paramB * v ^ 2)) (Set.Icc (-r) r) := by
        rw [show (fun v => P.F1 v * (1 - paramB * v ^ 2)) = (fun v => P.F1 v - paramB * (P.F1 v * v ^ 2)) by ext v; ring]
        exact hF1_Icc.sub (hV1_int.const_mul paramB)
      exact setIntegral_mono_on hi_q (hM0_int.mono_set hsub) measurableSet_Icc fun v _ =>
        mul_le_mul_of_nonneg_left (hp_quad v) (P.F1_nn v)
    have h3 : ∫ v in Set.Icc (-r) r, P.F1 v * (1 - paramB * v ^ 2) = a_mass - paramB * V1 := by
      rw [show (fun v => P.F1 v * (1 - paramB * v ^ 2)) = (fun v => P.F1 v - paramB * (P.F1 v * v ^ 2)) by ext v; ring,
        integral_sub hF1_Icc (hV1_int.const_mul paramB), integral_const_mul]
    linarith
  have hV1_nn : 0 ≤ V1 := integral_nonneg fun v => mul_nonneg (P.F1_nn v) (sq_nonneg v)
  have h1mBr : 0 < 1 - paramB * r ^ 2 := by linarith
  have hdiff : V1 * (1 - paramB * r ^ 2) / r ^ 2 ≤ M0 - a0 := by
    have : V1 / r ^ 2 - paramB * V1 = V1 * (1 - paramB * r ^ 2) / r ^ 2 := by field_simp [hr.ne']
    linarith
  refine ⟨by linarith, le_trans (by positivity) hdiff, ?_⟩
  rw [le_div_iff₀ h1mBr]
  have := mul_le_mul_of_nonneg_right hdiff (sq_pos_of_pos hr).le
  have heq : V1 * (1 - paramB * r ^ 2) / r ^ 2 * r ^ 2 = V1 * (1 - paramB * r ^ 2) := by field_simp [hr.ne']
  linarith

theorem parabolic_smooth_pointwise {F : ℝ → ℝ} {r R μ a_par V_orig : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (ha_pos : 0 < a_par)
    (hF_nn : ∀ v, 0 ≤ F v) (hF_int : IntegrableOn F (Set.Icc (-r) r))
    (hcenter : ∫ v in Set.Icc (-r) r, F v * (v - μ) = 0)
    (ha_par : a_par = ∫ v in Set.Icc (-r) r, F v * (1 - v ^ 2 / r ^ 2))
    (hV_orig : V_orig = ∫ v in Set.Icc (-r) r, F v * v ^ 2)
    (hR_eq : R ^ 2 = r ^ 2 * (1 + V_orig / (a_par * r ^ 2)))
    {x : ℝ} (hx : |x| ≤ r) :
    a_par * tauR r x ≤ ∫ v in Set.Icc (-r) r, F v * tauR R (x + μ - v) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hFv_int : IntegrableOn (fun v => F v * v) (Set.Icc (-r) r) :=
    (hF_int.const_mul r).mono' (hF_int.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable) <|
      (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn v)]
        have : |v| ≤ r := abs_le.mpr hv; nlinarith [hF_nn v])
  have hFv2_int : IntegrableOn (fun v => F v * v ^ 2) (Set.Icc (-r) r) :=
    (hF_int.const_mul (r ^ 2)).mono' (hF_int.aestronglyMeasurable.mul (measurable_id.pow_const 2).aestronglyMeasurable) <|
      (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn v), abs_of_nonneg (sq_nonneg v)]
        have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg v]) (abs_le.mpr hv)
        nlinarith [hF_nn v])
  have hF_tau : IntegrableOn (fun v => F v * tauR R (x + μ - v)) (Set.Icc (-r) r) :=
    hF_int.mono' (hF_int.aestronglyMeasurable.mul ((tauR_meas R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable) <|
      ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn v), abs_of_nonneg (tauR_nonneg R _)]
        nlinarith [hF_nn v, tauR_le_one hR_pos (x + μ - v)]
  have hF_poly : IntegrableOn (fun v => F v * (1 - (x + μ - v) ^ 2 / R ^ 2)) (Set.Icc (-r) r) := by
    rw [show (fun v => F v * (1 - (x + μ - v) ^ 2 / R ^ 2)) =
      (fun v => (1 - x ^ 2 / R ^ 2) * F v + ((2 * x / R ^ 2) * (F v * (v - μ)) - (1 / R ^ 2) * (F v * (v - μ) ^ 2))) by
        ext v; ring]
    have hFvm : IntegrableOn (fun v => F v * (v - μ)) (Set.Icc (-r) r) := by
      rw [show (fun v => F v * (v - μ)) = (fun v => F v * v - μ * F v) by ext v; ring]
      exact hFv_int.sub (hF_int.const_mul μ)
    have hFvm2 : IntegrableOn (fun v => F v * (v - μ) ^ 2) (Set.Icc (-r) r) := by
      rw [show (fun v => F v * (v - μ) ^ 2) = (fun v => F v * v ^ 2 - 2 * μ * (F v * v) + μ ^ 2 * F v) by ext v; ring]
      exact (hFv2_int.sub (hFv_int.const_mul (2 * μ))).add (hF_int.const_mul (μ ^ 2))
    exact (hF_int.const_mul _).add ((hFvm.const_mul _).sub (hFvm2.const_mul _))
  have hmono : ∫ v in Set.Icc (-r) r, F v * (1 - (x + μ - v) ^ 2 / R ^ 2) ≤
      ∫ v in Set.Icc (-r) r, F v * tauR R (x + μ - v) :=
    setIntegral_mono_on hF_poly hF_tau measurableSet_Icc fun v _ =>
      mul_le_mul_of_nonneg_left (le_max_right 0 _) (hF_nn v)
  refine le_trans ?_ hmono
  set a_mass := ∫ v in Set.Icc (-r) r, F v
  have ham : a_mass = a_par + V_orig / r ^ 2 := by
    rw [ha_par, hV_orig, ← integral_div, ← integral_add]
    · refine setIntegral_congr_fun measurableSet_Icc fun v _ => by ring
    · rw [show (fun v => F v * (1 - v ^ 2 / r ^ 2)) = (fun v => F v - (F v * v ^ 2) / r ^ 2) by ext v; ring]
      exact hF_int.sub (hFv2_int.div_const _)
    · exact hFv2_int.div_const _
  have hV_le : ∫ v in Set.Icc (-r) r, F v * (v - μ) ^ 2 ≤ V_orig := by
    have hFvm2_eq : ∫ v in Set.Icc (-r) r, F v * (v - μ) ^ 2 = V_orig - μ ^ 2 * a_mass := by
      have hμ : ∫ v in Set.Icc (-r) r, F v * v = μ * a_mass := by
        rw [show (fun v => F v * (v - μ)) = (fun v => F v * v - μ * F v) by ext v; ring,
          integral_sub hFv_int (hF_int.const_mul μ), integral_const_mul] at hcenter
        linarith
      have hsub_i : IntegrableOn (fun v => F v * v ^ 2 - 2 * μ * (F v * v)) (Set.Icc (-r) r) :=
        hFv2_int.sub (hFv_int.const_mul (2 * μ))
      rw [show (fun v => F v * (v - μ) ^ 2) = (fun v => (F v * v ^ 2 - 2 * μ * (F v * v)) + μ ^ 2 * F v) by ext v; ring,
        integral_add hsub_i (hF_int.const_mul (μ ^ 2)),
        integral_sub hFv2_int (hFv_int.const_mul (2 * μ)), integral_const_mul, integral_const_mul, hμ, ← hV_orig]; ring
    have ha_nn : 0 ≤ a_mass := integral_nonneg fun v => hF_nn v
    nlinarith [sq_nonneg μ]
  have heval : ∫ v in Set.Icc (-r) r, F v * (1 - (x + μ - v) ^ 2 / R ^ 2) =
      (1 - x ^ 2 / R ^ 2) * a_mass - (1 / R ^ 2) * ∫ v in Set.Icc (-r) r, F v * (v - μ) ^ 2 := by
    have hFvm : IntegrableOn (fun v => F v * (v - μ)) (Set.Icc (-r) r) := by
      rw [show (fun v => F v * (v - μ)) = (fun v => F v * v - μ * F v) by ext v; ring]
      exact hFv_int.sub (hF_int.const_mul μ)
    have hFvm2 : IntegrableOn (fun v => F v * (v - μ) ^ 2) (Set.Icc (-r) r) := by
      rw [show (fun v => F v * (v - μ) ^ 2) = (fun v => F v * v ^ 2 - 2 * μ * (F v * v) + μ ^ 2 * F v) by ext v; ring]
      exact (hFv2_int.sub (hFv_int.const_mul (2 * μ))).add (hF_int.const_mul (μ ^ 2))
    have hadd_i : IntegrableOn (fun v => (1 - x ^ 2 / R ^ 2) * F v + (2 * x / R ^ 2) * (F v * (v - μ))) (Set.Icc (-r) r) :=
      (hF_int.const_mul _).add (hFvm.const_mul _)
    rw [show (fun v => F v * (1 - (x + μ - v) ^ 2 / R ^ 2)) =
      (fun v => ((1 - x ^ 2 / R ^ 2) * F v + (2 * x / R ^ 2) * (F v * (v - μ))) - (1 / R ^ 2) * (F v * (v - μ) ^ 2)) by
        ext v; ring,
      integral_sub hadd_i (hFvm2.const_mul _),
      integral_add (hF_int.const_mul _) (hFvm.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hcenter, mul_zero, add_zero]
  rw [heval, tauR_eq_of_abs_le hr hx]
  have h1 : (1 - x ^ 2 / R ^ 2) * a_mass - (1 / R ^ 2) * V_orig ≤
      (1 - x ^ 2 / R ^ 2) * a_mass - (1 / R ^ 2) * ∫ v in Set.Icc (-r) r, F v * (v - μ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hV_le (show (0 : ℝ) ≤ 1 / R ^ 2 by positivity); linarith
  refine le_trans ?_ h1
  have hV_nn : 0 ≤ V_orig := by rw [hV_orig]; exact integral_nonneg fun v => mul_nonneg (hF_nn v) (sq_nonneg v)
  have hR_rel : a_mass * r ^ 2 = a_par * R ^ 2 := by rw [hR_eq, ham]; field_simp [hr.ne', ha_pos.ne']
  have hfrac : a_mass / R ^ 2 = a_par / r ^ 2 := by
    rw [div_eq_div_iff (sq_pos_of_pos hR_pos).ne' (sq_pos_of_pos hr).ne']; exact hR_rel
  have hid : (1 - x ^ 2 / R ^ 2) * a_mass - (1 / R ^ 2) * V_orig =
      a_par * (1 - x ^ 2 / r ^ 2) + V_orig * (1 / r ^ 2 - 1 / R ^ 2) := by
    have h2 : x ^ 2 / R ^ 2 * a_mass = a_par * (x ^ 2 / r ^ 2) := by
      rw [show x ^ 2 / R ^ 2 * a_mass = x ^ 2 * (a_mass / R ^ 2) by ring, hfrac]; ring
    rw [sub_mul, one_mul, h2, ham]; ring
  rw [hid]
  have h1r : 1 / R ^ 2 ≤ 1 / r ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hr) (sq_le_sq' (by linarith) hR)
  nlinarith

theorem integral_H2_pos_half_le (P : DoubledDensity) :
    ∫ t in Set.Ioc (0 : ℝ) periodL0, P.H2 t * (1 - Real.cos (freqX0 * t)) ≤ deltaHi / 2 := by
  have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
    measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hint : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) period2Dom :=
    (P.H2_int.const_mul 2).mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
        have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg h1]; nlinarith [P.H2_nn t]
  have hsplit : period2Dom = Set.Ioc (-periodL0) 0 ∪ Set.Ioc 0 periodL0 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [periodL0_pos]) periodL0_pos.le).symm
  have hneg_eq : ∫ t in Set.Ioc (-periodL0) (0 : ℝ), P.H2 t * (1 - Real.cos (freqX0 * t)) =
      ∫ t in Set.Ioc (0 : ℝ) periodL0, P.H2 t * (1 - Real.cos (freqX0 * t)) := by
    rw [← intervalIntegral.integral_of_le (by linarith [periodL0_pos] : -periodL0 ≤ 0),
      ← intervalIntegral.integral_of_le periodL0_pos.le]
    have hcn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := periodL0)
      (f := fun t => P.H2 t * (1 - Real.cos (freqX0 * t)))
    simp only [neg_zero] at hcn
    rw [← hcn]
    refine intervalIntegral.integral_congr fun t _ => by rw [P.H2_even t, mul_neg, Real.cos_neg]
  have htot : ∫ t in period2Dom, P.H2 t * (1 - Real.cos (freqX0 * t)) =
      2 * ∫ t in Set.Ioc (0 : ℝ) periodL0, P.H2 t * (1 - Real.cos (freqX0 * t)) := by
    conv_lhs => rw [hsplit]
    rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (by rw [hsplit]; exact Set.subset_union_left))
      (hint.mono_set (by rw [hsplit]; exact Set.subset_union_right)), hneg_eq]; ring
  have hphi : ∫ t in period2Dom, P.H2 t * (1 - Real.cos (freqX0 * t)) = P.phiCore + P.phiGap := by
    have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ period2Dom := fun x hx =>
      ⟨by linarith [hx.1, periodL0_gt_one], by linarith [hx.2, periodL0_gt_one]⟩
    unfold DoubledDensity.phiCore DoubledDensity.phiGap
    rw [← setIntegral_union disjoint_sdiff_self_right (period2Dom_meas.diff measurableSet_Ioc)
      (hint.mono_set hsub) (hint.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsub]
  have hdef := P.fourier_deficit_split
  have hdhi := delta_le_deltaHi
  have hsq : 0 ≤ (∫ u in periodDom, P.F1 u * Real.cos (freqX0 * u)) ^ 2 +
      (∫ u in periodDom, P.F1 u * Real.sin (freqX0 * u)) ^ 2 := by positivity
  linarith

theorem integral_H1_pos_half_le (P : DoubledDensity) :
    ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H1 t * (1 - Real.cos (freqX0 * t)) ≤ deltaHi / 2 := by
  have hL := periodL0_pos
  have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
  have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
    measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
  have hH2_phi : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) period2Dom :=
    (P.H2_int.const_mul 2).mono' (P.H2_meas.mul hcos_m).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
        have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg h1]; nlinarith [P.H2_nn t]
  have h1 : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) (Set.Ioc 0 (periodL0 / 2)) :=
    hH2_phi.mono_set fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2_eq : ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H2 (t + periodL0) * (1 - Real.cos (freqX0 * t)) =
      ∫ s in Set.Ioc (periodL0 / 2) periodL0, P.H2 s * (1 - Real.cos (freqX0 * s)) := by
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ periodL0 / 2),
      ← intervalIntegral.integral_of_le (by linarith : periodL0 / 2 ≤ periodL0)]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun s => P.H2 s * (1 - Real.cos (freqX0 * s))) periodL0 (a := 0) (b := periodL0 / 2)
    rw [sub_zero, show periodL0 - periodL0 / 2 = periodL0 / 2 by ring] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hH : P.H2 (t + periodL0) = P.H2 (periodL0 - t) := by
      rw [← P.H2_even (periodL0 - t)]
      have hp := P.H2_per (-(periodL0 - t))
      rw [show -(periodL0 - t) + period2L0 = t + periodL0 by unfold period2L0; ring] at hp
      exact hp
    have hC : Real.cos (freqX0 * (periodL0 - t)) = Real.cos (freqX0 * t) := by
      rw [mul_sub, hx0L, show 2 * Real.pi - freqX0 * t = -(freqX0 * t) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
    rw [hH, hC]
  have h2_int : IntegrableOn (fun t => P.H2 (t + periodL0) * (1 - Real.cos (freqX0 * t))) (Set.Ioc 0 (periodL0 / 2)) := by
    have hf := (setIntegral_period2Dom_fold P.H2_meas P.H2_per P.H2_int).2.1
    refine ((hf.mono_set (fun t (ht : t ∈ Set.Ioc 0 (periodL0 / 2)) => ⟨by linarith [ht.1, periodL0_pos], ht.2⟩)).const_mul 2).mono'
      ((P.H2_meas.comp (measurable_id.add measurable_const)).mul hcos_m).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have ha : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
    have hb : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn _), abs_of_nonneg ha]; nlinarith [P.H2_nn (t + periodL0)]
  have hsum_eq : ∫ t in Set.Ioc (0 : ℝ) (periodL0 / 2), P.H1 t * (1 - Real.cos (freqX0 * t)) =
      ∫ t in Set.Ioc (0 : ℝ) periodL0, P.H2 t * (1 - Real.cos (freqX0 * t)) := by
    rw [show (fun t => P.H1 t * (1 - Real.cos (freqX0 * t))) =
      (fun t => P.H2 t * (1 - Real.cos (freqX0 * t)) + P.H2 (t + periodL0) * (1 - Real.cos (freqX0 * t))) by
        ext t; unfold DoubledDensity.H1; ring,
      integral_add h1 h2_int, h2_eq,
      ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1
        (hH2_phi.mono_set fun t ht => ⟨by linarith [ht.1], ht.2⟩),
      Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  rw [hsum_eq]; exact integral_H2_pos_half_le P

private lemma parabolic_smooth_T1_step1 (P : DoubledDensity) {r R a0 V1 : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hRL : R < periodL0 / 2)
    (ha0_pos : 0 < a0) (ha0 : a0 = T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hV1 : V1 = ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2)
    (hR_eq : R ^ 2 = r ^ 2 * (1 + V1 / (a0 * r ^ 2))) (u : ℝ) :
    a0 * T1 P r u ≤ ∫ t in periodDom, P.G1 t * tauPer R (t - u) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hrL : r < periodL0 / 2 := lt_of_le_of_lt hR hRL
  have hsub_r : Set.Icc (-r) r ⊆ periodDom := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hF1_r : IntegrableOn P.F1 (Set.Icc (-r) r) := P.F1_int.mono_set hsub_r
  have ha0_eq : a0 = ∫ v in Set.Icc (-r) r, P.F1 v * (1 - v ^ 2 / r ^ 2) := by
    rw [ha0]; unfold T1
    have hsub_oc : Set.Ioc (-r) r ⊆ periodDom := fun v hv => hsub_r ⟨le_of_lt hv.1, hv.2⟩
    have hi : IntegrableOn (fun v => P.F1 v * tauPer r (v - 0)) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg r _)]
          nlinarith [P.F1_nn v, tauPer_le_one hr (v - 0)]
    conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
    rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
      (hi.mono_set hsub_oc) (hi.mono_set Set.sdiff_subset)]
    have hz : ∫ v in periodDom \ Set.Ioc (-r) r, P.F1 v * tauPer r (v - 0) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun v ⟨hv, hnot⟩ => by
        rw [sub_zero, tauPer_eq_on_dom r hv]
        have hab : r ≤ |v| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [tauR_eq_zero_of_abs_ge hr hab, mul_zero]
    rw [hz, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv => by
      rw [sub_zero, tauPer_eq_on_dom r (hsub_r hv), tauR_eq_of_abs_le hr (abs_le.mpr hv)]
  have hψ_meas : Measurable (fun t => tauPer R (t - u)) := (tauPer_meas R).comp (measurable_id.sub measurable_const)
  have hψ_per : Function.Periodic (fun t => tauPer R (t - u)) periodL0 := fun t => by
    dsimp only; rw [show t + periodL0 - u = (t - u) + periodL0 by ring, tauPer_per]
  rw [P.bilinear_corr1 hψ_meas hψ_per ⟨1, fun t => by rw [abs_of_nonneg (tauPer_nonneg R _)]; exact tauPer_le_one hR_pos _⟩]
  have htau_ge : ∀ x v : ℝ, tauR R (x - v) ≤ tauPer R (x - v) := fun x v => by
    by_cases h1 : |x - v| ≤ R
    · have hmem : x - v ∈ periodDom := ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      rw [tauPer_eq_on_dom R hmem]
    · push Not at h1; rw [tauR_eq_zero_of_abs_ge hR_pos h1.le]; exact tauPer_nonneg R _
  have hF1_prod : IntegrableOn (fun p : ℝ × ℝ => P.F1 p.1 * (P.F1 p.2 * tauPer R (p.2 - p.1 - u))) (periodDom ×ˢ periodDom) := by
    have hm : Measurable (fun p : ℝ × ℝ => P.F1 p.1 * (P.F1 p.2 * tauPer R (p.2 - p.1 - u))) :=
      (P.F1_meas.comp measurable_fst).mul ((P.F1_meas.comp measurable_snd).mul
        ((tauPer_meas R).comp ((measurable_snd.sub measurable_fst).sub measurable_const)))
    have hprod : IntegrableOn (fun p : ℝ × ℝ => P.F1 p.1 * P.F1 p.2) (periodDom ×ˢ periodDom) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact P.F1_int.mul_prod P.F1_int
    exact hprod.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F1_nn p.1), abs_of_nonneg (P.F1_nn p.2),
        abs_of_nonneg (tauPer_nonneg R _)]
      nlinarith [mul_nonneg (P.F1_nn p.1) (P.F1_nn p.2), tauPer_le_one hR_pos (p.2 - p.1 - u)])
  have hswap : ∫ v in periodDom, P.F1 v * (∫ w in periodDom, P.F1 w * tauPer R (w - v - u)) =
      ∫ w in periodDom, P.F1 w * (∫ v in periodDom, P.F1 v * tauPer R (w - v - u)) := by
    have h1 : ∫ v in periodDom, P.F1 v * (∫ w in periodDom, P.F1 w * tauPer R (w - v - u)) =
        ∫ v in periodDom, ∫ w in periodDom, P.F1 v * (P.F1 w * tauPer R (w - v - u)) := by
      congr 1; ext v; rw [integral_const_mul]
    have h2 : ∫ w in periodDom, P.F1 w * (∫ v in periodDom, P.F1 v * tauPer R (w - v - u)) =
        ∫ w in periodDom, ∫ v in periodDom, P.F1 v * (P.F1 w * tauPer R (w - v - u)) := by
      congr 1; ext w; rw [← integral_const_mul]; congr 1; ext v; ring
    rw [h1, h2]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF1_prod
    exact integral_integral_swap hF1_prod
  rw [hswap]
  unfold T1; rw [← integral_const_mul]
  have hI_int : IntegrableOn (fun w => P.F1 w * ∫ v in periodDom, P.F1 v * tauPer R (w - v - u)) periodDom := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF1_prod
    have h2 := hF1_prod.integral_prod_right
    unfold IntegrableOn
    refine h2.congr (ae_of_all _ fun w => ?_)
    dsimp only; rw [← integral_const_mul]
    refine setIntegral_congr_fun periodDom_meas fun v _ => by ring
  have hT1_int : IntegrableOn (fun w => a0 * (P.F1 w * tauPer r (w - u))) periodDom :=
    (P.F1_int.const_mul a0).mono'
      (measurable_const.mul (P.F1_meas.mul ((tauPer_meas r).comp (measurable_id.sub measurable_const)))).aestronglyMeasurable <|
      ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha0_pos.le, abs_of_nonneg (P.F1_nn w),
          abs_of_nonneg (tauPer_nonneg r _)]
        nlinarith [mul_nonneg ha0_pos.le (P.F1_nn w), tauPer_le_one hr (w - u)]
  refine setIntegral_mono_on hT1_int hI_int periodDom_meas fun w _ => ?_
  rw [show a0 * (P.F1 w * tauPer r (w - u)) = P.F1 w * (a0 * tauPer r (w - u)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (P.F1_nn w)
  set x := wrap1 (w - u)
  by_cases hx : |x| ≤ r
  · have hpt := parabolic_smooth_pointwise (μ := 0) hr hR ha0_pos P.F1_nn hF1_r
      (by simp only [sub_zero]; exact hcenter) ha0_eq hV1 hR_eq hx
    simp only [add_zero] at hpt
    refine le_trans hpt ?_
    have hi_v : IntegrableOn (fun v => P.F1 v * tauPer R (w - v - u)) periodDom :=
      P.F1_int.mono' (P.F1_meas.mul ((tauPer_meas R).comp ((measurable_const.sub measurable_id).sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauPer_nonneg R _)]
          nlinarith [P.F1_nn v, tauPer_le_one hR_pos (w - v - u)]
    have hi_R : IntegrableOn (fun v => P.F1 v * tauR R (x - v)) (Set.Icc (-r) r) :=
      hF1_r.mono' (P.F1_meas.mul ((tauR_meas R).comp (measurable_const.sub measurable_id))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F1_nn v), abs_of_nonneg (tauR_nonneg R _)]
          nlinarith [P.F1_nn v, tauR_le_one hR_pos (x - v)]
    refine le_trans (setIntegral_mono_on hi_R (hi_v.mono_set hsub_r) measurableSet_Icc fun v _ => ?_)
      (setIntegral_mono_set hi_v (ae_of_all _ fun v => mul_nonneg (P.F1_nn v) (tauPer_nonneg R _)) (subset_ae_le hsub_r))
    have hper_eq : tauPer R (w - v - u) = tauPer R (x - v) := by
      let k : ℤ := Int.ceil (((w - u) - periodL0 / 2) / periodL0)
      have hwu : w - u = x + (k : ℝ) * periodL0 := by dsimp only [x, wrap1, k]; ring
      have hp := (tauPer_per R).zsmul k (x - v)
      simp only [zsmul_eq_mul] at hp
      rw [show w - v - u = (x - v) + (k : ℝ) * periodL0 by linarith, hp]
    rw [hper_eq]; exact mul_le_mul_of_nonneg_left (htau_ge x v) (P.F1_nn v)
  · push Not at hx
    unfold tauPer; rw [tauR_eq_zero_of_abs_ge hr hx.le, mul_zero]
    exact integral_nonneg fun v => mul_nonneg (P.F1_nn v) (tauPer_nonneg R _)

private lemma parabolic_smooth_T1_step2 (P : DoubledDensity) {r R s_lo z_hi phi_b dw : ℝ}
    (hr : 0 < r) (hR : r ≤ R)
    (hs_lo : R < s_lo) (hphi_pos : 0 < phi_b)
    (hdw : ∀ t ∈ Set.Icc (s_lo - R) (z_hi + R), doubleWindow t ≤ dw)
    (hphi : ∀ t ∈ Set.Icc (s_lo - R) (z_hi + R), phi_b ≤ 1 - Real.cos (freqX0 * t))
    (hz_hi : z_hi + R ≤ periodL0 / 2)
    {u : ℝ} (hu_lo : s_lo ≤ |u|) (hu_hi : |u| ≤ z_hi) :
    ∫ t in periodDom, P.G1 t * tauPer R (t - u) ≤
      (R / r) * (dw * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_b := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hG_even : ∫ t in periodDom, P.G1 t * tauPer R (t - u) = ∫ t in periodDom, P.G1 t * tauPer R (t - |u|) := by
    by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_neg (lt_of_not_ge hu0)]
      have hneg : ∫ t in periodDom, P.G1 t * tauPer R (t - u) =
          ∫ t in Set.Ioo (-periodL0 / 2) (periodL0 / 2), P.G1 t * tauPer R (t - u) :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).trans rfl
      have hneg2 : ∫ t in periodDom, P.G1 t * tauPer R (t - -u) =
          ∫ t in Set.Ioo (-periodL0 / 2) (periodL0 / 2), P.G1 t * tauPer R (t - -u) :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).trans rfl
      rw [hneg, hneg2, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [periodL0_pos] : -periodL0 / 2 ≤ periodL0 / 2),
        ← intervalIntegral.integral_of_le (by linarith [periodL0_pos] : -periodL0 / 2 ≤ periodL0 / 2)]
      have hcn := intervalIntegral.integral_comp_neg (a := -periodL0 / 2) (b := periodL0 / 2)
        (f := fun t => P.G1 t * tauPer R (t - u))
      rw [show -(-periodL0 / 2) = periodL0 / 2 by ring, show -(periodL0 / 2) = -periodL0 / 2 by ring] at hcn
      rw [← hcn]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, ∀ k : ℤ, -t - u ≠ periodL0 / 2 + (k : ℝ) * periodL0 := by
        rw [ae_all_iff]; intro k
        have : {t : ℝ | -t - u = periodL0 / 2 + (k : ℝ) * periodL0} = {-(u + periodL0 / 2 + (k : ℝ) * periodL0)} := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor <;> intro h <;> linarith
        rw [ae_iff]; simp only [not_not]; rw [this]; exact measure_singleton _
      filter_upwards [hne] with t ht _
      rw [P.G1_even t]
      have hwe : wrap1 (-t - u) = -wrap1 (t + u) := by
        have hw := wrap1_mem (t + u)
        have hne_end : wrap1 (t + u) ≠ periodL0 / 2 := by
          intro heq
          let k : ℤ := Int.ceil (((t + u) - periodL0 / 2) / periodL0)
          have h1 : t + u = periodL0 / 2 + (k : ℝ) * periodL0 := by
            have : wrap1 (t + u) = (t + u) - (k : ℝ) * periodL0 := rfl; linarith
          exact ht (-k - 1) (by push_cast; linarith)
        have hlt : wrap1 (t + u) < periodL0 / 2 := lt_of_le_of_ne hw.2 hne_end
        have hmem_neg : -wrap1 (t + u) ∈ periodDom := ⟨by linarith, by linarith [hw.1]⟩
        let k : ℤ := Int.ceil (((t + u) - periodL0 / 2) / periodL0)
        have hsub_eq : -t - u = -wrap1 (t + u) + ((-k : ℤ) : ℝ) * periodL0 := by
          have : wrap1 (t + u) = (t + u) - (k : ℝ) * periodL0 := rfl; push_cast; linarith
        rw [hsub_eq]
        have hp := wrap1_periodic.zsmul (-k) (-wrap1 (t + u))
        simp only [zsmul_eq_mul] at hp
        rw [hp, wrap1_eq_self hmem_neg]
      unfold tauPer; rw [sub_neg_eq_add, hwe, tauR_even]
  rw [hG_even]
  set u' := |u|
  have hu'_sub : Set.Icc (u' - R) (u' + R) ⊆ Set.Ioc (0 : ℝ) (periodL0 / 2) := fun t ht =>
    ⟨by linarith [ht.1, hu_lo], by linarith [ht.2, hu_hi]⟩
  have hsub_dom : Set.Icc (u' - R) (u' + R) ⊆ periodDom := fun t ht =>
    ⟨by linarith [(hu'_sub ht).1, periodL0_pos], (hu'_sub ht).2⟩
  have hsub_oc : Set.Ioc (u' - R) (u' + R) ⊆ periodDom := fun t ht => hsub_dom ⟨le_of_lt ht.1, ht.2⟩
  have hG_int : IntegrableOn (fun t => P.G1 t * tauPer R (t - u')) periodDom :=
    P.G1_int.mono' (P.G1_meas.mul ((tauPer_meas R).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.G1_nn t), abs_of_nonneg (tauPer_nonneg R _)]
        nlinarith [P.G1_nn t, tauPer_le_one hR_pos (t - u')]
  have hzero_out : ∫ t in periodDom \ Set.Ioc (u' - R) (u' + R), P.G1 t * tauPer R (t - u') = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ⟨ht, hnot⟩ => ?_
    have hab : R ≤ |wrap1 (t - u')| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      by_cases hdom : -periodL0 / 2 < t - u'
      · have hmem : t - u' ∈ periodDom := ⟨hdom, by linarith [ht.2, hu_lo]⟩
        rw [wrap1_eq_self hmem]
        rcases hnot with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      · push Not at hdom
        have hmem : t - u' + periodL0 ∈ periodDom := ⟨by linarith [ht.1, hu_hi], by linarith⟩
        have hp := wrap1_periodic (t - u')
        rw [← hp, wrap1_eq_self hmem, abs_of_pos (by linarith [ht.1, hu_hi])]; linarith [ht.1, hu_hi]
    unfold tauPer; rw [tauR_eq_zero_of_abs_ge hR_pos hab, mul_zero]
  conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
  rw [setIntegral_union disjoint_sdiff_self_right (periodDom_meas.diff measurableSet_Ioc)
    (hG_int.mono_set hsub_oc) (hG_int.mono_set Set.sdiff_subset), hzero_out, add_zero]
  have hae_sub : ∀ᵐ t ∂(volume.restrict (Set.Ioc (u' - R) (u' + R))),
      P.G1 t * tauPer R (t - u') = targetM * doubleWindow t * tauR R (t - u') + P.H1 t * tauR R (t - u') := by
    have hae_g := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub_oc P.G1_ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_g] with t ht hg
    have hmem : t - u' ∈ periodDom := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hg, tauPer_eq_on_dom R hmem]; ring
  have hW_int : IntegrableOn (fun t => targetM * doubleWindow t * tauR R (t - u')) (Set.Ioc (u' - R) (u' + R)) :=
    (integrableOn_const (C := (2 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      ((measurable_const.mul doubleWindow_meas).mul ((tauR_meas R).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tauR_nonneg R _)]
        have hm : |targetM| ≤ 1 := by unfold targetM; norm_num
        have hw : |doubleWindow t| ≤ 2 := by unfold doubleWindow; split_ifs <;> norm_num
        have h1 : |targetM| * |doubleWindow t| ≤ 2 := by nlinarith [abs_nonneg targetM, abs_nonneg (doubleWindow t)]
        nlinarith [tauR_nonneg R (t - u'), tauR_le_one hR_pos (t - u')]
  have hH_int : IntegrableOn (fun t => P.H1 t * tauR R (t - u')) (Set.Ioc (u' - R) (u' + R)) :=
    (P.H1_int.mono_set hsub_oc).mono'
      (P.H1_meas.mul ((tauR_meas R).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H1_nn t), abs_of_nonneg (tauR_nonneg R _)]
        nlinarith [P.H1_nn t, tauR_le_one hR_pos (t - u')]
  rw [integral_congr_ae hae_sub, integral_add hW_int hH_int]
  have hW_le : ∫ t in Set.Ioc (u' - R) (u' + R), targetM * doubleWindow t * tauR R (t - u') ≤
      (R / r) * (dw * ((4 / 3 : ℝ) * targetM * r)) := by
    have h1 : ∫ t in Set.Ioc (u' - R) (u' + R), targetM * doubleWindow t * tauR R (t - u') ≤
        ∫ t in Set.Ioc (u' - R) (u' + R), (targetM * dw) * tauR R (t - u') := by
      refine setIntegral_mono_on hW_int
        (((integrableOn_const (C := |targetM * dw|) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
          (measurable_const.mul ((tauR_meas R).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
          (ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tauR_nonneg R _)]
            nlinarith [abs_nonneg (targetM * dw), tauR_le_one hR_pos (t - u')])))
        measurableSet_Ioc fun t ht => ?_
      have hmem : t ∈ Set.Icc (s_lo - R) (z_hi + R) := ⟨by linarith [ht.1, hu_lo], by linarith [ht.2, hu_hi]⟩
      have hdwt := hdw t hmem
      have htm : 0 ≤ targetM := targetM_pos.le
      have htr : 0 ≤ tauR R (t - u') := tauR_nonneg R _
      nlinarith [mul_le_mul_of_nonneg_left hdwt htm]
    refine le_trans h1 ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : u' - R ≤ u' + R),
      intervalIntegral.integral_comp_sub_right (f := tauR R) u',
      show u' - R - u' = -R by ring, show u' + R - u' = R by ring,
      intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      integral_tauR_Icc hR_pos]
    have : targetM * dw * ((4 / 3 : ℝ) * R) = (R / r) * (dw * ((4 / 3 : ℝ) * targetM * r)) := by
      field_simp [hr.ne']
    linarith
  have hH_le : ∫ t in Set.Ioc (u' - R) (u' + R), P.H1 t * tauR R (t - u') ≤ (deltaHi / 2) / phi_b := by
    have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
      measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    have hH1_phi : IntegrableOn (fun t => P.H1 t * (1 - Real.cos (freqX0 * t))) (Set.Ioc 0 (periodL0 / 2)) :=
      ((P.H1_int.mono_set (fun t (ht : t ∈ Set.Ioc 0 (periodL0 / 2)) => ⟨by linarith [ht.1, periodL0_pos], ht.2⟩)).const_mul 2).mono'
        (P.H1_meas.mul hcos_m).aestronglyMeasurable <| ae_of_all _ fun t => by
          have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
          have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H1_nn t), abs_of_nonneg h1]; nlinarith [P.H1_nn t]
    have hsub_half : Set.Ioc (u' - R) (u' + R) ⊆ Set.Ioc 0 (periodL0 / 2) := fun t ht => hu'_sub ⟨le_of_lt ht.1, ht.2⟩
    have h1 : ∫ t in Set.Ioc (u' - R) (u' + R), P.H1 t * tauR R (t - u') ≤
        ∫ t in Set.Ioc (u' - R) (u' + R), P.H1 t * (1 - Real.cos (freqX0 * t)) / phi_b := by
      refine setIntegral_mono_on hH_int ((hH1_phi.mono_set hsub_half).div_const phi_b) measurableSet_Ioc fun t ht => ?_
      have hmem : t ∈ Set.Icc (s_lo - R) (z_hi + R) := ⟨by linarith [ht.1, hu_lo], by linarith [ht.2, hu_hi]⟩
      have hp := hphi t hmem
      rw [le_div_iff₀ hphi_pos]
      have htr : tauR R (t - u') ≤ 1 := tauR_le_one hR_pos _
      have hmul : tauR R (t - u') * phi_b ≤ 1 - Real.cos (freqX0 * t) := by nlinarith [tauR_nonneg R (t - u')]
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (P.H1_nn t)
    refine le_trans h1 ?_
    rw [integral_div]
    refine div_le_div_of_nonneg_right (le_trans (setIntegral_mono_set hH1_phi
      (ae_of_all _ fun t => mul_nonneg (P.H1_nn t) (by linarith [Real.cos_le_one (freqX0 * t)])) (subset_ae_le hsub_half))
      (integral_H1_pos_half_le P)) hphi_pos.le
  linarith

theorem parabolic_smooth_T1 (P : DoubledDensity) {r R a0 V1 s_lo z_hi phi_b dw : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hRL : R < periodL0 / 2)
    (ha0_pos : 0 < a0) (ha0 : a0 = T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hV1 : V1 = ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2)
    (hR_eq : R ^ 2 = r ^ 2 * (1 + V1 / (a0 * r ^ 2)))
    (hs_lo : R < s_lo) (hphi_pos : 0 < phi_b) (_hdw_nn : 0 ≤ dw)
    (hdw : ∀ t ∈ Set.Icc (s_lo - R) (z_hi + R), doubleWindow t ≤ dw)
    (hphi : ∀ t ∈ Set.Icc (s_lo - R) (z_hi + R), phi_b ≤ 1 - Real.cos (freqX0 * t))
    (hz_hi : z_hi + R ≤ periodL0 / 2)
    {u : ℝ} (hu_lo : s_lo ≤ |u|) (hu_hi : |u| ≤ z_hi) :
    T1 P r u ≤ ((R / r) * (dw * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / phi_b) / a0 := by
  have hstep1 := parabolic_smooth_T1_step1 P hr hR hRL ha0_pos ha0 hcenter hV1 hR_eq u
  have hstep2 := parabolic_smooth_T1_step2 P hr hR hs_lo hphi_pos hdw hphi hz_hi hu_lo hu_hi
  rw [le_div_iff₀ ha0_pos, mul_comm]; linarith

private lemma parabolic_smooth_T2_step1 (P : DoubledDensity) {r Rq q0 V0 μ0 : ℝ}
    (hr : 0 < r) (hRq : r ≤ Rq) (_hRqL : Rq < periodL0 / 2)
    (hq0_pos : 0 < q0) (hq0 : q0 = ∫ v in Set.Icc (-r) r, P.F2 v * (1 - v ^ 2 / r ^ 2))
    (hV0 : V0 = ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2)
    (hRq_eq : Rq ^ 2 = r ^ 2 * (1 + V0 / (q0 * r ^ 2)))
    (hcenter : ∫ v in Set.Icc (-r) r, P.F2 v * (v - μ0) = 0) (u : ℝ) :
    q0 * T2 P r u ≤ ∫ t in period2Dom, P.G2 t * tau2Per Rq (t - (u - μ0)) := by
  have hRq_pos : 0 < Rq := lt_of_lt_of_le hr hRq
  have hsub_r : Set.Icc (-r) r ⊆ period2Dom := fun v hv =>
    ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩
  have hF2_r : IntegrableOn P.F2 (Set.Icc (-r) r) := P.F2_int.mono_set hsub_r
  set u1 := u - μ0
  have hψ_meas : Measurable (fun t => tau2Per Rq (t - u1)) :=
    (tau2Per_meas Rq).comp (measurable_id.sub measurable_const)
  have hψ_per : Function.Periodic (fun t => tau2Per Rq (t - u1)) period2L0 := fun t => by
    dsimp only; rw [show t + period2L0 - u1 = (t - u1) + period2L0 by ring, tau2Per_per]
  rw [P.bilinear_corr2 _ hψ_meas hψ_per ⟨1, fun t => by rw [abs_of_nonneg (tau2Per_nonneg Rq _)]; exact tau2Per_le_one hRq_pos _⟩]
  have htau_ge : ∀ x v : ℝ, tauR Rq (x + μ0 - v) ≤ tau2Per Rq (x + μ0 - v) := fun x v => by
    by_cases h1 : |x + μ0 - v| ≤ Rq
    · have hmem : x + μ0 - v ∈ period2Dom := ⟨by linarith [(abs_le.mp h1).1, periodL0_pos], by linarith [(abs_le.mp h1).2, periodL0_pos]⟩
      rw [tau2Per_eq_on_dom Rq hmem]
    · push Not at h1; rw [tauR_eq_zero_of_abs_ge hRq_pos h1.le]; exact tau2Per_nonneg Rq _
  have hF2_prod : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * (P.F2 p.2 * tau2Per Rq (p.2 - p.1 - u1))) (period2Dom ×ˢ period2Dom) := by
    have hm : Measurable (fun p : ℝ × ℝ => P.F2 p.1 * (P.F2 p.2 * tau2Per Rq (p.2 - p.1 - u1))) :=
      (P.F2_meas.comp measurable_fst).mul ((P.F2_meas.comp measurable_snd).mul
        ((tau2Per_meas Rq).comp ((measurable_snd.sub measurable_fst).sub measurable_const)))
    have hprod : IntegrableOn (fun p : ℝ × ℝ => P.F2 p.1 * P.F2 p.2) (period2Dom ×ˢ period2Dom) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact P.F2_int.mul_prod P.F2_int
    exact hprod.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.F2_nn p.1), abs_of_nonneg (P.F2_nn p.2),
        abs_of_nonneg (tau2Per_nonneg Rq _)]
      nlinarith [mul_nonneg (P.F2_nn p.1) (P.F2_nn p.2), tau2Per_le_one hRq_pos (p.2 - p.1 - u1)])
  have hswap : ∫ v in period2Dom, P.F2 v * (∫ w in period2Dom, P.F2 w * tau2Per Rq (w - v - u1)) =
      ∫ w in period2Dom, P.F2 w * (∫ v in period2Dom, P.F2 v * tau2Per Rq (w - v - u1)) := by
    have h1 : ∫ v in period2Dom, P.F2 v * (∫ w in period2Dom, P.F2 w * tau2Per Rq (w - v - u1)) =
        ∫ v in period2Dom, ∫ w in period2Dom, P.F2 v * (P.F2 w * tau2Per Rq (w - v - u1)) := by
      congr 1; ext v; rw [integral_const_mul]
    have h2 : ∫ w in period2Dom, P.F2 w * (∫ v in period2Dom, P.F2 v * tau2Per Rq (w - v - u1)) =
        ∫ w in period2Dom, ∫ v in period2Dom, P.F2 v * (P.F2 w * tau2Per Rq (w - v - u1)) := by
      congr 1; ext w; rw [← integral_const_mul]; congr 1; ext v; ring
    rw [h1, h2]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF2_prod
    exact integral_integral_swap hF2_prod
  rw [hswap]; unfold T2; rw [← integral_const_mul]
  have hI_int : IntegrableOn (fun w => P.F2 w * ∫ v in period2Dom, P.F2 v * tau2Per Rq (w - v - u1)) period2Dom := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF2_prod
    unfold IntegrableOn
    refine hF2_prod.integral_prod_right.congr (ae_of_all _ fun w => ?_)
    dsimp only; rw [← integral_const_mul]
    refine setIntegral_congr_fun period2Dom_meas fun v _ => by ring
  have hT2_int : IntegrableOn (fun w => q0 * (P.F2 w * tau2Per r (w - u))) period2Dom :=
    (P.F2_int.const_mul q0).mono'
      (measurable_const.mul (P.F2_meas.mul ((tau2Per_meas r).comp (measurable_id.sub measurable_const)))).aestronglyMeasurable <|
      ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq0_pos.le, abs_of_nonneg (P.F2_nn w),
          abs_of_nonneg (tau2Per_nonneg r _)]
        nlinarith [mul_nonneg hq0_pos.le (P.F2_nn w), tau2Per_le_one hr (w - u)]
  refine setIntegral_mono_on hT2_int hI_int period2Dom_meas fun w _ => ?_
  rw [show q0 * (P.F2 w * tau2Per r (w - u)) = P.F2 w * (q0 * tau2Per r (w - u)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (P.F2_nn w)
  set x := wrap2 (w - u)
  by_cases hx : |x| ≤ r
  · have hpt := parabolic_smooth_pointwise hr hRq hq0_pos P.F2_nn hF2_r hcenter hq0 hV0 hRq_eq hx
    refine le_trans hpt ?_
    have hi_v : IntegrableOn (fun v => P.F2 v * tau2Per Rq (w - v - u1)) period2Dom :=
      P.F2_int.mono' (P.F2_meas.mul ((tau2Per_meas Rq).comp ((measurable_const.sub measurable_id).sub measurable_const))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tau2Per_nonneg Rq _)]
          nlinarith [P.F2_nn v, tau2Per_le_one hRq_pos (w - v - u1)]
    have hi_R : IntegrableOn (fun v => P.F2 v * tauR Rq (x + μ0 - v)) (Set.Icc (-r) r) :=
      hF2_r.mono' (P.F2_meas.mul ((tauR_meas Rq).comp (measurable_const.sub measurable_id))).aestronglyMeasurable <|
        ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (tauR_nonneg Rq _)]
          nlinarith [P.F2_nn v, tauR_le_one hRq_pos (x + μ0 - v)]
    refine le_trans (setIntegral_mono_on hi_R (hi_v.mono_set hsub_r) measurableSet_Icc fun v _ => ?_)
      (setIntegral_mono_set hi_v (ae_of_all _ fun v => mul_nonneg (P.F2_nn v) (tau2Per_nonneg Rq _)) (subset_ae_le hsub_r))
    have hper_eq : tau2Per Rq (w - v - u1) = tau2Per Rq (x + μ0 - v) := by
      let k : ℤ := Int.ceil (((w - u) - periodL0) / period2L0)
      have hsub : w - v - u1 = (x + μ0 - v) + (k : ℝ) * period2L0 := by
        have hx_eq : x = (w - u) - (k : ℝ) * period2L0 := rfl
        dsimp only [u1]; linarith
      rw [hsub]
      have hp := (tau2Per_per Rq).zsmul k (x + μ0 - v)
      simp only [zsmul_eq_mul] at hp; exact hp
    rw [hper_eq]; exact mul_le_mul_of_nonneg_left (htau_ge x v) (P.F2_nn v)
  · push Not at hx
    unfold tau2Per; rw [tauR_eq_zero_of_abs_ge hr hx.le, mul_zero]
    exact integral_nonneg fun v => mul_nonneg (P.F2_nn v) (tau2Per_nonneg Rq _)

private lemma parabolic_smooth_T2_step2 (P : DoubledDensity) {r Rq z0 phi_lift u1 : ℝ}
    (hr : 0 < r) (hRq : r ≤ Rq) (hz0 : r + Rq < z0) (hphi_pos : 0 < phi_lift)
    (hphi : ∀ t ∈ Set.Icc (z0 - r - Rq) (periodL0 - (z0 - r - Rq)), phi_lift ≤ 1 - Real.cos (freqX0 * t))
    (hu1_lo : z0 - r ≤ |u1|) (hu1_hi : |u1| ≤ periodL0 - (z0 - r)) :
    ∫ t in period2Dom, P.G2 t * tau2Per Rq (t - u1) ≤
      (Rq / r) * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_lift := by
  have hRq_pos : 0 < Rq := lt_of_lt_of_le hr hRq
  have hG_even : ∫ t in period2Dom, P.G2 t * tau2Per Rq (t - u1) =
      ∫ t in period2Dom, P.G2 t * tau2Per Rq (t - |u1|) := by
    by_cases hu_nn : 0 ≤ u1
    · rw [abs_of_nonneg hu_nn]
    · push Not at hu_nn; rw [abs_of_neg hu_nn]
      unfold period2Dom
      rw [← intervalIntegral.integral_of_le (by linarith [periodL0_pos] : -periodL0 ≤ periodL0),
        ← intervalIntegral.integral_of_le (by linarith [periodL0_pos] : -periodL0 ≤ periodL0)]
      have hcn := intervalIntegral.integral_comp_neg (a := -periodL0) (b := periodL0)
        (f := fun t => P.G2 t * tau2Per Rq (t - u1))
      simp only [neg_neg] at hcn
      rw [← hcn]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, ∀ k : ℤ, -t - u1 ≠ periodL0 + (k : ℝ) * period2L0 := by
        rw [ae_all_iff]; intro k
        have : {t : ℝ | -t - u1 = periodL0 + (k : ℝ) * period2L0} = {-(u1 + periodL0 + (k : ℝ) * period2L0)} := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor <;> intro h <;> linarith
        rw [ae_iff]; simp only [not_not]; rw [this]; exact measure_singleton _
      filter_upwards [hne] with t ht _
      rw [P.G2_even t]
      have hwe : wrap2 (-t - u1) = -wrap2 (t + u1) := by
        have hw := wrap2_mem (t + u1)
        have hne_end : wrap2 (t + u1) ≠ periodL0 := by
          intro heq
          let k : ℤ := Int.ceil (((t + u1) - periodL0) / period2L0)
          have h1 : t + u1 = periodL0 + (k : ℝ) * period2L0 := by
            have : wrap2 (t + u1) = (t + u1) - (k : ℝ) * period2L0 := rfl; linarith
          exact ht (-k - 1) (by unfold period2L0 at h1 ⊢; push_cast; linarith)
        have hlt : wrap2 (t + u1) < periodL0 := lt_of_le_of_ne hw.2 hne_end
        have hmem_neg : -wrap2 (t + u1) ∈ period2Dom := ⟨by linarith, by linarith [hw.1]⟩
        let k : ℤ := Int.ceil (((t + u1) - periodL0) / period2L0)
        have hsub_eq : -t - u1 = -wrap2 (t + u1) + ((-k : ℤ) : ℝ) * period2L0 := by
          have : wrap2 (t + u1) = (t + u1) - (k : ℝ) * period2L0 := rfl; push_cast; linarith
        rw [hsub_eq, wrap2_add_int, wrap2_eq_self hmem_neg]
      unfold tau2Per; rw [sub_neg_eq_add, hwe, tauR_even]
  rw [hG_even]
  set u' := |u1|
  have hu'_sub : Set.Icc (u' - Rq) (u' + Rq) ⊆ Set.Ioc (0 : ℝ) periodL0 := fun t ht =>
    ⟨by linarith [ht.1, hu1_lo], by linarith [ht.2, hu1_hi]⟩
  have hsub_dom : Set.Icc (u' - Rq) (u' + Rq) ⊆ period2Dom := fun t ht =>
    ⟨by linarith [(hu'_sub ht).1, periodL0_pos], (hu'_sub ht).2⟩
  have hsub_oc : Set.Ioc (u' - Rq) (u' + Rq) ⊆ period2Dom := fun t ht => hsub_dom ⟨le_of_lt ht.1, ht.2⟩
  have hG_int : IntegrableOn (fun t => P.G2 t * tau2Per Rq (t - u')) period2Dom :=
    P.G2_int.mono' (P.G2_meas.mul ((tau2Per_meas Rq).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.G2_nn t), abs_of_nonneg (tau2Per_nonneg Rq _)]
        nlinarith [P.G2_nn t, tau2Per_le_one hRq_pos (t - u')]
  have hzero_out : ∫ t in period2Dom \ Set.Ioc (u' - Rq) (u' + Rq), P.G2 t * tau2Per Rq (t - u') = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ⟨ht, hnot⟩ => ?_
    have hab : Rq ≤ |wrap2 (t - u')| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      by_cases hdom : -periodL0 < t - u'
      · have hmem : t - u' ∈ period2Dom := ⟨hdom, by linarith [ht.2, hu1_lo]⟩
        rw [wrap2_eq_self hmem]
        rcases hnot with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      · push Not at hdom
        have hmem : t - u' + period2L0 ∈ period2Dom := by
          unfold period2L0; exact ⟨by linarith [ht.1, hu1_hi], by linarith⟩
        have hp := wrap2_periodic (t - u')
        rw [← hp, wrap2_eq_self hmem, abs_of_pos (by unfold period2L0; linarith [ht.1, hu1_hi])]
        unfold period2L0; linarith [ht.1, hu1_hi]
    unfold tau2Per; rw [tauR_eq_zero_of_abs_ge hRq_pos hab, mul_zero]
  conv_lhs => rw [← Set.union_sdiff_cancel hsub_oc]
  rw [setIntegral_union disjoint_sdiff_self_right (period2Dom_meas.diff measurableSet_Ioc)
    (hG_int.mono_set hsub_oc) (hG_int.mono_set Set.sdiff_subset), hzero_out, add_zero]
  have hae_sub : ∀ᵐ t ∂(volume.restrict (Set.Ioc (u' - Rq) (u' + Rq))),
      P.G2 t * tau2Per Rq (t - u') = targetM * win2 t * tauR Rq (t - u') + P.H2 t * tauR Rq (t - u') := by
    have hae_g := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub_oc P.H2_ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_g] with t ht hg
    have hmem : t - u' ∈ period2Dom := ⟨by linarith [ht.1, periodL0_pos], by linarith [ht.2, periodL0_pos]⟩
    rw [hg, tau2Per_eq_on_dom Rq hmem]; ring
  have hW_int : IntegrableOn (fun t => targetM * win2 t * tauR Rq (t - u')) (Set.Ioc (u' - Rq) (u' + Rq)) :=
    (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      ((measurable_const.mul win2_meas).mul ((tauR_meas Rq).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (tauR_nonneg Rq _)]
        have hm : |targetM| ≤ 1 := by unfold targetM; norm_num
        have hw : |win2 t| ≤ 1 := by unfold win2; split_ifs <;> norm_num
        have h1 : |targetM| * |win2 t| ≤ 1 := by nlinarith [abs_nonneg targetM, abs_nonneg (win2 t)]
        nlinarith [tauR_nonneg Rq (t - u'), tauR_le_one hRq_pos (t - u')]
  have hH_int : IntegrableOn (fun t => P.H2 t * tauR Rq (t - u')) (Set.Ioc (u' - Rq) (u' + Rq)) :=
    (P.H2_int.mono_set hsub_oc).mono'
      (P.H2_meas.mul ((tauR_meas Rq).comp (measurable_id.sub measurable_const))).aestronglyMeasurable <|
      ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg (tauR_nonneg Rq _)]
        nlinarith [P.H2_nn t, tauR_le_one hRq_pos (t - u')]
  rw [integral_congr_ae hae_sub, integral_add hW_int hH_int]
  have hW_le : ∫ t in Set.Ioc (u' - Rq) (u' + Rq), targetM * win2 t * tauR Rq (t - u') ≤
      (Rq / r) * ((4 / 3 : ℝ) * targetM * r) := by
    have h1 : ∫ t in Set.Ioc (u' - Rq) (u' + Rq), targetM * win2 t * tauR Rq (t - u') ≤
        ∫ t in Set.Ioc (u' - Rq) (u' + Rq), targetM * tauR Rq (t - u') := by
      refine setIntegral_mono_on hW_int
        ((integrableOn_const (C := |targetM|) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
          (measurable_const.mul ((tauR_meas Rq).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
          (ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tauR_nonneg Rq _)]
            nlinarith [abs_nonneg targetM, tauR_le_one hRq_pos (t - u')]))
        measurableSet_Ioc fun t _ => ?_
      have hwt : win2 t ≤ 1 := by unfold win2; split_ifs <;> norm_num
      have h1 : targetM * win2 t ≤ targetM := mul_le_of_le_one_right targetM_pos.le hwt
      exact mul_le_mul_of_nonneg_right h1 (tauR_nonneg Rq _)
    refine le_trans h1 ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : u' - Rq ≤ u' + Rq),
      intervalIntegral.integral_comp_sub_right (f := tauR Rq) u',
      show u' - Rq - u' = -Rq by ring, show u' + Rq - u' = Rq by ring,
      intervalIntegral.integral_of_le (by linarith : -Rq ≤ Rq), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      integral_tauR_Icc hRq_pos]
    have : targetM * ((4 / 3 : ℝ) * Rq) = (Rq / r) * ((4 / 3 : ℝ) * targetM * r) := by
      field_simp [hr.ne']
    linarith
  have hH_le : ∫ t in Set.Ioc (u' - Rq) (u' + Rq), P.H2 t * tauR Rq (t - u') ≤ (deltaHi / 2) / phi_lift := by
    have hcos_m : Measurable (fun t => 1 - Real.cos (freqX0 * t)) :=
      measurable_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    have hH2_phi : IntegrableOn (fun t => P.H2 t * (1 - Real.cos (freqX0 * t))) (Set.Ioc 0 periodL0) :=
      ((P.H2_int.mono_set (fun t (ht : t ∈ Set.Ioc 0 periodL0) => ⟨by linarith [ht.1, periodL0_pos], ht.2⟩)).const_mul 2).mono'
        (P.H2_meas.mul hcos_m).aestronglyMeasurable <| ae_of_all _ fun t => by
          have h1 : 0 ≤ 1 - Real.cos (freqX0 * t) := by linarith [Real.cos_le_one (freqX0 * t)]
          have h2 : 1 - Real.cos (freqX0 * t) ≤ 2 := by linarith [Real.neg_one_le_cos (freqX0 * t)]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.H2_nn t), abs_of_nonneg h1]; nlinarith [P.H2_nn t]
    have hsub_half : Set.Ioc (u' - Rq) (u' + Rq) ⊆ Set.Ioc 0 periodL0 := fun t ht => hu'_sub ⟨le_of_lt ht.1, ht.2⟩
    have h1 : ∫ t in Set.Ioc (u' - Rq) (u' + Rq), P.H2 t * tauR Rq (t - u') ≤
        ∫ t in Set.Ioc (u' - Rq) (u' + Rq), P.H2 t * (1 - Real.cos (freqX0 * t)) / phi_lift := by
      refine setIntegral_mono_on hH_int ((hH2_phi.mono_set hsub_half).div_const phi_lift) measurableSet_Ioc fun t ht => ?_
      have hmem : t ∈ Set.Icc (z0 - r - Rq) (periodL0 - (z0 - r - Rq)) := ⟨by linarith [ht.1, hu1_lo], by linarith [ht.2, hu1_hi]⟩
      have hp := hphi t hmem
      rw [le_div_iff₀ hphi_pos]
      have htr : tauR Rq (t - u') ≤ 1 := tauR_le_one hRq_pos _
      have hmul : tauR Rq (t - u') * phi_lift ≤ 1 - Real.cos (freqX0 * t) := by nlinarith [tauR_nonneg Rq (t - u')]
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (P.H2_nn t)
    refine le_trans h1 ?_
    rw [integral_div]
    refine div_le_div_of_nonneg_right (le_trans (setIntegral_mono_set hH2_phi
      (ae_of_all _ fun t => mul_nonneg (P.H2_nn t) (by linarith [Real.cos_le_one (freqX0 * t)])) (subset_ae_le hsub_half))
      (integral_H2_pos_half_le P)) hphi_pos.le
  linarith

theorem parabolic_smooth_T2 (P : DoubledDensity) {r Rq q0 V0 z0 phi_lift : ℝ}
    (hr : 0 < r) (hRq : r ≤ Rq) (hRqL : Rq < periodL0 / 2)
    (hq0_pos : 0 < q0) (hq0 : q0 = ∫ v in Set.Icc (-r) r, P.F2 v * (1 - v ^ 2 / r ^ 2))
    (hV0 : V0 = ∫ v in Set.Icc (-r) r, P.F2 v * v ^ 2)
    (hRq_eq : Rq ^ 2 = r ^ 2 * (1 + V0 / (q0 * r ^ 2)))
    (hz0 : r + Rq < z0) (hphi_pos : 0 < phi_lift)
    (hphi : ∀ t ∈ Set.Icc (z0 - r - Rq) (periodL0 - (z0 - r - Rq)), phi_lift ≤ 1 - Real.cos (freqX0 * t))
    {u : ℝ} (hu_lo : z0 ≤ |u|) (hu_hi : |u| ≤ periodL0 - z0) :
    T2 P r u ≤ ((Rq / r) * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / phi_lift) / q0 := by
  have hsub_r : Set.Icc (-r) r ⊆ period2Dom := fun v hv =>
    ⟨by linarith [hv.1, periodL0_pos], by linarith [hv.2, periodL0_pos]⟩
  have hF2_r : IntegrableOn P.F2 (Set.Icc (-r) r) := P.F2_int.mono_set hsub_r
  have hq_mass_pos : 0 < ∫ v in Set.Icc (-r) r, P.F2 v := by
    have hV0_nn : 0 ≤ V0 := by rw [hV0]; exact integral_nonneg fun v => mul_nonneg (P.F2_nn v) (sq_nonneg v)
    have hFv2_int : IntegrableOn (fun v => P.F2 v * v ^ 2) (Set.Icc (-r) r) :=
      (hF2_r.const_mul (r ^ 2)).mono' (P.F2_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable <|
        (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v), abs_of_nonneg (sq_nonneg v)]
          have : v ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg v]) (abs_le.mpr hv)
          nlinarith [P.F2_nn v])
    have heq : ∫ v in Set.Icc (-r) r, P.F2 v = q0 + V0 / r ^ 2 := by
      rw [hq0, hV0, ← integral_div, ← integral_add]
      · refine setIntegral_congr_fun measurableSet_Icc fun v _ => by ring
      · rw [show (fun v => P.F2 v * (1 - v ^ 2 / r ^ 2)) = (fun v => P.F2 v - (P.F2 v * v ^ 2) / r ^ 2) by ext v; ring]
        exact hF2_r.sub (hFv2_int.div_const _)
      · exact hFv2_int.div_const _
    have : 0 ≤ V0 / r ^ 2 := by positivity
    linarith
  set μ0 := (∫ v in Set.Icc (-r) r, P.F2 v * v) / (∫ v in Set.Icc (-r) r, P.F2 v)
  have hFv_int : IntegrableOn (fun v => P.F2 v * v) (Set.Icc (-r) r) :=
    (hF2_r.const_mul r).mono' (P.F2_meas.mul measurable_id).aestronglyMeasurable <|
      (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v)]
        have : |v| ≤ r := abs_le.mpr hv; nlinarith [P.F2_nn v])
  have hμ0_abs : |μ0| ≤ r := by
    dsimp only [μ0]
    rw [abs_div, abs_of_pos hq_mass_pos, div_le_iff₀ hq_mass_pos]
    have h1 := norm_integral_le_integral_norm (f := fun v => P.F2 v * v) (μ := volume.restrict (Set.Icc (-r) r))
    rw [Real.norm_eq_abs] at h1
    have h2 : ∫ v in Set.Icc (-r) r, ‖P.F2 v * v‖ ≤ ∫ v in Set.Icc (-r) r, r * P.F2 v :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hF2_r.const_mul r) <|
        (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun v hv => by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F2_nn v)]
          have : |v| ≤ r := abs_le.mpr hv; nlinarith [P.F2_nn v])
    rw [integral_const_mul] at h2; linarith
  have hcenter : ∫ v in Set.Icc (-r) r, P.F2 v * (v - μ0) = 0 := by
    rw [show (fun v => P.F2 v * (v - μ0)) = (fun v => P.F2 v * v - μ0 * P.F2 v) by ext v; ring,
      integral_sub hFv_int (hF2_r.const_mul μ0), integral_const_mul]
    dsimp only [μ0]; rw [div_mul_cancel₀ _ hq_mass_pos.ne', sub_self]
  set u1 := u - μ0
  have hu1_lo : z0 - r ≤ |u1| := by
    have htri : |u| ≤ |u1| + |μ0| := by
      have : u = u1 + μ0 := by dsimp only [u1]; ring
      rw [this]; exact abs_add_le u1 μ0
    linarith
  have hu1_hi : |u1| ≤ periodL0 - (z0 - r) := by
    have htri : |u1| ≤ |u| + |μ0| := by
      dsimp only [u1]; rw [sub_eq_add_neg]; exact (abs_add_le u (-μ0)).trans_eq (by rw [abs_neg])
    linarith
  have hstep1 := parabolic_smooth_T2_step1 P hr hRq hRqL hq0_pos hq0 hV0 hRq_eq hcenter u
  have hstep2 := parabolic_smooth_T2_step2 P hr hRq hz0 hphi_pos hphi hu1_lo hu1_hi
  rw [le_div_iff₀ hq0_pos, mul_comm]; linarith

end AutocorrelationC1c
