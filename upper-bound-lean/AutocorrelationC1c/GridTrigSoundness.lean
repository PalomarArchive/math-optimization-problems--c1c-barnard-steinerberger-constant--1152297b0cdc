module

public import AutocorrelationC1c.TaylorTrig


@[expose] public section

namespace AutocorrelationC1c

def trigStepValid (tbl : Nat → Int × Int) (p1 : Int × Int) (N k : Nat) : Bool :=
  if k < N then
    let pm := tbl k
    let pn := tbl (k + 1)
    decide (|pm.1| ≤ trigScale ∧ |pm.2| ≤ trigScale ∧
            |pn.1| ≤ trigScale ∧ |pn.2| ≤ trigScale ∧
            |pn.1 * trigScale - (pm.1 * p1.1 - pm.2 * p1.2)| ≤ 2 * trigScale ∧
            |pn.2 * trigScale - (pm.2 * p1.1 + pm.1 * p1.2)| ≤ 2 * trigScale)
  else true

def verifyPow2 (P : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => P lo
  | d + 1, lo => verifyPow2 P d lo && verifyPow2 P d (lo + 2 ^ d)

theorem verifyPow2_sound (P : Nat → Bool) :
    ∀ d lo, verifyPow2 P d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → P k = true := by
  intro d; induction d with
  | zero =>
    intro lo h k hlo hhi
    have : k = lo := by omega
    subst this; simpa [verifyPow2] using h
  | succ d ih =>
    intro lo h k hlo hhi
    simp only [verifyPow2, Bool.and_eq_true] at h
    by_cases hk : k < lo + 2 ^ d
    · exact ih lo h.1 k hlo hk
    · have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih (lo + 2 ^ d) h.2 k (by omega) (by omega)

def checkTrigTable (tbl : Nat → Int × Int) (N depth : Nat) : Bool :=
  decide (tbl 0 = (trigScale, 0)) && verifyPow2 (trigStepValid tbl (tbl 1) N) depth 0

theorem checkTrigTable_sound (tbl : Nat → Int × Int) (N depth : Nat) (hN : 1 ≤ N) (hpow : N ≤ 2 ^ depth)
    (h : checkTrigTable tbl N depth = true) :
    tbl 0 = (trigScale, 0) ∧
    (∀ k ≤ N, |(tbl k).1| ≤ trigScale ∧ |(tbl k).2| ≤ trigScale) ∧
    (∀ k < N,
      |(tbl (k + 1)).1 * trigScale - ((tbl k).1 * (tbl 1).1 - (tbl k).2 * (tbl 1).2)| ≤ 2 * trigScale ∧
      |(tbl (k + 1)).2 * trigScale - ((tbl k).2 * (tbl 1).1 + (tbl k).1 * (tbl 1).2)| ≤ 2 * trigScale) := by
  simp only [checkTrigTable, Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := verifyPow2_sound (trigStepValid tbl (tbl 1) N) depth 0 h.2
  have hstep : ∀ k < N,
      |(tbl k).1| ≤ trigScale ∧ |(tbl k).2| ≤ trigScale ∧
      |(tbl (k + 1)).1| ≤ trigScale ∧ |(tbl (k + 1)).2| ≤ trigScale ∧
      |(tbl (k + 1)).1 * trigScale - ((tbl k).1 * (tbl 1).1 - (tbl k).2 * (tbl 1).2)| ≤ 2 * trigScale ∧
      |(tbl (k + 1)).2 * trigScale - ((tbl k).2 * (tbl 1).1 + (tbl k).1 * (tbl 1).2)| ≤ 2 * trigScale := by
    intro k hk
    have hk' := hall k (Nat.zero_le k) (by omega)
    simp only [trigStepValid, hk, ↓reduceIte] at hk'
    exact of_decide_eq_true hk'
  refine ⟨h.1, ?_, fun k hk => ⟨(hstep k hk).2.2.2.2.1, (hstep k hk).2.2.2.2.2⟩⟩
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have hprev := hstep (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hprev
    exact ⟨hprev.2.2.1, hprev.2.2.2.1⟩
  · exact ⟨(hstep k hlt).1, (hstep k hlt).2.1⟩

private theorem check_gridCosSin : checkTrigTable gridCosSin trigK 9 = true := by decide
private theorem check_anchorCosSin : checkTrigTable anchorCosSin degN 5 = true := by decide
private theorem check_doubleAnchorCosSin : checkTrigTable doubleAnchorCosSin degN 5 = true := by decide

private theorem cos_antitone_quad1 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    Real.cos b ≤ Real.cos a :=
  Real.strictAntiOn_cos.antitoneOn
    ⟨ha, le_trans (le_trans hab hb) (by linarith [Real.pi_pos])⟩
    ⟨le_trans ha hab, le_trans hb (by linarith [Real.pi_pos])⟩ hab

private theorem sin_monotone_quad1 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    Real.sin a ≤ Real.sin b :=
  Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], le_trans hab hb⟩
    ⟨by linarith [Real.pi_pos], hb⟩ hab

theorem gridStep_bracket :
    (40906154343 : ℝ) / 10000000000000 < gridStep ∧
    gridStep < (40906154344 : ℝ) / 10000000000000 := by
  unfold gridStep; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem gridCosSin_step1_err :
    |(((gridCosSin 1).1 : ℝ) / (trigScale : ℝ)) - Real.cos gridStep| ≤ 2 / (trigScale : ℝ) ∧
    |(((gridCosSin 1).2 : ℝ) / (trigScale : ℝ)) - Real.sin gridStep| ≤ 2 / (trigScale : ℝ) := by
  have hd := gridStep_bracket
  have hpi := Real.pi_gt_d20
  let uLo : ℝ := (40906154343 : ℝ) / 10000000000000
  let uHi : ℝ := (40906154344 : ℝ) / 10000000000000
  have hcos_lb := cos_antitone_quad1 (by linarith : 0 ≤ gridStep) (le_of_lt hd.2) (by linarith : uHi ≤ Real.pi / 2)
  have hcos_ub := cos_antitone_quad1 (by positivity : 0 ≤ uLo) (le_of_lt hd.1) (by linarith : gridStep ≤ Real.pi / 2)
  have hsin_lb := sin_monotone_quad1 (by positivity : 0 ≤ uLo) (le_of_lt hd.1) (by linarith : gridStep ≤ Real.pi / 2)
  have hsin_ub := sin_monotone_quad1 (by linarith : 0 ≤ gridStep) (le_of_lt hd.2) (by linarith : uHi ≤ Real.pi / 2)
  have hc1 := (alternating_trig_taylor 1).2.2.1 uHi (by positivity)
  have hc2 := (alternating_trig_taylor 2).1 uLo (by positivity)
  have hs1 := (alternating_trig_taylor 1).2.2.2 uLo (by positivity)
  have hs2 := (alternating_trig_taylor 2).2.1 uHi (by positivity)
  simp only [cosTaylorPoly, sinTaylorPoly, Nat.factorial] at hc1 hc2 hs1 hs2
  have hv : gridCosSin 1 = (999991633444, 4090604026) := by decide
  rw [hv]; dsimp only [trigScale, uLo, uHi] at hc1 hc2 hs1 hs2 ⊢
  norm_num at hc1 hc2 hs1 hs2
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem gridCosSin_accurate (k : Nat) (hk : k ≤ trigK) :
    |(((gridCosSin k).1 : ℝ) / (trigScale : ℝ)) - Real.cos ((k : ℝ) * gridStep)| ≤ 4 / 1000000000 ∧
    |(((gridCosSin k).2 : ℝ) / (trigScale : ℝ)) - Real.sin ((k : ℝ) * gridStep)| ≤ 4 / 1000000000 := by
  have hs := checkTrigTable_sound gridCosSin trigK 9 (by decide) (by decide) check_gridCosSin
  have hb := gridCosSin_step1_err
  have hc := coord_err_of_euclid2 (rotation_table_error_bound gridCosSin gridStep trigK
    hs.1 hb.1 hb.2 hs.2.1 hs.2.2 k hk)
  have hkR : (k : ℝ) ≤ 384 := by exact_mod_cast hk
  have herr : 9 * (k : ℝ) / (trigScale : ℝ) ≤ 4 / 1000000000 := by dsimp only [trigScale]; linarith
  exact ⟨le_trans hc.1 herr, le_trans hc.2 herr⟩

theorem freqX0_trig_bracket :
    (-217233628123 : ℝ) / 1000000000000 ≤ Real.cos freqX0 ∧
    Real.cos freqX0 ≤ (-217233628122 : ℝ) / 1000000000000 ∧
    (-976119639601 : ℝ) / 1000000000000 ≤ Real.sin freqX0 ∧
    Real.sin freqX0 ≤ (-976119639599 : ℝ) / 1000000000000 := by
  let u : ℝ := 3 * Real.pi / 2 - freqX0
  let uLo : ℝ := (21897952238468 : ℝ) / 100000000000000
  let uHi : ℝ := (21897952238470 : ℝ) / 100000000000000
  have hpi_lo := Real.pi_gt_d20; have hpi_hi := Real.pi_lt_d20
  have hu_lo : uLo < u := by dsimp only [u, uLo, freqX0]; linarith
  have hu_hi : u < uHi := by dsimp only [u, uHi, freqX0]; linarith
  have hcos_eq : Real.cos freqX0 = -Real.sin u := by
    rw [show freqX0 = (Real.pi / 2 - u) + Real.pi by dsimp only [u]; ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin freqX0 = -Real.cos u := by
    rw [show freqX0 = (Real.pi / 2 - u) + Real.pi by dsimp only [u]; ring,
      Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hcu_lb := cos_antitone_quad1 (by dsimp only [uLo] at hu_lo; linarith) (le_of_lt hu_hi) (by dsimp only [uHi]; linarith)
  have hcu_ub := cos_antitone_quad1 (by positivity : 0 ≤ uLo) (le_of_lt hu_lo) (by dsimp only [uHi] at hu_hi; linarith)
  have hsu_lb := sin_monotone_quad1 (by positivity : 0 ≤ uLo) (le_of_lt hu_lo) (by dsimp only [uHi] at hu_hi; linarith)
  have hsu_ub := sin_monotone_quad1 (by dsimp only [uLo] at hu_lo; linarith) (le_of_lt hu_hi) (by dsimp only [uHi]; linarith)
  have hc1 := (alternating_trig_taylor 2).2.2.1 uHi (by positivity)
  have hc2 := (alternating_trig_taylor 3).1 uLo (by positivity)
  have hs1 := (alternating_trig_taylor 2).2.2.2 uLo (by positivity)
  have hs2 := (alternating_trig_taylor 3).2.1 uHi (by positivity)
  simp only [cosTaylorPoly, sinTaylorPoly, Nat.factorial] at hc1 hc2 hs1 hs2
  dsimp only [uLo, uHi] at hcu_lb hcu_ub hsu_lb hsu_ub hc1 hc2 hs1 hs2
  norm_num at hc1 hc2 hs1 hs2
  rw [hcos_eq, hsin_eq]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem anchorCosSin_accurate (n : Nat) (hn : n ≤ degN) :
    |(((anchorCosSin n).1 : ℝ) / (trigScale : ℝ)) - Real.cos ((n : ℝ) * freqX0)| ≤ 1 / 1000000000 ∧
    |(((anchorCosSin n).2 : ℝ) / (trigScale : ℝ)) - Real.sin ((n : ℝ) * freqX0)| ≤ 1 / 1000000000 := by
  have hs := checkTrigTable_sound anchorCosSin degN 5 (by decide) (by decide) check_anchorCosSin
  have hx := freqX0_trig_bracket
  have hv : anchorCosSin 1 = (-217233628122, -976119639600) := by decide
  have h1c : |(((anchorCosSin 1).1 : ℝ) / (trigScale : ℝ)) - Real.cos freqX0| ≤ 2 / (trigScale : ℝ) := by
    rw [hv, abs_le]; dsimp only [trigScale]; constructor <;> linarith
  have h1s : |(((anchorCosSin 1).2 : ℝ) / (trigScale : ℝ)) - Real.sin freqX0| ≤ 2 / (trigScale : ℝ) := by
    rw [hv, abs_le]; dsimp only [trigScale]; constructor <;> linarith
  have hc := coord_err_of_euclid2 (rotation_table_error_bound anchorCosSin freqX0 degN
    hs.1 h1c h1s hs.2.1 hs.2.2 n hn)
  have hnR : (n : ℝ) ≤ 24 := by exact_mod_cast hn
  have herr : 9 * (n : ℝ) / (trigScale : ℝ) ≤ 1 / 1000000000 := by dsimp only [trigScale]; linarith
  exact ⟨le_trans hc.1 herr, le_trans hc.2 herr⟩

theorem doubleAnchorCosSin_accurate (n : Nat) (hn : n ≤ degN) :
    |(((doubleAnchorCosSin n).1 : ℝ) / (trigScale : ℝ)) - Real.cos ((n : ℝ) * (2 * freqX0 * paramS))| ≤ 1 / 1000000000 ∧
    |(((doubleAnchorCosSin n).2 : ℝ) / (trigScale : ℝ)) - Real.sin ((n : ℝ) * (2 * freqX0 * paramS))| ≤ 1 / 1000000000 := by
  have hs := checkTrigTable_sound doubleAnchorCosSin degN 5 (by decide) (by decide) check_doubleAnchorCosSin
  have harg : 2 * freqX0 * paramS = (1208727144202 : ℝ) / 10000000000000 := by
    dsimp only [freqX0, paramS]; norm_num
  have hc1 := (alternating_trig_taylor 2).2.2.1 ((1208727144202 : ℝ) / 10000000000000) (by norm_num)
  have hc2 := (alternating_trig_taylor 3).1 ((1208727144202 : ℝ) / 10000000000000) (by norm_num)
  have hs1 := (alternating_trig_taylor 2).2.2.2 ((1208727144202 : ℝ) / 10000000000000) (by norm_num)
  have hs2 := (alternating_trig_taylor 3).2.1 ((1208727144202 : ℝ) / 10000000000000) (by norm_num)
  simp only [cosTaylorPoly, sinTaylorPoly, Nat.factorial] at hc1 hc2 hs1 hs2
  norm_num at hc1 hc2 hs1 hs2
  have hv : doubleAnchorCosSin 1 = (992703783221, 120578600004) := by decide
  have h1c : |(((doubleAnchorCosSin 1).1 : ℝ) / (trigScale : ℝ)) - Real.cos (2 * freqX0 * paramS)| ≤ 2 / (trigScale : ℝ) := by
    rw [hv, harg, abs_le]; dsimp only [trigScale]; norm_num; constructor <;> linarith
  have h1s : |(((doubleAnchorCosSin 1).2 : ℝ) / (trigScale : ℝ)) - Real.sin (2 * freqX0 * paramS)| ≤ 2 / (trigScale : ℝ) := by
    rw [hv, harg, abs_le]; dsimp only [trigScale]; norm_num; constructor <;> linarith
  have hc := coord_err_of_euclid2 (rotation_table_error_bound doubleAnchorCosSin (2 * freqX0 * paramS) degN
    hs.1 h1c h1s hs.2.1 hs.2.2 n hn)
  have hnR : (n : ℝ) ≤ 24 := by exact_mod_cast hn
  have herr : 9 * (n : ℝ) / (trigScale : ℝ) ≤ 1 / 1000000000 := by dsimp only [trigScale]; linarith
  exact ⟨le_trans hc.1 herr, le_trans hc.2 herr⟩

theorem thetaZero_bracket :
    (217233628210 : ℝ) / 1000000000000 < thetaZero ∧
    thetaZero < (217233628212 : ℝ) / 1000000000000 := by
  have hx := freqX0_trig_bracket
  unfold thetaZero freqX0 at *; constructor <;> linarith

theorem periodL0_bracket :
    (13983113192 : ℝ) / 10000000000 < periodL0 ∧
    periodL0 < (13983113193 : ℝ) / 10000000000 := by
  unfold periodL0 freqX0; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem deficitDelta_bracket :
    (823310 : ℝ) / 1000000000000 < deficitDelta ∧
    deficitDelta < (823313 : ℝ) / 1000000000000 := by
  have ht := thetaZero_bracket
  have heq : deficitDelta = (1784657 : ℝ) / 10000000 - (8215343 : ℝ) / 10000000 * thetaZero := by
    unfold deficitDelta targetM; ring
  rw [heq]; constructor <;> linarith

theorem deficitDelta_pos : 0 < deficitDelta := by linarith [deficitDelta_bracket.1]

theorem sqrt_deficitDelta_le : Real.sqrt deficitDelta ≤ (907366 : ℝ) / 1000000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  have hd := deficitDelta_bracket.2; norm_num at hd ⊢; linarith

noncomputable def trapKernel (t : ℝ) : ℝ :=
  if |t| ≤ paramAlpha * paramR then 1
  else if |t| ≤ paramR then (paramR - |t|) / (2 * paramR2)
  else 0

theorem one_sub_trapKernel_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ periodL0 / 2) :
    1 - trapKernel t ≤ ((56645 : ℝ) / 10) * (1 - Real.cos (freqX0 * t)) := by
  unfold trapKernel; rw [abs_of_nonneg ht0]
  have hx0 : 0 < freqX0 := by unfold freqX0; norm_num
  have hxt_pi : freqX0 * t ≤ Real.pi := by
    have hL : freqX0 * (periodL0 / 2) = Real.pi := by unfold periodL0; field_simp [ne_of_gt hx0]
    nlinarith
  split_ifs with h1 h2
  · linarith [Real.cos_le_one (freqX0 * t)]
  · rw [show 1 - (paramR - t) / (2 * paramR2) = (t - paramAlpha * paramR) / (2 * paramR2) by
      unfold paramR2 paramAlpha paramR; field_simp; ring]
    have hc := cos_le_quartic (x := freqX0 * t) (mul_nonneg hx0.le ht0)
    have hxt2 : (freqX0 * t) ^ 2 ≤ (freqX0 * paramR) ^ 2 :=
      sq_le_sq' (by nlinarith) (mul_le_mul_of_nonneg_left h2 hx0.le)
    have hclow : (100950 : ℝ) / 10000 * t ^ 2 ≤ 1 - Real.cos (freqX0 * t) := by
      have hcoef : (100950 : ℝ) / 10000 ≤ freqX0 ^ 2 / 2 - freqX0 ^ 4 * paramR ^ 2 / 24 := by
        unfold freqX0 paramR; norm_num
      have hq : (freqX0 * t) ^ 4 / 24 ≤ (freqX0 ^ 4 * paramR ^ 2 / 24) * t ^ 2 := by
        rw [show (freqX0 * t) ^ 4 = (freqX0 * t) ^ 2 * (freqX0 ^ 2 * t ^ 2) by ring]
        have h1' := mul_le_mul_of_nonneg_right hxt2 (show 0 ≤ freqX0 ^ 2 * t ^ 2 by positivity)
        linarith [show (freqX0 * paramR) ^ 2 * (freqX0 ^ 2 * t ^ 2) = freqX0 ^ 4 * paramR ^ 2 * t ^ 2 by ring]
      nlinarith [sq_nonneg t, show (freqX0 * t) ^ 2 / 2 = (freqX0 ^ 2 / 2) * t ^ 2 by ring]
    have hamgm : 4 * (paramAlpha * paramR) * (t - paramAlpha * paramR) ≤ t ^ 2 := by
      nlinarith [sq_nonneg (t - 2 * (paramAlpha * paramR))]
    have hr2 : 0 < 2 * paramR2 := by unfold paramR2 paramAlpha paramR; norm_num
    have har : 0 < 4 * (paramAlpha * paramR) := by unfold paramAlpha paramR; norm_num
    have hconst : (1 : ℝ) / (2 * paramR2 * (4 * (paramAlpha * paramR))) ≤ ((56645 : ℝ) / 10) * (100950 / 10000) := by
      unfold paramR2 paramAlpha paramR; norm_num
    have hs1 : (t - paramAlpha * paramR) / (2 * paramR2) ≤ t ^ 2 / (2 * paramR2 * (4 * (paramAlpha * paramR))) := by
      rw [div_le_div_iff₀ hr2 (mul_pos hr2 har)]; nlinarith
    calc (t - paramAlpha * paramR) / (2 * paramR2)
        ≤ (1 / (2 * paramR2 * (4 * (paramAlpha * paramR)))) * t ^ 2 := by linarith [show t ^ 2 / (2 * paramR2 * (4 * (paramAlpha * paramR))) = (1 / (2 * paramR2 * (4 * (paramAlpha * paramR)))) * t ^ 2 by ring]
      _ ≤ ((56645 : ℝ) / 10) * ((100950 / 10000) * t ^ 2) := by nlinarith [sq_nonneg t]
      _ ≤ ((56645 : ℝ) / 10) * (1 - Real.cos (freqX0 * t)) := by linarith
  · have hcos_le : Real.cos (freqX0 * t) ≤ Real.cos (freqX0 * paramR) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by unfold freqX0 paramR; norm_num, by unfold freqX0 paramR; linarith [Real.pi_gt_d20]⟩
        ⟨mul_nonneg hx0.le ht0, hxt_pi⟩
        (mul_le_mul_of_nonneg_left (le_of_not_ge h2) hx0.le)
    have hcr := cos_le_quartic (x := freqX0 * paramR) (by unfold freqX0 paramR; norm_num)
    have hnum : (1 : ℝ) ≤ ((56645 : ℝ) / 10) * (1 - (1 - (freqX0 * paramR) ^ 2 / 2 + (freqX0 * paramR) ^ 4 / 24)) := by
      unfold freqX0 paramR; norm_num
    linarith

noncomputable def jTauLower : ℝ := (176231340 : ℝ) / 1000000000
noncomputable def e1Upper : ℝ := (20360000 : ℝ) / 1000000000
noncomputable def t2r1Upper : ℝ := (1383 : ℝ) / 10000000000
noncomputable def t2SUpper : ℝ := (5413 : ℝ) / 1000000000
noncomputable def num2Upper : ℝ := (7619780 : ℝ) / 1000000000
noncomputable def aMaxUpper : ℝ := (44785 : ℝ) / 100000

theorem jTau_lower_bound :
    jTauLower ≤ (1 - 2 * targetM) + 2 * targetM * paramR1 - ((56645 : ℝ) / 10) * deficitDelta := by
  have hd := deficitDelta_bracket.2
  unfold jTauLower targetM paramR1 paramAlpha paramR; norm_num at hd ⊢; linarith

theorem aMax_upper_bound :
    Real.sqrt ((1 - 2 * targetM) + 4 * targetM * paramS) ≤ aMaxUpper := by
  rw [Real.sqrt_le_left (by unfold aMaxUpper; norm_num)]
  unfold targetM paramS aMaxUpper; norm_num

private theorem one_sub_cos_ge_of_quartic {x c : ℝ} (hx : 0 ≤ x)
    (hc : c ≤ 1 - (1 - x ^ 2 / 2 + x ^ 4 / 24)) : c ≤ 1 - Real.cos x := by
  linarith [cos_le_quartic hx]

theorem e1_upper_bounds :
    4 * targetM * paramR1 + (deficitDelta / 2) / (1 - Real.cos (freqX0 * (paramS - 4 * paramR1))) ≤ e1Upper ∧
    8 * targetM * paramR1 + deficitDelta / (1 - Real.cos (freqX0 * (periodL0 - 1 - 4 * paramR1))) ≤ e1Upper := by
  have hd := deficitDelta_bracket.2; have hdp := deficitDelta_pos; have hL := periodL0_bracket
  constructor
  · have hden : (265563 : ℝ) / 10000000000 ≤ 1 - Real.cos (freqX0 * (paramS - 4 * paramR1)) :=
      one_sub_cos_ge_of_quartic (by unfold freqX0 paramS paramR1 paramAlpha paramR; norm_num)
        (by unfold freqX0 paramS paramR1 paramAlpha paramR; norm_num)
    have hdiv : (deficitDelta / 2) / (1 - Real.cos (freqX0 * (paramS - 4 * paramR1))) ≤
        ((823313 : ℝ) / 1000000000000 / 2) / ((265563 : ℝ) / 10000000000) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden
    have hm4 : 4 * targetM * paramR1 = (971718985383 : ℝ) / 200000000000000 := by
      unfold targetM paramR1 paramAlpha paramR; norm_num
    have he1 : e1Upper = (20360000 : ℝ) / 1000000000 := rfl
    rw [hm4, he1]; norm_num at hdiv ⊢; linarith
  · have hcos_neg : Real.cos (freqX0 * (periodL0 - 1 - 4 * paramR1)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt
        (by unfold freqX0 paramR1 paramAlpha paramR at *; nlinarith [Real.pi_gt_d20, Real.pi_lt_d20])
        (by unfold freqX0 paramR1 paramAlpha paramR at *; nlinarith [Real.pi_gt_d20, Real.pi_lt_d20])
    have hdiv := div_le_self hdp.le (by linarith : (1 : ℝ) ≤ 1 - Real.cos (freqX0 * (periodL0 - 1 - 4 * paramR1)))
    unfold targetM paramR1 paramAlpha paramR e1Upper at *; norm_num at hd ⊢; linarith

theorem t2r1_upper_bound :
    (16 : ℝ) / 3 * targetM * paramR1 ^ 3 +
    ((2 * paramR1) ^ 2 / (1 - Real.cos (2 * freqX0 * paramR1))) * deficitDelta ≤ t2r1Upper := by
  have hd := deficitDelta_bracket.2; have hdp := deficitDelta_pos
  have hden : (35307 : ℝ) / 100000000 ≤ 1 - Real.cos (2 * freqX0 * paramR1) :=
    one_sub_cos_ge_of_quartic (by unfold freqX0 paramR1 paramAlpha paramR; norm_num)
      (by unfold freqX0 paramR1 paramAlpha paramR; norm_num)
  have hdiv : (2 * paramR1) ^ 2 / (1 - Real.cos (2 * freqX0 * paramR1)) ≤
      (2 * paramR1) ^ 2 / ((35307 : ℝ) / 100000000) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hprod := mul_le_mul hdiv hd.le hdp.le (by positivity)
  have hnum : (16 : ℝ) / 3 * targetM * paramR1 ^ 3 +
      ((2 * paramR1) ^ 2 / ((35307 : ℝ) / 100000000)) * ((823313 : ℝ) / 1000000000000) ≤ t2r1Upper := by
    unfold targetM paramR1 paramAlpha paramR t2r1Upper; norm_num
  linarith

theorem t2S_upper_bound :
    (16 : ℝ) / 3 * targetM * paramS ^ 3 +
    ((2 * paramS) ^ 2 / (1 - Real.cos (2 * freqX0 * paramS))) * deficitDelta ≤ t2SUpper := by
  have hd := deficitDelta_bracket.2; have hdp := deficitDelta_pos
  have hden : (7296 : ℝ) / 1000000 ≤ 1 - Real.cos (2 * freqX0 * paramS) :=
    one_sub_cos_ge_of_quartic (by unfold freqX0 paramS; norm_num)
      (by unfold freqX0 paramS; norm_num)
  have hdiv : (2 * paramS) ^ 2 / (1 - Real.cos (2 * freqX0 * paramS)) ≤
      (2 * paramS) ^ 2 / ((7296 : ℝ) / 1000000) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hprod := mul_le_mul hdiv hd.le hdp.le (by positivity)
  have hnum : (16 : ℝ) / 3 * targetM * paramS ^ 3 +
      ((2 * paramS) ^ 2 / ((7296 : ℝ) / 1000000)) * ((823313 : ℝ) / 1000000000000) ≤ t2SUpper := by
    unfold targetM paramS t2SUpper; norm_num
  linarith

theorem num2_upper_bounds :
    2 * targetM * (paramR1 + paramRho) +
      (deficitDelta / 2) / (1 - Real.cos (freqX0 * (paramS - 2 * paramR1 - paramRho))) ≤ num2Upper ∧
    4 * targetM * (paramR1 + paramRho) +
      deficitDelta / (1 - Real.cos (freqX0 * (periodL0 - 1 - 2 * (paramR1 + paramRho)))) ≤ num2Upper := by
  have hd := deficitDelta_bracket.2; have hdp := deficitDelta_pos; have hL := periodL0_bracket
  constructor
  · have hden : (3461 : ℝ) / 10000000 ≤ 1 - Real.cos (freqX0 * (paramS - 2 * paramR1 - paramRho)) :=
      one_sub_cos_ge_of_quartic (by unfold freqX0 paramS paramR1 paramAlpha paramR paramRho; norm_num)
        (by unfold freqX0 paramS paramR1 paramAlpha paramR paramRho; norm_num)
    have hdiv : (deficitDelta / 2) / (1 - Real.cos (freqX0 * (paramS - 2 * paramR1 - paramRho))) ≤
        ((823313 : ℝ) / 1000000000000 / 2) / ((3461 : ℝ) / 10000000) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden
    have hm : 2 * targetM * (paramR1 + paramRho) ≤ (7619780 : ℝ) / 1000000000 -
        ((823313 : ℝ) / 1000000000000 / 2) / ((3461 : ℝ) / 10000000) := by
      unfold targetM paramR1 paramAlpha paramR paramRho; norm_num
    have hn2 : num2Upper = (7619780 : ℝ) / 1000000000 := rfl
    rw [hn2]; linarith
  · have hcos_neg : Real.cos (freqX0 * (periodL0 - 1 - 2 * (paramR1 + paramRho))) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt
        (by unfold freqX0 paramR1 paramAlpha paramR paramRho at *; nlinarith [Real.pi_gt_d20, Real.pi_lt_d20])
        (by unfold freqX0 paramR1 paramAlpha paramR paramRho at *; nlinarith [Real.pi_gt_d20, Real.pi_lt_d20])
    have hdiv := div_le_self hdp.le (by linarith : (1 : ℝ) ≤ 1 - Real.cos (freqX0 * (periodL0 - 1 - 2 * (paramR1 + paramRho))))
    unfold targetM paramR1 paramAlpha paramR paramRho num2Upper at *; norm_num at hd ⊢; linarith

end AutocorrelationC1c
