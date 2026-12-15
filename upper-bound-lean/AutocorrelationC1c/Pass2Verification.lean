module

public import AutocorrelationC1c.GridTrigSoundness
public import AutocorrelationC1c.Pass2Table


@[expose] public section

namespace AutocorrelationC1c

def fpScale : Int := 1000000000
def subDen : Int := 12800000
def jTauInt : Int := 176231340
def e1Int : Int := 20360000
def b0Int : Int := jTauInt + e1Int
def t2r1Int10 : Int := 1383
def num2Int : Int := 7619780
def rhoIntNum : Int := 21
def rhoIntDen : Int := 12500

def subRightNum (k : Nat) : Int := 2252800 + 22769 * ((k : Int) + 1)

def verifyStep (ah cur m2 nxt : Int) : Bool :=
  if cur * subDen > ah * fpScale then
    decide (nxt = cur)
  else
    let rhsDen := 2 * cur * cur * rhoIntNum * rhoIntNum * 10
    let aRhoScaled := rhsDen - t2r1Int10 * fpScale * rhoIntDen * rhoIntDen
    decide (0 < cur ∧ 0 < aRhoScaled ∧
      m2 * aRhoScaled ≥ num2Int * (2 * cur * fpScale * rhoIntNum * rhoIntNum * 10) ∧
      m2 ≤ cur ∧
      ah * nxt + (subDen - ah) * m2 ≤ subDen * jTauInt)

def verifySubinterval (k : Nat) : Bool :=
  let ah := subRightNum k
  if ah * fpScale < jTauInt * subDen then true
  else
    let w := pass2WitnessAt k
    decide (0 ≤ w.sq ∧
      subDen * (w.sq * w.sq) ≤ subDen * (b0Int * b0Int) - 4 * ah * e1Int * fpScale ∧
      0 < w.a0 ∧
      2 * ah * w.a0 ≤ subDen * (b0Int + w.sq) ∧
      w.a4 * subDen > ah * fpScale) &&
    verifyStep ah w.a0 w.m0 w.a1 &&
    verifyStep ah w.a1 w.m1 w.a2 &&
    verifyStep ah w.a2 w.m2 w.a3 &&
    verifyStep ah w.a3 w.m3 w.a4

private theorem verifySubintervals_all : verifyPow2 verifySubinterval 7 0 = true := by decide

private theorem verifyStep_sound {a a1 : ℝ} {ahI curI m2I nxtI : Int}
    (ha_le : a ≤ (ahI : ℝ) / (subDen : ℝ)) (ha_le1 : a ≤ 1) (ha_pos : 0 < (ahI : ℝ))
    (hcur_le : (curI : ℝ) / (fpScale : ℝ) ≤ a1)
    (hstep : ∀ lb : ℝ, 0 < lb → lb ≤ a1 →
      0 < lb - t2r1Upper / (2 * lb * paramRho ^ 2) →
      jTauLower ≤ a * a1 + (1 - a) * (num2Upper / (lb - t2r1Upper / (2 * lb * paramRho ^ 2))))
    (hok : verifyStep ahI curI m2I nxtI = true) :
    (nxtI : ℝ) / (fpScale : ℝ) ≤ a1 := by
  have hDpos : (0 : ℝ) < (subDen : ℝ) := by norm_num [subDen]
  have hSpos : (0 : ℝ) < (fpScale : ℝ) := by norm_num [fpScale]
  unfold verifyStep at hok
  split_ifs at hok with hgt
  · have heq : nxtI = curI := of_decide_eq_true hok
    subst heq; exact hcur_le
  · rcases of_decide_eq_true hok with ⟨hcur_pos, harho_pos, hm2_ge, hm2_le, hupd⟩
    let cur : ℝ := (curI : ℝ) / (fpScale : ℝ)
    let m2 : ℝ := (m2I : ℝ) / (fpScale : ℝ)
    let nxt : ℝ := (nxtI : ℝ) / (fpScale : ℝ)
    let ah : ℝ := (ahI : ℝ) / (subDen : ℝ)
    have hcur_p : 0 < cur := div_pos (by exact_mod_cast hcur_pos) hSpos
    have harho_eq : cur - t2r1Upper / (2 * cur * paramRho ^ 2) =
        (((2 * curI * curI * rhoIntNum * rhoIntNum * 10 - t2r1Int10 * fpScale * rhoIntDen * rhoIntDen : Int) : ℝ)) /
        (((2 * curI * fpScale * rhoIntNum * rhoIntNum * 10 : Int) : ℝ)) := by
      have hcne : (curI : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hcur_pos)
      dsimp only [cur, t2r1Upper, paramRho, rhoIntNum, rhoIntDen, t2r1Int10, fpScale]
      push_cast; field_simp [hcne]; ring
    have hden_pos : (0 : ℝ) < ((2 * curI * fpScale * rhoIntNum * rhoIntNum * 10 : Int) : ℝ) := by
      have : (0 : ℝ) < (curI : ℝ) := by exact_mod_cast hcur_pos
      dsimp only [fpScale, rhoIntNum]; push_cast; positivity
    have hnum_pos : (0 : ℝ) < ((2 * curI * curI * rhoIntNum * rhoIntNum * 10 -
        t2r1Int10 * fpScale * rhoIntDen * rhoIntDen : Int) : ℝ) := by exact_mod_cast harho_pos
    have harho_p : 0 < cur - t2r1Upper / (2 * cur * paramRho ^ 2) := by
      rw [harho_eq]; exact div_pos hnum_pos hden_pos
    have hM2_le : num2Upper / (cur - t2r1Upper / (2 * cur * paramRho ^ 2)) ≤ m2 := by
      rw [div_le_iff₀ harho_p, harho_eq, mul_div_assoc', le_div_iff₀ hden_pos]
      have hgeR : (num2Int : ℝ) * ((2 * curI * fpScale * rhoIntNum * rhoIntNum * 10 : Int) : ℝ) ≤
          (m2I : ℝ) * ((2 * curI * curI * rhoIntNum * rhoIntNum * 10 -
            t2r1Int10 * fpScale * rhoIntDen * rhoIntDen : Int) : ℝ) := by exact_mod_cast hm2_ge
      rw [show num2Upper = (num2Int : ℝ) / (fpScale : ℝ) by dsimp only [num2Upper, num2Int, fpScale]; norm_num]
      dsimp only [m2]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hgeR hSpos.le
    have hJ := hstep cur hcur_p hcur_le harho_p
    have hm2_le_a1 : m2 ≤ a1 := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hm2_le) hSpos.le) hcur_le
    have hJ2 : jTauLower ≤ a * a1 + (1 - a) * m2 := by
      linarith [mul_le_mul_of_nonneg_left hM2_le (show 0 ≤ 1 - a by linarith)]
    have hJ3 : jTauLower ≤ ah * a1 + (1 - ah) * m2 := by nlinarith
    have hupdR : ah * nxt + (1 - ah) * m2 ≤ jTauLower := by
      have h1 : (ahI : ℝ) * (nxtI : ℝ) + ((subDen : ℝ) - (ahI : ℝ)) * (m2I : ℝ) ≤
          (subDen : ℝ) * (jTauInt : ℝ) := by exact_mod_cast hupd
      rw [show jTauLower = (jTauInt : ℝ) / (fpScale : ℝ) by dsimp only [jTauLower, jTauInt, fpScale]; norm_num]
      have hEq : ah * nxt + (1 - ah) * m2 =
          ((ahI : ℝ) * (nxtI : ℝ) + ((subDen : ℝ) - (ahI : ℝ)) * (m2I : ℝ)) / ((subDen : ℝ) * (fpScale : ℝ)) := by
        dsimp only [ah, nxt, m2]; field_simp [hDpos.ne', hSpos.ne']
      rw [hEq, div_le_div_iff₀ (mul_pos hDpos hSpos) hSpos]
      linarith [mul_le_mul_of_nonneg_right h1 hSpos.le]
    have hah_pos : 0 < ah := div_pos ha_pos hDpos
    nlinarith

private theorem quadratic_branch_snap {a a1 ah sq a0 : ℝ}
    (ha_pos : 0 < a) (ha_le : a ≤ ah) (ha1_ge : jTauLower ≤ a1)
    (hquad : 0 ≤ a * a1 ^ 2 - (jTauLower + e1Upper) * a1 + e1Upper)
    (hsq_le : sq ^ 2 ≤ (jTauLower + e1Upper) ^ 2 - 4 * ah * e1Upper)
    (ha0_le : 2 * ah * a0 ≤ (jTauLower + e1Upper) + sq)
    (ha_ub : ah ≤ (40369 : ℝ) / 100000) : a0 ≤ a1 := by
  let B0 : ℝ := jTauLower + e1Upper
  have hquad_ah : 0 ≤ ah * a1 ^ 2 - B0 * a1 + e1Upper := by nlinarith [sq_nonneg a1]
  have hlower_neg : ah * jTauLower ^ 2 - B0 * jTauLower + e1Upper < 0 := by
    have : (40369 : ℝ) / 100000 * jTauLower ^ 2 - B0 * jTauLower + e1Upper < 0 := by
      dsimp only [B0, jTauLower, e1Upper]; norm_num
    nlinarith [sq_nonneg jTauLower]
  have hnot_neg : 0 ≤ 2 * ah * a1 - B0 := by
    by_contra hlt; push Not at hlt
    have hfact : (ah * a1 ^ 2 - B0 * a1 + e1Upper) - (ah * jTauLower ^ 2 - B0 * jTauLower + e1Upper) =
        (a1 - jTauLower) * (ah * (a1 + jTauLower) - B0) := by ring
    have : ah * (a1 + jTauLower) - B0 ≤ 0 := by nlinarith
    nlinarith
  have hmul : (2 * ah * a1 - B0) ^ 2 ≥ B0 ^ 2 - 4 * ah * e1Upper := by nlinarith
  have hge_sq : sq ≤ 2 * ah * a1 - B0 := by nlinarith
  have hah_pos : 0 < ah := by linarith
  nlinarith

theorem concentration_pass2_excluded {a a1 : ℝ}
    (ha_lo : jTauLower ≤ a) (ha_hi : a ≤ (40369 : ℝ) / 100000)
    (ha1_lo : jTauLower ≤ a1) (ha1_le : a1 ≤ a)
    (hquad : 0 ≤ a * a1 ^ 2 - (jTauLower + e1Upper) * a1 + e1Upper)
    (hstep : ∀ lb : ℝ, 0 < lb → lb ≤ a1 →
      0 < lb - t2r1Upper / (2 * lb * paramRho ^ 2) →
      jTauLower ≤ a * a1 + (1 - a) * (num2Upper / (lb - t2r1Upper / (2 * lb * paramRho ^ 2)))) :
    False := by
  have ha_ge_start : (22 : ℝ) / 125 ≤ a := by linarith [show (22 : ℝ) / 125 ≤ jTauLower by unfold jTauLower; norm_num]
  have hex : ∃ k : Nat, k < 128 ∧ a ≤ (subRightNum k : ℝ) / (subDen : ℝ) := by
    let t : ℝ := (a - 22 / 125) * 12800000 / 22769
    let k0 : Nat := Nat.floor t
    by_cases hk : k0 < 128
    · refine ⟨k0, hk, ?_⟩
      have hfl : t < (k0 : ℝ) + 1 := Nat.lt_floor_add_one t
      dsimp only [t, subRightNum, subDen] at hfl ⊢; push_cast; linarith
    · refine ⟨127, by omega, ?_⟩
      rw [show (subRightNum 127 : ℝ) / (subDen : ℝ) = (40369 : ℝ) / 100000 by unfold subRightNum subDen; norm_num]
      exact ha_hi
  obtain ⟨k, hk, ha_le_ah⟩ := hex
  have hsub := verifyPow2_sound verifySubinterval 7 0 verifySubintervals_all k (Nat.zero_le k) (by omega)
  unfold verifySubinterval at hsub; dsimp only at hsub
  have hDpos : (0 : ℝ) < (subDen : ℝ) := by norm_num [subDen]
  have hSpos : (0 : ℝ) < (fpScale : ℝ) := by norm_num [fpScale]
  split_ifs at hsub with hsmall
  · have hlt : (subRightNum k : ℝ) / (subDen : ℝ) < jTauLower := by
      have h1 : (subRightNum k : ℝ) * (fpScale : ℝ) < (jTauInt : ℝ) * (subDen : ℝ) := by exact_mod_cast hsmall
      rw [show jTauLower = (jTauInt : ℝ) / (fpScale : ℝ) by unfold jTauLower jTauInt fpScale; norm_num,
        div_lt_div_iff₀ hDpos hSpos]; exact h1
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
    generalize pass2WitnessAt k = w at hsub
    rcases hsub with ⟨⟨⟨⟨hhead, hs0⟩, hs1⟩, hs2⟩, hs3⟩
    have hah_pos : (0 : ℝ) < (subRightNum k : ℝ) := by unfold subRightNum; push_cast; linarith
    have hah_ub : (subRightNum k : ℝ) / (subDen : ℝ) ≤ (40369 : ℝ) / 100000 := by
      have : (k : ℝ) ≤ 127 := by exact_mod_cast Nat.le_of_lt_succ hk
      unfold subRightNum subDen; push_cast; linarith
    have ha_pos : 0 < a := by linarith [show (0 : ℝ) < jTauLower by unfold jTauLower; norm_num]
    have hB : jTauLower + e1Upper = (b0Int : ℝ) / (fpScale : ℝ) := by
      unfold jTauLower e1Upper b0Int jTauInt e1Int fpScale; norm_num
    have hsq_le : ((w.sq : ℝ) / (fpScale : ℝ)) ^ 2 ≤ (jTauLower + e1Upper) ^ 2 - 4 * ((subRightNum k : ℝ) / (subDen : ℝ)) * e1Upper := by
      have h1 : (subDen : ℝ) * ((w.sq : ℝ) * (w.sq : ℝ)) ≤
          (subDen : ℝ) * ((b0Int : ℝ) * (b0Int : ℝ)) - 4 * (subRightNum k : ℝ) * (e1Int : ℝ) * (fpScale : ℝ) := by
        exact_mod_cast hhead.2.1
      rw [hB, show e1Upper = (e1Int : ℝ) / (fpScale : ℝ) by unfold e1Upper e1Int fpScale; norm_num]
      have hEq : ((b0Int : ℝ) / (fpScale : ℝ)) ^ 2 - 4 * ((subRightNum k : ℝ) / (subDen : ℝ)) * ((e1Int : ℝ) / (fpScale : ℝ)) -
          ((w.sq : ℝ) / (fpScale : ℝ)) ^ 2 =
          ((subDen : ℝ) * ((b0Int : ℝ) * (b0Int : ℝ)) - 4 * (subRightNum k : ℝ) * (e1Int : ℝ) * (fpScale : ℝ) -
            (subDen : ℝ) * ((w.sq : ℝ) * (w.sq : ℝ))) / ((subDen : ℝ) * (fpScale : ℝ) ^ 2) := by
        field_simp [hDpos.ne', hSpos.ne']
      have hnn : 0 ≤ ((b0Int : ℝ) / (fpScale : ℝ)) ^ 2 - 4 * ((subRightNum k : ℝ) / (subDen : ℝ)) * ((e1Int : ℝ) / (fpScale : ℝ)) -
          ((w.sq : ℝ) / (fpScale : ℝ)) ^ 2 := by
        rw [hEq]; exact div_nonneg (by linarith) (by positivity)
      linarith
    have ha0_le : 2 * ((subRightNum k : ℝ) / (subDen : ℝ)) * ((w.a0 : ℝ) / (fpScale : ℝ)) ≤
        (jTauLower + e1Upper) + (w.sq : ℝ) / (fpScale : ℝ) := by
      have h1 : 2 * (subRightNum k : ℝ) * (w.a0 : ℝ) ≤ (subDen : ℝ) * ((b0Int : ℝ) + (w.sq : ℝ)) := by
        exact_mod_cast hhead.2.2.2.1
      rw [hB, ← add_div, show 2 * ((subRightNum k : ℝ) / (subDen : ℝ)) * ((w.a0 : ℝ) / (fpScale : ℝ)) =
        (2 * (subRightNum k : ℝ) * (w.a0 : ℝ)) / ((subDen : ℝ) * (fpScale : ℝ)) by ring,
        div_le_div_iff₀ (mul_pos hDpos hSpos) hSpos]
      linarith [mul_le_mul_of_nonneg_right h1 hSpos.le]
    have ha0_le_a1 := quadratic_branch_snap ha_pos ha_le_ah ha1_lo hquad hsq_le ha0_le hah_ub
    have ha_le1 : a ≤ 1 := by linarith
    have ha1_1 := verifyStep_sound ha_le_ah ha_le1 hah_pos ha0_le_a1 hstep hs0
    have ha1_2 := verifyStep_sound ha_le_ah ha_le1 hah_pos ha1_1 hstep hs1
    have ha1_3 := verifyStep_sound ha_le_ah ha_le1 hah_pos ha1_2 hstep hs2
    have ha1_4 := verifyStep_sound ha_le_ah ha_le1 hah_pos ha1_3 hstep hs3
    have hgt : (subRightNum k : ℝ) / (subDen : ℝ) < (w.a4 : ℝ) / (fpScale : ℝ) := by
      rw [div_lt_div_iff₀ hDpos hSpos]; exact_mod_cast hhead.2.2.2.2
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans ha1_4 (le_trans ha1_le ha_le_ah)) hgt)

end AutocorrelationC1c
