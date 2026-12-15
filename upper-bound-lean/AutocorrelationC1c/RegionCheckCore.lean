module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import AutocorrelationC1c.GridTrigSoundness
public import AutocorrelationC1c.CurvatureTables


@[expose] public section

namespace AutocorrelationC1c

def quadrantTrig (m : Nat) : Int × Int :=
  let r := m % (4 * trigK)
  if r ≤ trigK then gridCosSin r
  else if r ≤ 2 * trigK then
    let p := gridCosSin (2 * trigK - r); (-p.1, p.2)
  else if r ≤ 3 * trigK then
    let p := gridCosSin (r - 2 * trigK); (-p.1, -p.2)
  else
    let p := gridCosSin (4 * trigK - r); (p.1, -p.2)

theorem quadrantTrig_accurate (m : Nat) :
    |(((quadrantTrig m).1 : ℝ) / (trigScale : ℝ)) - Real.cos ((m : ℝ) * gridStep)| ≤ 4 / 1000000000 ∧
    |(((quadrantTrig m).2 : ℝ) / (trigScale : ℝ)) - Real.sin ((m : ℝ) * gridStep)| ≤ 4 / 1000000000 := by
  let q := m / (4 * trigK)
  let r := m % (4 * trigK)
  have hdiv : m = 4 * trigK * q + r := (Nat.div_add_mod m (4 * trigK)).symm
  have hr_lt : r < 4 * trigK := Nat.mod_lt m (by decide)
  have h2pi : (4 * trigK : ℝ) * gridStep = 2 * Real.pi := by unfold trigK gridStep; ring
  have hpi : (2 * trigK : ℝ) * gridStep = Real.pi := by unfold trigK gridStep; ring
  have hangle : (m : ℝ) * gridStep = (r : ℝ) * gridStep + (q : ℤ) * (2 * Real.pi) := by
    have hm : (m : ℝ) = (4 * trigK : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    rw [hm, add_mul, mul_assoc, mul_comm (q : ℝ) gridStep, ← mul_assoc, h2pi]; push_cast; ring
  rw [hangle, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  unfold quadrantTrig; dsimp only
  change |(((if r ≤ trigK then gridCosSin r
      else if r ≤ 2 * trigK then let p := gridCosSin (2 * trigK - r); (-p.1, p.2)
      else if r ≤ 3 * trigK then let p := gridCosSin (r - 2 * trigK); (-p.1, -p.2)
      else let p := gridCosSin (4 * trigK - r); (p.1, -p.2)).1 : ℝ) / (trigScale : ℝ)) -
      Real.cos ((r : ℝ) * gridStep)| ≤ 4 / 1000000000 ∧
    |(((if r ≤ trigK then gridCosSin r
      else if r ≤ 2 * trigK then let p := gridCosSin (2 * trigK - r); (-p.1, p.2)
      else if r ≤ 3 * trigK then let p := gridCosSin (r - 2 * trigK); (-p.1, -p.2)
      else let p := gridCosSin (4 * trigK - r); (p.1, -p.2)).2 : ℝ) / (trigScale : ℝ)) -
      Real.sin ((r : ℝ) * gridStep)| ≤ 4 / 1000000000
  split_ifs with h1 h2 h3
  · exact gridCosSin_accurate r h1
  · have hacc := gridCosSin_accurate (2 * trigK - r) (by omega)
    have hsub : (r : ℝ) * gridStep = Real.pi - ((2 * trigK - r : Nat) : ℝ) * gridStep := by
      rw [Nat.cast_sub h2]; push_cast; rw [sub_mul, hpi]; ring
    rw [hsub, Real.cos_pi_sub, Real.sin_pi_sub]
    refine ⟨?_, hacc.2⟩
    rw [show ((-((gridCosSin (2 * trigK - r)).1) : Int) : ℝ) / (trigScale : ℝ) -
        -Real.cos (((2 * trigK - r : Nat) : ℝ) * gridStep) =
        -((((gridCosSin (2 * trigK - r)).1 : ℝ) / (trigScale : ℝ)) -
          Real.cos (((2 * trigK - r : Nat) : ℝ) * gridStep)) by push_cast; ring, abs_neg]
    exact hacc.1
  · have hacc := gridCosSin_accurate (r - 2 * trigK) (by omega)
    have hadd : (r : ℝ) * gridStep = ((r - 2 * trigK : Nat) : ℝ) * gridStep + Real.pi := by
      rw [Nat.cast_sub (by omega : 2 * trigK ≤ r)]; push_cast; rw [sub_mul, hpi]; ring
    rw [hadd, Real.cos_add_pi, Real.sin_add_pi]
    refine ⟨?_, ?_⟩
    · rw [show ((-((gridCosSin (r - 2 * trigK)).1) : Int) : ℝ) / (trigScale : ℝ) -
          -Real.cos (((r - 2 * trigK : Nat) : ℝ) * gridStep) =
          -((((gridCosSin (r - 2 * trigK)).1 : ℝ) / (trigScale : ℝ)) -
            Real.cos (((r - 2 * trigK : Nat) : ℝ) * gridStep)) by push_cast; ring, abs_neg]
      exact hacc.1
    · rw [show ((-((gridCosSin (r - 2 * trigK)).2) : Int) : ℝ) / (trigScale : ℝ) -
          -Real.sin (((r - 2 * trigK : Nat) : ℝ) * gridStep) =
          -((((gridCosSin (r - 2 * trigK)).2 : ℝ) / (trigScale : ℝ)) -
            Real.sin (((r - 2 * trigK : Nat) : ℝ) * gridStep)) by push_cast; ring, abs_neg]
      exact hacc.2
  · have hacc := gridCosSin_accurate (4 * trigK - r) (by omega)
    have hsub : (r : ℝ) * gridStep = 2 * Real.pi - ((4 * trigK - r : Nat) : ℝ) * gridStep := by
      rw [Nat.cast_sub (le_of_lt hr_lt)]; push_cast; rw [sub_mul, h2pi]; ring
    rw [hsub, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    refine ⟨hacc.1, ?_⟩
    rw [show ((-((gridCosSin (4 * trigK - r)).2) : Int) : ℝ) / (trigScale : ℝ) -
        -Real.sin (((4 * trigK - r : Nat) : ℝ) * gridStep) =
        -((((gridCosSin (4 * trigK - r)).2 : ℝ) / (trigScale : ℝ)) -
          Real.sin (((4 * trigK - r : Nat) : ℝ) * gridStep)) by push_cast; ring, abs_neg]
    exact hacc.2

def sumRangeZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRangeZ f n + f (n + 1)

def sumRangeR (f : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => sumRangeR f n + f (n + 1)

theorem sumRangeZ_cast (f : Nat → Int) (N : Nat) :
    (sumRangeZ f N : ℝ) = sumRangeR (fun n => (f n : ℝ)) N := by
  induction N with
  | zero => simp [sumRangeZ, sumRangeR]
  | succ n ih => simp only [sumRangeZ, sumRangeR, Int.cast_add, ih]

theorem sumRangeR_add (f g : Nat → ℝ) (N : Nat) :
    sumRangeR (fun n => f n + g n) N = sumRangeR f N + sumRangeR g N := by
  induction N with
  | zero => simp [sumRangeR]
  | succ n ih => simp only [sumRangeR, ih]; ring

theorem sumRangeR_mul_left (c : ℝ) (f : Nat → ℝ) (N : Nat) :
    sumRangeR (fun n => c * f n) N = c * sumRangeR f N := by
  induction N with
  | zero => simp [sumRangeR]
  | succ n ih => simp only [sumRangeR, ih]; ring

theorem sumRangeR_mono (f g : Nat → ℝ) (N : Nat) (h : ∀ n, 1 ≤ n → n ≤ N → f n ≤ g n) :
    sumRangeR f N ≤ sumRangeR g N := by
  induction N with
  | zero => exact le_rfl
  | succ n ih => exact add_le_add (ih (fun k hk1 hk2 => h k hk1 (by omega))) (h (n + 1) (by omega) le_rfl)

theorem abs_sumRangeR_le (f : Nat → ℝ) (N : Nat) :
    |sumRangeR f N| ≤ sumRangeR (fun n => |f n|) N := by
  induction N with
  | zero => simp [sumRangeR]
  | succ n ih => exact le_trans (abs_add_le _ _) (add_le_add ih le_rfl)

noncomputable def regW (R : DualRegion) (n : Nat) : ℝ := (R.wNum[n]! : ℝ) / (modeScale : ℝ)
noncomputable def regQ (R : DualRegion) (n : Nat) : ℝ := (R.qNum[n]! : ℝ) / (modeScale : ℝ)
noncomputable def regU0 (R : DualRegion) : ℝ := (R.u0Num : ℝ) / (modeScale : ℝ)
noncomputable def regU1 (R : DualRegion) : ℝ := (R.u1Num : ℝ) / (modeScale : ℝ)
noncomputable def regALo (R : DualRegion) : ℝ := (R.aLoNum : ℝ) / (aScale : ℝ)
noncomputable def regAHi (R : DualRegion) : ℝ := (R.aHiNum : ℝ) / (aScale : ℝ)

noncomputable def regionPhi (R : DualRegion) (θ : ℝ) : ℝ :=
  regW R 0 + 2 * sumRangeR (fun n => regW R n * Real.cos ((n : ℝ) * θ)) degN

noncomputable def regionNegPhiDD (R : DualRegion) (θ : ℝ) : ℝ :=
  2 * freqX0 ^ 2 * sumRangeR (fun n => ((n : ℝ) ^ 2 * regW R n) * Real.cos ((n : ℝ) * θ)) degN

noncomputable def regionG (R : DualRegion) (a θ : ℝ) : ℝ :=
  (a * regW R 0 + regQ R 0) +
    sumRangeR (fun n => (2 * (a * regW R n + regQ R n) + if n = 1 then regU1 R else 0) *
      Real.cos ((n : ℝ) * θ)) degN

def twoX0SqInt : Int := 40381458
def halfStepInt : Int := 4090616
def halfStepInt2 : Int := 16733139259456
def halfStepInt3 : Int := 68448847338764324896
def errTolInt : Int := 4000
def scale1e9 : Int := 1000000000
def scale1e12 : Int := 1000000000000
def scale2e18 : Int := 2000000000000000000
def scale2e39 : Int := 2000000000000000000000000000000000000000
def scale3e9 : Int := 3000000000
def scale6e18 : Int := 6000000000000000000
def scale6e27 : Int := 6000000000000000000000000000
def scale6e44 : Int := 600000000000000000000000000000000000000000000
def scale6e47 : Int := 600000000000000000000000000000000000000000000000

def foldCellIndex (k : Nat) : Nat :=
  let m := k % (2 * trigK)
  if m < trigK then m else 2 * trigK - 1 - m

def maxPow2Range (f : Nat → Int) : Nat → Nat → Int
  | 0, lo => f lo
  | d + 1, lo =>
    let a := maxPow2Range f d lo
    let b := maxPow2Range f d (lo + 2 ^ d)
    if a ≥ b then a else b

theorem maxPow2Range_ge (f : Nat → Int) :
    ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → f k ≤ maxPow2Range f d lo := by
  intro d; induction d with
  | zero =>
    intro lo k h1 h2
    have hkeq : k = lo := by omega
    subst hkeq
    exact le_rfl
  | succ d ih =>
    intro lo k h1 h2; simp only [maxPow2Range]
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hk : k < lo + 2 ^ d
    · have := ih lo k h1 hk; split_ifs <;> omega
    · have := ih (lo + 2 ^ d) k (by omega) (by omega); split_ifs <;> omega

def windowMaxShift (tbl : Nat → Int) (j : Nat) : Int :=
  maxPow2Range (fun t => if t ≤ 32 then tbl (foldCellIndex (j + 2 * trigK + t - 16)) else 0) 6 0

theorem windowMaxShift_ge (tbl : Nat → Int) (j t : Nat) (ht : t ≤ 32) :
    tbl (foldCellIndex (j + 2 * trigK + t - 16)) ≤ windowMaxShift tbl j := by
  have h := maxPow2Range_ge (fun t => if t ≤ 32 then tbl (foldCellIndex (j + 2 * trigK + t - 16)) else 0)
    6 0 t (Nat.zero_le t) (by omega)
  simpa [windowMaxShift, ht] using h

def hoistPhiModes (w : Array Int) : Nat → List (Nat × Int)
  | 0 => []
  | n + 1 => let k : Int := (n + 1 : Nat); (n + 1, k * k * w[n + 1]!) :: hoistPhiModes w n

def evalPhiModes (m2j1 : Nat) : List (Nat × Int) → Int × Int → Int × Int
  | [], acc => acc
  | (n, dn) :: rest, (s0, s1) =>
    let tr := quadrantTrig (n * m2j1)
    evalPhiModes m2j1 rest (s0 + dn * tr.1, s1 - dn * (n : Int) * tr.2)

def regionPhiRem (R : DualRegion) : Int :=
  let m2 := sumRangeZ (fun n => (n : Int) * (n : Int) * R.wNum[n]!) degN
  let m3 := sumRangeZ (fun n => (n : Int) * (n : Int) * (n : Int) * R.wNum[n]!) degN
  let m4 := sumRangeZ (fun n => (n : Int) * (n : Int) * (n : Int) * (n : Int) * R.wNum[n]!) degN
  m4 * scale1e12 * halfStepInt2 + scale2e18 * m2 * errTolInt + 2 * scale1e9 * m3 * errTolInt * halfStepInt

def verifyRegionPhi (idx : Nat) : Bool :=
  let R := dualRegions[idx]!
  let tbl := phiBoundOf idx
  let rem := regionPhiRem R
  let modes := hoistPhiModes R.wNum degN
  verifyPow2 (fun j =>
    if j < trigK then
      let ub := tbl j
      let p := evalPhiModes (2 * j + 1) modes (0, 0)
      let lhs := twoX0SqInt * (scale2e18 * p.1 + 2 * scale1e9 * |p.2| * halfStepInt + rem)
      decide (0 ≤ ub ∧ lhs ≤ ub * scale2e39)
    else true) 9 0

def regionGCoeff (R : DualRegion) (aNum : Int) (n : Nat) : Int :=
  2 * (aNum * R.wNum[n]! + aScale * R.qNum[n]!) + if n == 1 then aScale * R.u1Num else 0

def hoistGModes (R : DualRegion) (aNum : Int) : Nat → List (Nat × Int × Int × Int)
  | 0 => []
  | n + 1 =>
    let k : Int := (n + 1 : Nat)
    let cn := regionGCoeff R aNum (n + 1)
    let cnk := cn * k
    (n + 1, cn, cnk, cnk * k) :: hoistGModes R aNum n

def regionGRem (R : DualRegion) (aNum : Int) : Int :=
  let s0 := sumRangeZ (fun n => |regionGCoeff R aNum n|) degN
  let s1 := sumRangeZ (fun n => |regionGCoeff R aNum n| * (n : Int)) degN
  let s2 := sumRangeZ (fun n => |regionGCoeff R aNum n| * (n : Int) * (n : Int)) degN
  let s3 := sumRangeZ (fun n => |regionGCoeff R aNum n| * (n : Int) * (n : Int) * (n : Int)) degN
  s3 * scale1e12 * halfStepInt3 + scale6e27 * s0 * errTolInt +
    scale6e18 * s1 * errTolInt * halfStepInt + scale3e9 * s2 * errTolInt * halfStepInt2

def evalGModes (m2j1 : Nat) : List (Nat × Int × Int × Int) → Int × Int × Int → Int × Int × Int
  | [], acc => acc
  | (n, cn, cnk, cnk2) :: rest, (s0, s1, s2) =>
    let tr := quadrantTrig (n * m2j1)
    evalGModes m2j1 rest (s0 + cn * tr.1, s1 - cnk * tr.2, s2 - cnk2 * tr.1)

def verifyRegionGChunk (idx : Nat) (aNum : Int) (lo : Nat) : Bool :=
  let R := dualRegions[idx]!
  let tbl := phiBoundOf idx
  let c0t := (aNum * R.wNum[0]! + aScale * R.qNum[0]!) * trigScale
  let rem := regionGRem R aNum
  let rhs := 40000 * aNum * R.u0Num * scale6e44
  let fac := 40000 * aNum
  let modes := hoistGModes R aNum degN
  verifyPow2 (fun j =>
    if j < trigK then
      let tr := evalGModes (2 * j + 1) modes (c0t, 0, 0)
      let gLb := scale6e27 * tr.1 - scale6e18 * |tr.2.1| * halfStepInt +
        scale3e9 * (if tr.2.2 < 0 then tr.2.2 else 0) * halfStepInt2 - rem
      let pm := windowMaxShift tbl j
      decide (fac * gLb - 5413 * pm * scale6e47 ≥ rhs)
    else true) 6 lo

def verifyRegionGAll (idx : Nat) (aNum : Int) : Bool :=
  verifyRegionGChunk idx aNum 0 && verifyRegionGChunk idx aNum 64 &&
  verifyRegionGChunk idx aNum 128 && verifyRegionGChunk idx aNum 192 &&
  verifyRegionGChunk idx aNum 256 && verifyRegionGChunk idx aNum 320

end AutocorrelationC1c
