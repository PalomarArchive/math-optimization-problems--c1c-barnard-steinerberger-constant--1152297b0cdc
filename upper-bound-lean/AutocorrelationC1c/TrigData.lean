module

public import AutocorrelationC1c.TrigCore
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace AutocorrelationC1c

def rotTableList : List (Int × Int) := [
  (1000000000000000, 0),
  (-216745500167208, -976228143497854),
  (-906042776314534, 423186114479495),
  (609506889617567, 792780771404503),
  (641827025023496, -766849444121524),
  (-887733128736666, -460358438766374),
  (-257002703017440, 966410684254750),
  (999141487556345, 41428104514916),
  (-176116139898978, -984369394722881),
  (-922796725896503, 385287169102090),
  (576140215713177, 817350874372801),
  (673045127454112, -739601417258166),
  (-867899221283466, -496740316156808),
  (-296818625830484, 954933873815416),
  (996567424312609, 82785075943346),
  (-135184383835482, -990820459198858),
  (-937966210534176, 346726676066573),
  (541784294719823, 840517565548133),
  (703107594650604, -711083476354682),
  (-846575109267640, -532269278061869),
  (-336124903675959, 941817418149000),
  (992282229999441, 123999903336083),
  (-94020512820565, -995570260287531),
  (-951525183844902, 307570844699155),
  (506498116608881, 862241067145194),
  (731962808608620, -681344587425341),
  (-823797406720223, -566884320369744),
  (-374854046696575, 927083838536318),
  (986293262402125, 165001819808766),
  (-52695206245218, -998610642462220),
  (-963450364734059, 267886906536776),
  (470342268626343, 882484079371101),
  (759561224207667, -650435812882552),
  (-799605223523360, -600526008191316),
  (-412939555989904, 910758432900240),
  (978610804727073, 205720424050387),
  (-11279420689304, -999936385311064)
]

def rotTable (k : Nat) : Int × Int := rotTableList.getD k (0, 0)

def capScale : Int := 1000000000000

def capInts : List Int := [
  5852051885,
  466018564146,
  476236394081,
  378744318132,
  402072159630,
  456001289802,
  423762943124,
  394968031806,
  431646780322,
  439812097881,
  407678803592,
  413431908642,
  438088244119,
  423761847206,
  407943677943,
  427147035222,
  433048955915,
  413849628065,
  416379662469,
  432552381695,
  423760021924,
  412578056560,
  425367746430,
  430186824893,
  416546547041,
  417740839686,
  429848805185,
  423757469149,
  414967823642,
  424411951248,
  428598970282,
  418063911428,
  418528981145,
  428240500601,
  423754191497,
  416431939662
]

def capInt (j : Nat) : Int := capInts.getD (j - 1) capScale

def cosTaylorDen : Nat → Int → Int
  | 0, _ => 1
  | n + 1, q => cosTaylorDen n q * (q * q) * (((2 * n + 1) * (2 * n + 2) : Nat) : Int)

def cosTaylorNum : Nat → Int → Int → Int
  | 0, _, _ => 1
  | n + 1, p, q =>
    let sgn : Int := if (n + 1) % 2 == 0 then 1 else -1
    cosTaylorNum n p q * (q * q) * (((2 * n + 1) * (2 * n + 2) : Nat) : Int) + sgn * p ^ (2 * n + 2)

def sinTaylorDen : Nat → Int → Int
  | 0, q => q
  | n + 1, q => sinTaylorDen n q * (q * q) * (((2 * n + 2) * (2 * n + 3) : Nat) : Int)

def sinTaylorNum : Nat → Int → Int → Int
  | 0, p, _ => p
  | n + 1, p, q =>
    let sgn : Int := if (n + 1) % 2 == 0 then 1 else -1
    sinTaylorNum n p q * (q * q) * (((2 * n + 2) * (2 * n + 3) : Nat) : Int) + sgn * p ^ (2 * n + 3)

theorem cosTaylorDen_eq (n : Nat) (q : Int) :
    (cosTaylorDen n q : ℝ) = (q : ℝ) ^ (2 * n) * ((Nat.factorial (2 * n) : Nat) : ℝ) := by
  induction n with
  | zero => simp [cosTaylorDen]
  | succ n ih =>
    simp only [cosTaylorDen, Int.cast_mul, Int.cast_natCast, ih]
    have hf : (Nat.factorial (2 * (n + 1)) : ℝ) =
        ((2 * n + 2 : Nat) : ℝ) * (((2 * n + 1 : Nat) : ℝ) * (Nat.factorial (2 * n) : ℝ)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; push_cast; ring

theorem sinTaylorDen_eq (n : Nat) (q : Int) :
    (sinTaylorDen n q : ℝ) = (q : ℝ) ^ (2 * n + 1) * ((Nat.factorial (2 * n + 1) : Nat) : ℝ) := by
  induction n with
  | zero => simp [sinTaylorDen]
  | succ n ih =>
    simp only [sinTaylorDen, Int.cast_mul, Int.cast_natCast, ih]
    have hf : (Nat.factorial (2 * (n + 1) + 1) : ℝ) =
        ((2 * n + 3 : Nat) : ℝ) * (((2 * n + 2 : Nat) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ)) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; push_cast; ring

theorem cosTaylorNum_div_den (n : Nat) (p q : Int) (hq : (q : ℝ) ≠ 0) :
    (cosTaylorNum n p q : ℝ) / (cosTaylorDen n q : ℝ) = cosTaylorPoly n ((p : ℝ) / (q : ℝ)) := by
  induction n with
  | zero => simp [cosTaylorNum, cosTaylorDen, cosTaylorPoly]
  | succ n ih =>
    have hd0 : (cosTaylorDen n q : ℝ) ≠ 0 := by
      rw [cosTaylorDen_eq]; exact mul_ne_zero (pow_ne_zero _ hq) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hd1 : (cosTaylorDen (n + 1) q : ℝ) ≠ 0 := by
      rw [cosTaylorDen_eq]; exact mul_ne_zero (pow_ne_zero _ hq) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hstep : (((2 * n + 1) * (2 * n + 2) : Nat) : ℝ) ≠ 0 := by positivity
    have hsgn : ((if (n + 1) % 2 == 0 then (1 : Int) else -1 : Int) : ℝ) = (-1 : ℝ) ^ (n + 1) := by
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : (n + 1) % 2 = 0 := by omega
        rw [hmod]; simp only [beq_self_eq_true, ↓reduceIte, Int.cast_one]
        rw [hm, ← two_mul, pow_mul]; norm_num
      · have hmod : (n + 1) % 2 = 1 := by omega
        rw [hmod]; simp only [show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [hm, pow_add, pow_mul]; norm_num
    have hden_rec : (cosTaylorDen (n + 1) q : ℝ) = (cosTaylorDen n q : ℝ) * ((q : ℝ) * (q : ℝ)) * (((2 * n + 1) * (2 * n + 2) : Nat) : ℝ) := by
      simp [cosTaylorDen]
    simp only [cosTaylorNum, cosTaylorPoly, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hsgn]
    rw [add_div, ← ih]
    have h1 : (cosTaylorNum n p q : ℝ) * ((q : ℝ) * (q : ℝ)) * (((2 * n + 1) * (2 * n + 2) : Nat) : ℝ) / (cosTaylorDen (n + 1) q : ℝ) =
        (cosTaylorNum n p q : ℝ) / (cosTaylorDen n q : ℝ) := by
      rw [hden_rec]; field_simp [hd0, hq, hstep]
    have h2 : (-1 : ℝ) ^ (n + 1) * (p : ℝ) ^ (2 * n + 2) / (cosTaylorDen (n + 1) q : ℝ) =
        (-1 : ℝ) ^ (n + 1) * ((p : ℝ) / (q : ℝ)) ^ (2 * n + 2) / ((Nat.factorial (2 * n + 2) : Nat) : ℝ) := by
      rw [cosTaylorDen_eq, show 2 * (n + 1) = 2 * n + 2 by omega, div_pow]
      have hfac : ((Nat.factorial (2 * n + 2) : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hq, hfac]
    rw [h1, h2]

theorem sinTaylorNum_div_den (n : Nat) (p q : Int) (hq : (q : ℝ) ≠ 0) :
    (sinTaylorNum n p q : ℝ) / (sinTaylorDen n q : ℝ) = sinTaylorPoly n ((p : ℝ) / (q : ℝ)) := by
  induction n with
  | zero => simp [sinTaylorNum, sinTaylorDen, sinTaylorPoly]
  | succ n ih =>
    have hd0 : (sinTaylorDen n q : ℝ) ≠ 0 := by
      rw [sinTaylorDen_eq]; exact mul_ne_zero (pow_ne_zero _ hq) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hstep : (((2 * n + 2) * (2 * n + 3) : Nat) : ℝ) ≠ 0 := by positivity
    have hsgn : ((if (n + 1) % 2 == 0 then (1 : Int) else -1 : Int) : ℝ) = (-1 : ℝ) ^ (n + 1) := by
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : (n + 1) % 2 = 0 := by omega
        rw [hmod]; simp only [beq_self_eq_true, ↓reduceIte, Int.cast_one]
        rw [hm, ← two_mul, pow_mul]; norm_num
      · have hmod : (n + 1) % 2 = 1 := by omega
        rw [hmod]; simp only [show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [hm, pow_add, pow_mul]; norm_num
    have hden_rec : (sinTaylorDen (n + 1) q : ℝ) = (sinTaylorDen n q : ℝ) * ((q : ℝ) * (q : ℝ)) * (((2 * n + 2) * (2 * n + 3) : Nat) : ℝ) := by
      simp [sinTaylorDen]
    simp only [sinTaylorNum, sinTaylorPoly, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hsgn]
    rw [add_div, ← ih]
    have h1 : (sinTaylorNum n p q : ℝ) * ((q : ℝ) * (q : ℝ)) * (((2 * n + 2) * (2 * n + 3) : Nat) : ℝ) / (sinTaylorDen (n + 1) q : ℝ) =
        (sinTaylorNum n p q : ℝ) / (sinTaylorDen n q : ℝ) := by
      rw [hden_rec]; field_simp [hd0, hq, hstep]
    have h2 : (-1 : ℝ) ^ (n + 1) * (p : ℝ) ^ (2 * n + 3) / (sinTaylorDen (n + 1) q : ℝ) =
        (-1 : ℝ) ^ (n + 1) * ((p : ℝ) / (q : ℝ)) ^ (2 * n + 3) / ((Nat.factorial (2 * n + 3) : Nat) : ℝ) := by
      rw [sinTaylorDen_eq, show 2 * (n + 1) + 1 = 2 * n + 3 by omega, div_pow]
      have hfac : ((Nat.factorial (2 * n + 3) : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hq, hfac]
    rw [h1, h2]

theorem cos_ge_of_taylor {k : Nat} {p q lo sd : Int} (hp : 0 ≤ p) (hq : 0 < q) (hsd : 0 < sd)
    (h : lo * cosTaylorDen (2 * k + 1) q ≤ cosTaylorNum (2 * k + 1) p q * sd) :
    (lo : ℝ) / (sd : ℝ) ≤ Real.cos ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsdR : (0 : ℝ) < (sd : ℝ) := by exact_mod_cast hsd
  have hdR : (0 : ℝ) < (cosTaylorDen (2 * k + 1) q : ℝ) := by
    rw [cosTaylorDen_eq]; positivity
  have h1 : (lo : ℝ) / (sd : ℝ) ≤ (cosTaylorNum (2 * k + 1) p q : ℝ) / (cosTaylorDen (2 * k + 1) q : ℝ) := by
    rw [div_le_div_iff₀ hsdR hdR]; exact_mod_cast h
  rw [cosTaylorNum_div_den _ _ _ hqR.ne'] at h1
  exact le_trans h1 ((alternating_trig_taylor k).2.2.1 _ (div_nonneg (by exact_mod_cast hp) hqR.le))

theorem cos_le_of_taylor {k : Nat} {p q hi sd : Int} (hp : 0 ≤ p) (hq : 0 < q) (hsd : 0 < sd)
    (h : cosTaylorNum (2 * k) p q * sd ≤ hi * cosTaylorDen (2 * k) q) :
    Real.cos ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / (sd : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsdR : (0 : ℝ) < (sd : ℝ) := by exact_mod_cast hsd
  have hdR : (0 : ℝ) < (cosTaylorDen (2 * k) q : ℝ) := by
    rw [cosTaylorDen_eq]; positivity
  have h1 : (cosTaylorNum (2 * k) p q : ℝ) / (cosTaylorDen (2 * k) q : ℝ) ≤ (hi : ℝ) / (sd : ℝ) := by
    rw [div_le_div_iff₀ hdR hsdR]; exact_mod_cast h
  rw [cosTaylorNum_div_den _ _ _ hqR.ne'] at h1
  exact le_trans ((alternating_trig_taylor k).1 _ (div_nonneg (by exact_mod_cast hp) hqR.le)) h1

theorem sin_ge_of_taylor {k : Nat} {p q lo sd : Int} (hp : 0 ≤ p) (hq : 0 < q) (hsd : 0 < sd)
    (h : lo * sinTaylorDen (2 * k + 1) q ≤ sinTaylorNum (2 * k + 1) p q * sd) :
    (lo : ℝ) / (sd : ℝ) ≤ Real.sin ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsdR : (0 : ℝ) < (sd : ℝ) := by exact_mod_cast hsd
  have hdR : (0 : ℝ) < (sinTaylorDen (2 * k + 1) q : ℝ) := by
    rw [sinTaylorDen_eq]; positivity
  have h1 : (lo : ℝ) / (sd : ℝ) ≤ (sinTaylorNum (2 * k + 1) p q : ℝ) / (sinTaylorDen (2 * k + 1) q : ℝ) := by
    rw [div_le_div_iff₀ hsdR hdR]; exact_mod_cast h
  rw [sinTaylorNum_div_den _ _ _ hqR.ne'] at h1
  exact le_trans h1 ((alternating_trig_taylor k).2.2.2 _ (div_nonneg (by exact_mod_cast hp) hqR.le))

theorem sin_le_of_taylor {k : Nat} {p q hi sd : Int} (hp : 0 ≤ p) (hq : 0 < q) (hsd : 0 < sd)
    (h : sinTaylorNum (2 * k) p q * sd ≤ hi * sinTaylorDen (2 * k) q) :
    Real.sin ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / (sd : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsdR : (0 : ℝ) < (sd : ℝ) := by exact_mod_cast hsd
  have hdR : (0 : ℝ) < (sinTaylorDen (2 * k) q : ℝ) := by
    rw [sinTaylorDen_eq]; positivity
  have h1 : (sinTaylorNum (2 * k) p q : ℝ) / (sinTaylorDen (2 * k) q : ℝ) ≤ (hi : ℝ) / (sd : ℝ) := by
    rw [div_le_div_iff₀ hdR hsdR]; exact_mod_cast h
  rw [sinTaylorNum_div_den _ _ _ hqR.ne'] at h1
  exact le_trans ((alternating_trig_taylor k).2.1 _ (div_nonneg (by exact_mod_cast hp) hqR.le)) h1

private theorem rot1_cert :
    ((rotTable 1).1 - 2) * cosTaylorDen 37 10000000 ≤ cosTaylorNum 37 44939095 10000000 * trigScale ∧
    cosTaylorNum 36 44939095 10000000 * trigScale ≤ ((rotTable 1).1 + 2) * cosTaylorDen 36 10000000 ∧
    ((rotTable 1).2 - 2) * sinTaylorDen 37 10000000 ≤ sinTaylorNum 37 44939095 10000000 * trigScale ∧
    sinTaylorNum 36 44939095 10000000 * trigScale ≤ ((rotTable 1).2 + 2) * sinTaylorDen 36 10000000 := by
  decide +kernel

private theorem rotTable_step_cert :
    ((List.range 37).all fun k =>
      decide (|(rotTable k).1| ≤ trigScale) && decide (|(rotTable k).2| ≤ trigScale)) = true ∧
    ((List.range 36).all fun k =>
      decide (|(rotTable (k + 1)).1 * trigScale - ((rotTable k).1 * (rotTable 1).1 - (rotTable k).2 * (rotTable 1).2)| ≤ 2 * trigScale) &&
      decide (|(rotTable (k + 1)).2 * trigScale - ((rotTable k).2 * (rotTable 1).1 + (rotTable k).1 * (rotTable 1).2)| ≤ 2 * trigScale)) = true := by
  decide +kernel

theorem rotTable_sin_le (j : Nat) (hj : j ≤ 36) :
    Real.sin ((j : ℝ) * freqX0) ≤ (((rotTable j).2 + 9 * (j : Int) : Int) : ℝ) / (trigScale : ℝ) := by
  have h1c : |((rotTable 1).1 : ℝ) / (trigScale : ℝ) - Real.cos freqX0| ≤ 2 / (trigScale : ℝ) := by
    have hlo := cos_ge_of_taylor (k := 18) (p := 44939095) (q := 10000000) (lo := (rotTable 1).1 - 2) (sd := trigScale)
      (by decide) (by decide) (by decide) rot1_cert.1
    have hhi := cos_le_of_taylor (k := 18) (p := 44939095) (q := 10000000) (hi := (rotTable 1).1 + 2) (sd := trigScale)
      (by decide) (by decide) (by decide) rot1_cert.2.1
    have hS : (0 : ℝ) < (trigScale : ℝ) := by norm_num [trigScale]
    change |((rotTable 1).1 : ℝ) / (trigScale : ℝ) - Real.cos ((44939095 : ℝ) / 10000000)| ≤ 2 / (trigScale : ℝ)
    push_cast at hlo hhi; rw [sub_div] at hlo; rw [add_div] at hhi; rw [abs_le]
    constructor <;> linarith
  have h1s : |((rotTable 1).2 : ℝ) / (trigScale : ℝ) - Real.sin freqX0| ≤ 2 / (trigScale : ℝ) := by
    have hlo := sin_ge_of_taylor (k := 18) (p := 44939095) (q := 10000000) (lo := (rotTable 1).2 - 2) (sd := trigScale)
      (by decide) (by decide) (by decide) rot1_cert.2.2.1
    have hhi := sin_le_of_taylor (k := 18) (p := 44939095) (q := 10000000) (hi := (rotTable 1).2 + 2) (sd := trigScale)
      (by decide) (by decide) (by decide) rot1_cert.2.2.2
    change |((rotTable 1).2 : ℝ) / (trigScale : ℝ) - Real.sin ((44939095 : ℝ) / 10000000)| ≤ 2 / (trigScale : ℝ)
    push_cast at hlo hhi; rw [sub_div] at hlo; rw [add_div] at hhi; rw [abs_le]
    constructor <;> linarith
  have hbnd : ∀ k ≤ 36, |(rotTable k).1| ≤ trigScale ∧ |(rotTable k).2| ≤ trigScale := fun k hk => by
    have h := List.all_eq_true.mp rotTable_step_cert.1 k (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  have hstep : ∀ k < 36,
      |(rotTable (k + 1)).1 * trigScale - ((rotTable k).1 * (rotTable 1).1 - (rotTable k).2 * (rotTable 1).2)| ≤ 2 * trigScale ∧
      |(rotTable (k + 1)).2 * trigScale - ((rotTable k).2 * (rotTable 1).1 + (rotTable k).1 * (rotTable 1).2)| ≤ 2 * trigScale := fun k hk => by
    have h := List.all_eq_true.mp rotTable_step_cert.2 k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  have herr := (coord_err_of_euclid2 (rotation_table_error_bound rotTable freqX0 36 (by decide) h1c h1s hbnd hstep j hj)).2
  have hle := (abs_le.mp herr).1
  push_cast; linarith [show ((rotTable j).2 : ℝ) / (trigScale : ℝ) + 9 * (j : ℝ) / (trigScale : ℝ) =
    (((rotTable j).2 : ℝ) + 9 * (j : ℝ)) / (trigScale : ℝ) by ring]

private theorem capInt_sq_cert :
    ((List.range 36).all fun i =>
      let j : Int := (i + 1 : Nat)
      let sh : Int := (rotTable (i + 1)).2 + 9 * j
      let c : Int := capInt (i + 1)
      let lhsNum : Int := (100000000 - 2 * 41075343) * j * 44939095 * trigScale + 2 * 41075343 * sh * 10000000
      let lhsDen : Int := 100000000 * j * 44939095 * trigScale
      decide (0 ≤ c) && decide (lhsNum * (capScale * capScale) ≤ c * c * lhsDen)) = true := by
  decide +kernel

theorem cap_bound_at (j : Nat) (hj1 : 1 ≤ j) (hj36 : j ≤ 36) :
    0 ≤ (capInt j : ℝ) / (capScale : ℝ) ∧
    1 - 2 * targetM + 2 * targetM * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) ≤
      ((capInt j : ℝ) / (capScale : ℝ)) ^ 2 := by
  have h := List.all_eq_true.mp capInt_sq_cert (j - 1) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, show j - 1 + 1 = j by omega] at h
  have hcs : (0 : ℝ) < (capScale : ℝ) := by norm_num [capScale]
  have hts : (0 : ℝ) < (trigScale : ℝ) := by norm_num [trigScale]
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hsin := rotTable_sin_le j hj36
  refine ⟨div_nonneg (by exact_mod_cast h.1) hcs.le, ?_⟩
  have h1 : 1 - 2 * targetM + 2 * targetM * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) ≤
      1 - 2 * targetM + 2 * targetM * ((((rotTable j).2 + 9 * (j : Int) : Int) : ℝ) / (trigScale : ℝ)) / ((j : ℝ) * freqX0) := by
    have hcoef : 0 ≤ 2 * targetM / ((j : ℝ) * freqX0) := div_nonneg (by linarith [targetM_pos]) (mul_pos hjpos freqX0_pos).le
    have := mul_le_mul_of_nonneg_left hsin hcoef
    linarith [show 2 * targetM / ((j : ℝ) * freqX0) * Real.sin ((j : ℝ) * freqX0) = 2 * targetM * Real.sin ((j : ℝ) * freqX0) / ((j : ℝ) * freqX0) by ring,
              show 2 * targetM / ((j : ℝ) * freqX0) * ((((rotTable j).2 + 9 * (j : Int) : Int) : ℝ) / (trigScale : ℝ)) =
                   2 * targetM * ((((rotTable j).2 + 9 * (j : Int) : Int) : ℝ) / (trigScale : ℝ)) / ((j : ℝ) * freqX0) by ring]
  refine le_trans h1 ?_
  have h2 : (((100000000 - 2 * 41075343) * (j : Int) * 44939095 * trigScale + 2 * 41075343 * ((rotTable j).2 + 9 * (j : Int)) * 10000000 : Int) : ℝ) *
      ((capScale : ℝ) * (capScale : ℝ)) ≤ ((capInt j : ℝ) * (capInt j : ℝ)) * ((100000000 * (j : Int) * 44939095 * trigScale : Int) : ℝ) := by
    exact_mod_cast h.2
  have hden_pos : (0 : ℝ) < (100000000 : ℝ) * (j : ℝ) * 44939095 * (trigScale : ℝ) := by positivity
  unfold targetM freqX0
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hcs)]
  have heq : (1 - 2 * ((41075343 : ℝ) / 100000000) +
      2 * ((41075343 : ℝ) / 100000000) * ((((rotTable j).2 + 9 * (j : Int) : Int) : ℝ) / (trigScale : ℝ)) / ((j : ℝ) * (44939095 / 10000000))) *
      ((100000000 : ℝ) * (j : ℝ) * 44939095 * (trigScale : ℝ)) =
      (((100000000 - 2 * 41075343) * (j : Int) * 44939095 * trigScale + 2 * 41075343 * ((rotTable j).2 + 9 * (j : Int)) * 10000000 : Int) : ℝ) := by
    push_cast; field_simp [hjpos.ne', hts.ne']; ring
  have hden_eq : ((100000000 * (j : Int) * 44939095 * trigScale : Int) : ℝ) =
      (100000000 : ℝ) * (j : ℝ) * 44939095 * (trigScale : ℝ) := by push_cast; ring
  rw [hden_eq, ← sq, ← sq, ← heq] at h2
  exact le_of_mul_le_mul_right (by linarith) hden_pos

noncomputable def deltaHi : ℝ :=
  (((100000000 - 2 * 41075343) * 44939095 * trigScale + 2 * 41075343 * ((rotTable 1).2 + 9) * 10000000 : Int) : ℝ) /
  ((100000000 * 44939095 * trigScale : Int) : ℝ)

theorem delta_le_deltaHi :
    1 - 2 * targetM + 2 * targetM * Real.sin freqX0 / freqX0 ≤ deltaHi := by
  have hsin := rotTable_sin_le 1 (by omega)
  simp only [Nat.cast_one, one_mul, mul_one] at hsin
  unfold targetM freqX0 deltaHi
  have hts : (0 : ℝ) < (trigScale : ℝ) := by norm_num [trigScale]
  have hden : (0 : ℝ) < ((100000000 * 44939095 * trigScale : Int) : ℝ) := by push_cast; positivity
  rw [le_div_iff₀ hden]
  have hmul : 2 * ((41075343 : ℝ) / 100000000) / (44939095 / 10000000) * Real.sin ((44939095 : ℝ) / 10000000) ≤
      2 * ((41075343 : ℝ) / 100000000) / (44939095 / 10000000) * ((((rotTable 1).2 + 9 : Int) : ℝ) / (trigScale : ℝ)) :=
    mul_le_mul_of_nonneg_left hsin (by positivity)
  have hsimp : (1 - 2 * ((41075343 : ℝ) / 100000000) +
      2 * ((41075343 : ℝ) / 100000000) * ((((rotTable 1).2 + 9 : Int) : ℝ) / (trigScale : ℝ)) / (44939095 / 10000000)) *
      ((100000000 * 44939095 * trigScale : Int) : ℝ) =
      (((100000000 - 2 * 41075343) * 44939095 * trigScale + 2 * 41075343 * ((rotTable 1).2 + 9) * 10000000 : Int) : ℝ) := by
    push_cast; field_simp [hts.ne']; ring
  have h1 : 1 - 2 * ((41075343 : ℝ) / 100000000) +
      2 * ((41075343 : ℝ) / 100000000) * Real.sin ((44939095 : ℝ) / 10000000) / (44939095 / 10000000) ≤
      1 - 2 * ((41075343 : ℝ) / 100000000) +
      2 * ((41075343 : ℝ) / 100000000) * ((((rotTable 1).2 + 9 : Int) : ℝ) / (trigScale : ℝ)) / (44939095 / 10000000) := by
    linarith [hmul,
      show 2 * ((41075343 : ℝ) / 100000000) / (44939095 / 10000000) * Real.sin ((44939095 : ℝ) / 10000000) =
           2 * ((41075343 : ℝ) / 100000000) * Real.sin ((44939095 : ℝ) / 10000000) / (44939095 / 10000000) by ring,
      show 2 * ((41075343 : ℝ) / 100000000) / (44939095 / 10000000) * ((((rotTable 1).2 + 9 : Int) : ℝ) / (trigScale : ℝ)) =
           2 * ((41075343 : ℝ) / 100000000) * ((((rotTable 1).2 + 9 : Int) : ℝ) / (trigScale : ℝ)) / (44939095 / 10000000) by ring]
  have hmul2 := mul_le_mul_of_nonneg_right h1 hden.le
  linarith

end AutocorrelationC1c
