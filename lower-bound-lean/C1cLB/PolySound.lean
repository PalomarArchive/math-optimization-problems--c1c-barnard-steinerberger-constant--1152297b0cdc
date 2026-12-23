module

public import C1cLB.PolyInt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace C1cLB

open Set

noncomputable def evalP (p : List Int) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | c :: cs => (c : ℝ) + x * evalP cs x

lemma evalP_nil (x : ℝ) : evalP [] x = 0 := rfl

lemma evalP_cons (c : Int) (cs : List Int) (x : ℝ) :
    evalP (c :: cs) x = (c : ℝ) + x * evalP cs x := rfl

lemma evalP_pAdd (p q : List Int) (x : ℝ) :
    evalP (pAdd p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp [pAdd, evalP]
  | cons a ps ih =>
    cases q with
    | nil => simp [pAdd, evalP]
    | cons b qs =>
      simp only [pAdd, evalP, Int.cast_add]
      rw [ih qs]
      ring

lemma evalP_pNeg (p : List Int) (x : ℝ) :
    evalP (pNeg p) x = -evalP p x := by
  induction p with
  | nil => simp [pNeg, evalP]
  | cons a ps ih =>
    simp only [pNeg, evalP, Int.cast_neg]
    rw [ih]
    ring

lemma evalP_pSub (p q : List Int) (x : ℝ) :
    evalP (pSub p q) x = evalP p x - evalP q x := by
  rw [pSub, evalP_pAdd, evalP_pNeg]; ring

lemma evalP_pScale (s : Int) (p : List Int) (x : ℝ) :
    evalP (pScale s p) x = (s : ℝ) * evalP p x := by
  induction p with
  | nil => simp [pScale, evalP]
  | cons a ps ih =>
    simp only [pScale, evalP, Int.cast_mul]
    rw [ih]
    ring

lemma evalP_pMul11 (p : List Int) (x : ℝ) :
    evalP (pMul11 p) x = (1 + x) * evalP p x := by
  rw [pMul11, evalP_pAdd, evalP_cons]; push_cast; ring

lemma evalP_pShift1 (p : List Int) (x : ℝ) :
    evalP (pShift1 p) x = evalP p (x + 1) := by
  induction p with
  | nil => simp [pShift1, evalP]
  | cons a ps ih =>
    simp only [pShift1, evalP_pAdd, evalP_cons, evalP_nil, evalP_pMul11, ih]
    ring

lemma evalP_pMulLin (nL nH : Int) (p : List Int) (x : ℝ) :
    evalP (pMulLin nL nH p) x = ((nL : ℝ) + (nH : ℝ) * x) * evalP p x := by
  rw [pMulLin, evalP_pAdd, evalP_pScale, evalP_cons, evalP_pScale]
  push_cast; ring

lemma evalP_pAffineAux_fst (nL nH Dx : Int) (p : List Int) :
    (pAffineAux nL nH Dx p).1 = Dx ^ (p.length - 1) := by
  induction p with
  | nil => simp [pAffineAux]
  | cons c cs ih =>
    cases cs with
    | nil => simp [pAffineAux]
    | cons d ds =>
      simp only [pAffineAux, List.length_cons] at ih ⊢
      rw [ih]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]

lemma evalP_pAffineAux_snd (nL nH Dx : Int) (hDx : (Dx : ℝ) ≠ 0) (p : List Int) (v : ℝ) :
    evalP (pAffineAux nL nH Dx p).2 v =
      (Dx : ℝ) ^ (p.length - 1) * evalP p (((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ)) := by
  induction p with
  | nil => simp [pAffineAux, evalP]
  | cons c cs ih =>
    cases cs with
    | nil => simp [pAffineAux, evalP]
    | cons d ds =>
      have hlen : (d :: ds).length - 1 = ds.length := by simp
      have hlen2 : (c :: d :: ds).length - 1 = ds.length + 1 := by simp
      simp only [pAffineAux]
      rw [evalP_pAdd, evalP_pMulLin, ih, evalP_pAffineAux_fst]
      rw [hlen, hlen2, evalP_cons, evalP_cons]
      simp only [evalP_nil, mul_zero, add_zero, Int.cast_mul, Int.cast_pow]
      rw [pow_succ]
      rw [show evalP (c :: d :: ds) (((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ)) =
        (c : ℝ) + ((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ) *
          ((d : ℝ) + ((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ) *
            evalP ds (((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ))) by rfl]
      field_simp [hDx]

lemma pAffineAux_length_le (nL nH Dx : Int) (p : List Int) :
    (pAffineAux nL nH Dx p).2.length ≤ p.length := by
  induction p with
  | nil => simp [pAffineAux]
  | cons c cs ih =>
    cases cs with
    | nil => simp [pAffineAux]
    | cons d ds =>
      simp only [pAffineAux]
      have hlenAdd : ∀ a b : List Int, (pAdd a b).length ≤ max a.length b.length := by
        intro a; induction a with
        | nil => intro b; simp [pAdd]
        | cons x xs iha =>
          intro b; cases b with
          | nil => simp [pAdd]
          | cons y ys =>
            simp only [pAdd, List.length_cons]
            have := iha ys; omega
      have hlenScale : ∀ (s : Int) (a : List Int), (pScale s a).length = a.length := by
        intro s a; induction a with
        | nil => simp [pScale]
        | cons _ _ ihs => simp [pScale, ihs]
      have hlenMulLin : ∀ a : List Int, (pMulLin nL nH a).length ≤ a.length + 1 := by
        intro a
        unfold pMulLin
        have := hlenAdd (pScale nL a) (0 :: pScale nH a)
        simp only [hlenScale, List.length_cons] at this
        omega
      have h1 := hlenAdd [c * ((pAffineAux nL nH Dx (d :: ds)).1 * Dx)]
        (pMulLin nL nH (pAffineAux nL nH Dx (d :: ds)).2)
      have h2 := hlenMulLin (pAffineAux nL nH Dx (d :: ds)).2
      have hsingle : ([c * ((pAffineAux nL nH Dx (d :: ds)).1 * Dx)] : List Int).length = 1 := rfl
      rw [hsingle] at h1
      have hlen_dd : (d :: ds).length = ds.length + 1 := rfl
      have hlen_cdd : (c :: d :: ds).length = ds.length + 2 := rfl
      rw [hlen_dd] at ih
      rw [hlen_cdd]
      omega

lemma evalP_pAffine (nL nH Dx : Int) (hDx : (Dx : ℝ) ≠ 0) (p : List Int) (v : ℝ) :
    evalP (pAffine nL nH Dx p) v =
      (Dx : ℝ) ^ (p.length - 1) * evalP p (((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ)) :=
  evalP_pAffineAux_snd nL nH Dx hDx p v

lemma evalP_reverse_hom (p : List Int) (z : ℝ) (hz : z ≠ 0) :
    z ^ (p.length - 1) * evalP p.reverse (1 / z) = evalP p z := by
  induction p with
  | nil => simp [evalP]
  | cons a ps ih =>
    cases ps with
    | nil => simp [evalP]
    | cons b qs =>
      have hpow : (a :: b :: qs).length - 1 = qs.length + 1 := by simp
      have hlen2 : (b :: qs).length - 1 = qs.length := by simp
      rw [hpow, List.reverse_cons, evalP_cons]
      have happend : ∀ (l : List Int) (c : Int) (x : ℝ),
          evalP (l ++ [c]) x = evalP l x + (c : ℝ) * x ^ l.length := by
        intro l c x
        induction l with
        | nil => simp [evalP]
        | cons u us ihu =>
          simp only [List.cons_append, evalP_cons, List.length_cons, ihu, pow_succ]
          ring
      rw [happend, List.length_reverse]
      have hqlen : (b :: qs).length = qs.length + 1 := rfl
      rw [hqlen]
      have hz' : z ^ (qs.length + 1) * evalP (b :: qs).reverse (1 / z) =
          z * (z ^ qs.length * evalP (b :: qs).reverse (1 / z)) := by rw [pow_succ]; ring
      rw [mul_add, hz', ← hlen2, ih, hlen2]
      have hpow_z : z ^ (qs.length + 1) * (1 / z) ^ (qs.length + 1) = 1 := by
        rw [← mul_pow, mul_one_div_cancel hz, one_pow]
      have hterm : z ^ (qs.length + 1) * ((a : ℝ) * (1 / z) ^ (qs.length + 1)) = (a : ℝ) := by
        calc z ^ (qs.length + 1) * ((a : ℝ) * (1 / z) ^ (qs.length + 1))
            = (a : ℝ) * (z ^ (qs.length + 1) * (1 / z) ^ (qs.length + 1)) := by ring
          _ = (a : ℝ) * 1 := by rw [hpow_z]
          _ = (a : ℝ) := mul_one _
      rw [hterm, add_comm]

lemma evalP_reverse_inv (p : List Int) (z : ℝ) (hz : z ≠ 0) :
    z ^ (p.length - 1) * evalP p (1 / z) = evalP p.reverse z := by
  have h := evalP_reverse_hom p.reverse z hz
  rw [List.reverse_reverse, List.length_reverse] at h
  exact h

lemma evalP_nonneg_of_allNonneg (p : List Int) (h : allNonneg p = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalP p x := by
  induction p with
  | nil => simp [evalP]
  | cons a ps ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalP_cons]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    exact add_nonneg ha (mul_nonneg hx (ih h.2))

lemma pAdd_getLast_of_lt (p q : List Int) (h : p.length < q.length) :
    (pAdd p q).getLast? = q.getLast? := by
  induction p generalizing q with
  | nil => simp [pAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp at h
    | cons b qs =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      have hne : pAdd ps qs ≠ [] := by
        intro he
        cases qs with
        | nil => simp at h
        | cons c cs =>
          have : (pAdd ps (c :: cs)).length ≥ 1 := by
            cases ps <;> simp [pAdd]
          rw [he] at this; simp at this
      simp only [pAdd]
      rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_cons_of_ne_nil (by cases qs <;> simp at h ⊢)]
      exact ih qs h

lemma pShift1_length (p : List Int) : (pShift1 p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    have hlenAdd : ∀ x y : List Int, (pAdd x y).length = max x.length y.length := by
      intro x; induction x with
      | nil => intro y; simp [pAdd]
      | cons u us ihu =>
        intro y; cases y with
        | nil => simp [pAdd]
        | cons v vs => simp [pAdd, ihu]
    simp only [pShift1, List.length_cons, pMul11, hlenAdd, ih]
    have hnil : ([] : List Int).length = 0 := rfl
    rw [hnil]; omega

lemma pShift1_getLast (p : List Int) : (pShift1 p).getLast? = p.getLast? := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    cases ps with
    | nil => simp [pShift1, pMul11, pAdd]
    | cons b qs =>
      have hlenAdd : ∀ x y : List Int, (pAdd x y).length = max x.length y.length := by
        intro x; induction x with
        | nil => intro y; simp [pAdd]
        | cons u us ihu =>
          intro y; cases y with
          | nil => simp [pAdd]
          | cons v vs => simp [pAdd, ihu]
      have hs_len : (pShift1 (b :: qs)).length = qs.length + 1 := by
        rw [pShift1_length]; simp
      have hmul_len : (pMul11 (pShift1 (b :: qs))).length = qs.length + 2 := by
        simp [pMul11, hlenAdd, hs_len]
      have hstep : pShift1 (a :: b :: qs) = pAdd [a] (pMul11 (pShift1 (b :: qs))) := rfl
      rw [hstep]
      rw [pAdd_getLast_of_lt [a] (pMul11 (pShift1 (b :: qs))) (by rw [hmul_len]; simp)]
      rw [pMul11, pAdd_getLast_of_lt (pShift1 (b :: qs)) (0 :: pShift1 (b :: qs)) (by simp [hs_len])]
      rw [List.getLast?_cons_of_ne_nil (by intro h; have := congrArg List.length h; simp [hs_len] at this)]
      rw [List.getLast?_cons_of_ne_nil (by simp)]
      exact ih

lemma getLast_nonneg_of_allNonneg (p : List Int) (h : allNonneg p = true) {a : Int}
    (hg : p.getLast? = some a) : 0 ≤ a := by
  induction p with
  | nil => simp at hg
  | cons x xs ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hg
      exact hg ▸ h.1
    | cons y ys =>
      rw [List.getLast?_cons_of_ne_nil (by simp)] at hg
      exact ih h.2 hg

theorem mobiusVca_nonneg_on (nL nH Dx : Int) (hDx : 0 < (Dx : ℝ)) (hnH : 0 < (nH : ℝ))
    (p : List Int) (h : allNonneg (pMobiusVca nL nH Dx p) = true)
    {t : ℝ} (htL : (nL : ℝ) / (Dx : ℝ) ≤ t) (htR : t ≤ ((nL : ℝ) + (nH : ℝ)) / (Dx : ℝ)) :
    0 ≤ evalP p t := by
  set q := pAffine nL nH Dx p with hq_def
  set v := ((Dx : ℝ) * t - (nL : ℝ)) / (nH : ℝ) with hv_def
  have hDx_ne : (Dx : ℝ) ≠ 0 := ne_of_gt hDx
  have ht_eq : ((nL : ℝ) + (nH : ℝ) * v) / (Dx : ℝ) = t := by
    rw [hv_def]; field_simp [ne_of_gt hnH, hDx_ne]; ring
  have hq_eq : evalP q v = (Dx : ℝ) ^ (p.length - 1) * evalP p t := by
    rw [hq_def, evalP_pAffine nL nH Dx hDx_ne p v, ht_eq]
  have hpow_pos : 0 < (Dx : ℝ) ^ (p.length - 1) := pow_pos hDx _
  suffices hqv : 0 ≤ evalP q v by
    rw [hq_eq] at hqv
    exact nonneg_of_mul_nonneg_right hqv hpow_pos
  have hv0 : 0 ≤ v := by
    rw [hv_def]
    apply div_nonneg _ hnH.le
    have := (div_le_iff₀ hDx).mp htL; linarith
  have hv1 : v ≤ 1 := by
    rw [hv_def, div_le_one hnH]
    have := (le_div_iff₀ hDx).mp htR; linarith
  rcases eq_or_lt_of_le hv0 with hv_zero | hv_pos
  · rw [← hv_zero]
    cases hq : q with
    | nil => simp [evalP]
    | cons a qs =>
      rw [evalP_cons, zero_mul, add_zero]
      have hgl : q.reverse.getLast? = some a := by
        rw [hq, List.reverse_cons, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      have hgl2 : (pMobiusVca nL nH Dx p).getLast? = some a := by
        rw [pMobiusVca, ← hq_def, pShift1_getLast, hgl]
      exact (by exact_mod_cast (getLast_nonneg_of_allNonneg _ h hgl2) : (0 : ℝ) ≤ (a : ℝ))
  · set y := (1 - v) / v with hy_def
    have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hv1) hv_pos.le
    have h1py_eq : 1 + y = 1 / v := by rw [hy_def]; field_simp [ne_of_gt hv_pos]; ring
    have h1py_pos : 0 < 1 + y := by rw [h1py_eq]; exact div_pos one_pos hv_pos
    have hv_inv : 1 / (1 + y) = v := by rw [h1py_eq]; field_simp [ne_of_gt hv_pos]
    have hid : (1 + y) ^ (q.length - 1) * evalP q v = evalP (pMobiusVca nL nH Dx p) y := by
      rw [pMobiusVca, ← hq_def, evalP_pShift1, show y + 1 = 1 + y by ring,
        ← evalP_reverse_inv q (1 + y) (ne_of_gt h1py_pos), hv_inv]
    have hnn : 0 ≤ evalP (pMobiusVca nL nH Dx p) y := evalP_nonneg_of_allNonneg _ h hy0
    rw [← hid] at hnn
    exact nonneg_of_mul_nonneg_right hnn (pow_pos h1py_pos _)

theorem vcaCheckRec_sound (fuel : Nat) (nL nH Dx : Int) (hDx : 0 < (Dx : ℝ)) (hnH : 0 < (nH : ℝ))
    (p : List Int) (h : vcaCheckRec fuel nL nH Dx p = true)
    {t : ℝ} (htL : (nL : ℝ) / (Dx : ℝ) ≤ t) (htR : t ≤ ((nL : ℝ) + (nH : ℝ)) / (Dx : ℝ)) :
    0 ≤ evalP p t := by
  induction fuel generalizing nL Dx with
  | zero =>
    unfold vcaCheckRec at h
    split_ifs at h with ha
    · exact mobiusVca_nonneg_on nL nH Dx hDx hnH p ha htL htR
  | succ f ih =>
    unfold vcaCheckRec at h
    split_ifs at h with ha
    · exact mobiusVca_nonneg_on nL nH Dx hDx hnH p ha htL htR
    · rw [Bool.and_eq_true] at h
      have h2Dx : 0 < ((2 * Dx : Int) : ℝ) := by push_cast; linarith
      set mid := ((2 * nL + nH : Int) : ℝ) / ((2 * Dx : Int) : ℝ) with hmid
      by_cases htm : t ≤ mid
      · apply ih (2 * nL) (2 * Dx) h2Dx h.1
        · push_cast; have : (nL : ℝ) / (Dx : ℝ) = (2 * (nL : ℝ)) / (2 * (Dx : ℝ)) := by field_simp [ne_of_gt hDx]
          linarith
        · rw [hmid] at htm; push_cast at htm ⊢; exact htm
      · apply ih (2 * nL + nH) (2 * Dx) h2Dx h.2
        · linarith
        · push_cast at htR ⊢
          have : ((nL : ℝ) + (nH : ℝ)) / (Dx : ℝ) = (2 * (nL : ℝ) + (nH : ℝ) + (nH : ℝ)) / (2 * (Dx : ℝ)) := by
            field_simp [ne_of_gt hDx]; ring
          linarith

end C1cLB
