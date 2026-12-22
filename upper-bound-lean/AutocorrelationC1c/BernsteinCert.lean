module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import AutocorrelationC1c.TrigCore

@[expose] public section

namespace AutocorrelationC1c

def evalMono : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => c + t * evalMono cs t

def evalMonoInt (cs : List Int) (t : ℝ) : ℝ :=
  evalMono (cs.map (fun z : Int => (z : ℝ))) t

def evalChebAux : List ℝ → Nat → ℝ → ℝ
  | [], _, _ => 0
  | w :: ws, j, t => w * chebT j t + evalChebAux ws (j + 1) t

def evalCheb (ws : List ℝ) (t : ℝ) : ℝ := evalChebAux ws 0 t

def polyAddInt : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAddInt as bs

def polySubInt : List Int → List Int → List Int
  | [], bs => bs.map (fun b => -b)
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: polySubInt as bs

def polyScaleInt (k : Int) (as : List Int) : List Int := as.map (fun a => k * a)

def polyMulX2Int (as : List Int) : List Int := 0 :: as.map (fun a => 2 * a)

def chebToMonoLoop : List Int → List Int → List Int → List Int → List Int
  | [], _, _, acc => acc
  | w :: ws, prev, cur, acc =>
    let acc' := polyAddInt acc (polyScaleInt w cur)
    let nxt :=
      match prev with
      | [] => 0 :: cur
      | _ => polySubInt (polyMulX2Int cur) prev
    chebToMonoLoop ws cur nxt acc'

def chebToMonoInt (ws : List Int) : List Int :=
  chebToMonoLoop ws [] [1] []

theorem evalMono_polyAddInt (as bs : List Int) (t : ℝ) :
    evalMonoInt (polyAddInt as bs) t = evalMonoInt as t + evalMonoInt bs t := by
  induction as generalizing bs with
  | nil => simp [polyAddInt, evalMonoInt, evalMono]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAddInt, evalMonoInt, evalMono]
    | cons b bs =>
      simp only [polyAddInt, evalMonoInt, List.map_cons, evalMono, Int.cast_add]
      have := ih bs; unfold evalMonoInt at this; rw [this]; ring

theorem evalMono_polySubInt (as bs : List Int) (t : ℝ) :
    evalMonoInt (polySubInt as bs) t = evalMonoInt as t - evalMonoInt bs t := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [polySubInt, evalMonoInt, evalMono]
    | cons b bs ihb =>
      simp only [polySubInt, evalMonoInt, List.map_cons, List.map_nil, evalMono, Int.cast_neg,
        zero_sub] at ihb ⊢
      rw [ihb]; ring
  | cons a as ih =>
    cases bs with
    | nil => simp [polySubInt, evalMonoInt, evalMono]
    | cons b bs =>
      simp only [polySubInt, evalMonoInt, List.map_cons, evalMono, Int.cast_sub]
      have := ih bs; unfold evalMonoInt at this; rw [this]; ring

theorem evalMono_polyScaleInt (k : Int) (as : List Int) (t : ℝ) :
    evalMonoInt (polyScaleInt k as) t = (k : ℝ) * evalMonoInt as t := by
  induction as with
  | nil => simp [polyScaleInt, evalMonoInt, evalMono]
  | cons a as ih =>
    simp only [polyScaleInt, evalMonoInt, List.map_cons, evalMono, Int.cast_mul] at ih ⊢
    rw [ih]; ring

theorem evalMono_polyMulX2Int (as : List Int) (t : ℝ) :
    evalMonoInt (polyMulX2Int as) t = 2 * t * evalMonoInt as t := by
  have hmap : evalMonoInt (as.map (fun a => 2 * a)) t = 2 * evalMonoInt as t := by
    simpa [polyScaleInt] using evalMono_polyScaleInt 2 as t
  simp only [polyMulX2Int, evalMonoInt, List.map_cons, evalMono, Int.cast_zero, zero_add]
  unfold evalMonoInt at hmap; rw [hmap]; ring

private theorem chebToMonoLoop_sound (ws : List Int) (j : Nat) (prev cur acc : List Int) (t : ℝ)
    (hcur_ne : cur ≠ [])
    (hcur : evalMonoInt cur t = chebT j t)
    (hprev : (j = 0 ∧ prev = []) ∨ (∃ k, j = k + 1 ∧ prev ≠ [] ∧ evalMonoInt prev t = chebT k t)) :
    evalMonoInt (chebToMonoLoop ws prev cur acc) t =
      evalMonoInt acc t + evalChebAux (ws.map (fun z : Int => (z : ℝ))) j t := by
  induction ws generalizing j prev cur acc with
  | nil => simp [chebToMonoLoop, evalChebAux]
  | cons w ws ih =>
    simp only [chebToMonoLoop, List.map_cons, evalChebAux]
    have hacc : evalMonoInt (polyAddInt acc (polyScaleInt w cur)) t =
        evalMonoInt acc t + (w : ℝ) * chebT j t := by
      rw [evalMono_polyAddInt, evalMono_polyScaleInt, hcur]
    rcases hprev with ⟨rfl, rfl⟩ | ⟨k, rfl, hne, hp⟩
    · have hnxt : evalMonoInt (0 :: cur) t = chebT 1 t := by
        simp only [evalMonoInt, List.map_cons, evalMono, Int.cast_zero, zero_add]
        unfold evalMonoInt at hcur; rw [hcur]; simp [chebT]
      have hrec := ih 1 cur (0 :: cur) (polyAddInt acc (polyScaleInt w cur))
        (List.cons_ne_nil _ _) hnxt (Or.inr ⟨0, rfl, hcur_ne, hcur⟩)
      rw [hrec, hacc]; ring
    · cases prev with
      | nil => exact absurd rfl hne
      | cons p0 ps =>
        have hnxt_ne : polySubInt (polyMulX2Int cur) (p0 :: ps) ≠ [] := by
          simp [polyMulX2Int, polySubInt]
        have hnxt : evalMonoInt (polySubInt (polyMulX2Int cur) (p0 :: ps)) t = chebT (k + 2) t := by
          rw [evalMono_polySubInt, evalMono_polyMulX2Int, hcur, hp]; rfl
        have hrec := ih (k + 2) cur (polySubInt (polyMulX2Int cur) (p0 :: ps))
          (polyAddInt acc (polyScaleInt w cur)) hnxt_ne hnxt (Or.inr ⟨k + 1, rfl, hcur_ne, hcur⟩)
        rw [hrec, hacc]; ring

theorem chebToMonoInt_sound (ws : List Int) (t : ℝ) :
    evalMonoInt (chebToMonoInt ws) t = evalCheb (ws.map (fun z : Int => (z : ℝ))) t := by
  have h := chebToMonoLoop_sound ws 0 [] [1] [] t (List.cons_ne_nil _ _)
    (by simp [evalMonoInt, evalMono, chebT]) (Or.inl ⟨rfl, rfl⟩)
  simpa [chebToMonoInt, evalCheb, evalMonoInt, evalMono] using h

def polyMulAffInt (p d : Int) (r : List Int) : List Int :=
  polyAddInt (polyScaleInt p r) (0 :: polyScaleInt d r)

theorem evalMono_polyMulAffInt (p d : Int) (r : List Int) (u : ℝ) :
    evalMonoInt (polyMulAffInt p d r) u = ((p : ℝ) + (d : ℝ) * u) * evalMonoInt r u := by
  rw [polyMulAffInt, evalMono_polyAddInt, evalMono_polyScaleInt]
  have hd : evalMonoInt (0 :: polyScaleInt d r) u = u * ((d : ℝ) * evalMonoInt r u) := by
    simp only [evalMonoInt, List.map_cons, evalMono, Int.cast_zero, zero_add]
    have hs := evalMono_polyScaleInt d r u
    unfold evalMonoInt at hs; rw [hs]
  rw [hd]; ring

def monoComposeAffInt (p d q : Int) : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: c1 :: cs =>
    let sub := monoComposeAffInt p d q (c1 :: cs)
    polyAddInt [c * q ^ (cs.length + 1)] (polyMulAffInt p d sub)

theorem monoComposeAffInt_length (p d q : Int) (cs : List Int) :
    (monoComposeAffInt p d q cs).length = cs.length := by
  have hadd_len : ∀ a b : List Int, (polyAddInt a b).length = max a.length b.length := by
    intro a; induction a with
    | nil => intro b; simp [polyAddInt]
    | cons x xs ih =>
      intro b; cases b with
      | nil => simp [polyAddInt]
      | cons y ys => simp [polyAddInt, ih ys, Nat.succ_max_succ]
  match cs with
  | [] => rfl
  | [_] => rfl
  | c :: c1 :: rest =>
    have ih := monoComposeAffInt_length p d q (c1 :: rest)
    simp only [monoComposeAffInt, polyMulAffInt, hadd_len, List.length_cons, List.length_nil,
      polyScaleInt, List.length_map, ih]
    omega

theorem monoComposeAffInt_sound (p d q : Int) (hq : (q : ℝ) ≠ 0) (cs : List Int) (u : ℝ) :
    evalMonoInt (monoComposeAffInt p d q cs) u =
      (q : ℝ) ^ (cs.length - 1) * evalMonoInt cs (((p : ℝ) + (d : ℝ) * u) / (q : ℝ)) := by
  match cs with
  | [] => simp [monoComposeAffInt, evalMonoInt, evalMono]
  | [c] => simp [monoComposeAffInt, evalMonoInt, evalMono]
  | c :: c1 :: rest =>
    have ih := monoComposeAffInt_sound p d q hq (c1 :: rest) u
    simp only [monoComposeAffInt, evalMono_polyAddInt, evalMono_polyMulAffInt, List.length_cons,
      Nat.add_sub_cancel] at ih ⊢
    have hsingle : evalMonoInt [c * q ^ (rest.length + 1)] u = (c : ℝ) * (q : ℝ) ^ (rest.length + 1) := by
      simp [evalMonoInt, evalMono]
    rw [hsingle, ih]
    simp only [evalMonoInt, List.map_cons, evalMono]
    have hqpow : (q : ℝ) ^ (rest.length + 1) = (q : ℝ) * (q : ℝ) ^ rest.length := by
      rw [pow_succ']
    rw [hqpow]
    field_simp [hq]

theorem evalMonoInt_eq_sum (cs : List Int) (u : ℝ) :
    evalMonoInt cs u = ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : Int) : ℝ) * u ^ j := by
  induction cs with
  | nil => simp [evalMonoInt, evalMono]
  | cons c rest ih =>
    simp only [evalMonoInt, List.map_cons, evalMono, List.length_cons] at ih ⊢
    rw [ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, add_comm]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring

def evalBernR (b : List Int) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range b.length, ((b.getD i 0 : Int) : ℝ) *
    ((Nat.choose (b.length - 1) i : Nat) : ℝ) *
    u ^ i * (1 - u) ^ (b.length - 1 - i)

theorem evalBernR_nonneg {b : List Int} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hall : ∀ i : Nat, i < b.length → 0 ≤ b.getD i 0) : 0 ≤ evalBernR b u := by
  unfold evalBernR
  refine Finset.sum_nonneg fun i hi => ?_
  have hbi : (0 : ℝ) ≤ (b.getD i 0 : ℝ) := by exact_mod_cast hall i (Finset.mem_range.mp hi)
  have h1u : 0 ≤ 1 - u := by linarith
  positivity

theorem evalBernR_reverse (b : List Int) (u : ℝ) :
    evalBernR b.reverse u = evalBernR b (1 - u) := by
  cases hb : b with
  | nil => simp [evalBernR]
  | cons b0 bs =>
    set n := bs.length
    have hlen : (b0 :: bs).length = n + 1 := rfl
    have hlenR : (b0 :: bs).reverse.length = n + 1 := by simp [n]
    unfold evalBernR
    rw [hlenR, hlen, Nat.add_sub_cancel]
    conv_lhs => rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hget : (b0 :: bs).reverse.getD (n - i) 0 = (b0 :: bs).getD i 0 := by
      have h1 : n - i < (b0 :: bs).reverse.length := by omega
      have h2 : i < (b0 :: bs).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.getD_some, List.getElem_reverse]
      congr 1; omega
    rw [hget, Nat.choose_symm hi_le]
    have hsub1 : n - (n - i) = i := by omega
    have hsub2 : 1 - (1 - u) = u := by ring
    rw [hsub1, hsub2]; ring

def monoToBernCoeff (lcmC n : Nat) (cs : List Int) (i : Nat) : Int :=
  (List.range (i + 1)).foldl
    (fun acc j => acc + cs.getD j 0 * ((lcmC / Nat.choose n j * Nat.choose i j : Nat) : Int)) 0

def monoToBernScaled (lcmC : Nat) (cs : List Int) : List Int :=
  let n := cs.length - 1
  (List.range cs.length).map (monoToBernCoeff lcmC n cs)

private theorem choose_mul_eq {n k s : Nat} (hk : k ≤ n) (hs : s ≤ k) :
    Nat.choose n k * Nat.choose k s = Nat.choose n s * Nat.choose (n - s) (k - s) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := Nat.choose_mul_factorial_mul_factorial hs
  have h3 := Nat.choose_mul_factorial_mul_factorial (le_trans hs hk)
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hk s)
  have hsub : n - s - (k - s) = n - k := by omega
  rw [hsub] at h4
  have hpos : 0 < Nat.factorial s * Nat.factorial (k - s) * Nat.factorial (n - k) := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hl : Nat.choose n k * Nat.choose k s * (Nat.factorial s * Nat.factorial (k - s) * Nat.factorial (n - k)) =
      (Nat.choose n k * (Nat.choose k s * Nat.factorial s * Nat.factorial (k - s))) * Nat.factorial (n - k) := by ring
  rw [hl, h2, h1]
  have hr : Nat.choose n s * Nat.choose (n - s) (k - s) * (Nat.factorial s * Nat.factorial (k - s) * Nat.factorial (n - k)) =
      Nat.choose n s * Nat.factorial s * (Nat.choose (n - s) (k - s) * Nat.factorial (k - s) * Nat.factorial (n - k)) := by ring
  rw [hr, h4, h3]

private theorem foldl_range_add (f : Nat → Int) (m : Nat) :
    ((List.range m).foldl (fun acc j => acc + f j) 0 : Int) = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

theorem evalBernR_monoToBernScaled (lcmC : Nat) (cs : List Int) (hne : cs ≠ [])
    (hdiv : ∀ j : Nat, j ≤ cs.length - 1 → Nat.choose (cs.length - 1) j ∣ lcmC) (u : ℝ) :
    evalBernR (monoToBernScaled lcmC cs) u = (lcmC : ℝ) * evalMonoInt cs u := by
  set n := cs.length - 1
  have hlen : cs.length = n + 1 := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [n]
  have hblen : (monoToBernScaled lcmC cs).length = n + 1 := by
    simp [monoToBernScaled, hlen]
  rw [evalMonoInt_eq_sum]
  unfold evalBernR
  rw [hblen, Nat.add_sub_cancel]
  have h_lhs :
      ∑ i ∈ Finset.range (n + 1),
        (((monoToBernScaled lcmC cs).getD i 0 : Int) : ℝ) *
          ((Nat.choose n i : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (i + 1),
          (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) *
            ((Nat.choose (n - j) (i - j) : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hget : (monoToBernScaled lcmC cs).getD i 0 = monoToBernCoeff lcmC n cs i := by
      have hi_lt : i < (monoToBernScaled lcmC cs).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
      simp [monoToBernScaled, n]
    rw [hget, monoToBernCoeff, foldl_range_add]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcmul : Nat.choose n i * Nat.choose i j = Nat.choose n j * Nat.choose (n - j) (i - j) :=
      choose_mul_eq hi_le hj_le
    have hdvd : Nat.choose n j ∣ lcmC := hdiv j (le_trans hj_le hi_le)
    have hnat : (lcmC / Nat.choose n j * Nat.choose i j) * Nat.choose n i =
        lcmC * Nat.choose (n - j) (i - j) := by
      calc (lcmC / Nat.choose n j * Nat.choose i j) * Nat.choose n i
          = lcmC / Nat.choose n j * (Nat.choose n i * Nat.choose i j) := by ring
        _ = lcmC / Nat.choose n j * (Nat.choose n j * Nat.choose (n - j) (i - j)) := by rw [hcmul]
        _ = (lcmC / Nat.choose n j * Nat.choose n j) * Nat.choose (n - j) (i - j) := by ring
        _ = lcmC * Nat.choose (n - j) (i - j) := by rw [Nat.div_mul_cancel hdvd]
    have hreal : ((lcmC / Nat.choose n j : Nat) : ℝ) * ((Nat.choose i j : Nat) : ℝ) *
        ((Nat.choose n i : Nat) : ℝ) = (lcmC : ℝ) * ((Nat.choose (n - j) (i - j) : Nat) : ℝ) := by
      exact_mod_cast hnat
    calc ((cs.getD j 0 : Int) : ℝ) *
          (((lcmC / Nat.choose n j : Nat) : ℝ) * ((Nat.choose i j : Nat) : ℝ)) *
          ((Nat.choose n i : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i)
        = ((cs.getD j 0 : Int) : ℝ) *
          (((lcmC / Nat.choose n j : Nat) : ℝ) * ((Nat.choose i j : Nat) : ℝ) * ((Nat.choose n i : Nat) : ℝ)) *
          u ^ i * (1 - u) ^ (n - i) := by ring
      _ = ((cs.getD j 0 : Int) : ℝ) *
          ((lcmC : ℝ) * ((Nat.choose (n - j) (i - j) : Nat) : ℝ)) * u ^ i * (1 - u) ^ (n - i) := by rw [hreal]
      _ = (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) *
          ((Nat.choose (n - j) (i - j) : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i) := by ring
  rw [h_lhs]
  have hswap :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) * ((Nat.choose (n - j) (i - j) : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i) =
      ∑ j ∈ Finset.range (n + 1), (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) * u ^ j *
        (∑ k ∈ Finset.range (n - j + 1), ((Nat.choose (n - j) k : Nat) : ℝ) * u ^ k * (1 - u) ^ ((n - j) - k)) := by
    have h1 : ∀ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (i + 1),
          (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) * ((Nat.choose (n - j) (i - j) : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i) =
        ∑ j ∈ Finset.range (n + 1),
          if j ≤ i then
            (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) * ((Nat.choose (n - j) (i - j) : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i)
          else 0 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mul_sum]
    have hfilt :
        ∑ i ∈ Finset.range (n + 1),
          (if j ≤ i then
            (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) * ((Nat.choose (n - j) (i - j) : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i)
          else 0) =
        ∑ i ∈ Finset.Ico j (n + 1),
          (lcmC : ℝ) * ((cs.getD j 0 : Int) : ℝ) * ((Nat.choose (n - j) (i - j) : Nat) : ℝ) * u ^ i * (1 - u) ^ (n - i) := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt]
    refine Finset.sum_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h
      simp only [Finset.mem_Ico] at hi1 hi2; omega
    · intro k hk; refine ⟨j + k, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hpow : u ^ i = u ^ j * u ^ (i - j) := by rw [← pow_add]; congr 1; omega
      have hsub : n - j - (i - j) = n - i := by omega
      rw [hpow, hsub]; ring
  rw [hswap]
  have hbinom : ∀ j : Nat,
      ∑ k ∈ Finset.range (n - j + 1), ((Nat.choose (n - j) k : Nat) : ℝ) * u ^ k * (1 - u) ^ ((n - j) - k) = 1 := by
    intro j
    have h := add_pow u (1 - u) (n - j)
    rw [show u + (1 - u) = 1 by ring, one_pow] at h
    conv_rhs => rw [h]
    apply Finset.sum_congr rfl
    intro k _; ring
  simp_rw [hbinom, mul_one]
  rw [Finset.mul_sum, hlen]
  apply Finset.sum_congr rfl
  intro j _; ring

def dcPairSum : List Int → List Int
  | [] => []
  | [_] => []
  | a :: b :: rest => (a + b) :: dcPairSum (b :: rest)

theorem dcPairSum_length (row : List Int) :
    (dcPairSum row).length = row.length - 1 := by
  match row with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
    simp only [dcPairSum, List.length_cons, dcPairSum_length (b :: rest)]
    omega

theorem dcPairSum_getElem (row : List Int) (i : Nat) (hi : i + 1 < row.length) :
    (dcPairSum row)[i]'(by rw [dcPairSum_length]; omega) =
      row[i]'(by omega) + row[i + 1]'hi := by
  match row, i with
  | _ :: _ :: _, 0 => rfl
  | _ :: b :: rest, k + 1 =>
    exact dcPairSum_getElem (b :: rest) k (by simpa using hi)

theorem dcPairSum_iter_length (k : Nat) (row : List Int) :
    (dcPairSum^[k] row).length = row.length - k := by
  induction k generalizing row with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, dcPairSum_length]; omega

theorem dcPairSum_getD (row : List Int) (i : Nat) (hi : i + 1 < row.length) :
    (dcPairSum row).getD i 0 = row.getD i 0 + row.getD (i + 1) 0 := by
  have hi_l : i < (dcPairSum row).length := by rw [dcPairSum_length]; omega
  have hi0 : i < row.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_l,
    List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi, Option.getD_some]
  exact dcPairSum_getElem row i hi

theorem dcPairSum_iter_getD (k : Nat) (row : List Int) (i : Nat) (h : i + k < row.length) :
    (dcPairSum^[k] row).getD i 0 =
      ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : Nat) : Int) * row.getD (i + j) 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : i + 1 < (dcPairSum^[k] row).length := by rw [dcPairSum_iter_length]; omega
    rw [dcPairSum_getD (dcPairSum^[k] row) i h1, ih i (by omega), ih (i + 1) (by omega)]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : ∑ x ∈ Finset.range k, ((Nat.choose k (x + 1) : Nat) : Int) * row.getD (i + (x + 1)) 0 +
        ∑ x ∈ Finset.range k, ((Nat.choose k x : Nat) : Int) * row.getD (i + 1 + x) 0 =
        ∑ x ∈ Finset.range k, ((Nat.choose (k + 1) (x + 1) : Nat) : Int) * row.getD (i + (x + 1)) 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hidx : i + 1 + x = i + (x + 1) := by omega
      simp only [hidx, Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]
    rw [show (∑ j ∈ Finset.range (k + 2), ((Nat.choose (k + 1) j : Nat) : Int) * row.getD (i + j) 0) =
        ((Nat.choose (k + 1) 0 : Nat) : Int) * row.getD (i + 0) 0 +
          (∑ x ∈ Finset.range k, ((Nat.choose (k + 1) (x + 1) : Nat) : Int) * row.getD (i + (x + 1)) 0) +
          ((Nat.choose (k + 1) (k + 1) : Nat) : Int) * row.getD (i + (k + 1)) 0 by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring]
    rw [← h0]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero,
      show i + 1 + k = i + (k + 1) by omega]
    ring

theorem dcPairSum_reverse (row : List Int) :
    dcPairSum row.reverse = (dcPairSum row).reverse := by
  refine List.ext_getElem ?_ ?_
  · simp [dcPairSum_length]
  · intro i h1 h2
    have hlen1 : i + 1 < row.reverse.length := by simp [dcPairSum_length] at h1; simp; omega
    have hi' : (dcPairSum row).length - 1 - i + 1 < row.length := by simp [dcPairSum_length] at h1 ⊢; omega
    rw [dcPairSum_getElem row.reverse i hlen1, List.getElem_reverse, List.getElem_reverse,
      List.getElem_reverse, dcPairSum_getElem row _ hi']
    simp only [dcPairSum_length]
    have ha : row.length - 1 - i = (row.length - 1 - 1 - i) + 1 := by simp [dcPairSum_length] at h1; omega
    have hb : row.length - 1 - (i + 1) = row.length - 1 - 1 - i := by omega
    simp only [ha, hb]; ring

theorem dcPairSum_iter_reverse (k : Nat) (row : List Int) :
    dcPairSum^[k] row.reverse = (dcPairSum^[k] row).reverse := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dcPairSum_reverse]

def dcHalvesAux : Nat → List Int → List Int → List Int → List Int × List Int
  | 0, row, accL, accR =>
    match row with
    | [x] => ((x :: accL).reverse, x :: accR)
    | _ => (accL.reverse, accR)
  | k + 1, row, accL, accR =>
    let l := row.headD 0
    let r := row.getLastD 0
    let s : Nat := k + 1
    dcHalvesAux k (dcPairSum row) ((l * (2 ^ s : Int)) :: accL) ((r * (2 ^ s : Int)) :: accR)

def dcHalves (row : List Int) : List Int × List Int :=
  dcHalvesAux (row.length - 1) row [] []

private theorem dcHalvesAux_spec (k : Nat) (row accL accR : List Int) (hlen : row.length = k + 1) :
    dcHalvesAux k row accL accR =
      (accL.reverse ++ (List.range (k + 1)).map (fun j =>
          (dcPairSum^[j] row).headD 0 * (2 ^ (k - j) : Int)),
       ((List.range (k + 1)).map (fun j =>
          (dcPairSum^[j] row).getLastD 0 * (2 ^ (k - j) : Int))).reverse ++ accR) := by
  induction k generalizing row accL accR with
  | zero =>
    cases row with
    | nil => simp at hlen
    | cons x rest =>
      cases rest with
      | nil => simp [dcHalvesAux]
      | cons _ _ => simp at hlen
  | succ k ih =>
    have hlen' : (dcPairSum row).length = k + 1 := by rw [dcPairSum_length, hlen]; omega
    simp only [dcHalvesAux]
    rw [ih (dcPairSum row) _ _ hlen']
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons]
      simp only [Function.iterate_zero_apply, Nat.sub_zero, List.map_map]
      congr 2; apply List.map_congr_left
      intro j _
      simp [Function.comp, Function.iterate_succ_apply, Nat.succ_sub_succ]
    · dsimp only
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      simp only [Function.iterate_zero_apply, Nat.sub_zero, List.map_map]
      congr 3; funext j
      simp [Function.comp, Function.iterate_succ_apply, Nat.succ_sub_succ]

theorem dcHalves_fst_eq (row : List Int) (hne : row ≠ []) :
    (dcHalves row).1 = (List.range row.length).map (fun j =>
      (dcPairSum^[j] row).headD 0 * (2 ^ (row.length - 1 - j) : Int)) := by
  have hlen : row.length = (row.length - 1) + 1 := by cases row <;> simp_all
  have h := dcHalvesAux_spec (row.length - 1) row [] [] hlen
  unfold dcHalves; rw [h]; simp only [List.reverse_nil, List.nil_append, ← hlen]

theorem dcHalves_snd_eq_reverse_fst (row : List Int) (hne : row ≠ []) :
    (dcHalves row).2 = (dcHalves row.reverse).1.reverse := by
  have hlen : row.length = (row.length - 1) + 1 := by cases row <;> simp_all
  have h := dcHalvesAux_spec (row.length - 1) row [] [] hlen
  have hrev := dcHalves_fst_eq row.reverse (by simp [hne])
  rw [hrev]; unfold dcHalves; rw [h]; simp only [List.append_nil, List.length_reverse, ← hlen]
  congr 1; apply List.map_congr_left
  intro j hj
  rw [dcPairSum_iter_reverse]
  have hj_lt : j < row.length := by rw [List.mem_range] at hj; omega
  have hne_j : dcPairSum^[j] row ≠ [] := by
    intro heq
    have hlj := dcPairSum_iter_length j row
    rw [heq] at hlj; simp at hlj; omega
  cases hrowj : dcPairSum^[j] row with
  | nil => exact absurd hrowj hne_j
  | cons a rest =>
    have hhd : (a :: rest).reverse.headD 0 = (a :: rest).getLastD 0 := by
      cases hlast : (a :: rest).reverse with
      | nil => simp at hlast
      | cons z zs =>
        have hgl : (a :: rest).getLast (List.cons_ne_nil _ _) = z := by
          have := congrArg List.head? hlast
          rw [List.head?_reverse] at this
          simpa [List.getLast?_eq_some_getLast] using this
        simp [List.getLastD, hgl]
    rw [hhd]

theorem evalBernR_dcHalves_fst (row : List Int) (hne : row ≠ []) (v : ℝ) :
    evalBernR (dcHalves row).1 v = (2 : ℝ) ^ (row.length - 1) * evalBernR row (v / 2) := by
  set n := row.length - 1
  have hlen : row.length = n + 1 := by cases row <;> simp_all [n]
  have hfst := dcHalves_fst_eq row hne
  have hflen : (dcHalves row).1.length = n + 1 := by rw [hfst]; simp [hlen]
  unfold evalBernR
  rw [hflen, hlen, Nat.add_sub_cancel]
  have hstep1 :
      ∑ k ∈ Finset.range (n + 1),
        (((dcHalves row).1.getD k 0 : Int) : ℝ) * ((Nat.choose n k : Nat) : ℝ) * v ^ k * (1 - v) ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (2 : ℝ) ^ (n - k) * ((row.getD j 0 : Int) : ℝ) *
          ((Nat.choose n j : Nat) : ℝ) * ((Nat.choose (n - j) (k - j) : Nat) : ℝ) *
          v ^ k * (1 - v) ^ (n - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hget : (dcHalves row).1.getD k 0 = (dcPairSum^[k] row).headD 0 * (2 ^ (n - k) : Int) := by
      have hk_lt : k < (dcHalves row).1.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
      simp [hfst, hlen]
    have hhd : (dcPairSum^[k] row).headD 0 =
        ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : Nat) : Int) * row.getD j 0 := by
      have hhd_eq : (dcPairSum^[k] row).headD 0 = (dcPairSum^[k] row).getD 0 0 := by
        cases dcPairSum^[k] row <;> rfl
      rw [hhd_eq, dcPairSum_iter_getD k row 0 (by omega)]
      simp only [Nat.zero_add]
    rw [hget, hhd]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcmul : ((Nat.choose k j : Nat) : ℝ) * ((Nat.choose n k : Nat) : ℝ) =
        ((Nat.choose n j : Nat) : ℝ) * ((Nat.choose (n - j) (k - j) : Nat) : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact choose_mul_eq hk_le hj_le)
    calc ((Nat.choose k j : Nat) : ℝ) * ((row.getD j 0 : Int) : ℝ) * (2 : ℝ) ^ (n - k) *
          ((Nat.choose n k : Nat) : ℝ) * v ^ k * (1 - v) ^ (n - k)
        = (2 : ℝ) ^ (n - k) * ((row.getD j 0 : Int) : ℝ) *
          (((Nat.choose k j : Nat) : ℝ) * ((Nat.choose n k : Nat) : ℝ)) * v ^ k * (1 - v) ^ (n - k) := by ring
      _ = (2 : ℝ) ^ (n - k) * ((row.getD j 0 : Int) : ℝ) *
          (((Nat.choose n j : Nat) : ℝ) * ((Nat.choose (n - j) (k - j) : Nat) : ℝ)) * v ^ k * (1 - v) ^ (n - k) := by rw [hcmul]
      _ = (2 : ℝ) ^ (n - k) * ((row.getD j 0 : Int) : ℝ) *
          ((Nat.choose n j : Nat) : ℝ) * ((Nat.choose (n - j) (k - j) : Nat) : ℝ) * v ^ k * (1 - v) ^ (n - k) := by ring
  rw [hstep1, Finset.mul_sum]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (k + 1),
        (2 : ℝ) ^ (n - k) * ((row.getD j 0 : Int) : ℝ) *
          ((Nat.choose n j : Nat) : ℝ) * ((Nat.choose (n - j) (k - j) : Nat) : ℝ) * v ^ k * (1 - v) ^ (n - k) =
      ∑ j ∈ Finset.range (n + 1),
        if j ≤ k then
          (2 : ℝ) ^ (n - k) * ((row.getD j 0 : Int) : ℝ) *
            ((Nat.choose n j : Nat) : ℝ) * ((Nat.choose (n - j) (k - j) : Nat) : ℝ) * v ^ k * (1 - v) ^ (n - k)
        else 0 := by
    intro k hk; simp only [Finset.mem_range] at hk; rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt :
      ∑ k ∈ Finset.range (n + 1),
        (if j ≤ k then
          (2 : ℝ) ^ (n - k) * ((row.getD j 0 : Int) : ℝ) *
            ((Nat.choose n j : Nat) : ℝ) * ((Nat.choose (n - j) (k - j) : Nat) : ℝ) * v ^ k * (1 - v) ^ (n - k)
        else 0) =
      ∑ m ∈ Finset.range (n - j + 1),
        ((row.getD j 0 : Int) : ℝ) * ((Nat.choose n j : Nat) : ℝ) * v ^ j *
          (((Nat.choose (n - j) m : Nat) : ℝ) * v ^ m * (2 * (1 - v)) ^ ((n - j) - m)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_filter] at hk1 hk2; omega
    · intro m hm; refine ⟨j + m, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hpow : v ^ k = v ^ j * v ^ (k - j) := by rw [← pow_add]; congr 1; omega
      have hsub : n - j - (k - j) = n - k := by omega
      rw [hpow, hsub, mul_pow]; ring
  rw [hfilt, ← Finset.mul_sum]
  have hbinom :
      ∑ m ∈ Finset.range (n - j + 1),
        ((Nat.choose (n - j) m : Nat) : ℝ) * v ^ m * (2 * (1 - v)) ^ ((n - j) - m) =
      (2 - v) ^ (n - j) := by
    have h := add_pow v (2 * (1 - v)) (n - j)
    rw [show v + 2 * (1 - v) = 2 - v by ring] at h
    conv_rhs => rw [h]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hbinom]
  have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ j * (2 : ℝ) ^ (n - j) := by rw [← pow_add]; congr 1; omega
  have hdiv1 : (2 : ℝ) ^ j * (v / 2) ^ j = v ^ j := by rw [← mul_pow]; ring
  have hdiv2 : (2 : ℝ) ^ (n - j) * (1 - v / 2) ^ (n - j) = (2 - v) ^ (n - j) := by rw [← mul_pow]; ring
  calc ((row.getD j 0 : Int) : ℝ) * ((Nat.choose n j : Nat) : ℝ) * v ^ j * (2 - v) ^ (n - j)
      = ((row.getD j 0 : Int) : ℝ) * ((Nat.choose n j : Nat) : ℝ) *
          ((2 : ℝ) ^ j * (v / 2) ^ j) * ((2 : ℝ) ^ (n - j) * (1 - v / 2) ^ (n - j)) := by rw [hdiv1, hdiv2]
    _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ (n - j)) *
          (((row.getD j 0 : Int) : ℝ) * ((Nat.choose n j : Nat) : ℝ) * (v / 2) ^ j * (1 - v / 2) ^ (n - j)) := by ring
    _ = (2 : ℝ) ^ n *
          (((row.getD j 0 : Int) : ℝ) * ((Nat.choose n j : Nat) : ℝ) * (v / 2) ^ j * (1 - v / 2) ^ (n - j)) := by rw [← hpow2]

theorem evalBernR_dcHalves_snd (row : List Int) (hne : row ≠ []) (v : ℝ) :
    evalBernR (dcHalves row).2 v = (2 : ℝ) ^ (row.length - 1) * evalBernR row ((1 + v) / 2) := by
  rw [dcHalves_snd_eq_reverse_fst row hne, evalBernR_reverse,
    evalBernR_dcHalves_fst row.reverse (by simp [hne]), List.length_reverse, evalBernR_reverse]
  congr 2; ring

def checkBernInt : Nat → List Int → Bool
  | 0, row => row.all (fun z => decide (0 ≤ z))
  | fuel + 1, row =>
    if row.all (fun z => decide (0 ≤ z)) then true
    else
      if decide (row.headD (-1) < 0) || decide (row.getLastD (-1) < 0) then false
      else
        let h := dcHalves row
        checkBernInt fuel h.1 && checkBernInt fuel h.2

theorem checkBernInt_sound (fuel : Nat) (row : List Int) (hne : row ≠ [])
    (hok : checkBernInt fuel row = true) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalBernR row u := by
  induction fuel generalizing row u with
  | zero =>
    simp only [checkBernInt, List.all_eq_true, decide_eq_true_eq] at hok
    exact evalBernR_nonneg hu0 hu1 fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hok (row[i]'hi) (List.getElem_mem hi)
  | succ fuel ih =>
    unfold checkBernInt at hok
    by_cases hall : row.all (fun z => decide (0 ≤ z)) = true
    · simp only [List.all_eq_true, decide_eq_true_eq] at hall
      exact evalBernR_nonneg hu0 hu1 fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hall (row[i]'hi) (List.getElem_mem hi)
    · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hneg : (decide (row.headD (-1) < 0) || decide (row.getLastD (-1) < 0)) = true
      · simp only [hneg, ↓reduceIte] at hok; cases hok
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        have h1ne : (dcHalves row).1 ≠ [] := by
          rw [dcHalves_fst_eq row hne]; simp [hne]
        have h2ne : (dcHalves row).2 ≠ [] := by
          rw [dcHalves_snd_eq_reverse_fst row hne, List.reverse_ne_nil_iff, dcHalves_fst_eq row.reverse (by simp [hne])]
          simp [hne]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (row.length - 1) := by positivity
        by_cases hmid : u ≤ 1 / 2
        · have hv := ih (dcHalves row).1 h1ne hok.1 (u := 2 * u) (by linarith) (by linarith)
          rw [evalBernR_dcHalves_fst row hne, show 2 * u / 2 = u by ring] at hv
          exact nonneg_of_mul_nonneg_right hv hpow_pos
        · have hv := ih (dcHalves row).2 h2ne hok.2 (u := 2 * u - 1) (by linarith) (by linarith)
          rw [evalBernR_dcHalves_snd row hne, show (1 + (2 * u - 1)) / 2 = u by ring] at hv
          exact nonneg_of_mul_nonneg_right hv hpow_pos

def checkMonoOnInterval (lcmC fuel : Nat) (p d q : Int) (cs : List Int) : Bool :=
  !cs.isEmpty && decide (0 < q) && decide (0 < d) &&
    checkBernInt fuel (monoToBernScaled lcmC (monoComposeAffInt p d q cs))

theorem checkMonoOnInterval_sound (lcmC fuel : Nat) (p d q : Int) (cs : List Int)
    (hlcm : 0 < lcmC)
    (hdiv : ∀ j : Nat, j ≤ cs.length - 1 → Nat.choose (cs.length - 1) j ∣ lcmC)
    (hok : checkMonoOnInterval lcmC fuel p d q cs = true)
    {t : ℝ} (ht_lo : (p : ℝ) / (q : ℝ) ≤ t) (ht_hi : t ≤ ((p : ℝ) + (d : ℝ)) / (q : ℝ)) :
    0 ≤ evalMonoInt cs t := by
  unfold checkMonoOnInterval at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hne, hq_pos⟩, hd_pos⟩, hbern⟩ := hok
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let u : ℝ := (t * (q : ℝ) - (p : ℝ)) / (d : ℝ)
  have hu0 : 0 ≤ u := by
    dsimp only [u]; rw [div_nonneg_iff]; left
    exact ⟨by nlinarith [(div_le_iff₀ hqR).mp ht_lo], hdR.le⟩
  have hu1 : u ≤ 1 := by
    dsimp only [u]; rw [div_le_one hdR]
    nlinarith [(le_div_iff₀ hqR).mp ht_hi]
  have ht_eq : ((p : ℝ) + (d : ℝ) * u) / (q : ℝ) = t := by
    dsimp only [u]; field_simp [hdR.ne', hqR.ne']; ring
  set aff := monoComposeAffInt p d q cs
  have haff_len : aff.length = cs.length := monoComposeAffInt_length p d q cs
  have haff_ne : aff ≠ [] := by intro h; rw [h] at haff_len; exact hne (List.eq_nil_of_length_eq_zero haff_len.symm)
  have hb_ne : monoToBernScaled lcmC aff ≠ [] := by
    unfold monoToBernScaled; simp [haff_len, List.length_eq_zero_iff, hne]
  have hb_nn := checkBernInt_sound fuel (monoToBernScaled lcmC aff) hb_ne hbern hu0 hu1
  have hdiv' : ∀ j : Nat, j ≤ aff.length - 1 → Nat.choose (aff.length - 1) j ∣ lcmC := by
    rw [haff_len]; exact hdiv
  rw [evalBernR_monoToBernScaled lcmC aff haff_ne hdiv' u,
      monoComposeAffInt_sound p d q hqR.ne' cs u, ht_eq] at hb_nn
  have hpos : (0 : ℝ) < (lcmC : ℝ) * (q : ℝ) ^ (cs.length - 1) := by positivity
  rw [← mul_assoc] at hb_nn
  exact nonneg_of_mul_nonneg_right hb_nn hpos

end AutocorrelationC1c
