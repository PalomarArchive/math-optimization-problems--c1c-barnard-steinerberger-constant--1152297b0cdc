module

public import C1cLB.JumpBridge
public import C1cLB.FastOps
public import C1cLB.CertPieceCheck
public import C1cLB.CertLeftCum
public import C1cLB.CertRightCum
public import C1cLB.CertLagAll
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set

namespace C1cLB


def AdmissibleC1c (C : ℝ) : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ x, 0 ≤ f x) →
    Integrable f volume →
    (∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x => f x * f (x + t)) volume) →
    ∃ t ∈ Icc (0 : ℝ) 1, ∫ x, f x * f (x + t) ≤ C * (∫ x, f x) ^ 2


noncomputable def fL (x : ℝ) : ℝ :=
  (allBreakPts.map (fun pt =>
    evalTpLeft 0 (mulFact (jumpPolyAt pt)) ((xDen : ℝ) * x - (pt : ℝ)))).sum /
  scalePieceReal

noncomputable def fR (x : ℝ) : ℝ :=
  (allBreakPts.map (fun pt =>
    evalTpRight 0 (mulFact (jumpPolyAt pt)) ((pt : ℝ) - (xDen : ℝ) * x))).sum /
  scalePieceReal

noncomputable def isBreakPtReal (x : ℝ) : Prop :=
  ∃ pt ∈ allBreakPts, (xDen : ℝ) * x = (pt : ℝ)

noncomputable def fWitness (x : ℝ) : ℝ :=
  haveI := Classical.propDecidable
  if isBreakPtReal x then 0 else fL x

noncomputable def pieceSum (x : ℝ) : ℝ :=
  (allPieces.map (fun pc =>
    Set.indicator (Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)))
      (fun y => evalP (pieceToU pc.2.2) ((xDen : ℝ) * y - (pc.1 : ℝ)) / scalePieceReal) x)).sum


private lemma mem_insertSortedUnique {x y : Int} {l : List Int} :
    x ∈ insertSortedUnique y l ↔ x = y ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSortedUnique]
  | cons z zs ih =>
    simp only [insertSortedUnique]
    split_ifs with hlt heq
    · simp [List.mem_cons]
    · simp only [beq_iff_eq] at heq
      subst heq
      simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_foldl_insertSortedUnique_pair {x : Int} {acc : List Int}
    {pcs : List (Int × Int × List Int)} :
    x ∈ pcs.foldl (fun a pc => insertSortedUnique pc.2.1 (insertSortedUnique pc.1 a)) acc ↔
      x ∈ acc ∨ ∃ pc ∈ pcs, x = pc.1 ∨ x = pc.2.1 := by
  induction pcs generalizing acc with
  | nil => simp
  | cons pc rest ih =>
    simp only [List.foldl_cons, ih, mem_insertSortedUnique, List.mem_cons]
    constructor
    · rintro ((rfl | rfl | ha) | ⟨q, hq, hqx⟩)
      · exact Or.inr ⟨pc, Or.inl rfl, Or.inr rfl⟩
      · exact Or.inr ⟨pc, Or.inl rfl, Or.inl rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨q, Or.inr hq, hqx⟩
    · rintro (ha | ⟨q, rfl | hq, rfl | rfl⟩)
      · exact Or.inl (Or.inr (Or.inr ha))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨q, hq, Or.inl rfl⟩
      · exact Or.inr ⟨q, hq, Or.inr rfl⟩

private lemma mem_allBreakPts_iff {x : Int} :
    x ∈ allBreakPts ↔ ∃ pc ∈ allPieces, x = pc.1 ∨ x = pc.2.1 := by
  unfold allBreakPts
  simpa using mem_foldl_insertSortedUnique_pair (x := x) (acc := []) (pcs := allPieces)

private lemma pieces_ordered_facts :
    (∀ p ∈ allPieces, p.1 < p.2.1) ∧
    allPieces.Pairwise (fun p1 p2 => p1.2.1 ≤ p2.1) := by
  have aux : ∀ (l : List (Int × Int × List Int)), checkPiecesOrderedAux l = true →
      (∀ p ∈ l, p.1 < p.2.1) ∧ l.Pairwise (fun p1 p2 => p1.2.1 ≤ p2.1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil =>
        simp only [checkPiecesOrderedAux, decide_eq_true_eq] at hl
        exact ⟨by simpa using hl, List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil⟩
      | cons b bs =>
        simp only [checkPiecesOrderedAux, Bool.and_eq_true, decide_eq_true_eq] at hl
        have ⟨hlt, hp⟩ := ih hl.2
        refine ⟨?_, ?_⟩
        · intro p hm
          rcases List.mem_cons.mp hm with rfl | hr
          · exact hl.1.1
          · exact hlt p hr
        · refine List.Pairwise.cons ?_ hp
          intro p hm
          rcases List.mem_cons.mp hm with rfl | hr
          · exact hl.1.2
          · have hbp := (List.pairwise_cons.mp hp).1 p hr
            have hblt := hlt b (List.mem_cons_self ..)
            omega
  exact aux allPieces pieces_ordered_ok

private lemma piece_endpoints_lt {pc : Int × Int × List Int} (hpc : pc ∈ allPieces) :
    pc.1 < pc.2.1 :=
  pieces_ordered_facts.1 pc hpc

private lemma pieces_pairwise_disjoint_int {p1 p2 : Int × Int × List Int}
    (h1 : p1 ∈ allPieces) (h2 : p2 ∈ allPieces) :
    p1.2.1 ≤ p2.1 ∨ p2.2.1 ≤ p1.1 ∨ p1 = p2 := by
  have aux : ∀ (l : List (Int × Int × List Int)),
      l.Pairwise (fun a b => a.2.1 ≤ b.1) →
      ∀ p ∈ l, ∀ r ∈ l, p.2.1 ≤ r.1 ∨ r.2.1 ≤ p.1 ∨ p = r := by
    intro l hpw
    induction l with
    | nil => intro _ hm; simp at hm
    | cons a rest ih =>
      rw [List.pairwise_cons] at hpw
      intro p hp r hr
      rcases List.mem_cons.mp hp with rfl | hp' <;>
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hpw.1 r hr')
      · exact Or.inr (Or.inl (hpw.1 p hp'))
      · exact ih hpw.2 p hp' r hr'
  exact aux allPieces pieces_ordered_facts.2 p1 h1 p2 h2

private lemma allPieces_nodup : allPieces.Nodup := by
  have aux : ∀ (l : List (Int × Int × List Int)),
      (∀ p ∈ l, p.1 < p.2.1) → l.Pairwise (fun a b => a.2.1 ≤ b.1) → l.Nodup := by
    intro l hlt hpw
    induction l with
    | nil => exact List.nodup_nil
    | cons a rest ih =>
      rw [List.pairwise_cons] at hpw
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) hpw.2⟩
      have h1 := hpw.1 a hm
      have h2 := hlt a (List.mem_cons_self ..)
      omega
  exact aux allPieces pieces_ordered_facts.1 pieces_ordered_facts.2

private lemma piece_len_le {pc : Int × Int × List Int} (hpc : pc ∈ allPieces) :
    pc.2.2.length ≤ dMaxPiece + 1 := by
  simpa using List.all_eq_true.mp pieces_len_ok pc hpc

private lemma piece_vca_ok {pc : Int × Int × List Int} (hpc : pc ∈ allPieces) :
    checkPieceVca (pc.2.1 - pc.1) xDen pc.2.2 = true :=
  List.all_eq_true.mp all_pieces_vca_ok pc hpc

private lemma jumpDeriv_len_le {e : Int × List Int} (he : e ∈ jumpDerivTable) :
    e.2.length ≤ dMaxPiece + 1 := by
  simpa using List.all_eq_true.mp jump_deriv_len_ok e he

private lemma isStrictlySorted_head_le {a : Int} {l : List Int}
    (hs : isStrictlySortedAux (a :: l) = true) {q : Int} (hq : q ∈ a :: l) :
    a ≤ q := by
  induction l generalizing a with
  | nil => simp only [List.mem_singleton] at hq; rw [hq]
  | cons b bs ih =>
    simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact le_rfl
    · exact le_trans hs.1.le (ih hs.2 hq')

private lemma isStrictlyDesc_head_ge {a : Int} {l : List Int}
    (hs : isStrictlySortedAux (a :: l).reverse = true) {q : Int} (hq : q ∈ a :: l) :
    q ≤ a := by
  have aux : ∀ (m : List Int), isStrictlySortedAux m = true →
      ∀ x ∈ m, ∀ y, m.getLast? = some y → x ≤ y := by
    intro m hm
    induction m with
    | nil => intro x hx; simp at hx
    | cons u us ih =>
      cases us with
      | nil => intro x hx y hy; simp at hx hy; subst hx; subst hy; exact le_rfl
      | cons v vs =>
        simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hm
        intro x hx y hy
        rw [List.getLast?_cons_of_ne_nil (by simp)] at hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans hm.1.le (ih hm.2 v (List.mem_cons_self ..) y hy)
        · exact ih hm.2 x hx' y hy
  have hgl : (a :: l).reverse.getLast? = some a := by
    rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  exact aux (a :: l).reverse hs q (List.mem_reverse.mpr hq) a hgl

private lemma isStrictlySorted_reverse_step {a b : Int} {l : List Int}
    (hs : isStrictlySortedAux (a :: b :: l).reverse = true) :
    b < a ∧ isStrictlySortedAux (b :: l).reverse = true := by
  have hpw_append : ∀ (m : List Int) (x y : Int),
      isStrictlySortedAux (m ++ [y, x]) = true →
      y < x ∧ isStrictlySortedAux (m ++ [y]) = true := by
    intro m x y hm
    induction m with
    | nil =>
      simp only [List.nil_append, isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact ⟨hm.1, rfl⟩
    | cons u us ih =>
      cases us with
      | nil =>
        simp only [List.cons_append, List.nil_append, isStrictlySortedAux, Bool.and_eq_true,
          decide_eq_true_eq] at hm ⊢
        exact ⟨hm.2.1, hm.1, trivial⟩
      | cons v vs =>
        simp only [List.cons_append, isStrictlySortedAux, Bool.and_eq_true,
          decide_eq_true_eq] at hm ⊢
        have ⟨hyx, hrest⟩ := ih hm.2
        exact ⟨hyx, hm.1, hrest⟩
  have hrev : (a :: b :: l).reverse = l.reverse ++ [b, a] := by
    simp [List.reverse_cons, List.append_assoc]
  have hrev2 : (b :: l).reverse = l.reverse ++ [b] := by
    simp [List.reverse_cons]
  rw [hrev] at hs
  rw [hrev2]
  exact hpw_append l.reverse a b hs

private lemma match_piece_on_interval_exact {p q : Int} (hp_bp : p ∈ allBreakPts) (hq_bp : q ∈ allBreakPts)
    (hpq : p < q) (hno_mid : ∀ r ∈ allBreakPts, ¬ (p < r ∧ r < q))
    {u : ℝ} (hp : (p : ℝ) < u) (hq : u < (q : ℝ)) :
    (match allPieces.find? (fun pc => pc.1 == p && pc.2.1 == q) with
      | some pc => evalP (pieceToU pc.2.2) (u - (p : ℝ))
      | none => 0) =
    pieceSum (u / (xDen : ℝ)) * scalePieceReal := by
  have hxne := ne_of_gt xDen_pos_real
  have hspne := ne_of_gt scalePieceReal_pos
  have hno_strict_bp : ∀ (pc : Int × Int × List Int), pc ∈ allPieces → ∀ r ∈ allBreakPts,
      ¬ (pc.1 < r ∧ r < pc.2.1) := by
    intro pc hpc r hr ⟨hr1, hr2⟩
    rcases mem_allBreakPts_iff.mp hr with ⟨s, hs, rfl | rfl⟩
    · rcases pieces_pairwise_disjoint_int hpc hs with d1 | d2 | heq
      · omega
      · have := piece_endpoints_lt hs; omega
      · subst heq; omega
    · rcases pieces_pairwise_disjoint_int hpc hs with d1 | d2 | heq
      · have := piece_endpoints_lt hs; omega
      · omega
      · subst heq; omega
  have hsum_single : ∀ (pc : Int × Int × List Int), pc ∈ allPieces →
      (pc.1 : ℝ) < u → u < (pc.2.1 : ℝ) →
      pieceSum (u / (xDen : ℝ)) * scalePieceReal = evalP (pieceToU pc.2.2) (u - (pc.1 : ℝ)) := by
    intro pc hpc h1 h2
    have hmem : u / (xDen : ℝ) ∈ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) :=
      ⟨div_lt_div_of_pos_right h1 xDen_pos_real, div_lt_div_of_pos_right h2 xDen_pos_real⟩
    have hunot : ∀ r ∈ allPieces, r ≠ pc →
        u / (xDen : ℝ) ∉ Ioo ((r.1 : ℝ) / (xDen : ℝ)) ((r.2.1 : ℝ) / (xDen : ℝ)) := by
      intro r hr hne hrm
      have hr1 : (r.1 : ℝ) < u := by
        have := (lt_div_iff₀ xDen_pos_real).mp hrm.1; rw [div_mul_cancel₀ _ hxne] at this; exact this
      have hr2 : u < (r.2.1 : ℝ) := by
        have := (div_lt_iff₀ xDen_pos_real).mp hrm.2; rw [div_mul_cancel₀ _ hxne] at this; exact this
      rcases pieces_pairwise_disjoint_int hpc hr with hd1 | hd2 | heq
      · have hle : (pc.2.1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hd1
        linarith
      · have hle : (r.2.1 : ℝ) ≤ (pc.1 : ℝ) := by exact_mod_cast hd2
        linarith
      · exact hne heq.symm
    have hnd : ∀ (l : List (Int × Int × List Int)), l.Nodup → (∀ r ∈ l, r ∈ allPieces) →
        (l.map (fun r => Set.indicator (Ioo ((r.1 : ℝ) / (xDen : ℝ)) ((r.2.1 : ℝ) / (xDen : ℝ)))
          (fun y => evalP (pieceToU r.2.2) ((xDen : ℝ) * y - (r.1 : ℝ)) / scalePieceReal)
          (u / (xDen : ℝ)))).sum =
        (if pc ∈ l then evalP (pieceToU pc.2.2) (u - (pc.1 : ℝ)) / scalePieceReal else 0) := by
      intro l hnd' hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd'
        simp only [List.map_cons, List.sum_cons]
        have ha := hl a (List.mem_cons_self ..)
        have hrest := ih hnd'.2 (fun r hr => hl r (List.mem_cons_of_mem _ hr))
        by_cases hape : a = pc
        · subst hape
          simp [Set.indicator_of_mem hmem, mul_div_cancel₀ _ hxne, hrest, hnd'.1]
        · simp [Set.indicator_of_notMem (hunot a ha hape), hrest, Ne.symm hape]
    unfold pieceSum
    rw [hnd allPieces allPieces_nodup (fun _ h => h), ite_eq_left hpc, div_mul_cancel₀ _ hspne]
  cases hf : allPieces.find? (fun pc => pc.1 == p && pc.2.1 == q) with
  | some pc =>
    have hm := List.mem_of_find?_eq_some hf
    have hp_cond := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp_cond
    have h1 : (pc.1 : ℝ) < u := by rw [hp_cond.1]; exact hp
    have h2 : u < (pc.2.1 : ℝ) := by rw [hp_cond.2]; exact hq
    rw [hsum_single pc hm h1 h2, hp_cond.1]
  | none =>
    have hzero : pieceSum (u / (xDen : ℝ)) = 0 := by
      unfold pieceSum
      apply List.sum_eq_zero
      intro v hv
      rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
      have hnotm : u / (xDen : ℝ) ∉ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) := by
        intro hmem
        have h1 : (pc.1 : ℝ) < u := by
          have := (lt_div_iff₀ xDen_pos_real).mp hmem.1; rw [div_mul_cancel₀ _ hxne] at this; exact this
        have h2 : u < (pc.2.1 : ℝ) := by
          have := (div_lt_iff₀ xDen_pos_real).mp hmem.2; rw [div_mul_cancel₀ _ hxne] at this; exact this
        have hm1 : pc.1 ∈ allBreakPts := mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inl rfl⟩
        have hm2 : pc.2.1 ∈ allBreakPts := mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inr rfl⟩
        have hle1 : pc.1 ≤ p := by
          by_contra hgt; push Not at hgt
          exact hno_mid pc.1 hm1 ⟨hgt, by exact_mod_cast (lt_trans h1 hq)⟩
        have hge2 : q ≤ pc.2.1 := by
          by_contra hlt; push Not at hlt
          exact hno_mid pc.2.1 hm2 ⟨by exact_mod_cast (lt_trans hp h2), hlt⟩
        have heq1 : pc.1 = p := by
          by_contra hne; have hlt : pc.1 < p := lt_of_le_of_ne hle1 hne
          exact hno_strict_bp pc hpc p hp_bp ⟨hlt, by omega⟩
        have heq2 : pc.2.1 = q := by
          by_contra hne; have hgt : q < pc.2.1 := lt_of_le_of_ne hge2 (Ne.symm hne)
          exact hno_strict_bp pc hpc q hq_bp ⟨by omega, hgt⟩
        have hn := List.find?_eq_none.mp hf pc hpc
        simp [heq1, heq2] at hn
      exact Set.indicator_of_notMem hnotm _
    rw [hzero, zero_mul]

private noncomputable def leftJumpSum (pts : List Int) (u : ℝ) : ℝ :=
  (pts.map (fun pt => evalTpLeft 0 (mulFact (jumpPolyAt pt)) (u - (pt : ℝ)))).sum

private noncomputable def rightJumpSum (pts : List Int) (u : ℝ) : ℝ :=
  (pts.map (fun pt => evalTpRight 0 (mulFact (jumpPolyAt pt)) ((pt : ℝ) - u))).sum

private lemma checkLeftCumAux_sound (prev : Int) (cur : List Int) (pts : List Int)
    (hcheck : checkLeftCumAux prev cur pts = true)
    (hsort : isStrictlySortedAux (prev :: pts) = true)
    (hprev_bp : prev ∈ allBreakPts)
    (hpts_bp : ∀ r ∈ pts, r ∈ allBreakPts)
    (hcover : ∀ r ∈ allBreakPts, r ≤ prev ∨ r ∈ pts)
    (hcur_ok : ∀ {u : ℝ}, (prev : ℝ) < u →
      (∀ q, pts.head? = some q → u < (q : ℝ)) →
      evalP cur (u - (prev : ℝ)) = pieceSum (u / (xDen : ℝ)) * scalePieceReal)
    {u : ℝ} (hprev : (prev : ℝ) < u) (hnot : ∀ p ∈ pts, u ≠ (p : ℝ)) :
    evalP cur (u - (prev : ℝ)) + leftJumpSum pts u = pieceSum (u / (xDen : ℝ)) * scalePieceReal := by
  induction pts generalizing prev cur with
  | nil =>
    simp only [leftJumpSum, List.map_nil, List.sum_nil, add_zero]
    exact hcur_ok hprev (fun _ h => by simp at h)
  | cons p ps ih =>
    have hpp : prev < p := by
      simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1
    have hppR : (prev : ℝ) < (p : ℝ) := by exact_mod_cast hpp
    have hsort_ps : isStrictlySortedAux (p :: ps) = true := by
      simp only [isStrictlySortedAux, Bool.and_eq_true] at hsort; exact hsort.2
    have hup : u ≠ (p : ℝ) := hnot p (List.mem_cons_self ..)
    rcases lt_or_gt_of_ne hup with hlt_p | hgt_p
    · have hsum_zero : leftJumpSum (p :: ps) u = 0 := by
        unfold leftJumpSum
        apply List.sum_eq_zero
        intro v hv
        rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
        have hqge : (p : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast isStrictlySorted_head_le hsort_ps hq
        exact evalTpLeft_of_nonpos 0 _ (by linarith)
      rw [hsum_zero, add_zero]
      exact hcur_ok hprev (fun q hq => by simp at hq; subst hq; exact hlt_p)
    · have hstep : evalP cur (u - (prev : ℝ)) + leftJumpSum (p :: ps) u =
          evalP (pAdd (pShiftScale (p - prev) cur) (jumpPolyAt p)) (u - (p : ℝ)) +
          leftJumpSum ps u := by
        unfold leftJumpSum
        simp only [List.map_cons, List.sum_cons, evalP_pAdd, evalP_pShiftScale,
          evalTpLeft_mulFact_pos _ (sub_pos.mpr hgt_p)]
        have hsh : ((p - prev : Int) : ℝ) + (u - (p : ℝ)) = u - (prev : ℝ) := by push_cast; ring
        rw [hsh]; ring
      rw [hstep]
      have hp_bp : p ∈ allBreakPts := hpts_bp p (List.mem_cons_self ..)
      have hps_bp : ∀ r ∈ ps, r ∈ allBreakPts := fun r hr => hpts_bp r (List.mem_cons_of_mem _ hr)
      have hcov1 : ∀ r ∈ allBreakPts, r ≤ p ∨ r ∈ ps := by
        intro r hr
        rcases hcover r hr with hle | hm
        · exact Or.inl (le_trans hle hpp.le)
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl le_rfl
          · exact Or.inr hm'
      simp only [checkLeftCumAux] at hcheck
      cases ps with
      | nil =>
        refine ih p _ hcheck hsort_ps hp_bp hps_bp hcov1 ?_ hgt_p (fun r hr => by simp at hr)
        intro u' hu' _
        have hz := evalP_of_pEq hcheck (u' - (p : ℝ))
        simp only [evalP_nil] at hz
        rw [hz]
        symm
        unfold pieceSum
        rw [List.sum_eq_zero]
        · simp
        · intro v hv
          rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
          have hnotm : u' / (xDen : ℝ) ∉ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) := by
            intro hm
            have h2 : u' < (pc.2.1 : ℝ) := by
              have := (div_lt_iff₀ xDen_pos_real).mp hm.2; rw [div_mul_cancel₀ _ (ne_of_gt xDen_pos_real)] at this; exact this
            rcases hcov1 pc.2.1 (mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inr rfl⟩) with hle | hnil
            · have hleR : (pc.2.1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
              linarith
            · simp at hnil
          exact Set.indicator_of_notMem hnotm _
      | cons q qs =>
        simp only [Bool.and_eq_true] at hcheck
        have hpq : p < q := by
          simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hsort_ps; exact hsort_ps.1
        have hno_mid : ∀ r ∈ allBreakPts, ¬ (p < r ∧ r < q) := by
          intro r hr ⟨h1, h2⟩
          rcases hcov1 r hr with hle | hm
          · omega
          · have hqle := isStrictlySorted_head_le (by
              simp only [isStrictlySortedAux, Bool.and_eq_true] at hsort_ps; exact hsort_ps.2) hm
            omega
        refine ih p _ hcheck.2 hsort_ps hp_bp hps_bp hcov1 ?_ hgt_p
          (fun r hr => hnot r (List.mem_cons_of_mem _ hr))
        intro u' hu' hhead
        have huq : u' < (q : ℝ) := hhead q rfl
        have heq := evalP_of_pEq hcheck.1 (u' - (p : ℝ))
        rw [heq]
        have hmatch := match_piece_on_interval_exact hp_bp (hps_bp q (List.mem_cons_self ..)) hpq hno_mid hu' huq
        cases hf : allPieces.find? (fun pc => pc.1 == p && pc.2.1 == q) with
        | some pc => simpa [hf] using hmatch
        | none => simpa [hf, evalP] using hmatch

private lemma fL_eq_pieceSum {x : ℝ} (hnot : ¬ isBreakPtReal x) :
    fL x = pieceSum x := by
  have hxne := ne_of_gt xDen_pos_real
  have hspne := ne_of_gt scalePieceReal_pos
  set u := (xDen : ℝ) * x with hu_def
  have hnot_u : ∀ p ∈ allBreakPts, u ≠ (p : ℝ) := fun p hp heq => hnot ⟨p, hp, heq⟩
  have hchk := left_cum_ok
  have hsort := break_pts_sorted_ok
  unfold checkLeftCum at hchk
  unfold checkBreakPtsSorted at hsort
  cases hbp : allBreakPts with
  | nil => simp [hbp] at hchk
  | cons p ps =>
    rw [hbp] at hchk hsort hnot_u
    have hfL : fL x = leftJumpSum (p :: ps) u / scalePieceReal := by
      simp [fL, leftJumpSum, hbp, hu_def]
    rw [hfL, div_eq_iff hspne]
    have hpx : u / (xDen : ℝ) = x := by rw [hu_def, mul_div_cancel_left₀ _ hxne]
    have hup : u ≠ (p : ℝ) := hnot_u p (List.mem_cons_self ..)
    rcases lt_or_gt_of_ne hup with hlt_p | hgt_p
    · have hzero : leftJumpSum (p :: ps) u = 0 := by
        unfold leftJumpSum
        apply List.sum_eq_zero
        intro v hv
        rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
        have hqge : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast isStrictlySorted_head_le hsort hq
        exact evalTpLeft_of_nonpos 0 _ (by linarith)
      rw [hzero]
      symm
      unfold pieceSum
      rw [List.sum_eq_zero]
      · simp
      · intro v hv
        rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
        have hnotm : x ∉ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) := by
          intro hm
          have h1 : (pc.1 : ℝ) < u := by
            have := (div_lt_iff₀ xDen_pos_real).mp hm.1; rw [hu_def]; linarith
          have hmem1 : pc.1 ∈ p :: ps := by rw [← hbp]; exact mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inl rfl⟩
          have hp_le : (p : ℝ) ≤ (pc.1 : ℝ) := by exact_mod_cast isStrictlySorted_head_le hsort hmem1
          linarith
        exact Set.indicator_of_notMem hnotm _
    · have hstep : leftJumpSum (p :: ps) u = evalP (jumpPolyAt p) (u - (p : ℝ)) + leftJumpSum ps u := by
        unfold leftJumpSum
        simp [evalTpLeft_mulFact_pos _ (sub_pos.mpr hgt_p)]
      rw [hstep]
      have hp_bp : p ∈ allBreakPts := by rw [hbp]; exact List.mem_cons_self ..
      have hps_bp : ∀ r ∈ ps, r ∈ allBreakPts := fun r hr => by rw [hbp]; exact List.mem_cons_of_mem _ hr
      have hcov : ∀ r ∈ allBreakPts, r ≤ p ∨ r ∈ ps := by
        intro r hr; rw [hbp] at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact Or.inl le_rfl
        · exact Or.inr hr'
      rw [← hpx]
      cases ps with
      | nil =>
        refine checkLeftCumAux_sound p (jumpPolyAt p) [] hchk hsort hp_bp hps_bp hcov ?_ hgt_p (fun _ h => by simp at h)
        intro u' hu' _
        have hz := evalP_of_pEq hchk (u' - (p : ℝ))
        simp only [evalP_nil] at hz
        rw [hz]; symm; unfold pieceSum; rw [List.sum_eq_zero]
        · simp
        · intro v hv
          rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
          have hnotm : u' / (xDen : ℝ) ∉ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) := by
            intro hm
            have h2 : u' < (pc.2.1 : ℝ) := by
              have := (div_lt_iff₀ xDen_pos_real).mp hm.2; rw [div_mul_cancel₀ _ hxne] at this; exact this
            have hm2 : pc.2.1 ∈ [p] := by rw [← hbp]; exact mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inr rfl⟩
            simp at hm2; rw [hm2] at h2; linarith
          exact Set.indicator_of_notMem hnotm _
      | cons q qs =>
        simp only [Bool.and_eq_true] at hchk
        have hpq : p < q := by
          simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hsort; exact hsort.1
        have hno_mid : ∀ r ∈ allBreakPts, ¬ (p < r ∧ r < q) := by
          intro r hr ⟨h1, h2⟩
          rcases hcov r hr with hle | hm
          · omega
          · have hqle := isStrictlySorted_head_le (by
              simp only [isStrictlySortedAux, Bool.and_eq_true] at hsort; exact hsort.2) hm
            omega
        refine checkLeftCumAux_sound p (jumpPolyAt p) (q :: qs) hchk.2 hsort hp_bp hps_bp hcov ?_ hgt_p
          (fun r hr => hnot_u r (List.mem_cons_of_mem _ hr))
        intro u' hu' hhead
        have huq : u' < (q : ℝ) := hhead q rfl
        have heq := evalP_of_pEq hchk.1 (u' - (p : ℝ))
        rw [heq]
        have hmatch := match_piece_on_interval_exact hp_bp (hps_bp q (List.mem_cons_self ..)) hpq hno_mid hu' huq
        cases hf : allPieces.find? (fun pc => pc.1 == p && pc.2.1 == q) with
        | some pc => simpa [hf] using hmatch
        | none => simpa [hf, evalP] using hmatch

private lemma checkRightCumAux_sound (nextPt : Int) (cur : List Int) (rpts : List Int)
    (hcheck : checkRightCumAux nextPt cur rpts = true)
    (hsort : isStrictlySortedAux (nextPt :: rpts).reverse = true)
    (hn_bp : nextPt ∈ allBreakPts)
    (hr_bp : ∀ r ∈ rpts, r ∈ allBreakPts)
    (hcover : ∀ r ∈ allBreakPts, nextPt ≤ r ∨ r ∈ rpts)
    (hcur_ok : ∀ {u : ℝ}, u < (nextPt : ℝ) →
      (∀ q, rpts.head? = some q → (q : ℝ) < u) →
      evalP cur ((nextPt : ℝ) - u) = pieceSum (u / (xDen : ℝ)) * scalePieceReal)
    {u : ℝ} (hnext : u < (nextPt : ℝ)) (hnot : ∀ p ∈ rpts, u ≠ (p : ℝ)) :
    evalP cur ((nextPt : ℝ) - u) + rightJumpSum rpts u = pieceSum (u / (xDen : ℝ)) * scalePieceReal := by
  induction rpts generalizing nextPt cur with
  | nil =>
    simp only [rightJumpSum, List.map_nil, List.sum_nil, add_zero]
    exact hcur_ok hnext (fun _ h => by simp at h)
  | cons p ps ih =>
    have ⟨hpn, hsort_ps⟩ := isStrictlySorted_reverse_step hsort
    have hpnR : (p : ℝ) < (nextPt : ℝ) := by exact_mod_cast hpn
    have hup : u ≠ (p : ℝ) := hnot p (List.mem_cons_self ..)
    rcases lt_or_gt_of_ne hup with hlt_p | hgt_p
    · have hstep : evalP cur ((nextPt : ℝ) - u) + rightJumpSum (p :: ps) u =
          evalP (pAdd (pShiftScale (nextPt - p) cur) (pAltSign (jumpPolyAt p))) ((p : ℝ) - u) +
          rightJumpSum ps u := by
        unfold rightJumpSum
        simp only [List.map_cons, List.sum_cons, evalP_pAdd, evalP_pShiftScale,
          evalTpRight_mulFact_eq_pAltSign _ (sub_pos.mpr hlt_p)]
        have hsh : ((nextPt - p : Int) : ℝ) + ((p : ℝ) - u) = (nextPt : ℝ) - u := by push_cast; ring
        rw [hsh]; ring
      rw [hstep]
      have hp_bp : p ∈ allBreakPts := hr_bp p (List.mem_cons_self ..)
      have hps_bp : ∀ r ∈ ps, r ∈ allBreakPts := fun r hr => hr_bp r (List.mem_cons_of_mem _ hr)
      have hcov1 : ∀ r ∈ allBreakPts, p ≤ r ∨ r ∈ ps := by
        intro r hr
        rcases hcover r hr with hge | hm
        · exact Or.inl (le_trans hpn.le hge)
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl le_rfl
          · exact Or.inr hm'
      simp only [checkRightCumAux] at hcheck
      cases ps with
      | nil =>
        refine ih p _ hcheck hsort_ps hp_bp hps_bp hcov1 ?_ hlt_p (fun _ h => by simp at h)
        intro u' hu' _
        have hz := evalP_of_pEq hcheck ((p : ℝ) - u')
        simp only [evalP_nil] at hz
        rw [hz]; symm; unfold pieceSum; rw [List.sum_eq_zero]
        · simp
        · intro v hv
          rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
          have hnotm : u' / (xDen : ℝ) ∉ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) := by
            intro hm
            have h1 : (pc.1 : ℝ) < u' := by
              have := (lt_div_iff₀ xDen_pos_real).mp hm.1; rw [div_mul_cancel₀ _ (ne_of_gt xDen_pos_real)] at this; exact this
            rcases hcov1 pc.1 (mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inl rfl⟩) with hge | hnil
            · have hgeR : (p : ℝ) ≤ (pc.1 : ℝ) := by exact_mod_cast hge
              linarith
            · simp at hnil
          exact Set.indicator_of_notMem hnotm _
      | cons q qs =>
        simp only [Bool.and_eq_true] at hcheck
        have ⟨hqp, _⟩ := isStrictlySorted_reverse_step hsort_ps
        have hno_mid : ∀ r ∈ allBreakPts, ¬ (q < r ∧ r < p) := by
          intro r hr ⟨h1, h2⟩
          rcases hcov1 r hr with hge | hm
          · omega
          · have hqge := isStrictlyDesc_head_ge (by
              exact (isStrictlySorted_reverse_step hsort_ps).2) hm
            omega
        refine ih p _ hcheck.2 hsort_ps hp_bp hps_bp hcov1 ?_ hlt_p
          (fun r hr => hnot r (List.mem_cons_of_mem _ hr))
        intro u' hu' hhead
        have hqu : (q : ℝ) < u' := hhead q rfl
        have heq := evalP_of_pEq hcheck.1 ((p : ℝ) - u')
        rw [heq]
        have hmatch := match_piece_on_interval_exact (hps_bp q (List.mem_cons_self ..)) hp_bp hqp hno_mid hqu hu'
        cases hf : allPieces.find? (fun pc => pc.1 == q && pc.2.1 == p) with
        | some pc =>
          have hp_c := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hp_c
          simp only [hf] at hmatch ⊢
          rw [evalP_pFlipOdd, evalP_pShiftScale, hp_c.1, hp_c.2]
          have harg : ((p - q : Int) : ℝ) + -((p : ℝ) - u') = u' - (q : ℝ) := by push_cast; ring
          rw [harg]
          exact hmatch
        | none =>
          simpa [hf, evalP] using hmatch
    · have hsum_zero : rightJumpSum (p :: ps) u = 0 := by
        unfold rightJumpSum
        apply List.sum_eq_zero
        intro v hv
        rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
        have hqle : (q : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast isStrictlyDesc_head_ge hsort_ps hq
        exact evalTpRight_of_nonpos 0 _ (by linarith)
      rw [hsum_zero, add_zero]
      exact hcur_ok hnext (fun q hq => by simp at hq; subst hq; exact hgt_p)

private lemma fR_eq_pieceSum {x : ℝ} (hnot : ¬ isBreakPtReal x) :
    fR x = pieceSum x := by
  have hxne := ne_of_gt xDen_pos_real
  have hspne := ne_of_gt scalePieceReal_pos
  set u := (xDen : ℝ) * x with hu_def
  have hnot_u : ∀ p ∈ allBreakPts, u ≠ (p : ℝ) := fun p hp heq => hnot ⟨p, hp, heq⟩
  have hchk := right_cum_ok
  have hsort := break_pts_sorted_ok
  unfold checkRightCum at hchk
  unfold checkBreakPtsSorted at hsort
  have hfR_rev : fR x = rightJumpSum allBreakPts.reverse u / scalePieceReal := by
    have hrev : (allBreakPts.reverse.map (fun pt =>
        evalTpRight 0 (mulFact (jumpPolyAt pt)) ((pt : ℝ) - u))).sum =
      (allBreakPts.map (fun pt =>
        evalTpRight 0 (mulFact (jumpPolyAt pt)) ((pt : ℝ) - u))).sum := by
      rw [List.map_reverse, List.sum_reverse]
    simp only [fR, rightJumpSum, hu_def] at hrev ⊢
    rw [hrev]
  cases hr : allBreakPts.reverse with
  | nil => simp [hr] at hchk
  | cons p ps =>
    rw [hr] at hchk hfR_rev
    rw [hfR_rev, div_eq_iff hspne]
    have hpx : u / (xDen : ℝ) = x := by rw [hu_def, mul_div_cancel_left₀ _ hxne]
    have hsort_r : isStrictlySortedAux (p :: ps).reverse = true := by
      rw [← hr, List.reverse_reverse]; exact hsort
    have hp_bp : p ∈ allBreakPts := by
      have : p ∈ allBreakPts.reverse := by rw [hr]; exact List.mem_cons_self ..
      exact List.mem_reverse.mp this
    have hps_bp : ∀ r ∈ ps, r ∈ allBreakPts := fun r hr' => by
      have : r ∈ allBreakPts.reverse := by rw [hr]; exact List.mem_cons_of_mem _ hr'
      exact List.mem_reverse.mp this
    have hnot_r : ∀ r ∈ p :: ps, u ≠ (r : ℝ) := fun r hr' =>
      hnot_u r (List.mem_reverse.mp (by rw [hr]; exact hr'))
    have hup : u ≠ (p : ℝ) := hnot_r p (List.mem_cons_self ..)
    rcases lt_or_gt_of_ne hup with hlt_p | hgt_p
    · have hstep : rightJumpSum (p :: ps) u =
          evalP (pAltSign (jumpPolyAt p)) ((p : ℝ) - u) + rightJumpSum ps u := by
        unfold rightJumpSum
        simp [evalTpRight_mulFact_eq_pAltSign _ (sub_pos.mpr hlt_p)]
      rw [hstep]
      have hcov : ∀ r ∈ allBreakPts, p ≤ r ∨ r ∈ ps := by
        intro r hrm
        have hrm' : r ∈ p :: ps := by rw [← hr]; exact List.mem_reverse.mpr hrm
        rcases List.mem_cons.mp hrm' with rfl | hr'
        · exact Or.inl le_rfl
        · exact Or.inr hr'
      rw [← hpx]
      cases ps with
      | nil =>
        refine checkRightCumAux_sound p (pAltSign (jumpPolyAt p)) [] hchk hsort_r hp_bp hps_bp hcov
          ?_ hlt_p (fun _ h => by simp at h)
        intro u' hu' _
        have hz := evalP_of_pEq hchk ((p : ℝ) - u')
        simp only [evalP_nil] at hz
        rw [hz]; symm; unfold pieceSum; rw [List.sum_eq_zero]
        · simp
        · intro v hv
          rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
          have hnotm : u' / (xDen : ℝ) ∉ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) := by
            intro hm
            have h1 : (pc.1 : ℝ) < u' := by
              exact (div_lt_div_iff_of_pos_right xDen_pos_real).mp hm.1
            rcases hcov pc.1 (mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inl rfl⟩) with hge | hnil
            · have hgeR : (p : ℝ) ≤ (pc.1 : ℝ) := by exact_mod_cast hge
              linarith
            · simp at hnil
          exact Set.indicator_of_notMem hnotm _
      | cons q qs =>
        simp only [Bool.and_eq_true] at hchk
        have ⟨hqp, _⟩ := isStrictlySorted_reverse_step hsort_r
        have hno_mid : ∀ r ∈ allBreakPts, ¬ (q < r ∧ r < p) := by
          intro r hr' ⟨h1, h2⟩
          rcases hcov r hr' with hge | hm
          · omega
          · have hqge := isStrictlyDesc_head_ge (isStrictlySorted_reverse_step hsort_r).2 hm
            omega
        refine checkRightCumAux_sound p (pAltSign (jumpPolyAt p)) (q :: qs) hchk.2 hsort_r hp_bp hps_bp hcov
          ?_ hlt_p (fun r hr' => hnot_r r (List.mem_cons_of_mem _ hr'))
        intro u' hu' hhead
        have hqu : (q : ℝ) < u' := hhead q rfl
        have heq := evalP_of_pEq hchk.1 ((p : ℝ) - u')
        rw [heq]
        have hmatch := match_piece_on_interval_exact (hps_bp q (List.mem_cons_self ..)) hp_bp hqp hno_mid hqu hu'
        cases hf : allPieces.find? (fun pc => pc.1 == q && pc.2.1 == p) with
        | some pc =>
          have hp_c := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hp_c
          rcases hp_c with ⟨h1, h2⟩
          simp only [hf] at hmatch ⊢
          rw [evalP_pFlipOdd, evalP_pShiftScale, h1, h2]
          have harg : ((p - q : Int) : ℝ) + -((p : ℝ) - u') = u' - (q : ℝ) := by push_cast; ring
          rw [harg]
          exact hmatch
        | none =>
          simpa [hf, evalP] using hmatch
    · have hzero : rightJumpSum (p :: ps) u = 0 := by
        unfold rightJumpSum
        apply List.sum_eq_zero
        intro v hv
        rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
        have hqle : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast isStrictlyDesc_head_ge hsort_r hq
        exact evalTpRight_of_nonpos 0 _ (by linarith)
      rw [hzero]
      symm; unfold pieceSum; rw [List.sum_eq_zero]
      · simp
      · intro v hv
        rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
        have hnotm : x ∉ Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)) := by
          intro hm
          have h2 : u < (pc.2.1 : ℝ) := by
            have := (lt_div_iff₀ xDen_pos_real).mp hm.2; rw [hu_def]; linarith
          have hm2 : pc.2.1 ∈ p :: ps := by
            rw [← hr]; exact List.mem_reverse.mpr (mem_allBreakPts_iff.mpr ⟨pc, hpc, Or.inr rfl⟩)
          have hle : (pc.2.1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast isStrictlyDesc_head_ge hsort_r hm2
          linarith
        exact Set.indicator_of_notMem hnotm _


private lemma measure_breakPts_zero : volume {x : ℝ | isBreakPtReal x} = 0 := by
  have hsub : {x : ℝ | isBreakPtReal x} ⊆ (fun p : Int => (p : ℝ) / (xDen : ℝ)) '' (allBreakPts.toFinset : Set Int) := by
    intro x ⟨p, hp, hpx⟩
    refine ⟨p, List.mem_toFinset.mpr hp, ?_⟩
    dsimp only
    rw [← hpx, mul_div_cancel_left₀ _ (ne_of_gt xDen_pos_real)]
  exact measure_mono_null hsub (Set.Finite.measure_zero ((allBreakPts.toFinset.finite_toSet).image _) _)

private lemma fWitness_ae_eq_fL : fWitness =ᵐ[volume] fL := by
  refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) measure_breakPts_zero)
  by_contra hnb
  have hd : fWitness x = fL x := by unfold fWitness; split_ifs with h; exact (hnb h).elim; rfl
  exact hx hd

private lemma fWitness_ae_eq_fR : fWitness =ᵐ[volume] fR := by
  refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) measure_breakPts_zero)
  by_contra hnb
  have hd : fWitness x = fR x := by unfold fWitness; split_ifs with h; exact (hnb h).elim; rw [fL_eq_pieceSum hnb, fR_eq_pieceSum hnb]
  exact hx hd

private lemma fWitness_ae_eq_pieceSum : fWitness =ᵐ[volume] pieceSum := by
  refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) measure_breakPts_zero)
  by_contra hnb
  have hd : fWitness x = pieceSum x := by unfold fWitness; split_ifs with h; exact (hnb h).elim; exact fL_eq_pieceSum hnb
  exact hx hd

private lemma fWitness_nonneg (x : ℝ) : 0 ≤ fWitness x := by
  unfold fWitness
  split_ifs with hbp
  · exact le_rfl
  · rw [fL_eq_pieceSum hbp]
    unfold pieceSum
    refine List.sum_nonneg fun v hv => ?_
    rcases List.mem_map.mp hv with ⟨pc, hpc, rfl⟩
    unfold Set.indicator
    split_ifs with hm
    · refine div_nonneg ?_ scalePieceReal_pos.le
      have hxpos := xDen_pos_real
      have hxne := ne_of_gt hxpos
      have h1 : (pc.1 : ℝ) < (xDen : ℝ) * x := by
        have := (div_lt_iff₀ hxpos).mp hm.1; linarith
      have h2 : (xDen : ℝ) * x < (pc.2.1 : ℝ) := by
        have := (lt_div_iff₀ hxpos).mp hm.2; linarith
      set t := x - (pc.1 : ℝ) / (xDen : ℝ)
      have harg : (xDen : ℝ) * x - (pc.1 : ℝ) = (xDen : ℝ) * t := by simp [t]; field_simp [hxne]
      rw [harg, evalP_pieceToU pc.2.2 t (piece_len_le hpc)]
      refine mul_nonneg (pow_nonneg hxpos.le _) ?_
      have hLpos : (0 : ℝ) < ((pc.2.1 - pc.1 : Int) : ℝ) := by
        exact_mod_cast sub_pos.mpr (piece_endpoints_lt hpc)
      have htL : ((0 : Int) : ℝ) / (xDen : ℝ) ≤ t := by simp [t]; linarith [hm.1]
      have htR : t ≤ ((0 : Int) + (pc.2.1 - pc.1 : Int) : ℝ) / (xDen : ℝ) := by
        simp only [t, Int.cast_zero, zero_add, Int.cast_sub]; linarith [hm.2, sub_div (pc.2.1 : ℝ) (pc.1 : ℝ) (xDen : ℝ)]
      exact mobiusVca_nonneg_on 0 (pc.2.1 - pc.1) xDen hxpos hLpos pc.2.2 (piece_vca_ok hpc) htL
        (by simpa using htR)
    · exact le_rfl

private lemma integrable_piece_indicator (pc : Int × Int × List Int) :
    Integrable (Set.indicator (Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)))
      (fun y => evalP (pieceToU pc.2.2) ((xDen : ℝ) * y - (pc.1 : ℝ)) / scalePieceReal)) volume := by
  refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_
  have hc : Continuous (fun y : ℝ => evalP (pieceToU pc.2.2) ((xDen : ℝ) * y - (pc.1 : ℝ)) / scalePieceReal) :=
    ((continuous_evalP _).comp ((continuous_const.mul continuous_id).sub continuous_const)).div_const _
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrable_list_sum {α : Type*} (l : List α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ l, Integrable (g a) volume) :
    Integrable (fun x => (l.map (fun a => g a x)).sum) volume := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg a (List.mem_cons_self ..)).add (ih (fun b hb => hg b (List.mem_cons_of_mem _ hb)))

private lemma integral_list_sum {α : Type*} (l : List α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ l, Integrable (g a) volume) :
    ∫ x, (l.map (fun a => g a x)).sum = (l.map (fun a => ∫ x, g a x)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hg a (List.mem_cons_self ..))
      (integrable_list_sum rest g (fun b hb => hg b (List.mem_cons_of_mem _ hb))),
      ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))]

private lemma fWitness_integrable : Integrable fWitness volume := by
  refine (integrable_congr fWitness_ae_eq_pieceSum).mpr ?_
  exact integrable_list_sum allPieces _ (fun pc _ => integrable_piece_indicator pc)

private lemma fWitness_integral : ∫ x, fWitness x = (totalMassInt : ℝ) / (massDen : ℝ) := by
  rw [integral_congr_ae fWitness_ae_eq_pieceSum]
  unfold pieceSum
  rw [integral_list_sum allPieces _ (fun pc _ => integrable_piece_indicator pc)]
  have hterm : ∀ pc ∈ allPieces,
      ∫ x, Set.indicator (Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)))
        (fun y => evalP (pieceToU pc.2.2) ((xDen : ℝ) * y - (pc.1 : ℝ)) / scalePieceReal) x =
      (pieceMassInt pc : ℝ) / (massDen : ℝ) := by
    intro pc hpc
    have hle : (pc.1 : ℝ) / (xDen : ℝ) ≤ (pc.2.1 : ℝ) / (xDen : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (piece_endpoints_lt hpc).le) xDen_pos_real.le
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, integral_pieceToU_eq_mass pc (piece_len_le hpc)]
  have hmap : allPieces.map (fun pc =>
      ∫ x, Set.indicator (Ioo ((pc.1 : ℝ) / (xDen : ℝ)) ((pc.2.1 : ℝ) / (xDen : ℝ)))
        (fun y => evalP (pieceToU pc.2.2) ((xDen : ℝ) * y - (pc.1 : ℝ)) / scalePieceReal) x) =
      allPieces.map (fun pc => (pieceMassInt pc : ℝ) / (massDen : ℝ)) :=
    List.map_congr_left hterm
  rw [hmap]
  have hfold : ∀ (l : List (Int × Int × List Int)) (acc : Int),
      (acc : ℝ) / (massDen : ℝ) + (l.map (fun pc => (pieceMassInt pc : ℝ) / (massDen : ℝ))).sum =
      ((l.foldl (fun a pc => a + pieceMassInt pc) acc : Int) : ℝ) / (massDen : ℝ) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons pc rest ih =>
      intro acc
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      rw [← add_assoc, show (acc : ℝ) / (massDen : ℝ) + (pieceMassInt pc : ℝ) / (massDen : ℝ) =
        ((acc + pieceMassInt pc : Int) : ℝ) / (massDen : ℝ) by push_cast; ring, ih]
  have h0 := hfold allPieces 0
  simpa [totalMassInt] using h0


private lemma fWitness_conv_ae (t : ℝ) :
    (fun x => fWitness x * fWitness (x + t)) =ᵐ[volume]
    (fun x => fL x * fR (x + t)) := by
  have hshift : (fun x => fWitness (x + t)) =ᵐ[volume] (fun x => fR (x + t)) :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp fWitness_ae_eq_fR
  exact fWitness_ae_eq_fL.mul hshift

private lemma fL_mul_fR_expand (t x : ℝ) :
    fL x * fR (x + t) =
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          evalTpLeft 0 ei.2 ((xDen : ℝ) * x - (ei.1 : ℝ)) *
          evalTpRight 0 ej.2 ((ej.1 : ℝ) - (xDen : ℝ) * (x + t)) /
          (scalePieceReal ^ 2))).sum)).sum := by
  unfold fL fR jumpDerivTable
  rw [show (allBreakPts.map (fun pt => evalTpLeft 0 (mulFact (jumpPolyAt pt)) ((xDen : ℝ) * x - (pt : ℝ)))).sum /
        scalePieceReal *
        ((allBreakPts.map (fun pt => evalTpRight 0 (mulFact (jumpPolyAt pt)) ((pt : ℝ) - (xDen : ℝ) * (x + t)))).sum /
        scalePieceReal) =
      ((allBreakPts.map (fun pt => evalTpLeft 0 (mulFact (jumpPolyAt pt)) ((xDen : ℝ) * x - (pt : ℝ)))).sum *
        (allBreakPts.map (fun pt => evalTpRight 0 (mulFact (jumpPolyAt pt)) ((pt : ℝ) - (xDen : ℝ) * (x + t)))).sum) /
        scalePieceReal ^ 2 by ring]
  have hdistL : ∀ (l : List Int) (s : ℝ),
      (l.map (fun a => evalTpLeft 0 (mulFact (jumpPolyAt a)) ((xDen : ℝ) * x - (a : ℝ)))).sum * s =
      (l.map (fun a => evalTpLeft 0 (mulFact (jumpPolyAt a)) ((xDen : ℝ) * x - (a : ℝ)) * s)).sum := by
    intro l s; induction l with | nil => simp | cons a rest ih => simp [add_mul, ih]
  have hdistR : ∀ (l : List Int) (c : ℝ),
      c * (l.map (fun b => evalTpRight 0 (mulFact (jumpPolyAt b)) ((b : ℝ) - (xDen : ℝ) * (x + t)))).sum =
      (l.map (fun b => c * evalTpRight 0 (mulFact (jumpPolyAt b)) ((b : ℝ) - (xDen : ℝ) * (x + t)))).sum := by
    intro l c; induction l with | nil => simp | cons b rest ih => rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons]
  have hdiv : ∀ (l : List ℝ) (d : ℝ), l.sum / d = (l.map (fun v => v / d)).sum := by
    intro l d; induction l with | nil => simp | cons a rest ih => simp [add_div, ih]
  rw [hdistL, hdiv]
  simp only [List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  rw [hdistR, hdiv]
  simp only [List.map_map, Function.comp_def]

private lemma fWitness_conv_integrable (t : ℝ) :
    Integrable (fun x => fWitness x * fWitness (x + t)) volume := by
  refine (integrable_congr (fWitness_conv_ae t)).mpr ?_
  have heq : (fun x => fL x * fR (x + t)) = fun x =>
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          evalTpLeft 0 ei.2 ((xDen : ℝ) * x - (ei.1 : ℝ)) *
          evalTpRight 0 ej.2 ((ej.1 : ℝ) - (xDen : ℝ) * (x + t)) /
          (scalePieceReal ^ 2))).sum)).sum := funext (fL_mul_fR_expand t)
  rw [heq]
  exact integrable_list_sum jumpDerivTable _ fun ei _ =>
    integrable_list_sum jumpDerivTable _ fun ej _ =>
      (integrable_evalTpLeft_mul_evalTpRight ei.1 ej.1 ei.2 ej.2 t).div_const _

private lemma fWitness_conv_integral_eq_sum (t : ℝ) :
    ∫ x, fWitness x * fWitness (x + t) =
      ((jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          if (xDen : ℝ) * t < ((ej.1 - ei.1 : Int) : ℝ) then
            evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) ((xDen : ℝ) * t)
          else 0)).sum)).sum) / (gDen : ℝ) := by
  rw [integral_congr_ae (fWitness_conv_ae t)]
  have heq : (fun x => fL x * fR (x + t)) = fun x =>
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          evalTpLeft 0 ei.2 ((xDen : ℝ) * x - (ei.1 : ℝ)) *
          evalTpRight 0 ej.2 ((ej.1 : ℝ) - (xDen : ℝ) * (x + t)) /
          (scalePieceReal ^ 2))).sum)).sum := funext (fL_mul_fR_expand t)
  rw [heq, integral_list_sum jumpDerivTable _ fun ei _ =>
    integrable_list_sum jumpDerivTable _ fun ej _ =>
      (integrable_evalTpLeft_mul_evalTpRight ei.1 ej.1 ei.2 ej.2 t).div_const _]
  have hden_eq : scalePieceReal ^ 2 * ((xDen : ℝ) * (convFact : ℝ)) = (gDen : ℝ) := by
    unfold scalePieceReal gDen dMaxPiece
    simp only [Int.cast_mul, Int.cast_pow]
    have hcf : ((Int.ofNat convFact : Int) : ℝ) = (convFact : ℝ) := by
      exact Int.cast_natCast convFact
    rw [hcf]; ring
  have hdiv_list : ∀ (l : List ℝ) (d : ℝ), (l.map (fun v => v / d)).sum = l.sum / d := by
    intro l d; induction l with | nil => simp | cons a rest ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, add_div]
  rw [show (jumpDerivTable.map (fun ei =>
      (jumpDerivTable.map (fun ej =>
        if (xDen : ℝ) * t < ((ej.1 - ei.1 : Int) : ℝ) then
          evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) ((xDen : ℝ) * t)
        else 0)).sum)).sum / (gDen : ℝ) =
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          (if (xDen : ℝ) * t < ((ej.1 - ei.1 : Int) : ℝ) then
            evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) ((xDen : ℝ) * t)
          else 0) / (gDen : ℝ))).sum)).sum by
    have := hdiv_list (jumpDerivTable.map (fun ei =>
      (jumpDerivTable.map (fun ej =>
        if (xDen : ℝ) * t < ((ej.1 - ei.1 : Int) : ℝ) then
          evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) ((xDen : ℝ) * t)
        else 0)).sum)) (gDen : ℝ)
    rw [← this]
    simp only [List.map_map, Function.comp_def]
    refine congrArg List.sum (List.map_congr_left fun ei _ => ?_)
    have hd := hdiv_list (jumpDerivTable.map (fun ej =>
      if (xDen : ℝ) * t < ((ej.1 - ei.1 : Int) : ℝ) then
        evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) ((xDen : ℝ) * t)
      else 0)) (gDen : ℝ)
    simpa [List.map_map, Function.comp_def] using hd.symm]
  congr 1
  refine List.map_congr_left fun ei hei => ?_
  rw [integral_list_sum jumpDerivTable _ fun ej _ =>
    (integrable_evalTpLeft_mul_evalTpRight ei.1 ej.1 ei.2 ej.2 t).div_const _]
  congr 1
  refine List.map_congr_left fun ej hej => ?_
  rw [integral_div]
  have hmax : ei.2.length + ej.2.length ≤ dMaxConv + 1 := by
    have h1 := jumpDeriv_len_le hei
    have h2 := jumpDeriv_len_le hej
    unfold dMaxPiece dMaxConv at *; omega
  rw [integral_evalTpLeft_mul_evalTpRight ei.1 ej.1 ei.2 ej.2 t hmax]
  split_ifs
  · rw [div_div, mul_comm ((xDen : ℝ) * (convFact : ℝ)) (scalePieceReal ^ 2), hden_eq]
  · simp

private lemma evalP_pMulH (p q : List Int) (x : ℝ) :
    evalP (pMulH p q) x = evalP p x * evalP q x := by
  induction p with
  | nil => simp [pMulH, evalP]
  | cons a as ih =>
    simp only [pMulH, evalP_cons]
    by_cases ha : a = 0
    · simp only [ha, beq_self_eq_true, ↓reduceIte, evalP_cons, Int.cast_zero, zero_add, ih]; ring
    · have hne : (a == 0) = false := by simp [ha]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, evalP_pAdd, evalP_pScale, evalP_cons,
        Int.cast_zero, zero_add, ih]
      ring

private lemma convDivAtH_eq (r : Nat) (hr : r ≤ dMaxConv) :
    (convDivAtH r : ℝ) = (convFact : ℝ) / (Nat.factorial r : ℝ) := by
  unfold convDivAtH
  rw [conv_div_data_eq]
  exact convDivAt_cast_real r hr

private lemma evalP_mulConvDivH_add (r : Nat) (p q : List Int) (u : ℝ) :
    evalP (mulConvDivH r (pAdd p q)) u =
      evalP (mulConvDivH r p) u + evalP (mulConvDivH r q) u := by
  induction p generalizing q r with
  | nil => simp [pAdd, mulConvDivH, evalP]
  | cons a as ih =>
    cases q with
    | nil => simp [pAdd, mulConvDivH, evalP]
    | cons b bs =>
      simp only [pAdd, mulConvDivH, evalP_cons]
      rw [ih (r + 1) bs]
      have hterm : ((if a + b == 0 then 0 else (a + b) * convDivAtH r : Int) : ℝ) =
          ((if a == 0 then 0 else a * convDivAtH r : Int) : ℝ) +
          ((if b == 0 then 0 else b * convDivAtH r : Int) : ℝ) := by
        by_cases hab : a + b = 0
        · have hsum0 : (a : ℝ) + (b : ℝ) = 0 := by exact_mod_cast hab
          have hab' : (a : ℝ) = -(b : ℝ) := by linarith
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
            simp [ha, hb, hab, Int.cast_mul, hab']
        · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
            simp [ha, hb, hab, Int.cast_mul, Int.cast_add]; ring
      rw [hterm]; ring

private lemma evalP_mulConvDivH_cons_zero_pMulH_nonneg (ji jj : List Int) {u : ℝ} (hu : 0 ≤ u)
    (hmax : ji.length + jj.length ≤ dMaxConv + 1) :
    evalP (mulConvDivH 0 (0 :: pMulH ji (pAltSign jj))) u =
      evalP (deltaWeightPolyFast ji jj) u := by
  have hmul_zero : evalP (mulConvDivH 0 (0 :: pMulH ji (pAltSign jj))) 0 = 0 := by
    simp [mulConvDivH, evalP]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [hmul_zero, evalP_deltaWeightPolyFast_zero ji jj hmax]
  · have hcoeff : ∀ (l1 l2 : List Int) (r : Nat) (x : ℝ),
        r + l1.length + l2.length ≤ dMaxConv + 2 →
        evalP (mulConvDivH r (pMulH l1 (pAltSign l2))) x =
        (convFact : ℝ) * ∑ i ∈ Finset.range l1.length, ∑ j ∈ Finset.range l2.length,
          (if j % 2 == 0 then (-1 : ℝ) else 1) * (l1[i]! : ℝ) * (l2[j]! : ℝ) *
            (x ^ (i + j) / (Nat.factorial (r + i + j) : ℝ)) := by
      intro l1 l2
      induction l1 with
      | nil => intro r x _; simp [pMulH, mulConvDivH, evalP]
      | cons a as ih =>
        intro r x hmx
        simp only [pMulH, List.length_cons] at hmx ⊢
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, List.getElem!_cons_zero]
        have hstep_r : ∀ (k : Nat) (q : List Int),
            evalP (mulConvDivH k (0 :: q)) x = x * evalP (mulConvDivH (k + 1) q) x := by
          intro k q; simp [mulConvDivH, evalP]
        have hscale_m : ∀ (c : Int) (k : Nat) (q : List Int),
            evalP (mulConvDivH k (pScale c q)) x = (c : ℝ) * evalP (mulConvDivH k q) x := by
          intro c k q; induction q generalizing k with
          | nil => simp [pScale, mulConvDivH, evalP]
          | cons b bs ihb =>
            simp only [pScale, mulConvDivH, evalP_cons]
            rw [ihb (k + 1)]
            by_cases hc : c = 0 <;> by_cases hb : b = 0 <;>
              simp [hc, hb, Int.cast_mul] <;> ring
        have hrow : ∀ (k : Nat) (q : List Int), k + q.length ≤ dMaxConv + 1 →
            evalP (mulConvDivH k (pAltSign q)) x =
            (convFact : ℝ) * ∑ j ∈ Finset.range q.length,
              (if j % 2 == 0 then (-1 : ℝ) else 1) * (q[j]! : ℝ) *
                (x ^ j / (Nat.factorial (k + j) : ℝ)) := by
          intro k q hkm
          have aux : ∀ (s : Nat) (l : List Int) (kk : Nat), kk + l.length ≤ dMaxConv + 1 →
              evalP (mulConvDivH kk (pAltSignAux s l)) x =
              (convFact : ℝ) * ∑ j ∈ Finset.range l.length,
                (if (s + j) % 2 == 0 then (-1 : ℝ) else 1) * (l[j]! : ℝ) *
                  (x ^ j / (Nat.factorial (kk + j) : ℝ)) := by
            intro s l; induction l generalizing s with
            | nil => intro kk _; simp [pAltSignAux, mulConvDivH, evalP]
            | cons u0 us ihu =>
              intro kk hku
              simp only [pAltSignAux, mulConvDivH, evalP_cons, List.length_cons] at hku ⊢
              rw [Finset.sum_range_succ']
              simp only [Nat.add_zero, List.getElem!_cons_zero]
              rw [ihu (s + 1) (kk + 1) (by omega)]
              have hhd : ((if (if s % 2 == 0 then -u0 else u0) == 0 then 0 else
                  (if s % 2 == 0 then -u0 else u0) * convDivAtH kk : Int) : ℝ) =
                  (convFact : ℝ) * ((if s % 2 == 0 then (-1 : ℝ) else 1) * (u0 : ℝ) *
                    (1 / (Nat.factorial kk : ℝ))) := by
                by_cases hu' : u0 = 0 <;> by_cases hs : s % 2 = 0 <;>
                  simp [hu', hs, Int.cast_mul, convDivAtH_eq kk (by omega)] <;> ring
              rw [hhd, pow_zero]
              have hsum2 : ∑ j ∈ Finset.range us.length,
                  (if (s + (j + 1)) % 2 == 0 then (-1 : ℝ) else 1) * ((u0 :: us)[j + 1]! : ℝ) *
                    (x ^ (j + 1) / (Nat.factorial (kk + (j + 1)) : ℝ)) =
                  x * ∑ j ∈ Finset.range us.length,
                    (if (s + 1 + j) % 2 == 0 then (-1 : ℝ) else 1) * (us[j]! : ℝ) *
                      (x ^ j / (Nat.factorial (kk + 1 + j) : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                have h1 : s + (j + 1) = s + 1 + j := by omega
                have h2 : kk + (j + 1) = kk + 1 + j := by omega
                simp only [h1, h2, List.getElem!_cons_succ, pow_succ]; ring
              rw [hsum2]; ring
          simpa [pAltSign] using aux 0 q k hkm
        have hsum_rest :
            ∑ i ∈ Finset.range as.length, ∑ j ∈ Finset.range l2.length,
              (if j % 2 == 0 then (-1 : ℝ) else 1) * ((a :: as)[i + 1]! : ℝ) * (l2[j]! : ℝ) *
                (x ^ (i + 1 + j) / (Nat.factorial (r + (i + 1) + j) : ℝ)) =
            x * ∑ i ∈ Finset.range as.length, ∑ j ∈ Finset.range l2.length,
              (if j % 2 == 0 then (-1 : ℝ) else 1) * (as[i]! : ℝ) * (l2[j]! : ℝ) *
                (x ^ (i + j) / (Nat.factorial (r + 1 + i + j) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : i + 1 + j = i + j + 1 := by omega
          have h2 : r + (i + 1) + j = r + 1 + i + j := by omega
          simp only [List.getElem!_cons_succ, h1, h2, pow_succ]; ring
        rw [hsum_rest]
        by_cases ha : a = 0
        · simp only [ha, beq_self_eq_true, ↓reduceIte, Int.cast_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
          rw [hstep_r r, ih (r + 1) x (by omega)]; ring
        · have hne : (a == 0) = false := by simp [ha]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [evalP_mulConvDivH_add, hscale_m a r, hrow r l2 (by omega), hstep_r r,
            ih (r + 1) x (by omega)]
          have hsum_a : (a : ℝ) * ((convFact : ℝ) * ∑ j ∈ Finset.range l2.length,
              (if j % 2 == 0 then (-1 : ℝ) else 1) * (l2[j]! : ℝ) *
                (x ^ j / (Nat.factorial (r + j) : ℝ))) =
              (convFact : ℝ) * ∑ j ∈ Finset.range l2.length,
                (if j % 2 == 0 then (-1 : ℝ) else 1) * (a : ℝ) * (l2[j]! : ℝ) *
                  (x ^ (0 + j) / (Nat.factorial (r + 0 + j) : ℝ)) := by
            rw [mul_left_comm (a : ℝ) (convFact : ℝ), Finset.mul_sum]
            refine congrArg ((convFact : ℝ) * ·) (Finset.sum_congr rfl fun j _ => ?_)
            simp only [Nat.zero_add, add_zero]; ring
          rw [hsum_a, mul_add, add_comm]
          simp only [add_zero]; ring
    rw [evalP_deltaWeightPolyFast_pos ji jj hu_pos hmax]
    simp only [mulConvDivH, evalP_cons, beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_add]
    rw [hcoeff ji jj 1 u (by omega)]
    rw [mul_left_comm u (convFact : ℝ), Finset.mul_sum]
    refine congrArg ((convFact : ℝ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tp_of_pos hu_pos]
    have h1 : 1 + i + j = i + j + 1 := by omega
    rw [h1, pow_succ]; ring

private lemma jumpDerivTableData_eq_jumpDerivTable :
    jumpDerivTableData = jumpDerivTable := by
  rw [jump_deriv_table_eq, jump_poly_table_eq, break_pts_data_eq]
  unfold jumpDerivTable
  simp [List.map_map, Function.comp_def]

private lemma evalP_deltaContribH_eq_nonneg (d : Int) {u : ℝ} (hu : u ≤ (d : ℝ)) :
    evalP (deltaContribH d) u = evalP (deltaContribAt d) u := by
  unfold deltaContribH deltaContribAt
  rw [evalP_shiftDeltaPoly]
  have hfold : ∀ (l1 l2 : List (Int × List Int)) (acc : List Int),
      evalP (mulConvDivH 0 (l1.foldl (fun a1 ei =>
        l2.foldl (fun a2 ej =>
          if ej.1 - ei.1 == d then pAdd a2 (0 :: pMulH ei.2 (pAltSign ej.2)) else a2) a1) acc))
        ((d : ℝ) - u) =
      evalP (mulConvDivH 0 acc) ((d : ℝ) - u) +
      (l1.map (fun ei => (l2.map (fun ej =>
        if ej.1 - ei.1 == d then
          evalP (mulConvDivH 0 (0 :: pMulH ei.2 (pAltSign ej.2))) ((d : ℝ) - u)
        else 0)).sum)).sum := by
    intro l1 l2
    have hinner : ∀ (lb : List (Int × List Int)) (ei : Int × List Int) (a0 : List Int),
        evalP (mulConvDivH 0 (lb.foldl (fun a2 ej =>
          if ej.1 - ei.1 == d then pAdd a2 (0 :: pMulH ei.2 (pAltSign ej.2)) else a2) a0))
          ((d : ℝ) - u) =
        evalP (mulConvDivH 0 a0) ((d : ℝ) - u) +
        (lb.map (fun ej =>
          if ej.1 - ei.1 == d then
            evalP (mulConvDivH 0 (0 :: pMulH ei.2 (pAltSign ej.2))) ((d : ℝ) - u)
          else 0)).sum := by
      intro lb ei; induction lb with
      | nil => intro a0; simp
      | cons ej rs ih =>
        intro a0; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]
        by_cases hc : (ej.1 - ei.1 == d) = true <;> simp [hc, evalP_mulConvDivH_add, add_assoc]
    induction l1 with
    | nil => intro acc; simp
    | cons ei rs ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, hinner, add_assoc]
  rw [jumpDerivTableData_eq_jumpDerivTable]
  have hraw := hfold jumpDerivTable jumpDerivTable []
  simp only [mulConvDivH, evalP_nil, beq_self_eq_true, ↓reduceIte, zero_add] at hraw
  rw [hraw]
  have hfoldR : ∀ (l1 l2 : List (Int × List Int)) (acc : List Int),
      evalP (l1.foldl (fun a1 ei =>
        l2.foldl (fun a2 ej =>
          if ej.1 - ei.1 == d then
            pAdd a2 (shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2))
          else a2) a1) acc) u =
      evalP acc u +
      (l1.map (fun ei => (l2.map (fun ej =>
        if ej.1 - ei.1 == d then
          evalP (shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2)) u
        else 0)).sum)).sum := by
    intro l1 l2
    have hinner : ∀ (lb : List (Int × List Int)) (ei : Int × List Int) (a0 : List Int),
        evalP (lb.foldl (fun a2 ej =>
          if ej.1 - ei.1 == d then
            pAdd a2 (shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2))
          else a2) a0) u =
        evalP a0 u +
        (lb.map (fun ej =>
          if ej.1 - ei.1 == d then
            evalP (shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2)) u
          else 0)).sum := by
      intro lb ei; induction lb with
      | nil => intro a0; simp
      | cons ej rs ih =>
        intro a0; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]
        by_cases hc : (ej.1 - ei.1 == d) = true <;> simp [hc, evalP_pAdd, add_assoc]
    induction l1 with
    | nil => intro acc; simp
    | cons ei rs ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, hinner, add_assoc]
  have hR := hfoldR jumpDerivTable jumpDerivTable []
  simp only [evalP_nil, zero_add] at hR
  rw [hR]
  refine congrArg List.sum (List.map_congr_left fun ei hei => ?_)
  refine congrArg List.sum (List.map_congr_left fun ej hej => ?_)
  split_ifs
  · rw [evalP_shiftDeltaPoly]
    have hmax : ei.2.length + ej.2.length ≤ dMaxConv + 1 := by
      have h1 := jumpDeriv_len_le hei; have h2 := jumpDeriv_len_le hej
      unfold dMaxPiece dMaxConv at *; omega
    exact evalP_mulConvDivH_cons_zero_pMulH_nonneg ei.2 ej.2 (sub_nonneg.mpr hu) hmax
  · rfl

private lemma evalP_fold_double_sum {α β : Type*} (l1 : List α) (l2 : List β)
    (P : α → β → Bool) (poly : α → β → List Int) (u : ℝ) :
    evalP (l1.foldl (fun acc a =>
      l2.foldl (fun acc2 b => if P a b then pAdd acc2 (poly a b) else acc2) acc) []) u =
    (l1.map (fun a => (l2.map (fun b => if P a b then evalP (poly a b) u else 0)).sum)).sum := by
  have hinner : ∀ (lb : List β) (a : α) (acc : List Int),
      evalP (lb.foldl (fun acc2 b => if P a b then pAdd acc2 (poly a b) else acc2) acc) u =
      evalP acc u + (lb.map (fun b => if P a b then evalP (poly a b) u else 0)).sum := by
    intro lb a
    induction lb with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases hp : P a b = true <;> simp [hp, evalP_pAdd, add_assoc]
  have houter : ∀ (la : List α) (acc : List Int),
      evalP (la.foldl (fun acc1 a =>
        l2.foldl (fun acc2 b => if P a b then pAdd acc2 (poly a b) else acc2) acc1) acc) u =
      evalP acc u + (la.map (fun a =>
        (l2.map (fun b => if P a b then evalP (poly a b) u else 0)).sum)).sum := by
    intro la
    induction la with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, hinner, add_assoc]
  simpa [evalP] using houter l1 []

private lemma evalP_initGPoly (u : ℝ) :
    evalP initGPoly u =
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          if decide (xDen ≤ ej.1 - ei.1) then
            evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u
          else 0)).sum)).sum := by
  unfold initGPoly
  exact evalP_fold_double_sum jumpDerivTable jumpDerivTable
    (fun ei ej => decide (xDen ≤ ej.1 - ei.1))
    (fun ei ej => shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u

private lemma evalP_deltaContribAt (d : Int) (u : ℝ) :
    evalP (deltaContribAt d) u =
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          if ej.1 - ei.1 == d then
            evalP (shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2)) u
          else 0)).sum)).sum := by
  unfold deltaContribAt
  exact evalP_fold_double_sum jumpDerivTable jumpDerivTable
    (fun ei ej => ej.1 - ei.1 == d)
    (fun ei ej => shiftDeltaPoly d (deltaWeightPolyFast ei.2 ej.2)) u

private lemma lagCell_vca_implies_ge {uL uR : Int} {gPoly : List Int}
    (hcheck : checkLagCellVcaFast uL uR gPoly = true)
    (hLR : uL < uR) {u : ℝ} (h1 : (uL : ℝ) ≤ u) (h2 : u ≤ (uR : ℝ)) :
    (tCertNum : ℝ) / (tCertDen : ℝ) ≤ evalP gPoly u / (gDen : ℝ) := by
  have hnH : (0 : ℝ) < ((uR - uL : Int) : ℝ) := by exact_mod_cast sub_pos.mpr hLR
  have htR : u ≤ ((uL : ℝ) + ((uR - uL : Int) : ℝ)) / ((1 : Int) : ℝ) := by
    push_cast; linarith
  have hnn := vcaCheckRecFast_sound 2 uL (uR - uL) 1 (by norm_num) hnH
    (pZeroSub (pScale tCertDen gPoly) (tCertNum * gDen)) hcheck (by simpa using h1) htR
  rw [evalP_pZeroSub, evalP_pScale, Int.cast_mul] at hnn
  have htd := tCertDen_pos_real
  have hgd := gDen_pos_real
  rw [div_le_div_iff₀ htd hgd]
  linarith


private lemma isStrictlySorted_insertSortedUnique {x : Int} {l : List Int}
    (hs : isStrictlySortedAux l = true) :
    isStrictlySortedAux (insertSortedUnique x l) = true := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSortedUnique]
    split_ifs with hlt heq
    · simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, hs⟩
    · exact hs
    · have hgt : y < x := by
        simp only [beq_iff_eq] at heq; omega
      cases ys with
      | nil =>
        simp only [insertSortedUnique, isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hgt, trivial⟩
      | cons z zs =>
        simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hs
        have ih' := ih hs.2
        simp only [insertSortedUnique] at ih' ⊢
        split_ifs at ih' ⊢ with hxz heqz
        · simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hgt, hxz, hs.2⟩
        · simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hs.1, hs.2⟩
        · simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hs.1, ih'⟩

private lemma nodup_of_isStrictlySorted {l : List Int} (hs : isStrictlySortedAux l = true) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_singleton _
    | cons b bs =>
      simp only [isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hs
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hs.2⟩
      have hle := isStrictlySorted_head_le hs.2 hm
      omega

private lemma evalP_initGPolyH_le {u : ℝ} (hu : u ≤ (xDen : ℝ)) :
    evalP initGPolyH u =
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          if xDen ≤ ej.1 - ei.1 then
            evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u
          else 0)).sum)).sum := by
  have hgen : ∀ (jt : List (Int × List Int)) (ds : List Int),
      ds = jt.foldl (fun acc ei =>
        jt.foldl (fun acc2 ej =>
          let d := ej.1 - ei.1
          if decide (xDen ≤ d) then insertSortedUnique d acc2 else acc2) acc) [] →
      (∀ d ∈ ds, xDen ≤ d) ∧ ds.Nodup ∧
      (∀ ei ∈ jt, ∀ ej ∈ jt, xDen ≤ ej.1 - ei.1 → ej.1 - ei.1 ∈ ds) := by
    intro jt ds hdef; subst hdef
    have hinner : ∀ (lb : List (Int × List Int)) (ei : Int × List Int) (acc : List Int),
        isStrictlySortedAux acc = true → (∀ z ∈ acc, xDen ≤ z) →
        let res := lb.foldl (fun a2 ej =>
          if decide (xDen ≤ ej.1 - ei.1) then insertSortedUnique (ej.1 - ei.1) a2 else a2) acc
        isStrictlySortedAux res = true ∧ (∀ z ∈ res, xDen ≤ z) ∧ (∀ z ∈ acc, z ∈ res) ∧
        (∀ ej ∈ lb, xDen ≤ ej.1 - ei.1 → ej.1 - ei.1 ∈ res) := by
      intro lb ei; induction lb with
      | nil => intro acc hs hge; exact ⟨hs, hge, fun _ h => h, fun _ h => by simp at h⟩
      | cons ej rs ih =>
        intro acc hs hge; simp only [List.foldl_cons]
        set acc1 := if decide (xDen ≤ ej.1 - ei.1) then insertSortedUnique (ej.1 - ei.1) acc else acc
        have hs1 : isStrictlySortedAux acc1 = true := by
          unfold acc1; split_ifs; exact isStrictlySorted_insertSortedUnique hs; exact hs
        have hge1 : ∀ z ∈ acc1, xDen ≤ z := by
          intro z hz; unfold acc1 at hz; split_ifs at hz with hc
          · simp only [decide_eq_true_eq] at hc
            rcases mem_insertSortedUnique.mp hz with rfl | hz'; exact hc; exact hge z hz'
          · exact hge z hz
        have hsub1 : ∀ z ∈ acc, z ∈ acc1 := by
          intro z hz; unfold acc1; split_ifs; exact mem_insertSortedUnique.mpr (Or.inr hz); exact hz
        have ⟨hsr, hger, hsubr, hmemr⟩ := ih acc1 hs1 hge1
        refine ⟨hsr, hger, fun z hz => hsubr z (hsub1 z hz), fun ej' hej' hle => ?_⟩
        rcases List.mem_cons.mp hej' with rfl | hej''
        · exact hsubr _ (by unfold acc1; simp [hle, mem_insertSortedUnique])
        · exact hmemr ej' hej'' hle
    have houter : ∀ (la : List (Int × List Int)) (acc : List Int),
        isStrictlySortedAux acc = true → (∀ z ∈ acc, xDen ≤ z) →
        let res := la.foldl (fun a1 ei =>
          jt.foldl (fun a2 ej =>
            if decide (xDen ≤ ej.1 - ei.1) then insertSortedUnique (ej.1 - ei.1) a2 else a2) a1) acc
        isStrictlySortedAux res = true ∧ (∀ z ∈ res, xDen ≤ z) ∧ (∀ z ∈ acc, z ∈ res) ∧
        (∀ ei ∈ la, ∀ ej ∈ jt, xDen ≤ ej.1 - ei.1 → ej.1 - ei.1 ∈ res) := by
      intro la; induction la with
      | nil => intro acc hs hge; exact ⟨hs, hge, fun _ h => h, fun _ h => by simp at h⟩
      | cons ei rs ih =>
        intro acc hs hge; simp only [List.foldl_cons]
        have ⟨hs1, hge1, hsub1, hmem1⟩ := hinner jt ei acc hs hge
        have ⟨hsr, hger, hsubr, hmemr⟩ := ih _ hs1 hge1
        refine ⟨hsr, hger, fun z hz => hsubr z (hsub1 z hz), fun ei' hei' ej hej hle => ?_⟩
        rcases List.mem_cons.mp hei' with rfl | hei''
        · exact hsubr _ (hmem1 ej hej hle)
        · exact hmemr ei' hei'' ej hej hle
    have ⟨hds_s, hds_g, _, hds_c⟩ := houter jt [] rfl (fun _ h => by simp at h)
    exact ⟨hds_g, nodup_of_isStrictlySorted hds_s, hds_c⟩
  have hfold_eval : ∀ (l : List Int) (acc : List Int),
      evalP (l.foldl (fun a d => pAdd a (deltaContribH d)) acc) u =
        evalP acc u + (l.map (fun d => evalP (deltaContribH d) u)).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons d rs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalP_pAdd, add_assoc]
  have hswap : ∀ (jt : List (Int × List Int)) (l : List Int) (f : Int → Int × List Int → Int × List Int → ℝ),
      (l.map (fun d => (jt.map (fun ei => (jt.map (fun ej => f d ei ej)).sum)).sum)).sum =
      (jt.map (fun ei => (jt.map (fun ej => (l.map (fun d => f d ei ej)).sum)).sum)).sum := by
    intro jt l f
    have hadd : ∀ {α : Type} (m : List α) (g1 g2 : α → ℝ),
        (m.map g1).sum + (m.map g2).sum = (m.map (fun x => g1 x + g2 x)).sum := by
      intro α m g1 g2; induction m with | nil => simp | cons a r ihr => simp only [List.map_cons, List.sum_cons]; rw [← ihr]; ring
    induction l with
    | nil => simp
    | cons d rs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [hadd jt]
      exact congrArg List.sum (List.map_congr_left fun ei _ => hadd jt _ _)
  have hind_sum : ∀ (l : List Int) (x : Int) (v : ℝ), l.Nodup →
      (l.map (fun d => if x == d then v else 0)).sum = if x ∈ l then v else 0 := by
    intro l x v hnd; induction l with
    | nil => simp
    | cons d rs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
      by_cases hx : x = d
      · subst hx; simp [hnd.1]
      · simp [hx]
  have hda : ∀ d : Int, evalP (deltaContribAt d) u =
      (jumpDerivTable.map (fun ei => (jumpDerivTable.map (fun ej =>
        if ej.1 - ei.1 == d then
          evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u
        else 0)).sum)).sum := by
    intro d
    rw [evalP_deltaContribAt]
    refine congrArg List.sum (List.map_congr_left fun ei _ => ?_)
    refine congrArg List.sum (List.map_congr_left fun ej _ => ?_)
    split_ifs with hc
    · rw [show ej.1 - ei.1 = d by simpa using hc]
    · rfl
  have hfinish : ∀ (ds : List Int),
      (∀ d ∈ ds, xDen ≤ d) → ds.Nodup →
      (∀ ei ∈ jumpDerivTable, ∀ ej ∈ jumpDerivTable, xDen ≤ ej.1 - ei.1 → ej.1 - ei.1 ∈ ds) →
      (ds.map (fun d => evalP (deltaContribH d) u)).sum =
      (jumpDerivTable.map (fun ei => (jumpDerivTable.map (fun ej =>
        if xDen ≤ ej.1 - ei.1 then
          evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u
        else 0)).sum)).sum := by
    intro ds hds_ge hds_nd hds_cov
    rw [congrArg List.sum (List.map_congr_left fun d hd =>
      evalP_deltaContribH_eq_nonneg d (le_trans hu (by exact_mod_cast hds_ge d hd)))]
    rw [congrArg List.sum (List.map_congr_left fun d _ => hda d)]
    rw [hswap]
    refine congrArg List.sum (List.map_congr_left fun ei hei => ?_)
    refine congrArg List.sum (List.map_congr_left fun ej hej => ?_)
    have hval := hind_sum ds (ej.1 - ei.1)
      (evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u) hds_nd
    rw [hval]
    by_cases hge : xDen ≤ ej.1 - ei.1
    · simp only [hge, hds_cov ei hei ej hej hge, ↓reduceIte]
    · have hnm : ej.1 - ei.1 ∉ ds := fun hm => hge (hds_ge _ hm)
      simp only [hge, hnm, ↓reduceIte]
  unfold initGPolyH
  rw [jumpDerivTableData_eq_jumpDerivTable, hfold_eval, evalP_nil, zero_add]
  have ⟨hds_ge, hds_nd, hds_cov⟩ := hgen jumpDerivTable _ rfl
  exact hfinish _ hds_ge hds_nd hds_cov

private lemma lagChainOk_sound (uHi : Int) (gCur : List Int)
    (entries : List (Int × Int × Int × List Int × List Int)) (uEnd : Int) (gEnd : List Int)
    (hchain : lagChainOk uHi gCur entries uEnd gEnd)
    (hend_vca : checkLagCellVcaFast 0 uEnd gEnd = true)
    (hsort : isStrictlySortedAux (uHi :: entries.map (fun e => e.2.2.1)).reverse = true)
    (huHi_pos : 0 < uHi)
    (hds_pos : ∀ e ∈ entries, 0 < e.2.2.1)
    (hinv : ∀ {u : ℝ}, u ≤ (uHi : ℝ) →
      evalP gCur u =
        (jumpDerivTable.map (fun ei =>
          (jumpDerivTable.map (fun ej =>
            if uHi ≤ ej.1 - ei.1 then
              evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u
            else 0)).sum)).sum)
    (hgap : ∀ ei ∈ jumpDerivTable, ∀ ej ∈ jumpDerivTable,
      0 < ej.1 - ei.1 → ej.1 - ei.1 < uHi → ej.1 - ei.1 ∈ entries.map (fun e => e.2.2.1))
    {u : ℝ} (h0 : 0 ≤ u) (hhi : u ≤ (uHi : ℝ)) :
    (tCertNum : ℝ) / (tCertDen : ℝ) ≤
      (jumpDerivTable.map (fun ei =>
        (jumpDerivTable.map (fun ej =>
          if u < ((ej.1 - ei.1 : Int) : ℝ) then
            evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u
          else 0)).sum)).sum / (gDen : ℝ) := by
  have hmatch_at : ∀ {uHi' : Int} {gCur' : List Int} {lo u' : ℝ},
      (∀ {x : ℝ}, x ≤ (uHi' : ℝ) →
        evalP gCur' x =
          (jumpDerivTable.map (fun ei =>
            (jumpDerivTable.map (fun ej =>
              if uHi' ≤ ej.1 - ei.1 then
                evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) x
              else 0)).sum)).sum) →
      (∀ ei ∈ jumpDerivTable, ∀ ej ∈ jumpDerivTable,
        ej.1 - ei.1 < uHi' → ((ej.1 - ei.1 : Int) : ℝ) ≤ lo) →
      lo ≤ u' → u' ≤ (uHi' : ℝ) →
      evalP gCur' u' =
        (jumpDerivTable.map (fun ei =>
          (jumpDerivTable.map (fun ej =>
            if u' < ((ej.1 - ei.1 : Int) : ℝ) then
              evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u'
            else 0)).sum)).sum := by
    intro uHi' gCur' lo u' hinv' hle_lo hlo hu_hi
    rw [hinv' hu_hi]
    congr 1; refine List.map_congr_left fun ei hei => ?_
    congr 1; refine List.map_congr_left fun ej hej => ?_
    have hmax : ei.2.length + ej.2.length ≤ dMaxConv + 1 := by
      have h1 := jumpDeriv_len_le hei; have h2 := jumpDeriv_len_le hej
      unfold dMaxPiece dMaxConv at *; omega
    by_cases hge : uHi' ≤ ej.1 - ei.1
    · simp only [hge, ↓reduceIte]
      have hgeR : (uHi' : ℝ) ≤ ((ej.1 - ei.1 : Int) : ℝ) := by exact_mod_cast hge
      by_cases hlt : u' < ((ej.1 - ei.1 : Int) : ℝ)
      · simp only [hlt, ↓reduceIte]
      · have heq : u' = ((ej.1 - ei.1 : Int) : ℝ) := le_antisymm (le_trans hu_hi hgeR) (le_of_not_gt hlt)
        simp only [hlt, ↓reduceIte]; rw [evalP_shiftDeltaPoly, heq, sub_self, evalP_deltaWeightPolyFast_zero ei.2 ej.2 hmax]
    · simp only [hge, ↓reduceIte]
      have hlt_lo : ((ej.1 - ei.1 : Int) : ℝ) ≤ lo := hle_lo ei hei ej hej (lt_of_not_ge hge)
      simp only [show ¬ (u' < ((ej.1 - ei.1 : Int) : ℝ)) by linarith, ↓reduceIte]
  induction entries generalizing uHi gCur with
  | nil =>
    rcases hchain with ⟨rfl, hgeq⟩
    have hge := lagCell_vca_implies_ge hend_vca huHi_pos (by simpa using h0) hhi
    rw [← evalP_of_pEq hgeq] at hge
    have hlo : ∀ ei ∈ jumpDerivTable, ∀ ej ∈ jumpDerivTable,
        ej.1 - ei.1 < uHi → ((ej.1 - ei.1 : Int) : ℝ) ≤ (0 : ℝ) := by
      intro ei hei ej hej hlt
      by_cases hpos : 0 < ej.1 - ei.1
      · exact False.elim (by simpa using hgap ei hei ej hej hpos hlt)
      · exact_mod_cast le_of_not_gt hpos
    rwa [hmatch_at hinv hlo h0 hhi] at hge
  | cons e rest ih =>
    rcases hchain with ⟨⟨he_uL, he_uR, he_vca, he_gcur, he_step⟩, hrest⟩
    simp only [List.map_cons] at hsort hgap
    have ⟨hd_lt, hsort_rest⟩ := isStrictlySorted_reverse_step hsort
    have hd_pos : 0 < e.2.2.1 := hds_pos e (List.mem_cons_self ..)
    by_cases hdu : (e.2.2.1 : ℝ) ≤ u
    · have hlt_pair : e.1 < e.2.1 := by rw [he_uL, he_uR]; exact hd_lt
      have hge := lagCell_vca_implies_ge (u := u) he_vca hlt_pair (by rw [he_uL]; exact hdu) (by rw [he_uR]; exact hhi)
      rw [evalP_of_pEq he_gcur] at hge
      have hlo : ∀ ei ∈ jumpDerivTable, ∀ ej ∈ jumpDerivTable,
          ej.1 - ei.1 < uHi → ((ej.1 - ei.1 : Int) : ℝ) ≤ (e.2.2.1 : ℝ) := by
        intro ei hei ej hej hlt
        by_cases hpos : 0 < ej.1 - ei.1
        · rcases List.mem_cons.mp (hgap ei hei ej hej hpos hlt) with heq | hmr
          · rw [heq]
          · exact_mod_cast isStrictlyDesc_head_ge hsort_rest (List.mem_cons_of_mem _ hmr)
        · exact_mod_cast le_trans (le_of_not_gt hpos) hd_pos.le
      rw [hmatch_at hinv hlo hdu hhi] at hge
      exact hge
    · have hud : u ≤ (e.2.2.1 : ℝ) := le_of_not_ge hdu
      have hinv_next : ∀ {u' : ℝ}, u' ≤ (e.2.2.1 : ℝ) →
          evalP e.2.2.2.2 u' =
            (jumpDerivTable.map (fun ei =>
              (jumpDerivTable.map (fun ej =>
                if e.2.2.1 ≤ ej.1 - ei.1 then
                  evalP (shiftDeltaPoly (ej.1 - ei.1) (deltaWeightPolyFast ei.2 ej.2)) u'
                else 0)).sum)).sum := by
        intro u' hu'
        rw [evalP_of_pEq he_step, evalP_pAdd, evalP_of_pEq he_gcur,
          hinv (le_trans hu' (by exact_mod_cast hd_lt.le)),
          evalP_deltaContribH_eq_nonneg e.2.2.1 hu', evalP_deltaContribAt]
        have hsum_add : ∀ (l1 : List (Int × List Int)) (f1 f2 : Int × List Int → ℝ),
            (l1.map f1).sum + (l1.map f2).sum = (l1.map (fun x => f1 x + f2 x)).sum := by
          intro l1 f1 f2; induction l1 with | nil => simp | cons a r ihr => simp only [List.map_cons, List.sum_cons]; rw [← ihr]; ring
        rw [hsum_add]; refine congrArg List.sum (List.map_congr_left fun ei hei => ?_)
        rw [hsum_add]; refine congrArg List.sum (List.map_congr_left fun ej hej => ?_)
        by_cases hge_hi : uHi ≤ ej.1 - ei.1
        · have hge_d : e.2.2.1 ≤ ej.1 - ei.1 := le_trans hd_lt.le hge_hi
          have hne_d : ¬ (ej.1 - ei.1 = e.2.2.1) := by omega
          simp [hge_hi, hge_d, hne_d]
        · by_cases heq_d : ej.1 - ei.1 = e.2.2.1
          · simp [heq_d, show ¬ (uHi ≤ e.2.2.1) by omega]
          · have hnot_d : ¬ (e.2.2.1 ≤ ej.1 - ei.1) := by
              intro hle; have hgt_d : e.2.2.1 < ej.1 - ei.1 := lt_of_le_of_ne hle (Ne.symm heq_d)
              have hpos : 0 < ej.1 - ei.1 := lt_trans hd_pos hgt_d
              rcases List.mem_cons.mp (hgap ei hei ej hej hpos (lt_of_not_ge hge_hi)) with heq | hm
              · exact heq_d heq
              · have := isStrictlyDesc_head_ge hsort_rest (List.mem_cons_of_mem _ hm); omega
            simp [hge_hi, hnot_d, heq_d]
      have hgap_next : ∀ ei ∈ jumpDerivTable, ∀ ej ∈ jumpDerivTable,
          0 < ej.1 - ei.1 → ej.1 - ei.1 < e.2.2.1 → ej.1 - ei.1 ∈ rest.map (fun x => x.2.2.1) := by
        intro ei hei ej hej hpos hlt
        rcases List.mem_cons.mp (hgap ei hei ej hej hpos (lt_trans hlt hd_lt)) with heq | hm
        · omega
        · exact hm
      rw [he_uL] at hrest
      exact ih e.2.2.1 e.2.2.2.2 hrest hsort_rest hd_pos
        (fun x hx => hds_pos x (List.mem_cons_of_mem _ hx)) hinv_next hgap_next hud

private lemma lagDeltas_pos_lt_xDen : ∀ d ∈ allLagDeltas, 0 < d ∧ d < xDen := by
  have hinner : ∀ (pts : List Int) (acc : List Int) (a : Int),
      (∀ z ∈ acc, 0 < z ∧ z < xDen) →
      ∀ z ∈ pts.foldl (fun acc2 b =>
        let d := b - a
        if decide (0 < d) && decide (d < xDen) then insertSortedUnique d acc2 else acc2) acc,
        0 < z ∧ z < xDen := by
    intro pts; induction pts with
    | nil => intro acc _ hacc; exact hacc
    | cons c cs ih =>
      intro acc a hacc z hz
      simp only [List.foldl_cons] at hz
      refine ih _ a ?_ z hz
      intro w hw; split_ifs at hw with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases mem_insertSortedUnique.mp hw with rfl | hw'
        · exact hcond
        · exact hacc w hw'
      · exact hacc w hw
  have houter : ∀ (pts1 : List Int) (acc : List Int),
      (∀ z ∈ acc, 0 < z ∧ z < xDen) →
      ∀ z ∈ pts1.foldl (fun a1 xi' =>
        allBreakPts.foldl (fun a2 xj' =>
          let d := xj' - xi'
          if decide (0 < d) && decide (d < xDen) then insertSortedUnique d a2 else a2) a1) acc,
        0 < z ∧ z < xDen := by
    intro pts1; induction pts1 with
    | nil => intro acc hacc; exact hacc
    | cons c cs ih =>
      intro acc hacc z hz
      simp only [List.foldl_cons] at hz
      exact ih _ (fun w hw => hinner allBreakPts acc c hacc w hw) z hz
  unfold allLagDeltas
  exact houter allBreakPts [] (fun _ h => by simp at h)

private lemma mem_allLagDeltas_of_bounds {xi xj : Int} (hi : xi ∈ allBreakPts) (hj : xj ∈ allBreakPts)
    (hpos : 0 < xj - xi) (hlt : xj - xi < xDen) :
    xj - xi ∈ allLagDeltas := by
  unfold allLagDeltas
  have hinner : ∀ (pts : List Int) (acc : List Int) (a : Int),
      (∀ z ∈ acc, z ∈ pts.foldl (fun acc2 b =>
        let d := b - a
        if decide (0 < d) && decide (d < xDen) then insertSortedUnique d acc2 else acc2) acc) ∧
      (∀ b ∈ pts, 0 < b - a → b - a < xDen →
        b - a ∈ pts.foldl (fun acc2 b =>
          let d := b - a
          if decide (0 < d) && decide (d < xDen) then insertSortedUnique d acc2 else acc2) acc) := by
    intro pts; induction pts with
    | nil => intro acc a; exact ⟨fun z hz => hz, fun _ h => by simp at h⟩
    | cons c cs ih =>
      intro acc a; simp only [List.foldl_cons]
      set acc1 := if decide (0 < c - a) && decide (c - a < xDen) then insertSortedUnique (c - a) acc else acc
      have ⟨hsub1, hmem1⟩ := ih acc1 a
      have hacc_sub : ∀ z ∈ acc, z ∈ acc1 := by
        intro z hz; unfold acc1; split_ifs; exact mem_insertSortedUnique.mpr (Or.inr hz); exact hz
      refine ⟨fun z hz => hsub1 z (hacc_sub z hz), fun b hb hp hl => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsub1 _ (by unfold acc1; simp only [hp, hl, decide_true, Bool.and_self, ↓reduceIte]; exact mem_insertSortedUnique.mpr (Or.inl rfl))
      · exact hmem1 b hb' hp hl
  have houter : ∀ (pts1 : List Int) (acc : List Int),
      ∀ a ∈ pts1, ∀ b ∈ allBreakPts, 0 < b - a → b - a < xDen →
        b - a ∈ pts1.foldl (fun a1 xi' =>
          allBreakPts.foldl (fun a2 xj' =>
            let d := xj' - xi'
            if decide (0 < d) && decide (d < xDen) then insertSortedUnique d a2 else a2) a1) acc := by
    intro pts1; induction pts1 with
    | nil => intro _ _ ha; simp at ha
    | cons c cs ih =>
      intro acc a ha b hb hp hl; simp only [List.foldl_cons]
      set acc1 := allBreakPts.foldl (fun a2 xj' =>
        let d := xj' - c
        if decide (0 < d) && decide (d < xDen) then insertSortedUnique d a2 else a2) acc
      have hmono : ∀ (l : List Int) (a0 : List Int) (z : Int), z ∈ a0 →
          z ∈ l.foldl (fun a1 xi' =>
            allBreakPts.foldl (fun a2 xj' =>
              let d := xj' - xi'
              if decide (0 < d) && decide (d < xDen) then insertSortedUnique d a2 else a2) a1) a0 := by
        intro l; induction l with
        | nil => intro a0 z hz; exact hz
        | cons x xs ihx =>
          intro a0 z hz; simp only [List.foldl_cons]
          exact ihx _ z ((hinner allBreakPts a0 x).1 z hz)
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hmono cs acc1 (b - a) ((hinner allBreakPts acc a).2 b hb hp hl)
      · exact ih acc1 a ha' b hb hp hl
  exact houter allBreakPts [] xi hi xj hj hpos hlt

private lemma conv_lower_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (tCertNum : ℝ) / (tCertDen : ℝ) ≤ ∫ x, fWitness x * fWitness (x + t) := by
  rw [fWitness_conv_integral_eq_sum]
  set u := (xDen : ℝ) * t
  have hu0 : 0 ≤ u := mul_nonneg xDen_pos_real.le ht.1
  have hu1 : u ≤ (xDen : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht.2 xDen_pos_real.le
    simpa [u] using this
  have hds_eq : flatLagEntries.map (fun e => e.2.2.1) = allLagDeltas.reverse := by
    rw [flatLagDs_eq, lag_ds_flat_eq, lag_deltas_data_eq]
  have hsort_all : isStrictlySortedAux (xDen :: flatLagEntries.map (fun e => e.2.2.1)).reverse = true := by
    rw [hds_eq, List.reverse_cons, List.reverse_reverse]
    have hs := lag_deltas_sorted_ok
    unfold checkAllLagDeltasSorted at hs
    have aux : ∀ (l : List Int) (y : Int), isStrictlySortedAux l = true →
        (∀ x ∈ l, x < y) → isStrictlySortedAux (l ++ [y]) = true := by
      intro l y hl hlt
      induction l with
      | nil => rfl
      | cons a rest ih =>
        cases rest with
        | nil =>
          simp only [List.cons_append, List.nil_append, isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlt a (List.mem_cons_self ..), trivial⟩
        | cons b bs =>
          simp only [List.cons_append, isStrictlySortedAux, Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
          exact ⟨hl.1, ih hl.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
    exact aux allLagDeltas xDen hs (fun x hx => (lagDeltas_pos_lt_xDen x hx).2)
  have hpos_all : ∀ e ∈ flatLagEntries, 0 < e.2.2.1 := by
    intro e he
    have hm : e.2.2.1 ∈ flatLagEntries.map (fun x => x.2.2.1) := List.mem_map_of_mem he
    rw [hds_eq, List.mem_reverse] at hm
    exact (lagDeltas_pos_lt_xDen _ hm).1
  have hgap_all : ∀ ei ∈ jumpDerivTable, ∀ ej ∈ jumpDerivTable,
      0 < ej.1 - ei.1 → ej.1 - ei.1 < xDen → ej.1 - ei.1 ∈ flatLagEntries.map (fun e => e.2.2.1) := by
    intro ei hei ej hej hpos hlt; rw [hds_eq, List.mem_reverse]
    have hi : ei.1 ∈ allBreakPts := by rcases List.mem_map.mp hei with ⟨p, hp, rfl⟩; exact hp
    have hj : ej.1 ∈ allBreakPts := by rcases List.mem_map.mp hej with ⟨p, hp, rfl⟩; exact hp
    exact mem_allLagDeltas_of_bounds hi hj hpos hlt
  have hend : checkLagCellVcaFast 0 cellUR_54 cellG_54 = true := by
    have h := lag_vca_54_ok; rwa [lag_ul54_eq] at h
  exact lagChainOk_sound xDen initGPolyH flatLagEntries cellUR_54 cellG_54
    flatLagChain_ok hend hsort_all xDen_pos_int hpos_all evalP_initGPolyH_le hgap_all hu0 hu1


theorem c1c_lower_bound (C : ℝ) (hC : AdmissibleC1c C) :
    (410378195722515456620959705443425185743805 : ℝ) / 10 ^ 42 ≤ C := by
  obtain ⟨t, ht, hle⟩ := hC fWitness fWitness_nonneg fWitness_integrable (fun t _ => fWitness_conv_integrable t)
  have hconv := conv_lower_bound ht
  rw [fWitness_integral] at hle
  have hcomb : (tCertNum : ℝ) / (tCertDen : ℝ) ≤
      C * ((totalMassInt : ℝ) / (massDen : ℝ)) ^ 2 := le_trans hconv hle
  have hmi := mass_ineq_ok
  unfold checkMassIneq at hmi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmi
  have hMpos : (0 : ℝ) < (totalMassInt : ℝ) / (massDen : ℝ) :=
    div_pos (by exact_mod_cast hmi.1) massDen_pos_real
  have hM2pos : (0 : ℝ) < ((totalMassInt : ℝ) / (massDen : ℝ)) ^ 2 := sq_pos_of_pos hMpos
  have hineqR : (targetNum : ℝ) * (tCertDen : ℝ) * (totalMassInt : ℝ) ^ 2 ≤
      (tCertNum : ℝ) * (targetDen : ℝ) * (massDen : ℝ) ^ 2 := by
    have hcast : ((targetNum * tCertDen * totalMassInt * totalMassInt : Int) : ℝ) ≤
        ((tCertNum * targetDen * massDen * massDen : Int) : ℝ) := by exact_mod_cast hmi.2
    push_cast at hcast; linarith
  have hratio : (targetNum : ℝ) / (targetDen : ℝ) * ((totalMassInt : ℝ) / (massDen : ℝ)) ^ 2 ≤
      (tCertNum : ℝ) / (tCertDen : ℝ) := by
    have htd := tCertDen_pos_real
    have hgd := targetDen_pos_real
    have hmd := massDen_pos_real
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (mul_pos hgd (sq_pos_of_pos hmd)) htd]
    linarith
  have hfin : (targetNum : ℝ) / (targetDen : ℝ) * ((totalMassInt : ℝ) / (massDen : ℝ)) ^ 2 ≤
      C * ((totalMassInt : ℝ) / (massDen : ℝ)) ^ 2 := le_trans hratio hcomb
  have hres : (targetNum : ℝ) / (targetDen : ℝ) ≤ C := le_of_mul_le_mul_right hfin hM2pos
  have hlit : (410378195722515456620959705443425185743805 : ℝ) / 10 ^ 42 =
      (targetNum : ℝ) / (targetDen : ℝ) := by
    unfold targetNum targetDen; norm_num
  rw [hlit]
  exact hres

end C1cLB
