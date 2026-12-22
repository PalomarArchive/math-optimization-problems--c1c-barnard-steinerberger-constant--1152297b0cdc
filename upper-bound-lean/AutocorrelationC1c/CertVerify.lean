module

public import AutocorrelationC1c.DoubledClosure
public import AutocorrelationC1c.BernsteinCert
public import AutocorrelationC1c.CertData
public import AutocorrelationC1c.CertCheck

@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory


noncomputable def q (z : Int) : ℝ := (z : ℝ) / (certScale : ℝ)
noncomputable def qK (z : Int) : ℝ := (z : ℝ) / (kerScale : ℝ)
noncomputable def qT (z : Int) : ℝ := (z : ℝ) / (dualTrigScale : ℝ)

private theorem certScale_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
private theorem kerScale_pos : (0 : ℝ) < (kerScale : ℝ) := by norm_num [kerScale]
private theorem dualTrigScale_pos : (0 : ℝ) < (dualTrigScale : ℝ) := by norm_num [dualTrigScale]

private theorem linear_le_of_endpoints {α β w lo hi ub : ℝ}
    (hlo : lo ≤ w) (hhi : w ≤ hi) (hl : α + β * lo ≤ ub) (hr : α + β * hi ≤ ub) :
    α + β * w ≤ ub := by
  rcases le_total 0 β with h | h <;> nlinarith


private theorem polyAddInt_length (a b : List Int) :
    (polyAddInt a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [polyAddInt]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAddInt]
    | cons y ys => simp [polyAddInt, ih ys, Nat.succ_max_succ]


private theorem polyAddLinearInt_length (cs : List Int) (sc c0 c1 : Int) (hge : 2 ≤ cs.length) :
    (polyAddLinearInt cs sc c0 c1).length = cs.length := by
  unfold polyAddLinearInt polyScaleInt
  rw [polyAddInt_length, List.length_map]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem evalMono_polyAddLinearInt (cs : List Int) (sc c0 c1 : Int) (t : ℝ) :
    evalMonoInt (polyAddLinearInt cs sc c0 c1) t =
      (sc : ℝ) * evalMonoInt cs t + (c0 : ℝ) + (c1 : ℝ) * t := by
  unfold polyAddLinearInt
  rw [evalMono_polyAddInt, evalMono_polyScaleInt]
  simp [evalMonoInt, evalMono]; ring

private theorem evalChebAux_map_div (zs : List Int) (S : ℝ) (j : Nat) (t : ℝ) :
    evalChebAux (zs.map (fun z : Int => (z : ℝ) / S)) j t =
      evalChebAux (zs.map (fun z : Int => (z : ℝ))) j t / S := by
  induction zs generalizing j with
  | nil => simp [evalChebAux]
  | cons z rest ih =>
    simp only [List.map_cons, evalChebAux, ih (j + 1)]
    ring

private theorem trigKernel_eq_evalChebAux (p : List ℝ) (j : Nat) (u : ℝ) :
    ∑ i ∈ Finset.range p.length, p.getD i 0 * Real.cos (((i + j : Nat) : ℝ) * freqX0 * u) =
      evalChebAux p j (Real.cos (freqX0 * u)) := by
  induction p generalizing j with
  | nil => simp [evalChebAux]
  | cons a rest ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
      Nat.zero_add, evalChebAux]
    have h1 : ∀ i : Nat, i + 1 + j = i + (j + 1) := fun i => by omega
    simp_rw [h1]
    rw [ih (j + 1), mul_assoc (j : ℝ) freqX0 u, ← chebT_cos j (freqX0 * u), add_comm]

theorem trigKernel_eq_evalMonoInt (zs : List Int) (u : ℝ) :
    trigKernel (zs.map qK) u =
      evalMonoInt (chebToMonoInt zs) (Real.cos (freqX0 * u)) / (kerScale : ℝ) := by
  unfold trigKernel qK
  have h1 := trigKernel_eq_evalChebAux (zs.map (fun z : Int => (z : ℝ) / (kerScale : ℝ))) 0 u
  simp only [Nat.add_zero] at h1
  rw [h1]
  change evalCheb (zs.map (fun z : Int => (z : ℝ) / (kerScale : ℝ))) (Real.cos (freqX0 * u)) = _
  unfold evalCheb
  rw [evalChebAux_map_div, ← evalCheb, ← chebToMonoInt_sound]


theorem deltaHi_lo : q deltaLoCapS ≤ deltaHi := by
  unfold q deltaHi
  have hden : (0 : ℝ) < ((100000000 * 44939095 * trigScale : Int) : ℝ) := by norm_num [trigScale]
  rw [div_le_div_iff₀ certScale_pos hden]
  exact_mod_cast deltaHi_bracket_cert.1

theorem deltaHi_hi : deltaHi ≤ q deltaHiCapS := by
  unfold q deltaHi
  have hden : (0 : ℝ) < ((100000000 * 44939095 * trigScale : Int) : ℝ) := by norm_num [trigScale]
  rw [div_le_div_iff₀ hden certScale_pos]
  exact_mod_cast deltaHi_bracket_cert.2


private theorem checkTrigLookup_sound_0 {tid : Nat} {zN zD valS : Int}
    (h : checkTrigLookup tid 0 zN zD valS = true) :
    0 < q valS ∧ q valS ≤ 1 - Real.cos (freqX0 * ((zN : ℝ) / (zD : ℝ))) := by
  unfold checkTrigLookup at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨htid, hzD⟩, _⟩, ⟨hkind, hval⟩, hang⟩ := h
  set e := scalarTrigTable.getD tid (2, 0, 1, 0, 0)
  have hmem : e ∈ scalarTrigTable := by
    dsimp only [e]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htid, Option.getD_some]
    exact List.getElem_mem htid
  have he := List.all_eq_true.mp scalarTrigTable_cert e hmem
  unfold checkScalarTrigEntry at he
  simp only [hkind, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hp0, hq0⟩, hv0⟩, htay⟩ := he
  have hcos := cos_le_of_taylor hp0 hq0 (by decide : (0 : Int) < certScale) htay
  have harg : (e.2.1 : ℝ) / (e.2.2.1 : ℝ) = freqX0 * ((zN : ℝ) / (zD : ℝ)) := by
    have hqR : (e.2.2.1 : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hzDR : (zD : ℝ) ≠ 0 := by exact_mod_cast hzD.ne'
    unfold freqX0
    rw [div_mul_div_comm, div_eq_div_iff hqR (by positivity)]
    have hcast : (e.2.1 : ℝ) * ((10000000 : ℝ) * (zD : ℝ)) = (e.2.2.1 : ℝ) * ((44939095 : ℝ) * (zN : ℝ)) := by
      exact_mod_cast hang
    linarith
  rw [harg] at hcos
  rw [← hval]
  refine ⟨div_pos (by exact_mod_cast hv0) certScale_pos, ?_⟩
  unfold q
  have hsub : ((certScale - e.2.2.2.1 : Int) : ℝ) / (certScale : ℝ) = 1 - (e.2.2.2.1 : ℝ) / (certScale : ℝ) := by
    push_cast; rw [sub_div, div_self certScale_pos.ne']
  rw [hsub] at hcos; linarith

private theorem checkTrigLookup_sound_1 {tid : Nat} {zN zD valS : Int}
    (h : checkTrigLookup tid 1 zN zD valS = true) :
    0 < q valS ∧ q valS ≤ 1 + Real.cos (freqX0 * ((zN : ℝ) / (zD : ℝ))) := by
  unfold checkTrigLookup at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨htid, hzD⟩, _⟩, ⟨hkind, hval⟩, hang⟩ := h
  set e := scalarTrigTable.getD tid (2, 0, 1, 0, 0)
  have hmem : e ∈ scalarTrigTable := by
    dsimp only [e]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htid, Option.getD_some]
    exact List.getElem_mem htid
  have he := List.all_eq_true.mp scalarTrigTable_cert e hmem
  unfold checkScalarTrigEntry at he
  simp only [hkind, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hp0, hq0⟩, hv0⟩, htay⟩ := he
  have hcos := cos_ge_of_taylor hp0 hq0 (by decide : (0 : Int) < certScale) htay
  have harg : (e.2.1 : ℝ) / (e.2.2.1 : ℝ) = freqX0 * ((zN : ℝ) / (zD : ℝ)) := by
    have hqR : (e.2.2.1 : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hzDR : (zD : ℝ) ≠ 0 := by exact_mod_cast hzD.ne'
    unfold freqX0
    rw [div_mul_div_comm, div_eq_div_iff hqR (by positivity)]
    have hcast : (e.2.1 : ℝ) * ((10000000 : ℝ) * (zD : ℝ)) = (e.2.2.1 : ℝ) * ((44939095 : ℝ) * (zN : ℝ)) := by
      exact_mod_cast hang
    linarith
  rw [harg] at hcos
  rw [← hval]
  refine ⟨div_pos (by exact_mod_cast hv0) certScale_pos, ?_⟩
  unfold q
  have hsub : ((e.2.2.2.1 - certScale : Int) : ℝ) / (certScale : ℝ) = (e.2.2.2.1 : ℝ) / (certScale : ℝ) - 1 := by
    push_cast; rw [sub_div, div_self certScale_pos.ne']
  rw [hsub] at hcos; linarith


noncomputable def kerP : List ℝ := kernelPInts.map qK

private theorem foldl_range_add_int (f : Nat → Int) (m : Nat) :
    ((List.range m).foldl (fun acc j => acc + f j) 0 : Int) = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]


theorem kerP_len : kerP.length = 37 := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold kerP; rw [List.length_map]; exact h.1.1.1.1.1.1.1.1.1.1.1

theorem kerP_getD_eq (j : Nat) : kerP.getD j 0 = qK (kernelPInts.getD j 0) := by
  by_cases hj : j < kernelPInts.length
  · simp only [kerP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
  · simp only [kerP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (not_lt.mp hj),
      Option.map_none, Option.getD_none, qK, Int.cast_zero, zero_div]

theorem kerP_c_nn (j : Nat) : 0 ≤ kerP.getD j 0 := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hall := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.2
  rw [kerP_getD_eq]; unfold qK
  refine div_nonneg ?_ kerScale_pos.le
  by_cases hj : j < kernelPInts.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact_mod_cast decide_eq_true_eq.mp (hall _ (List.getElem_mem hj))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]; norm_num

private theorem kerP_sum_one : ∑ j ∈ Finset.range kerP.length, kerP.getD j 0 = 1 := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hsumI := h.1.1.1.1.1.1.1.1.2
  rw [foldl_range_add_int] at hsumI
  rw [kerP_len]
  have hcast : ∑ j ∈ Finset.range 37, (kernelPInts.getD j 0 : ℝ) = (kerScale : ℝ) := by
    exact_mod_cast hsumI
  simp_rw [kerP_getD_eq, qK, ← Finset.sum_div, hcast, div_self kerScale_pos.ne']

theorem kerP_le1 (t : ℝ) : trigKernel kerP t ≤ 1 :=
  trigKernel_le_one kerP_c_nn kerP_sum_one t

theorem kerP_quad (t : ℝ) : 1 - paramB * t ^ 2 ≤ trigKernel kerP t := by
  refine trigKernel_ge_quad kerP_c_nn kerP_sum_one ?_ t
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hcurvI := h.1.1.1.1.1.1.1.2
  rw [foldl_range_add_int] at hcurvI
  have hcurvR : (∑ j ∈ Finset.range 37, (kernelPInts.getD j 0 : ℝ) * ((j : ℝ) * (j : ℝ))) * (44939095 * 44939095) ≤
      85 * (kerScale : ℝ) * (10000000 * 10000000) := by exact_mod_cast hcurvI
  rw [kerP_len]
  have hrew : ∑ j ∈ Finset.range 37, kerP.getD j 0 * ((j : ℝ) * freqX0) ^ 2 =
      ((∑ j ∈ Finset.range 37, (kernelPInts.getD j 0 : ℝ) * ((j : ℝ) * (j : ℝ))) * (44939095 * 44939095)) /
      ((kerScale : ℝ) * (10000000 * 10000000)) := by
    rw [Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    rw [kerP_getD_eq]; unfold qK freqX0; field_simp [kerScale_pos.ne']
  rw [hrew, div_le_iff₀ (mul_pos kerScale_pos (by norm_num))]
  unfold paramB; linarith

theorem kerP_nn (t : ℝ) : 0 ≤ trigKernel kerP t := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hlen : (chebToMonoInt kernelPInts).length = 37 := h.1.1.1.1.1.1.1.1.1.1.2
  have hok := h.1.1.2
  have hdiv : ∀ j : Nat, j ≤ (chebToMonoInt kernelPInts).length - 1 → Nat.choose ((chebToMonoInt kernelPInts).length - 1) j ∣ lcm36 := by
    rw [hlen]; exact fun j hj => lcm36_div j (by omega)
  have h1 := checkMonoOnInterval_sound lcm36 6 (-1) 2 1 (chebToMonoInt kernelPInts) lcm36_pos hdiv hok
    (t := Real.cos (freqX0 * t)) (by norm_num; exact Real.neg_one_le_cos _) (by norm_num; exact Real.cos_le_one _)
  unfold kerP; rw [trigKernel_eq_evalMonoInt]
  exact div_nonneg h1 kerScale_pos.le

theorem kerP_s1 (t : ℝ) (ht : |t| ≤ 7 / 50) : (44 : ℝ) / 100 ≤ trigKernel kerP t := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hlen : (chebToMonoInt kernelPInts).length = 37 := h.1.1.1.1.1.1.1.1.1.1.2
  have htay := cos_ge_of_taylor (k := 8) (p := 62914733) (q := 100000000) (lo := kerCosS1Lo) (sd := 10000)
    (by decide) (by decide) (by decide) h.1.1.1.1.2
  have harg : (62914733 : ℝ) / 100000000 = freqX0 * (7 / 50) := by unfold freqX0; norm_num
  push_cast at htay; rw [harg] at htay
  have hcos_ge : (kerCosS1Lo : ℝ) / 10000 ≤ Real.cos (freqX0 * t) := by
    have hca : Real.cos (freqX0 * t) = Real.cos (freqX0 * |t|) := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
    rw [hca]
    refine le_trans htay (Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg freqX0_pos.le (abs_nonneg t), by unfold freqX0; linarith [Real.pi_gt_three]⟩
      ⟨by unfold freqX0; norm_num, by unfold freqX0; linarith [Real.pi_gt_three]⟩
      (mul_le_mul_of_nonneg_left ht freqX0_pos.le))
  set poly := polyAddLinearInt (chebToMonoInt kernelPInts) 1 (-(44 * kerScale / 100)) 0
  have hplen : poly.length = 37 := by dsimp only [poly]; rw [polyAddLinearInt_length _ _ _ _ (by omega), hlen]
  have hdiv : ∀ j : Nat, j ≤ poly.length - 1 → Nat.choose (poly.length - 1) j ∣ lcm36 := by
    rw [hplen]; exact fun j hj => lcm36_div j (by omega)
  have hnn := checkMonoOnInterval_sound lcm36 2 kerCosS1Lo (10000 - kerCosS1Lo) 10000 poly lcm36_pos hdiv h.1.2
    (t := Real.cos (freqX0 * t)) (by exact_mod_cast hcos_ge) (by push_cast; norm_num [kerCosS1Lo]; exact Real.cos_le_one _)
  dsimp only [poly] at hnn; rw [evalMono_polyAddLinearInt] at hnn
  unfold kerP; rw [trigKernel_eq_evalMonoInt, le_div_iff₀ kerScale_pos]
  norm_num [kerScale] at hnn ⊢; linarith

theorem kerP_s2 (t : ℝ) (ht : |t| ≤ 9 / 40) : (95 : ℝ) / 1000 ≤ trigKernel kerP t := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hlen : (chebToMonoInt kernelPInts).length = 37 := h.1.1.1.1.1.1.1.1.1.1.2
  have htay := cos_ge_of_taylor (k := 8) (p := 80890371) (q := 80000000) (lo := kerCosS2Lo) (sd := 10000)
    (by decide) (by decide) (by decide) h.1.1.1.2
  have harg : (80890371 : ℝ) / 80000000 = freqX0 * (9 / 40) := by unfold freqX0; norm_num
  push_cast at htay; rw [harg] at htay
  have hcos_ge : (kerCosS2Lo : ℝ) / 10000 ≤ Real.cos (freqX0 * t) := by
    have hca : Real.cos (freqX0 * t) = Real.cos (freqX0 * |t|) := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
    rw [hca]
    refine le_trans htay (Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg freqX0_pos.le (abs_nonneg t), by unfold freqX0; linarith [Real.pi_gt_three]⟩
      ⟨by unfold freqX0; norm_num, by unfold freqX0; linarith [Real.pi_gt_three]⟩
      (mul_le_mul_of_nonneg_left ht freqX0_pos.le))
  set poly := polyAddLinearInt (chebToMonoInt kernelPInts) 1 (-(95 * kerScale / 1000)) 0
  have hplen : poly.length = 37 := by dsimp only [poly]; rw [polyAddLinearInt_length _ _ _ _ (by omega), hlen]
  have hdiv : ∀ j : Nat, j ≤ poly.length - 1 → Nat.choose (poly.length - 1) j ∣ lcm36 := by
    rw [hplen]; exact fun j hj => lcm36_div j (by omega)
  have hnn := checkMonoOnInterval_sound lcm36 2 kerCosS2Lo (10000 - kerCosS2Lo) 10000 poly lcm36_pos hdiv h.2
    (t := Real.cos (freqX0 * t)) (by exact_mod_cast hcos_ge) (by push_cast; norm_num [kerCosS2Lo]; exact Real.cos_le_one _)
  dsimp only [poly] at hnn; rw [evalMono_polyAddLinearInt] at hnn
  unfold kerP; rw [trigKernel_eq_evalMonoInt, le_div_iff₀ kerScale_pos]
  norm_num [kerScale] at hnn ⊢; linarith

theorem kerP_u_hi :
    kerP.getD 0 0 + ∑ j ∈ Finset.Icc 2 36, kerP.getD j 0 * ((capInt j : ℝ) / (capScale : ℝ)) ≤ q uHiS := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have huI := h.1.1.1.1.1.1.2
  rw [foldl_range_add_int] at huI
  have hbij : ∑ j ∈ Finset.Icc 2 36, (kernelPInts.getD j 0 : ℝ) * (capInt j : ℝ) =
      ∑ i ∈ Finset.range 35, (kernelPInts.getD (i + 2) 0 : ℝ) * (capInt (i + 2) : ℝ) := by
    refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro i hi; refine ⟨i + 2, ?_, by omega⟩; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; rw [show j - 2 + 2 = j by omega]
  have hcast : (kernelPInts.getD 0 0 : ℝ) * (certScale : ℝ) +
      ∑ j ∈ Finset.Icc 2 36, (kernelPInts.getD j 0 : ℝ) * (capInt j : ℝ) ≤ (uHiS : ℝ) * (kerScale : ℝ) := by
    rw [hbij]; exact_mod_cast huI
  have hcap_eq : (capScale : ℝ) = (certScale : ℝ) := by norm_num [capScale, certScale]
  simp_rw [kerP_getD_eq, qK, q, hcap_eq]
  rw [show (∑ j ∈ Finset.Icc 2 36, ((kernelPInts.getD j 0 : ℝ) / (kerScale : ℝ)) * ((capInt j : ℝ) / (certScale : ℝ))) =
    (∑ j ∈ Finset.Icc 2 36, (kernelPInts.getD j 0 : ℝ) * (capInt j : ℝ)) / ((kerScale : ℝ) * (certScale : ℝ)) by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring]
  have hden : (0 : ℝ) < (kerScale : ℝ) * (certScale : ℝ) := mul_pos kerScale_pos certScale_pos
  have h1 : (kernelPInts.getD 0 0 : ℝ) / (kerScale : ℝ) =
      ((kernelPInts.getD 0 0 : ℝ) * (certScale : ℝ)) / ((kerScale : ℝ) * (certScale : ℝ)) := by
    field_simp [kerScale_pos.ne', certScale_pos.ne']
  rw [h1, ← add_div, div_le_div_iff₀ hden certScale_pos]
  nlinarith [certScale_pos]

theorem kerP_U : q uHiS + kerP.getD 1 0 * ((capInt 1 : ℝ) / (capScale : ℝ)) ≤ q UCapS := by
  have h := kernel_cert; unfold checkKernelAll at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hUI : (uHiS : ℝ) * (kerScale : ℝ) + (kernelPInts.getD 1 0 : ℝ) * (capInt 1 : ℝ) ≤
      (UCapS : ℝ) * (kerScale : ℝ) := by exact_mod_cast h.1.1.1.1.1.2
  have hcap_eq : (capScale : ℝ) = (certScale : ℝ) := by norm_num [capScale, certScale]
  rw [kerP_getD_eq, hcap_eq]; unfold q qK
  have h1 : (uHiS : ℝ) / (certScale : ℝ) + (kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ) * ((capInt 1 : ℝ) / (certScale : ℝ)) =
      ((uHiS : ℝ) * (kerScale : ℝ) + (kernelPInts.getD 1 0 : ℝ) * (capInt 1 : ℝ)) / ((kerScale : ℝ) * (certScale : ℝ)) := by
    field_simp [kerScale_pos.ne', certScale_pos.ne']
  rw [h1, div_le_div_iff₀ (mul_pos kerScale_pos certScale_pos) certScale_pos]
  nlinarith [certScale_pos]

theorem kerP_M_le_U (P : DoubledDensity) (u0 : ℝ) :
    ∫ v in periodDom, P.F1 v * trigKernel kerP (v - u0) ≤ q UCapS := by
  have hk := kernel_conv_le P kerP_len kerP_c_nn u0
  have hcap1 := cap_bound_at 1 (by omega) (by omega)
  have hmode1 := P.fourier_mode_cap 1 (by omega)
  simp only [Nat.cast_one, one_mul] at hmode1 hcap1
  have hc1_le : Real.sqrt ((∫ v in periodDom, P.F1 v * Real.cos (freqX0 * v)) ^ 2 +
      (∫ v in periodDom, P.F1 v * Real.sin (freqX0 * v)) ^ 2) ≤ (capInt 1 : ℝ) / (capScale : ℝ) := by
    rw [Real.sqrt_le_left hcap1.1]; exact le_trans hmode1 hcap1.2
  have hmul := mul_le_mul_of_nonneg_left hc1_le (kerP_c_nn 1)
  linarith [kerP_u_hi, kerP_U]


private theorem seg_chain_find :
    ∀ (segs : List (Int × Int × Int × Int × Int × Int × Nat)) (lo hi t : ℝ),
      segs ≠ [] →
      (∀ s ∈ segs, 0 < s.2.2.1) →
      (match segs with | [] => True | s0 :: _ => (s0.1 : ℝ) / (s0.2.2.1 : ℝ) ≤ lo) →
      checkSegChain segs = true →
      hi ≤ ((segs.getLastD (0, 0, 1, 0, 0, 0, 0)).1 + (segs.getLastD (0, 0, 1, 0, 0, 0, 0)).2.1 : ℝ) /
           ((segs.getLastD (0, 0, 1, 0, 0, 0, 0)).2.2.1 : ℝ) →
      lo ≤ t → t ≤ hi →
      ∃ s ∈ segs, (s.1 : ℝ) / (s.2.2.1 : ℝ) ≤ t ∧ t ≤ ((s.1 : ℝ) + (s.2.1 : ℝ)) / (s.2.2.1 : ℝ) := by
  intro segs
  induction segs with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons s0 rest ih =>
    intro lo hi t _ hqpos hlo hch hhi htlo hthi
    have hq0 : (0 : ℝ) < (s0.2.2.1 : ℝ) := by exact_mod_cast hqpos s0 (List.mem_cons_self ..)
    rcases rest with _ | ⟨s1, rest'⟩
    · simp only [List.getLastD] at hhi
      exact ⟨s0, List.mem_cons_self .., le_trans hlo htlo, le_trans hthi hhi⟩
    · by_cases ht0 : t ≤ ((s0.1 : ℝ) + (s0.2.1 : ℝ)) / (s0.2.2.1 : ℝ)
      · exact ⟨s0, List.mem_cons_self .., le_trans hlo htlo, ht0⟩
      · push Not at ht0
        simp only [checkSegChain, Bool.and_eq_true, decide_eq_true_eq] at hch
        have hq1 : (0 : ℝ) < (s1.2.2.1 : ℝ) := by exact_mod_cast hqpos s1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hs1_le : (s1.1 : ℝ) / (s1.2.2.1 : ℝ) ≤ ((s0.1 : ℝ) + (s0.2.1 : ℝ)) / (s0.2.2.1 : ℝ) := by
          rw [div_le_div_iff₀ hq1 hq0]; exact_mod_cast hch.1
        have hlast_eq : (s0 :: s1 :: rest').getLastD (0, 0, 1, 0, 0, 0, 0) =
            (s1 :: rest').getLastD (0, 0, 1, 0, 0, 0, 0) := by simp [List.getLastD]
        rw [hlast_eq] at hhi
        obtain ⟨s, hs, h1, h2⟩ := ih (((s0.1 : ℝ) + (s0.2.1 : ℝ)) / (s0.2.2.1 : ℝ)) hi t (List.cons_ne_nil _ _)
          (fun x hx => hqpos x (List.mem_cons_of_mem _ hx)) hs1_le hch.2 hhi ht0.le hthi
        exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩

private theorem evalMonoInt_neg_map (cs : List Int) (t : ℝ) :
    evalMonoInt (cs.map (fun z => -z)) t = -evalMonoInt cs t := by
  induction cs with
  | nil => simp [evalMonoInt, evalMono]
  | cons c rest ih =>
    simp only [List.map_cons, evalMonoInt, evalMono, Int.cast_neg] at ih ⊢
    rw [ih]; ring

private theorem dual_seg_find
    (segs : List (Int × Int × Int × Int × Int × Int × Nat))
    (tCutNum tCutDen cosHi : Int) (t : ℝ)
    (htD_R : (0 : ℝ) < (tCutDen : ℝ))
    (hcov : (match segs with
      | [] => false
      | s0 :: _ =>
        decide (s0.1 * tCutDen ≤ tCutNum * s0.2.2.1) && checkSegChain segs &&
          decide (cosHi * (segs.getLastD s0).2.2.1 ≤ ((segs.getLastD s0).1 + (segs.getLastD s0).2.1) * dualTrigScale)) = true)
    (hqpos : ∀ s ∈ segs, 0 < s.2.2.1)
    (ht_lo : (tCutNum : ℝ) / (tCutDen : ℝ) ≤ t) (ht_hi : t ≤ qT cosHi) :
    ∃ s ∈ segs, (s.1 : ℝ) / (s.2.2.1 : ℝ) ≤ t ∧ t ≤ ((s.1 : ℝ) + (s.2.1 : ℝ)) / (s.2.2.1 : ℝ) := by
  cases segs with
  | nil => simp at hcov
  | cons s0 rest =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
    have hq0 : (0 : ℝ) < (s0.2.2.1 : ℝ) := by exact_mod_cast hqpos s0 (List.mem_cons_self ..)
    have hlast_eq : (s0 :: rest).getLastD s0 = (s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0) := by
      simp [List.getLastD]
    have hlast_mem : (s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0) ∈ s0 :: rest := by
      simp only [List.getLastD]; exact List.getLast_mem (List.cons_ne_nil s0 rest)
    have hqL : (0 : ℝ) < ((s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0)).2.2.1 := by exact_mod_cast hqpos _ hlast_mem
    have hlo : (s0.1 : ℝ) / (s0.2.2.1 : ℝ) ≤ (tCutNum : ℝ) / (tCutDen : ℝ) := by
      rw [div_le_div_iff₀ hq0 htD_R]; exact_mod_cast hcov.1.1
    have hhi : qT cosHi ≤ (((s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0)).1 +
        ((s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0)).2.1 : ℝ) /
        (((s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0)).2.2.1 : ℝ) := by
      rw [hlast_eq] at hcov
      unfold qT; rw [div_le_div_iff₀ dualTrigScale_pos hqL]
      have hcov2 : (cosHi : ℝ) * (((s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0)).2.2.1 : ℝ) ≤
          ((((s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0)).1 : ℝ) +
           (((s0 :: rest).getLastD (0, 0, 1, 0, 0, 0, 0)).2.1 : ℝ)) * (dualTrigScale : ℝ) := by
        exact_mod_cast hcov.2
      exact hcov2
    exact seg_chain_find (s0 :: rest) ((tCutNum : ℝ) / (tCutDen : ℝ)) (qT cosHi) t
      (List.cons_ne_nil _ _) hqpos hlo hcov.1.2 hhi ht_lo ht_hi

private abbrev DualEntry :=
  List Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int ×
    List (Int × Int × Int × Int × Int × Int × Nat)

private lemma dual_den_pos_of_ok (d : DualEntry) (hok : checkDualEntry d = true) :
    0 < d.2.2.2.2.2.1 ∧ 0 < d.2.2.2.2.2.2.2.1 := by
  unfold checkDualEntry at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

private lemma dual_sound_of_ok (d : DualEntry) (hok : checkDualEntry d = true) :
    let ws := d.1
    let w : List ℝ := ws.map qK
    let h : ℝ := q d.2.2.2.1
    let r : ℝ := (d.2.2.2.2.1 : ℝ) / (d.2.2.2.2.2.1 : ℝ)
    let z_cut : ℝ := (d.2.2.2.2.2.2.1 : ℝ) / (d.2.2.2.2.2.2.2.1 : ℝ)
    w.length = 37 ∧
    0 ≤ h ∧
    0 < r ∧ r < z_cut ∧
    q d.2.2.1 ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) ∧
    (∀ u ∈ periodDom, |u| ≤ r → trigKernel w u + h * tauR r u ≤ 0) ∧
    (∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r, trigKernel w u ≤ 1 - Real.cos (freqX0 * (u - v))) ∧
    (∀ u ∈ periodDom, z_cut < |u| → trigKernel w u ≤ 0) := by
  unfold checkDualEntry at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  set ws := d.1
  set hInt := d.2.1
  set icS := d.2.2.1
  set hS := d.2.2.2.1
  set rNum := d.2.2.2.2.1
  set rDen := d.2.2.2.2.2.1
  set zCutNum := d.2.2.2.2.2.2.1
  set zCutDen := d.2.2.2.2.2.2.2.1
  set tCutNum := d.2.2.2.2.2.2.2.2.1
  set tCutDen := d.2.2.2.2.2.2.2.2.2.1
  set cosLo := d.2.2.2.2.2.2.2.2.2.2.1
  set cosHi := d.2.2.2.2.2.2.2.2.2.2.2.1
  set sinHi := d.2.2.2.2.2.2.2.2.2.2.2.2.1
  set bNum := d.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set bDen := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set segs := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  set baseNeg := (chebToMonoInt ws).map (fun z => -z)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hws_len, hbn_len⟩, hhInt_nn⟩, hrN_pos⟩, hrD_pos⟩,
    hzN_pos⟩, hzD_pos⟩, htD_pos⟩, ht_gt⟩, ht_lt⟩, hclo_pos⟩, hclo_le⟩, hchi_lt⟩, hshi_pos⟩,
    hbN_pos⟩, hbD_pos⟩, hr_lt_z⟩, hpi_sum⟩, hb_eq⟩,
    hgR_pos⟩, hqR_pos⟩, hpR_nn⟩, hpR_eq⟩, hqR_eq⟩,
    hgZ_pos⟩, hqZ_pos⟩, hpZ_nn⟩, hpZ_eq⟩, hqZ_eq⟩,
    htay_clo⟩, htay_chi⟩, htay_shi⟩, htay_zc⟩, hhS_eq⟩, hic_le⟩, hout_ok⟩, hcore_ok⟩, hcov_ok⟩, hsegs_ok⟩ := hok
  set w : List ℝ := ws.map qK
  set h : ℝ := q hS
  set r : ℝ := (rNum : ℝ) / (rDen : ℝ)
  set z_cut : ℝ := (zCutNum : ℝ) / (zCutDen : ℝ)
  have hrD_R : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast hrD_pos
  have hzD_R : (0 : ℝ) < (zCutDen : ℝ) := by exact_mod_cast hzD_pos
  have htD_R : (0 : ℝ) < (tCutDen : ℝ) := by exact_mod_cast htD_pos
  have hbN_R : (0 : ℝ) < (bNum : ℝ) := by exact_mod_cast hbN_pos
  have hbD_R : (0 : ℝ) < (bDen : ℝ) := by exact_mod_cast hbD_pos
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrN_pos) hrD_R
  have hz_pos : 0 < z_cut := div_pos (by exact_mod_cast hzN_pos) hzD_R
  have hrz : r < z_cut := by dsimp only [r, z_cut]; rw [div_lt_div_iff₀ hrD_R hzD_R]; exact_mod_cast hr_lt_z
  have hw_len : w.length = 37 := by dsimp only [w]; rw [List.length_map]; exact hws_len
  have hh_eqK : h = qK hInt := by
    dsimp only [h]; unfold q qK; rw [hhS_eq]; push_cast
    have : ((certScale / kerScale : Int) : ℝ) = (certScale : ℝ) / (kerScale : ℝ) := by norm_num [certScale, kerScale]
    rw [this]; field_simp [certScale_pos.ne', kerScale_pos.ne']
  have hh_nn : 0 ≤ h := by rw [hh_eqK]; exact div_nonneg (by exact_mod_cast hhInt_nn) kerScale_pos.le
  have hwr_pi : freqX0 * (z_cut + r) < Real.pi := by
    have h1 : (44939095 : ℝ) * ((zCutNum : ℝ) * (rDen : ℝ) + (rNum : ℝ) * (zCutDen : ℝ)) * 100000 <
        314159 * 10000000 * (zCutDen : ℝ) * (rDen : ℝ) := by exact_mod_cast hpi_sum
    have h2 : freqX0 * (z_cut + r) < (314159 : ℝ) / 100000 := by
      dsimp only [z_cut, r]; unfold freqX0
      rw [show (44939095 : ℝ) / 10000000 * ((zCutNum : ℝ) / (zCutDen : ℝ) + (rNum : ℝ) / (rDen : ℝ)) =
        ((44939095 : ℝ) * ((zCutNum : ℝ) * (rDen : ℝ) + (rNum : ℝ) * (zCutDen : ℝ))) / (10000000 * (zCutDen : ℝ) * (rDen : ℝ)) by
          field_simp [hzD_R.ne', hrD_R.ne'], div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [Real.pi_gt_d6]
  have hargR : ((44939095 * rNum / (Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : Int) : ℝ) /
      ((10000000 * rDen / (Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : Int) : ℝ) = freqX0 * r := by
    have hqR_ne : ((10000000 * rDen / (Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : Int) : ℝ) ≠ 0 := by exact_mod_cast hqR_pos.ne'
    have hgR_ne : ((Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : ℝ) ≠ 0 := by exact_mod_cast hgR_pos.ne'
    dsimp only [r]; unfold freqX0; rw [div_mul_div_comm, div_eq_div_iff hqR_ne (by positivity)]
    have h1 : ((44939095 * rNum / (Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : Int) : ℝ) *
        ((Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : ℝ) = 44939095 * (rNum : ℝ) := by exact_mod_cast hpR_eq
    have h2 : ((10000000 * rDen / (Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : Int) : ℝ) *
        ((Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : ℝ) = 10000000 * (rDen : ℝ) := by exact_mod_cast hqR_eq
    apply mul_right_cancel₀ hgR_ne
    calc _ = ((44939095 * rNum / (Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : Int) : ℝ) *
            ((Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : ℝ) * (10000000 * (rDen : ℝ)) := by ring
      _ = 44939095 * (rNum : ℝ) * (10000000 * (rDen : ℝ)) := by rw [h1]
      _ = 44939095 * (rNum : ℝ) * (((10000000 * rDen / (Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : Int) : ℝ) *
            ((Nat.gcd (44939095 * rNum).natAbs (10000000 * rDen).natAbs : Int) : ℝ)) := by rw [h2]
      _ = _ := by ring
  have hargZ : ((44939095 * zCutNum / (Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : Int) : ℝ) /
      ((10000000 * zCutDen / (Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : Int) : ℝ) = freqX0 * z_cut := by
    have hqZ_ne : ((10000000 * zCutDen / (Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : Int) : ℝ) ≠ 0 := by exact_mod_cast hqZ_pos.ne'
    have hgZ_ne : ((Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : ℝ) ≠ 0 := by exact_mod_cast hgZ_pos.ne'
    dsimp only [z_cut]; unfold freqX0; rw [div_mul_div_comm, div_eq_div_iff hqZ_ne (by positivity)]
    have h1 : ((44939095 * zCutNum / (Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : Int) : ℝ) *
        ((Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : ℝ) = 44939095 * (zCutNum : ℝ) := by exact_mod_cast hpZ_eq
    have h2 : ((10000000 * zCutDen / (Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : Int) : ℝ) *
        ((Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : ℝ) = 10000000 * (zCutDen : ℝ) := by exact_mod_cast hqZ_eq
    apply mul_right_cancel₀ hgZ_ne
    calc _ = ((44939095 * zCutNum / (Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : Int) : ℝ) *
            ((Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : ℝ) * (10000000 * (zCutDen : ℝ)) := by ring
      _ = 44939095 * (zCutNum : ℝ) * (10000000 * (zCutDen : ℝ)) := by rw [h1]
      _ = 44939095 * (zCutNum : ℝ) * (((10000000 * zCutDen / (Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : Int) : ℝ) *
            ((Nat.gcd (44939095 * zCutNum).natAbs (10000000 * zCutDen).natAbs : Int) : ℝ)) := by rw [h2]
      _ = _ := by ring
  have hcos_r_lo : qT cosLo ≤ Real.cos (freqX0 * r) := by
    have h1 := cos_ge_of_taylor (k := 8) hpR_nn hqR_pos (by decide : (0 : Int) < dualTrigScale) htay_clo
    rw [hargR] at h1; exact h1
  have hcos_r_hi : Real.cos (freqX0 * r) ≤ qT cosHi := by
    have h1 := cos_le_of_taylor (k := 8) hpR_nn hqR_pos (by decide : (0 : Int) < dualTrigScale) htay_chi
    rw [hargR] at h1; exact h1
  have hsin_r_hi : Real.sin (freqX0 * r) ≤ qT sinHi := by
    have h1 := sin_le_of_taylor (k := 8) hpR_nn hqR_pos (by decide : (0 : Int) < dualTrigScale) htay_shi
    rw [hargR] at h1; exact h1
  have hcos_zc_hi : Real.cos (freqX0 * z_cut) ≤ (tCutNum : ℝ) / (tCutDen : ℝ) := by
    have h1 := cos_le_of_taylor (k := 10) hpZ_nn hqZ_pos htD_pos htay_zc
    rw [hargZ] at h1; exact h1
  have hb_core_eq : (bNum : ℝ) / (bDen : ℝ) = (freqX0 * r) ^ 2 / 2 := by
    dsimp only [r]; unfold freqX0
    rw [div_mul_div_comm, div_pow, div_div, div_eq_div_iff hbD_R.ne' (by positivity)]
    have hcast : (bNum : ℝ) * (2 * (10000000 * (rDen : ℝ)) * (10000000 * (rDen : ℝ))) =
        (bDen : ℝ) * (44939095 * (rNum : ℝ)) * (44939095 * (rNum : ℝ)) := by exact_mod_cast hb_eq
    linarith
  have hbase_eval : ∀ u : ℝ, evalMonoInt baseNeg (Real.cos (freqX0 * u)) = -(kerScale : ℝ) * trigKernel w u := fun u => by
    dsimp only [baseNeg, w]; rw [evalMonoInt_neg_map, trigKernel_eq_evalMonoInt]
    field_simp [kerScale_pos.ne']
  have hdiv_bn : ∀ j : Nat, j ≤ baseNeg.length - 1 → Nat.choose (baseNeg.length - 1) j ∣ lcm36 := by
    rw [hbn_len]; exact fun j hj => lcm36_div j (by omega)
  have hic_bound : q icS ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) := by
    have hw_getD : ∀ j : Nat, w.getD j 0 = qK (ws.getD j 0) := fun j => by
      by_cases hj : j < ws.length
      · simp only [w, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
          Option.map_some, Option.getD_some]
      · simp only [w, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (not_lt.mp hj),
          Option.map_none, Option.getD_none, qK, Int.cast_zero, zero_div]
    rw [foldl_range_add_int] at hic_le
    have hbij : ∑ j ∈ Finset.Icc 1 36, |(ws.getD j 0 : ℝ)| * (capInt j : ℝ) =
        ∑ i ∈ Finset.range 36, |(ws.getD (i + 1) 0 : ℝ)| * (capInt (i + 1) : ℝ) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro i hi; refine ⟨i + 1, ?_, by omega⟩; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
    have hcast : (icS : ℝ) * (kerScale : ℝ) ≤ (ws.getD 0 0 : ℝ) * (certScale : ℝ) -
        ∑ j ∈ Finset.Icc 1 36, |(ws.getD j 0 : ℝ)| * (capInt j : ℝ) := by
      rw [hbij]; exact_mod_cast hic_le
    have hcap_eq : (capScale : ℝ) = (certScale : ℝ) := by norm_num [capScale, certScale]
    simp_rw [hw_getD, qK, q, hcap_eq, abs_div, abs_of_pos kerScale_pos]
    rw [show (∑ j ∈ Finset.Icc 1 36, |(ws.getD j 0 : ℝ)| / (kerScale : ℝ) * ((capInt j : ℝ) / (certScale : ℝ))) =
      (∑ j ∈ Finset.Icc 1 36, |(ws.getD j 0 : ℝ)| * (capInt j : ℝ)) / ((kerScale : ℝ) * (certScale : ℝ)) by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring]
    have h1 : (ws.getD 0 0 : ℝ) / (kerScale : ℝ) =
        ((ws.getD 0 0 : ℝ) * (certScale : ℝ)) / ((kerScale : ℝ) * (certScale : ℝ)) := by
      field_simp [kerScale_pos.ne', certScale_pos.ne']
    rw [h1, ← sub_div, div_le_div_iff₀ certScale_pos (mul_pos kerScale_pos certScale_pos)]
    nlinarith [certScale_pos]
  have hD_out : ∀ u ∈ periodDom, z_cut < |u| → trigKernel w u ≤ 0 := fun u hu hzu => by
    have hab : |u| ≤ periodL0 / 2 := abs_le.mpr ⟨by linarith only [hu.1], hu.2⟩
    have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
    have hcos_le : Real.cos (freqX0 * u) ≤ (tCutNum : ℝ) / (tCutDen : ℝ) := by
      have hca : Real.cos (freqX0 * u) = Real.cos (freqX0 * |u|) := by
        rcases le_or_gt 0 u with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
      rw [hca]
      refine le_trans (Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg freqX0_pos.le hz_pos.le, by nlinarith only [hwr_pi, freqX0_pos, hr_pos]⟩
        ⟨mul_nonneg freqX0_pos.le (abs_nonneg u), by have := mul_le_mul_of_nonneg_left hab freqX0_pos.le; linarith only [this, hx0L]⟩
        (mul_le_mul_of_nonneg_left hzu.le freqX0_pos.le)) hcos_zc_hi
    have hnn := checkMonoOnInterval_sound lcm36 7 (-tCutDen) (tCutNum + tCutDen) tCutDen baseNeg lcm36_pos hdiv_bn hout_ok
      (t := Real.cos (freqX0 * u))
      (by push_cast; rw [neg_div, div_self htD_R.ne']; exact Real.neg_one_le_cos _)
      (by push_cast; rw [show -(tCutDen : ℝ) + ((tCutNum : ℝ) + (tCutDen : ℝ)) = (tCutNum : ℝ) by ring]; exact hcos_le)
    rw [hbase_eval] at hnn; nlinarith only [hnn, kerScale_pos]
  have hD_core : ∀ u ∈ periodDom, |u| ≤ r → trigKernel w u + h * tauR r u ≤ 0 := fun u _ hur => by
    have hcos_ge : qT cosLo ≤ Real.cos (freqX0 * u) := by
      have hca : Real.cos (freqX0 * u) = Real.cos (freqX0 * |u|) := by
        rcases le_or_gt 0 u with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
      rw [hca]
      refine le_trans hcos_r_lo (Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg freqX0_pos.le (abs_nonneg u), by nlinarith only [hwr_pi, freqX0_pos, hz_pos, hur]⟩
        ⟨mul_nonneg freqX0_pos.le hr_pos.le, by nlinarith only [hwr_pi, freqX0_pos, hz_pos]⟩
        (mul_le_mul_of_nonneg_left hur freqX0_pos.le))
    set polyCore := polyAddLinearInt baseNeg bNum (hInt * (bDen - bNum)) (-(hInt * bDen))
    have hplen : polyCore.length = 37 := by dsimp only [polyCore]; rw [polyAddLinearInt_length _ _ _ _ (by omega), hbn_len]
    have hdiv_c : ∀ j : Nat, j ≤ polyCore.length - 1 → Nat.choose (polyCore.length - 1) j ∣ lcm36 := by
      rw [hplen]; exact fun j hj => lcm36_div j (by omega)
    have hnn := checkMonoOnInterval_sound lcm36 2 cosLo (dualTrigScale - cosLo) dualTrigScale polyCore lcm36_pos hdiv_c hcore_ok
      (t := Real.cos (freqX0 * u)) hcos_ge
      (by push_cast; rw [show (cosLo : ℝ) + ((dualTrigScale : ℝ) - (cosLo : ℝ)) = (dualTrigScale : ℝ) by ring,
            div_self dualTrigScale_pos.ne']; exact Real.cos_le_one _)
    dsimp only [polyCore] at hnn; rw [evalMono_polyAddLinearInt, hbase_eval] at hnn
    have h1mc : 1 - Real.cos (freqX0 * u) ≤ ((bNum : ℝ) / (bDen : ℝ)) * (u ^ 2 / r ^ 2) := by
      have h1 := one_sub_cos_le_sq_div_two (freqX0 * u)
      rw [hb_core_eq]
      have h2 : (freqX0 * u) ^ 2 / 2 = ((freqX0 * r) ^ 2 / 2) * (u ^ 2 / r ^ 2) := by field_simp [hr_pos.ne']
      linarith only [h1, h2]
    have htau_le : tauR r u ≤ ((bNum : ℝ) - (bDen : ℝ) + (bDen : ℝ) * Real.cos (freqX0 * u)) / (bNum : ℝ) := by
      rw [tauR_eq_of_abs_le hr_pos hur, le_div_iff₀ hbN_R]
      have h2 : (bDen : ℝ) * (1 - Real.cos (freqX0 * u)) ≤ (bNum : ℝ) * (u ^ 2 / r ^ 2) := by
        have := mul_le_mul_of_nonneg_left h1mc hbD_R.le
        rw [show (bDen : ℝ) * ((bNum : ℝ) / (bDen : ℝ) * (u ^ 2 / r ^ 2)) = (bNum : ℝ) * (u ^ 2 / r ^ 2) by
          field_simp [hbD_R.ne']] at this
        exact this
      linarith only [h2]
    have hstep : trigKernel w u + h * (((bNum : ℝ) - (bDen : ℝ) + (bDen : ℝ) * Real.cos (freqX0 * u)) / (bNum : ℝ)) ≤ 0 := by
      rw [hh_eqK]; unfold qK
      have hpos : (0 : ℝ) < (bNum : ℝ) * (kerScale : ℝ) := mul_pos hbN_R kerScale_pos
      refine nonpos_of_mul_nonpos_left ?_ hpos
      have hid : (trigKernel w u + (hInt : ℝ) / (kerScale : ℝ) *
          (((bNum : ℝ) - (bDen : ℝ) + (bDen : ℝ) * Real.cos (freqX0 * u)) / (bNum : ℝ))) *
          ((bNum : ℝ) * (kerScale : ℝ)) =
          -((bNum : ℝ) * (-(kerScale : ℝ) * trigKernel w u) +
            ((hInt * (bDen - bNum) : Int) : ℝ) + ((-(hInt * bDen) : Int) : ℝ) * Real.cos (freqX0 * u)) := by
        push_cast; field_simp [hbN_R.ne', kerScale_pos.ne'] ; ring
      rw [hid]; linarith only [hnn]
    have hmul := mul_le_mul_of_nonneg_left htau_le hh_nn
    linarith only [hstep, hmul]
  have hD_mid : ∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r,
      trigKernel w u ≤ 1 - Real.cos (freqX0 * (u - v)) := fun u _ hru huz v hv => by
    set t := Real.cos (freqX0 * u)
    have ht_eq : t = Real.cos (freqX0 * |u|) := by
      dsimp only [t]; rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
    by_cases ht_out : t ≤ (tCutNum : ℝ) / (tCutDen : ℝ)
    · have hnn := checkMonoOnInterval_sound lcm36 7 (-tCutDen) (tCutNum + tCutDen) tCutDen baseNeg lcm36_pos hdiv_bn hout_ok
        (t := t)
        (by push_cast; rw [neg_div, div_self htD_R.ne']; exact Real.neg_one_le_cos _)
        (by push_cast; rw [show -(tCutDen : ℝ) + ((tCutNum : ℝ) + (tCutDen : ℝ)) = (tCutNum : ℝ) by ring]; exact ht_out)
      rw [hbase_eval] at hnn
      have hw_le0 : trigKernel w u ≤ 0 := by nlinarith only [hnn, kerScale_pos]
      linarith only [hw_le0, Real.cos_le_one (freqX0 * (u - v))]
    · push Not at ht_out
      have ht_hi : t ≤ qT cosHi := by
        rw [ht_eq]
        refine le_trans (Real.strictAntiOn_cos.antitoneOn
          ⟨mul_nonneg freqX0_pos.le hr_pos.le, by nlinarith only [hwr_pi, freqX0_pos, hz_pos]⟩
          ⟨mul_nonneg freqX0_pos.le (abs_nonneg u), by nlinarith only [hwr_pi, freqX0_pos, hr_pos, huz]⟩
          (mul_le_mul_of_nonneg_left hru.le freqX0_pos.le)) hcos_r_hi
      have hall_seg := List.all_eq_true.mp hsegs_ok
      have hqpos : ∀ s ∈ segs, 0 < s.2.2.1 := fun s hs => by
        have h := hall_seg s hs; unfold checkDualSeg at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1.1.1
      obtain ⟨s, hs_mem, hst_lo, hst_hi⟩ := dual_seg_find segs tCutNum tCutDen cosHi t
        htD_R hcov_ok hqpos ht_out.le ht_hi
      have hseg := hall_seg s hs_mem
      unfold checkDualSeg at hseg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hseg
      obtain ⟨⟨⟨⟨⟨hqS_pos, hdS_pos⟩, _⟩, _⟩, hside⟩, hbody⟩ := hseg
      have hqS_R : (0 : ℝ) < (s.2.2.1 : ℝ) := by exact_mod_cast hqS_pos
      by_cases hc0 : s.2.2.2.2.2.1 == 0
      · simp only [hc0, ↓reduceIte] at hbody
        have hnn := checkMonoOnInterval_sound lcm36 5 s.1 s.2.1 s.2.2.1 baseNeg lcm36_pos hdiv_bn hbody hst_lo hst_hi
        rw [hbase_eval] at hnn
        have hw_le0 : trigKernel w u ≤ 0 := by nlinarith only [hnn, kerScale_pos]
        linarith only [hw_le0, Real.cos_le_one (freqX0 * (u - v))]
      · simp only [hc0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
        obtain ⟨⟨⟨hpyth, hbT_pos⟩, hcT_pos⟩, hpoly_ok⟩ := hbody
        set aT := s.2.2.2.1
        set bT := s.2.2.2.2.1
        set cT := s.2.2.2.2.2.1
        set nnSide := s.2.2.2.2.2.2
        set cUse := if nnSide == 1 then cosHi else cosLo
        set sc := bT * dualTrigScale
        set c0 := kerScale * (bT * dualTrigScale - sinHi * cT)
        set c1 := kerScale * (-bT * cUse + sinHi * aT)
        set polyM := polyAddLinearInt baseNeg sc c0 c1
        have hplen : polyM.length = 37 := by dsimp only [polyM]; rw [polyAddLinearInt_length _ _ _ _ (by omega), hbn_len]
        have hdiv_m : ∀ j : Nat, j ≤ polyM.length - 1 → Nat.choose (polyM.length - 1) j ∣ lcm36 := by
          rw [hplen]; exact fun j hj => lcm36_div j (by omega)
        have hpoly_ok' : checkMonoOnInterval lcm36 5 s.1 s.2.1 s.2.2.1 polyM = true := by
          simpa only [polyM, sc, c0, c1, cUse, beq_iff_eq] using hpoly_ok
        have hnn := checkMonoOnInterval_sound lcm36 5 s.1 s.2.1 s.2.2.1 polyM lcm36_pos hdiv_m hpoly_ok' hst_lo hst_hi
        dsimp only [polyM] at hnn
        rw [evalMono_polyAddLinearInt, hbase_eval] at hnn
        have hbT_R : (0 : ℝ) < (bT : ℝ) := by exact_mod_cast hbT_pos
        have hcT_R : (0 : ℝ) < (cT : ℝ) := by exact_mod_cast hcT_pos
        have hpythR : (aT : ℝ) ^ 2 + (bT : ℝ) ^ 2 = (cT : ℝ) ^ 2 := by
          have : (aT : ℝ) * (aT : ℝ) + (bT : ℝ) * (bT : ℝ) = (cT : ℝ) * (cT : ℝ) := by exact_mod_cast hpyth
          linarith only [this]
        have hab_uv_lo : |u| - r ≤ |u - v| := by
          have h1 : |u| ≤ |u - v| + |v| := by
            have := abs_add_le (u - v) v; rw [sub_add_cancel] at this; exact this
          have hv_ab : |v| ≤ r := abs_le.mpr hv
          linarith only [h1, hv_ab]
        have hab_uv_hi : |u - v| ≤ z_cut + r := by
          have h1 : |u - v| ≤ |u| + |v| := abs_sub u v
          have hv_ab : |v| ≤ r := abs_le.mpr hv
          linarith only [h1, hv_ab, huz]
        have hcos_uv_le : Real.cos (freqX0 * (u - v)) ≤ Real.cos (freqX0 * (|u| - r)) := by
          have hca : Real.cos (freqX0 * (u - v)) = Real.cos (freqX0 * |u - v|) := by
            rcases le_or_gt 0 (u - v) with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
          rw [hca]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨mul_nonneg freqX0_pos.le (by linarith only [hru]), by nlinarith only [hwr_pi, freqX0_pos, hr_pos, huz]⟩
            ⟨mul_nonneg freqX0_pos.le (abs_nonneg _), by nlinarith only [hwr_pi, freqX0_pos, hab_uv_hi]⟩
            (mul_le_mul_of_nonneg_left hab_uv_lo freqX0_pos.le)
        have hcos_sub_eq : Real.cos (freqX0 * (|u| - r)) = t * Real.cos (freqX0 * r) + Real.sqrt (1 - t ^ 2) * Real.sin (freqX0 * r) := by
          rw [mul_sub, Real.cos_sub, ← ht_eq]
          have hsin_nn : 0 ≤ Real.sin (freqX0 * |u|) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freqX0_pos.le (abs_nonneg u)) (by nlinarith only [hwr_pi, freqX0_pos, hr_pos, huz])
          have hsin_sq : Real.sin (freqX0 * |u|) = Real.sqrt (1 - t ^ 2) := by
            rw [← Real.sqrt_sq hsin_nn, ht_eq]; congr 1; linarith only [Real.sin_sq_add_cos_sq (freqX0 * |u|)]
          rw [hsin_sq]
        have ht_cos_le : t * Real.cos (freqX0 * r) ≤ t * qT cUse := by
          by_cases hnn1 : nnSide == 1
          · simp only [hnn1, ↓reduceIte] at hside ⊢
            have ht0 : 0 ≤ t := le_trans (div_nonneg (by exact_mod_cast of_decide_eq_true hside) hqS_R.le) hst_lo
            dsimp only [cUse]; simp only [hnn1, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left hcos_r_hi ht0
          · simp only [hnn1, Bool.false_eq_true, ↓reduceIte] at hside ⊢
            have ht0 : t ≤ 0 := le_trans hst_hi (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast of_decide_eq_true hside) hqS_R.le)
            dsimp only [cUse]; simp only [hnn1, Bool.false_eq_true, ↓reduceIte]
            nlinarith only [ht0, hcos_r_lo]
        have hsqrt_le : Real.sqrt (1 - t ^ 2) ≤ ((cT : ℝ) - (aT : ℝ) * t) / (bT : ℝ) :=
          pythagorean_tangent_sqrt_le hpythR hbT_R hcT_R.le (Real.abs_cos_le_one _)
        have hsin_r_nn : 0 ≤ Real.sin (freqX0 * r) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freqX0_pos.le hr_pos.le) (by nlinarith only [hwr_pi, freqX0_pos, hz_pos])
        have hsin_prod_le : Real.sqrt (1 - t ^ 2) * Real.sin (freqX0 * r) ≤
            (((cT : ℝ) - (aT : ℝ) * t) / (bT : ℝ)) * qT sinHi := by
          have h1 : Real.sqrt (1 - t ^ 2) * Real.sin (freqX0 * r) ≤
              Real.sqrt (1 - t ^ 2) * qT sinHi := mul_le_mul_of_nonneg_left hsin_r_hi (Real.sqrt_nonneg _)
          have h2 : Real.sqrt (1 - t ^ 2) * qT sinHi ≤
              (((cT : ℝ) - (aT : ℝ) * t) / (bT : ℝ)) * qT sinHi :=
            mul_le_mul_of_nonneg_right hsqrt_le (div_nonneg (by exact_mod_cast hshi_pos.le) dualTrigScale_pos.le)
          linarith only [h1, h2]
        have hpoly_div : trigKernel w u ≤ 1 - t * qT cUse - (((cT : ℝ) - (aT : ℝ) * t) / (bT : ℝ)) * qT sinHi := by
          have hden : (0 : ℝ) < (kerScale : ℝ) * (bT : ℝ) * (dualTrigScale : ℝ) := mul_pos (mul_pos kerScale_pos hbT_R) dualTrigScale_pos
          refine le_of_mul_le_mul_right ?_ hden
          have hid : (1 - t * qT cUse - (((cT : ℝ) - (aT : ℝ) * t) / (bT : ℝ)) * qT sinHi - trigKernel w u) *
              ((kerScale : ℝ) * (bT : ℝ) * (dualTrigScale : ℝ)) =
              (sc : ℝ) * (-(kerScale : ℝ) * trigKernel w u) + (c0 : ℝ) + (c1 : ℝ) * t := by
            dsimp only [sc, c0, c1, qT]; push_cast; field_simp [hbT_R.ne', dualTrigScale_pos.ne'] ; ring
          have hdiff_nn : 0 ≤ (1 - t * qT cUse - (((cT : ℝ) - (aT : ℝ) * t) / (bT : ℝ)) * qT sinHi - trigKernel w u) *
              ((kerScale : ℝ) * (bT : ℝ) * (dualTrigScale : ℝ)) := by rw [hid]; exact hnn
          linarith only [hdiff_nn]
        linarith only [hcos_uv_le, hcos_sub_eq, ht_cos_le, hsin_prod_le, hpoly_div]
  exact ⟨hw_len, hh_nn, hr_pos, hrz, hic_bound, hD_core, hD_mid, hD_out⟩

theorem dual_sound (idx : Nat) (hidx : idx < 10) :
    let d := dualTable.getD idx dummyDual
    let ws := d.1
    let w : List ℝ := ws.map qK
    let h : ℝ := q d.2.2.2.1
    let r : ℝ := (d.2.2.2.2.1 : ℝ) / (d.2.2.2.2.2.1 : ℝ)
    let z_cut : ℝ := (d.2.2.2.2.2.2.1 : ℝ) / (d.2.2.2.2.2.2.2.1 : ℝ)
    w.length = 37 ∧
    0 ≤ h ∧
    0 < r ∧ r < z_cut ∧
    q d.2.2.1 ≤ w.getD 0 0 - ∑ j ∈ Finset.Icc 1 36, |w.getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) ∧
    (∀ u ∈ periodDom, |u| ≤ r → trigKernel w u + h * tauR r u ≤ 0) ∧
    (∀ u ∈ periodDom, r < |u| → |u| ≤ z_cut → ∀ v ∈ Set.Icc (-r) r, trigKernel w u ≤ 1 - Real.cos (freqX0 * (u - v))) ∧
    (∀ u ∈ periodDom, z_cut < |u| → trigKernel w u ≤ 0) :=
  dual_sound_of_ok (dualTable.getD idx dummyDual) (dualTable_all_ok idx hidx)


private lemma cert_hl1_1 {rN rD aStarS : Int} (hrD_pos : 0 < rD)
    (hd2N_pos : 0 < 10 * rD * rD - 425 * 4 * rN * rN)
    (hl1_1I : 3 * UCapS * (10 * rD * rD) * (10 * rD * rD) ≤
      2 * aStarS * (10 * rD * rD - 425 * 4 * rN * rN) *
        ((10 * rD * rD) + (10 * rD * rD - 425 * 4 * rN * rN))) :
    let r : ℝ := (rN : ℝ) / (rD : ℝ)
    (3 / 2 : ℝ) * q UCapS / (1 - paramB * (2 * r) ^ 2) - q aStarS ≤ q aStarS * (1 - paramB * (2 * r) ^ 2) := by
  intro r
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have hd : (0 : ℝ) < 10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ) := by exact_mod_cast hd2N_pos
  have h1 : 3 * (UCapS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ)) * (10 * (rD : ℝ) * (rD : ℝ)) ≤
      2 * (aStarS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ)) *
        ((10 * (rD : ℝ) * (rD : ℝ)) + (10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ))) := by
    exact_mod_cast hl1_1I
  have hden : (0 : ℝ) < 2 * (certScale : ℝ) * (10 * (rD : ℝ) * (rD : ℝ)) *
      (10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ)) := by positivity
  have hid : (q aStarS * (1 - paramB * (2 * r) ^ 2) - ((3 / 2 : ℝ) * q UCapS / (1 - paramB * (2 * r) ^ 2) - q aStarS)) *
      (2 * (certScale : ℝ) * (10 * (rD : ℝ) * (rD : ℝ)) *
        (10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ))) =
      2 * (aStarS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ)) *
        ((10 * (rD : ℝ) * (rD : ℝ)) + (10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ))) -
      3 * (UCapS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ)) * (10 * (rD : ℝ) * (rD : ℝ)) := by
    dsimp only [r]; unfold q paramB
    set D := 10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ)
    have hD_ne : D ≠ 0 := hd.ne'
    have hB_eq : 1 - (425 : ℝ) / 10 * (2 * ((rN : ℝ) / (rD : ℝ))) ^ 2 = D / (10 * (rD : ℝ) * (rD : ℝ)) := by
      dsimp only [D]; field_simp [hrD_R.ne']; ring
    rw [hB_eq]; field_simp [hS.ne', hrD_R.ne', hD_ne]; ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith only [hid, h1]) hden)

private lemma cert_hl1_2 {rN rD aStarS : Int} (hrD_pos : 0 < rD)
    (hdmN_pos : 0 < 10 * (40 * rD) * (40 * rD) - 425 * (40 * rN + rD) * (40 * rN + rD))
    (hl1_2I : 160 * UCapS * (10 * (40 * rD) * (40 * rD)) ≤
      303 * aStarS * (10 * (40 * rD) * (40 * rD) - 425 * (40 * rN + rD) * (40 * rN + rD))) :
    let r : ℝ := (rN : ℝ) / (rD : ℝ)
    q UCapS / (1 - paramB * (r + (1 / 20 : ℝ) / 2) ^ 2) - q aStarS ≤ q aStarS * (1 - paramB * (1 / 20 : ℝ) ^ 2) := by
  intro r
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have hd : (0 : ℝ) < 10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ)) := by
    exact_mod_cast hdmN_pos
  have h1 : 160 * (UCapS : ℝ) * (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ))) ≤
      303 * (aStarS : ℝ) * (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ))) := by
    exact_mod_cast hl1_2I
  have hden : (0 : ℝ) < 160 * (certScale : ℝ) *
      (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ))) := by positivity
  have hid : (q aStarS * (1 - paramB * (1 / 20 : ℝ) ^ 2) - (q UCapS / (1 - paramB * (r + (1 / 20 : ℝ) / 2) ^ 2) - q aStarS)) *
      (160 * (certScale : ℝ) *
        (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ)))) =
      303 * (aStarS : ℝ) * (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ))) -
      160 * (UCapS : ℝ) * (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ))) := by
    dsimp only [r]; unfold q paramB
    set D := 10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ))
    have hD_ne : D ≠ 0 := hd.ne'
    have hB_eq : 1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ) + (1 / 20 : ℝ) / 2) ^ 2 =
        D / (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ))) := by
      dsimp only [D]; field_simp [hrD_R.ne']; ring
    rw [hB_eq]; field_simp [hS.ne', hrD_R.ne', hD_ne]; ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith only [hid, h1]) hden)

private lemma cert_sm_half {rN rD sqI aI : Int} (hrD_pos : 0 < rD) (haP : 0 < aI)
    (dwK phiI numI denI : Int) (hphiP : 0 < phiI) (hdenP : 0 < denI)
    (hI : denI * certScale * (2 * dwK * sqI * (41075343 * rN) * phiI + deltaHiCapS * certScale * (75000000 * rD)) ≤
      2 * aI * numI * (75000000 * rD) * phiI) :
    (q sqI * ((dwK : ℝ) * ((4 / 3 : ℝ) * targetM * ((rN : ℝ) / (rD : ℝ)))) + (deltaHi / 2) / q phiI) / q aI ≤
      (numI : ℝ) / ((denI : ℝ) * (certScale : ℝ)) := by
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have hphiR : (0 : ℝ) < (phiI : ℝ) := by exact_mod_cast hphiP
  have haR : (0 : ℝ) < (aI : ℝ) := by exact_mod_cast haP
  have hdenR : (0 : ℝ) < (denI : ℝ) := by exact_mod_cast hdenP
  have he_eq : (4 / 3 : ℝ) * targetM * ((rN : ℝ) / (rD : ℝ)) = (41075343 * (rN : ℝ)) / (75000000 * (rD : ℝ)) := by
    unfold targetM; field_simp [hrD_R.ne']; ring
  have hcast : (denI : ℝ) * (certScale : ℝ) * (2 * (dwK : ℝ) * (sqI : ℝ) * (41075343 * (rN : ℝ)) * (phiI : ℝ) +
      (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) ≤
      2 * (aI : ℝ) * (numI : ℝ) * (75000000 * (rD : ℝ)) * (phiI : ℝ) := by exact_mod_cast hI
  have h1 : (q sqI * ((dwK : ℝ) * ((4 / 3 : ℝ) * targetM * ((rN : ℝ) / (rD : ℝ)))) + (deltaHi / 2) / q phiI) / q aI ≤
      (q sqI * ((dwK : ℝ) * ((4 / 3 : ℝ) * targetM * ((rN : ℝ) / (rD : ℝ)))) + (q deltaHiCapS / 2) / q phiI) / q aI := by
    refine div_le_div_of_nonneg_right ?_ (div_nonneg haR.le hS.le)
    have hqphi_nn : 0 ≤ q phiI := div_nonneg hphiR.le hS.le
    linarith only [div_le_div_of_nonneg_right (show deltaHi / 2 ≤ q deltaHiCapS / 2 by linarith only [deltaHi_hi]) hqphi_nn]
  refine le_trans h1 ?_
  rw [he_eq]; unfold q
  have hrew : ((sqI : ℝ) / (certScale : ℝ) * ((dwK : ℝ) * ((41075343 * (rN : ℝ)) / (75000000 * (rD : ℝ)))) +
      ((deltaHiCapS : ℝ) / (certScale : ℝ) / 2) / ((phiI : ℝ) / (certScale : ℝ))) / ((aI : ℝ) / (certScale : ℝ)) =
      (2 * (dwK : ℝ) * (sqI : ℝ) * (41075343 * (rN : ℝ)) * (phiI : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) /
      (2 * (aI : ℝ) * (75000000 * (rD : ℝ)) * (phiI : ℝ)) := by
    field_simp [hS.ne', hrD_R.ne', hphiR.ne', haR.ne']
  rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
  have hL : (2 * (dwK : ℝ) * (sqI : ℝ) * (41075343 * (rN : ℝ)) * (phiI : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) *
      ((denI : ℝ) * (certScale : ℝ)) =
      (denI : ℝ) * (certScale : ℝ) * (2 * (dwK : ℝ) * (sqI : ℝ) * (41075343 * (rN : ℝ)) * (phiI : ℝ) +
        (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) := by ring
  have hR : (numI : ℝ) * (2 * (aI : ℝ) * (75000000 * (rD : ℝ)) * (phiI : ℝ)) =
      2 * (aI : ℝ) * (numI : ℝ) * (75000000 * (rD : ℝ)) * (phiI : ℝ) := by ring
  linarith only [hcast, hL, hR]

private abbrev DblBandEntry :=
  (Nat × Int × Int × Int × Int × Int × Int × Int × Int) ×
  (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) ×
  (Nat × Int × Nat × Int × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int) ×
  (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int)

private lemma dblBand_hcert {rN rD gLoS exS qLoS capS lamS bS cCurvS phiVarS
    etaS ptmS s0S KvLoS wLoS wHiS FubS cSqS JloS exUbS : Int}
    (hrD_pos : 0 < rD) (hqLo_pos : 0 < qLoS) (hcCurv_pos : 0 < cCurvS)
    (heta_pos : 0 < etaS) (hFub_nn : 0 ≤ FubS) (hKvLo_pos : 0 < KvLoS)
    (htrB1 : 0 < q bS) (htrVar1 : 0 < q phiVarS)
    (hden_posI : bS * kernelPInts.getD 1 0 * kernelPInts.getD 1 0 < certScale * kerScale * kerScale)
    (hKvLo_leI : KvLoS * (12 * (41075343 * 41075343) * certScale * certScale) ≤
      (certScale - etaS) * cCurvS * qLoS * qLoS * 10000)
    (hwLo_leI : wLoS * (2 * 10000000 * 10000000 * rD * rD * qLoS) *
      (256 * (41075343 * 41075343) * phiVarS * phiVarS * etaS * cCurvS) ≤
      certScale * ((44939095 * 44939095 * rN * rN * exS) *
        (256 * (41075343 * 41075343) * phiVarS * phiVarS * etaS * cCurvS) +
        (3 * (44939095 * 44939095 * 44939095 * 44939095) * deltaLoCapS * deltaLoCapS * certScale) *
        (2 * 10000000 * 10000000 * rD * rD * qLoS)))
    (hwHi_leI : certScale * ((44939095 * 44939095 * rN * rN * exS) *
        (256 * (41075343 * 41075343) * phiVarS * phiVarS * etaS * cCurvS) +
        (3 * (44939095 * 44939095 * 44939095 * 44939095) * deltaHiCapS * deltaHiCapS * certScale) *
        (2 * 10000000 * 10000000 * rD * rD * qLoS)) ≤
      wHiS * (2 * 10000000 * 10000000 * rD * rD * qLoS) *
      (256 * (41075343 * 41075343) * phiVarS * phiVarS * etaS * cCurvS))
    (hptm_bigI : (bS + wHiS) * certScale * certScale < KvLoS * ptmS * ptmS)
    (hw_okI : wHiS + 2 * s0S + bS ≤ 2 * certScale)
    (hF_loI :
      ((s0S + wLoS) * (bS * certScale - 2 * s0S * certScale + s0S * s0S) +
       (bS * certScale - 2 * wLoS * certScale + 2 * wLoS * s0S - 4 * s0S * certScale + 3 * s0S * s0S) * (bS - s0S) ≤
         bS * FubS * certScale) ∧
      ((s0S + wLoS) * (bS * certScale - 2 * s0S * certScale + s0S * s0S) -
       (bS * certScale - 2 * wLoS * certScale + 2 * wLoS * s0S - 4 * s0S * certScale + 3 * s0S * s0S) * s0S ≤
         bS * FubS * certScale))
    (hF_hiI :
      ((s0S + wHiS) * (bS * certScale - 2 * s0S * certScale + s0S * s0S) +
       (bS * certScale - 2 * wHiS * certScale + 2 * wHiS * s0S - 4 * s0S * certScale + 3 * s0S * s0S) * (bS - s0S) ≤
         bS * FubS * certScale) ∧
      ((s0S + wHiS) * (bS * certScale - 2 * s0S * certScale + s0S * s0S) -
       (bS * certScale - 2 * wHiS * certScale + 2 * wHiS * s0S - 4 * s0S * certScale + 3 * s0S * s0S) * s0S ≤
         bS * FubS * certScale))
    (hcSq_leI : bS * (2 * uHiS - capS) * (2 * uHiS - capS) * kernelPInts.getD 1 0 * kernelPInts.getD 1 0 ≤
      4 * cSqS * certScale * (certScale * kerScale * kerScale - bS * kernelPInts.getD 1 0 * kernelPInts.getD 1 0))
    (hJlo_leI : (JloS * bS + deltaHiCapS * certScale) * (150000000 * rD) ≤
      certScale * bS * (3 * 8924657 * rD + 2 * 41075343 * rN))
    (hexUb_leI : 4 * FubS * certScale ≤ exUbS * KvLoS)
    (hmgI : 0 < (JloS * certScale * certScale - uHiS * uHiS * certScale - cSqS * certScale * certScale) +
      (certScale - lamS) * uHiS * gLoS - (certScale - uHiS) * capS * certScale - exUbS * certScale * certScale) :
    let r : ℝ := (rN : ℝ) / (rD : ℝ)
    let var_phi := (freqX0 ^ 2 / 2) * (r ^ 2 * q exS / q qLoS)
    let gamma0 := (q qLoS / (2 * targetM)) ^ 2 / 3
    let c_err := (freqX0 ^ 2 / 2) * q qLoS * (deltaHi / 2) / (4 * targetM ^ 2 * q phiVarS)
    let K_v := (1 - q etaS) * q cCurvS * gamma0
    let w_phi := var_phi + c_err ^ 2 / (4 * q etaS * q cCurvS * gamma0)
    let L := 1 / q bS
    let e := (4 / 3 : ℝ) * targetM * r
    let J := 1 - 2 * targetM + e - deltaHi / q bS
    let c_sq := ((q uHiS - q capS / 2) * kerP.getD 1 0) ^ 2 / (1 / q bS - kerP.getD 1 0 ^ 2)
    (q bS < K_v * (q ptmS) ^ 2 - w_phi) ∧
    (w_phi + 2 * q s0S + q bS ≤ 2) ∧
    ((q s0S + w_phi) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S) ≤ q FubS) ∧
    ((q s0S + w_phi) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S ≤ q FubS) ∧
    (0 < (J - (q uHiS) ^ 2 - c_sq) + (1 - q lamS) * q uHiS * q gLoS - (1 - q uHiS) * q capS - 4 * q FubS / K_v) := by
  intro r var_phi gamma0 c_err K_v w_phi L e J c_sq
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have hKv_posR : 0 < q KvLoS := div_pos (by exact_mod_cast hKvLo_pos) hS
  have hKv_ge : q KvLoS ≤ K_v := by
    have h1 : (KvLoS : ℝ) * (12 * (41075343 * 41075343) * (certScale : ℝ) * (certScale : ℝ)) ≤
        ((certScale : ℝ) - (etaS : ℝ)) * (cCurvS : ℝ) * (qLoS : ℝ) * (qLoS : ℝ) * 10000 := by exact_mod_cast hKvLo_leI
    have hrew : K_v = (((certScale : ℝ) - (etaS : ℝ)) * (cCurvS : ℝ) * (qLoS : ℝ) * (qLoS : ℝ) * 10000) /
        (12 * (41075343 * 41075343) * (certScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) := by
      dsimp only [K_v, gamma0]; unfold q targetM
      have hSval : (certScale : ℝ) = 1000000000000 := by norm_num [certScale]
      rw [hSval]; field_simp ; ring
    rw [hrew]; unfold q
    rw [div_le_div_iff₀ hS (by positivity)]
    have hm := mul_le_mul_of_nonneg_right h1 hS.le
    have hL : (KvLoS : ℝ) * (12 * (41075343 * 41075343) * (certScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) =
        ((KvLoS : ℝ) * (12 * (41075343 * 41075343) * (certScale : ℝ) * (certScale : ℝ))) * (certScale : ℝ) := by ring
    linarith only [hm, hL]
  have hKv_pos : 0 < K_v := lt_of_lt_of_le hKv_posR hKv_ge
  have hetaP : (0 : ℝ) < (etaS : ℝ) := by exact_mod_cast heta_pos
  have hcCurvP : (0 : ℝ) < (cCurvS : ℝ) := by exact_mod_cast hcCurv_pos
  have hqLoP : (0 : ℝ) < (qLoS : ℝ) := by exact_mod_cast hqLo_pos
  have hphiVarP : (0 : ℝ) < (phiVarS : ℝ) := by
    have : (0 : ℝ) < q phiVarS := htrVar1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
  have heps_eq : c_err ^ 2 / (4 * q etaS * q cCurvS * gamma0) =
      (3 * (44939095 : ℝ) ^ 4 * deltaHi ^ 2 * (certScale : ℝ) ^ 3) /
      (256 * (41075343 * 41075343) * (phiVarS : ℝ) ^ 2 * (etaS : ℝ) * (cCurvS : ℝ)) := by
    dsimp only [c_err, gamma0]; unfold q freqX0 targetM
    have hSval : (certScale : ℝ) = 1000000000000 := by norm_num [certScale]
    rw [hSval]; field_simp [hqLoP.ne', hphiVarP.ne', hetaP.ne', hcCurvP.ne'] ; ring
  have hvar_eq : var_phi = (44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) /
      (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)) := by
    dsimp only [var_phi, r]; unfold q freqX0; field_simp [hrD_R.ne', hqLoP.ne', hS.ne']
  have hdelta_lo_nn : 0 ≤ q deltaLoCapS := by unfold q deltaLoCapS certScale; norm_num
  have hdelta_sq_lo : (q deltaLoCapS) ^ 2 ≤ deltaHi ^ 2 := sq_le_sq' (by linarith only [hdelta_lo_nn, deltaHi_lo]) deltaHi_lo
  have hdelta_sq_hi : deltaHi ^ 2 ≤ (q deltaHiCapS) ^ 2 := sq_le_sq' (by linarith only [hdelta_lo_nn, deltaHi_lo, deltaHi_hi]) deltaHi_hi
  have hw_lo : q wLoS ≤ w_phi := by
    dsimp only [w_phi]; rw [hvar_eq, heps_eq]
    have h1 : (3 * (44939095 : ℝ) ^ 4 * (deltaLoCapS : ℝ) * (deltaLoCapS : ℝ) * (certScale : ℝ)) /
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) ≤
        (3 * (44939095 : ℝ) ^ 4 * deltaHi ^ 2 * (certScale : ℝ) ^ 3) /
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) ^ 2 * (etaS : ℝ) * (cCurvS : ℝ)) := by
      have hsq' : (deltaLoCapS : ℝ) * (deltaLoCapS : ℝ) ≤ deltaHi ^ 2 * (certScale : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hdelta_sq_lo (sq_nonneg (certScale : ℝ))
        unfold q at this; rw [div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hS).ne'] at this; linarith only [this, show (deltaLoCapS : ℝ) ^ 2 = (deltaLoCapS : ℝ) * (deltaLoCapS : ℝ) by ring]
      rw [show (256 * (41075343 * 41075343) * (phiVarS : ℝ) ^ 2 * (etaS : ℝ) * (cCurvS : ℝ)) =
          256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hfac : (0 : ℝ) ≤ 3 * (44939095 : ℝ) ^ 4 * (certScale : ℝ) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hsq' hfac]
    have hcast : (wLoS : ℝ) * (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)) *
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) ≤
        (certScale : ℝ) * ((44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) *
          (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) +
          (3 * (44939095 * 44939095 * 44939095 * 44939095) * (deltaLoCapS : ℝ) * (deltaLoCapS : ℝ) * (certScale : ℝ)) *
          (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ))) := by exact_mod_cast hwLo_leI
    have h2 : q wLoS ≤ (44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) /
        (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)) +
        (3 * (44939095 : ℝ) ^ 4 * (deltaLoCapS : ℝ) * (deltaLoCapS : ℝ) * (certScale : ℝ)) /
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) := by
      unfold q
      set vD := 2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)
      set eD := 256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)
      have hvD : 0 < vD := by dsimp only [vD]; positivity
      have heD : 0 < eD := by dsimp only [eD]; positivity
      rw [div_add_div _ _ hvD.ne' heD.ne', div_le_div_iff₀ hS (mul_pos hvD heD)]
      have hp4 : (44939095 : ℝ) ^ 4 = 44939095 * 44939095 * 44939095 * 44939095 := by ring
      rw [hp4]
      calc (wLoS : ℝ) * (vD * eD)
          = (wLoS : ℝ) * (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)) *
              (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) := by
            dsimp only [vD, eD]; ring
        _ ≤ (certScale : ℝ) * ((44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) *
              (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) +
              (3 * (44939095 * 44939095 * 44939095 * 44939095) * (deltaLoCapS : ℝ) * (deltaLoCapS : ℝ) * (certScale : ℝ)) *
              (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ))) := hcast
        _ = ((44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) * eD +
              vD * (3 * (44939095 * 44939095 * 44939095 * 44939095) * (deltaLoCapS : ℝ) * (deltaLoCapS : ℝ) * (certScale : ℝ))) *
              (certScale : ℝ) := by
            dsimp only [vD, eD]; ring
    linarith only [h1, h2]
  have hw_hi : w_phi ≤ q wHiS := by
    dsimp only [w_phi]; rw [hvar_eq, heps_eq]
    have h1 : (3 * (44939095 : ℝ) ^ 4 * deltaHi ^ 2 * (certScale : ℝ) ^ 3) /
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) ^ 2 * (etaS : ℝ) * (cCurvS : ℝ)) ≤
        (3 * (44939095 : ℝ) ^ 4 * (deltaHiCapS : ℝ) * (deltaHiCapS : ℝ) * (certScale : ℝ)) /
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) := by
      have hsq' : deltaHi ^ 2 * (certScale : ℝ) ^ 2 ≤ (deltaHiCapS : ℝ) * (deltaHiCapS : ℝ) := by
        have := mul_le_mul_of_nonneg_right hdelta_sq_hi (sq_nonneg (certScale : ℝ))
        unfold q at this; rw [div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hS).ne'] at this; linarith only [this, show (deltaHiCapS : ℝ) ^ 2 = (deltaHiCapS : ℝ) * (deltaHiCapS : ℝ) by ring]
      rw [show (256 * (41075343 * 41075343) * (phiVarS : ℝ) ^ 2 * (etaS : ℝ) * (cCurvS : ℝ)) =
          256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hfac : (0 : ℝ) ≤ 3 * (44939095 : ℝ) ^ 4 * (certScale : ℝ) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hsq' hfac]
    have hcast : (certScale : ℝ) * ((44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) *
          (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) +
          (3 * (44939095 * 44939095 * 44939095 * 44939095) * (deltaHiCapS : ℝ) * (deltaHiCapS : ℝ) * (certScale : ℝ)) *
          (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ))) ≤
        (wHiS : ℝ) * (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)) *
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) := by exact_mod_cast hwHi_leI
    have h2 : (44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) /
        (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)) +
        (3 * (44939095 : ℝ) ^ 4 * (deltaHiCapS : ℝ) * (deltaHiCapS : ℝ) * (certScale : ℝ)) /
        (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) ≤ q wHiS := by
      unfold q
      set vD := 2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)
      set eD := 256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)
      have hvD : 0 < vD := by dsimp only [vD]; positivity
      have heD : 0 < eD := by dsimp only [eD]; positivity
      rw [div_add_div _ _ hvD.ne' heD.ne', div_le_div_iff₀ (mul_pos hvD heD) hS]
      have hp4 : (44939095 : ℝ) ^ 4 = 44939095 * 44939095 * 44939095 * 44939095 := by ring
      rw [hp4]
      calc ((44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) * eD +
              vD * (3 * (44939095 * 44939095 * 44939095 * 44939095) * (deltaHiCapS : ℝ) * (deltaHiCapS : ℝ) * (certScale : ℝ))) *
              (certScale : ℝ)
          = (certScale : ℝ) * ((44939095 * 44939095 * (rN : ℝ) * (rN : ℝ) * (exS : ℝ)) *
              (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) +
              (3 * (44939095 * 44939095 * 44939095 * 44939095) * (deltaHiCapS : ℝ) * (deltaHiCapS : ℝ) * (certScale : ℝ)) *
              (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ))) := by
            dsimp only [vD, eD]; ring
        _ ≤ (wHiS : ℝ) * (2 * 10000000 * 10000000 * (rD : ℝ) * (rD : ℝ) * (qLoS : ℝ)) *
              (256 * (41075343 * 41075343) * (phiVarS : ℝ) * (phiVarS : ℝ) * (etaS : ℝ) * (cCurvS : ℝ)) := hcast
        _ = (wHiS : ℝ) * (vD * eD) := by
            dsimp only [vD, eD]; ring
    linarith only [h1, h2]
  have hc1 : q bS < K_v * (q ptmS) ^ 2 - w_phi := by
    have h1 : ((bS : ℝ) + (wHiS : ℝ)) * (certScale : ℝ) * (certScale : ℝ) < (KvLoS : ℝ) * (ptmS : ℝ) * (ptmS : ℝ) := by
      exact_mod_cast hptm_bigI
    have h2 : q bS + q wHiS < q KvLoS * (q ptmS) ^ 2 := by
      unfold q; rw [← add_div, div_pow, div_mul_div_comm, div_lt_div_iff₀ hS (by positivity)]
      have hm := mul_lt_mul_of_pos_right h1 hS
      have hL : ((bS : ℝ) + (wHiS : ℝ)) * ((certScale : ℝ) * (certScale : ℝ) ^ 2) =
          (((bS : ℝ) + (wHiS : ℝ)) * (certScale : ℝ) * (certScale : ℝ)) * (certScale : ℝ) := by ring
      have hR : ((KvLoS : ℝ) * (ptmS : ℝ) ^ 2) * (certScale : ℝ) =
          ((KvLoS : ℝ) * (ptmS : ℝ) * (ptmS : ℝ)) * (certScale : ℝ) := by ring
      linarith only [hm, hL, hR]
    have h3 : q KvLoS * (q ptmS) ^ 2 ≤ K_v * (q ptmS) ^ 2 := mul_le_mul_of_nonneg_right hKv_ge (sq_nonneg _)
    linarith only [h2, h3, hw_hi]
  have hc2 : w_phi + 2 * q s0S + q bS ≤ 2 := by
    have h1 : (wHiS : ℝ) + 2 * (s0S : ℝ) + (bS : ℝ) ≤ 2 * (certScale : ℝ) := by exact_mod_cast hw_okI
    have h2 : q wHiS + 2 * q s0S + q bS ≤ 2 := by
      unfold q; rw [show (wHiS : ℝ) / (certScale : ℝ) + 2 * ((s0S : ℝ) / (certScale : ℝ)) + (bS : ℝ) / (certScale : ℝ) =
        ((wHiS : ℝ) + 2 * (s0S : ℝ) + (bS : ℝ)) / (certScale : ℝ) by ring, div_le_iff₀ hS]; linarith only [h1]
    linarith only [h2, hw_hi]
  have hF_ep : ∀ wS : Int,
      ((s0S + wS) * (bS * certScale - 2 * s0S * certScale + s0S * s0S) +
       (bS * certScale - 2 * wS * certScale + 2 * wS * s0S - 4 * s0S * certScale + 3 * s0S * s0S) * (bS - s0S) ≤
         bS * FubS * certScale) ∧
      ((s0S + wS) * (bS * certScale - 2 * s0S * certScale + s0S * s0S) -
       (bS * certScale - 2 * wS * certScale + 2 * wS * s0S - 4 * s0S * certScale + 3 * s0S * s0S) * s0S ≤
         bS * FubS * certScale) →
      ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
        (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S) ≤ q FubS) ∧
      ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
        (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S ≤ q FubS) := by
    intro wS ⟨h1I, h2I⟩
    have hbP : (0 : ℝ) < (bS : ℝ) := by
      have : (0 : ℝ) < q bS := htrB1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
    have hden : (0 : ℝ) < (bS : ℝ) * (certScale : ℝ) ^ 2 := by positivity
    have h1R : ((s0S : ℝ) + (wS : ℝ)) * ((bS : ℝ) * (certScale : ℝ) - 2 * (s0S : ℝ) * (certScale : ℝ) + (s0S : ℝ) * (s0S : ℝ)) +
        ((bS : ℝ) * (certScale : ℝ) - 2 * (wS : ℝ) * (certScale : ℝ) + 2 * (wS : ℝ) * (s0S : ℝ) - 4 * (s0S : ℝ) * (certScale : ℝ) + 3 * (s0S : ℝ) * (s0S : ℝ)) *
        ((bS : ℝ) - (s0S : ℝ)) ≤ (bS : ℝ) * (FubS : ℝ) * (certScale : ℝ) := by exact_mod_cast h1I
    have h2R : ((s0S : ℝ) + (wS : ℝ)) * ((bS : ℝ) * (certScale : ℝ) - 2 * (s0S : ℝ) * (certScale : ℝ) + (s0S : ℝ) * (s0S : ℝ)) -
        ((bS : ℝ) * (certScale : ℝ) - 2 * (wS : ℝ) * (certScale : ℝ) + 2 * (wS : ℝ) * (s0S : ℝ) - 4 * (s0S : ℝ) * (certScale : ℝ) + 3 * (s0S : ℝ) * (s0S : ℝ)) *
        (s0S : ℝ) ≤ (bS : ℝ) * (FubS : ℝ) * (certScale : ℝ) := by exact_mod_cast h2I
    constructor
    · refine le_of_mul_le_mul_right ?_ hden
      have hid : ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S) - q FubS) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) =
          ((s0S : ℝ) + (wS : ℝ)) * ((bS : ℝ) * (certScale : ℝ) - 2 * (s0S : ℝ) * (certScale : ℝ) + (s0S : ℝ) * (s0S : ℝ)) +
           ((bS : ℝ) * (certScale : ℝ) - 2 * (wS : ℝ) * (certScale : ℝ) + 2 * (wS : ℝ) * (s0S : ℝ) - 4 * (s0S : ℝ) * (certScale : ℝ) + 3 * (s0S : ℝ) * (s0S : ℝ)) *
           ((bS : ℝ) - (s0S : ℝ)) - (bS : ℝ) * (FubS : ℝ) * (certScale : ℝ) := by
        dsimp only [L]; unfold q; field_simp [hbP.ne', hS.ne'] ; ring
      have hle0 : ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S) - q FubS) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) ≤ 0 := by rw [hid]; linarith only [h1R]
      linarith only [hle0, show ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S) - q FubS) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) =
          ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S)) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) - q FubS * ((bS : ℝ) * (certScale : ℝ) ^ 2) by ring]
    · refine le_of_mul_le_mul_right ?_ hden
      have hid : ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S - q FubS) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) =
          ((s0S : ℝ) + (wS : ℝ)) * ((bS : ℝ) * (certScale : ℝ) - 2 * (s0S : ℝ) * (certScale : ℝ) + (s0S : ℝ) * (s0S : ℝ)) -
           ((bS : ℝ) * (certScale : ℝ) - 2 * (wS : ℝ) * (certScale : ℝ) + 2 * (wS : ℝ) * (s0S : ℝ) - 4 * (s0S : ℝ) * (certScale : ℝ) + 3 * (s0S : ℝ) * (s0S : ℝ)) *
           (s0S : ℝ) - (bS : ℝ) * (FubS : ℝ) * (certScale : ℝ) := by
        dsimp only [L]; unfold q; field_simp [hbP.ne', hS.ne'] ; ring
      have hle0 : ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S - q FubS) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) ≤ 0 := by rw [hid]; linarith only [h2R]
      linarith only [hle0, show ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S - q FubS) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) =
          ((q s0S + q wS) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
          (1 - 2 * L * q wS + (2 * L * q wS - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S) *
          ((bS : ℝ) * (certScale : ℝ) ^ 2) - q FubS * ((bS : ℝ) * (certScale : ℝ) ^ 2) by ring]
  have hFlo := hF_ep wLoS hF_loI
  have hFhi := hF_ep wHiS hF_hiI
  have hc3 : (q s0S + w_phi) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S) ≤ q FubS := by
    let α := q s0S * (1 - L * (2 * q s0S - (q s0S) ^ 2)) + (1 - 4 * L * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S)
    let β := (1 - L * (2 * q s0S - (q s0S) ^ 2)) + (-2 * L + 2 * L * q s0S) * (q bS - q s0S)
    have heq : ∀ w : ℝ, (q s0S + w) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) +
        (1 - 2 * L * w + (2 * L * w - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * (q bS - q s0S) = α + β * w := fun w => by
      dsimp only [α, β]; ring
    rw [heq]; exact linear_le_of_endpoints hw_lo hw_hi (by rw [← heq]; exact hFlo.1) (by rw [← heq]; exact hFhi.1)
  have hc4 : (q s0S + w_phi) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
      (1 - 2 * L * w_phi + (2 * L * w_phi - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S ≤ q FubS := by
    let α := q s0S * (1 - L * (2 * q s0S - (q s0S) ^ 2)) - (1 - 4 * L * q s0S + 3 * L * (q s0S) ^ 2) * q s0S
    let β := (1 - L * (2 * q s0S - (q s0S) ^ 2)) - (-2 * L + 2 * L * q s0S) * q s0S
    have heq : ∀ w : ℝ, (q s0S + w) * (1 - L * (2 * q s0S - (q s0S) ^ 2)) -
        (1 - 2 * L * w + (2 * L * w - 4 * L) * q s0S + 3 * L * (q s0S) ^ 2) * q s0S = α + β * w := fun w => by
      dsimp only [α, β]; ring
    rw [heq]; exact linear_le_of_endpoints hw_lo hw_hi (by rw [← heq]; exact hFlo.2) (by rw [← heq]; exact hFhi.2)
  have hc_sq_le : c_sq ≤ q cSqS := by
    dsimp only [c_sq]; rw [kerP_getD_eq]; unfold q qK
    have hbP : (0 : ℝ) < (bS : ℝ) := by
      have : (0 : ℝ) < q bS := htrB1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
    have hdP : (0 : ℝ) < (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
        (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) := by
      have : (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) <
          (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) := by exact_mod_cast hden_posI
      linarith only [this]
    have h1 : (bS : ℝ) * (2 * (uHiS : ℝ) - (capS : ℝ)) * (2 * (uHiS : ℝ) - (capS : ℝ)) *
        (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) ≤
        4 * (cSqS : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
          (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)) := by exact_mod_cast hcSq_leI
    rw [show (((uHiS : ℝ) / (certScale : ℝ) - (capS : ℝ) / (certScale : ℝ) / 2) * ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ))) ^ 2 /
        (1 / ((bS : ℝ) / (certScale : ℝ)) - ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ)) ^ 2) =
        ((bS : ℝ) * (2 * (uHiS : ℝ) - (capS : ℝ)) * (2 * (uHiS : ℝ) - (capS : ℝ)) *
          (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)) /
        (4 * (certScale : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
          (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ))) by
      set D := (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
          (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)
      have hD_ne : D ≠ 0 := hdP.ne'
      have hden_eq : 1 / ((bS : ℝ) / (certScale : ℝ)) - ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ)) ^ 2 =
          D / ((bS : ℝ) * (kerScale : ℝ) * (kerScale : ℝ)) := by
        dsimp only [D]; field_simp [hbP.ne', kerScale_pos.ne', hS.ne']
      rw [hden_eq]; field_simp [hS.ne', kerScale_pos.ne', hbP.ne', hD_ne]; ring,
      div_le_div_iff₀ (by positivity) hS]
    have hm := mul_le_mul_of_nonneg_right h1 hS.le
    have hR : (cSqS : ℝ) * (4 * (certScale : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
          (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ))) =
        (4 * (cSqS : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
          (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ))) * (certScale : ℝ) := by ring
    linarith only [hm, hR]
  have hJ_ge : q JloS ≤ J := by
    dsimp only [J, e]
    have h1 : 1 - 2 * targetM + (4 / 3 : ℝ) * targetM * r - q deltaHiCapS / q bS ≤
        1 - 2 * targetM + (4 / 3 : ℝ) * targetM * r - deltaHi / q bS := by
      linarith only [div_le_div_of_nonneg_right deltaHi_hi htrB1.le]
    refine le_trans ?_ h1
    have hbP : (0 : ℝ) < (bS : ℝ) := by
      have : (0 : ℝ) < q bS := htrB1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
    have hcast : ((JloS : ℝ) * (bS : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ)) * (150000000 * (rD : ℝ)) ≤
        (certScale : ℝ) * (bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) := by exact_mod_cast hJlo_leI
    dsimp only [r]; unfold q targetM
    have hrew : 1 - 2 * ((41075343 : ℝ) / 100000000) + (4 / 3 : ℝ) * ((41075343 : ℝ) / 100000000) * ((rN : ℝ) / (rD : ℝ)) -
        ((deltaHiCapS : ℝ) / (certScale : ℝ)) / ((bS : ℝ) / (certScale : ℝ)) =
        ((bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) - (deltaHiCapS : ℝ) * (150000000 * (rD : ℝ))) /
        ((bS : ℝ) * (150000000 * (rD : ℝ))) := by
      field_simp [hS.ne', hbP.ne', hrD_R.ne'] ; ring
    rw [hrew, div_le_div_iff₀ hS (by positivity)]
    have hdiff : ((bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) - (deltaHiCapS : ℝ) * (150000000 * (rD : ℝ))) * (certScale : ℝ) -
        (JloS : ℝ) * ((bS : ℝ) * (150000000 * (rD : ℝ))) =
        (certScale : ℝ) * (bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) -
        ((JloS : ℝ) * (bS : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ)) * (150000000 * (rD : ℝ)) := by ring
    linarith only [hcast, hdiff]
  have hex_le : 4 * q FubS / K_v ≤ q exUbS := by
    refine le_trans (div_le_div_of_nonneg_left (by have : 0 ≤ q FubS := div_nonneg (by exact_mod_cast hFub_nn) hS.le; linarith only [this]) hKv_posR hKv_ge) ?_
    unfold q; rw [le_div_iff₀ hS]
    have h1 : 4 * (FubS : ℝ) * (certScale : ℝ) ≤ (exUbS : ℝ) * (KvLoS : ℝ) := by exact_mod_cast hexUb_leI
    have hKvP : (0 : ℝ) < (KvLoS : ℝ) := by exact_mod_cast hKvLo_pos
    rw [show 4 * ((FubS : ℝ) / (certScale : ℝ)) / ((KvLoS : ℝ) / (certScale : ℝ)) * (certScale : ℝ) =
      (4 * (FubS : ℝ) * (certScale : ℝ)) / (KvLoS : ℝ) by field_simp [hS.ne', hKvP.ne'], div_le_iff₀ hKvP]
    exact h1
  have hmg_pos : 0 < (q JloS - (q uHiS) ^ 2 - q cSqS) + (1 - q lamS) * q uHiS * q gLoS - (1 - q uHiS) * q capS - q exUbS := by
    have h1 : (0 : ℝ) < ((JloS : ℝ) * (certScale : ℝ) * (certScale : ℝ) - (uHiS : ℝ) * (uHiS : ℝ) * (certScale : ℝ) -
        (cSqS : ℝ) * (certScale : ℝ) * (certScale : ℝ)) + ((certScale : ℝ) - (lamS : ℝ)) * (uHiS : ℝ) * (gLoS : ℝ) -
        ((certScale : ℝ) - (uHiS : ℝ)) * (capS : ℝ) * (certScale : ℝ) - (exUbS : ℝ) * (certScale : ℝ) * (certScale : ℝ) := by
      exact_mod_cast hmgI
    unfold q
    rw [show ((JloS : ℝ) / (certScale : ℝ) - ((uHiS : ℝ) / (certScale : ℝ)) ^ 2 - (cSqS : ℝ) / (certScale : ℝ)) +
        (1 - (lamS : ℝ) / (certScale : ℝ)) * ((uHiS : ℝ) / (certScale : ℝ)) * ((gLoS : ℝ) / (certScale : ℝ)) -
        (1 - (uHiS : ℝ) / (certScale : ℝ)) * ((capS : ℝ) / (certScale : ℝ)) - (exUbS : ℝ) / (certScale : ℝ) =
        (((JloS : ℝ) * (certScale : ℝ) * (certScale : ℝ) - (uHiS : ℝ) * (uHiS : ℝ) * (certScale : ℝ) -
          (cSqS : ℝ) * (certScale : ℝ) * (certScale : ℝ)) + ((certScale : ℝ) - (lamS : ℝ)) * (uHiS : ℝ) * (gLoS : ℝ) -
          ((certScale : ℝ) - (uHiS : ℝ)) * (capS : ℝ) * (certScale : ℝ) - (exUbS : ℝ) * (certScale : ℝ) * (certScale : ℝ)) /
        ((certScale : ℝ) ^ 3) by field_simp [hS.ne']]
    exact div_pos h1 (by positivity)
  exact ⟨hc1, hc2, hc3, hc4, by linarith only [hmg_pos, hJ_ge, hc_sq_le, hex_le]⟩

private lemma dblBand_scalar_prep
    {rN rD z0N z0D RbdN RbdD zCutN zCutD aLoS gHiS aStarS exS sqS guardS qLoS sqqS lamS icS hS_int : Int}
    (hrN_pos : 0 < rN) (hrD_pos : 0 < rD) (hr_lt1 : rN < rD)
    (hr_ltL : rN * 100000000 < 39815572 * rD)
    (hzcD_posI : 0 < zCutD) (hzc_ltL : 2 * zCutN * 100000000 < 139815572 * zCutD)
    (hgap_cutI : 100000000 * (zCutN * rD + rN * zCutD) < 39815572 * zCutD * rD)
    (hz0D_pos : 0 < z0D) (h4r_z0 : 4 * rN * z0D < z0N * rD)
    (hz0_ltL : 2 * z0N * 100000000 < 139815572 * z0D)
    (hgap_rectI : 2 * (rN * z0D + z0D * rD) * 100000000 < 139815572 * z0D * rD + 2 * z0N * rD * 100000000)
    (hd2N_pos : 0 < 10 * rD * rD - 425 * 4 * rN * rN)
    (hdmN_pos : 0 < 10 * (40 * rD) * (40 * rD) - 425 * (40 * rN + rD) * (40 * rN + rD))
    (hdBr_pos : 0 < 10 * rD * rD - 425 * rN * rN)
    (hlam_leI : 425 * rN * rN * certScale ≤ lamS * (10 * rD * rD - 425 * rN * rN))
    (hlam_le1 : lamS ≤ certScale)
    (haStar_pos : 0 < aStarS) (haStar_or : aStarS ≤ aLoS ∨ aStarS ≤ uHiS - gHiS)
    (hex_geI : gHiS * (10 * rD * rD) ≤ exS * (10 * rD * rD - 425 * rN * rN))
    (hsq_geI : (aStarS + exS) * certScale * certScale ≤ sqS * sqS * aStarS)
    (hRbdN_pos : 0 < RbdN) (hRbdD_pos : 0 < RbdD)
    (hRbd_sq : rN * sqS * RbdD ≤ RbdN * rD * certScale)
    (hRbd_sqq : rN * sqqS * RbdD ≤ RbdN * rD * certScale)
    (hRbd_z0I : (z0N * RbdD + RbdN * z0D) * 100000000 < 39815572 * z0D * RbdD)
    (hRbd_20 : 20 * RbdN < RbdD) (hr_40 : 40 * rN < rD)
    (hRbd_z0rI : rN * RbdD * z0D + RbdN * rD * z0D < z0N * rD * RbdD)
    (hgd_pos : 0 < guardS) (hgd_leI : guardS * certScale ≤ icS * certScale + hS_int * aStarS)
    (hqLo_pos : 0 < qLoS) (hqLo_leI : deltaHiCapS * certScale ≤ (aStarS - qLoS) * (2 * guardS))
    (hsqq_geI : (qLoS + exS) * certScale * certScale ≤ sqqS * sqqS * qLoS) :
    let r : ℝ := (rN : ℝ) / (rD : ℝ)
    let z0 : ℝ := (z0N : ℝ) / (z0D : ℝ)
    let R_bd : ℝ := (RbdN : ℝ) / (RbdD : ℝ)
    let z_cut : ℝ := (zCutN : ℝ) / (zCutD : ℝ)
    (r < 1 ∧ r < periodL0 - 1 ∧ z_cut < periodL0 / 2 ∧ 1 < periodL0 - z_cut - r ∧
     4 * r < z0 ∧ 2 * r < z0 ∧ z0 < periodL0 / 2 ∧ 1 < periodL0 / 2 + z0 - r) ∧
    (paramB * (2 * r) ^ 2 < 1 ∧ paramB * (r + (1 / 20 : ℝ) / 2) ^ 2 < 1 ∧
     paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ q lamS ∧ q lamS ≤ 1 ∧
     0 < q aStarS ∧ q aStarS ≤ max (q aLoS) (q uHiS - q gHiS) ∧
     q gHiS / (1 - paramB * r ^ 2) ≤ q exS ∧ 1 + q exS / q aStarS ≤ (q sqS) ^ 2) ∧
    (0 < q qLoS ∧ 0 < q guardS ∧ q guardS ≤ q icS + q hS_int * q aStarS ∧
     q qLoS ≤ q aStarS - deltaHi / (2 * q guardS) ∧ 1 + q exS / q qLoS ≤ (q sqqS) ^ 2 ∧
     0 < R_bd ∧ r * q sqS ≤ R_bd ∧ r * q sqqS ≤ R_bd ∧ z0 + R_bd < periodL0 - 1 ∧
     R_bd < 1 / 20 ∧ 2 * r < 1 / 20 ∧ r + R_bd < z0) := by
  intro r z0 R_bd z_cut
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hz0D_R : (0 : ℝ) < (z0D : ℝ) := by exact_mod_cast hz0D_pos
  have hRbdD_R : (0 : ℝ) < (RbdD : ℝ) := by exact_mod_cast hRbdD_pos
  have hzcD_pos : (0 : ℝ) < (zCutD : ℝ) := by exact_mod_cast hzcD_posI
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have hL_lo := periodL0_bracket.1
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrN_pos) hrD_R
  have hr1 : r < 1 := by dsimp only [r]; rw [div_lt_one hrD_R]; exact_mod_cast hr_lt1
  have hrL : r < periodL0 - 1 := by
    have h1 : r < 39815572 / 100000000 := by dsimp only [r]; rw [div_lt_div_iff₀ hrD_R (by norm_num)]; exact_mod_cast hr_ltL
    linarith only [h1, hL_lo]
  have hzcL : z_cut < periodL0 / 2 := by
    have h1 : z_cut < 139815572 / 200000000 := by
      dsimp only [z_cut]; rw [div_lt_div_iff₀ hzcD_pos (by norm_num)]
      have h2 : (2 : ℝ) * (zCutN : ℝ) * 100000000 < 139815572 * (zCutD : ℝ) := by exact_mod_cast hzc_ltL
      linarith only [h2]
    linarith only [h1, hL_lo]
  have hgap_cut : 1 < periodL0 - z_cut - r := by
    have h1 : z_cut + r < 39815572 / 100000000 := by
      dsimp only [z_cut, r]
      rw [show (zCutN : ℝ) / (zCutD : ℝ) + (rN : ℝ) / (rD : ℝ) =
        ((zCutN : ℝ) * (rD : ℝ) + (rN : ℝ) * (zCutD : ℝ)) / ((zCutD : ℝ) * (rD : ℝ)) by
          field_simp [hzcD_pos.ne', hrD_R.ne'], div_lt_div_iff₀ (mul_pos hzcD_pos hrD_R) (by norm_num)]
      have h2 : (100000000 : ℝ) * ((zCutN : ℝ) * (rD : ℝ) + (rN : ℝ) * (zCutD : ℝ)) <
          39815572 * (zCutD : ℝ) * (rD : ℝ) := by exact_mod_cast hgap_cutI
      linarith only [h2, show 39815572 * ((zCutD : ℝ) * (rD : ℝ)) = 39815572 * (zCutD : ℝ) * (rD : ℝ) by ring]
    linarith only [h1, hL_lo]
  have h4r_lt_z0 : 4 * r < z0 := by
    dsimp only [r, z0]; rw [← mul_div_assoc, div_lt_div_iff₀ hrD_R hz0D_R]
    have h2 : (4 : ℝ) * (rN : ℝ) * (z0D : ℝ) < (z0N : ℝ) * (rD : ℝ) := by exact_mod_cast h4r_z0
    linarith only [h2]
  have hz0_lo : 2 * r < z0 := by linarith only [h4r_lt_z0, hr_pos]
  have hz0_hi : z0 < periodL0 / 2 := by
    have h1 : z0 < 139815572 / 200000000 := by
      dsimp only [z0]; rw [div_lt_div_iff₀ hz0D_R (by norm_num)]
      have h2 : (2 : ℝ) * (z0N : ℝ) * 100000000 < 139815572 * (z0D : ℝ) := by exact_mod_cast hz0_ltL
      linarith only [h2]
    linarith only [h1, hL_lo]
  have hgap_rect : 1 < periodL0 / 2 + z0 - r := by
    have h1 : (2 : ℝ) * ((rN : ℝ) * (z0D : ℝ) + (z0D : ℝ) * (rD : ℝ)) * 100000000 <
        139815572 * (z0D : ℝ) * (rD : ℝ) + 2 * (z0N : ℝ) * (rD : ℝ) * 100000000 := by exact_mod_cast hgap_rectI
    have h2 : 1 < 139815572 / 200000000 + z0 - r := by
      dsimp only [z0, r]
      have hden : (0 : ℝ) < 200000000 * (z0D : ℝ) * (rD : ℝ) := by positivity
      have hid : (139815572 / 200000000 + (z0N : ℝ) / (z0D : ℝ) - (rN : ℝ) / (rD : ℝ) - 1) *
          (200000000 * (z0D : ℝ) * (rD : ℝ)) =
          (139815572 * (z0D : ℝ) * (rD : ℝ) + 2 * (z0N : ℝ) * (rD : ℝ) * 100000000) -
          2 * ((rN : ℝ) * (z0D : ℝ) + (z0D : ℝ) * (rD : ℝ)) * 100000000 := by
        field_simp [hz0D_R.ne', hrD_R.ne'] ; ring
      exact sub_pos.mp (pos_of_mul_pos_left (by linarith only [hid, h1]) hden.le)
    linarith only [h2, hL_lo]
  have hB_2r : paramB * (2 * r) ^ 2 < 1 := by
    dsimp only [r]; unfold paramB
    have h1 : (0 : ℝ) < 10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ) := by exact_mod_cast hd2N_pos
    rw [show (425 : ℝ) / 10 * (2 * ((rN : ℝ) / (rD : ℝ))) ^ 2 = (425 * 4 * (rN : ℝ) * (rN : ℝ)) / (10 * (rD : ℝ) * (rD : ℝ)) by
      field_simp [hrD_R.ne'] ; ring, div_lt_one (by positivity)]; linarith only [h1]
  have hB_m : paramB * (r + (1 / 20 : ℝ) / 2) ^ 2 < 1 := by
    dsimp only [r]; unfold paramB
    have h1 : (0 : ℝ) < 10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ)) := by
      exact_mod_cast hdmN_pos
    rw [show (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ) + (1 / 20 : ℝ) / 2) ^ 2 =
      (425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ))) / (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ))) by
      field_simp [hrD_R.ne'] ; ring, div_lt_one (by positivity)]; linarith only [h1]
  have hlam_r : paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ q lamS := by
    dsimp only [r]; unfold paramB q
    have h1 : 425 * (rN : ℝ) * (rN : ℝ) * (certScale : ℝ) ≤
        (lamS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)) := by exact_mod_cast hlam_leI
    have hd : (0 : ℝ) < 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ) := by exact_mod_cast hdBr_pos
    rw [show (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2 / (1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2) =
      (425 * (rN : ℝ) * (rN : ℝ)) / (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)) by
      set D := 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)
      have hD_ne : D ≠ 0 := hd.ne'
      have hB_eq : 1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2 = D / (10 * (rD : ℝ) * (rD : ℝ)) := by
        dsimp only [D]; field_simp [hrD_R.ne']
      rw [hB_eq]; field_simp [hrD_R.ne', hD_ne], div_le_div_iff₀ hd hS]; exact h1
  have hlam1 : q lamS ≤ 1 := by unfold q; rw [div_le_one hS]; exact_mod_cast hlam_le1
  have haStar_posR : 0 < q aStarS := div_pos (by exact_mod_cast haStar_pos) hS
  have haStar_le : q aStarS ≤ max (q aLoS) (q uHiS - q gHiS) := by
    rcases haStar_or with h1 | h2
    · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h1) hS.le) (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      unfold q; rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hS.le
  have hex_ge : q gHiS / (1 - paramB * r ^ 2) ≤ q exS := by
    have hd : (0 : ℝ) < 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ) := by exact_mod_cast hdBr_pos
    have h1 : (gHiS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ)) ≤ (exS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)) := by
      exact_mod_cast hex_geI
    dsimp only [r]; unfold q paramB
    rw [show (gHiS : ℝ) / (certScale : ℝ) / (1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2) =
      ((gHiS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ))) / ((certScale : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ))) by
      set D := 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)
      have hD_ne : D ≠ 0 := hd.ne'
      have hB_eq : 1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2 = D / (10 * (rD : ℝ) * (rD : ℝ)) := by
        dsimp only [D]; field_simp [hrD_R.ne']
      rw [hB_eq]; field_simp [hS.ne', hrD_R.ne', hD_ne], div_le_div_iff₀ (mul_pos hS hd) hS]
    nlinarith only [hS, h1]
  have hsq_ge : 1 + q exS / q aStarS ≤ (q sqS) ^ 2 := by
    have h1 : ((aStarS : ℝ) + (exS : ℝ)) * (certScale : ℝ) * (certScale : ℝ) ≤ (sqS : ℝ) * (sqS : ℝ) * (aStarS : ℝ) := by
      exact_mod_cast hsq_geI
    have haP : (0 : ℝ) < (aStarS : ℝ) := by exact_mod_cast haStar_pos
    unfold q; rw [div_div_div_cancel_right₀ hS.ne', div_pow, show 1 + (exS : ℝ) / (aStarS : ℝ) = ((aStarS : ℝ) + (exS : ℝ)) / (aStarS : ℝ) by
      field_simp [haP.ne'], div_le_div_iff₀ haP (sq_pos_of_pos hS)]
    nlinarith only [h1]
  have hqLo_posR : 0 < q qLoS := div_pos (by exact_mod_cast hqLo_pos) hS
  have hgd_posR : 0 < q guardS := div_pos (by exact_mod_cast hgd_pos) hS
  have hgd_le2 : q guardS ≤ q icS + q hS_int * q aStarS := by
    have h1 : (guardS : ℝ) * (certScale : ℝ) ≤ (icS : ℝ) * (certScale : ℝ) + (hS_int : ℝ) * (aStarS : ℝ) := by
      exact_mod_cast hgd_leI
    unfold q
    have hrew : (icS : ℝ) / (certScale : ℝ) + (hS_int : ℝ) / (certScale : ℝ) * ((aStarS : ℝ) / (certScale : ℝ)) =
        ((icS : ℝ) * (certScale : ℝ) + (hS_int : ℝ) * (aStarS : ℝ)) / ((certScale : ℝ) * (certScale : ℝ)) := by
      field_simp [hS.ne']
    rw [hrew, div_le_div_iff₀ hS (mul_pos hS hS)]; nlinarith only [hS, h1]
  have hqLo_le : q qLoS ≤ q aStarS - deltaHi / (2 * q guardS) := by
    have h1 : (deltaHiCapS : ℝ) * (certScale : ℝ) ≤ ((aStarS : ℝ) - (qLoS : ℝ)) * (2 * (guardS : ℝ)) := by exact_mod_cast hqLo_leI
    have h2 : q deltaHiCapS / (2 * q guardS) ≤ q aStarS - q qLoS := by
      have h2g : 0 < 2 * ((guardS : ℝ) / (certScale : ℝ)) := mul_pos two_pos hgd_posR
      unfold q; rw [div_le_iff₀ h2g]
      have hrew : ((aStarS : ℝ) / (certScale : ℝ) - (qLoS : ℝ) / (certScale : ℝ)) * (2 * ((guardS : ℝ) / (certScale : ℝ))) =
          (((aStarS : ℝ) - (qLoS : ℝ)) * (2 * (guardS : ℝ))) / ((certScale : ℝ) * (certScale : ℝ)) := by field_simp [hS.ne']
      rw [hrew, div_le_div_iff₀ hS (mul_pos hS hS)]; nlinarith only [hS, h1]
    have h3 : deltaHi / (2 * q guardS) ≤ q deltaHiCapS / (2 * q guardS) :=
      div_le_div_of_nonneg_right deltaHi_hi (mul_pos two_pos hgd_posR).le
    linarith only [h2, h3]
  have hsqq_ge : 1 + q exS / q qLoS ≤ (q sqqS) ^ 2 := by
    have h1 : ((qLoS : ℝ) + (exS : ℝ)) * (certScale : ℝ) * (certScale : ℝ) ≤ (sqqS : ℝ) * (sqqS : ℝ) * (qLoS : ℝ) := by
      exact_mod_cast hsqq_geI
    have hqP : (0 : ℝ) < (qLoS : ℝ) := by exact_mod_cast hqLo_pos
    unfold q; rw [div_div_div_cancel_right₀ hS.ne', div_pow, show 1 + (exS : ℝ) / (qLoS : ℝ) = ((qLoS : ℝ) + (exS : ℝ)) / (qLoS : ℝ) by
      field_simp [hqP.ne'], div_le_div_iff₀ hqP (sq_pos_of_pos hS)]
    nlinarith only [h1]
  have hRbd_posR : 0 < R_bd := div_pos (by exact_mod_cast hRbdN_pos) hRbdD_R
  have hRbd_ge : r * q sqS ≤ R_bd := by
    dsimp only [r, R_bd]; unfold q; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hrD_R hS) hRbdD_R]
    have h1 : (rN : ℝ) * (sqS : ℝ) * (RbdD : ℝ) ≤ (RbdN : ℝ) * (rD : ℝ) * (certScale : ℝ) := by exact_mod_cast hRbd_sq
    rw [← mul_assoc]; exact h1
  have hRbd_geq : r * q sqqS ≤ R_bd := by
    dsimp only [r, R_bd]; unfold q; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hrD_R hS) hRbdD_R]
    have h1 : (rN : ℝ) * (sqqS : ℝ) * (RbdD : ℝ) ≤ (RbdN : ℝ) * (rD : ℝ) * (certScale : ℝ) := by exact_mod_cast hRbd_sqq
    rw [← mul_assoc]; exact h1
  have hRbd_z0 : z0 + R_bd < periodL0 - 1 := by
    have h1 : z0 + R_bd < 39815572 / 100000000 := by
      dsimp only [z0, R_bd]
      rw [show (z0N : ℝ) / (z0D : ℝ) + (RbdN : ℝ) / (RbdD : ℝ) =
        ((z0N : ℝ) * (RbdD : ℝ) + (RbdN : ℝ) * (z0D : ℝ)) / ((z0D : ℝ) * (RbdD : ℝ)) by
          field_simp [hz0D_R.ne', hRbdD_R.ne'], div_lt_div_iff₀ (mul_pos hz0D_R hRbdD_R) (by norm_num)]
      have h2 : ((z0N : ℝ) * (RbdD : ℝ) + (RbdN : ℝ) * (z0D : ℝ)) * 100000000 < 39815572 * (z0D : ℝ) * (RbdD : ℝ) := by
        exact_mod_cast hRbd_z0I
      rw [← mul_assoc]; exact h2
    linarith only [h1, hL_lo]
  have hRbd_smid : R_bd < 1 / 20 := by
    dsimp only [R_bd]; rw [div_lt_div_iff₀ hRbdD_R (by norm_num)]
    have h1 : 20 * (RbdN : ℝ) < (RbdD : ℝ) := by exact_mod_cast hRbd_20
    linarith only [h1]
  have hr_smid2 : 2 * r < 1 / 20 := by
    dsimp only [r]; rw [mul_div_assoc', div_lt_div_iff₀ hrD_R (by norm_num)]
    have h1 : 40 * (rN : ℝ) < (rD : ℝ) := by exact_mod_cast hr_40
    linarith only [h1]
  have hRbd_z0r : r + R_bd < z0 := by
    dsimp only [r, R_bd, z0]
    rw [show (rN : ℝ) / (rD : ℝ) + (RbdN : ℝ) / (RbdD : ℝ) =
      ((rN : ℝ) * (RbdD : ℝ) + (RbdN : ℝ) * (rD : ℝ)) / ((rD : ℝ) * (RbdD : ℝ)) by
        field_simp [hrD_R.ne', hRbdD_R.ne'], div_lt_div_iff₀ (mul_pos hrD_R hRbdD_R) hz0D_R]
    have h1 : (rN : ℝ) * (RbdD : ℝ) * (z0D : ℝ) + (RbdN : ℝ) * (rD : ℝ) * (z0D : ℝ) < (z0N : ℝ) * (rD : ℝ) * (RbdD : ℝ) := by
      exact_mod_cast hRbd_z0rI
    linarith only [h1,
      show ((rN : ℝ) * (RbdD : ℝ) + (RbdN : ℝ) * (rD : ℝ)) * (z0D : ℝ) =
        (rN : ℝ) * (RbdD : ℝ) * (z0D : ℝ) + (RbdN : ℝ) * (rD : ℝ) * (z0D : ℝ) by ring,
      show (z0N : ℝ) * ((rD : ℝ) * (RbdD : ℝ)) = (z0N : ℝ) * (rD : ℝ) * (RbdD : ℝ) by ring]
  exact ⟨⟨hr1, hrL, hzcL, hgap_cut, h4r_lt_z0, hz0_lo, hz0_hi, hgap_rect⟩,
    ⟨hB_2r, hB_m, hlam_r, hlam1, haStar_posR, haStar_le, hex_ge, hsq_ge⟩,
    ⟨hqLo_posR, hgd_posR, hgd_le2, hqLo_le, hsqq_ge, hRbd_posR, hRbd_ge, hRbd_geq, hRbd_z0, hRbd_smid, hr_smid2, hRbd_z0r⟩⟩

private lemma dblBand_contradiction_of_ok (P : DoubledDensity) (bnd : DblBandEntry)
    (hok : checkDblBand bnd = true)
    (hmax : ∀ u, T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) u ≤
                 T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
    (hcenter : ∫ v in Set.Icc (-((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)))
                               ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)), P.F1 v * v = 0)
    (hq1_le_q0 : ∫ v in Set.Icc (-((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)))
                                 ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)),
                   P.F2 (v + periodL0) * tauR ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) v ≤
                 ∫ v in Set.Icc (-((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)))
                                 ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)),
                   P.F2 v * tauR ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) v)
    (ha_lo : q bnd.2.1.1 ≤ T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
    (hg_lo : q bnd.2.1.2.1 ≤
      max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
          (q uHiS - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
                 (q uHiS - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0) ≤
      q bnd.2.1.2.2.1) :
    False := by
  unfold checkDblBand at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  set dualIdx := bnd.1.1
  set rN := bnd.1.2.1; set rD := bnd.1.2.2.1
  set z0N := bnd.1.2.2.2.1; set z0D := bnd.1.2.2.2.2.1
  set RbdN := bnd.1.2.2.2.2.2.1; set RbdD := bnd.1.2.2.2.2.2.2.1
  set RtestN := bnd.1.2.2.2.2.2.2.2.1; set RtestD := bnd.1.2.2.2.2.2.2.2.2
  set aLoS := bnd.2.1.1; set gLoS := bnd.2.1.2.1; set gHiS := bnd.2.1.2.2.1
  set aStarS := bnd.2.1.2.2.2.1; set exS := bnd.2.1.2.2.2.2.1; set sqS := bnd.2.1.2.2.2.2.2.1
  set guardS := bnd.2.1.2.2.2.2.2.2.1; set qLoS := bnd.2.1.2.2.2.2.2.2.2.1
  set sqqS := bnd.2.1.2.2.2.2.2.2.2.2.1; set capS := bnd.2.1.2.2.2.2.2.2.2.2.2.1
  set lamS := bnd.2.1.2.2.2.2.2.2.2.2.2.2
  set tidB := bnd.2.2.1.1; set bS := bnd.2.2.1.2.1
  set tidRt := bnd.2.2.1.2.2.1; set phiRtS := bnd.2.2.1.2.2.2.1; set cCurvS := bnd.2.2.1.2.2.2.2.1
  set tidVar := bnd.2.2.1.2.2.2.2.2.1; set phiVarS := bnd.2.2.1.2.2.2.2.2.2.1
  set tid05 := bnd.2.2.1.2.2.2.2.2.2.2.1; set phi05S := bnd.2.2.1.2.2.2.2.2.2.2.2.1
  set tid14 := bnd.2.2.1.2.2.2.2.2.2.2.2.2.1; set phi14S := bnd.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  set tidIn := bnd.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1; set phiInS := bnd.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  set tidLift := bnd.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1; set phiLiftS := bnd.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  set etaS := bnd.2.2.2.1; set ptmS := bnd.2.2.2.2.1; set s0S := bnd.2.2.2.2.2.1
  set KvLoS := bnd.2.2.2.2.2.2.2.2.1; set wLoS := bnd.2.2.2.2.2.2.2.2.2.1; set wHiS := bnd.2.2.2.2.2.2.2.2.2.2.1
  set FubS := bnd.2.2.2.2.2.2.2.2.2.2.2.1; set cSqS := bnd.2.2.2.2.2.2.2.2.2.2.2.2.1
  set JloS := bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1; set exUbS := bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdual_lt,
    hr_eqI⟩, hrN_pos⟩, hrD_pos⟩, hr_lt1⟩, hr_ltL⟩, hzc_ltL⟩, hgap_cutI⟩, hz0D_pos⟩, h4r_z0⟩,
    hz0_ltL⟩, hgap_rectI⟩, hd2N_pos⟩, hdmN_pos⟩, hdBr_pos⟩, hlam_leI⟩, hlam_le1⟩, haStar_pos⟩,
    haStar_or⟩, hl1_1I⟩, hl1_2I⟩, hex_geI⟩, hsq_nn⟩, hsq_geI⟩, hRbdN_pos⟩, hRbdD_pos⟩, hRbd_sq⟩,
    hRbd_sqq⟩, hRbd_z0I⟩, hRbd_20⟩, hr_40⟩, hRbd_z0rI⟩, hgd_pos⟩, hgd_leI⟩, hqLo_pos⟩, hqLo_leI⟩, hsqq_nn⟩,
    hsqq_geI⟩, htr_B⟩, hb_le1⟩, hwr_pi⟩, hRtN_pos⟩, hRtD_pos⟩, htr_Rt⟩, hwRt_pi⟩, hcCurv_pos⟩,
    hcCurv_leI⟩, hcCurv_ubI⟩, hzVar_pos⟩, htr_Var⟩, htr_05⟩, htr_14⟩, htr_In⟩, htr_Lift⟩,
    hdiam_okI⟩, hd05I⟩, hd14I⟩, hcap_nn⟩, hcap_lt⟩, hcapInI⟩, hcapLiftI⟩, heta_pos⟩, heta_lt⟩,
    hptm_nn⟩, hptm_leI⟩, hs0_nn⟩, hs0_leB⟩, hFub_nn⟩, hden_posI⟩, hKvLo_pos⟩, hKvLo_leI⟩,
    hwLo_leI⟩, hwHi_leI⟩, hptm_bigI⟩, hw_okI⟩, hF_loI⟩, hF_hiI⟩, hcSq_leI⟩, hJlo_leI⟩, hexUb_leI⟩, hmgI⟩ := hok
  set r : ℝ := (rN : ℝ) / (rD : ℝ)
  set z0 : ℝ := (z0N : ℝ) / (z0D : ℝ)
  set R_bd : ℝ := (RbdN : ℝ) / (RbdD : ℝ)
  set R_test : ℝ := (RtestN : ℝ) / (RtestD : ℝ)
  have hds := dual_sound dualIdx hdual_lt
  set d := dualTable.getD dualIdx dummyDual
  set z_cut : ℝ := (d.2.2.2.2.2.2.1 : ℝ) / (d.2.2.2.2.2.2.2.1 : ℝ)
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hz0D_R : (0 : ℝ) < (z0D : ℝ) := by exact_mod_cast hz0D_pos
  have hRbdD_R : (0 : ℝ) < (RbdD : ℝ) := by exact_mod_cast hRbdD_pos
  have hRtN_R : (0 : ℝ) < (RtestN : ℝ) := by exact_mod_cast hRtN_pos
  have hRtD_R : (0 : ℝ) < (RtestD : ℝ) := by exact_mod_cast hRtD_pos
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have hK : (0 : ℝ) < (kerScale : ℝ) := kerScale_pos
  have hL_lo := periodL0_bracket.1
  have hpi_lo : (314159265 : ℝ) / 100000000 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith only [this]
  have hdd := dual_den_pos_of_ok (dualTable.getD dualIdx dummyDual) (dualTable_all_ok dualIdx hdual_lt)
  have hdr_pos : (0 : ℝ) < (d.2.2.2.2.2.1 : ℝ) := by exact_mod_cast hdd.1
  have hzcD_pos : (0 : ℝ) < (d.2.2.2.2.2.2.2.1 : ℝ) := by exact_mod_cast hdd.2
  have hr_eq_dual : (d.2.2.2.2.1 : ℝ) / (d.2.2.2.2.2.1 : ℝ) = r := by
    dsimp only [r]; rw [div_eq_div_iff hdr_pos.ne' hrD_R.ne']; exact_mod_cast hr_eqI
  dsimp only at hds
  dsimp only [d] at hr_eq_dual
  rw [hr_eq_dual] at hds
  obtain ⟨hw_len, hh_nn, hr_pos, hrz_cut, hic_bd, hD_core, hD_mid, hD_out⟩ := hds
  have htrB := checkTrigLookup_sound_0 htr_B
  have htrRt := checkTrigLookup_sound_0 htr_Rt
  have htrVar := checkTrigLookup_sound_0 htr_Var
  have htr05 := checkTrigLookup_sound_0 htr_05
  have htr14 := checkTrigLookup_sound_0 htr_14
  have htrIn := checkTrigLookup_sound_0 htr_In
  have htrLift := checkTrigLookup_sound_0 htr_Lift
  have htrVar_arg : ((z0N * rD * RtestD - 2 * rN * z0D * RtestD - RtestN * z0D * rD : Int) : ℝ) /
      ((z0D * rD * RtestD : Int) : ℝ) = z0 - 2 * r - R_test := by
    dsimp only [z0, r, R_test]; push_cast; field_simp [hz0D_R.ne', hrD_R.ne', hRtD_R.ne']
  have htr05_arg : ((RbdD - 20 * RbdN : Int) : ℝ) / ((20 * RbdD : Int) : ℝ) = 1 / 20 - R_bd := by
    dsimp only [R_bd]; push_cast; field_simp [hRbdD_R.ne']
  have htr14_arg : ((7 * RbdD - 50 * RbdN : Int) : ℝ) / ((50 * RbdD : Int) : ℝ) = 7 / 50 - R_bd := by
    dsimp only [R_bd]; push_cast; field_simp [hRbdD_R.ne']
  have htrIn_arg : ((9 * RbdD - 40 * RbdN : Int) : ℝ) / ((40 * RbdD : Int) : ℝ) = 9 / 40 - R_bd := by
    dsimp only [R_bd]; push_cast; field_simp [hRbdD_R.ne']
  have htrLift_arg : ((z0N * rD * RbdD - rN * z0D * RbdD - RbdN * z0D * rD : Int) : ℝ) /
      ((z0D * rD * RbdD : Int) : ℝ) = z0 - r - R_bd := by
    dsimp only [z0, r, R_bd]; push_cast; field_simp [hz0D_R.ne', hrD_R.ne', hRbdD_R.ne']
  rw [htrVar_arg] at htrVar; rw [htr05_arg] at htr05; rw [htr14_arg] at htr14
  rw [htrIn_arg] at htrIn; rw [htrLift_arg] at htrLift
  have hprep := dblBand_scalar_prep hrN_pos hrD_pos hr_lt1 hr_ltL hdd.2 hzc_ltL hgap_cutI
    hz0D_pos h4r_z0 hz0_ltL hgap_rectI hd2N_pos hdmN_pos hdBr_pos hlam_leI hlam_le1
    haStar_pos haStar_or hex_geI hsq_geI hRbdN_pos hRbdD_pos hRbd_sq hRbd_sqq hRbd_z0I
    hRbd_20 hr_40 hRbd_z0rI hgd_pos hgd_leI hqLo_pos hqLo_leI hsqq_geI
  obtain ⟨⟨hr1, hrL, hzcL, hgap_cut, h4r_lt_z0, hz0_lo, hz0_hi, hgap_rect⟩,
    ⟨hB_2r, hB_m, hlam_r, hlam1, haStar_posR, haStar_le, hex_ge, hsq_ge⟩,
    ⟨hqLo_posR, hgd_posR, hgd_le2, hqLo_le, hsqq_ge, hRbd_posR, hRbd_ge, hRbd_geq, hRbd_z0, hRbd_smid, hr_smid2, hRbd_z0r⟩⟩ := hprep
  have hl1_1 : (3 / 2 : ℝ) * q UCapS / (1 - paramB * (2 * r) ^ 2) - q aStarS ≤ q aStarS * (1 - paramB * (2 * r) ^ 2) :=
    cert_hl1_1 hrD_pos hd2N_pos hl1_1I
  have hl1_2 : q UCapS / (1 - paramB * (r + (1 / 20 : ℝ) / 2) ^ 2) - q aStarS ≤ q aStarS * (1 - paramB * (1 / 20 : ℝ) ^ 2) :=
    cert_hl1_2 hrD_pos hdmN_pos hl1_2I
  have hgd_le : q guardS ≤ (d.1.map qK).getD 0 0 -
      ∑ j ∈ Finset.Icc 1 36, |(d.1.map qK).getD j 0| * ((capInt j : ℝ) / (capScale : ℝ)) + q d.2.2.2.1 * q aStarS :=
    hgd_le2.trans (add_le_add hic_bd le_rfl)
  have hsm_helper : ∀ (sqI phiI aI numI denI : Int),
      0 < phiI → 0 < aI → 0 < denI →
      denI * certScale * (2 * sqI * (41075343 * rN) * phiI + deltaHiCapS * certScale * (75000000 * rD)) ≤
        2 * aI * numI * (75000000 * rD) * phiI →
      (q sqI * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiI) / q aI ≤ (numI : ℝ) / ((denI : ℝ) * (certScale : ℝ)) := by
    intro sqI phiI aI numI denI hphiP haP hdenP hI
    have h1 := cert_sm_half hrD_pos haP 1 phiI numI denI hphiP hdenP (by simpa only [mul_one] using hI)
    simpa only [Int.cast_one, one_mul] using h1
  have hphi05P : 0 < phi05S := by
    have : (0 : ℝ) < q phi05S := htr05.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hphi14P : 0 < phi14S := by
    have : (0 : ℝ) < q phi14S := htr14.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hphiInP : 0 < phiInS := by
    have : (0 : ℝ) < q phiInS := htrIn.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hphiLiftP : 0 < phiLiftS := by
    have : (0 : ℝ) < q phiLiftS := htrLift.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hd05_ok : (q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phi05S) / q aStarS ≤ q aStarS * (44 / 100 : ℝ) := by
    have h1 := hsm_helper sqS phi05S aStarS (44 * aStarS) 100 hphi05P haStar_pos (by decide) (by convert hd05I using 1; ring)
    exact le_trans h1 (le_of_eq (by unfold q; push_cast; field_simp [hS.ne']))
  have hd14_ok : (q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phi14S) / q aStarS ≤ max (q aStarS * (95 / 1000 : ℝ)) (q capS) := by
    have h1 := hsm_helper sqS phi14S aStarS (max (95 * aStarS) (1000 * capS)) 1000 hphi14P haStar_pos (by decide) hd14I
    refine le_trans h1 ?_
    rcases le_total (95 * aStarS) (1000 * capS) with hm | hm
    · rw [max_eq_right hm]; exact le_trans (le_of_eq (by unfold q; push_cast; field_simp [hS.ne'])) (le_max_right _ _)
    · rw [max_eq_left hm]; exact le_trans (le_of_eq (by unfold q; push_cast; field_simp [hS.ne'])) (le_max_left _ _)
  have hcap_in : (q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiInS) / q aStarS ≤ q capS := by
    have h1 := hsm_helper sqS phiInS aStarS capS 1 hphiInP haStar_pos (by decide) (by convert hcapInI using 1; ring)
    exact le_trans h1 (le_of_eq (by unfold q; simp only [Int.cast_one, one_mul]))
  have hcap_lift : (q sqqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiLiftS) / q qLoS ≤ q capS := by
    have h1 := hsm_helper sqqS phiLiftS qLoS capS 1 hphiLiftP hqLo_pos (by decide) (by convert hcapLiftI using 1; ring)
    exact le_trans h1 (le_of_eq (by unfold q; simp only [Int.cast_one, one_mul]))
  have hRt_posR : 0 < R_test := div_pos (by exact_mod_cast hRtN_pos) hRtD_R
  have hR_pi : freqX0 * R_test ≤ Real.pi / 2 := by
    have h1 : freqX0 * R_test ≤ 314159265 / (2 * 100000000) := by
      dsimp only [R_test]; unfold freqX0; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (44939095 : ℝ) * (RtestN : ℝ) * 2 * 100000000 ≤ 314159265 * 10000000 * (RtestD : ℝ) := by exact_mod_cast hwRt_pi
      linarith only [h2,
        show (44939095 : ℝ) * (RtestN : ℝ) * (2 * 100000000) = (44939095 : ℝ) * (RtestN : ℝ) * 2 * 100000000 by ring,
        show (314159265 : ℝ) * (10000000 * (RtestD : ℝ)) = 314159265 * 10000000 * (RtestD : ℝ) by ring]
    linarith only [h1, hpi_lo]
  have hr_pi : freqX0 * r ≤ Real.pi / 2 := by
    have h1 : freqX0 * r ≤ 314159265 / (2 * 100000000) := by
      dsimp only [r]; unfold freqX0; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (44939095 : ℝ) * (rN : ℝ) * 2 * 100000000 ≤ 314159265 * 10000000 * (rD : ℝ) := by exact_mod_cast hwr_pi
      linarith only [h2,
        show (44939095 : ℝ) * (rN : ℝ) * (2 * 100000000) = (44939095 : ℝ) * (rN : ℝ) * 2 * 100000000 by ring,
        show (314159265 : ℝ) * (10000000 * (rD : ℝ)) = 314159265 * 10000000 * (rD : ℝ) by ring]
    linarith only [h1, hpi_lo]
  have hc_le : q cCurvS ≤ (1 - Real.cos (freqX0 * R_test)) / R_test ^ 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right htrRt.2 (sq_nonneg _))
    dsimp only [R_test]; unfold q
    have hRtN_posR : (0 : ℝ) < (RtestN : ℝ) := by exact_mod_cast hRtN_pos
    rw [show ((phiRtS : ℝ) / (certScale : ℝ)) / (((RtestN : ℝ) / (RtestD : ℝ)) ^ 2) =
        ((phiRtS : ℝ) * (RtestD : ℝ) * (RtestD : ℝ)) / ((certScale : ℝ) * (RtestN : ℝ) * (RtestN : ℝ)) by
      field_simp [hS.ne', hRtD_R.ne'], div_le_div_iff₀ hS (by positivity)]
    have h1 : (cCurvS : ℝ) * (RtestN : ℝ) * (RtestN : ℝ) ≤ (phiRtS : ℝ) * (RtestD : ℝ) * (RtestD : ℝ) := by exact_mod_cast hcCurv_leI
    have hm := mul_le_mul_of_nonneg_right h1 hS.le
    have hL : (cCurvS : ℝ) * ((certScale : ℝ) * (RtestN : ℝ) * (RtestN : ℝ)) =
        ((cCurvS : ℝ) * (RtestN : ℝ) * (RtestN : ℝ)) * (certScale : ℝ) := by ring
    linarith only [hm, hL]
  have hc_ub : q cCurvS ≤ freqX0 ^ 2 / 2 := by
    unfold q freqX0; rw [div_pow, div_div, div_le_div_iff₀ hS (by norm_num)]
    have h1 : 2 * (cCurvS : ℝ) * (10000000 * 10000000) ≤ 44939095 * 44939095 * (certScale : ℝ) := by exact_mod_cast hcCurv_ubI
    linarith only [h1,
      show (cCurvS : ℝ) * ((10000000 : ℝ) ^ 2 * 2) = 2 * (cCurvS : ℝ) * (10000000 * 10000000) by ring,
      show (44939095 : ℝ) ^ 2 * (certScale : ℝ) = 44939095 * 44939095 * (certScale : ℝ) by ring]
  have hzmin_pos : 0 < z0 - 2 * r - R_test := by
    rw [← htrVar_arg]; exact div_pos (by exact_mod_cast hzVar_pos) (by positivity)
  have hdiam_ok : periodL0 / 2 - z0 + 4 * r ≤ periodL0 - R_test := by
    have h1 : 2 * ((RtestN : ℝ) * (rD : ℝ) * (z0D : ℝ) + 4 * (rN : ℝ) * (RtestD : ℝ) * (z0D : ℝ)) * 100000000 ≤
        (139815572 * (z0D : ℝ) + 2 * (z0N : ℝ) * 100000000) * (RtestD : ℝ) * (rD : ℝ) := by exact_mod_cast hdiam_okI
    have h2 : R_test + 4 * r ≤ 139815572 / 200000000 + z0 := by
      dsimp only [R_test, r, z0]
      have hden : (0 : ℝ) < 200000000 * (RtestD : ℝ) * (rD : ℝ) * (z0D : ℝ) := by positivity
      have hid : (139815572 / 200000000 + (z0N : ℝ) / (z0D : ℝ) - ((RtestN : ℝ) / (RtestD : ℝ) + 4 * ((rN : ℝ) / (rD : ℝ)))) *
          (200000000 * (RtestD : ℝ) * (rD : ℝ) * (z0D : ℝ)) =
          (139815572 * (z0D : ℝ) + 2 * (z0N : ℝ) * 100000000) * (RtestD : ℝ) * (rD : ℝ) -
          2 * ((RtestN : ℝ) * (rD : ℝ) * (z0D : ℝ) + 4 * (rN : ℝ) * (RtestD : ℝ) * (z0D : ℝ)) * 100000000 := by
        field_simp [hRtD_R.ne', hrD_R.ne', hz0D_R.ne'] ; ring
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith only [hid, h1]) hden)
    linarith only [h2, hL_lo]
  have hdiam_pi : freqX0 * (periodL0 / 2 - z0 + 4 * r) < Real.pi := by
    have hx0L : freqX0 * periodL0 = 2 * Real.pi := by unfold periodL0; field_simp [freqX0_pos.ne']
    nlinarith only [hx0L, freqX0_pos, h4r_lt_z0]
  have hptm_le : q ptmS ≤ R_test * (2 * targetM) / q qLoS := by
    dsimp only [R_test]; unfold q targetM
    have hqP : (0 : ℝ) < (qLoS : ℝ) := by exact_mod_cast hqLo_pos
    rw [show (RtestN : ℝ) / (RtestD : ℝ) * (2 * ((41075343 : ℝ) / 100000000)) / ((qLoS : ℝ) / (certScale : ℝ)) =
      ((RtestN : ℝ) * (2 * 41075343) * (certScale : ℝ)) / ((qLoS : ℝ) * (RtestD : ℝ) * 100000000) by
      field_simp [hRtD_R.ne', hqP.ne', hS.ne'], div_le_div_iff₀ hS (by positivity)]
    have h1 : (ptmS : ℝ) * (qLoS : ℝ) * (RtestD : ℝ) * 100000000 ≤ (RtestN : ℝ) * (2 * 41075343) * (certScale : ℝ) * (certScale : ℝ) := by
      exact_mod_cast hptm_leI
    have hL : (ptmS : ℝ) * ((qLoS : ℝ) * (RtestD : ℝ) * 100000000) = (ptmS : ℝ) * (qLoS : ℝ) * (RtestD : ℝ) * 100000000 := by ring
    linarith only [h1, hL]
  have hden_pos : 0 < 1 / q bS - kerP.getD 1 0 ^ 2 := by
    rw [kerP_getD_eq]; unfold q qK
    have hbP : (0 : ℝ) < (bS : ℝ) := by
      have : (0 : ℝ) < q bS := htrB.1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
    have h1 : (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) <
        (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) := by exact_mod_cast hden_posI
    rw [show 1 / ((bS : ℝ) / (certScale : ℝ)) - ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ)) ^ 2 =
      ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) - (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)) /
      ((bS : ℝ) * (kerScale : ℝ) * (kerScale : ℝ)) by field_simp [hbP.ne', kerScale_pos.ne', hS.ne']]
    exact div_pos (by linarith only [h1]) (by positivity)
  have hcert := dblBand_hcert hrD_pos hqLo_pos hcCurv_pos heta_pos hFub_nn hKvLo_pos
    htrB.1 htrVar.1 hden_posI hKvLo_leI hwLo_leI hwHi_leI hptm_bigI hw_okI hF_loI hF_hiI
    hcSq_leI hJlo_leI hexUb_leI hmgI
  exact band_contradiction_dbl P (p := kerP) (w := d.1.map qK)
    (r := r) (z0 := z0) (z_cut := z_cut) (h := q d.2.2.2.1)
    (a_lo := q aLoS) (g_lo := q gLoS) (g_hi := q gHiS) (u_hi := q uHiS) (U := q UCapS)
    (b := q bS) (a_star := q aStarS) (excess := q exS) (sq_scale := q sqS) (R_bd := R_bd)
    (guard := q guardS) (q_lo := q qLoS) (sq_scale_q := q sqqS) (cap := q capS) (lam_c := q lamS)
    (R_test := R_test) (c_curv := q cCurvS) (phi_05 := q phi05S) (phi_14 := q phi14S)
    (phi_in := q phiInS) (phi_lift := q phiLiftS) (phi_var := q phiVarS)
    (eta_v := q etaS) (p_tilde_max := q ptmS) (s0 := q s0S) (F_ub := q FubS)
    hmax hcenter hq1_le_q0 ha_lo hg_lo hg_hi
    kerP_len kerP_c_nn kerP_nn kerP_le1 kerP_quad kerP_s1 kerP_s2 kerP_u_hi kerP_U
    hw_len hh_nn hgd_posR hgd_le hD_core hD_mid hD_out
    hr_pos hr1 hrL hrz_cut hzcL hgap_cut hz0_lo hz0_hi hgap_rect (by dsimp only [z0]; linarith only [hz0_hi])
    hB_2r hB_m hlam_r hlam1 haStar_posR haStar_le hl1_1 hl1_2 hex_ge
    (div_nonneg (by exact_mod_cast hsq_nn) hS.le) hsq_ge hRbd_posR hRbd_ge hRbd_z0 hRbd_smid hr_smid2 hRbd_z0r
    hqLo_posR hqLo_le (div_nonneg (by exact_mod_cast hsqq_nn) hS.le) hsqq_ge hRbd_geq
    htr05.1 htr05.2 htr14.1 htr14.2 htrIn.1 htrIn.2 htrLift.1 htrLift.2
    hd05_ok hd14_ok (div_nonneg (by exact_mod_cast hcap_nn) hS.le)
    (div_lt_div_of_pos_right (by exact_mod_cast hcap_lt) hS) hcap_in hcap_lift
    hRt_posR hR_pi (div_pos (by exact_mod_cast hcCurv_pos) hS) hc_le hc_ub
    htrVar.1 hzmin_pos htrVar.2 hdiam_ok hdiam_pi
    (div_pos (by exact_mod_cast heta_pos) hS) (by unfold q; rw [div_lt_one hS]; exact_mod_cast heta_lt)
    (div_nonneg (by exact_mod_cast hptm_nn) hS.le) hptm_le
    htrB.1 htrB.2 (by unfold q; rw [div_le_one hS]; exact_mod_cast hb_le1) hr_pi
    (div_nonneg (by exact_mod_cast hs0_nn) hS.le) (div_le_div_of_nonneg_right (by exact_mod_cast hs0_leB) hS.le)
    (div_nonneg (by exact_mod_cast hFub_nn) hS.le) hden_pos hcert

theorem dblBand_contradiction (P : DoubledDensity) (idx : Nat) (hidx : idx < dblBandTable.length)
    (hmax : ∀ u, T1 P ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) u ≤
                 T1 P ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) 0)
    (hcenter : ∫ v in Set.Icc (-((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)))
                               ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)), P.F1 v * v = 0)
    (hq1_le_q0 : ∫ v in Set.Icc (-((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)))
                                 ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)),
                   P.F2 (v + periodL0) * tauR ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) v ≤
                 ∫ v in Set.Icc (-((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)))
                                 ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)),
                   P.F2 v * tauR ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) v)
    (ha_lo : q dblBandTable[idx].2.1.1 ≤ T1 P ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) 0)
    (hg_lo : q dblBandTable[idx].2.1.2.1 ≤
      max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) 0)
          (q uHiS - T1 P ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) 0)
                 (q uHiS - T1 P ((dblBandTable[idx].1.2.1 : ℝ) / (dblBandTable[idx].1.2.2.1 : ℝ)) 0) ≤
      q dblBandTable[idx].2.1.2.2.1) :
    False :=
  dblBand_contradiction_of_ok P dblBandTable[idx]
    (List.all_eq_true.mp dblBandTable_cert dblBandTable[idx] (List.getElem_mem hidx))
    hmax hcenter hq1_le_q0 ha_lo hg_lo hg_hi

private abbrev CoarseBandEntry :=
  (Nat × Int × Int × Int × Int × Int × Int) ×
  (Int × Int × Int × Int × Int × Int × Int × Int) ×
  (Nat × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int × Nat × Int × Int × Int)

private lemma coarseBand_hmid_s1 (P : DoubledDensity)
    {isOrd tidMid : Nat} {rN rD RbdN RbdD aLoS gHiS aStarS exS sqS capS phiMidS : Int}
    (hrD_pos : 0 < rD) (hRbdD_pos : 0 < RbdD) (haStar_pos : 0 < aStarS)
    (hsq_nn : 0 ≤ sqS) (hcap_nn : 0 ≤ capS) (hcap_lt : capS < aStarS)
    (hr_pos : 0 < (rN : ℝ) / (rD : ℝ)) (hrL2 : (rN : ℝ) / (rD : ℝ) < periodL0 / 2)
    (hBr : paramB * ((rN : ℝ) / (rD : ℝ)) ^ 2 < 1)
    (hRbd_posR : 0 < (RbdN : ℝ) / (RbdD : ℝ)) (_hRbd_14 : (RbdN : ℝ) / (RbdD : ℝ) < 7 / 50)
    (hRbd_ge : ((rN : ℝ) / (rD : ℝ)) * q sqS ≤ (RbdN : ℝ) / (RbdD : ℝ))
    (haStar_le : q aStarS ≤ max (q aLoS) (q uHiS - q gHiS))
    (hex_ge : q gHiS / (1 - paramB * ((rN : ℝ) / (rD : ℝ)) ^ 2) ≤ q exS)
    (hsq_ge : 1 + q exS / q aStarS ≤ (q sqS) ^ 2)
    (hcenter : ∫ v in Set.Icc (-((rN : ℝ) / (rD : ℝ))) ((rN : ℝ) / (rD : ℝ)), P.F1 v * v = 0)
    (ha_lo : q aLoS ≤ T1 P ((rN : ℝ) / (rD : ℝ)) 0)
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((rN : ℝ) / (rD : ℝ)) 0)
                 (q uHiS - T1 P ((rN : ℝ) / (rD : ℝ)) 0) ≤ q gHiS)
    (hmidOk :
      (if isOrd == 1 then
        (decide (1000 * RbdN < 42 * RbdD) &&
         checkTrigLookup tidMid 0 (42 * RbdD - 1000 * RbdN) (1000 * RbdD) phiMidS &&
         decide (100 * certScale * (2 * sqS * (41075343 * rN) * phiMidS + deltaHiCapS * certScale * (75000000 * rD)) ≤
           2 * aStarS * max (44 * aStarS) (100 * capS) * (75000000 * rD) * phiMidS))
      else
        (decide (20 * RbdN < RbdD) && decide (40 * rN < rD) &&
         decide (0 < 10 * rD * rD - 425 * 4 * rN * rN) &&
         decide (0 < 10 * (40 * rD) * (40 * rD) - 425 * (40 * rN + rD) * (40 * rN + rD)) &&
         decide (3 * UCapS * (10 * rD * rD) * (10 * rD * rD) ≤
           2 * aStarS * (10 * rD * rD - 425 * 4 * rN * rN) * ((10 * rD * rD) + (10 * rD * rD - 425 * 4 * rN * rN))) &&
         decide (160 * UCapS * (10 * (40 * rD) * (40 * rD)) ≤
           303 * aStarS * (10 * (40 * rD) * (40 * rD) - 425 * (40 * rN + rD) * (40 * rN + rD))) &&
         checkTrigLookup tidMid 0 (RbdD - 20 * RbdN) (20 * RbdD) phiMidS &&
         decide (100 * certScale * (2 * sqS * (41075343 * rN) * phiMidS + deltaHiCapS * certScale * (75000000 * rD)) ≤
           88 * aStarS * aStarS * (75000000 * rD) * phiMidS))) = true) :
    let r : ℝ := (rN : ℝ) / (rD : ℝ)
    let s_cut : ℝ := ((if isOrd == 1 then 42 else rN : Int) : ℝ) / ((if isOrd == 1 then 1000 else rD : Int) : ℝ)
    ∀ u ∈ periodDom, s_cut < |u| → |u| ≤ 7 / 50 →
      T1 P r u ≤ T1 P r 0 * trigKernel kerP u + q capS * (1 - trigKernel kerP u) := by
  intro r s_cut
  set R_bd : ℝ := (RbdN : ℝ) / (RbdD : ℝ)
  have hr_pos' : 0 < r := hr_pos
  have htM : (0 : ℝ) < targetM := by unfold targetM; norm_num
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hRbdD_R : (0 : ℝ) < (RbdD : ℝ) := by exact_mod_cast hRbdD_pos
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have haStar_posR : 0 < q aStarS := div_pos (by exact_mod_cast haStar_pos) hS
  have hsq_nnR : 0 ≤ q sqS := div_nonneg (by exact_mod_cast hsq_nn) hS.le
  have hdelta_nn : 0 ≤ deltaHi := le_trans (by unfold q deltaLoCapS certScale; norm_num) deltaHi_lo
  have hcap_nnR : 0 ≤ q capS := div_nonneg (by exact_mod_cast hcap_nn) hS.le
  have hcap_ltR : q capS < q aStarS := div_lt_div_of_pos_right (by exact_mod_cast hcap_lt) hS
  set a0 := T1 P r 0
  set M0 := ∫ v in periodDom, P.F1 v * trigKernel kerP v
  have ha_ge : q aStarS ≤ a0 := by
    have h1 : q uHiS - q gHiS ≤ a0 := by linarith only [le_max_right (M0 - a0) (q uHiS - a0), hg_hi]
    exact le_trans haStar_le (max_le ha_lo h1)
  have ha0_pos : 0 < a0 := lt_of_lt_of_le haStar_posR ha_ge
  have hgv := gap_variance_bound P hr_pos hrL2 hBr kerP_nn kerP_quad
  set V1 := ∫ v in Set.Icc (-r) r, P.F1 v * v ^ 2
  have hV1_nn : 0 ≤ V1 := integral_nonneg fun v => mul_nonneg (P.F1_nn v) (sq_nonneg v)
  have hV1_le : V1 ≤ r ^ 2 * q exS := by
    have h1 : M0 - a0 ≤ q gHiS := le_trans (le_max_left _ _) hg_hi
    have h2 : (M0 - a0) / (1 - paramB * r ^ 2) ≤ q exS := le_trans (div_le_div_of_nonneg_right h1 (by linarith only [hBr])) hex_ge
    calc V1 ≤ r ^ 2 * (M0 - a0) / (1 - paramB * r ^ 2) := hgv.2.2
      _ = r ^ 2 * ((M0 - a0) / (1 - paramB * r ^ 2)) := by ring
      _ ≤ r ^ 2 * q exS := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
  set R := Real.sqrt (r ^ 2 * (1 + V1 / (a0 * r ^ 2)))
  have hR_sq : R ^ 2 = r ^ 2 * (1 + V1 / (a0 * r ^ 2)) := Real.sq_sqrt (mul_nonneg (sq_nonneg r) (by positivity))
  have hR_ge_r : r ≤ R := by rw [← Real.sqrt_sq hr_pos'.le]; exact Real.sqrt_le_sqrt (by nlinarith only [show 0 ≤ V1 / (a0 * r ^ 2) by positivity, sq_nonneg r])
  have hR_div : R / r ≤ q sqS := by
    rw [div_le_iff₀ hr_pos', ← Real.sqrt_sq (mul_nonneg hsq_nnR hr_pos'.le)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : V1 / (a0 * r ^ 2) ≤ q exS / q aStarS := by
      calc V1 / (a0 * r ^ 2) ≤ (r ^ 2 * q exS) / (a0 * r ^ 2) := div_le_div_of_nonneg_right hV1_le (by positivity)
        _ = q exS / a0 := by field_simp [hr_pos'.ne', ha0_pos.ne']
        _ ≤ q exS / q aStarS := div_le_div_of_nonneg_left (le_trans (div_nonneg (by linarith only [hgv.2.1, le_max_left (M0 - a0) (q uHiS - a0), hg_hi]) (by linarith only [hBr])) hex_ge) haStar_posR ha_ge
    have h2 : 1 + V1 / (a0 * r ^ 2) ≤ (q sqS) ^ 2 := by linarith only [h1, hsq_ge]
    calc r ^ 2 * (1 + V1 / (a0 * r ^ 2)) ≤ r ^ 2 * (q sqS) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
      _ = (q sqS * r) ^ 2 := by ring
  have hR_le_bd : R ≤ R_bd := le_trans (by have := mul_le_mul_of_nonneg_left hR_div hr_pos'.le; rwa [mul_div_cancel₀ _ hr_pos'.ne'] at this) hRbd_ge
  have hdw1 : ∀ a b : ℝ, 0 < a → b < periodL0 - 1 → ∀ t ∈ Set.Icc a b, doubleWindow t ≤ 1 := fun a b ha hb t ht => by
    have ht_dom : t ∈ periodDom := ⟨by linarith only [ht.1, ha, periodL0_pos], by linarith only [ht.2, hb, periodL0_lt_two]⟩
    unfold doubleWindow; rw [wrap1_eq_self ht_dom, abs_of_pos (by linarith only [ht.1, ha])]
    simp only [show t < periodL0 - 1 by linarith only [ht.2, hb], ↓reduceIte]; exact le_rfl
  intro u _ hsu hu14
  by_cases hord : isOrd == 1
  · simp only [hord, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hmidOk
    obtain ⟨⟨hRbd_42I, htrMidI⟩, hdordI⟩ := hmidOk
    have htrMid := checkTrigLookup_sound_0 htrMidI
    have htrMid_arg : ((42 * RbdD - 1000 * RbdN : Int) : ℝ) / ((1000 * RbdD : Int) : ℝ) = 42 / 1000 - R_bd := by
      dsimp only [R_bd]; push_cast; field_simp [hRbdD_R.ne']
    rw [htrMid_arg] at htrMid
    have hRbd_42 : R_bd < 42 / 1000 := by
      dsimp only [R_bd]; rw [div_lt_div_iff₀ hRbdD_R (by norm_num)]
      have h1 : 1000 * (RbdN : ℝ) < 42 * (RbdD : ℝ) := by exact_mod_cast hRbd_42I
      linarith only [h1]
    have hsc_eq : s_cut = 42 / 1000 := by dsimp only [s_cut]; simp only [hord, ↓reduceIte]; norm_num
    rw [hsc_eq] at hsu
    have hphiMP : 0 < phiMidS := by have : (0 : ℝ) < q phiMidS := htrMid.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
    have hdord_ok : (q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiMidS) / q aStarS ≤ max (q aStarS * (44 / 100 : ℝ)) (q capS) := by
      have h1 := cert_sm_half hrD_pos haStar_pos 1 phiMidS (max (44 * aStarS) (100 * capS)) 100 hphiMP (by decide)
        (by simpa only [mul_one] using hdordI)
      simp only [Int.cast_one, one_mul] at h1; refine le_trans h1 ?_
      rcases le_total (44 * aStarS) (100 * capS) with hm | hm
      · rw [max_eq_right hm]; exact le_trans (le_of_eq (by unfold q; push_cast; field_simp [hS.ne'])) (le_max_right _ _)
      · rw [max_eq_left hm]; exact le_trans (le_of_eq (by unfold q; push_cast; field_simp [hS.ne'])) (le_max_left _ _)
    have hsm := parabolic_smooth_T1 P hr_pos hR_ge_r (by linarith only [hR_le_bd, hRbd_42, periodL0_bracket.1]) ha0_pos rfl hcenter rfl hR_sq
      (by linarith only [hR_le_bd, hRbd_42]) htrMid.1 zero_le_one
      (hdw1 _ _ (by linarith only [hR_le_bd, hRbd_42]) (by linarith only [hR_le_bd, hRbd_42, periodL0_bracket.1]))
      (fun t ht => le_trans htrMid.2 (one_sub_cos_ge_symm_band (by linarith only [hRbd_42]) (by linarith only [hRbd_posR, periodL0_bracket.1]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hR_le_bd, periodL0_bracket.1])))
      (by linarith only [hR_le_bd, hRbd_42, periodL0_bracket.1]) hsu.le hu14
    have hnum : (R / r) * (1 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / q phiMidS ≤
        q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiMidS := by
      have : 0 ≤ (4 / 3 : ℝ) * targetM * r := by positivity
      nlinarith only [hR_div, this]
    have hnum_nn : 0 ≤ q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiMidS :=
      add_nonneg (mul_nonneg hsq_nnR (by positivity)) (div_nonneg (by linarith only [hdelta_nn]) htrMid.1.le)
    have hle_m : T1 P r u ≤ max (a0 * (44 / 100 : ℝ)) (q capS) :=
      le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
        (le_trans (div_le_div_of_nonneg_left hnum_nn haStar_posR ha_ge)
          (le_trans hdord_ok (max_le_max_right (q capS) (by linarith only [ha_ge])))))
    exact le_trans hle_m (max_pmin_cap_le hcap_nnR (by linarith only [hcap_ltR, ha_ge]) (kerP_s1 u hu14) (kerP_nn u) (kerP_le1 u))
  · simp only [hord, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hmidOk
    obtain ⟨⟨⟨⟨⟨⟨⟨hRbd_20I, hr_40I⟩, hd2N_pos⟩, hdmN_pos⟩, hl1_1I⟩, hl1_2I⟩, htrMidI⟩, hd05I⟩ := hmidOk
    have hsc_eq : s_cut = r := by dsimp only [s_cut, r]; simp only [hord, Bool.false_eq_true, ↓reduceIte]
    rw [hsc_eq] at hsu
    have hRbd_20 : R_bd < 1 / 20 := by
      dsimp only [R_bd]; rw [div_lt_div_iff₀ hRbdD_R (by norm_num)]
      have h1 : 20 * (RbdN : ℝ) < (RbdD : ℝ) := by exact_mod_cast hRbd_20I
      linarith only [h1]
    have hr_40 : 2 * r < 1 / 20 := by
      dsimp only [r]; rw [← mul_div_assoc, div_lt_div_iff₀ hrD_R (by norm_num)]
      have h1 : 40 * (rN : ℝ) < (rD : ℝ) := by exact_mod_cast hr_40I
      linarith only [h1]
    by_cases h1 : |u| ≤ 1 / 20
    · have hB_2r : paramB * (2 * r) ^ 2 < 1 := by
        dsimp only [r]; unfold paramB
        have h1' : (0 : ℝ) < 10 * (rD : ℝ) * (rD : ℝ) - 425 * 4 * (rN : ℝ) * (rN : ℝ) := by exact_mod_cast hd2N_pos
        rw [show (425 : ℝ) / 10 * (2 * ((rN : ℝ) / (rD : ℝ))) ^ 2 = (425 * 4 * (rN : ℝ) * (rN : ℝ)) / (10 * (rD : ℝ) * (rD : ℝ)) by
          field_simp [hrD_R.ne'] ; ring, div_lt_one (by positivity)]; linarith only [h1']
      have hB_m : paramB * (r + (1 / 20 : ℝ) / 2) ^ 2 < 1 := by
        dsimp only [r]; unfold paramB
        have h1' : (0 : ℝ) < 10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ)) - 425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ)) := by
          exact_mod_cast hdmN_pos
        rw [show (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ) + (1 / 20 : ℝ) / 2) ^ 2 =
          (425 * (40 * (rN : ℝ) + (rD : ℝ)) * (40 * (rN : ℝ) + (rD : ℝ))) / (10 * (40 * (rD : ℝ)) * (40 * (rD : ℝ))) by
          field_simp [hrD_R.ne'] ; ring, div_lt_one (by positivity)]; linarith only [h1']
      have hl1 := lemma1_mid_dom P hr_pos hr_40 (by linarith only [hr_40, periodL0_gt_one]) hB_2r hB_m (by unfold paramB; norm_num)
        kerP_nn kerP_quad (kerP_M_le_U P) ha_ge (cert_hl1_1 hrD_pos hd2N_pos hl1_1I) (cert_hl1_2 hrD_pos hdmN_pos hl1_2I) hsu h1
      have hK := kerP_quad u
      have h2 := mul_le_mul_of_nonneg_left hK ha0_pos.le
      have h3 : 0 ≤ q capS * (1 - trigKernel kerP u) := mul_nonneg hcap_nnR (by linarith only [kerP_le1 u])
      linarith only [hl1, h2, h3]
    · push Not at h1
      have htrMid := checkTrigLookup_sound_0 htrMidI
      have htrMid_arg : ((RbdD - 20 * RbdN : Int) : ℝ) / ((20 * RbdD : Int) : ℝ) = 1 / 20 - R_bd := by
        dsimp only [R_bd]; push_cast; field_simp [hRbdD_R.ne']
      rw [htrMid_arg] at htrMid
      have hphiMP : 0 < phiMidS := by have : (0 : ℝ) < q phiMidS := htrMid.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
      have hd05_ok : (q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiMidS) / q aStarS ≤ q aStarS * (44 / 100 : ℝ) := by
        have h1' := cert_sm_half (rN := rN) (sqI := sqS) hrD_pos haStar_pos 1 phiMidS (44 * aStarS) 100 hphiMP (by decide)
          (le_of_eq_of_le (by ring) (hd05I.trans (le_of_eq (by ring))))
        simp only [Int.cast_one, one_mul] at h1'; exact le_trans h1' (le_of_eq (by unfold q; push_cast; field_simp [hS.ne']))
      have hsm := parabolic_smooth_T1 P hr_pos hR_ge_r (by linarith only [hR_le_bd, hRbd_20, periodL0_bracket.1]) ha0_pos rfl hcenter rfl hR_sq
        (by linarith only [hR_le_bd, hRbd_20]) htrMid.1 zero_le_one
        (hdw1 _ _ (by linarith only [hR_le_bd, hRbd_20]) (by linarith only [hR_le_bd, hRbd_20, periodL0_bracket.1]))
        (fun t ht => le_trans htrMid.2 (one_sub_cos_ge_symm_band (by linarith only [hRbd_20]) (by linarith only [hRbd_posR, periodL0_bracket.1]) (by linarith only [ht.1, hR_le_bd]) (by linarith only [ht.2, hR_le_bd, periodL0_bracket.1])))
        (by linarith only [hR_le_bd, hRbd_20, periodL0_bracket.1]) h1.le hu14
      have hnum : (R / r) * (1 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / q phiMidS ≤
          q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiMidS := by
        have : 0 ≤ (4 / 3 : ℝ) * targetM * r := by positivity
        nlinarith only [hR_div, this]
      have hnum_nn : 0 ≤ q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiMidS :=
        add_nonneg (mul_nonneg hsq_nnR (by positivity)) (div_nonneg (by linarith only [hdelta_nn]) htrMid.1.le)
      have hle_d05 : T1 P r u ≤ q aStarS * (44 / 100 : ℝ) :=
        le_trans hsm (le_trans (div_le_div_of_nonneg_right hnum ha0_pos.le)
          (le_trans (div_le_div_of_nonneg_left hnum_nn haStar_posR ha_ge) hd05_ok))
      have hK := kerP_s1 u hu14
      have hcap_term : 0 ≤ q capS * (1 - trigKernel kerP u) := mul_nonneg hcap_nnR (by linarith only [kerP_le1 u])
      have hm1 : q aStarS * (44 / 100 : ℝ) ≤ a0 * trigKernel kerP u :=
        mul_le_mul ha_ge hK (by norm_num) ha0_pos.le
      dsimp only [a0] at hm1
      linarith only [hle_d05, hm1, hcap_term]

private lemma coarseBand_contradiction_of_ok (P : DoubledDensity) (bnd : CoarseBandEntry)
    (hok : checkCoarseBand bnd = true)
    (hmax : ∀ u, T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) u ≤
                 T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
    (hcenter : ∫ v in Set.Icc (-((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)))
                               ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)), P.F1 v * v = 0)
    (ha_lo : q bnd.2.1.1 ≤ T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
    (hg_lo : q bnd.2.1.2.1 ≤
      max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
          (q uHiS - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0)
                 (q uHiS - T1 P ((bnd.1.2.1 : ℝ) / (bnd.1.2.2.1 : ℝ)) 0) ≤
      q bnd.2.1.2.2.1) :
    False := by
  unfold checkCoarseBand at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  set isOrd := bnd.1.1
  set rN := bnd.1.2.1; set rD := bnd.1.2.2.1
  set z0N := bnd.1.2.2.2.1; set z0D := bnd.1.2.2.2.2.1
  set RbdN := bnd.1.2.2.2.2.2.1; set RbdD := bnd.1.2.2.2.2.2.2
  set aLoS := bnd.2.1.1; set gLoS := bnd.2.1.2.1; set gHiS := bnd.2.1.2.2.1
  set aStarS := bnd.2.1.2.2.2.1; set exS := bnd.2.1.2.2.2.2.1; set sqS := bnd.2.1.2.2.2.2.2.1
  set capS := bnd.2.1.2.2.2.2.2.2.1; set lamS := bnd.2.1.2.2.2.2.2.2.2
  set tidB := bnd.2.2.1; set bS := bnd.2.2.2.1
  set tidMid := bnd.2.2.2.2.1; set phiMidS := bnd.2.2.2.2.2.1
  set tid14 := bnd.2.2.2.2.2.2.1; set phi14S := bnd.2.2.2.2.2.2.2.1
  set tidIn := bnd.2.2.2.2.2.2.2.2.1; set phiInS := bnd.2.2.2.2.2.2.2.2.2.1
  set tidZ0 := bnd.2.2.2.2.2.2.2.2.2.2.1; set phiZ0S := bnd.2.2.2.2.2.2.2.2.2.2.2.1
  set tidEdge := bnd.2.2.2.2.2.2.2.2.2.2.2.2.1; set phiEdgeS := bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set cSqS := bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; set JloS := bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrN_pos, hrD_pos⟩, hr_lt1⟩, hr_ltL⟩, hrs_cutI⟩,
    hdBr_pos⟩, hdBs_pos⟩, hlam_rI⟩, hlam_sI⟩, hlam_le1⟩, haStar_pos⟩, haStar_or⟩, hex_geI⟩,
    hsq_nn⟩, hsq_geI⟩, hRbdN_pos⟩, hRbdD_pos⟩, hz0D_pos⟩, hRbd_sq⟩, hRbd_14I⟩, hRbd_z0I⟩,
    hRbd_2LI⟩, hz0_225I⟩, h2wR_piI⟩, htr_B⟩, hwr_pi⟩, htr_14⟩, htr_In⟩, htr_Z0⟩, htr_Edge⟩,
    hmidOk⟩, hd14I⟩, hcap_nn⟩, hcap_lt⟩, hcapInI⟩, hcapMidI⟩, hcapEdgeI⟩, hden_posI⟩,
    hcSq_leI⟩, hJlo_leI⟩, hmgI⟩ := hok
  set r : ℝ := (rN : ℝ) / (rD : ℝ)
  set z0 : ℝ := (z0N : ℝ) / (z0D : ℝ)
  set R_bd : ℝ := (RbdN : ℝ) / (RbdD : ℝ)
  set sCutN : Int := if isOrd == 1 then 42 else rN
  set sCutD : Int := if isOrd == 1 then 1000 else rD
  set s_cut : ℝ := (sCutN : ℝ) / (sCutD : ℝ)
  have hrD_R : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
  have hz0D_R : (0 : ℝ) < (z0D : ℝ) := by exact_mod_cast hz0D_pos
  have hRbdD_R : (0 : ℝ) < (RbdD : ℝ) := by exact_mod_cast hRbdD_pos
  have hsCutD_R : (0 : ℝ) < (sCutD : ℝ) := by
    dsimp only [sCutD]; split_ifs <;> [norm_num; exact hrD_R]
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_pos
  have hK : (0 : ℝ) < (kerScale : ℝ) := kerScale_pos
  have htM : (0 : ℝ) < targetM := by unfold targetM; norm_num
  have hdelta_nn : 0 ≤ deltaHi := le_trans (by unfold q deltaLoCapS certScale; norm_num) deltaHi_lo
  have hL_lo := periodL0_bracket.1
  have hpi_lo : (314159265 : ℝ) / 100000000 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith only [this]
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrN_pos) hrD_R
  have hr1 : r < 1 := by dsimp only [r]; rw [div_lt_one hrD_R]; exact_mod_cast hr_lt1
  have hrL : r < periodL0 - 1 := by
    have h1 : r < 39815572 / 100000000 := by dsimp only [r]; rw [div_lt_div_iff₀ hrD_R (by norm_num)]; exact_mod_cast hr_ltL
    linarith only [h1, hL_lo]
  have hrL2 : r < periodL0 / 2 := by linarith only [hrL, periodL0_lt_two]
  have hrs : r ≤ s_cut := by dsimp only [r, s_cut]; rw [div_le_div_iff₀ hrD_R hsCutD_R]; exact_mod_cast hrs_cutI
  have hBs : paramB * s_cut ^ 2 < 1 := by
    dsimp only [s_cut]; unfold paramB
    have h1 : (0 : ℝ) < 10 * (sCutD : ℝ) * (sCutD : ℝ) - 425 * (sCutN : ℝ) * (sCutN : ℝ) := by exact_mod_cast hdBs_pos
    rw [show (425 : ℝ) / 10 * ((sCutN : ℝ) / (sCutD : ℝ)) ^ 2 = (425 * (sCutN : ℝ) * (sCutN : ℝ)) / (10 * (sCutD : ℝ) * (sCutD : ℝ)) by
      field_simp [hsCutD_R.ne'], div_lt_one (by positivity)]; linarith only [h1]
  have hBr : paramB * r ^ 2 < 1 := by
    have : r ^ 2 ≤ s_cut ^ 2 := sq_le_sq' (by linarith only [hr_pos, hrs]) hrs; nlinarith only [paramB_pos, this, hBs]
  have hlam_r : paramB * r ^ 2 / (1 - paramB * r ^ 2) ≤ q lamS := by
    dsimp only [r]; unfold paramB q
    have hd : (0 : ℝ) < 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ) := by exact_mod_cast hdBr_pos
    have h1 : 425 * (rN : ℝ) * (rN : ℝ) * (certScale : ℝ) ≤ (lamS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)) := by
      exact_mod_cast hlam_rI
    rw [show (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2 / (1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2) =
      (425 * (rN : ℝ) * (rN : ℝ)) / (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)) by
      set D := 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)
      have hD_ne : D ≠ 0 := hd.ne'
      have hB_eq : 1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2 = D / (10 * (rD : ℝ) * (rD : ℝ)) := by
        dsimp only [D]; field_simp [hrD_R.ne']
      rw [hB_eq]; field_simp [hrD_R.ne', hD_ne], div_le_div_iff₀ hd hS]; exact h1
  have hlam_s : paramB * s_cut ^ 2 / (1 - paramB * s_cut ^ 2) ≤ q lamS := by
    dsimp only [s_cut]; unfold paramB q
    have hd : (0 : ℝ) < 10 * (sCutD : ℝ) * (sCutD : ℝ) - 425 * (sCutN : ℝ) * (sCutN : ℝ) := by exact_mod_cast hdBs_pos
    have h1 : 425 * (sCutN : ℝ) * (sCutN : ℝ) * (certScale : ℝ) ≤ (lamS : ℝ) * (10 * (sCutD : ℝ) * (sCutD : ℝ) - 425 * (sCutN : ℝ) * (sCutN : ℝ)) := by
      exact_mod_cast hlam_sI
    rw [show (425 : ℝ) / 10 * ((sCutN : ℝ) / (sCutD : ℝ)) ^ 2 / (1 - (425 : ℝ) / 10 * ((sCutN : ℝ) / (sCutD : ℝ)) ^ 2) =
      (425 * (sCutN : ℝ) * (sCutN : ℝ)) / (10 * (sCutD : ℝ) * (sCutD : ℝ) - 425 * (sCutN : ℝ) * (sCutN : ℝ)) by
      set D := 10 * (sCutD : ℝ) * (sCutD : ℝ) - 425 * (sCutN : ℝ) * (sCutN : ℝ)
      have hD_ne : D ≠ 0 := hd.ne'
      have hB_eq : 1 - (425 : ℝ) / 10 * ((sCutN : ℝ) / (sCutD : ℝ)) ^ 2 = D / (10 * (sCutD : ℝ) * (sCutD : ℝ)) := by
        dsimp only [D]; field_simp [hsCutD_R.ne']
      rw [hB_eq]; field_simp [hsCutD_R.ne', hD_ne], div_le_div_iff₀ hd hS]; exact h1
  have hlam1 : q lamS ≤ 1 := by unfold q; rw [div_le_one hS]; exact_mod_cast hlam_le1
  have haStar_posR : 0 < q aStarS := div_pos (by exact_mod_cast haStar_pos) hS
  have haStar_le : q aStarS ≤ max (q aLoS) (q uHiS - q gHiS) := by
    rcases haStar_or with h1 | h2
    · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h1) hS.le) (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      unfold q; rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hS.le
  have hex_ge : q gHiS / (1 - paramB * r ^ 2) ≤ q exS := by
    have hd : (0 : ℝ) < 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ) := by exact_mod_cast hdBr_pos
    have h1 : (gHiS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ)) ≤ (exS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)) := by
      exact_mod_cast hex_geI
    dsimp only [r]; unfold q paramB
    rw [show (gHiS : ℝ) / (certScale : ℝ) / (1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2) =
      ((gHiS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ))) / ((certScale : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ))) by
      set D := 10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)
      have hD_ne : D ≠ 0 := hd.ne'
      have hB_eq : 1 - (425 : ℝ) / 10 * ((rN : ℝ) / (rD : ℝ)) ^ 2 = D / (10 * (rD : ℝ) * (rD : ℝ)) := by
        dsimp only [D]; field_simp [hrD_R.ne']
      rw [hB_eq]; field_simp [hS.ne', hrD_R.ne', hD_ne], div_le_div_iff₀ (mul_pos hS hd) hS]
    have hm := mul_le_mul_of_nonneg_right h1 hS.le
    have hR : (exS : ℝ) * ((certScale : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ))) =
        (exS : ℝ) * (10 * (rD : ℝ) * (rD : ℝ) - 425 * (rN : ℝ) * (rN : ℝ)) * (certScale : ℝ) := by ring
    linarith only [hm, hR]
  have hsq_nnR : 0 ≤ q sqS := div_nonneg (by exact_mod_cast hsq_nn) hS.le
  have hsq_ge : 1 + q exS / q aStarS ≤ (q sqS) ^ 2 := by
    have h1 : ((aStarS : ℝ) + (exS : ℝ)) * (certScale : ℝ) * (certScale : ℝ) ≤ (sqS : ℝ) * (sqS : ℝ) * (aStarS : ℝ) := by
      exact_mod_cast hsq_geI
    have haP : (0 : ℝ) < (aStarS : ℝ) := by exact_mod_cast haStar_pos
    unfold q; rw [div_div_div_cancel_right₀ hS.ne', div_pow, show 1 + (exS : ℝ) / (aStarS : ℝ) = ((aStarS : ℝ) + (exS : ℝ)) / (aStarS : ℝ) by
      field_simp [haP.ne'], div_le_div_iff₀ haP (sq_pos_of_pos hS)]
    have hL : ((aStarS : ℝ) + (exS : ℝ)) * (certScale : ℝ) ^ 2 = ((aStarS : ℝ) + (exS : ℝ)) * (certScale : ℝ) * (certScale : ℝ) := by ring
    have hR : (sqS : ℝ) ^ 2 * (aStarS : ℝ) = (sqS : ℝ) * (sqS : ℝ) * (aStarS : ℝ) := by ring
    linarith only [h1, hL, hR]
  have hRbd_posR : 0 < R_bd := div_pos (by exact_mod_cast hRbdN_pos) hRbdD_R
  have hRbd_ge : r * q sqS ≤ R_bd := by
    dsimp only [r, R_bd]; unfold q; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hrD_R hS) hRbdD_R]
    have h1 : (rN : ℝ) * (sqS : ℝ) * (RbdD : ℝ) ≤ (RbdN : ℝ) * (rD : ℝ) * (certScale : ℝ) := by exact_mod_cast hRbd_sq
    have hR : (RbdN : ℝ) * ((rD : ℝ) * (certScale : ℝ)) = (RbdN : ℝ) * (rD : ℝ) * (certScale : ℝ) := by ring
    linarith only [h1, hR]
  have hRbd_14 : R_bd < 7 / 50 := by
    dsimp only [R_bd]; rw [div_lt_div_iff₀ hRbdD_R (by norm_num)]
    have : 50 * (RbdN : ℝ) < 7 * (RbdD : ℝ) := by exact_mod_cast hRbd_14I
    linarith
  have hRbd_z0 : z0 + R_bd < periodL0 - 1 := by
    have h1 : z0 + R_bd < 39815572 / 100000000 := by
      dsimp only [z0, R_bd]
      rw [show (z0N : ℝ) / (z0D : ℝ) + (RbdN : ℝ) / (RbdD : ℝ) =
        ((z0N : ℝ) * (RbdD : ℝ) + (RbdN : ℝ) * (z0D : ℝ)) / ((z0D : ℝ) * (RbdD : ℝ)) by
          field_simp [hz0D_R.ne', hRbdD_R.ne'], div_lt_div_iff₀ (mul_pos hz0D_R hRbdD_R) (by norm_num)]
      have : ((z0N : ℝ) * (RbdD : ℝ) + (RbdN : ℝ) * (z0D : ℝ)) * 100000000 < 39815572 * (z0D : ℝ) * (RbdD : ℝ) := by
        exact_mod_cast hRbd_z0I
      linarith
    linarith
  have hRbd_2L : 2 * R_bd < periodL0 / 2 := by
    have h1 : 2 * R_bd < 139815572 / 200000000 := by
      dsimp only [R_bd]; rw [← mul_div_assoc, div_lt_div_iff₀ hRbdD_R (by norm_num)]
      have : 4 * (RbdN : ℝ) * 100000000 < 139815572 * (RbdD : ℝ) := by exact_mod_cast hRbd_2LI
      linarith
    linarith
  have hz0_225 : (9 : ℝ) / 40 < z0 := by
    dsimp only [z0]; rw [div_lt_div_iff₀ (by norm_num) hz0D_R]
    have : 9 * (z0D : ℝ) < 40 * (z0N : ℝ) := by exact_mod_cast hz0_225I
    linarith
  have h2wR_pi : 2 * freqX0 * R_bd ≤ Real.pi := by
    have h1 : 2 * freqX0 * R_bd ≤ 314159265 / 100000000 := by
      dsimp only [R_bd]; unfold freqX0
      rw [show 2 * ((44939095 : ℝ) / 10000000) * ((RbdN : ℝ) / (RbdD : ℝ)) =
        (2 * 44939095 * (RbdN : ℝ)) / (10000000 * (RbdD : ℝ)) by field_simp [hRbdD_R.ne'],
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 2 * 44939095 * (RbdN : ℝ) * 100000000 ≤ 314159265 * 10000000 * (RbdD : ℝ) := by exact_mod_cast h2wR_piI
      have hR : (314159265 : ℝ) * (10000000 * (RbdD : ℝ)) = 314159265 * 10000000 * (RbdD : ℝ) := by ring
      linarith only [h1, hR]
    linarith only [h1, hpi_lo]
  have hr_pi : freqX0 * r ≤ Real.pi / 2 := by
    have h1 : freqX0 * r ≤ 314159265 / (2 * 100000000) := by
      dsimp only [r]; unfold freqX0; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1' : (44939095 : ℝ) * (rN : ℝ) * 2 * 100000000 ≤ 314159265 * 10000000 * (rD : ℝ) := by exact_mod_cast hwr_pi
      have hL : (44939095 : ℝ) * (rN : ℝ) * (2 * 100000000) = (44939095 : ℝ) * (rN : ℝ) * 2 * 100000000 := by ring
      have hR : (314159265 : ℝ) * (10000000 * (rD : ℝ)) = 314159265 * 10000000 * (rD : ℝ) := by ring
      linarith only [h1', hL, hR]
    linarith only [h1, hpi_lo]
  have htrB := checkTrigLookup_sound_0 htr_B
  have htr14 := checkTrigLookup_sound_0 htr_14
  have htrIn := checkTrigLookup_sound_0 htr_In
  have htrZ0 := checkTrigLookup_sound_0 htr_Z0
  have htrEdge := checkTrigLookup_sound_1 htr_Edge
  have htr14_arg : ((7 * RbdD - 50 * RbdN : Int) : ℝ) / ((50 * RbdD : Int) : ℝ) = 7 / 50 - R_bd := by
    dsimp only [R_bd]; push_cast; field_simp [hRbdD_R.ne']
  have htrIn_arg : ((9 * RbdD - 40 * RbdN : Int) : ℝ) / ((40 * RbdD : Int) : ℝ) = 9 / 40 - R_bd := by
    dsimp only [R_bd]; push_cast; field_simp [hRbdD_R.ne']
  have htrZ0_arg : ((z0N * RbdD - RbdN * z0D : Int) : ℝ) / ((z0D * RbdD : Int) : ℝ) = z0 - R_bd := by
    dsimp only [z0, R_bd]; push_cast; field_simp [hz0D_R.ne', hRbdD_R.ne']
  have htrEdge_arg : freqX0 * ((2 * RbdN : Int) / (RbdD : Int) : ℝ) = 2 * freqX0 * R_bd := by
    dsimp only [R_bd]; push_cast; ring
  rw [htr14_arg] at htr14; rw [htrIn_arg] at htrIn; rw [htrZ0_arg] at htrZ0
  have htrEdge2 : q phiEdgeS ≤ 1 + Real.cos (2 * freqX0 * R_bd) := by
    have := htrEdge.2; push_cast at this; rw [show freqX0 * (2 * (RbdN : ℝ) / (RbdD : ℝ)) = 2 * freqX0 * R_bd by dsimp only [R_bd]; ring] at this; exact this
  have he_eq : (4 / 3 : ℝ) * targetM * r = (41075343 * (rN : ℝ)) / (75000000 * (rD : ℝ)) := by
    dsimp only [r]; unfold targetM; field_simp [hrD_R.ne'] ; ring
  have hsm_half : ∀ (dwK : Int) (phiI numI denI : Int), 0 < phiI → 0 < denI →
      denI * certScale * (2 * dwK * sqS * (41075343 * rN) * phiI + deltaHiCapS * certScale * (75000000 * rD)) ≤
        2 * aStarS * numI * (75000000 * rD) * phiI →
      (q sqS * ((dwK : ℝ) * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / q phiI) / q aStarS ≤
        (numI : ℝ) / ((denI : ℝ) * (certScale : ℝ)) :=
    fun dwK phiI numI denI hphiP hdenP hI => cert_sm_half hrD_pos haStar_pos dwK phiI numI denI hphiP hdenP hI
  have hphi14P : 0 < phi14S := by have : (0 : ℝ) < q phi14S := htr14.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hphiInP : 0 < phiInS := by have : (0 : ℝ) < q phiInS := htrIn.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hphiZ0P : 0 < phiZ0S := by have : (0 : ℝ) < q phiZ0S := htrZ0.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hphiEdgeP : 0 < phiEdgeS := by have : (0 : ℝ) < q phiEdgeS := htrEdge.1; unfold q at this; exact_mod_cast (div_pos_iff_of_pos_right hS).mp this
  have hd14_ok : (q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phi14S) / q aStarS ≤ max (q aStarS * (95 / 1000 : ℝ)) (q capS) := by
    have h1 := hsm_half 1 phi14S (max (95 * aStarS) (1000 * capS)) 1000 hphi14P (by decide) (by convert hd14I using 1; ring)
    simp only [Int.cast_one, one_mul] at h1
    refine le_trans h1 ?_
    rcases le_total (95 * aStarS) (1000 * capS) with hm | hm
    · rw [max_eq_right hm]; exact le_trans (le_of_eq (by unfold q; push_cast; field_simp [hS.ne'])) (le_max_right _ _)
    · rw [max_eq_left hm]; exact le_trans (le_of_eq (by unfold q; push_cast; field_simp [hS.ne'])) (le_max_left _ _)
  have hcap_in : (q sqS * ((4 / 3 : ℝ) * targetM * r) + (deltaHi / 2) / q phiInS) / q aStarS ≤ q capS := by
    have h1 := hsm_half 1 phiInS capS 1 hphiInP (by decide) (by convert hcapInI using 1; ring)
    simp only [Int.cast_one, one_mul] at h1; refine le_trans h1 ?_; unfold q; simp
  have hcap_mid : (q sqS * (2 * ((4 / 3 : ℝ) * targetM * r)) + (deltaHi / 2) / q phiZ0S) / q aStarS ≤ q capS := by
    have h1 := hsm_half 2 phiZ0S capS 1 hphiZ0P (by decide) (by convert hcapMidI using 1; ring)
    simp only [Int.cast_ofNat, Int.cast_one, one_mul] at h1; refine le_trans h1 ?_; unfold q; simp
  have hcap_edge : (q sqS * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / q phiEdgeS) / q aStarS ≤ q capS := by
    have hphiR : (0 : ℝ) < (phiEdgeS : ℝ) := by exact_mod_cast hphiEdgeP
    have haR : (0 : ℝ) < (aStarS : ℝ) := by exact_mod_cast haStar_pos
    have hcast : (certScale : ℝ) * (2 * (sqS : ℝ) * (41075343 * (rN : ℝ)) * (phiEdgeS : ℝ) +
        (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) ≤
        (aStarS : ℝ) * (capS : ℝ) * (75000000 * (rD : ℝ)) * (phiEdgeS : ℝ) := by exact_mod_cast hcapEdgeI
    have h1 : (q sqS * (2 * ((4 / 3 : ℝ) * targetM * r)) + deltaHi / q phiEdgeS) / q aStarS ≤
        (q sqS * (2 * ((4 / 3 : ℝ) * targetM * r)) + q deltaHiCapS / q phiEdgeS) / q aStarS := by
      refine div_le_div_of_nonneg_right ?_ haStar_posR.le
      linarith only [div_le_div_of_nonneg_right deltaHi_hi htrEdge.1.le]
    refine le_trans h1 ?_; rw [he_eq]; unfold q
    have hrew : ((sqS : ℝ) / (certScale : ℝ) * (2 * ((41075343 * (rN : ℝ)) / (75000000 * (rD : ℝ)))) +
        ((deltaHiCapS : ℝ) / (certScale : ℝ)) / ((phiEdgeS : ℝ) / (certScale : ℝ))) / ((aStarS : ℝ) / (certScale : ℝ)) =
        (2 * (sqS : ℝ) * (41075343 * (rN : ℝ)) * (phiEdgeS : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) /
        ((aStarS : ℝ) * (75000000 * (rD : ℝ)) * (phiEdgeS : ℝ)) := by
      field_simp [hS.ne', hrD_R.ne', hphiR.ne', haR.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) hS]
    have hL : (2 * (sqS : ℝ) * (41075343 * (rN : ℝ)) * (phiEdgeS : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) * (certScale : ℝ) =
        (certScale : ℝ) * (2 * (sqS : ℝ) * (41075343 * (rN : ℝ)) * (phiEdgeS : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ) * (75000000 * (rD : ℝ))) := by ring
    have hR : (capS : ℝ) * ((aStarS : ℝ) * (75000000 * (rD : ℝ)) * (phiEdgeS : ℝ)) =
        (aStarS : ℝ) * (capS : ℝ) * (75000000 * (rD : ℝ)) * (phiEdgeS : ℝ) := by ring
    linarith only [hcast, hL, hR]
  have hmid_s1 : ∀ u ∈ periodDom, s_cut < |u| → |u| ≤ 7 / 50 →
      T1 P r u ≤ T1 P r 0 * trigKernel kerP u + q capS * (1 - trigKernel kerP u) :=
    coarseBand_hmid_s1 P hrD_pos hRbdD_pos haStar_pos hsq_nn hcap_nn hcap_lt
      hr_pos hrL2 hBr hRbd_posR hRbd_14 hRbd_ge haStar_le hex_ge hsq_ge
      hcenter ha_lo hg_hi hmidOk
  have hden_pos : 0 < 1 / q bS - kerP.getD 1 0 ^ 2 := by
    rw [kerP_getD_eq]; unfold q qK
    have hbP : (0 : ℝ) < (bS : ℝ) := by
      have : (0 : ℝ) < q bS := htrB.1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
    have h1 : (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) <
        (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) := by exact_mod_cast hden_posI
    rw [show 1 / ((bS : ℝ) / (certScale : ℝ)) - ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ)) ^ 2 =
      ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) - (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)) /
      ((bS : ℝ) * (kerScale : ℝ) * (kerScale : ℝ)) by field_simp [hbP.ne', kerScale_pos.ne', hS.ne']]
    exact div_pos (by linarith only [h1]) (by positivity)
  have hmg :
      let e := (4 / 3 : ℝ) * targetM * r
      let J := 1 - 2 * targetM + e - deltaHi / q bS
      let c_sq := ((q uHiS - q capS / 2) * kerP.getD 1 0) ^ 2 / (1 / q bS - kerP.getD 1 0 ^ 2)
      0 < (J - (q uHiS) ^ 2 - c_sq) + (1 - q lamS) * q uHiS * q gLoS - (1 - q uHiS) * q capS := by
    intro e J c_sq
    have hc_sq_le : c_sq ≤ q cSqS := by
      dsimp only [c_sq]; rw [kerP_getD_eq]; unfold q qK
      have hbP : (0 : ℝ) < (bS : ℝ) := by
        have : (0 : ℝ) < q bS := htrB.1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
      have hdP : (0 : ℝ) < (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
          (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) := by
        have h1 : (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) <
            (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) := by exact_mod_cast hden_posI
        linarith only [h1]
      have h1 : (bS : ℝ) * (2 * (uHiS : ℝ) - (capS : ℝ)) * (2 * (uHiS : ℝ) - (capS : ℝ)) *
          (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ) ≤
          4 * (cSqS : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
            (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)) := by exact_mod_cast hcSq_leI
      rw [show (((uHiS : ℝ) / (certScale : ℝ) - (capS : ℝ) / (certScale : ℝ) / 2) * ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ))) ^ 2 /
          (1 / ((bS : ℝ) / (certScale : ℝ)) - ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ)) ^ 2) =
          ((bS : ℝ) * (2 * (uHiS : ℝ) - (capS : ℝ)) * (2 * (uHiS : ℝ) - (capS : ℝ)) *
            (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)) /
          (4 * (certScale : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
            (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ))) by
        set D := (certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
            (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ)
        have hD_ne : D ≠ 0 := hdP.ne'
        have hden_eq : 1 / ((bS : ℝ) / (certScale : ℝ)) - ((kernelPInts.getD 1 0 : ℝ) / (kerScale : ℝ)) ^ 2 =
            D / ((bS : ℝ) * (kerScale : ℝ) * (kerScale : ℝ)) := by
          dsimp only [D]; field_simp [hbP.ne', kerScale_pos.ne', hS.ne']
        rw [hden_eq]; field_simp [hS.ne', kerScale_pos.ne', hbP.ne', hD_ne]; ring,
        div_le_div_iff₀ (by positivity) hS]
      have hm := mul_le_mul_of_nonneg_right h1 hS.le
      have hR : (cSqS : ℝ) * (4 * (certScale : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
            (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ))) =
          (4 * (cSqS : ℝ) * (certScale : ℝ) * ((certScale : ℝ) * (kerScale : ℝ) * (kerScale : ℝ) -
            (bS : ℝ) * (kernelPInts.getD 1 0 : ℝ) * (kernelPInts.getD 1 0 : ℝ))) * (certScale : ℝ) := by ring
      linarith only [hm, hR]
    have hJ_ge : q JloS ≤ J := by
      dsimp only [J, e]
      have h1 : 1 - 2 * targetM + (4 / 3 : ℝ) * targetM * r - q deltaHiCapS / q bS ≤
          1 - 2 * targetM + (4 / 3 : ℝ) * targetM * r - deltaHi / q bS := by
        linarith only [div_le_div_of_nonneg_right deltaHi_hi htrB.1.le]
      refine le_trans ?_ h1
      have hbP : (0 : ℝ) < (bS : ℝ) := by
        have : (0 : ℝ) < q bS := htrB.1; unfold q at this; exact (div_pos_iff_of_pos_right hS).mp this
      have hcast : ((JloS : ℝ) * (bS : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ)) * (150000000 * (rD : ℝ)) ≤
          (certScale : ℝ) * (bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) := by exact_mod_cast hJlo_leI
      dsimp only [r]; unfold q targetM
      have hrew : 1 - 2 * ((41075343 : ℝ) / 100000000) + (4 / 3 : ℝ) * ((41075343 : ℝ) / 100000000) * ((rN : ℝ) / (rD : ℝ)) -
          ((deltaHiCapS : ℝ) / (certScale : ℝ)) / ((bS : ℝ) / (certScale : ℝ)) =
          ((bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) - (deltaHiCapS : ℝ) * (150000000 * (rD : ℝ))) /
          ((bS : ℝ) * (150000000 * (rD : ℝ))) := by
        field_simp [hS.ne', hbP.ne', hrD_R.ne'] ; ring
      rw [hrew, div_le_div_iff₀ hS (by positivity)]
      have hdiff : ((bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) - (deltaHiCapS : ℝ) * (150000000 * (rD : ℝ))) * (certScale : ℝ) -
          (JloS : ℝ) * ((bS : ℝ) * (150000000 * (rD : ℝ))) =
          (certScale : ℝ) * (bS : ℝ) * (3 * 8924657 * (rD : ℝ) + 2 * 41075343 * (rN : ℝ)) -
          ((JloS : ℝ) * (bS : ℝ) + (deltaHiCapS : ℝ) * (certScale : ℝ)) * (150000000 * (rD : ℝ)) := by ring
      linarith only [hcast, hdiff]
    have hmg_pos : 0 < (q JloS - (q uHiS) ^ 2 - q cSqS) + (1 - q lamS) * q uHiS * q gLoS - (1 - q uHiS) * q capS := by
      have h1 : (0 : ℝ) < ((JloS : ℝ) * (certScale : ℝ) * (certScale : ℝ) - (uHiS : ℝ) * (uHiS : ℝ) * (certScale : ℝ) -
          (cSqS : ℝ) * (certScale : ℝ) * (certScale : ℝ)) + ((certScale : ℝ) - (lamS : ℝ)) * (uHiS : ℝ) * (gLoS : ℝ) -
          ((certScale : ℝ) - (uHiS : ℝ)) * (capS : ℝ) * (certScale : ℝ) := by exact_mod_cast hmgI
      unfold q
      rw [show ((JloS : ℝ) / (certScale : ℝ) - ((uHiS : ℝ) / (certScale : ℝ)) ^ 2 - (cSqS : ℝ) / (certScale : ℝ)) +
          (1 - (lamS : ℝ) / (certScale : ℝ)) * ((uHiS : ℝ) / (certScale : ℝ)) * ((gLoS : ℝ) / (certScale : ℝ)) -
          (1 - (uHiS : ℝ) / (certScale : ℝ)) * ((capS : ℝ) / (certScale : ℝ)) =
          (((JloS : ℝ) * (certScale : ℝ) * (certScale : ℝ) - (uHiS : ℝ) * (uHiS : ℝ) * (certScale : ℝ) -
            (cSqS : ℝ) * (certScale : ℝ) * (certScale : ℝ)) + ((certScale : ℝ) - (lamS : ℝ)) * (uHiS : ℝ) * (gLoS : ℝ) -
            ((certScale : ℝ) - (uHiS : ℝ)) * (capS : ℝ) * (certScale : ℝ)) /
          ((certScale : ℝ) ^ 3) by field_simp [hS.ne']]
      exact div_pos h1 (by positivity)
    linarith only [hmg_pos, hJ_ge, hc_sq_le]
  exact band_contradiction_coarse P (p := kerP) (r := r) (s_cut := s_cut) (z0 := z0)
    (a_lo := q aLoS) (g_lo := q gLoS) (g_hi := q gHiS) (u_hi := q uHiS) (b := q bS)
    (a_star := q aStarS) (excess := q exS) (sq_scale := q sqS) (R_bd := R_bd)
    (cap := q capS) (lam_c := q lamS) (phi_14 := q phi14S) (phi_in := q phiInS)
    (phi_z0 := q phiZ0S) (phi_edge := q phiEdgeS)
    hmax hcenter ha_lo hg_lo hg_hi
    kerP_len kerP_c_nn kerP_nn kerP_le1 kerP_quad kerP_s2 kerP_u_hi
    hmid_s1 hr_pos hr1 hrL hrs hBs hlam_r hlam_s hlam1 haStar_posR haStar_le
    hex_ge hsq_nnR hsq_ge hRbd_posR hRbd_ge hRbd_14 hRbd_z0 hRbd_2L hz0_225
    htr14.1 htr14.2 htrIn.1 htrIn.2 htrZ0.1 htrZ0.2 htrEdge.1 htrEdge2 h2wR_pi
    hd14_ok (div_nonneg (by exact_mod_cast hcap_nn) hS.le)
    (div_lt_div_of_pos_right (by exact_mod_cast hcap_lt) hS)
    hcap_in hcap_mid hcap_edge htrB.1 htrB.2 hr_pi hden_pos hmg

theorem coarseBand_contradiction (P : DoubledDensity) (idx : Nat) (hidx : idx < coarseBandTable.length)
    (hmax : ∀ u, T1 P ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)) u ≤
                 T1 P ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)) 0)
    (hcenter : ∫ v in Set.Icc (-((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)))
                               ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)), P.F1 v * v = 0)
    (ha_lo : q coarseBandTable[idx].2.1.1 ≤ T1 P ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)) 0)
    (hg_lo : q coarseBandTable[idx].2.1.2.1 ≤
      max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)) 0)
          (q uHiS - T1 P ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)) 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)) 0)
                 (q uHiS - T1 P ((coarseBandTable[idx].1.2.1 : ℝ) / (coarseBandTable[idx].1.2.2.1 : ℝ)) 0) ≤
      q coarseBandTable[idx].2.1.2.2.1) :
    False :=
  coarseBand_contradiction_of_ok P coarseBandTable[idx]
    (List.all_eq_true.mp coarseBandTable_cert coarseBandTable[idx] (List.getElem_mem hidx))
    hmax hcenter ha_lo hg_lo hg_hi


private lemma q_zero : q 0 = 0 := by
  unfold q; simp

private lemma q_sub (a b : Int) : q (a - b) = q a - q b := by
  unfold q; push_cast; ring

private theorem cover_dbl_slice (P : DoubledDensity) {r aLo : ℝ} {i0 i1 : Nat}
    (hmax : ∀ u, T1 P r u ≤ T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (hq1 : ∫ v in Set.Icc (-r) r, P.F2 (v + periodL0) * tauR r v ≤ ∫ v in Set.Icc (-r) r, P.F2 v * tauR r v)
    (ha_lo : aLo ≤ T1 P r 0)
    (gLoTarget gHiTarget : ℝ)
    (hg_lo : gLoTarget ≤ max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P r 0) (q uHiS - T1 P r 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P r 0) (q uHiS - T1 P r 0) ≤ gHiTarget)
    (hslice_len : i0 ≤ i1) (hi1_le : i1 < dblBandTable.length)
    (hmatch : ∀ k, (hk0 : i0 ≤ k) → (hk1 : k ≤ i1) →
      ((dblBandTable[k]'(by omega)).1.2.1 : ℝ) / ((dblBandTable[k]'(by omega)).1.2.2.1 : ℝ) = r ∧
      q (dblBandTable[k]'(by omega)).2.1.1 = aLo)
    (hcov_lo : q (dblBandTable[i0]'(by omega)).2.1.2.1 ≤ gLoTarget)
    (hcov_hi : gHiTarget ≤ q (dblBandTable[i1]'(by omega)).2.1.2.2.1)
    (hchain : ∀ k, (hk0 : i0 ≤ k) → (hk1 : k < i1) →
      q (dblBandTable[k + 1]'(by omega)).2.1.2.1 ≤ q (dblBandTable[k]'(by omega)).2.1.2.2.1) :
    False := by
  set x := max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P r 0) (q uHiS - T1 P r 0)
  have hdown : ∀ d : Nat, ∀ k : Nat, (hk0 : i0 ≤ k) → (hk1 : k ≤ i1) → i1 - k = d →
      q (dblBandTable[k]'(by omega)).2.1.2.1 ≤ x → False := by
    intro d
    induction d with
    | zero =>
      intro k hk0 hk1 hd hlo_k
      have heq : k = i1 := by omega
      subst heq
      have hm := hmatch k hk0 hk1
      exact dblBand_contradiction P k (by omega)
        (by rw [hm.1]; exact hmax) (by rw [hm.1]; exact hcenter) (by rw [hm.1]; exact hq1)
        (by rw [hm.1, hm.2]; exact ha_lo) (by rw [hm.1]; exact hlo_k) (by rw [hm.1]; exact le_trans hg_hi hcov_hi)
    | succ d ih =>
      intro k hk0 hk1 hd hlo_k
      have hk_lt : k < dblBandTable.length := by omega
      have hm := hmatch k hk0 hk1
      by_cases hx_le : x ≤ q (dblBandTable[k]'hk_lt).2.1.2.2.1
      · exact dblBand_contradiction P k hk_lt
          (by rw [hm.1]; exact hmax) (by rw [hm.1]; exact hcenter) (by rw [hm.1]; exact hq1)
          (by rw [hm.1, hm.2]; exact ha_lo) (by rw [hm.1]; exact hlo_k) (by rw [hm.1]; exact hx_le)
      · push Not at hx_le
        have hch := hchain k hk0 (by omega)
        exact ih (k + 1) (by omega) (by omega) (by omega) (by linarith)
  exact hdown (i1 - i0) i0 le_rfl hslice_len rfl (le_trans hcov_lo hg_lo)

private theorem cover_coarse_slice (P : DoubledDensity) {r aLo : ℝ} {i0 i1 : Nat}
    (hmax : ∀ u, T1 P r u ≤ T1 P r 0)
    (hcenter : ∫ v in Set.Icc (-r) r, P.F1 v * v = 0)
    (ha_lo : aLo ≤ T1 P r 0)
    (gLoTarget gHiTarget : ℝ)
    (hg_lo : gLoTarget ≤ max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P r 0) (q uHiS - T1 P r 0))
    (hg_hi : max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P r 0) (q uHiS - T1 P r 0) ≤ gHiTarget)
    (hslice_len : i0 ≤ i1) (hi1_le : i1 < coarseBandTable.length)
    (hmatch : ∀ k, (hk0 : i0 ≤ k) → (hk1 : k ≤ i1) →
      ((coarseBandTable[k]'(by omega)).1.2.1 : ℝ) / ((coarseBandTable[k]'(by omega)).1.2.2.1 : ℝ) = r ∧
      q (coarseBandTable[k]'(by omega)).2.1.1 = aLo)
    (hcov_lo : q (coarseBandTable[i0]'(by omega)).2.1.2.1 ≤ gLoTarget)
    (hcov_hi : gHiTarget ≤ q (coarseBandTable[i1]'(by omega)).2.1.2.2.1)
    (hchain : ∀ k, (hk0 : i0 ≤ k) → (hk1 : k < i1) →
      q (coarseBandTable[k + 1]'(by omega)).2.1.2.1 ≤ q (coarseBandTable[k]'(by omega)).2.1.2.2.1) :
    False := by
  set x := max ((∫ v in periodDom, P.F1 v * trigKernel kerP v) - T1 P r 0) (q uHiS - T1 P r 0)
  have hdown : ∀ d : Nat, ∀ k : Nat, (hk0 : i0 ≤ k) → (hk1 : k ≤ i1) → i1 - k = d →
      q (coarseBandTable[k]'(by omega)).2.1.2.1 ≤ x → False := by
    intro d
    induction d with
    | zero =>
      intro k hk0 hk1 hd hlo_k
      have heq : k = i1 := by omega
      subst heq
      have hm := hmatch k hk0 hk1
      exact coarseBand_contradiction P k (by omega)
        (by rw [hm.1]; exact hmax) (by rw [hm.1]; exact hcenter)
        (by rw [hm.1, hm.2]; exact ha_lo) (by rw [hm.1]; exact hlo_k) (by rw [hm.1]; exact le_trans hg_hi hcov_hi)
    | succ d ih =>
      intro k hk0 hk1 hd hlo_k
      have hk_lt : k < coarseBandTable.length := by omega
      have hm := hmatch k hk0 hk1
      by_cases hx_le : x ≤ q (coarseBandTable[k]'hk_lt).2.1.2.2.1
      · exact coarseBand_contradiction P k hk_lt
          (by rw [hm.1]; exact hmax) (by rw [hm.1]; exact hcenter)
          (by rw [hm.1, hm.2]; exact ha_lo) (by rw [hm.1]; exact hlo_k) (by rw [hm.1]; exact hx_le)
      · push Not at hx_le
        have hch := hchain k hk0 (by omega)
        exact ih (k + 1) (by omega) (by omega) (by omega) (by linarith)
  exact hdown (i1 - i0) i0 le_rfl hslice_len rfl (le_trans hcov_lo hg_lo)

private theorem dbl_slice_meta (i0 i1 : Nat) (rN rD aLoS gLoBoundS gHiBoundS : Int)
    (h01 : i0 ≤ i1) (h1l : i1 < dblBandTable.length)
    (hok : decide ((dblBandTable.getD i0 (dblBandTable[0]'(by omega))).2.1.2.1 ≤ gLoBoundS) &&
      decide (gHiBoundS ≤ (dblBandTable.getD i1 (dblBandTable[0]'(by omega))).2.1.2.2.1) &&
      ((List.range (i1 - i0 + 1)).all fun j =>
        let b := dblBandTable.getD (i0 + j) (dblBandTable[0]'(by omega))
        decide (b.1.2.1 == rN) && decide (b.1.2.2.1 == rD) && decide (b.2.1.1 == aLoS)) &&
      ((List.range (i1 - i0)).all fun j =>
        let b1 := dblBandTable.getD (i0 + j) (dblBandTable[0]'(by omega))
        let b2 := dblBandTable.getD (i0 + j + 1) (dblBandTable[0]'(by omega))
        decide (b2.2.1.2.1 ≤ b1.2.1.2.2.1)) = true) :
    (∀ k, (hk0 : i0 ≤ k) → (hk1 : k ≤ i1) →
      ((dblBandTable[k]'(by omega)).1.2.1 : ℝ) / ((dblBandTable[k]'(by omega)).1.2.2.1 : ℝ) = (rN : ℝ) / (rD : ℝ) ∧
      q (dblBandTable[k]'(by omega)).2.1.1 = q aLoS) ∧
    (∀ k, (hk0 : i0 ≤ k) → (hk1 : k < i1) →
      q (dblBandTable[k + 1]'(by omega)).2.1.2.1 ≤ q (dblBandTable[k]'(by omega)).2.1.2.2.1) ∧
    q (dblBandTable[i0]'(by omega)).2.1.2.1 ≤ q gLoBoundS ∧
    q gHiBoundS ≤ q (dblBandTable[i1]'(by omega)).2.1.2.2.1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlo, hhi⟩, hm⟩, hch⟩ := hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk0 hk1
    have h := List.all_eq_true.mp hm (k - i0) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, show i0 + (k - i0) = k by omega] at h
    have hget : dblBandTable.getD k (dblBandTable[0]'(by omega)) = dblBandTable[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget] at h
    rw [h.1.1, h.1.2, h.2]; exact ⟨rfl, rfl⟩
  · intro k hk0 hk1
    have h := List.all_eq_true.mp hch (k - i0) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show i0 + (k - i0) = k by omega] at h
    have hget1 : dblBandTable.getD k (dblBandTable[0]'(by omega)) = dblBandTable[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hget2 : dblBandTable.getD (k + 1) (dblBandTable[0]'(by omega)) = dblBandTable[k + 1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget1, hget2] at h
    unfold q; exact div_le_div_of_nonneg_right (by exact_mod_cast h) certScale_pos.le
  · have hget0 : dblBandTable.getD i0 (dblBandTable[0]'(by omega)) = dblBandTable[i0]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget0] at hlo
    unfold q; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) certScale_pos.le
  · have hget1 : dblBandTable.getD i1 (dblBandTable[0]'(by omega)) = dblBandTable[i1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget1] at hhi
    unfold q; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) certScale_pos.le

private theorem coarse_slice_meta (i0 i1 : Nat) (rN rD aLoS gLoBoundS gHiBoundS : Int)
    (h01 : i0 ≤ i1) (h1l : i1 < coarseBandTable.length)
    (hok : decide ((coarseBandTable.getD i0 (coarseBandTable[0]'(by omega))).2.1.2.1 ≤ gLoBoundS) &&
      decide (gHiBoundS ≤ (coarseBandTable.getD i1 (coarseBandTable[0]'(by omega))).2.1.2.2.1) &&
      ((List.range (i1 - i0 + 1)).all fun j =>
        let b := coarseBandTable.getD (i0 + j) (coarseBandTable[0]'(by omega))
        decide (b.1.2.1 == rN) && decide (b.1.2.2.1 == rD) && decide (b.2.1.1 == aLoS)) &&
      ((List.range (i1 - i0)).all fun j =>
        let b1 := coarseBandTable.getD (i0 + j) (coarseBandTable[0]'(by omega))
        let b2 := coarseBandTable.getD (i0 + j + 1) (coarseBandTable[0]'(by omega))
        decide (b2.2.1.2.1 ≤ b1.2.1.2.2.1)) = true) :
    (∀ k, (hk0 : i0 ≤ k) → (hk1 : k ≤ i1) →
      ((coarseBandTable[k]'(by omega)).1.2.1 : ℝ) / ((coarseBandTable[k]'(by omega)).1.2.2.1 : ℝ) = (rN : ℝ) / (rD : ℝ) ∧
      q (coarseBandTable[k]'(by omega)).2.1.1 = q aLoS) ∧
    (∀ k, (hk0 : i0 ≤ k) → (hk1 : k < i1) →
      q (coarseBandTable[k + 1]'(by omega)).2.1.2.1 ≤ q (coarseBandTable[k]'(by omega)).2.1.2.2.1) ∧
    q (coarseBandTable[i0]'(by omega)).2.1.2.1 ≤ q gLoBoundS ∧
    q gHiBoundS ≤ q (coarseBandTable[i1]'(by omega)).2.1.2.2.1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlo, hhi⟩, hm⟩, hch⟩ := hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk0 hk1
    have h := List.all_eq_true.mp hm (k - i0) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, show i0 + (k - i0) = k by omega] at h
    have hget : coarseBandTable.getD k (coarseBandTable[0]'(by omega)) = coarseBandTable[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget] at h
    rw [h.1.1, h.1.2, h.2]; exact ⟨rfl, rfl⟩
  · intro k hk0 hk1
    have h := List.all_eq_true.mp hch (k - i0) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show i0 + (k - i0) = k by omega] at h
    have hget1 : coarseBandTable.getD k (coarseBandTable[0]'(by omega)) = coarseBandTable[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hget2 : coarseBandTable.getD (k + 1) (coarseBandTable[0]'(by omega)) = coarseBandTable[k + 1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget1, hget2] at h
    unfold q; exact div_le_div_of_nonneg_right (by exact_mod_cast h) certScale_pos.le
  · have hget0 : coarseBandTable.getD i0 (coarseBandTable[0]'(by omega)) = coarseBandTable[i0]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget0] at hlo
    unfold q; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) certScale_pos.le
  · have hget1 : coarseBandTable.getD i1 (coarseBandTable[0]'(by omega)) = coarseBandTable[i1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget1] at hhi
    unfold q; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) certScale_pos.le

private theorem step_dbl_peak_lt (P : DoubledDensity) {rN rD aLoS gLoBoundS : Int} {i0 i1 : Nat}
    (hr : 0 < (rN : ℝ) / (rD : ℝ)) (hrL4 : (rN : ℝ) / (rD : ℝ) < periodL0 / 4)
    (h01 : i0 ≤ i1) (h1l : i1 < dblBandTable.length)
    (hmeta :
      (∀ k, (hk0 : i0 ≤ k) → (hk1 : k ≤ i1) →
        ((dblBandTable[k]'(by omega)).1.2.1 : ℝ) / ((dblBandTable[k]'(by omega)).1.2.2.1 : ℝ) = (rN : ℝ) / (rD : ℝ) ∧
        q (dblBandTable[k]'(by omega)).2.1.1 = q aLoS) ∧
      (∀ k, (hk0 : i0 ≤ k) → (hk1 : k < i1) →
        q (dblBandTable[k + 1]'(by omega)).2.1.2.1 ≤ q (dblBandTable[k]'(by omega)).2.1.2.2.1) ∧
      q (dblBandTable[i0]'(by omega)).2.1.2.1 ≤ q gLoBoundS ∧
      q (UCapS - aLoS) ≤ q (dblBandTable[i1]'(by omega)).2.1.2.2.1)
    (hg_lo_of_c : ∀ c : ℝ, q gLoBoundS ≤
      max ((∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v) - T1 (P.shift c) ((rN : ℝ) / (rD : ℝ)) 0)
          (q uHiS - T1 (P.shift c) ((rN : ℝ) / (rD : ℝ)) 0)) :
    ∀ u : ℝ, T1 P ((rN : ℝ) / (rD : ℝ)) u < q aLoS := by
  intro u; by_contra hge; push Not at hge
  obtain ⟨c, hmax, hcenter, hq1⟩ := exists_centered_peak P hr hrL4
  have ha_ge : q aLoS ≤ T1 (P.shift c) ((rN : ℝ) / (rD : ℝ)) 0 := by
    have h1 := hmax (u - c); rw [T1_shift, sub_add_cancel] at h1; linarith
  have hM_le : ∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v ≤ q UCapS := by
    simpa [sub_zero] using kerP_M_le_U (P.shift c) 0
  have hu_le : q uHiS ≤ q UCapS := by
    have hmul := mul_nonneg (kerP_c_nn 1) (cap_bound_at 1 (by omega) (by omega)).1
    linarith only [kerP_U, hmul]
  have hg_hi : max ((∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v) - T1 (P.shift c) ((rN : ℝ) / (rD : ℝ)) 0)
                   (q uHiS - T1 (P.shift c) ((rN : ℝ) / (rD : ℝ)) 0) ≤ q UCapS - q aLoS :=
    max_le (by linarith) (by linarith)
  have hcov_hi : q UCapS - q aLoS ≤ q (dblBandTable[i1]'(by omega)).2.1.2.2.1 := by
    rw [← q_sub]; exact hmeta.2.2.2
  exact cover_dbl_slice (P.shift c) hmax hcenter hq1 ha_ge (q gLoBoundS) (q UCapS - q aLoS)
    (hg_lo_of_c c) hg_hi h01 h1l hmeta.1 hmeta.2.2.1 hcov_hi hmeta.2.1

theorem doubled_density_false (P : DoubledDensity) : False := by
  have hL := periodL0_bracket.1
  have hstep1 : ∀ u : ℝ, T1 P ((230 : ℝ) / 10000) u < q 398000000000 :=
    step_dbl_peak_lt P (rN := 230) (rD := 10000) (aLoS := 398000000000) (gLoBoundS := 0) (i0 := 0) (i1 := 6)
      (by norm_num) (by linarith) (by decide) (by decide +kernel)
      (dbl_slice_meta 0 6 230 10000 398000000000 0 (UCapS - 398000000000) (by decide) (by decide +kernel) (by decide +kernel))
      (fun c => by
        rw [q_zero]
        exact le_trans (gap_variance_bound (P.shift c) (by norm_num) (by linarith) (by unfold paramB; norm_num) kerP_nn kerP_quad).2.1 (le_max_left _ _))
  have hstep2 : ∀ u : ℝ, T1 P ((205 : ℝ) / 10000) u < q 391000000000 :=
    step_dbl_peak_lt P (rN := 205) (rD := 10000) (aLoS := 391000000000) (gLoBoundS := uHiS - 398000000000) (i0 := 7) (i1 := 8)
      (by norm_num) (by linarith) (by decide) (by decide +kernel)
      (dbl_slice_meta 7 8 205 10000 391000000000 (uHiS - 398000000000) (UCapS - 391000000000) (by decide) (by decide +kernel) (by decide +kernel))
      (fun c => by
        rw [q_sub]
        have h1 : T1 (P.shift c) ((205 : ℝ) / 10000) 0 ≤ T1 (P.shift c) ((230 : ℝ) / 10000) 0 :=
          T1_mono_r (P.shift c) (by norm_num) (by norm_num) 0
        have h2 : T1 (P.shift c) ((230 : ℝ) / 10000) 0 < q 398000000000 := by
          rw [T1_shift, zero_add]; exact hstep1 c
        exact le_trans (by linarith [h1, h2]) (le_max_right _ _))
  have hstep3 : ∀ u : ℝ, T1 P ((180 : ℝ) / 10000) u < q 381000000000 :=
    step_dbl_peak_lt P (rN := 180) (rD := 10000) (aLoS := 381000000000) (gLoBoundS := uHiS - 391000000000) (i0 := 9) (i1 := 10)
      (by norm_num) (by linarith) (by decide) (by decide +kernel)
      (dbl_slice_meta 9 10 180 10000 381000000000 (uHiS - 391000000000) (UCapS - 381000000000) (by decide) (by decide +kernel) (by decide +kernel))
      (fun c => by
        rw [q_sub]
        have h1 : T1 (P.shift c) ((180 : ℝ) / 10000) 0 ≤ T1 (P.shift c) ((205 : ℝ) / 10000) 0 :=
          T1_mono_r (P.shift c) (by norm_num) (by norm_num) 0
        have h2 : T1 (P.shift c) ((205 : ℝ) / 10000) 0 < q 391000000000 := by
          rw [T1_shift, zero_add]; exact hstep2 c
        exact le_trans (by linarith [h1, h2]) (le_max_right _ _))
  have hstep4 : ∀ u : ℝ, T1 P ((160 : ℝ) / 10000) u < q 372000000000 :=
    step_dbl_peak_lt P (rN := 160) (rD := 10000) (aLoS := 372000000000) (gLoBoundS := uHiS - 381000000000) (i0 := 11) (i1 := 11)
      (by norm_num) (by linarith) (by decide) (by decide +kernel)
      (dbl_slice_meta 11 11 160 10000 372000000000 (uHiS - 381000000000) (UCapS - 372000000000) (by decide) (by decide +kernel) (by decide +kernel))
      (fun c => by
        rw [q_sub]
        have h1 : T1 (P.shift c) ((160 : ℝ) / 10000) 0 ≤ T1 (P.shift c) ((180 : ℝ) / 10000) 0 :=
          T1_mono_r (P.shift c) (by norm_num) (by norm_num) 0
        have h2 : T1 (P.shift c) ((180 : ℝ) / 10000) 0 < q 381000000000 := by
          rw [T1_shift, zero_add]; exact hstep3 c
        exact le_trans (by linarith [h1, h2]) (le_max_right _ _))
  have hstep5 : ∀ u : ℝ, T1 P ((150 : ℝ) / 10000) u < q 349000000000 :=
    step_dbl_peak_lt P (rN := 150) (rD := 10000) (aLoS := 349000000000) (gLoBoundS := uHiS - 372000000000) (i0 := 12) (i1 := 14)
      (by norm_num) (by linarith) (by decide) (by decide +kernel)
      (dbl_slice_meta 12 14 150 10000 349000000000 (uHiS - 372000000000) (UCapS - 349000000000) (by decide) (by decide +kernel) (by decide +kernel))
      (fun c => by
        rw [q_sub]
        have h1 : T1 (P.shift c) ((150 : ℝ) / 10000) 0 ≤ T1 (P.shift c) ((160 : ℝ) / 10000) 0 :=
          T1_mono_r (P.shift c) (by norm_num) (by norm_num) 0
        have h2 : T1 (P.shift c) ((160 : ℝ) / 10000) 0 < q 372000000000 := by
          rw [T1_shift, zero_add]; exact hstep4 c
        exact le_trans (by linarith [h1, h2]) (le_max_right _ _))
  have hstep6 : ∀ u : ℝ, T1 P ((150 : ℝ) / 10000) u < q 324000000000 := by
    intro u; by_contra hge; push Not at hge
    obtain ⟨c, hmax, hcenter, _⟩ := exists_centered_peak P (r := (150 : ℝ) / 10000) (by norm_num) (by linarith)
    have ha_ge : q 324000000000 ≤ T1 (P.shift c) ((150 : ℝ) / 10000) 0 := by
      have h1 := hmax (u - c); rw [T1_shift, sub_add_cancel] at h1; linarith
    have hM_le : ∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v ≤ q UCapS := by
      simpa [sub_zero] using kerP_M_le_U (P.shift c) 0
    have hu_le : q uHiS ≤ q UCapS := by
      have hmul := mul_nonneg (kerP_c_nn 1) (cap_bound_at 1 (by omega) (by omega)).1
      linarith only [kerP_U, hmul]
    have hg_lo : q uHiS - q 349000000000 ≤
        max ((∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v) - T1 (P.shift c) ((150 : ℝ) / 10000) 0)
            (q uHiS - T1 (P.shift c) ((150 : ℝ) / 10000) 0) := by
      have h1 : T1 (P.shift c) ((150 : ℝ) / 10000) 0 < q 349000000000 := by
        rw [T1_shift, zero_add]; exact hstep5 c
      exact le_trans (by linarith) (le_max_right _ _)
    have hg_hi : max ((∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v) - T1 (P.shift c) ((150 : ℝ) / 10000) 0)
                     (q uHiS - T1 (P.shift c) ((150 : ℝ) / 10000) 0) ≤ q UCapS - q 324000000000 :=
      max_le (by linarith) (by linarith)
    have hmeta := coarse_slice_meta 0 2 150 10000 324000000000 (uHiS - 349000000000) (UCapS - 324000000000) (by decide) (by decide +kernel) (by decide +kernel)
    exact cover_coarse_slice (P.shift c) hmax hcenter ha_ge (q uHiS - q 349000000000) (q UCapS - q 324000000000)
      hg_lo hg_hi (by decide) (by decide +kernel) hmeta.1
      (by rw [← q_sub]; exact hmeta.2.2.1)
      (by rw [← q_sub]; exact hmeta.2.2.2) hmeta.2.1
  obtain ⟨c, hmax, hcenter, _⟩ := exists_centered_peak P (r := (136 : ℝ) / 10000) (by norm_num) (by linarith)
  have htrB6 := checkTrigLookup_sound_0 (tid := 43) (zN := 136) (zD := 10000) (valS := 1867072902) (by decide +kernel)
  have hJ_lo : q 165000000000 ≤ T1 (P.shift c) ((136 : ℝ) / 10000) 0 := by
    have hpk := peak_ge_J (P.shift c) (r := (136 : ℝ) / 10000) (b := q 1867072902)
      (by norm_num) (by norm_num) (by linarith) htrB6.1 htrB6.2
      (by unfold freqX0; linarith [Real.pi_gt_three]) hmax
    have hd_le : deltaHi / q 1867072902 ≤ q deltaHiCapS / q 1867072902 :=
      div_le_div_of_nonneg_right deltaHi_hi htrB6.1.le
    have hnum : q 165000000000 ≤ 1 - 2 * targetM + (4 / 3 : ℝ) * targetM * ((136 : ℝ) / 10000) - q deltaHiCapS / q 1867072902 := by
      unfold q targetM deltaHiCapS certScale; norm_num
    linarith
  have hM_le : ∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v ≤ q UCapS := by
    simpa [sub_zero] using kerP_M_le_U (P.shift c) 0
  have hu_le : q uHiS ≤ q UCapS := by
    have hmul := mul_nonneg (kerP_c_nn 1) (cap_bound_at 1 (by omega) (by omega)).1
    linarith only [kerP_U, hmul]
  have hg_lo : q uHiS - q 324000000000 ≤
      max ((∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v) - T1 (P.shift c) ((136 : ℝ) / 10000) 0)
          (q uHiS - T1 (P.shift c) ((136 : ℝ) / 10000) 0) := by
    have h1 : T1 (P.shift c) ((136 : ℝ) / 10000) 0 ≤ T1 (P.shift c) ((150 : ℝ) / 10000) 0 :=
      T1_mono_r (P.shift c) (by norm_num) (by norm_num) 0
    have h2 : T1 (P.shift c) ((150 : ℝ) / 10000) 0 < q 324000000000 := by
      rw [T1_shift, zero_add]; exact hstep6 c
    exact le_trans (by linarith [h1, h2]) (le_max_right _ _)
  have hg_hi : max ((∫ v in periodDom, (P.shift c).F1 v * trigKernel kerP v) - T1 (P.shift c) ((136 : ℝ) / 10000) 0)
                   (q uHiS - T1 (P.shift c) ((136 : ℝ) / 10000) 0) ≤ q UCapS - q 165000000000 :=
    max_le (by linarith) (by linarith)
  have hmeta := coarse_slice_meta 3 12 136 10000 165000000000 (uHiS - 324000000000) (UCapS - 165000000000) (by decide) (by decide +kernel) (by decide +kernel)
  exact cover_coarse_slice (P.shift c) hmax hcenter hJ_lo (q uHiS - q 324000000000) (q UCapS - q 165000000000)
    hg_lo hg_hi (by decide) (by decide +kernel) hmeta.1
    (by rw [← q_sub]; exact hmeta.2.2.1)
    (by rw [← q_sub]; exact hmeta.2.2.2) hmeta.2.1

end AutocorrelationC1c
