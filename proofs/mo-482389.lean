import OMAStatements.S_mo_482389
import Mathlib

namespace Mo482389Proof

open MeasureTheory Set Filter
open scoped Topology

open OMA.S_mo_482389

private lemma unitMeasure_isFinite : IsFiniteMeasure unitMeasure :=
  ⟨by simp [unitMeasure, Real.volume_Ioo]⟩

private lemma unitMeasure_univ : unitMeasure Set.univ = 1 := by
  simp [unitMeasure, Real.volume_Ioo]

private lemma unitMeasure_eq_restrict_Ico :
    unitMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ico

private lemma ae_mem_Ico_unitMeasure : ∀ᵐ t ∂unitMeasure, t ∈ Set.Ico (0 : ℝ) 1 := by
  rw [unitMeasure_eq_restrict_Ico]
  exact ae_restrict_mem measurableSet_Ico

private lemma ae_mem_Ioo_unitMeasure : ∀ᵐ t ∂unitMeasure, t ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private lemma rademacherFun_measurable (n : ℕ) : Measurable (rademacherFun n) :=
  (measurable_of_countable (fun k : ℕ => (-1 : ℝ) ^ k)).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

private lemma rademacherFun_abs (n : ℕ) (t : ℝ) : |rademacherFun n t| = 1 := by
  simp [rademacherFun]

private lemma rademacherFun_norm (n : ℕ) (t : ℝ) : ‖rademacherFun n t‖ = 1 := by
  simp [rademacherFun]

private lemma rademacherFun_sq (n : ℕ) (t : ℝ) :
    rademacherFun n t * rademacherFun n t = 1 := by
  simp [rademacherFun, ← pow_add, ← two_mul, pow_mul]

private lemma rademacherFun_ne_zero (n : ℕ) (t : ℝ) : rademacherFun n t ≠ 0 := by
  simp [rademacherFun]

private lemma rademacherLp_coeFn (n : ℕ) :
    (rademacherLp n : ℝ → ℝ) =ᵐ[unitMeasure] rademacherFun n :=
  MemLp.coeFn_toLp _

private lemma witness_mem : rademacherLp 0 + rademacherLp 1 ∈ rademacherSpan := by
  have h0 : rademacherLp 0 ∈ rademacherSpan :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, rfl⟩)
  have h1 : rademacherLp 1 ∈ rademacherSpan :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, rfl⟩)
  exact rademacherSpan.add_mem h0 h1

private lemma witness_ae_eq :
    ((rademacherLp 0 + rademacherLp 1 : Lp ℝ 1 unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
      (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ => (2 : ℝ)) := by
  have hadd := Lp.coeFn_add (rademacherLp 0) (rademacherLp 1)
  have h0 := rademacherLp_coeFn 0
  have h1 := rademacherLp_coeFn 1
  have hne_half : ∀ᵐ t ∂unitMeasure, t ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ t ≠ (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} := by ext t; simp
    rw [hsub, unitMeasure, Measure.restrict_apply (measurableSet_singleton (1 / 2 : ℝ))]
    exact measure_mono_null Set.inter_subset_left (by simp)
  filter_upwards [hadd, h0, h1, ae_mem_Ioo_unitMeasure, hne_half] with t htadd ht0 ht1 htoo hthalf
  simp only [Pi.add_apply] at htadd
  rw [htadd, ht0, ht1]
  have hf0 : ⌊(2 : ℝ) ^ 0 * t⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    simpa using htoo.2
  rcases lt_or_gt_of_ne hthalf with hlt | hgt
  · have hf1 : ⌊(2 : ℝ) ^ 1 * t⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]
      linarith
    have hmem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨htoo.1, hlt⟩
    rw [rademacherFun, rademacherFun, hf0, hf1, Set.indicator_of_mem hmem]
    norm_num
  · have hf1 : ⌊(2 : ℝ) ^ 1 * t⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith [htoo.1])]
      push_cast
      constructor <;> linarith [htoo.2]
    have hnot : t ∉ Set.Ioo (0 : ℝ) (1 / 2) := fun h => by linarith [h.2]
    rw [rademacherFun, rademacherFun, hf0, hf1, Set.indicator_of_notMem hnot]
    norm_num

private lemma unitMeasure_Ioo_half :
    unitMeasure (Set.Ioo (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [unitMeasure, Measure.restrict_apply measurableSet_Ioo]
  have hinter : Set.Ioo (0 : ℝ) (1 / 2) ∩ Set.Ioo 0 1 = Set.Ioo 0 (1 / 2) :=
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (by norm_num))
  rw [hinter, Real.volume_Ioo]
  norm_num

private lemma witness_norm : ‖rademacherLp 0 + rademacherLp 1‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  have hcongr : (fun t => ‖((rademacherLp 0 + rademacherLp 1 : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t‖)
      =ᵐ[unitMeasure] fun t => (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ => (2 : ℝ)) t := by
    filter_upwards [witness_ae_eq] with t ht
    rw [ht]
    by_cases h : t ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem h]; norm_num
    · rw [Set.indicator_of_notMem h]; norm_num
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul, Measure.real, unitMeasure_Ioo_half, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma witness_supportMeasure :
    supportMeasure (rademacherLp 0 + rademacherLp 1) = (1 / 2 : ℝ) := by
  unfold supportMeasure
  have hset : ({t : ℝ | ((rademacherLp 0 + rademacherLp 1 : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t ≠ 0} : Set ℝ)
      =ᵐ[unitMeasure] Set.Ioo (0 : ℝ) (1 / 2) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (ae_iff.mp witness_ae_eq)
      intro t ⟨hne, hnot⟩ heq
      exact hne (by rw [heq, Set.indicator_of_notMem hnot])
    · refine measure_mono_null ?_ (ae_iff.mp witness_ae_eq)
      intro t ⟨hmem, hnot⟩ heq
      apply hnot
      show ((rademacherLp 0 + rademacherLp 1 : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t ≠ 0
      rw [heq, Set.indicator_of_mem hmem]
      norm_num
  rw [Measure.real, measure_congr hset, unitMeasure_Ioo_half, ENNReal.toReal_ofReal (by norm_num)]

/-- Dyadic half-open interval `[q / 2^k, (q + 1) / 2^k)`. -/
private noncomputable def dyadicIco (k q : ℕ) : Set ℝ :=
  Set.Ico ((q : ℝ) / (2 : ℝ) ^ k) (((q : ℝ) + 1) / (2 : ℝ) ^ k)

/-- Bit-flip involution on `[0, 1)` swapping even and odd dyadic intervals of length `2^(-k)`. -/
private noncomputable def flip (k : ℕ) (t : ℝ) : ℝ :=
  if Even ⌊(2 : ℝ) ^ k * t⌋₊ then t + ((2 : ℝ) ^ k)⁻¹ else t - ((2 : ℝ) ^ k)⁻¹

private lemma flip_measurable (k : ℕ) : Measurable (flip k) := by
  unfold flip
  have hset : MeasurableSet {t : ℝ | Even ⌊(2 : ℝ) ^ k * t⌋₊} :=
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
      (MeasurableSet.of_discrete (s := {q : ℕ | Even q}))
  exact Measurable.ite hset (measurable_id.add measurable_const) (measurable_id.sub measurable_const)

private lemma floor_eq_of_mem_dyadicIco (k q : ℕ) {t : ℝ} (ht : t ∈ dyadicIco k q) :
    ⌊(2 : ℝ) ^ k * t⌋₊ = q := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [dyadicIco, Set.mem_Ico] at ht
  have h1 : (q : ℝ) ≤ (2 : ℝ) ^ k * t := by
    have := (div_le_iff₀ hpos).mp ht.1
    linarith
  have h2 : (2 : ℝ) ^ k * t < (q : ℝ) + 1 := by
    have := (lt_div_iff₀ hpos).mp ht.2
    linarith
  exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) q])).mpr ⟨h1, h2⟩

private lemma flip_eq_add_of_even_dyadic (k j : ℕ) {t : ℝ} (ht : t ∈ dyadicIco k (2 * j)) :
    flip k t = t + ((2 : ℝ) ^ k)⁻¹ := by
  unfold flip
  rw [floor_eq_of_mem_dyadicIco k (2 * j) ht]
  simp

private lemma flip_eq_sub_of_odd_dyadic (k j : ℕ) {t : ℝ} (ht : t ∈ dyadicIco k (2 * j + 1)) :
    flip k t = t - ((2 : ℝ) ^ k)⁻¹ := by
  unfold flip
  rw [floor_eq_of_mem_dyadicIco k (2 * j + 1) ht]
  have hnot : ¬ Even (2 * j + 1) := by
    rw [Nat.even_iff]
    omega
  simp [hnot]

private lemma add_mem_dyadic_odd_iff (k j : ℕ) (t : ℝ) :
    t ∈ dyadicIco k (2 * j) ↔ t + ((2 : ℝ) ^ k)⁻¹ ∈ dyadicIco k (2 * j + 1) := by
  simp only [dyadicIco, Set.mem_Ico, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt hpos
  constructor <;> intro ⟨h1, h2⟩ <;> constructor
  · have : (2 * (j : ℝ) + 1) / (2 : ℝ) ^ k = (2 * (j : ℝ)) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
      field_simp
    linarith
  · have : (2 * (j : ℝ) + 1 + 1) / (2 : ℝ) ^ k = (2 * (j : ℝ) + 1) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
      field_simp
    linarith
  · have : (2 * (j : ℝ) + 1) / (2 : ℝ) ^ k = (2 * (j : ℝ)) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
      field_simp
    linarith
  · have : (2 * (j : ℝ) + 1 + 1) / (2 : ℝ) ^ k = (2 * (j : ℝ) + 1) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
      field_simp
    linarith

private lemma sub_mem_dyadic_even_iff (k j : ℕ) (t : ℝ) :
    t ∈ dyadicIco k (2 * j + 1) ↔ t - ((2 : ℝ) ^ k)⁻¹ ∈ dyadicIco k (2 * j) := by
  have h := add_mem_dyadic_odd_iff k j (t - ((2 : ℝ) ^ k)⁻¹)
  simpa using h.symm

private lemma dyadicIco_subset_Ico (k q : ℕ) (hq : q < 2 ^ k) :
    dyadicIco k q ⊆ Set.Ico (0 : ℝ) 1 := by
  intro t ht
  rw [dyadicIco, Set.mem_Ico] at ht
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hq1 : ((q : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    have : (q + 1 : ℕ) ≤ 2 ^ k := hq
    exact_mod_cast this
  refine ⟨le_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
  exact (div_le_one hpos).mpr hq1

private lemma Ico_eq_biUnion_dyadic (k : ℕ) :
    Set.Ico (0 : ℝ) 1 = ⋃ q ∈ Finset.range (2 ^ k), dyadicIco k q := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_range]
  constructor
  · intro ht
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hnn : 0 ≤ (2 : ℝ) ^ k * t := mul_nonneg (le_of_lt hpos) ht.1
    refine ⟨⌊(2 : ℝ) ^ k * t⌋₊, ?_, ?_⟩
    · have hlt : (2 : ℝ) ^ k * t < ((2 ^ k : ℕ) : ℝ) := by
        push_cast
        nlinarith [ht.2]
      exact (Nat.floor_lt hnn).mpr hlt
    · rw [dyadicIco, Set.mem_Ico]
      constructor
      · exact (div_le_iff₀ hpos).mpr (by have := Nat.floor_le hnn; linarith)
      · exact (lt_div_iff₀ hpos).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _)
  · rintro ⟨q, hq, ht⟩
    exact dyadicIco_subset_Ico k q hq ht

private lemma Ico_eq_biUnion_dyadic_pairs {k : ℕ} (hk : 1 ≤ k) :
    Set.Ico (0 : ℝ) 1 =
      ⋃ j ∈ Finset.range (2 ^ (k - 1)), (dyadicIco k (2 * j) ∪ dyadicIco k (2 * j + 1)) := by
  rw [Ico_eq_biUnion_dyadic k]
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  ext t
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
  constructor
  · rintro ⟨q, hq, ht⟩
    refine ⟨q / 2, by omega, ?_⟩
    rcases Nat.even_or_odd' q with ⟨j, rfl | rfl⟩
    · left; simpa [show 2 * j / 2 = j by omega] using ht
    · right; simpa [show (2 * j + 1) / 2 = j by omega] using ht
  · rintro ⟨j, hj, ht | ht⟩
    · exact ⟨2 * j, by omega, ht⟩
    · exact ⟨2 * j + 1, by omega, ht⟩

private lemma pairwiseDisjoint_dyadic_pairs (k : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (2 ^ (k - 1))) : Set ℕ)
      (fun j => dyadicIco k (2 * j) ∪ dyadicIco k (2 * j + 1)) := by
  intro a ha b hb hab
  rw [Function.onFun, Set.disjoint_left]
  intro t hta htb
  rcases hta with hta | hta <;> rcases htb with htb | htb
  · have := (floor_eq_of_mem_dyadicIco k (2 * a) hta).symm.trans (floor_eq_of_mem_dyadicIco k (2 * b) htb)
    omega
  · have := (floor_eq_of_mem_dyadicIco k (2 * a) hta).symm.trans (floor_eq_of_mem_dyadicIco k (2 * b + 1) htb)
    omega
  · have := (floor_eq_of_mem_dyadicIco k (2 * a + 1) hta).symm.trans (floor_eq_of_mem_dyadicIco k (2 * b) htb)
    omega
  · have := (floor_eq_of_mem_dyadicIco k (2 * a + 1) hta).symm.trans (floor_eq_of_mem_dyadicIco k (2 * b + 1) htb)
    omega

private lemma flip_preimage_inter_even (k j : ℕ) (s : Set ℝ) :
    flip k ⁻¹' s ∩ dyadicIco k (2 * j) =
      (fun t => t + ((2 : ℝ) ^ k)⁻¹) ⁻¹' (s ∩ dyadicIco k (2 * j + 1)) := by
  ext t
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hts, ht⟩
    rw [flip_eq_add_of_even_dyadic k j ht] at hts
    exact ⟨hts, (add_mem_dyadic_odd_iff k j t).mp ht⟩
  · rintro ⟨hts, ht⟩
    have ht' : t ∈ dyadicIco k (2 * j) := (add_mem_dyadic_odd_iff k j t).mpr ht
    rw [flip_eq_add_of_even_dyadic k j ht']
    exact ⟨hts, ht'⟩

private lemma flip_preimage_inter_odd (k j : ℕ) (s : Set ℝ) :
    flip k ⁻¹' s ∩ dyadicIco k (2 * j + 1) =
      (fun t => t - ((2 : ℝ) ^ k)⁻¹) ⁻¹' (s ∩ dyadicIco k (2 * j)) := by
  ext t
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hts, ht⟩
    rw [flip_eq_sub_of_odd_dyadic k j ht] at hts
    exact ⟨hts, (sub_mem_dyadic_even_iff k j t).mp ht⟩
  · rintro ⟨hts, ht⟩
    have ht' : t ∈ dyadicIco k (2 * j + 1) := (sub_mem_dyadic_even_iff k j t).mpr ht
    rw [flip_eq_sub_of_odd_dyadic k j ht']
    exact ⟨hts, ht'⟩

private lemma flip_measurePreserving {k : ℕ} (hk : 1 ≤ k) :
    MeasurePreserving (flip k) unitMeasure unitMeasure := by
  refine ⟨flip_measurable k, ?_⟩
  ext s hs
  rw [Measure.map_apply (flip_measurable k) hs, unitMeasure_eq_restrict_Ico,
    Measure.restrict_apply (flip_measurable k hs), Measure.restrict_apply hs,
    Ico_eq_biUnion_dyadic_pairs hk, Set.inter_iUnion₂, Set.inter_iUnion₂]
  have hdisj1 : Set.PairwiseDisjoint (↑(Finset.range (2 ^ (k - 1))) : Set ℕ)
      (fun j => flip k ⁻¹' s ∩ (dyadicIco k (2 * j) ∪ dyadicIco k (2 * j + 1))) :=
    (pairwiseDisjoint_dyadic_pairs k).mono fun j => Set.inter_subset_right
  have hdisj2 : Set.PairwiseDisjoint (↑(Finset.range (2 ^ (k - 1))) : Set ℕ)
      (fun j => s ∩ (dyadicIco k (2 * j) ∪ dyadicIco k (2 * j + 1))) :=
    (pairwiseDisjoint_dyadic_pairs k).mono fun j => Set.inter_subset_right
  rw [measure_biUnion_finset hdisj1 (fun j _ =>
      (flip_measurable k hs).inter (measurableSet_Ico.union measurableSet_Ico)),
    measure_biUnion_finset hdisj2 (fun j _ =>
      hs.inter (measurableSet_Ico.union measurableSet_Ico))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdisj_pair : Disjoint (dyadicIco k (2 * j)) (dyadicIco k (2 * j + 1)) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    have := (floor_eq_of_mem_dyadicIco k (2 * j) h1).symm.trans
      (floor_eq_of_mem_dyadicIco k (2 * j + 1) h2)
    omega
  rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left,
    measure_union (hdisj_pair.mono Set.inter_subset_right Set.inter_subset_right)
      ((flip_measurable k hs).inter measurableSet_Ico),
    measure_union (hdisj_pair.mono Set.inter_subset_right Set.inter_subset_right)
      (hs.inter measurableSet_Ico)]
  rw [flip_preimage_inter_even, flip_preimage_inter_odd]
  have h1 : volume ((fun t => t + ((2 : ℝ) ^ k)⁻¹) ⁻¹' (s ∩ dyadicIco k (2 * j + 1))) =
      volume (s ∩ dyadicIco k (2 * j + 1)) :=
    (measurePreserving_add_right volume ((2 : ℝ) ^ k)⁻¹).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet
  have h2 : volume ((fun t => t - ((2 : ℝ) ^ k)⁻¹) ⁻¹' (s ∩ dyadicIco k (2 * j))) =
      volume (s ∩ dyadicIco k (2 * j)) :=
    (measurePreserving_sub_right volume ((2 : ℝ) ^ k)⁻¹).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet
  rw [h1, h2, add_comm]

private lemma floor_flip_self {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (Even ⌊(2 : ℝ) ^ k * t⌋₊ → ⌊(2 : ℝ) ^ k * flip k t⌋₊ = ⌊(2 : ℝ) ^ k * t⌋₊ + 1) ∧
    (¬ Even ⌊(2 : ℝ) ^ k * t⌋₊ → ⌊(2 : ℝ) ^ k * flip k t⌋₊ + 1 = ⌊(2 : ℝ) ^ k * t⌋₊) := by
  rw [Ico_eq_biUnion_dyadic_pairs hk] at ht
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union] at ht
  rcases ht with ⟨j, _, ht | ht⟩
  · have hq := floor_eq_of_mem_dyadicIco k (2 * j) ht
    have hf : flip k t ∈ dyadicIco k (2 * j + 1) := by
      rw [flip_eq_add_of_even_dyadic k j ht]
      exact (add_mem_dyadic_odd_iff k j t).mp ht
    have hqf := floor_eq_of_mem_dyadicIco k (2 * j + 1) hf
    constructor
    · intro _; omega
    · intro hne; exfalso; exact hne (hq ▸ even_two_mul j)
  · have hq := floor_eq_of_mem_dyadicIco k (2 * j + 1) ht
    have hf : flip k t ∈ dyadicIco k (2 * j) := by
      rw [flip_eq_sub_of_odd_dyadic k j ht]
      exact (sub_mem_dyadic_even_iff k j t).mp ht
    have hqf := floor_eq_of_mem_dyadicIco k (2 * j) hf
    constructor
    · intro hev; exfalso; rw [hq, Nat.even_iff] at hev; omega
    · intro _; omega

private lemma rademacherFun_flip_self {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    rademacherFun k (flip k t) = - rademacherFun k t := by
  unfold rademacherFun
  have h := floor_flip_self hk ht
  by_cases he : Even ⌊(2 : ℝ) ^ k * t⌋₊
  · rw [h.1 he, pow_succ]; ring
  · rw [← h.2 he, pow_succ]; ring

private lemma floor_mul_pow_eq_div {n k : ℕ} (hnk : n ≤ k) {t : ℝ} (ht0 : 0 ≤ t) :
    ⌊(2 : ℝ) ^ n * t⌋₊ = ⌊(2 : ℝ) ^ k * t⌋₊ / 2 ^ (k - n) := by
  let q := ⌊(2 : ℝ) ^ k * t⌋₊
  let d := 2 ^ (k - n)
  have hd_pos : 0 < d := by positivity
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hpow : (2 : ℝ) ^ k * t = (d : ℝ) * ((2 : ℝ) ^ n * t) := by
    simp only [d]
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnk]
  rw [Nat.floor_eq_iff (mul_nonneg (by positivity) ht0)]
  constructor
  · have h1 : ((q / d * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * t :=
      le_trans (Nat.cast_le.mpr (Nat.div_mul_le_self q d))
        (Nat.floor_le (mul_nonneg (by positivity) ht0))
    rw [hpow, Nat.cast_mul] at h1
    nlinarith
  · have hlt : (2 : ℝ) ^ k * t < ((q + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hle : q + 1 ≤ (q / d + 1) * d := by
      have hdiv := Nat.lt_mul_div_succ q hd_pos
      have hcomm : d * (q / d + 1) = (q / d + 1) * d := mul_comm d (q / d + 1)
      omega
    have h2 : (2 : ℝ) ^ k * t < (((q / d + 1) * d : ℕ) : ℝ) :=
      lt_of_lt_of_le hlt (Nat.cast_le.mpr hle)
    rw [hpow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2
    nlinarith

private lemma flip_mem_Ico {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    flip k t ∈ Set.Ico (0 : ℝ) 1 := by
  rw [Ico_eq_biUnion_dyadic_pairs hk] at ht ⊢
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union] at ht ⊢
  rcases ht with ⟨j, hj, ht | ht⟩
  · refine ⟨j, hj, Or.inr ?_⟩
    rw [flip_eq_add_of_even_dyadic k j ht]
    exact (add_mem_dyadic_odd_iff k j t).mp ht
  · refine ⟨j, hj, Or.inl ?_⟩
    rw [flip_eq_sub_of_odd_dyadic k j ht]
    exact (sub_mem_dyadic_even_iff k j t).mp ht

private lemma rademacherFun_flip_ne {k n : ℕ} (hk : 1 ≤ k) (hne : n ≠ k)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    rademacherFun n (flip k t) = rademacherFun n t := by
  unfold rademacherFun
  have hft : flip k t ∈ Set.Ico (0 : ℝ) 1 := flip_mem_Ico hk ht
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [floor_mul_pow_eq_div (le_of_lt hlt) hft.1, floor_mul_pow_eq_div (le_of_lt hlt) ht.1]
    have hsub : 2 ^ (k - n) = 2 * 2 ^ (k - n - 1) := by
      conv_lhs => rw [show k - n = (k - n - 1) + 1 by omega, pow_succ, mul_comm]
    have hf := floor_flip_self hk ht
    have heq : ⌊(2 : ℝ) ^ k * flip k t⌋₊ / 2 ^ (k - n) = ⌊(2 : ℝ) ^ k * t⌋₊ / 2 ^ (k - n) := by
      rw [hsub, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1
      by_cases he : Even ⌊(2 : ℝ) ^ k * t⌋₊
      · rw [hf.1 he]
        rcases he with ⟨j, hj⟩
        omega
      · have h2 := hf.2 he
        rw [Nat.even_iff] at he
        omega
    rw [heq]
  · have hmul : (2 : ℝ) ^ n * ((2 : ℝ) ^ k)⁻¹ = ((2 ^ (n - k) : ℕ) : ℝ) := by
      push_cast
      have hne0 : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [← div_eq_mul_inv, div_eq_iff hne0, ← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
    have heven : Even (2 ^ (n - k)) := by
      have : 2 ^ (n - k) = 2 * 2 ^ (n - k - 1) := by
        conv_lhs => rw [show n - k = (n - k - 1) + 1 by omega, pow_succ, mul_comm]
      exact ⟨2 ^ (n - k - 1), by omega⟩
    unfold flip
    by_cases he : Even ⌊(2 : ℝ) ^ k * t⌋₊
    · simp only [he, ↓reduceIte, mul_add, hmul]
      rw [Nat.floor_add_natCast (mul_nonneg (by positivity) ht.1), pow_add]
      simp [heven.neg_one_pow]
    · simp only [he, ↓reduceIte, mul_sub, hmul]
      have hpos_floor : 1 ≤ ⌊(2 : ℝ) ^ k * t⌋₊ := by
        by_contra h0
        have hz : ⌊(2 : ℝ) ^ k * t⌋₊ = 0 := by omega
        rw [hz] at he
        exact he Even.zero
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k * t :=
        le_trans (by exact_mod_cast hpos_floor) (Nat.floor_le (mul_nonneg (by positivity) ht.1))
      have hge : ((2 ^ (n - k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * t := by
        have : (2 : ℝ) ^ n * t = ((2 ^ (n - k) : ℕ) : ℝ) * ((2 : ℝ) ^ k * t) := by
          push_cast; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
        rw [this]
        nlinarith [show (0 : ℝ) ≤ ((2 ^ (n - k) : ℕ) : ℝ) by positivity]
      have hadd : (2 : ℝ) ^ n * t - ((2 ^ (n - k) : ℕ) : ℝ) + ((2 ^ (n - k) : ℕ) : ℝ) =
          (2 : ℝ) ^ n * t := by ring
      have hfl : ⌊(2 : ℝ) ^ n * t - ((2 ^ (n - k) : ℕ) : ℝ)⌋₊ + 2 ^ (n - k) = ⌊(2 : ℝ) ^ n * t⌋₊ := by
        rw [← Nat.floor_add_natCast (by linarith), hadd]
      rw [← hfl, pow_add]
      simp [heven.neg_one_pow]

/-- The `k`-th Rademacher Fourier coefficient `∫ t, f t * r_k t ∂unitMeasure`. -/
private noncomputable def rademacherCoeff (k : ℕ) (f : Lp ℝ 1 unitMeasure) : ℝ :=
  ∫ t, f t * rademacherFun k t ∂unitMeasure

private lemma integrable_mul_rademacherFun (k : ℕ) (f : Lp ℝ 1 unitMeasure) :
    Integrable (fun t => f t * rademacherFun k t) unitMeasure := by
  have hf_int : Integrable (f : ℝ → ℝ) unitMeasure := L1.integrable_coeFn f
  refine Integrable.mono' hf_int.norm
    (hf_int.aestronglyMeasurable.mul (rademacherFun_measurable k).aestronglyMeasurable) ?_
  filter_upwards with t
  simp [rademacherFun_abs]

private lemma rademacherCoeff_add (k : ℕ) (f g : Lp ℝ 1 unitMeasure) :
    rademacherCoeff k (f + g) = rademacherCoeff k f + rademacherCoeff k g := by
  unfold rademacherCoeff
  have hcongr : (fun t => ((f + g : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t * rademacherFun k t)
      =ᵐ[unitMeasure] fun t => f t * rademacherFun k t + g t * rademacherFun k t := by
    filter_upwards [Lp.coeFn_add f g] with t ht
    simp only [Pi.add_apply] at ht
    rw [ht, add_mul]
  rw [integral_congr_ae hcongr,
    integral_add (integrable_mul_rademacherFun k f) (integrable_mul_rademacherFun k g)]

private lemma rademacherCoeff_smul (k : ℕ) (c : ℝ) (f : Lp ℝ 1 unitMeasure) :
    rademacherCoeff k (c • f) = c * rademacherCoeff k f := by
  unfold rademacherCoeff
  have hcongr : (fun t => ((c • f : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t * rademacherFun k t)
      =ᵐ[unitMeasure] fun t => c * (f t * rademacherFun k t) := by
    filter_upwards [Lp.coeFn_smul c f] with t ht
    simp only [Pi.smul_apply, smul_eq_mul] at ht
    rw [ht, mul_assoc]
  rw [integral_congr_ae hcongr, integral_const_mul]

private lemma rademacherCoeff_lipschitz (k : ℕ) :
    LipschitzWith 1 (rademacherCoeff k) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsub : rademacherCoeff k f - rademacherCoeff k g =
      ∫ t, ((f - g : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t * rademacherFun k t ∂unitMeasure := by
    unfold rademacherCoeff
    rw [← integral_sub (integrable_mul_rademacherFun k f) (integrable_mul_rademacherFun k g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with t ht
    simp only [Pi.sub_apply] at ht
    rw [ht, sub_mul]
  rw [hsub, L1.norm_eq_integral_norm]
  calc ‖∫ t, ((f - g : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t * rademacherFun k t ∂unitMeasure‖
      ≤ ∫ t, ‖((f - g : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t * rademacherFun k t‖ ∂unitMeasure :=
        norm_integral_le_integral_norm _
    _ = ∫ t, ‖((f - g : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t‖ ∂unitMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, rademacherFun_norm, mul_one]

private lemma rademacherCoeff_continuous (k : ℕ) : Continuous (rademacherCoeff k) :=
  (rademacherCoeff_lipschitz k).continuous

private lemma rademacherCoeff_rademacherLp_self (k : ℕ) :
    rademacherCoeff k (rademacherLp k) = 1 := by
  unfold rademacherCoeff
  have hcongr : (fun t => (rademacherLp k : ℝ → ℝ) t * rademacherFun k t)
      =ᵐ[unitMeasure] fun _ => (1 : ℝ) := by
    filter_upwards [rademacherLp_coeFn k] with t ht
    rw [ht, rademacherFun_sq]
  rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, mul_one, Measure.real,
    unitMeasure_univ, ENNReal.toReal_one]

private lemma rademacherCoeff_rademacherLp_ne {k n : ℕ} (hk : 1 ≤ k) (hne : n ≠ k) :
    rademacherCoeff k (rademacherLp n) = 0 := by
  unfold rademacherCoeff
  have hcongr : (fun t => (rademacherLp n : ℝ → ℝ) t * rademacherFun k t)
      =ᵐ[unitMeasure] fun t => rademacherFun n t * rademacherFun k t := by
    filter_upwards [rademacherLp_coeFn n] with t ht
    rw [ht]
  rw [integral_congr_ae hcongr]
  have hmp := flip_measurePreserving hk
  have hmeas : AEStronglyMeasurable (fun t => rademacherFun n t * rademacherFun k t)
      (Measure.map (flip k) unitMeasure) := by
    rw [hmp.map_eq]
    exact ((rademacherFun_measurable n).mul (rademacherFun_measurable k)).aestronglyMeasurable
  have h1 : ∫ t, rademacherFun n t * rademacherFun k t ∂unitMeasure =
      ∫ t, rademacherFun n (flip k t) * rademacherFun k (flip k t) ∂unitMeasure := by
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map (flip_measurable k).aemeasurable hmeas]
  have h2 : ∫ t, rademacherFun n (flip k t) * rademacherFun k (flip k t) ∂unitMeasure =
      - ∫ t, rademacherFun n t * rademacherFun k t ∂unitMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ico_unitMeasure] with t ht
    rw [rademacherFun_flip_ne hk hne ht, rademacherFun_flip_self hk ht]
    ring
  linarith

private lemma comp_rademacherLp_self {k : ℕ} (hk : 1 ≤ k) :
    Lp.compMeasurePreservingₗᵢ ℝ (flip k) (flip_measurePreserving hk) (rademacherLp k) =
      - rademacherLp k := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (rademacherLp k) (flip_measurePreserving hk)
  have h2 := rademacherLp_coeFn k
  have h3 := (flip_measurePreserving hk).quasiMeasurePreserving.ae_eq_comp h2
  have h4 := Lp.coeFn_neg (rademacherLp k)
  filter_upwards [h1, h2, h3, h4, ae_mem_Ico_unitMeasure] with t ht1 ht2 ht3 ht4 htIco
  simp only [Function.comp_apply] at ht1 ht3
  change ((Lp.compMeasurePreserving (flip k) (flip_measurePreserving hk) (rademacherLp k) :
      Lp ℝ 1 unitMeasure) : ℝ → ℝ) t = ((- rademacherLp k : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t
  rw [ht1, ht3, ht4, Pi.neg_apply, ht2, rademacherFun_flip_self hk htIco]

private lemma comp_rademacherLp_ne {k n : ℕ} (hk : 1 ≤ k) (hne : n ≠ k) :
    Lp.compMeasurePreservingₗᵢ ℝ (flip k) (flip_measurePreserving hk) (rademacherLp n) =
      rademacherLp n := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (rademacherLp n) (flip_measurePreserving hk)
  have h2 := rademacherLp_coeFn n
  have h3 := (flip_measurePreserving hk).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h2, h3, ae_mem_Ico_unitMeasure] with t ht1 ht2 ht3 htIco
  simp only [Function.comp_apply] at ht1 ht3
  change ((Lp.compMeasurePreserving (flip k) (flip_measurePreserving hk) (rademacherLp n) :
      Lp ℝ 1 unitMeasure) : ℝ → ℝ) t = (rademacherLp n : ℝ → ℝ) t
  rw [ht1, ht3, ht2, rademacherFun_flip_ne hk hne htIco]

private lemma fundamental_identity {k : ℕ} (hk : 1 ≤ k) {f : Lp ℝ 1 unitMeasure}
    (hf : f ∈ rademacherSpan) :
    f - Lp.compMeasurePreservingₗᵢ ℝ (flip k) (flip_measurePreserving hk) f =
      (2 * rademacherCoeff k f) • rademacherLp k := by
  let T : Lp ℝ 1 unitMeasure →ₗᵢ[ℝ] Lp ℝ 1 unitMeasure :=
    Lp.compMeasurePreservingₗᵢ ℝ (flip k) (flip_measurePreserving hk)
  let M : Submodule ℝ (Lp ℝ 1 unitMeasure) :=
    { carrier := {g | g - T g = (2 * rademacherCoeff k g) • rademacherLp k}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, sub_zero]
        have hz : rademacherCoeff k 0 = 0 := by
          have := rademacherCoeff_smul k 0 (0 : Lp ℝ 1 unitMeasure)
          simpa using this
        simp [hz]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, add_sub_add_comm, ha, hb, rademacherCoeff_add, mul_add, add_smul]
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_smul, ← smul_sub, ha, rademacherCoeff_smul, smul_smul]
        ring_nf }
  have hclosed : IsClosed (M : Set (Lp ℝ 1 unitMeasure)) := by
    have hcont1 : Continuous (fun g : Lp ℝ 1 unitMeasure => g - T g) :=
      continuous_id.sub T.continuous
    have hcont2 : Continuous (fun g : Lp ℝ 1 unitMeasure => (2 * rademacherCoeff k g) • rademacherLp k) :=
      (continuous_const.mul (rademacherCoeff_continuous k)).smul continuous_const
    exact isClosed_eq hcont1 hcont2
  have hgen : Set.range rademacherLp ⊆ (M : Set (Lp ℝ 1 unitMeasure)) := by
    rintro _ ⟨n, rfl⟩
    change rademacherLp n - T (rademacherLp n) = (2 * rademacherCoeff k (rademacherLp n)) • rademacherLp k
    dsimp only [T]
    by_cases hnk : n = k
    · subst hnk
      rw [comp_rademacherLp_self hk, rademacherCoeff_rademacherLp_self, sub_neg_eq_add,
        mul_one, two_smul]
    · rw [comp_rademacherLp_ne hk hnk, rademacherCoeff_rademacherLp_ne hk hnk, sub_self,
        mul_zero, zero_smul]
  have hspan : Submodule.span ℝ (Set.range rademacherLp) ≤ M :=
    Submodule.span_le.mpr hgen
  have hle : rademacherSpan ≤ M :=
    Submodule.topologicalClosure_minimal _ hspan hclosed
  exact hle hf

private lemma supportMeasure_ge_half_of_coeff_ne_zero {k : ℕ} (hk : 1 ≤ k)
    {f : Lp ℝ 1 unitMeasure} (hf : f ∈ rademacherSpan) (hck : rademacherCoeff k f ≠ 0) :
    (1 / 2 : ℝ) ≤ supportMeasure f := by
  have : IsFiniteMeasure unitMeasure := unitMeasure_isFinite
  have hid := fundamental_identity hk hf
  have hmp := flip_measurePreserving hk
  have hg_meas : ∃ g : ℝ → ℝ, Measurable g ∧ (f : ℝ → ℝ) =ᵐ[unitMeasure] g :=
    ⟨(Lp.aestronglyMeasurable f).mk f, (Lp.aestronglyMeasurable f).measurable_mk,
      (Lp.aestronglyMeasurable f).ae_eq_mk⟩
  rcases hg_meas with ⟨g, hg_m, hfg⟩
  have hfg_comp : (f : ℝ → ℝ) ∘ flip k =ᵐ[unitMeasure] g ∘ flip k :=
    hmp.quasiMeasurePreserving.ae_eq_comp hfg
  have hae : ∀ᵐ t ∂unitMeasure, g t - g (flip k t) = 2 * rademacherCoeff k f * rademacherFun k t := by
    have h1 := Lp.coeFn_sub f (Lp.compMeasurePreservingₗᵢ ℝ (flip k) hmp f)
    have h2 := Lp.coeFn_compMeasurePreserving f hmp
    have h3 := Lp.coeFn_smul (2 * rademacherCoeff k f) (rademacherLp k)
    have h4 := rademacherLp_coeFn k
    have hid_fn : (((f - Lp.compMeasurePreservingₗᵢ ℝ (flip k) hmp f : Lp ℝ 1 unitMeasure) : ℝ → ℝ)) =
        (((2 * rademacherCoeff k f) • rademacherLp k : Lp ℝ 1 unitMeasure) : ℝ → ℝ) :=
      congrArg (fun u : Lp ℝ 1 unitMeasure => (u : ℝ → ℝ)) hid
    filter_upwards [h1, h2, h3, h4, hfg, hfg_comp] with t ht1 ht2 ht3 ht4 htg htg'
    simp only [Pi.sub_apply] at ht1
    simp only [Pi.smul_apply, smul_eq_mul] at ht3
    simp only [Function.comp_apply] at ht2 htg'
    have hlhs : g t - g (flip k t) =
        (((f - Lp.compMeasurePreservingₗᵢ ℝ (flip k) hmp f : Lp ℝ 1 unitMeasure) : ℝ → ℝ)) t := by
      rw [ht1, ← htg]
      change f t - g (flip k t) = f t -
        ((Lp.compMeasurePreserving (flip k) hmp f : Lp ℝ 1 unitMeasure) : ℝ → ℝ) t
      rw [ht2, htg']
    rw [hlhs, congrFun hid_fn t, ht3, ht4]
  let Z : Set ℝ := {t : ℝ | g t = 0}
  have hZm : MeasurableSet Z := hg_m (measurableSet_singleton 0)
  have hinter_zero : unitMeasure (Z ∩ flip k ⁻¹' Z) = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hsub : Z ∩ flip k ⁻¹' Z ⊆ {t : ℝ | g t - g (flip k t) ≠ 2 * rademacherCoeff k f * rademacherFun k t} := by
      intro t ⟨ht1, ht2⟩ heq
      simp only [Z, Set.mem_ofPred_eq, Set.mem_preimage] at ht1 ht2
      rw [ht1, ht2, sub_self] at heq
      have hne0 : 2 * rademacherCoeff k f * rademacherFun k t ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hck) (rademacherFun_ne_zero k t)
      exact hne0 heq.symm
    exact le_trans (measure_mono hsub) (by rw [ae_iff] at hae; exact le_of_eq hae)
  have hpre : unitMeasure (flip k ⁻¹' Z) = unitMeasure Z :=
    hmp.measure_preimage hZm.nullMeasurableSet
  have hunion : unitMeasure (Z ∪ flip k ⁻¹' Z) + unitMeasure (Z ∩ flip k ⁻¹' Z) =
      unitMeasure Z + unitMeasure (flip k ⁻¹' Z) :=
    measure_union_add_inter Z (flip_measurable k hZm)
  have hle1 : unitMeasure Z + unitMeasure Z ≤ 1 := by
    calc unitMeasure Z + unitMeasure Z
        = unitMeasure Z + unitMeasure (flip k ⁻¹' Z) := by rw [hpre]
      _ = unitMeasure (Z ∪ flip k ⁻¹' Z) + unitMeasure (Z ∩ flip k ⁻¹' Z) := hunion.symm
      _ = unitMeasure (Z ∪ flip k ⁻¹' Z) := by rw [hinter_zero, add_zero]
      _ ≤ unitMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := unitMeasure_univ
  have hZ_compl : unitMeasure Z + unitMeasure Zᶜ = 1 := by
    rw [measure_add_measure_compl hZm, unitMeasure_univ]
  have hreal_sum : unitMeasure.real Z + unitMeasure.real Zᶜ = 1 := by
    unfold Measure.real
    rw [← ENNReal.toReal_add (measure_ne_top unitMeasure Z) (measure_ne_top unitMeasure Zᶜ),
      hZ_compl, ENNReal.toReal_one]
  have hreal_le : unitMeasure.real Z + unitMeasure.real Z ≤ 1 := by
    unfold Measure.real
    rw [← ENNReal.toReal_add (measure_ne_top unitMeasure Z) (measure_ne_top unitMeasure Z)]
    exact (ENNReal.toReal_le_toReal (by simp [measure_ne_top]) ENNReal.one_ne_top).mpr hle1
  have hsupp_eq : supportMeasure f = unitMeasure.real Zᶜ := by
    unfold supportMeasure Measure.real
    congr 1
    apply measure_congr
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (ae_iff.mp hfg)
      intro t ⟨hfne, hnot⟩ heq
      apply hnot
      intro hgz
      exact hfne (by rw [heq]; exact hgz)
    · refine measure_mono_null ?_ (ae_iff.mp hfg)
      intro t ⟨hgz, hnot⟩ heq
      apply hnot
      show (f : ℝ → ℝ) t ≠ 0
      rw [heq]
      exact hgz
  rw [hsupp_eq]
  linarith

private lemma setIntegral_dyadic_eq_zero {h : ℝ → ℝ}
    (hh_int : Integrable h unitMeasure)
    (hh0 : ∫ t, h t ∂unitMeasure = 0)
    (hh_flip : ∀ k ≥ 1, h ∘ flip k =ᵐ[unitMeasure] h) :
    ∀ m q, q < 2 ^ m → ∫ t in dyadicIco m q, h t ∂volume = 0 := by
  have hh_on : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume := by
    rwa [IntegrableOn, ← unitMeasure_eq_restrict_Ico]
  intro m
  induction m with
  | zero =>
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0
    have hdy : dyadicIco 0 0 = Set.Ico (0 : ℝ) 1 := by
      simp [dyadicIco]
    rw [hdy, ← unitMeasure_eq_restrict_Ico]
    exact hh0
  | succ m ih =>
    intro q hq
    let j := q / 2
    have hj : j < 2 ^ m := by omega
    have hunion : dyadicIco (m + 1) (2 * j) ∪ dyadicIco (m + 1) (2 * j + 1) = dyadicIco m j := by
      ext t
      simp only [dyadicIco, Set.mem_union, Set.mem_Ico, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one, pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have h1 : (2 * (j : ℝ)) / ((2 : ℝ) ^ m * 2) = (j : ℝ) / (2 : ℝ) ^ m := by field_simp
      have h2 : (2 * (j : ℝ) + 1 + 1) / ((2 : ℝ) ^ m * 2) = ((j : ℝ) + 1) / (2 : ℝ) ^ m := by
        field_simp; ring
      rw [h1, h2]
      constructor
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · refine ⟨ha, lt_trans hb ?_⟩
          have : (2 * (j : ℝ) + 1) / ((2 : ℝ) ^ m * 2) < ((j : ℝ) + 1) / (2 : ℝ) ^ m := by
            rw [← h2]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
          exact this
        · refine ⟨le_trans ?_ ha, hb⟩
          rw [← h1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · rintro ⟨ha, hb⟩
        by_cases hmid : t < (2 * (j : ℝ) + 1) / ((2 : ℝ) ^ m * 2)
        · exact Or.inl ⟨ha, hmid⟩
        · exact Or.inr ⟨le_of_not_gt hmid, hb⟩
    have hdisj : Disjoint (dyadicIco (m + 1) (2 * j)) (dyadicIco (m + 1) (2 * j + 1)) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      have := (floor_eq_of_mem_dyadicIco (m + 1) (2 * j) h1).symm.trans
        (floor_eq_of_mem_dyadicIco (m + 1) (2 * j + 1) h2)
      omega
    have hint_even : IntegrableOn h (dyadicIco (m + 1) (2 * j)) volume :=
      hh_on.mono_set (dyadicIco_subset_Ico (m + 1) (2 * j) (by omega))
    have hint_odd : IntegrableOn h (dyadicIco (m + 1) (2 * j + 1)) volume :=
      hh_on.mono_set (dyadicIco_subset_Ico (m + 1) (2 * j + 1) (by omega))
    have hsum_zero :
        (∫ t in dyadicIco (m + 1) (2 * j), h t ∂volume) +
        (∫ t in dyadicIco (m + 1) (2 * j + 1), h t ∂volume) = 0 := by
      rw [← setIntegral_union hdisj measurableSet_Ico hint_even hint_odd, hunion]
      exact ih j hj
    have heq :
        ∫ t in dyadicIco (m + 1) (2 * j), h t ∂volume =
        ∫ t in dyadicIco (m + 1) (2 * j + 1), h t ∂volume := by
      have hfl := hh_flip (m + 1) (by omega)
      rw [unitMeasure_eq_restrict_Ico] at hfl
      have hfl_even : ∀ᵐ t ∂(volume.restrict (dyadicIco (m + 1) (2 * j))),
          h (flip (m + 1) t) = h t :=
        ae_restrict_of_ae_restrict_of_subset (dyadicIco_subset_Ico (m + 1) (2 * j) (by omega)) hfl
      have hstep1 : ∫ t in dyadicIco (m + 1) (2 * j), h t ∂volume =
          ∫ t in dyadicIco (m + 1) (2 * j), h (t + ((2 : ℝ) ^ (m + 1))⁻¹) ∂volume := by
        refine setIntegral_congr_ae measurableSet_Ico ?_
        have hfl_even' : ∀ᵐ t ∂volume, t ∈ dyadicIco (m + 1) (2 * j) →
            h (flip (m + 1) t) = h t :=
          (ae_restrict_iff' measurableSet_Ico).mp hfl_even
        filter_upwards [hfl_even'] with t ht hmem
        rw [← flip_eq_add_of_even_dyadic (m + 1) j hmem, ht hmem]
      have hm_even : MeasurableSet (dyadicIco (m + 1) (2 * j)) := measurableSet_Ico
      have hm_odd : MeasurableSet (dyadicIco (m + 1) (2 * j + 1)) := measurableSet_Ico
      rw [hstep1, ← integral_indicator hm_even, ← integral_indicator hm_odd]
      have hfun : (dyadicIco (m + 1) (2 * j)).indicator (fun t => h (t + ((2 : ℝ) ^ (m + 1))⁻¹)) =
          fun t => (dyadicIco (m + 1) (2 * j + 1)).indicator h (t + ((2 : ℝ) ^ (m + 1))⁻¹) := by
        ext t
        by_cases ht : t ∈ dyadicIco (m + 1) (2 * j)
        · have ht' := (add_mem_dyadic_odd_iff (m + 1) j t).mp ht
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
        · have ht' : t + ((2 : ℝ) ^ (m + 1))⁻¹ ∉ dyadicIco (m + 1) (2 * j + 1) :=
            fun h' => ht ((add_mem_dyadic_odd_iff (m + 1) j t).mpr h')
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
      rw [hfun]
      exact integral_add_right_eq_self ((dyadicIco (m + 1) (2 * j + 1)).indicator h) _
    have hq_eq : q = 2 * j ∨ q = 2 * j + 1 := by omega
    rcases hq_eq with hq' | hq'
    · rw [hq']; linarith
    · rw [hq']; linarith

private lemma setIntegral_Ico_dyadic_eq_zero {h : ℝ → ℝ}
    (hh_int : Integrable h unitMeasure)
    (hdy : ∀ m q, q < 2 ^ m → ∫ t in dyadicIco m q, h t ∂volume = 0) :
    ∀ m k : ℕ, k ≤ 2 ^ m → ∫ t in Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ m), h t ∂volume = 0 := by
  have hh_on : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume := by
    rwa [IntegrableOn, ← unitMeasure_eq_restrict_Ico]
  intro m k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hunion : Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ m) ∪ dyadicIco m k =
        Set.Ico (0 : ℝ) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
      rw [dyadicIco, Nat.cast_add, Nat.cast_one]
      exact Set.Ico_union_Ico_eq_Ico (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos))
    have hdisj : Disjoint (Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ m)) (dyadicIco m k) := by
      rw [dyadicIco, Set.disjoint_left]
      intro t h1 h2
      linarith [h1.2, h2.1]
    have hint1 : IntegrableOn h (Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ m)) volume := by
      refine hh_on.mono_set (Set.Ico_subset_Ico_right ?_)
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (show k ≤ 2 ^ m by omega)
      exact (div_le_one hpos).mpr hk_le
    have hint2 : IntegrableOn h (dyadicIco m k) volume :=
      hh_on.mono_set (dyadicIco_subset_Ico m k (by omega))
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico hint1 hint2,
      ih (by omega), hdy m k (by omega), add_zero]

private lemma setIntegral_Iic_eq_zero {h : ℝ → ℝ}
    (hh_int : Integrable h unitMeasure)
    (hh0 : ∫ t, h t ∂unitMeasure = 0)
    (hh_flip : ∀ k ≥ 1, h ∘ flip k =ᵐ[unitMeasure] h) :
    ∀ c : ℝ, ∫ t in Set.Iic c, h t ∂unitMeasure = 0 := by
  have hdy := setIntegral_dyadic_eq_zero hh_int hh0 hh_flip
  have hico := setIntegral_Ico_dyadic_eq_zero hh_int hdy
  intro c
  by_cases hc0 : c ≤ 0
  · have hemp : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2; linarith
    rw [unitMeasure, Measure.restrict_restrict measurableSet_Iic, hemp, setIntegral_empty]
  · push Not at hc0
    by_cases hc1 : 1 ≤ c
    · have huniv : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
        Set.inter_eq_right.mpr (fun t ht => le_trans (le_of_lt ht.2) hc1)
      rw [unitMeasure, Measure.restrict_restrict measurableSet_Iic, huniv]
      exact hh0
    · push Not at hc1
      have hrestrict : unitMeasure.restrict (Set.Iic c) = volume.restrict (Set.Ico (0 : ℝ) c) := by
        rw [unitMeasure, Measure.restrict_restrict measurableSet_Iic]
        have hinter : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) c := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 hc1⟩
        rw [hinter]
        exact Measure.restrict_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico)
      rw [hrestrict]
      let a : ℕ → ℝ := fun n => (⌊(2 : ℝ) ^ n * c⌋₊ : ℝ) / (2 : ℝ) ^ n
      have ha_le : ∀ n, a n ≤ c := fun n => by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        exact (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
      have ha_tendsto : Tendsto a atTop (nhds c) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n => c - (1 / 2 : ℝ) ^ n) (h := fun _ => c) ?_ tendsto_const_nhds ?_ ha_le
        · simpa using tendsto_const_nhds.sub
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
        · intro n
          dsimp only [a]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * c)
          have h1 : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
          rw [h1]
          have h2 : c - 1 / (2 : ℝ) ^ n < (⌊(2 : ℝ) ^ n * c⌋₊ : ℝ) / (2 : ℝ) ^ n := by
            rw [sub_div' (ne_of_gt hpos), div_lt_div_iff_of_pos_right hpos]
            linarith
          exact le_of_lt h2
      have hint_zero : ∀ n, ∫ t, (Set.Ico (0 : ℝ) (a n)).indicator h t ∂unitMeasure = 0 := by
        intro n
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hle2n : ⌊(2 : ℝ) ^ n * c⌋₊ ≤ 2 ^ n := by
          have : (2 : ℝ) ^ n * c < ((2 ^ n : ℕ) : ℝ) := by push_cast; nlinarith
          exact le_of_lt ((Nat.floor_lt (by positivity)).mpr this)
        rw [integral_indicator measurableSet_Ico, unitMeasure_eq_restrict_Ico,
          Measure.restrict_restrict measurableSet_Ico,
          Set.inter_eq_left.mpr (Set.Ico_subset_Ico_right (le_trans (ha_le n) (le_of_lt hc1)))]
        exact hico n ⌊(2 : ℝ) ^ n * c⌋₊ hle2n
      have htend : Tendsto (fun n => ∫ t, (Set.Ico (0 : ℝ) (a n)).indicator h t ∂unitMeasure)
          atTop (nhds (∫ t, (Set.Ico (0 : ℝ) c).indicator h t ∂unitMeasure)) := by
        refine tendsto_integral_of_dominated_convergence (fun t => ‖h t‖) ?_ hh_int.norm ?_ ?_
        · intro n
          exact hh_int.aestronglyMeasurable.indicator measurableSet_Ico
        · intro n
          refine Filter.Eventually.of_forall fun t => ?_
          by_cases ht : t ∈ Set.Ico (0 : ℝ) (a n) <;> simp [ht]
        · have hne_c : ∀ᵐ t ∂unitMeasure, t ≠ c := by
            rw [ae_iff]
            have : {t : ℝ | ¬ t ≠ c} = {c} := by ext t; simp
            rw [this, unitMeasure, Measure.restrict_apply (measurableSet_singleton c)]
            exact measure_mono_null Set.inter_subset_left (by simp)
          filter_upwards [hne_c] with t htc
          by_cases hmem : t ∈ Set.Ico (0 : ℝ) c
          · have hlt : t < c := hmem.2
            have hev : ∀ᶠ n in atTop, t < a n := ha_tendsto.eventually (Ioi_mem_nhds hlt)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with n hn
            have hm' : t ∈ Set.Ico (0 : ℝ) (a n) := ⟨hmem.1, hn⟩
            simp [hmem, hm']
          · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
            have hnot : t ∉ Set.Ico (0 : ℝ) (a n) := fun h => hmem ⟨h.1, lt_of_lt_of_le h.2 (ha_le n)⟩
            simp [hmem, hnot]
      have hlim0 : ∫ t, (Set.Ico (0 : ℝ) c).indicator h t ∂unitMeasure = 0 :=
        tendsto_nhds_unique htend (by simp [hint_zero])
      rw [integral_indicator measurableSet_Ico, unitMeasure_eq_restrict_Ico,
        Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_left.mpr (Set.Ico_subset_Ico_right (le_of_lt hc1))] at hlim0
      exact hlim0

private lemma ae_eq_zero_of_forall_setIntegral_Iic_eq_zero {h : ℝ → ℝ}
    (hh_int : Integrable h unitMeasure)
    (hh0 : ∫ t, h t ∂unitMeasure = 0)
    (hIic : ∀ c : ℝ, ∫ t in Set.Iic c, h t ∂unitMeasure = 0) :
    h =ᵐ[unitMeasure] 0 := by
  have : IsFiniteMeasure unitMeasure := unitMeasure_isFinite
  have hall : ∀ s : Set ℝ, MeasurableSet s → ∫ t in s, h t ∂unitMeasure = 0 := by
    let C : Set (Set ℝ) := ⋃ a : ℚ, {Set.Iic (a : ℝ)}
    have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
      rw [BorelSpace.measurable_eq (α := ℝ)]
      exact Real.borel_eq_generateFrom_Iic_rat
    have hpi : IsPiSystem C := by
      intro s hs t ht _
      simp only [C, Set.mem_iUnion, Set.mem_singleton_iff] at hs ht ⊢
      rcases hs with ⟨a, rfl⟩
      rcases ht with ⟨b, rfl⟩
      refine ⟨min a b, ?_⟩
      ext x
      simp
    intro s hs
    refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ s hs
    · exact setIntegral_empty
    · rintro t ht
      simp only [C, Set.mem_iUnion, Set.mem_singleton_iff] at ht
      rcases ht with ⟨a, rfl⟩
      exact hIic (a : ℝ)
    · intro t htm ht
      have hadd := integral_add_compl htm hh_int
      linarith
    · intro f hdisj hfm hf
      rw [integral_iUnion hfm hdisj hh_int.integrableOn]
      simp [hf]
  exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => hh_int.integrableOn) (fun s hs _ => hall s hs)

private lemma supportMeasure_eq_one_of_all_coeff_zero
    {f : Lp ℝ 1 unitMeasure} (hf : f ∈ rademacherSpan) (hnorm : ‖f‖ = 1)
    (h0 : ∀ k ≥ 1, rademacherCoeff k f = 0) :
    supportMeasure f = 1 := by
  have : IsFiniteMeasure unitMeasure := unitMeasure_isFinite
  let c0 : ℝ := ∫ t, f t ∂unitMeasure
  let h : ℝ → ℝ := fun t => f t - c0
  have hh_int : Integrable h unitMeasure :=
    (L1.integrable_coeFn f).sub (integrable_const c0)
  have hh0 : ∫ t, h t ∂unitMeasure = 0 := by
    simp only [h]
    rw [integral_sub (L1.integrable_coeFn f) (integrable_const c0),
      integral_const, smul_eq_mul, Measure.real, unitMeasure_univ, ENNReal.toReal_one, one_mul,
      sub_self]
  have hh_flip : ∀ k ≥ 1, h ∘ flip k =ᵐ[unitMeasure] h := by
    intro k hk
    have hid := fundamental_identity hk hf
    rw [h0 k hk, mul_zero, zero_smul, sub_eq_zero] at hid
    have hcomp := Lp.coeFn_compMeasurePreserving f (flip_measurePreserving hk)
    have hfeq : (f : ℝ → ℝ) =ᵐ[unitMeasure] (f : ℝ → ℝ) ∘ flip k := by
      have heq_fn : ((Lp.compMeasurePreserving (flip k) (flip_measurePreserving hk) f :
          Lp ℝ 1 unitMeasure) : ℝ → ℝ) = (f : ℝ → ℝ) :=
        congrArg (fun u : Lp ℝ 1 unitMeasure => (u : ℝ → ℝ)) hid.symm
      rw [heq_fn] at hcomp
      exact hcomp
    filter_upwards [hfeq] with t ht
    simp only [h, Function.comp_apply] at ht ⊢
    rw [← ht]
  have hzero : h =ᵐ[unitMeasure] 0 :=
    ae_eq_zero_of_forall_setIntegral_Iic_eq_zero hh_int hh0
      (setIntegral_Iic_eq_zero hh_int hh0 hh_flip)
  have hf_const : (f : ℝ → ℝ) =ᵐ[unitMeasure] fun _ => c0 := by
    filter_upwards [hzero] with t ht
    simp only [h, Pi.zero_apply] at ht
    linarith
  have hc0_ne : c0 ≠ 0 := by
    intro hc0
    have hzero_f : (f : ℝ → ℝ) =ᵐ[unitMeasure] fun _ => (0 : ℝ) := by
      filter_upwards [hf_const] with t ht; rw [ht, hc0]
    have hnorm0 : ‖f‖ = 0 := by
      rw [L1.norm_eq_integral_norm]
      have : (fun t => ‖(f : ℝ → ℝ) t‖) =ᵐ[unitMeasure] fun _ => (0 : ℝ) := by
        filter_upwards [hzero_f] with t ht; simp [ht]
      rw [integral_congr_ae this, integral_zero]
    linarith
  unfold supportMeasure Measure.real
  have hset : ({t : ℝ | (f : ℝ → ℝ) t ≠ 0} : Set ℝ) =ᵐ[unitMeasure] Set.univ := by
    rw [ae_eq_set]
    constructor
    · simp
    · refine measure_mono_null ?_ (ae_iff.mp hf_const)
      intro t ⟨_, hnot⟩ heq
      apply hnot
      show (f : ℝ → ℝ) t ≠ 0
      rw [heq]
      exact hc0_ne
  rw [measure_congr hset, unitMeasure_univ, ENNReal.toReal_one]

private lemma supportMeasure_ge_half {f : Lp ℝ 1 unitMeasure}
    (hf : f ∈ rademacherSpan) (hnorm : ‖f‖ = 1) :
    (1 / 2 : ℝ) ≤ supportMeasure f := by
  by_cases hex : ∃ k ≥ 1, rademacherCoeff k f ≠ 0
  · rcases hex with ⟨k, hk, hck⟩
    exact supportMeasure_ge_half_of_coeff_ne_zero hk hf hck
  · push Not at hex
    rw [supportMeasure_eq_one_of_all_coeff_zero hf hnorm hex]
    norm_num

end Mo482389Proof

theorem OMA.solution : type_of% @OMA.S_mo_482389.main := by
  let S : Set ℝ :=
    {m : ℝ | ∃ f ∈ OMA.S_mo_482389.rademacherSpan, ‖f‖ = 1 ∧ OMA.S_mo_482389.supportMeasure f = m}
  have hmem : (1 / 2 : ℝ) ∈ S :=
    ⟨OMA.S_mo_482389.rademacherLp 0 + OMA.S_mo_482389.rademacherLp 1,
      Mo482389Proof.witness_mem, Mo482389Proof.witness_norm, Mo482389Proof.witness_supportMeasure⟩
  have hlb : ∀ m ∈ S, (1 / 2 : ℝ) ≤ m := by
    rintro m ⟨f, hf, hnorm, rfl⟩
    exact Mo482389Proof.supportMeasure_ge_half hf hnorm
  exact le_antisymm (csInf_le ⟨1 / 2, hlb⟩ hmem) (le_csInf ⟨1 / 2, hmem⟩ hlb)
