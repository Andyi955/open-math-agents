import OMAStatements.S_mo_428672
import Mathlib

open MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_428672.main := by
  intro d Ω k u hΩ hk_nonneg hk_meas _h0_supp hu_meas hk_symm _hk_pos hu_compl _hu_omega hI
  set S : Set (Fin d → ℝ) := OMA.S_mo_428672.essSupp k
  set Ωk : Set (Fin d → ℝ) := Ω + S
  have hΩk_open : IsOpen Ωk := hΩ.add_right
  have hΩk_meas : MeasurableSet Ωk := hΩk_open.measurableSet
  -- Swap the order of integration by Tonelli's theorem.
  have hf_meas :
      Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ENNReal.ofReal (|u p.2| ^ 2 * k (p.1 - p.2))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((continuous_abs.measurable.comp (hu_meas.comp measurable_snd)).pow_const 2).mul
      (hk_meas.comp (measurable_fst.sub measurable_snd))
  have hswap :
      (∫⁻ y in Ωk, ∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y))) = 0 := by
    rw [← lintegral_lintegral_swap hf_meas.aemeasurable]
    exact hI
  -- Factor `|u y|^2` out of the inner integral.
  let g : (Fin d → ℝ) → ENNReal := fun y => ∫⁻ x in Ω, ENNReal.ofReal (k (x - y))
  have hg_int : (∫⁻ y in Ωk, ENNReal.ofReal (|u y| ^ 2) * g y) = 0 := by
    have hinner :
        ∀ y : Fin d → ℝ,
          (∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y))) =
            ENNReal.ofReal (|u y| ^ 2) * g y := by
      intro y
      simp_rw [ENNReal.ofReal_mul (sq_nonneg |u y|)]
      exact lintegral_const_mul _
        (ENNReal.measurable_ofReal.comp (hk_meas.comp (measurable_id.sub measurable_const)))
    simp_rw [hinner] at hswap
    exact hswap
  have hg_meas : Measurable g := by
    have hker :
        Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ENNReal.ofReal (k (p.1 - p.2))) :=
      ENNReal.measurable_ofReal.comp (hk_meas.comp (measurable_fst.sub measurable_snd))
    exact hker.lintegral_prod_left'
  have hprod_meas : Measurable (fun y : Fin d → ℝ => ENNReal.ofReal (|u y| ^ 2) * g y) :=
    (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hu_meas).pow_const 2)).mul
      hg_meas
  have hae_mul :
      ∀ᵐ y ∂(volume.restrict Ωk), ENNReal.ofReal (|u y| ^ 2) * g y = 0 :=
    (lintegral_eq_zero_iff hprod_meas).mp hg_int
  -- Show `g y ≠ 0` for every `y ∈ Ωk` using symmetry of `k` and the essential support definition.
  have hg_ne_zero : ∀ y ∈ Ωk, g y ≠ 0 := by
    intro y hy
    rcases Set.mem_add.mp hy with ⟨x₀, hx₀, z₀, hz₀, hxy⟩
    set O : Set (Fin d → ℝ) := (fun z => y - z) ⁻¹' Ω
    have hO_open : IsOpen O := hΩ.preimage (continuous_const.sub continuous_id)
    have hz₀_O : z₀ ∈ O := by
      show y - z₀ ∈ Ω
      rw [← hxy, add_sub_cancel_right]
      exact hx₀
    have hg_eq : g y = ∫⁻ z in O, ENNReal.ofReal (k z) := by
      have hsym : ∀ x : Fin d → ℝ, k (x - y) = k (y - x) := by
        intro x
        rw [hk_symm (x - y), neg_sub]
      calc
        g y = ∫⁻ x in Ω, ENNReal.ofReal (k (y - x)) := by
          simp_rw [g, hsym]
        _ = ∫⁻ x, Ω.indicator (fun x => ENNReal.ofReal (k (y - x))) x := by
          rw [lintegral_indicator hΩ.measurableSet]
        _ = ∫⁻ x, O.indicator (fun z => ENNReal.ofReal (k z)) (y - x) := by
          congr 1
          ext x
          by_cases hx : x ∈ Ω
          · have hmem : y - x ∈ O := by
              show y - (y - x) ∈ Ω
              simpa using hx
            simp [hx, hmem]
          · have hmem : y - x ∉ O := by
              show y - (y - x) ∉ Ω
              simpa using hx
            simp [hx, hmem]
        _ = ∫⁻ z, O.indicator (fun z => ENNReal.ofReal (k z)) z :=
          lintegral_sub_left_eq_self (O.indicator (fun z => ENNReal.ofReal (k z))) y
        _ = ∫⁻ z in O, ENNReal.ofReal (k z) :=
          lintegral_indicator hO_open.measurableSet _
    intro hgy
    rw [hg_eq] at hgy
    have hkO_ofReal : ∀ᵐ z ∂(volume.restrict O), ENNReal.ofReal (k z) = 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hk_meas)).mp hgy
    have hkO : k =ᵐ[volume.restrict O] 0 := by
      filter_upwards [hkO_ofReal] with z hz
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (hk_nonneg z)
    exact hz₀ ⟨O, ⟨hO_open, hkO⟩, hz₀_O⟩
  -- Deduce `u = 0` a.e. on `Ωk`.
  have hu_omegaK : u =ᵐ[volume.restrict Ωk] 0 := by
    filter_upwards [hae_mul, ae_restrict_mem hΩk_meas] with y hmul hy
    have hsq0 : ENNReal.ofReal (|u y| ^ 2) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (hg_ne_zero y hy)
    have hle : |u y| ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hsq0
    have heq : |u y| ^ 2 = 0 := le_antisymm hle (sq_nonneg |u y|)
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp heq)
  -- Combine `u = 0` a.e. on `Ωk` and on `Ωkᶜ` to conclude `u = 0` a.e. on `ℝ^d`.
  rw [Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]
  have hmeas_zero : MeasurableSet {y : Fin d → ℝ | ¬ u y = 0} :=
    (hu_meas (measurableSet_singleton 0)).compl
  have h1 : volume ({y : Fin d → ℝ | ¬ u y = 0} ∩ Ωk) = 0 := by
    have h := ae_iff.mp hu_omegaK
    simp only [Pi.zero_apply] at h
    rwa [Measure.restrict_apply hmeas_zero] at h
  have h2 : volume ({y : Fin d → ℝ | ¬ u y = 0} ∩ Ωkᶜ) = 0 := by
    have h := ae_iff.mp hu_compl
    simp only [Pi.zero_apply] at h
    rwa [Measure.restrict_apply hmeas_zero] at h
  have hsub :
      {y : Fin d → ℝ | ¬ u y = 0} ⊆
        ({y : Fin d → ℝ | ¬ u y = 0} ∩ Ωk) ∪ ({y : Fin d → ℝ | ¬ u y = 0} ∩ Ωkᶜ) := by
    intro y hy
    by_cases h : y ∈ Ωk
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  exact measure_mono_null hsub (measure_union_null h1 h2)
