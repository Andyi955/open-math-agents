import OMAStatements.S_mo_176755
import Mathlib

namespace OMA.MO176755

open Filter OMA.S_mo_176755

section Proof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-dimensional real subspace spanned by `a : E`. -/
private abbrev lineSubmodule (a : E) : Submodule ℝ E :=
  Submodule.span ℝ ({a} : Set E)

private lemma lineSubmodule_isClosed (a : E) :
    IsClosed (lineSubmodule a : Set E) := by
  have : FiniteDimensional ℝ (lineSubmodule a) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton a)
  exact (lineSubmodule a).closed_of_finiteDimensional

/-- The infimum `inf_{t ∈ ℝ} ‖x - t • a‖` equals the quotient norm of `x` in `E ⧸ ℝ • a`. -/
private lemma sInf_dist_line_eq_quotient_norm (a x : E) :
    sInf (Set.range fun t : ℝ => ‖x - t • a‖) =
      ‖(Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a)‖ := by
  have : IsClosed (lineSubmodule a : Set E) := lineSubmodule_isClosed a
  set L : Submodule ℝ E := lineSubmodule a
  set S : Set ℝ := Set.range fun t : ℝ => ‖x - t • a‖
  have hS_ne : S.Nonempty := ⟨‖x - (0 : ℝ) • a‖, 0, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact norm_nonneg _
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨y, hy_eq, hy_lt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := L) x : E ⧸ L) hε
    have hmem : x - y ∈ L := by
      have hsub : (Submodule.Quotient.mk (p := L) (x - y) : E ⧸ L) = 0 := by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hy_eq.symm
      exact (Submodule.Quotient.mk_eq_zero L).mp hsub
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hy : y = x - t • a := by
      rw [ht]
      abel
    have hle : sInf S ≤ ‖x - t • a‖ := csInf_le hS_bdd ⟨t, rfl⟩
    rw [← hy] at hle
    exact le_trans hle hy_lt.le
  · apply le_csInf hS_ne
    rintro _ ⟨t, rfl⟩
    have hta : t • a ∈ L := Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
    have hmk : (Submodule.Quotient.mk (p := L) (x - t • a) : E ⧸ L) =
        Submodule.Quotient.mk (p := L) x := by
      rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero L).mpr hta, sub_zero]
    rw [← hmk]
    exact Submodule.Quotient.norm_mk_le L (x - t • a)

/-- Characterization of the König-Wittstock norm via the quotient `E ⧸ ℝ • a`. -/
private lemma kw_eq (ℓ : E →ₗ[ℝ] ℝ) (a x : E) :
    konigWittstockNorm ℓ a x =
      |ℓ x| + ‖(Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a)‖ := by
  unfold konigWittstockNorm
  rw [sInf_dist_line_eq_quotient_norm]

/-- The König-Wittstock functional is a norm on `E` whenever `ℓ a = 1`. -/
private lemma kw_isRealNorm (ℓ : E →ₗ[ℝ] ℝ) (a : E) (ha : ℓ a = 1) :
    IsRealNorm (konigWittstockNorm ℓ a) := by
  have : IsClosed (lineSubmodule a : Set E) := lineSubmodule_isClosed a
  refine
    { nonneg := fun x => by
        rw [kw_eq]
        exact add_nonneg (abs_nonneg _) (norm_nonneg _)
      eq_zero_iff := fun x => by
        rw [kw_eq]
        constructor
        · intro h
          have h1 : |ℓ x| = 0 := by
            linarith [abs_nonneg (ℓ x),
              norm_nonneg (Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a)]
          have h2 : ‖(Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a)‖ = 0 := by
            linarith [abs_nonneg (ℓ x),
              norm_nonneg (Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a)]
          have hlx : ℓ x = 0 := abs_eq_zero.mp h1
          have hmk : (Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a) = 0 :=
            norm_eq_zero.mp h2
          have hmem : x ∈ lineSubmodule a := (Submodule.Quotient.mk_eq_zero _).mp hmk
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
          have ht0 : t = 0 := by
            have := congrArg ℓ ht
            simp [map_smul, smul_eq_mul, ha, hlx] at this
            exact this
          rw [← ht, ht0, zero_smul]
        · intro hx
          subst hx
          simp
      smul := fun c x => by
        rw [kw_eq, kw_eq, map_smul, smul_eq_mul, abs_mul, Submodule.Quotient.mk_smul,
          norm_smul, Real.norm_eq_abs]
        ring
      triangle := fun x y => by
        rw [kw_eq, kw_eq, kw_eq, map_add, Submodule.Quotient.mk_add]
        have h1 : |ℓ x + ℓ y| ≤ |ℓ x| + |ℓ y| := abs_add_le _ _
        have h2 :
            ‖(Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a) +
              Submodule.Quotient.mk (p := lineSubmodule a) y‖ ≤
            ‖(Submodule.Quotient.mk (p := lineSubmodule a) x : E ⧸ lineSubmodule a)‖ +
              ‖(Submodule.Quotient.mk (p := lineSubmodule a) y : E ⧸ lineSubmodule a)‖ :=
          norm_add_le _ _
        linarith }

/-- The König-Wittstock norm on a real Banach space is complete whenever `ℓ a = 1`. -/
private lemma kw_isCompleteNorm [CompleteSpace E] (ℓ : E →ₗ[ℝ] ℝ) (a : E) (ha : ℓ a = 1) :
    IsCompleteNorm (konigWittstockNorm ℓ a) := by
  have : IsClosed (lineSubmodule a : Set E) := lineSubmodule_isClosed a
  set L : Submodule ℝ E := lineSubmodule a
  intro x hC
  have hC_real : CauchySeq (fun n => ℓ (x n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hC ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    have hlt := hK m hm n hn
    rw [kw_eq] at hlt
    have hdist : dist (ℓ (x m)) (ℓ (x n)) = |ℓ (x m - x n)| := by
      rw [Real.dist_eq, map_sub]
    rw [hdist]
    linarith [norm_nonneg (Submodule.Quotient.mk (p := L) (x m - x n) : E ⧸ L)]
  have hC_quot : CauchySeq (fun n => (Submodule.Quotient.mk (p := L) (x n) : E ⧸ L)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hC ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    have hlt := hK m hm n hn
    rw [kw_eq] at hlt
    have hdist :
        dist (Submodule.Quotient.mk (p := L) (x m) : E ⧸ L)
          (Submodule.Quotient.mk (p := L) (x n) : E ⧸ L) =
        ‖(Submodule.Quotient.mk (p := L) (x m - x n) : E ⧸ L)‖ := by
      rw [dist_eq_norm, ← Submodule.Quotient.mk_sub]
    rw [hdist]
    linarith [abs_nonneg (ℓ (x m - x n))]
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete hC_real
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hC_quot
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective L q
  refine ⟨y + (α - ℓ y) • a, ?_⟩
  have hℓz : ℓ (y + (α - ℓ y) • a) = α := by
    simp [map_add, map_smul, smul_eq_mul, ha]
  have hqz : (Submodule.Quotient.mk (p := L) (y + (α - ℓ y) • a) : E ⧸ L) = q := by
    have hmem : (α - ℓ y) • a ∈ L := Submodule.mem_span_singleton.mpr ⟨α - ℓ y, rfl⟩
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero L).mpr hmem, add_zero, hy]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hα (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hq (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun n hn => ?_⟩
  have hn₁ : K₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : K₂ ≤ n := le_trans (le_max_right _ _) hn
  have h1 : |ℓ (x n - (y + (α - ℓ y) • a))| < ε / 2 := by
    have := hK₁ n hn₁
    rw [Real.dist_eq] at this
    simpa [map_sub, hℓz] using this
  have h2 : ‖(Submodule.Quotient.mk (p := L) (x n - (y + (α - ℓ y) • a)) : E ⧸ L)‖ < ε / 2 := by
    have := hK₂ n hn₂
    rw [dist_eq_norm] at this
    simpa [Submodule.Quotient.mk_sub, hqz] using this
  rw [kw_eq]
  linarith

private lemma main_proof :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ℓ : E →ₗ[ℝ] ℝ) (a : E),
      ℓ a = 1 →
      IsRealNorm (konigWittstockNorm ℓ a) ∧ IsCompleteNorm (konigWittstockNorm ℓ a) :=
  fun _ _ _ _ ℓ a ha => ⟨kw_isRealNorm ℓ a ha, kw_isCompleteNorm ℓ a ha⟩

end Proof

end OMA.MO176755

theorem OMA.solution : type_of% @OMA.S_mo_176755.main :=
  OMA.MO176755.main_proof
