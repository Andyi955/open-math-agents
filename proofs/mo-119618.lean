import OMAStatements.S_mo_119618
import Mathlib

namespace OMA.P_mo_119618

private lemma leftMul_unit {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (g h : G) :
    OMA.S_mo_119618.leftMul g (stoneCechUnit h) = stoneCechUnit (g * h) :=
  stoneCechExtend_stoneCechUnit _ h

private lemma continuous_leftMul {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (g : G) :
    Continuous (OMA.S_mo_119618.leftMul g) :=
  continuous_stoneCechExtend _

private lemma stoneCechMul_unit_left {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (g : G) (y : StoneCech G) :
    OMA.S_mo_119618.stoneCechMul (stoneCechUnit g) y = OMA.S_mo_119618.leftMul g y :=
  stoneCechExtend_stoneCechUnit _ g

private lemma stoneCechMul_unit_unit {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (g h : G) :
    OMA.S_mo_119618.stoneCechMul (stoneCechUnit g) (stoneCechUnit h) =
      stoneCechUnit (g * h) := by
  rw [stoneCechMul_unit_left, leftMul_unit]

private lemma continuous_stoneCechMul_left {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (y : StoneCech G) :
    Continuous (fun x : StoneCech G => OMA.S_mo_119618.stoneCechMul x y) :=
  continuous_stoneCechExtend _

private lemma continuous_stoneCechMul_unit_left {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (g : G) :
    Continuous (fun y : StoneCech G => OMA.S_mo_119618.stoneCechMul (stoneCechUnit g) y) := by
  simpa only [stoneCechMul_unit_left] using continuous_leftMul g

private noncomputable def extendChar {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : G →* Circle) : StoneCech G → Circle :=
  stoneCechExtend (continuous_of_discreteTopology : Continuous fun g : G => χ g)

private lemma continuous_extendChar {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : G →* Circle) :
    Continuous (extendChar χ) :=
  continuous_stoneCechExtend _

private lemma extendChar_unit {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : G →* Circle) (g : G) :
    extendChar χ (stoneCechUnit g) = χ g :=
  stoneCechExtend_stoneCechUnit _ g

private lemma extendChar_mul_unit_left {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : G →* Circle) (g : G) (y : StoneCech G) :
    extendChar χ (OMA.S_mo_119618.stoneCechMul (stoneCechUnit g) y) =
      χ g * extendChar χ y := by
  have h :
      (fun y : StoneCech G =>
          extendChar χ (OMA.S_mo_119618.stoneCechMul (stoneCechUnit g) y)) =
        (fun y : StoneCech G => χ g * extendChar χ y) := by
    apply stoneCech_hom_ext
    · exact (continuous_extendChar χ).comp (continuous_stoneCechMul_unit_left g)
    · exact continuous_const.mul (continuous_extendChar χ)
    · ext h
      simp [Function.comp, stoneCechMul_unit_unit, extendChar_unit, map_mul]
  exact congr_fun h y

private lemma extendChar_mul {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : G →* Circle) (x y : StoneCech G) :
    extendChar χ (OMA.S_mo_119618.stoneCechMul x y) =
      extendChar χ x * extendChar χ y := by
  have h :
      (fun x : StoneCech G => extendChar χ (OMA.S_mo_119618.stoneCechMul x y)) =
        (fun x : StoneCech G => extendChar χ x * extendChar χ y) := by
    apply stoneCech_hom_ext
    · exact (continuous_extendChar χ).comp (continuous_stoneCechMul_left y)
    · exact (continuous_extendChar χ).mul continuous_const
    · ext g
      simp [Function.comp, extendChar_mul_unit_left, extendChar_unit]
  exact congr_fun h x

private noncomputable def eMap (t : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * t)

private lemma continuous_eMap : Continuous eMap :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private lemma eMap_add (x y : ℝ) : eMap (x + y) = eMap x * eMap y := by
  simp only [eMap, mul_add, Circle.exp_add]

private lemma eMap_zero : eMap 0 = 1 := by
  simp [eMap]

private lemma eMap_neg (x : ℝ) : eMap (-x) = (eMap x)⁻¹ := by
  simp only [eMap, mul_neg, Circle.exp_neg]

private lemma eMap_one : eMap 1 = 1 := by
  simp [eMap]

private lemma eMap_surjective : Function.Surjective eMap := by
  intro z
  refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
  simp only [eMap]
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

private noncomputable def chi0 : Multiplicative ℤ →* Circle where
  toFun g := eMap (((Multiplicative.toAdd g : ℤ) : ℝ) * Real.sqrt 2)
  map_one' := by simp [eMap_zero]
  map_mul' x y := by
    simp only [toAdd_mul, Int.cast_add, add_mul, eMap_add]

private lemma dense_subgroup_one_sqrt_two :
    Dense (AddSubgroup.closure ({1, Real.sqrt 2} : Set ℝ) : Set ℝ) := by
  set S : AddSubgroup ℝ := AddSubgroup.closure ({1, Real.sqrt 2} : Set ℝ)
  rcases S.dense_or_cyclic with hdense | ⟨a, ha⟩
  · exact hdense
  · exfalso
    have h1 : (1 : ℝ) ∈ AddSubgroup.closure ({a} : Set ℝ) := by
      rw [← ha]
      exact AddSubgroup.subset_closure (Set.mem_insert 1 _)
    have h2 : Real.sqrt 2 ∈ AddSubgroup.closure ({a} : Set ℝ) := by
      rw [← ha]
      exact AddSubgroup.subset_closure (Set.mem_insert_of_mem 1 (Set.mem_singleton _))
    rw [AddSubgroup.mem_closure_singleton] at h1 h2
    rcases h1 with ⟨m, hm⟩
    rcases h2 with ⟨n, hn⟩
    rw [zsmul_eq_mul] at hm hn
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hm
      exact zero_ne_one hm
    have hrat : (((n : ℚ) / (m : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff hm0, ← hn]
      calc
        (n : ℝ) = (n : ℝ) * 1 := by ring
        _ = (n : ℝ) * ((m : ℝ) * a) := by rw [hm]
        _ = (n : ℝ) * a * (m : ℝ) := by ring
    exact irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), hrat⟩

private lemma denseRange_chi0 : DenseRange chi0 := by
  set S : AddSubgroup ℝ := AddSubgroup.closure ({1, Real.sqrt 2} : Set ℝ)
  have hsub : eMap '' (S : Set ℝ) ⊆ Set.range chi0 := by
    rintro _ ⟨t, ht, rfl⟩
    induction ht using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, by simp [chi0, eMap_one, eMap_zero]⟩
      · exact ⟨Multiplicative.ofAdd (1 : ℤ), by simp [chi0]⟩
    | zero =>
      exact ⟨1, by simp [chi0, eMap_zero]⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨gx, hgx⟩
      rcases hy with ⟨gy, hgy⟩
      refine ⟨gx * gy, ?_⟩
      rw [map_mul, hgx, hgy, eMap_add]
    | neg x _ hx =>
      rcases hx with ⟨gx, hgx⟩
      refine ⟨gx⁻¹, ?_⟩
      rw [map_inv, hgx, eMap_neg]
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  calc
    Set.univ = eMap '' Set.univ := (Set.image_univ.trans eMap_surjective.range_eq).symm
    _ = eMap '' closure (S : Set ℝ) := by rw [dense_subgroup_one_sqrt_two.closure_eq]
    _ ⊆ closure (eMap '' (S : Set ℝ)) := image_closure_subset_closure_image continuous_eMap
    _ ⊆ closure (Set.range chi0) := closure_mono hsub

private lemma exists_discontinuous_circle_endomorphism :
    ∃ α : Circle →* Circle,
      (∀ q : ℚ, α (eMap (q : ℝ)) = 1) ∧ α (eMap (Real.sqrt 2)) ≠ 1 := by
  have hnotmem : Real.sqrt 2 ∉ Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    rw [Rat.smul_def, mul_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  obtain ⟨f, hf0, hfsqrt2⟩ :=
    LinearMap.exists_extend_of_notMem
      (0 : Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) →ₗ[ℚ] ℝ) hnotmem (1 / 2 : ℝ)
  have hf1 : f 1 = 0 := by
    have h1 : (1 : ℝ) ∈ Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) :=
      Submodule.subset_span (Set.mem_singleton 1)
    have := congr_arg (fun L => L ⟨1, h1⟩) hf0
    simpa using this
  let αFun : Circle → Circle := fun z => eMap (f (Complex.arg (z : ℂ) / (2 * Real.pi)))
  have hα_e : ∀ x : ℝ, αFun (eMap x) = eMap (f x) := by
    intro x
    set y : ℝ := Complex.arg ((eMap x : Circle) : ℂ) / (2 * Real.pi)
    have hey : eMap y = eMap x := by
      simp only [eMap, y]
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    have hdiff : ∃ m : ℤ, 2 * Real.pi * y = 2 * Real.pi * x + (m : ℝ) * (2 * Real.pi) :=
      Circle.exp_eq_exp.mp hey
    rcases hdiff with ⟨m, hm⟩
    have hyx : y = x + (m : ℝ) := by
      apply mul_left_cancel₀ Real.two_pi_pos.ne'
      linarith
    have hfy : f y = f x := by
      rw [hyx, map_add]
      have hm_smul : (m : ℝ) = (m : ℚ) • (1 : ℝ) := by
        rw [Rat.smul_def, mul_one, Rat.cast_intCast]
      rw [hm_smul, map_smul, hf1, smul_zero, add_zero]
    simp only [αFun, y, hfy]
  let α : Circle →* Circle :=
    { toFun := αFun
      map_one' := by
        rw [← eMap_zero, hα_e, map_zero, eMap_zero]
      map_mul' := by
        intro z w
        rcases eMap_surjective z with ⟨x, rfl⟩
        rcases eMap_surjective w with ⟨y, rfl⟩
        rw [← eMap_add, hα_e, hα_e, hα_e, map_add, eMap_add] }
  refine ⟨α, ?_, ?_⟩
  · intro q
    change αFun (eMap (q : ℝ)) = 1
    rw [hα_e]
    have hq_smul : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
    rw [hq_smul, map_smul, hf1, smul_zero, eMap_zero]
  · change αFun (eMap (Real.sqrt 2)) ≠ 1
    rw [hα_e, hfsqrt2]
    intro h1
    have h2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    have hpi : Circle.exp Real.pi = 1 := by
      simpa only [eMap, h2] using h1
    rcases Circle.exp_eq_one.mp hpi with ⟨n, hn⟩
    have h12 : (1 : ℝ) = 2 * (n : ℝ) := by
      apply mul_left_cancel₀ Real.pi_pos.ne'
      linarith
    have h12z : (1 : ℤ) = 2 * n := by exact_mod_cast h12
    omega

end OMA.P_mo_119618

theorem OMA.solution : type_of% @OMA.S_mo_119618.main := by
  let : TopologicalSpace (Multiplicative ℤ) := ⊥
  have : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  refine ⟨Multiplicative ℤ, inferInstance, ⊥, ⟨rfl⟩, ?_⟩
  let ψ : StoneCech (Multiplicative ℤ) → Circle := OMA.P_mo_119618.extendChar OMA.P_mo_119618.chi0
  have hψ_cont : Continuous ψ := OMA.P_mo_119618.continuous_extendChar OMA.P_mo_119618.chi0
  have hψ_surj : Function.Surjective ψ := by
    have hclosed : IsClosed (Set.range ψ) := (isCompact_range hψ_cont).isClosed
    have hsub : Set.range OMA.P_mo_119618.chi0 ⊆ Set.range ψ := by
      rintro _ ⟨g, rfl⟩
      exact ⟨stoneCechUnit g, OMA.P_mo_119618.extendChar_unit OMA.P_mo_119618.chi0 g⟩
    rw [← Set.range_eq_univ]
    apply Set.eq_univ_of_univ_subset
    calc
      Set.univ = closure (Set.range OMA.P_mo_119618.chi0) :=
        OMA.P_mo_119618.denseRange_chi0.closure_eq.symm
      _ ⊆ closure (Set.range ψ) := closure_mono hsub
      _ = Set.range ψ := hclosed.closure_eq
  obtain ⟨α, hα_rat, hα_sqrt2⟩ := OMA.P_mo_119618.exists_discontinuous_circle_endomorphism
  refine ⟨fun x => α (ψ x), ?_, ?_⟩
  · intro x y
    change α (OMA.P_mo_119618.extendChar OMA.P_mo_119618.chi0 (OMA.S_mo_119618.stoneCechMul x y)) =
      α (OMA.P_mo_119618.extendChar OMA.P_mo_119618.chi0 x) *
      α (OMA.P_mo_119618.extendChar OMA.P_mo_119618.chi0 y)
    rw [OMA.P_mo_119618.extendChar_mul, map_mul]
  · intro hγ_cont
    set K : Set (StoneCech (Multiplicative ℤ)) := (fun x => α (ψ x)) ⁻¹' {1}
    have hK_closed : IsClosed K := isClosed_singleton.preimage hγ_cont
    have hK_compact : IsCompact K := hK_closed.isCompact
    have hIm_closed : IsClosed (ψ '' K) := (hK_compact.image hψ_cont).isClosed
    have hrat_sub : OMA.P_mo_119618.eMap '' Set.range ((↑) : ℚ → ℝ) ⊆ ψ '' K := by
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      rcases hψ_surj (OMA.P_mo_119618.eMap (q : ℝ)) with ⟨x, hx⟩
      refine ⟨x, ?_, hx⟩
      show α (ψ x) ∈ ({1} : Set Circle)
      rw [Set.mem_singleton_iff, hx, hα_rat q]
    have hIm_univ : ψ '' K = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      calc
        Set.univ = OMA.P_mo_119618.eMap '' Set.univ :=
          (Set.image_univ.trans OMA.P_mo_119618.eMap_surjective.range_eq).symm
        _ = OMA.P_mo_119618.eMap '' closure (Set.range ((↑) : ℚ → ℝ)) := by
          rw [Rat.denseRange_cast.closure_eq]
        _ ⊆ closure (OMA.P_mo_119618.eMap '' Set.range ((↑) : ℚ → ℝ)) :=
          image_closure_subset_closure_image OMA.P_mo_119618.continuous_eMap
        _ ⊆ closure (ψ '' K) := closure_mono hrat_sub
        _ = ψ '' K := hIm_closed.closure_eq
    have hmem : OMA.P_mo_119618.eMap (Real.sqrt 2) ∈ ψ '' K := by
      rw [hIm_univ]
      trivial
    rcases hmem with ⟨x, hxK, hxψ⟩
    have hx1 : α (ψ x) = 1 := Set.mem_singleton_iff.mp hxK
    rw [hxψ] at hx1
    exact hα_sqrt2 hx1
