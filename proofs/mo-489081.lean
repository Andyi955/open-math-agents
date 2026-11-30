import OMAStatements.S_mo_489081

open scoped Polynomial NNReal WithZero RatFunc OMA.S_mo_489081

namespace OMA.P_mo_489081

private abbrev F2 := ZMod 2
private abbrev R2 := Polynomial F2
private abbrev K2 := RatFunc F2

/-- Counterexample polynomial `P_d(Y) = Y^d - T * Y^(d-1) - T ∈ F₂[T][Y]`, Eisenstein at `T`. -/
private noncomputable def counterPoly (d : ℕ) : Polynomial R2 :=
  Polynomial.X ^ d - Polynomial.C Polynomial.X * Polynomial.X ^ (d - 1) - Polynomial.C Polynomial.X

private lemma counterPoly_coeff (d : ℕ) (k : ℕ) :
    (counterPoly d).coeff k =
      (if k = d then (1 : R2) else 0) -
      (if k = d - 1 then (Polynomial.X : R2) else 0) -
      (if k = 0 then (Polynomial.X : R2) else 0) := by
  simp only [counterPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]

private lemma counterPoly_coeff_d (d : ℕ) (hd : 2 ≤ d) :
    (counterPoly d).coeff d = 1 := by
  rw [counterPoly_coeff d d]
  have h1 : d ≠ d - 1 := by omega
  have h2 : d ≠ 0 := by omega
  simp [h1, h2]

private lemma counterPoly_coeff_gt (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : d < k) :
    (counterPoly d).coeff k = 0 := by
  rw [counterPoly_coeff d k]
  have h1 : k ≠ d := by omega
  have h2 : k ≠ d - 1 := by omega
  have h3 : k ≠ 0 := by omega
  simp [h1, h2, h3]

private lemma counterPoly_coeff_zero (d : ℕ) (hd : 2 ≤ d) :
    (counterPoly d).coeff 0 = -(Polynomial.X : R2) := by
  rw [counterPoly_coeff d 0]
  have h1 : (0 : ℕ) ≠ d := by omega
  have h2 : (0 : ℕ) ≠ d - 1 := by omega
  simp [h1, h2]

private lemma counterPoly_natDegree (d : ℕ) (hd : 2 ≤ d) :
    (counterPoly d).natDegree = d := by
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => counterPoly_coeff_gt d hd hk)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [counterPoly_coeff_d d hd]
    exact one_ne_zero

private lemma counterPoly_monic (d : ℕ) (hd : 2 ≤ d) :
    (counterPoly d).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, counterPoly_natDegree d hd,
    counterPoly_coeff_d d hd]

private lemma counterPoly_irreducible (d : ℕ) (hd : 2 ≤ d) :
    Irreducible (counterPoly d) := by
  let I : Ideal R2 := Ideal.span {(Polynomial.X : R2)}
  have hI_prime : I.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hmonic : (counterPoly d).Monic := counterPoly_monic d hd
  have hdeg : (counterPoly d).natDegree = d := counterPoly_natDegree d hd
  apply Polynomial.irreducible_of_eisenstein_criterion hI_prime
  · rw [hmonic.leadingCoeff]
    intro h1
    exact hI_prime.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
  · intro n hn
    have hnd : n < d := by
      have hne : counterPoly d ≠ 0 := hmonic.ne_zero
      rw [Polynomial.degree_eq_natDegree hne, hdeg] at hn
      exact WithBot.coe_lt_coe.mp hn
    rw [counterPoly_coeff d n]
    have hnd' : n ≠ d := Nat.ne_of_lt hnd
    simp only [hnd', ↓reduceIte, zero_sub]
    apply Ideal.sub_mem
    · apply neg_mem
      split_ifs
      · exact Ideal.subset_span rfl
      · exact Ideal.zero_mem I
    · split_ifs
      · exact Ideal.subset_span rfl
      · exact Ideal.zero_mem I
  · rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
    exact WithBot.coe_lt_coe.mpr (by omega : 0 < d)
  · rw [counterPoly_coeff_zero d hd, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdvd
    have hne : (-(Polynomial.X : R2)) ≠ 0 := neg_ne_zero.mpr Polynomial.X_ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    simp at hle
  · exact hmonic.isPrimitive

private lemma counterPoly_coeff_natDegree_le (d : ℕ) (hd : 2 ≤ d) (j : ℕ) :
    ((counterPoly d).coeff j).natDegree ≤ 1 := by
  rw [counterPoly_coeff d j]
  split_ifs <;> first | omega | simp

private lemma norm_algebraMap_X_infty :
    ‖algebraMap K2 (OMA.S_mo_489081.InftyField F2) RatFunc.X‖ = 2 := by
  change (Valued.v.norm (algebraMap K2 (OMA.S_mo_489081.InftyField F2) RatFunc.X) : ℝ) = 2
  rw [Valuation.norm_def]
  change ((OMA.S_mo_489081.zpow2Hom
    (MonoidWithZeroHom.ValueGroup₀.embedding
      (Valued.v.restrict (algebraMap K2 (OMA.S_mo_489081.InftyField F2) RatFunc.X))) : ℝ≥0) : ℝ) = 2
  rw [Valuation.embedding_restrict]
  rw [RatFunc.valuedCompletionAtInfty.def]
  change ((OMA.S_mo_489081.zpow2Hom
    ((RatFunc.inftyValued F2).extensionValuation
      (@UniformSpace.Completion.coe' K2 (RatFunc.inftyValued F2).toUniformSpace RatFunc.X)) : ℝ≥0) : ℝ) = 2
  rw [@Valued.extensionValuation_apply_coe K2 _ ℤᵐ⁰ _ (RatFunc.inftyValued F2),
    RatFunc.inftyValued.def, ← RatFunc.inftyValuation_apply, RatFunc.inftyValuation.X]
  change (((2 : ℝ≥0) ^ (1 : ℤ) : ℝ≥0) : ℝ) = 2
  norm_num

private lemma norm_algebraMap_X_algCl :
    ‖algebraMap K2 (OMA.S_mo_489081.AlgClInfty F2) RatFunc.X‖ = 2 := by
  have htower : algebraMap K2 (OMA.S_mo_489081.AlgClInfty F2) RatFunc.X =
      algebraMap (OMA.S_mo_489081.InftyField F2) (OMA.S_mo_489081.AlgClInfty F2)
        (algebraMap K2 (OMA.S_mo_489081.InftyField F2) RatFunc.X) := rfl
  rw [htower]
  change spectralNorm (OMA.S_mo_489081.InftyField F2) (OMA.S_mo_489081.AlgClInfty F2)
    (algebraMap (OMA.S_mo_489081.InftyField F2) (OMA.S_mo_489081.AlgClInfty F2)
      (algebraMap K2 (OMA.S_mo_489081.InftyField F2) RatFunc.X)) = 2
  rw [spectralNorm_extends, norm_algebraMap_X_infty]

private lemma norm_ge_two_of_root_and_one_lt (d : ℕ) (hd : 2 ≤ d)
    (r : OMA.S_mo_489081.AlgClInfty F2)
    (hroot : Polynomial.aeval r
      ((counterPoly d).map (algebraMap R2 K2)) = 0)
    (hr1 : 1 < ‖r‖) : 2 ≤ ‖r‖ := by
  by_contra hlt
  push Not at hlt
  set T : OMA.S_mo_489081.AlgClInfty F2 :=
    algebraMap K2 (OMA.S_mo_489081.AlgClInfty F2) RatFunc.X
  have hT : ‖T‖ = 2 := norm_algebraMap_X_algCl
  have hpoly : r ^ d - T * r ^ (d - 1) - T = 0 := by
    have hmap : ((counterPoly d).map (algebraMap R2 K2)) =
        Polynomial.X ^ d - Polynomial.C RatFunc.X * Polynomial.X ^ (d - 1) -
          Polynomial.C RatFunc.X := by
      simp [counterPoly, RatFunc.algebraMap_X]
    rw [hmap] at hroot
    simpa [T, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using hroot
  have heq : T * r ^ (d - 1) = r ^ d - T := by
    linear_combination -hpoly
  have hultra : ‖r ^ d - T‖ ≤ max ‖r ^ d‖ ‖T‖ := by
    have h1 := IsUltrametricDist.norm_add_le_max (r ^ d) (-T)
    simpa [sub_eq_add_neg, norm_neg] using h1
  rw [← heq, norm_mul, norm_pow, norm_pow, hT] at hultra
  have hrpos : 0 < ‖r‖ ^ (d - 1) := by positivity
  have hlt1 : ‖r‖ ^ d < 2 * ‖r‖ ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1, pow_succ, mul_comm]
    exact mul_lt_mul_of_pos_right hlt hrpos
  have hlt2 : 2 < 2 * ‖r‖ ^ (d - 1) := by
    have hpow : (1 : ℝ) < ‖r‖ ^ (d - 1) := one_lt_pow₀ hr1 (by omega : d - 1 ≠ 0)
    linarith
  have hmax : max (‖r‖ ^ d) 2 < 2 * ‖r‖ ^ (d - 1) := max_lt hlt1 hlt2
  linarith

private lemma norm_multiset_prod_le_one {L : Type*} [NormedField L] (s : Multiset L)
    (hs : ∀ r ∈ s, ‖r‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ‖s.prod‖ ≤ 1 := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    nlinarith [norm_nonneg a, norm_nonneg s.prod]

private lemma exists_root_norm_ge_two (d : ℕ) (hd : 2 ≤ d) :
    ∃ r : OMA.S_mo_489081.AlgClInfty F2,
      Polynomial.aeval r ((counterPoly d).map (algebraMap R2 K2)) = 0 ∧ 2 ≤ ‖r‖ := by
  let PK : Polynomial K2 := (counterPoly d).map (algebraMap R2 K2)
  let PM : Polynomial (OMA.S_mo_489081.AlgClInfty F2) :=
    PK.map (algebraMap K2 (OMA.S_mo_489081.AlgClInfty F2))
  have hPM_monic : PM.Monic :=
    ((counterPoly_monic d hd).map (algebraMap R2 K2)).map _
  have hPM_splits : PM.Splits := IsAlgClosed.splits PM
  have hPM_prod : PM = (PM.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    hPM_splits.eq_prod_roots_of_monic hPM_monic
  have hcoeff0 :
      PM.coeff 0 = (-1 : OMA.S_mo_489081.AlgClInfty F2) ^ PM.roots.card * PM.roots.prod := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    conv_lhs => rw [hPM_prod]
    rw [Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    have hneg : ∀ s : Multiset (OMA.S_mo_489081.AlgClInfty F2),
        (s.map (fun a => -a)).prod = (-1) ^ s.card * s.prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp [ih, pow_succ]
        ring
    exact hneg PM.roots
  have hPM_coeff0 : PM.coeff 0 = -(algebraMap K2 (OMA.S_mo_489081.AlgClInfty F2) RatFunc.X) := by
    simp [PM, PK, Polynomial.coeff_map, counterPoly_coeff_zero d hd, RatFunc.algebraMap_X]
  have hprod_norm : ‖PM.roots.prod‖ = 2 := by
    have h1 : ‖PM.coeff 0‖ = 2 := by
      rw [hPM_coeff0, norm_neg, norm_algebraMap_X_algCl]
    rw [hcoeff0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h1
    exact h1
  have hex : ∃ r ∈ PM.roots, 1 < ‖r‖ := by
    by_contra hall
    push Not at hall
    have hle1 : ‖PM.roots.prod‖ ≤ 1 := norm_multiset_prod_le_one PM.roots hall
    linarith
  obtain ⟨r, hr, hr1⟩ := hex
  have hroot : Polynomial.aeval r PK = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hr
  exact ⟨r, hroot, norm_ge_two_of_root_and_one_lt d hd r hroot hr1⟩

private lemma bddAbove_size_set (α : AlgebraicClosure K2) :
    BddAbove ({r : ℝ | ∃ β : OMA.S_mo_489081.Omega F2, β ≠ 0 ∧
      Polynomial.aeval β (minpoly K2 α) = 0 ∧ r = OMA.S_mo_489081.degOmega β} ∪
      {(OMA.S_mo_489081.denomDeg α : ℝ)}) := by
  classical
  let P : Polynomial (OMA.S_mo_489081.Omega F2) :=
    (minpoly K2 α).map (algebraMap K2 (OMA.S_mo_489081.Omega F2))
  have hmonic : (minpoly K2 α).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hPne : P ≠ 0 := (hmonic.map _).ne_zero
  have hsub : {r : ℝ | ∃ β : OMA.S_mo_489081.Omega F2, β ≠ 0 ∧
      Polynomial.aeval β (minpoly K2 α) = 0 ∧ r = OMA.S_mo_489081.degOmega β} ⊆
      (OMA.S_mo_489081.degOmega '' (P.roots.toFinset : Set (OMA.S_mo_489081.Omega F2))) := by
    rintro r ⟨β, _, hβ, rfl⟩
    refine ⟨β, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
    simpa [P, Polynomial.aeval_def, Polynomial.eval_map] using hβ
  have hfin : Set.Finite ({r : ℝ | ∃ β : OMA.S_mo_489081.Omega F2, β ≠ 0 ∧
      Polynomial.aeval β (minpoly K2 α) = 0 ∧ r = OMA.S_mo_489081.degOmega β} ∪
      {(OMA.S_mo_489081.denomDeg α : ℝ)}) :=
    ((P.roots.toFinset.finite_toSet.image _).subset hsub).union (Set.finite_singleton _)
  exact hfin.bddAbove

private lemma counterexample_for_d (d : ℕ) (hd : 2 ≤ d) :
    ∃ α : AlgebraicClosure K2,
      1 ≤ OMA.S_mo_489081.size α ∧ OMA.S_mo_489081.weilHeight α ≤ 1 / (d : ℝ) := by
  let P : Polynomial R2 := counterPoly d
  let PK : Polynomial K2 := P.map (algebraMap R2 K2)
  have hP_monic : P.Monic := counterPoly_monic d hd
  have hP_irr : Irreducible P := counterPoly_irreducible d hd
  have hPK_monic : PK.Monic := hP_monic.map (algebraMap R2 K2)
  have hPK_irr : Irreducible PK :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_monic.isPrimitive).mp
      hP_irr
  have hPK_deg : PK.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hPK_monic.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R2 K2),
      counterPoly_natDegree d hd]
    intro h
    have hd0 : d = 0 := WithBot.coe_eq_coe.mp h
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K2) PK hPK_deg
  have hmin : minpoly K2 α = PK :=
    (minpoly.eq_of_irreducible_of_monic hPK_irr hα hPK_monic).symm
  refine ⟨α, ?_, ?_⟩
  · -- Show `1 ≤ size α`
    obtain ⟨r, hr_root, hr_norm⟩ := exists_root_norm_ge_two d hd
    let β : OMA.S_mo_489081.Omega F2 := UniformSpace.Completion.coeRingHom r
    have hβ_norm : ‖β‖ = ‖r‖ := UniformSpace.Completion.norm_coe r
    have hβ_ne : β ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hβ_norm
      linarith
    have hβ_root : Polynomial.aeval β (minpoly K2 α) = 0 := by
      rw [hmin, Polynomial.aeval_def]
      change PK.eval₂
        ((UniformSpace.Completion.coeRingHom :
            OMA.S_mo_489081.AlgClInfty F2 →+* OMA.S_mo_489081.Omega F2).comp
          (algebraMap K2 (OMA.S_mo_489081.AlgClInfty F2)))
        (UniformSpace.Completion.coeRingHom r) = 0
      rw [← Polynomial.hom_eval₂]
      change UniformSpace.Completion.coeRingHom (Polynomial.aeval r PK) = 0
      rw [hr_root, map_zero]
    have hdeg_ge : (1 : ℝ) ≤ OMA.S_mo_489081.degOmega β := by
      rw [OMA.S_mo_489081.degOmega, hβ_norm]
      have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      rw [← h1]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr_norm
    exact le_trans hdeg_ge
      (le_csSup (bddAbove_size_set α) (Or.inl ⟨β, hβ_ne, hβ_root, rfl⟩))
  · -- Show `weilHeight α ≤ 1 / d`
    have hbdd : BddBelow {h : ℝ | ∃ Q : Polynomial R2, Q.IsPrimitive ∧ Irreducible Q ∧
        Polynomial.aeval α (Q.map (algebraMap R2 K2)) = 0 ∧
        h = (((Finset.range (Q.natDegree + 1)).sup (fun j => (Q.coeff j).natDegree) : ℕ) : ℝ) /
          (Q.natDegree : ℝ)} := by
      refine ⟨0, ?_⟩
      rintro h ⟨Q, _, _, _, rfl⟩
      positivity
    have hmem : (((Finset.range (P.natDegree + 1)).sup
        (fun j => (P.coeff j).natDegree) : ℕ) : ℝ) / (P.natDegree : ℝ) ∈
        {h : ℝ | ∃ Q : Polynomial R2, Q.IsPrimitive ∧ Irreducible Q ∧
          Polynomial.aeval α (Q.map (algebraMap R2 K2)) = 0 ∧
          h = (((Finset.range (Q.natDegree + 1)).sup (fun j => (Q.coeff j).natDegree) : ℕ) : ℝ) /
            (Q.natDegree : ℝ)} :=
      ⟨P, hP_monic.isPrimitive, hP_irr, hα, rfl⟩
    have hle := csInf_le hbdd hmem
    have hsup : (Finset.range (P.natDegree + 1)).sup (fun j => (P.coeff j).natDegree) ≤ 1 := by
      rw [Finset.sup_le_iff]
      intro j _
      exact counterPoly_coeff_natDegree_le d hd j
    have hsupR : (((Finset.range (P.natDegree + 1)).sup
        (fun j => (P.coeff j).natDegree) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hsup
    have hdegP : (P.natDegree : ℝ) = (d : ℝ) := by
      exact_mod_cast counterPoly_natDegree d hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    calc OMA.S_mo_489081.weilHeight α
        ≤ (((Finset.range (P.natDegree + 1)).sup
            (fun j => (P.coeff j).natDegree) : ℕ) : ℝ) / (P.natDegree : ℝ) := hle
      _ = (((Finset.range (P.natDegree + 1)).sup
            (fun j => (P.coeff j).natDegree) : ℕ) : ℝ) / (d : ℝ) := by rw [hdegP]
      _ ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_right hsupR hdpos.le

end OMA.P_mo_489081

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489081.main) := by
  intro hmain
  obtain ⟨c₁, c₂, hc₁, _, hbound⟩ := hmain (ZMod 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c₁)
  let d : ℕ := max n 2
  have hd : 2 ≤ d := le_max_right n 2
  have hnd : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left n 2
  have h1c : 1 / c₁ < (d : ℝ) := lt_of_lt_of_le hn hnd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlt : 1 / (d : ℝ) < c₁ := by
    rw [div_lt_iff₀ hdpos]
    rw [div_lt_iff₀ hc₁] at h1c
    linarith
  obtain ⟨α, hsize, hheight⟩ := OMA.P_mo_489081.counterexample_for_d d hd
  have h1 := (hbound α).1
  have h2 : c₁ ≤ c₁ * OMA.S_mo_489081.size α := by nlinarith
  linarith
