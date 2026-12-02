import OMAStatements.S_mo_480138
import Mathlib

/-!
# Disproof of MathOverflow 480138 (Case II, Question 4)

Credit: @Andyi955

We refute the multivariable statement at `n = 2` using the 4 polynomials
`f 0 = y`, `f 1 = x^2`, `f 2 = x * y`, `f 3 = x^3` in `ℂ[x, y]`.
They are irredundant and generate the maximal proper subalgebra
`M = {p ∈ ℂ[x, y] | coeff (1, 0) p = 0}` of codimension 1. Any proper subalgebra containing `M`
equals `M`. If `M = ℂ[g 0, g 1, g 2]`, then the linear map
`Φ(p) = (coeff (0, 1) p, coeff (2, 0) p, coeff (1, 1) p, coeff (3, 0) p)` maps `M` into the
span of `{Φ(g 0), Φ(g 1), Φ(g 2)}` (since `Φ(u * v) = 0` whenever `u, v ∈ M` vanish at `(0, 0)`),
contradicting that `Φ(f 0), ..., Φ(f 3)` form the standard basis of `ℂ^4`.
-/

namespace OMA.MO480138Disproof

noncomputable section

private abbrev P := MvPolynomial (Fin 2) ℂ

private def X0 : P := MvPolynomial.X 0
private def X1 : P := MvPolynomial.X 1

private def e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private def e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
private def e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
private def e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private def e30 : Fin 2 →₀ ℕ := Finsupp.single 0 3

private def target : Fin 4 → (Fin 2 →₀ ℕ) := ![e01, e20, e11, e30]

private def f : Fin 4 → P := ![X1, X0 ^ 2, X0 * X1, X0 ^ 3]

private lemma finsupp_fin2_ext {a b : Fin 2 →₀ ℕ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma e10_ne_zero : e10 ≠ 0 := by
  intro h
  have := congrArg (fun x => x 0) h
  simp [e10] at this

private lemma target_ne_zero (j : Fin 4) : target j ≠ 0 := by
  fin_cases j <;> intro h
  · have := congrArg (fun x => x 1) h; simp [target, e01] at this
  · have := congrArg (fun x => x 0) h; simp [target, e20] at this
  · have := congrArg (fun x => x 0) h; simp [target, e11] at this
  · have := congrArg (fun x => x 0) h; simp [target, e30] at this

private lemma target_ne_e10 (j : Fin 4) : target j ≠ e10 := by
  fin_cases j <;> intro h
  · have := congrArg (fun x => x 0) h; simp [target, e01, e10] at this
  · have := congrArg (fun x => x 0) h; simp [target, e20, e10] at this
  · have := congrArg (fun x => x 1) h; simp [target, e11, e10] at this
  · have := congrArg (fun x => x 0) h; simp [target, e30, e10] at this

private lemma target_injective : Function.Injective target := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso
  · have := congrArg (fun x => x 0) hij; simp [target, e01, e20] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e01, e11] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e01, e30] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e20, e01] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e20, e11] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e20, e30] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e11, e01] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e11, e20] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e11, e30] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e30, e01] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e30, e20] at this
  · have := congrArg (fun x => x 0) hij; simp [target, e30, e11] at this

private lemma f_eq_monomial (j : Fin 4) : f j = MvPolynomial.monomial (target j) 1 := by
  fin_cases j
  · simp [f, target, e01, X1, MvPolynomial.X]
  · simp [f, target, e20, X0, MvPolynomial.X_pow_eq_monomial]
  · simp [f, target, e11, X0, X1, MvPolynomial.X, MvPolynomial.monomial_mul]
  · simp [f, target, e30, X0, MvPolynomial.X_pow_eq_monomial]

private def M : Subalgebra ℂ P where
  carrier := {p : P | MvPolynomial.coeff e10 p = 0}
  mul_mem' {p q} hp hq := by
    change MvPolynomial.coeff e10 (p * q) = 0
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨d1, d2⟩ hd
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hd
    have h0 : d1 0 + d2 0 = 1 := by simpa [e10] using congrArg (fun x => x 0) hd
    have h1 : d1 1 + d2 1 = 0 := by simpa [e10] using congrArg (fun x => x 1) hd
    have hcase : d1 = e10 ∨ d2 = e10 := by
      by_cases ha : d1 0 = 0
      · right; apply finsupp_fin2_ext <;> simp [e10] <;> omega
      · left; apply finsupp_fin2_ext <;> simp [e10] <;> omega
    rcases hcase with rfl | rfl
    · simp [show MvPolynomial.coeff e10 p = 0 from hp]
    · simp [show MvPolynomial.coeff e10 q = 0 from hq]
  one_mem' := by
    change MvPolynomial.coeff e10 (1 : P) = 0
    rw [MvPolynomial.coeff_one, if_neg e10_ne_zero.symm]
  add_mem' {p q} hp hq := by
    change MvPolynomial.coeff e10 (p + q) = 0
    rw [MvPolynomial.coeff_add, hp, hq, add_zero]
  zero_mem' := by
    change MvPolynomial.coeff e10 (0 : P) = 0
    simp
  algebraMap_mem' c := by
    change MvPolynomial.coeff e10 (MvPolynomial.C c) = 0
    rw [MvPolynomial.coeff_C, if_neg e10_ne_zero.symm]

private lemma f_mem_M (j : Fin 4) : f j ∈ M := by
  change MvPolynomial.coeff e10 (f j) = 0
  rw [f_eq_monomial, MvPolynomial.coeff_monomial, if_neg (target_ne_e10 j)]

private lemma X0_not_mem_M : X0 ∉ M := by
  intro h
  have h1 : MvPolynomial.coeff e10 X0 = 0 := h
  have h2 : MvPolynomial.coeff e10 X0 = 1 := by
    simp [X0, e10, MvPolynomial.coeff_X]
  rw [h2] at h1
  exact one_ne_zero h1

private def Phi : P →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun p j := MvPolynomial.coeff (target j) p
  map_add' p q := by ext j; simp [MvPolynomial.coeff_add]
  map_smul' c p := by ext j; simp [MvPolynomial.coeff_smul]

private lemma Phi_C (c : ℂ) : Phi (MvPolynomial.C c) = 0 := by
  ext j
  change MvPolynomial.coeff (target j) (MvPolynomial.C c) = 0
  rw [MvPolynomial.coeff_C, if_neg (target_ne_zero j).symm]

private lemma Phi_f (j : Fin 4) : Phi (f j) = Pi.single j 1 := by
  ext k
  change MvPolynomial.coeff (target k) (f j) = (Pi.single j (1 : ℂ) : Fin 4 → ℂ) k
  rw [f_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hkj : j = k
  · subst hkj; simp
  · rw [if_neg (fun h => hkj (target_injective h))]
    simp [Pi.single_eq_of_ne (Ne.symm hkj)]

private lemma Phi_mul_zero {u v : P} (huM : u ∈ M) (hvM : v ∈ M)
    (hu0 : MvPolynomial.coeff 0 u = 0) (hv0 : MvPolynomial.coeff 0 v = 0) :
    Phi (u * v) = 0 := by
  ext j
  change MvPolynomial.coeff (target j) (u * v) = 0
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨d1, d2⟩ hd
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hd
  have h0 := congrArg (fun x => x 0) hd
  have h1 := congrArg (fun x => x 1) hd
  have hcase : d1 = 0 ∨ d1 = e10 ∨ d2 = 0 ∨ d2 = e10 := by
    fin_cases j
    · simp [target, e01] at h0 h1
      by_cases hb : d1 1 = 0
      · left; apply finsupp_fin2_ext <;> simp <;> omega
      · right; right; left; apply finsupp_fin2_ext <;> simp <;> omega
    · simp [target, e20] at h0 h1
      by_cases ha0 : d1 0 = 0
      · left; apply finsupp_fin2_ext <;> simp <;> omega
      · by_cases ha1 : d1 0 = 1
        · right; left; apply finsupp_fin2_ext <;> simp [e10] <;> omega
        · right; right; left; apply finsupp_fin2_ext <;> simp <;> omega
    · simp [target, e11] at h0 h1
      by_cases ha0 : d1 0 = 0
      · by_cases hb0 : d1 1 = 0
        · left; apply finsupp_fin2_ext <;> simp <;> omega
        · right; right; right; apply finsupp_fin2_ext <;> simp [e10] <;> omega
      · by_cases hb0 : d1 1 = 0
        · right; left; apply finsupp_fin2_ext <;> simp [e10] <;> omega
        · right; right; left; apply finsupp_fin2_ext <;> simp <;> omega
    · simp [target, e30] at h0 h1
      by_cases ha0 : d1 0 = 0
      · left; apply finsupp_fin2_ext <;> simp <;> omega
      · by_cases ha1 : d1 0 = 1
        · right; left; apply finsupp_fin2_ext <;> simp [e10] <;> omega
        · by_cases ha2 : d1 0 = 2
          · right; right; right; apply finsupp_fin2_ext <;> simp [e10] <;> omega
          · right; right; left; apply finsupp_fin2_ext <;> simp <;> omega
  rcases hcase with rfl | rfl | rfl | rfl
  · simp [hu0]
  · simp [show MvPolynomial.coeff e10 u = 0 from huM]
  · simp [hv0]
  · simp [show MvPolynomial.coeff e10 v = 0 from hvM]

private lemma Phi_mul_of_mem_M {p q : P} (hp : p ∈ M) (hq : q ∈ M) :
    Phi (p * q) = MvPolynomial.coeff 0 p • Phi q + MvPolynomial.coeff 0 q • Phi p := by
  set p0 : ℂ := MvPolynomial.coeff 0 p
  set q0 : ℂ := MvPolynomial.coeff 0 q
  set u : P := p - MvPolynomial.C p0
  set v : P := q - MvPolynomial.C q0
  have huM : u ∈ M := M.sub_mem hp (M.algebraMap_mem p0)
  have hvM : v ∈ M := M.sub_mem hq (M.algebraMap_mem q0)
  have hu0 : MvPolynomial.coeff 0 u = 0 := by
    simp [u, p0, MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
  have hv0 : MvPolynomial.coeff 0 v = 0 := by
    simp [v, q0, MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
  have hpq : p * q = MvPolynomial.C (p0 * q0) + p0 • v + q0 • u + u * v := by
    simp only [u, v, map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring
  have hPu : Phi u = Phi p := by simp [u, Phi_C]
  have hPv : Phi v = Phi q := by simp [v, Phi_C]
  rw [hpq, map_add, map_add, map_add, map_smul, map_smul, Phi_C, Phi_mul_zero huM hvM hu0 hv0,
    hPu, hPv, zero_add, add_zero]

private def subalgOfSubmodule (W : Submodule ℂ (Fin 4 → ℂ)) : Subalgebra ℂ P where
  carrier := {p : P | p ∈ M ∧ Phi p ∈ W}
  mul_mem' {p q} hp hq := by
    refine ⟨M.mul_mem hp.1 hq.1, ?_⟩
    rw [Phi_mul_of_mem_M hp.1 hq.1]
    exact W.add_mem (W.smul_mem _ hq.2) (W.smul_mem _ hp.2)
  one_mem' := by
    refine ⟨M.one_mem, ?_⟩
    have h1 : (1 : P) = MvPolynomial.C 1 := by simp
    rw [h1, Phi_C]
    exact W.zero_mem
  add_mem' {p q} hp hq := by
    refine ⟨M.add_mem hp.1 hq.1, ?_⟩
    rw [map_add]
    exact W.add_mem hp.2 hq.2
  zero_mem' := ⟨M.zero_mem, by rw [map_zero]; exact W.zero_mem⟩
  algebraMap_mem' c := by
    refine ⟨M.algebraMap_mem c, ?_⟩
    change Phi (MvPolynomial.C c) ∈ W
    rw [Phi_C]
    exact W.zero_mem

private lemma f_irredundant (j : Fin 4) : f j ∉ Algebra.adjoin ℂ (f '' {k | k ≠ j}) := by
  let W : Submodule ℂ (Fin 4 → ℂ) :=
    { carrier := {v : Fin 4 → ℂ | v j = 0}
      add_mem' := fun {a b} (ha : a j = 0) (hb : b j = 0) => by
        show (a + b) j = 0
        simp [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c {a} (ha : a j = 0) => by
        show (c • a) j = 0
        simp [ha] }
  have hle : Algebra.adjoin ℂ (f '' {k | k ≠ j}) ≤ subalgOfSubmodule W := by
    apply Algebra.adjoin_le
    rintro _ ⟨k, hkj, rfl⟩
    refine ⟨f_mem_M k, ?_⟩
    change Phi (f k) j = 0
    rw [Phi_f k]
    exact Pi.single_eq_of_ne (Ne.symm hkj) 1
  intro hmem
  have hW : Phi (f j) j = 0 := (hle hmem).2
  rw [Phi_f j, Pi.single_eq_same] at hW
  exact one_ne_zero hW

private lemma X0_pow_mem_adjoin {a : ℕ} (ha : 2 ≤ a) :
    X0 ^ a ∈ Algebra.adjoin ℂ (Set.range f) := by
  have h2 : X0 ^ 2 ∈ Algebra.adjoin ℂ (Set.range f) :=
    Algebra.subset_adjoin ⟨1, rfl⟩
  have h3 : X0 ^ 3 ∈ Algebra.adjoin ℂ (Set.range f) :=
    Algebra.subset_adjoin ⟨3, rfl⟩
  induction a using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n = 2
    · subst hn2; exact h2
    · by_cases hn3 : n = 3
      · subst hn3; exact h3
      · have hge4 : 4 ≤ n := by omega
        have hsub : n = (n - 2) + 2 := by omega
        rw [hsub, pow_add]
        exact Subalgebra.mul_mem _ (ih (n - 2) (by omega) (by omega)) h2

private lemma monomial_one_mem_adjoin {d : Fin 2 →₀ ℕ} (hd : d ≠ e10) :
    MvPolynomial.monomial d (1 : ℂ) ∈ Algebra.adjoin ℂ (Set.range f) := by
  have hmon : MvPolynomial.monomial d (1 : ℂ) = X0 ^ (d 0) * X1 ^ (d 1) := by
    rw [X0, X1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, mul_one]
    exact congrArg (fun e => MvPolynomial.monomial e (1 : ℂ)) (finsupp_fin2_ext (by simp) (by simp))
  rw [hmon]
  have hX1 : X1 ∈ Algebra.adjoin ℂ (Set.range f) := Algebra.subset_adjoin ⟨0, rfl⟩
  have hX01 : X0 * X1 ∈ Algebra.adjoin ℂ (Set.range f) := Algebra.subset_adjoin ⟨2, rfl⟩
  by_cases ha0 : d 0 = 0
  · rw [ha0, pow_zero, one_mul]
    exact Subalgebra.pow_mem _ hX1 _
  · by_cases ha1 : d 0 = 1
    · have hb_ne : d 1 ≠ 0 := by
        intro hb0
        apply hd
        apply finsupp_fin2_ext <;> simp [e10, ha1, hb0]
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hb_ne
      rw [ha1, pow_one, hb, pow_succ', ← mul_assoc]
      exact Subalgebra.mul_mem _ hX01 (Subalgebra.pow_mem _ hX1 b)
    · exact Subalgebra.mul_mem _ (X0_pow_mem_adjoin (by omega)) (Subalgebra.pow_mem _ hX1 _)

private lemma M_le_adjoin_f : M ≤ Algebra.adjoin ℂ (Set.range f) := by
  intro p hp
  rw [p.as_sum]
  apply Subalgebra.sum_mem
  intro d hd
  have hd_ne : d ≠ e10 := by
    intro h
    subst h
    exact (MvPolynomial.mem_support_iff.mp hd) hp
  have hsmul : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Subalgebra.smul_mem _ (monomial_one_mem_adjoin hd_ne) _

private lemma adjoin_f_ne_top : Algebra.adjoin ℂ (Set.range f) ≠ ⊤ := by
  have hle : Algebra.adjoin ℂ (Set.range f) ≤ M := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    exact f_mem_M j
  intro htop
  apply X0_not_mem_M
  apply hle
  rw [htop]
  trivial

private lemma le_M_of_M_le_of_ne_top {S : Subalgebra ℂ P} (hMS : M ≤ S) (hStop : S ≠ ⊤) :
    S ≤ M := by
  intro p hpS
  by_contra hpM
  set c : ℂ := MvPolynomial.coeff e10 p
  have hc : c ≠ 0 := hpM
  have hsub : p - c • X0 ∈ M := by
    change MvPolynomial.coeff e10 (p - c • X0) = 0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul]
    simp [c, X0, e10, MvPolynomial.coeff_X]
  have hX0 : X0 ∈ S := by
    have h1 : c • X0 ∈ S := by
      have : c • X0 = p - (p - c • X0) := by abel
      rw [this]
      exact S.sub_mem hpS (hMS hsub)
    have h2 : c⁻¹ • (c • X0) ∈ S := S.smul_mem h1 c⁻¹
    rwa [inv_smul_smul₀ hc] at h2
  have hX1 : X1 ∈ S := hMS (f_mem_M 0)
  apply hStop
  rw [eq_top_iff]
  intro q _
  have hgen : Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin 2 → P)) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hX0
    · exact hX1
  have htop_X : Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin 2 → P)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  rw [htop_X] at hgen
  exact hgen trivial

private lemma main_false : ¬ (type_of% @OMA.S_mo_480138.main) := by
  intro hmain
  obtain ⟨g, hfg, hgtop⟩ := hmain 2 (le_refl 2) f f_irredundant adjoin_f_ne_top
  have hMg : M ≤ Algebra.adjoin ℂ (Set.range g) := le_trans M_le_adjoin_f hfg
  have hgM : Algebra.adjoin ℂ (Set.range g) ≤ M := le_M_of_M_le_of_ne_top hMg hgtop
  let T : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun c => ∑ i : Fin 3, c i • Phi (g i)
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  let W : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range T
  have hleSW : Algebra.adjoin ℂ (Set.range g) ≤ subalgOfSubmodule W := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    refine ⟨hgM (Algebra.subset_adjoin ⟨i, rfl⟩), Pi.single i (1 : ℂ), ?_⟩
    simp [T, Pi.single_apply]
  have hWtop : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    have hfj : f j ∈ subalgOfSubmodule W := hleSW (hMg (f_mem_M j))
    rw [← Phi_f j]
    exact hfj.2
  have hfin4 : Module.finrank ℂ W = 4 := by
    rw [hWtop, finrank_top]
    simp
  have hfin3 : Module.finrank ℂ W ≤ 3 := by
    simpa [W] using LinearMap.finrank_range_le T
  omega

end

end OMA.MO480138Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480138.main) :=
  OMA.MO480138Disproof.main_false
