import OMAStatements.S_mo_146477

/-!
# Disproof of MO 146477 (Pettis Integrability and Laws of Large Numbers)

Credit: @Andyi955

Counterexample in `V = ℓ²(ℕ, ℝ)` on the one-point probability space `(Unit, dirac ())`:
Take `e_n ∈ ℓ²(ℕ, ℝ)` to be the `n`-th standard basis vector and define the telescoping sequence
`E_v 0 = e_0`, `E_v (n + 1) = (n + 2) • e_{n+1} - (n + 1) • e_n`, with constant random variables
`v_n(ω) = E_v n`. Then:
* Each `v_n` and `sampleAvg v N` is Pettis integrable with `E[v̄_N] = cesaroAvg E_v N = e_N`.
* For every permutation `σ : Equiv.Perm ℕ`, the vectors `e_{σ(0)}, ..., e_{σ(N)}` are pairwise
  orthogonal unit vectors, so `‖cesaroAvg (fun n => e_{σ(n)}) N‖ = (N + 1)^(-1/2) → 0`.
* By Bessel's inequality, `φ (e_N) → 0` for every continuous linear functional `φ : ℓ² →L[ℝ] ℝ`.
* However, `‖e_N‖ = 1` for all `N`, so `e_N` does not converge to `0` in the norm topology of `ℓ²`.
-/

namespace MO146477Disproof

open Filter MeasureTheory
open scoped Topology

private abbrev H : Type := lp (fun _ : ℕ => ℝ) 2

private noncomputable def e (n : ℕ) : H :=
  lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)

private lemma e_apply (n k : ℕ) : (e n : ℕ → ℝ) k = if k = n then (1 : ℝ) else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

private lemma sum_smul_e_apply (S : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    ((∑ n ∈ S, c n • e n : H) : ℕ → ℝ) k = if k ∈ S then c k else 0 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      e_apply, ih]
    by_cases hka : k = a
    · subst hka
      simp [ha]
    · simp [hka]

private lemma norm_sq_sum_smul_e (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ n ∈ S, c n • e n‖ ^ 2 = ∑ n ∈ S, (c n) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (∑ n ∈ S, c n • e n)
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2] at h1
  rw [show (‖∑ n ∈ S, c n • e n‖ ^ 2 : ℝ) = ‖∑ n ∈ S, c n • e n‖ ^ (2 : ℝ) by norm_cast, h1]
  have hterm : ∀ k : ℕ, ‖((∑ n ∈ S, c n • e n : H) : ℕ → ℝ) k‖ ^ (2 : ℝ) =
      if k ∈ S then (c k) ^ 2 else 0 := by
    intro k
    rw [sum_smul_e_apply]
    split_ifs with hk
    · rw [Real.norm_eq_abs, show |c k| ^ (2 : ℝ) = |c k| ^ (2 : ℕ) by norm_cast, sq_abs]
    · simp
  simp_rw [hterm]
  rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp [hk]
  · intro k hk
    simp [hk]

private lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  have hsq : ‖e n‖ ^ 2 = 1 := by
    have h := norm_sq_sum_smul_e {n} (fun _ => (1 : ℝ))
    simpa using h
  nlinarith [norm_nonneg (e n)]

private noncomputable def coordCLM (k : ℕ) : H →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => (x : ℕ → ℝ) k
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1
    (fun x => by
      change ‖(x : ℕ → ℝ) k‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (p := 2) (by norm_num) x k)

private lemma dualSeparatesPoints_H : OMA.S_mo_146477.DualSeparatesPoints H := by
  intro x y hxy
  ext k
  exact hxy (coordCLM k)

private noncomputable def E_v : ℕ → H
  | 0 => e 0
  | n + 1 => ((n + 2 : ℝ)) • e (n + 1) - ((n + 1 : ℝ)) • e n

private lemma sum_E_v (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), E_v n = ((N + 1 : ℝ)) • e N := by
  induction N with
  | zero =>
    simp [E_v]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, E_v]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    abel

private lemma cesaroAvg_E_v (N : ℕ) : OMA.S_mo_146477.cesaroAvg E_v N = e N := by
  unfold OMA.S_mo_146477.cesaroAvg
  rw [sum_E_v, smul_smul]
  have hne : (N + 1 : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hne, one_smul]

private lemma hasPettisIntegral_const (x : H) :
    OMA.S_mo_146477.HasPettisIntegral (Measure.dirac ()) (fun _ : Unit => x) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ
    exact integrable_const (φ x)
  · intro A _
    refine ⟨((Measure.dirac () A).toReal) • x, fun φ => ?_⟩
    rw [map_smul, smul_eq_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
  · intro φ
    rw [integral_dirac]

private lemma tendsto_perm_cesaro (σ : Equiv.Perm ℕ) :
    Tendsto
      (fun N : ℕ => OMA.S_mo_146477.cesaroAvg (fun n => OMA.S_mo_146477.cesaroAvg E_v (σ n)) N)
      atTop (nhds (0 : H)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ N : ℕ,
      ‖OMA.S_mo_146477.cesaroAvg (fun n => OMA.S_mo_146477.cesaroAvg E_v (σ n)) N‖ =
        Real.sqrt ((N + 1 : ℝ)⁻¹) := by
    intro N
    simp_rw [cesaroAvg_E_v]
    unfold OMA.S_mo_146477.cesaroAvg
    have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hsum_eq : ∑ n ∈ Finset.range (N + 1), e (σ n) =
        ∑ k ∈ (Finset.range (N + 1)).image σ, (1 : ℝ) • e k := by
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
      simp only [one_smul]
    have hsq : ‖∑ n ∈ Finset.range (N + 1), e (σ n)‖ ^ 2 = (N + 1 : ℝ) := by
      rw [hsum_eq, norm_sq_sum_smul_e]
      simp [Finset.card_image_of_injective _ σ.injective]
    have hnorm_sum : ‖∑ n ∈ Finset.range (N + 1), e (σ n)‖ = Real.sqrt (N + 1 : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hnorm_sum]
    have hsq_eq : ((N + 1 : ℝ)⁻¹ * Real.sqrt (N + 1 : ℝ)) ^ 2 = (N + 1 : ℝ)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      field_simp
    rw [← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hpos.le) (Real.sqrt_nonneg _)), hsq_eq]
  simp_rw [hnorm]
  have hinv : Tendsto (fun N : ℕ => ((N + 1 : ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinv
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt

private lemma tendsto_weak_e (φ : H →L[ℝ] ℝ) :
    Tendsto (fun N : ℕ => φ (OMA.S_mo_146477.cesaroAvg E_v N)) atTop (nhds (φ 0)) := by
  simp_rw [cesaroAvg_E_v, map_zero]
  have hsum_le : ∀ S : Finset ℕ, ∑ n ∈ S, (φ (e n)) ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro S
    set u : H := ∑ n ∈ S, φ (e n) • e n
    have hφu : φ u = ∑ n ∈ S, (φ (e n)) ^ 2 := by
      simp [u, map_sum, map_smul, smul_eq_mul, sq]
    have hu_sq : ‖u‖ ^ 2 = ∑ n ∈ S, (φ (e n)) ^ 2 := norm_sq_sum_smul_e S (fun n => φ (e n))
    have hbound : φ u ≤ ‖φ‖ * ‖u‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm u)
    have ht_nonneg : 0 ≤ φ u := by
      rw [hφu]
      exact Finset.sum_nonneg fun n _ => sq_nonneg _
    have hsq_le : (φ u) ^ 2 ≤ (‖φ‖ * ‖u‖) ^ 2 := by
      nlinarith [norm_nonneg φ, norm_nonneg u]
    rw [mul_pow, hu_sq, ← hφu] at hsq_le
    rw [← hφu]
    by_cases h0 : φ u = 0
    · rw [h0]; positivity
    · have hpos : 0 < φ u := lt_of_le_of_ne ht_nonneg (Ne.symm h0)
      nlinarith
  have hsummable : Summable (fun n : ℕ => (φ (e n)) ^ 2) :=
    summable_of_sum_le (fun n => sq_nonneg _) hsum_le
  have hsq_zero : Tendsto (fun n : ℕ => (φ (e n)) ^ 2) atTop (nhds 0) :=
    hsummable.tendsto_atTop_zero
  have habs_zero : Tendsto (fun n : ℕ => |φ (e n)|) atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at h
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_zero)

private lemma not_tendsto_e_zero :
    ¬ Tendsto (fun N : ℕ => OMA.S_mo_146477.cesaroAvg E_v N) atTop (nhds (0 : H)) := by
  intro h
  have hnorm : Tendsto (fun N : ℕ => ‖OMA.S_mo_146477.cesaroAvg E_v N‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp h
  have hconst : (fun N : ℕ => ‖OMA.S_mo_146477.cesaroAvg E_v N‖) = fun _ => (1 : ℝ) := by
    ext N
    rw [cesaroAvg_E_v, norm_e]
  rw [hconst] at hnorm
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
  norm_num at h10

end MO146477Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146477.main) := by
  intro hmain
  have hlim := hmain Unit (MeasureTheory.Measure.dirac ()) MO146477Disproof.H
    MO146477Disproof.dualSeparatesPoints_H
    (fun n _ => MO146477Disproof.E_v n)
    MO146477Disproof.E_v
    0
    (fun n => MO146477Disproof.hasPettisIntegral_const (MO146477Disproof.E_v n))
    (fun N => by
      have hconst : OMA.S_mo_146477.sampleAvg (fun n (_ : Unit) => MO146477Disproof.E_v n) N =
          fun _ => OMA.S_mo_146477.cesaroAvg MO146477Disproof.E_v N := rfl
      rw [hconst]
      exact MO146477Disproof.hasPettisIntegral_const _)
    MO146477Disproof.tendsto_perm_cesaro
    MO146477Disproof.tendsto_weak_e
  exact MO146477Disproof.not_tendsto_e_zero hlim
