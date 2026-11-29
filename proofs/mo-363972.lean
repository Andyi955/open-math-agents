import OMAStatements.S_mo_363972
import Mathlib

namespace OMA.MO363972

open MeasureTheory ProbabilityTheory

/-- Polynomials appearing in the iterated derivatives of `t ↦ exp (t^2 / 2)`. -/
private noncomputable def hermiteRec : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.derivative (hermiteRec m) + Polynomial.X * hermiteRec m

/-- Explicit recursion for the coefficients of `hermiteRec m`. -/
private def hcoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => hcoeff m 1
  | m + 1, k + 1 => (k + 2 : ℝ) * hcoeff m (k + 2) + hcoeff m k

private lemma coeff_hermiteRec (m k : ℕ) : (hermiteRec m).coeff k = hcoeff m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [hermiteRec, hcoeff]
    | succ k => simp [hermiteRec, hcoeff, Polynomial.coeff_one]
  | succ m ih =>
    cases k with
    | zero =>
      simp [hermiteRec, hcoeff, Polynomial.coeff_derivative, ih]
    | succ k =>
      simp only [hermiteRec, hcoeff, Polynomial.coeff_add, Polynomial.coeff_derivative,
        Polynomial.coeff_X_mul, ih]
      push_cast
      ring

private lemma iteratedDeriv_exp_half_sq (m : ℕ) :
    iteratedDeriv m (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => (hermiteRec m).eval t * Real.exp (t ^ 2 / 2) := by
  induction m with
  | zero =>
    ext t
    simp [hermiteRec]
  | succ m ih =>
    ext t
    rw [iteratedDeriv_succ, ih]
    have h1 : HasDerivAt (fun x => (hermiteRec m).eval x)
        ((Polynomial.derivative (hermiteRec m)).eval t) t :=
      (hermiteRec m).hasDerivAt t
    have h2 : HasDerivAt (fun x => Real.exp (x ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      simpa [mul_comm] using hsq.exp
    have h3 : HasDerivAt (fun x => (hermiteRec m).eval x * Real.exp (x ^ 2 / 2))
        ((Polynomial.derivative (hermiteRec m)).eval t * Real.exp (t ^ 2 / 2) +
          (hermiteRec m).eval t * (t * Real.exp (t ^ 2 / 2))) t := h1.mul h2
    rw [h3.deriv]
    simp only [hermiteRec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    ring

private lemma integral_pow_gaussianReal_std (m : ℕ) :
    ∫ x, x ^ m ∂(gaussianReal 0 1) = hcoeff m 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by
    simp
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2) := by
    ext t
    simpa using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  have hiter := iteratedDeriv_mgf_zero h0 m
  rw [hmgf, iteratedDeriv_exp_half_sq] at hiter
  have heval : (hermiteRec m).eval 0 = hcoeff m 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hermiteRec]
  simpa [heval] using hiter.symm

private lemma integrable_pow_gaussianReal_std (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  have h0 : ((0 : ℂ).re) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by
    simp
  have hc : Integrable (fun x : ℝ => (x : ℂ) ^ m * Complex.exp ((0 : ℂ) * (x : ℂ)))
      (gaussianReal 0 1) :=
    integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet h0 m
  have hre := hc.re
  convert hre using 1
  ext x
  simp [← Complex.ofReal_pow]

private lemma integrable_pow_of_gaussian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) (hXl : P.map X = gaussianReal 0 1) (m : ℕ) :
    Integrable (fun ω => (X ω) ^ m) P := by
  have h1 : Integrable (fun x : ℝ => x ^ m) (P.map X) := by
    rw [hXl]
    exact integrable_pow_gaussianReal_std m
  exact (integrable_map_measure (measurable_id.pow_const m).aestronglyMeasurable
    hXm.aemeasurable).mp h1

private lemma integral_pow_of_gaussian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) (hXl : P.map X = gaussianReal 0 1) (m : ℕ) :
    ∫ ω, (X ω) ^ m ∂P = hcoeff m 0 := by
  have h := integral_map (μ := P) (φ := X) hXm.aemeasurable
    (f := fun x : ℝ => x ^ m) (measurable_id.pow_const m).aestronglyMeasurable
  rw [hXl, integral_pow_gaussianReal_std] at h
  exact h.symm

private lemma hcoeff_2_0 : hcoeff 2 0 = 1 := by norm_num [hcoeff]
private lemma hcoeff_4_0 : hcoeff 4 0 = 3 := by norm_num [hcoeff]
private lemma hcoeff_6_0 : hcoeff 6 0 = 15 := by norm_num [hcoeff]
private lemma hcoeff_8_0 : hcoeff 8 0 = 105 := by norm_num [hcoeff]

private lemma pow_four_add_le (u v : ℝ) : (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
  have h : 8 * u ^ 4 + 8 * v ^ 4 - (u + v) ^ 4 =
      (u - v) ^ 2 * (5 * (u + v) ^ 2 + 2 * u ^ 2 + 2 * v ^ 2) := by ring
  nlinarith [sq_nonneg (u - v), sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]

private lemma abs_le_one_add_pow_four (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  rcases le_total |x| 1 with h | h
  · have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have h2 : |x| ≤ |x| ^ 4 := by
      have h1 : 1 ≤ |x| ^ 3 := one_le_pow₀ h
      nlinarith [abs_nonneg x]
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    linarith

private lemma sq_le_one_add_pow_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

private lemma abs_cube_le_one_add_pow_four (x : ℝ) : |x ^ 3| ≤ 1 + x ^ 4 := by
  rw [abs_pow]
  rcases le_total |x| 1 with h | h
  · have h1 : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have h2 : |x| ^ 3 ≤ |x| ^ 4 := by
      have h3 : 0 ≤ |x| ^ 3 := by positivity
      nlinarith
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    linarith

private lemma integrable_of_pow_four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hgm : Measurable g)
    (hg4 : Integrable (fun ω => (g ω) ^ 4) P) :
    Integrable g P := by
  refine ((integrable_const (1 : ℝ)).add hg4).mono' hgm.aestronglyMeasurable ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using abs_le_one_add_pow_four (g ω)

private lemma integrable_sq_of_pow_four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hgm : Measurable g)
    (hg4 : Integrable (fun ω => (g ω) ^ 4) P) :
    Integrable (fun ω => (g ω) ^ 2) P := by
  refine ((integrable_const (1 : ℝ)).add hg4).mono' (hgm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_one_add_pow_four (g ω)

private lemma integrable_cube_of_pow_four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hgm : Measurable g)
    (hg4 : Integrable (fun ω => (g ω) ^ 4) P) :
    Integrable (fun ω => (g ω) ^ 3) P := by
  refine ((integrable_const (1 : ℝ)).add hg4).mono' (hgm.pow_const 3).aestronglyMeasurable ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using abs_cube_le_one_add_pow_four (g ω)

private lemma single_term_moments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    (hXl : P.map X = gaussianReal 0 1) (c : ℝ) :
    Integrable (fun ω => (c * ((X ω) ^ 2 - 1)) ^ 4) P ∧
    ∫ ω, c * ((X ω) ^ 2 - 1) ∂P = 0 ∧
    ∫ ω, (c * ((X ω) ^ 2 - 1)) ^ 2 ∂P = 2 * c ^ 2 ∧
    ∫ ω, (c * ((X ω) ^ 2 - 1)) ^ 4 ∂P = 60 * c ^ 4 := by
  have hi2 : Integrable (fun ω => (X ω) ^ 2) P := integrable_pow_of_gaussian hXm hXl 2
  have hi4 : Integrable (fun ω => (X ω) ^ 4) P := integrable_pow_of_gaussian hXm hXl 4
  have hi6 : Integrable (fun ω => (X ω) ^ 6) P := integrable_pow_of_gaussian hXm hXl 6
  have hi8 : Integrable (fun ω => (X ω) ^ 8) P := integrable_pow_of_gaussian hXm hXl 8
  have hi1 : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hm2 : ∫ ω, (X ω) ^ 2 ∂P = 1 := by
    rw [integral_pow_of_gaussian hXm hXl 2, hcoeff_2_0]
  have hm4 : ∫ ω, (X ω) ^ 4 ∂P = 3 := by
    rw [integral_pow_of_gaussian hXm hXl 4, hcoeff_4_0]
  have hm6 : ∫ ω, (X ω) ^ 6 ∂P = 15 := by
    rw [integral_pow_of_gaussian hXm hXl 6, hcoeff_6_0]
  have hm8 : ∫ ω, (X ω) ^ 8 ∂P = 105 := by
    rw [integral_pow_of_gaussian hXm hXl 8, hcoeff_8_0]
  have hm1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
  have hZ4_eq : (fun ω => ((X ω) ^ 2 - 1) ^ 4) =
      fun ω => (X ω) ^ 8 - 4 * (X ω) ^ 6 + 6 * (X ω) ^ 4 - 4 * (X ω) ^ 2 + 1 := by
    ext ω; ring
  have hi86 : Integrable (fun ω => (X ω) ^ 8 - 4 * (X ω) ^ 6) P := hi8.sub (hi6.const_mul 4)
  have hi864 : Integrable (fun ω => (X ω) ^ 8 - 4 * (X ω) ^ 6 + 6 * (X ω) ^ 4) P :=
    hi86.add (hi4.const_mul 6)
  have hi8642 : Integrable (fun ω => (X ω) ^ 8 - 4 * (X ω) ^ 6 + 6 * (X ω) ^ 4 - 4 * (X ω) ^ 2) P :=
    hi864.sub (hi2.const_mul 4)
  have hi42 : Integrable (fun ω => (X ω) ^ 4 - 2 * (X ω) ^ 2) P := hi4.sub (hi2.const_mul 2)
  have hZ4_int : Integrable (fun ω => ((X ω) ^ 2 - 1) ^ 4) P := by
    rw [hZ4_eq]
    exact hi8642.add hi1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq : (fun ω => (c * ((X ω) ^ 2 - 1)) ^ 4) = fun ω => c ^ 4 * ((X ω) ^ 2 - 1) ^ 4 := by
      ext ω; ring
    rw [hEq]
    exact hZ4_int.const_mul (c ^ 4)
  · rw [integral_const_mul, integral_sub hi2 hi1, hm2, hm1]
    ring
  · have hEq : (fun ω => (c * ((X ω) ^ 2 - 1)) ^ 2) =
        fun ω => c ^ 2 * ((X ω) ^ 4 - 2 * (X ω) ^ 2 + 1) := by
      ext ω; ring
    rw [hEq, integral_const_mul, integral_add hi42 hi1,
      integral_sub hi4 (hi2.const_mul 2), integral_const_mul, hm4, hm2, hm1]
    ring
  · have hEq : (fun ω => (c * ((X ω) ^ 2 - 1)) ^ 4) = fun ω => c ^ 4 * ((X ω) ^ 2 - 1) ^ 4 := by
      ext ω; ring
    rw [hEq, integral_const_mul, hZ4_eq,
      integral_add hi8642 hi1, integral_sub hi864 (hi2.const_mul 4),
      integral_add hi86 (hi4.const_mul 6), integral_sub hi8 (hi6.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, hm8, hm6, hm4, hm2, hm1]
    ring

private lemma finset_sum_moments {n : ℕ} {a : Fin n → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hXm : ∀ k, Measurable (X k)) (hXi : iIndepFun X P)
    (hXl : ∀ k, P.map (X k) = gaussianReal 0 1) (s : Finset (Fin n)) :
    Integrable (fun ω => (∑ k ∈ s, a k * ((X k ω) ^ 2 - 1)) ^ 4) P ∧
    ∫ ω, (∑ k ∈ s, a k * ((X k ω) ^ 2 - 1)) ∂P = 0 ∧
    ∫ ω, (∑ k ∈ s, a k * ((X k ω) ^ 2 - 1)) ^ 2 ∂P = 2 * ∑ k ∈ s, (a k) ^ 2 ∧
    ∫ ω, (∑ k ∈ s, a k * ((X k ω) ^ 2 - 1)) ^ 4 ∂P ≤ 60 * (∑ k ∈ s, (a k) ^ 2) ^ 2 := by
  let f : Fin n → Ω → ℝ := fun k ω => a k * ((X k ω) ^ 2 - 1)
  have hf_meas : ∀ k, Measurable (f k) := fun k => by
    dsimp [f]
    exact measurable_const.mul (((hXm k).pow_const 2).sub measurable_const)
  have hf_indep : iIndepFun f P :=
    hXi.comp (fun k x => a k * (x ^ 2 - 1)) (fun k => by fun_prop)
  change Integrable (fun ω => (∑ k ∈ s, f k ω) ^ 4) P ∧
    ∫ ω, (∑ k ∈ s, f k ω) ∂P = 0 ∧
    ∫ ω, (∑ k ∈ s, f k ω) ^ 2 ∂P = 2 * ∑ k ∈ s, (a k) ^ 2 ∧
    ∫ ω, (∑ k ∈ s, f k ω) ^ 4 ∂P ≤ 60 * (∑ k ∈ s, (a k) ^ 2) ^ 2
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert j s hj ih =>
    rcases ih with ⟨ih_int4, ih_m1, ih_m2, ih_m4⟩
    obtain ⟨hj_int4, hj_m1, hj_m2, hj_m4⟩ := single_term_moments (hXm j) (hXl j) (a j)
    let U : Ω → ℝ := f j
    let V : Ω → ℝ := fun ω => ∑ k ∈ s, f k ω
    have hUm : Measurable U := hf_meas j
    have hVm : Measurable V := Finset.measurable_sum s (fun k _ => hf_meas k)
    have hU1 : Integrable U P := integrable_of_pow_four hUm hj_int4
    have hU2 : Integrable (fun ω => (U ω) ^ 2) P := integrable_sq_of_pow_four hUm hj_int4
    have hU3 : Integrable (fun ω => (U ω) ^ 3) P := integrable_cube_of_pow_four hUm hj_int4
    have hV1 : Integrable V P := integrable_of_pow_four hVm ih_int4
    have hV2 : Integrable (fun ω => (V ω) ^ 2) P := integrable_sq_of_pow_four hVm ih_int4
    have hV3 : Integrable (fun ω => (V ω) ^ 3) P := integrable_cube_of_pow_four hVm ih_int4
    have hindVU : IndepFun V U P := by
      have h0 := hf_indep.indepFun_finsetSum_of_notMem hf_meas hj
      have hEq : (∑ k ∈ s, f k) = V := by
        ext ω
        simp [V]
      rwa [hEq] at h0
    have hindUV : IndepFun U V P := hindVU.symm
    have hsum_eq : (fun ω => ∑ k ∈ insert j s, f k ω) = fun ω => U ω + V ω := by
      ext ω
      simp [U, V, Finset.sum_insert hj]
    have hUV_int : Integrable (fun ω => U ω * V ω) P := hindUV.integrable_mul hU1 hV1
    have hU3V_int : Integrable (fun ω => (U ω) ^ 3 * V ω) P :=
      (hindUV.comp (measurable_id.pow_const 3) measurable_id).integrable_mul hU3 hV1
    have hU2V2_int : Integrable (fun ω => (U ω) ^ 2 * (V ω) ^ 2) P :=
      (hindUV.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul hU2 hV2
    have hUV3_int : Integrable (fun ω => U ω * (V ω) ^ 3) P :=
      (hindUV.comp measurable_id (measurable_id.pow_const 3)).integrable_mul hU1 hV3
    have hUV_m : ∫ ω, U ω * V ω ∂P = 0 := by
      rw [hindUV.integral_fun_mul_eq_mul_integral hUm.aestronglyMeasurable hVm.aestronglyMeasurable]
      change (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) = 0
      rw [hj_m1, zero_mul]
    have hU3V_m : ∫ ω, (U ω) ^ 3 * V ω ∂P = 0 := by
      have hind31 : IndepFun (fun ω => (U ω) ^ 3) V P :=
        hindUV.comp (measurable_id.pow_const 3) measurable_id
      rw [hind31.integral_fun_mul_eq_mul_integral
        (hUm.pow_const 3).aestronglyMeasurable hVm.aestronglyMeasurable]
      change (∫ ω, (U ω) ^ 3 ∂P) * (∫ ω, V ω ∂P) = 0
      rw [ih_m1, mul_zero]
    have hU2V2_m : ∫ ω, (U ω) ^ 2 * (V ω) ^ 2 ∂P = 4 * (a j) ^ 2 * ∑ k ∈ s, (a k) ^ 2 := by
      have hind22 : IndepFun (fun ω => (U ω) ^ 2) (fun ω => (V ω) ^ 2) P :=
        hindUV.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      rw [hind22.integral_fun_mul_eq_mul_integral
        (hUm.pow_const 2).aestronglyMeasurable (hVm.pow_const 2).aestronglyMeasurable]
      change (∫ ω, (U ω) ^ 2 ∂P) * (∫ ω, (V ω) ^ 2 ∂P) = _
      rw [hj_m2, ih_m2]
      ring
    have hUV3_m : ∫ ω, U ω * (V ω) ^ 3 ∂P = 0 := by
      have hind13 : IndepFun U (fun ω => (V ω) ^ 3) P :=
        hindUV.comp measurable_id (measurable_id.pow_const 3)
      rw [hind13.integral_fun_mul_eq_mul_integral
        hUm.aestronglyMeasurable (hVm.pow_const 3).aestronglyMeasurable]
      change (∫ ω, U ω ∂P) * (∫ ω, (V ω) ^ 3 ∂P) = 0
      rw [hj_m1, zero_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp_rw [Finset.sum_insert hj]
      refine ((hj_int4.const_mul 8).add (ih_int4.const_mul 8)).mono'
        ((hUm.add hVm).pow_const 4).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_four_add_le (U ω) (V ω)
    · rw [hsum_eq, integral_add hU1 hV1, hj_m1, ih_m1, add_zero]
    · have h2 : (fun ω => (∑ k ∈ insert j s, f k ω) ^ 2) =
          fun ω => (U ω) ^ 2 + 2 * (U ω * V ω) + (V ω) ^ 2 := by
        ext ω
        simp only [Finset.sum_insert hj, U, V]
        ring
      have h2_12 : Integrable (fun ω => (U ω) ^ 2 + 2 * (U ω * V ω)) P :=
        hU2.add (hUV_int.const_mul 2)
      rw [h2, integral_add h2_12 hV2,
        integral_add hU2 (hUV_int.const_mul 2), integral_const_mul,
        hj_m2, hUV_m, ih_m2, Finset.sum_insert hj]
      ring
    · have h4 : (fun ω => (∑ k ∈ insert j s, f k ω) ^ 4) =
          fun ω => (U ω) ^ 4 + 4 * ((U ω) ^ 3 * V ω) + 6 * ((U ω) ^ 2 * (V ω) ^ 2) +
            4 * (U ω * (V ω) ^ 3) + (V ω) ^ 4 := by
        ext ω
        simp only [Finset.sum_insert hj, U, V]
        ring
      have h4_12 : Integrable (fun ω => (U ω) ^ 4 + 4 * ((U ω) ^ 3 * V ω)) P :=
        hj_int4.add (hU3V_int.const_mul 4)
      have h4_123 : Integrable (fun ω => (U ω) ^ 4 + 4 * ((U ω) ^ 3 * V ω) +
          6 * ((U ω) ^ 2 * (V ω) ^ 2)) P := h4_12.add (hU2V2_int.const_mul 6)
      have h4_1234 : Integrable (fun ω => (U ω) ^ 4 + 4 * ((U ω) ^ 3 * V ω) +
          6 * ((U ω) ^ 2 * (V ω) ^ 2) + 4 * (U ω * (V ω) ^ 3)) P :=
        h4_123.add (hUV3_int.const_mul 4)
      rw [h4,
        integral_add h4_1234 ih_int4,
        integral_add h4_123 (hUV3_int.const_mul 4),
        integral_add h4_12 (hU2V2_int.const_mul 6),
        integral_add hj_int4 (hU3V_int.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hj_m4, hU3V_m, hU2V2_m, hUV3_m, Finset.sum_insert hj]
      have hQnonneg : 0 ≤ ∑ k ∈ s, (a k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (a k))
      have hajnonneg : 0 ≤ (a j) ^ 2 := sq_nonneg (a j)
      nlinarith [mul_nonneg hajnonneg hQnonneg]

private lemma sq_le_mul_abs_add_pow_four_div (y t : ℝ) (ht : 0 < t) :
    y ^ 2 ≤ t * |y| + y ^ 4 / t ^ 2 := by
  rcases le_total |y| t with h | h
  · have h1 : y ^ 2 ≤ t * |y| := by
      have : y ^ 2 = |y| * |y| := by rw [← sq, sq_abs]
      nlinarith [abs_nonneg y]
    have h2 : 0 ≤ y ^ 4 / t ^ 2 := by positivity
    linarith
  · have h1 : y ^ 2 ≤ y ^ 4 / t ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ht)]
      have htsq : t ^ 2 ≤ y ^ 2 := by
        have : t ^ 2 ≤ |y| ^ 2 := sq_le_sq' (by linarith) h
        simpa [sq_abs] using this
      nlinarith [sq_nonneg y]
    have h2 : 0 ≤ t * |y| := mul_nonneg ht.le (abs_nonneg y)
    linarith

private lemma max_zero_le_tail_bound {Ω : Type} (Y : Ω → ℝ) (c S lam : ℝ)
    (hc : 0 ≤ c) (hS : 0 < S) (hlam : 0 < lam) (ω : Ω) :
    max (Y ω) 0 ≤ c * S + (Y ω) ^ 2 / (4 * lam) +
      lam * ({ω' | c * S < Y ω'}).indicator (fun _ => (1 : ℝ)) ω := by
  by_cases hω : c * S < Y ω
  · have hmem : ω ∈ {ω' | c * S < Y ω'} := hω
    have hind : ({ω' | c * S < Y ω'}).indicator (fun _ => (1 : ℝ)) ω = 1 :=
      Set.indicator_of_mem hmem _
    rw [hind, mul_one]
    have hYpos : 0 ≤ Y ω := le_trans (mul_nonneg hc hS.le) hω.le
    rw [max_eq_left hYpos]
    have hquad : Y ω ≤ (Y ω) ^ 2 / (4 * lam) + lam := by
      have h4lam : 0 < 4 * lam := by linarith
      have hmul : 4 * lam * Y ω ≤ (Y ω) ^ 2 + 4 * lam ^ 2 := by
        nlinarith [sq_nonneg (Y ω - 2 * lam)]
      have hdiv : Y ω ≤ ((Y ω) ^ 2 + 4 * lam ^ 2) / (4 * lam) := by
        rw [le_div_iff₀ h4lam]
        linarith
      have hsplit : ((Y ω) ^ 2 + 4 * lam ^ 2) / (4 * lam) = (Y ω) ^ 2 / (4 * lam) + lam := by
        field_simp [hlam.ne']
      linarith
    linarith [mul_nonneg hc hS.le]
  · have hnmem : ω ∉ {ω' | c * S < Y ω'} := hω
    have hind : ({ω' | c * S < Y ω'}).indicator (fun _ => (1 : ℝ)) ω = 0 :=
      Set.indicator_of_notMem hnmem _
    rw [hind, mul_zero, add_zero]
    have hle : Y ω ≤ c * S := not_lt.mp hω
    have hmax : max (Y ω) 0 ≤ c * S := max_le hle (mul_nonneg hc hS.le)
    have hsq : 0 ≤ (Y ω) ^ 2 / (4 * lam) := by positivity
    linarith

private lemma main_proof :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ k, 0 < a k) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → ℝ),
        (∀ k, Measurable (X k)) →
        iIndepFun X P →
        (∀ k, P.map (X k) = gaussianReal 0 1) →
        P.real {ω | ∑ k, a k * (X k ω) ^ 2 >
          ∑ k, a k + c * Real.sqrt (∑ k, (a k) ^ 2)} > c := by
  refine ⟨1 / 1000, by norm_num, ?_⟩
  intro n hn a ha Ω _ P _ X hXm hXi hXl
  set S : ℝ := Real.sqrt (∑ k : Fin n, (a k) ^ 2)
  have hQpos : 0 < ∑ k : Fin n, (a k) ^ 2 := by
    let k0 : Fin n := ⟨0, hn⟩
    have hk0 : 0 < (a k0) ^ 2 := sq_pos_of_pos (ha k0)
    have hle : (a k0) ^ 2 ≤ ∑ k : Fin n, (a k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (a k)) (Finset.mem_univ k0)
    linarith
  have hSpos : 0 < S := Real.sqrt_pos.mpr hQpos
  have hSsq : S ^ 2 = ∑ k : Fin n, (a k) ^ 2 := Real.sq_sqrt hQpos.le
  let Y : Ω → ℝ := fun ω => ∑ k : Fin n, a k * ((X k ω) ^ 2 - 1)
  have hYm : Measurable Y :=
    Finset.measurable_sum Finset.univ (fun k _ =>
      measurable_const.mul (((hXm k).pow_const 2).sub measurable_const))
  obtain ⟨hY4_int, hEY, hEY2_raw, hEY4_raw⟩ :=
    finset_sum_moments (a := a) hXm hXi hXl Finset.univ
  have hEY2 : ∫ ω, (Y ω) ^ 2 ∂P = 2 * S ^ 2 := by
    simpa [Y, hSsq] using hEY2_raw
  have hEY4 : ∫ ω, (Y ω) ^ 4 ∂P ≤ 60 * S ^ 4 := by
    have hS4 : (∑ k : Fin n, (a k) ^ 2) ^ 2 = S ^ 4 := by
      rw [← hSsq]; ring
    simpa [Y, hS4] using hEY4_raw
  have hY1_int : Integrable Y P := integrable_of_pow_four hYm hY4_int
  have hY2_int : Integrable (fun ω => (Y ω) ^ 2) P := integrable_sq_of_pow_four hYm hY4_int
  have hYabs_int : Integrable (fun ω => |Y ω|) P := hY1_int.abs
  have hYpos_int : Integrable (fun ω => max (Y ω) 0) P := hY1_int.pos_part
  -- Step 1: Lower bound on E[|Y|] via y^2 ≤ (8*S)*|y| + y^4 / (8*S)^2
  have hstep1_int :
      ∫ ω, (Y ω) ^ 2 ∂P ≤
        ∫ ω, ((8 * S) * |Y ω| + (Y ω) ^ 4 / (8 * S) ^ 2) ∂P := by
    refine integral_mono hY2_int
      ((hYabs_int.const_mul (8 * S)).add (hY4_int.div_const ((8 * S) ^ 2))) ?_
    intro ω
    exact sq_le_mul_abs_add_pow_four_div (Y ω) (8 * S) (by positivity)
  have hEabs : (17 / 128) * S ≤ ∫ ω, |Y ω| ∂P := by
    rw [integral_add (hYabs_int.const_mul (8 * S)) (hY4_int.div_const ((8 * S) ^ 2)),
      integral_const_mul, integral_div, hEY2] at hstep1_int
    have hdiv_le : (∫ ω, (Y ω) ^ 4 ∂P) / (8 * S) ^ 2 ≤ (60 * S ^ 4) / (8 * S) ^ 2 :=
      div_le_div_of_nonneg_right hEY4 (by positivity)
    have hsimp : (60 * S ^ 4) / (8 * S) ^ 2 = (15 / 16) * S ^ 2 := by
      field_simp [hSpos.ne']
      ring
    nlinarith
  -- Step 2: Lower bound on E[max Y 0] using 2 * max y 0 = |y| + y and E[Y] = 0
  have hEpos : (17 / 256) * S ≤ ∫ ω, max (Y ω) 0 ∂P := by
    have h2max : (fun ω => 2 * max (Y ω) 0) = fun ω => |Y ω| + Y ω := by
      ext ω
      rcases le_total 0 (Y ω) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have hEq : 2 * ∫ ω, max (Y ω) 0 ∂P = (∫ ω, |Y ω| ∂P) + ∫ ω, Y ω ∂P := by
      rw [← integral_const_mul, h2max, integral_add hYabs_int hY1_int]
    rw [hEY, add_zero] at hEq
    linarith
  -- Step 3: Upper bound on E[max Y 0] in terms of P.real {ω | (1/1000) * S < Y ω}
  let E : Set Ω := {ω | (1 / 1000 : ℝ) * S < Y ω}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hYm
  have hEind_int : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hstep3_int12 : Integrable (fun ω => (1 / 1000 : ℝ) * S + (Y ω) ^ 2 / (4 * (16 * S))) P :=
    (integrable_const ((1 / 1000 : ℝ) * S)).add (hY2_int.div_const (4 * (16 * S)))
  have hstep3_int :
      ∫ ω, max (Y ω) 0 ∂P ≤
        ∫ ω, ((1 / 1000 : ℝ) * S + (Y ω) ^ 2 / (4 * (16 * S)) +
          (16 * S) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P := by
    refine integral_mono hYpos_int (hstep3_int12.add (hEind_int.const_mul (16 * S))) ?_
    intro ω
    exact max_zero_le_tail_bound Y (1 / 1000) S (16 * S) (by norm_num) hSpos (by positivity) ω
  have hEind_val : ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real E := by
    change ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = P.real E
    exact integral_indicator_one hEm
  rw [integral_add hstep3_int12 (hEind_int.const_mul _),
    integral_add (integrable_const _) (hY2_int.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, hEY2,
    integral_const_mul, hEind_val] at hstep3_int
  have hsimp2 : (2 * S ^ 2) / (4 * (16 * S)) = (1 / 32) * S := by
    field_simp [hSpos.ne']
    ring
  rw [hsimp2] at hstep3_int
  have hprob : (1 / 1000 : ℝ) < P.real E := by
    nlinarith
  have hE_eq : E = {ω | ∑ k, a k * (X k ω) ^ 2 > ∑ k, a k + (1 / 1000 : ℝ) * S} := by
    ext ω
    change (1 / 1000 : ℝ) * S < ∑ k, a k * ((X k ω) ^ 2 - 1) ↔
      ∑ k, a k * (X k ω) ^ 2 > ∑ k, a k + (1 / 1000 : ℝ) * S
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, gt_iff_lt]
    constructor <;> intro h <;> linarith
  rwa [← hE_eq]

end OMA.MO363972

theorem OMA.solution : type_of% @OMA.S_mo_363972.main :=
  OMA.MO363972.main_proof
