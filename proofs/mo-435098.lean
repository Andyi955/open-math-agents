import OMAStatements.S_mo_435098
import Mathlib

namespace OMA.MO435098

private noncomputable def chebP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C 2 * Polynomial.X
  | n + 2 => Polynomial.C 2 * (Polynomial.X * chebP (n + 1)) - chebP n

private lemma chebP_eval_sin (n : ℕ) (φ : ℝ) :
    Real.sin (((n + 1 : ℕ) : ℝ) * φ) = Real.sin φ * (chebP n).eval (Real.cos φ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [chebP]
  | one =>
    simp only [chebP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [show ((1 + 1 : ℕ) : ℝ) * φ = 2 * φ by push_cast; ring, Real.sin_two_mul]
    ring
  | more n ih0 ih1 =>
    simp only [chebP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hadd :
        Real.sin (((n + 2 + 1 : ℕ) : ℝ) * φ) + Real.sin (((n + 1 : ℕ) : ℝ) * φ) =
          2 * Real.sin (((n + 1 + 1 : ℕ) : ℝ) * φ) * Real.cos φ := by
      have h1 : ((n + 2 + 1 : ℕ) : ℝ) * φ = ((n + 1 + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) * φ = ((n + 1 + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    rw [ih0, ih1] at hadd
    linarith

private lemma chebP_coeff_spec (n : ℕ) :
    (∀ k : ℕ, n < k → (chebP n).coeff k = 0) ∧ (chebP n).coeff n = 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp [chebP, Polynomial.coeff_one, Nat.ne_of_gt hk]
    · simp [chebP]
  | one =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp only [chebP, Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (Nat.ne_of_lt hk),
        mul_zero]
    · simp [chebP]
  | more n ih0 ih1 =>
    refine ⟨fun k hk => ?_, ?_⟩
    · cases k with
      | zero => omega
      | succ j =>
        simp only [chebP, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        rw [ih1.1 j (by omega), ih0.1 (j + 1) (by omega)]
        ring
    · simp only [chebP, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [ih1.2, ih0.1 (n + 2) (by omega)]
      ring

private lemma chebP_eval_eq_sum {m : ℕ} (a : Fin m) (x : ℝ) :
    (chebP a.val).eval x = ∑ c : Fin m, (chebP a.val).coeff c.val * x ^ c.val := by
  have hdeg : (chebP a.val).natDegree ≤ a.val :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (chebP_coeff_spec a.val).1
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg a.isLt), ← Fin.sum_univ_eq_sum_range]

private noncomputable def angle (m : ℕ) (b : Fin m) : ℝ :=
  4 * (2 * (b.val : ℝ) + 1) * Real.pi / (4 * (m : ℝ) + 1)

private lemma angle_pos {m : ℕ} (b : Fin m) : 0 < angle m b := by
  unfold angle
  positivity

private lemma angle_lt_two_pi {m : ℕ} (b : Fin m) : angle m b < 2 * Real.pi := by
  unfold angle
  have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hden]
  have hb : (b.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast b.isLt
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  nlinarith

private lemma sin_angle_ne_zero {m : ℕ} (b : Fin m) : Real.sin (angle m b) ≠ 0 := by
  intro hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  have hpos : 0 < angle m b := angle_pos b
  have hlt : angle m b < 2 * Real.pi := angle_lt_two_pi b
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_pos : (0 : ℤ) < k := by
    have : (0 : ℝ) < (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hk_lt : k < 2 := by
    have : (k : ℝ) < 2 := by nlinarith
    exact_mod_cast this
  have hk1 : k = 1 := by omega
  subst hk1
  have hden : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
  unfold angle at hk
  have hmul : (1 : ℝ) * Real.pi * (4 * (m : ℝ) + 1) = 4 * (2 * (b.val : ℝ) + 1) * Real.pi := by
    have := congrArg (fun t => t * (4 * (m : ℝ) + 1)) hk
    simpa [div_mul_cancel₀ _ hden] using this
  have hnat : (4 * (m : ℝ) + 1) = 4 * (2 * (b.val : ℝ) + 1) := by
    nlinarith
  have hnat' : 4 * m + 1 = 4 * (2 * b.val + 1) := by exact_mod_cast hnat
  omega

private lemma cos_eq_cos_of_mem_Ioo {x y : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2 * Real.pi) (hy0 : 0 < y) (hy2 : y < 2 * Real.pi)
    (hcos : Real.cos x = Real.cos y) :
    x = y ∨ x + y = 2 * Real.pi := by
  have hinj := Real.strictAntiOn_cos.injOn
  by_cases hx : x ≤ Real.pi
  · by_cases hy : y ≤ Real.pi
    · left
      exact hinj ⟨le_of_lt hx0, hx⟩ ⟨le_of_lt hy0, hy⟩ hcos
    · right
      have hy' : 2 * Real.pi - y ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have hEq : x = 2 * Real.pi - y :=
        hinj ⟨le_of_lt hx0, hx⟩ hy' (by rw [Real.cos_two_pi_sub, hcos])
      linarith
  · by_cases hy : y ≤ Real.pi
    · right
      have hx' : 2 * Real.pi - x ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have hEq : 2 * Real.pi - x = y :=
        hinj hx' ⟨le_of_lt hy0, hy⟩ (by rw [Real.cos_two_pi_sub, hcos])
      linarith
    · left
      have hx' : 2 * Real.pi - x ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have hy' : 2 * Real.pi - y ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have hEq : 2 * Real.pi - x = 2 * Real.pi - y :=
        hinj hx' hy' (by rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos])
      linarith

private lemma cos_angle_injective (m : ℕ) :
    Function.Injective (fun b : Fin m => Real.cos (angle m b)) := by
  intro b₁ b₂ hcos
  rcases cos_eq_cos_of_mem_Ioo (angle_pos b₁) (angle_lt_two_pi b₁)
      (angle_pos b₂) (angle_lt_two_pi b₂) hcos with heq | hsum
  · unfold angle at heq
    have hden : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : 4 * (2 * (b₁.val : ℝ) + 1) * Real.pi = 4 * (2 * (b₂.val : ℝ) + 1) * Real.pi := by
      have := congrArg (fun t => t * (4 * (m : ℝ) + 1)) heq
      simpa [div_mul_cancel₀ _ hden] using this
    have hb : (b₁.val : ℝ) = (b₂.val : ℝ) := by
      have : 4 * (2 * (b₁.val : ℝ) + 1) = 4 * (2 * (b₂.val : ℝ) + 1) :=
        mul_right_cancel₀ hpi hmul
      linarith
    exact Fin.ext (by exact_mod_cast hb)
  · exfalso
    unfold angle at hsum
    have hden : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul :
        (4 * (2 * (b₁.val : ℝ) + 1) + 4 * (2 * (b₂.val : ℝ) + 1)) * Real.pi =
          2 * (4 * (m : ℝ) + 1) * Real.pi := by
      have := congrArg (fun t => t * (4 * (m : ℝ) + 1)) hsum
      have h1 :
          (4 * (2 * (b₁.val : ℝ) + 1) * Real.pi / (4 * (m : ℝ) + 1) +
            4 * (2 * (b₂.val : ℝ) + 1) * Real.pi / (4 * (m : ℝ) + 1)) * (4 * (m : ℝ) + 1) =
          (4 * (2 * (b₁.val : ℝ) + 1) + 4 * (2 * (b₂.val : ℝ) + 1)) * Real.pi := by
        rw [add_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
        ring
      linarith
    have hnat :
        4 * (2 * (b₁.val : ℝ) + 1) + 4 * (2 * (b₂.val : ℝ) + 1) = 2 * (4 * (m : ℝ) + 1) :=
      mul_right_cancel₀ hpi hmul
    have hnat' : 4 * (2 * b₁.val + 1) + 4 * (2 * b₂.val + 1) = 2 * (4 * m + 1) := by
      exact_mod_cast hnat
    omega

private lemma dstVSub_eq_factor (m : ℕ) :
    OMA.S_mo_435098.dstVSub m =
      (Matrix.of fun a c : Fin m => (chebP a.val).coeff c.val) *
      (Matrix.vandermonde (fun b : Fin m => Real.cos (angle m b))).transpose *
      Matrix.diagonal (fun b : Fin m => Real.sin (angle m b)) := by
  ext a b
  rw [Matrix.mul_diagonal]
  simp only [OMA.S_mo_435098.dstVSub, OMA.S_mo_435098.dstV, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hang :
      (((2 * a.val + 1 : ℕ) : ℝ) + 1) * (((2 * b.val : ℕ) : ℝ) + 1) * Real.pi /
          (((2 * m : ℕ) : ℝ) + 1 / 2) =
        ((a.val + 1 : ℕ) : ℝ) * angle m b := by
    unfold angle
    push_cast
    have h1 : (2 * (m : ℝ) + 1 / 2) ≠ 0 := by positivity
    have h2 : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [hang, chebP_eval_sin, chebP_eval_eq_sum]
  ring

private lemma dstVSub_det_ne_zero (m : ℕ) : (OMA.S_mo_435098.dstVSub m).det ≠ 0 := by
  rw [dstVSub_eq_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · set L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a c => (chebP a.val).coeff c.val
    have htri : L.transpose.BlockTriangular id := by
      intro i j hij
      simp only [Matrix.transpose_apply, L, Matrix.of_apply]
      exact (chebP_coeff_spec j.val).1 i.val hij
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simp only [Matrix.transpose_apply, L, Matrix.of_apply]
    rw [(chebP_coeff_spec i.val).2]
    positivity
  · rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (cos_angle_injective m h)
  · exact Finset.prod_ne_zero_iff.mpr fun b _ => sin_angle_ne_zero b

private def finSumEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl a => ⟨2 * a.val, by omega⟩
    | Sum.inr a => ⟨2 * a.val + 1, by omega⟩
  invFun k :=
    if k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl a =>
      simp only [Nat.mul_mod_right, ↓reduceIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
    | inr a =>
      have hmod : (2 * a.val + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
  right_inv k := by
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)

end OMA.MO435098

theorem OMA.solution : type_of% @OMA.S_mo_435098.main := by
  intro m _hm
  have hdet : (OMA.S_mo_435098.dstVSub m).det ≠ 0 := OMA.MO435098.dstVSub_det_ne_zero m
  refine ⟨hdet, ?_⟩
  let vEven : Fin m → ℝ := fun a =>
    Real.sin (2 * ((2 * a.val : ℝ) + 1) * Real.pi / ((2 * m : ℝ) + 1 / 2))
  let rhs : Fin m → ℝ := fun b =>
    (if b.val = 0 then 1 else 0) -
      ∑ a : Fin m, vEven a * OMA.S_mo_435098.dstV (2 * m) ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩
  let A : Matrix (Fin m) (Fin m) ℝ := (OMA.S_mo_435098.dstVSub m).transpose
  have hAdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact hdet
  let vOdd : Fin m → ℝ := A⁻¹.mulVec rhs
  have hAvOdd : A.mulVec vOdd = rhs := by
    dsimp only [vOdd]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
  let v : Fin (2 * m) → ℝ := fun k =>
    if k.val % 2 = 0 then vEven ⟨k.val / 2, by omega⟩ else vOdd ⟨k.val / 2, by omega⟩
  refine ⟨v, ?_, ?_⟩
  · intro j hj
    rcases hj with ⟨r, hr⟩
    have hmod : j.val % 2 = 0 := by omega
    have hdiv : 2 * (j.val / 2) = j.val := by omega
    dsimp only [v, vEven]
    rw [if_pos hmod]
    have hcast : (2 * ((j.val / 2 : ℕ) : ℝ)) = (j.val : ℝ) := by exact_mod_cast hdiv
    rw [hcast]
  · intro l hl
    rcases hl with ⟨r, hr⟩
    have hrb : r < m := by omega
    let b : Fin m := ⟨r, hrb⟩
    have hl_eq : l = ⟨2 * b.val, by omega⟩ := by
      exact Fin.ext (by dsimp only [b]; omega)
    have hsum :
        ∑ k : Fin (2 * m), v k * OMA.S_mo_435098.dstV (2 * m) k l =
          (∑ a : Fin m,
            v ⟨2 * a.val, by omega⟩ *
              OMA.S_mo_435098.dstV (2 * m) ⟨2 * a.val, by omega⟩ l) +
          (∑ a : Fin m,
            v ⟨2 * a.val + 1, by omega⟩ *
              OMA.S_mo_435098.dstV (2 * m) ⟨2 * a.val + 1, by omega⟩ l) := by
      rw [← Fintype.sum_equiv (OMA.MO435098.finSumEquiv m)
        (fun x => v (OMA.MO435098.finSumEquiv m x) *
          OMA.S_mo_435098.dstV (2 * m) (OMA.MO435098.finSumEquiv m x) l)
        (fun k => v k * OMA.S_mo_435098.dstV (2 * m) k l)
        (fun _ => rfl)]
      rw [Fintype.sum_sum_type]
      rfl
    rw [hsum, hl_eq]
    have heven_sum :
        ∑ a : Fin m,
          v ⟨2 * a.val, by omega⟩ *
            OMA.S_mo_435098.dstV (2 * m) ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ =
        ∑ a : Fin m,
          vEven a *
            OMA.S_mo_435098.dstV (2 * m) ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [v]
      simp only [Nat.mul_mod_right, ↓reduceIte]
      have ha : (⟨2 * a.val / 2, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
      rw [ha]
    have hodd_sum :
        ∑ a : Fin m,
          v ⟨2 * a.val + 1, by omega⟩ *
            OMA.S_mo_435098.dstV (2 * m) ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩ =
        rhs b := by
      have h1 :
          ∑ a : Fin m,
            v ⟨2 * a.val + 1, by omega⟩ *
              OMA.S_mo_435098.dstV (2 * m) ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩ =
          A.mulVec vOdd b := by
        simp only [Matrix.mulVec, dotProduct, A, Matrix.transpose_apply,
          OMA.S_mo_435098.dstVSub, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [v]
        have hmod : (2 * a.val + 1) % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte]
        have ha : (⟨(2 * a.val + 1) / 2, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
        rw [ha, mul_comm]
      rw [h1, hAvOdd]
    rw [heven_sum, hodd_sum]
    dsimp only [rhs]
    by_cases hb : b.val = 0
    · rw [if_pos hb, if_pos (by omega)]
      ring
    · rw [if_neg hb, if_neg (by omega)]
      ring
