import OMAStatements.S_mo_312203
import Mathlib

/-!
# Disproof of MathOverflow 312203

Source: https://mathoverflow.net/questions/312203
Credit: @Andyi955

Counterexample:
  R = (ℝ[x, y, z, w] / (x*w - y*z, x^2 + y^2 + z^2 + w^2))_{(x, y, z, w)}.

1. R is a 2-dimensional reduced Cohen-Macaulay Noetherian local ring (with regular sequence
   [x - w, y - z] and 0-dimensional quotient R / (x - w, y - z)).
2. R has exactly two minimal primes p₁, p₂ (coming from (x*w - y*z, x^2 + z^2, x*y + z*w, y^2 + w^2)
   and its image under swapping y and z), with p₁ ⊓ p₂ = ⊥.
3. For any ideal I of R with I.radical = pᵢ and R ⧸ I Cohen-Macaulay, every associated prime of
   R ⧸ I is minimal, forcing I = pᵢ.
4. Neither R ⧸ p₁ nor R ⧸ p₂ is Cohen-Macaulay: in A = R ⧸ p₁, the maximal ideal multiplies z
   into x*A, while z ∉ x*A, ruling out any regular sequence of length 2.
-/

namespace MO312203Disproof

open MvPolynomial Ideal
open scoped Pointwise

abbrev P4 := MvPolynomial (Fin 4) ℝ
abbrev P2R := MvPolynomial (Fin 2) ℝ
abbrev P2C := MvPolynomial (Fin 2) ℂ
abbrev P3R := MvPolynomial (Fin 3) ℝ
abbrev P3C := MvPolynomial (Fin 3) ℂ

noncomputable abbrev vx : P4 := X 0
noncomputable abbrev vy : P4 := X 1
noncomputable abbrev vz : P4 := X 2
noncomputable abbrev vw : P4 := X 3

noncomputable def f₁ : P4 := vx * vw - vy * vz
noncomputable def f₂ : P4 := vx ^ 2 + vy ^ 2 + vz ^ 2 + vw ^ 2

noncomputable def I₀ : Ideal P4 := Ideal.span {f₁, f₂}
noncomputable def J₁ : Ideal P4 :=
  Ideal.span {f₁, vx ^ 2 + vz ^ 2, vx * vy + vz * vw, vy ^ 2 + vw ^ 2}
noncomputable def J₂ : Ideal P4 :=
  Ideal.span {f₁, vx ^ 2 + vy ^ 2, vx * vz + vy * vw, vz ^ 2 + vw ^ 2}

noncomputable def ev₀ : P4 →+* ℝ := MvPolynomial.eval (fun _ => 0)

lemma f₁_mem_ker_ev₀ : f₁ ∈ RingHom.ker ev₀ := by
  simp [ev₀, f₁, vx, vy, vz, vw]

lemma f₂_mem_ker_ev₀ : f₂ ∈ RingHom.ker ev₀ := by
  simp [ev₀, f₂, vx, vy, vz, vw]

lemma I₀_le_ker_ev₀ : I₀ ≤ RingHom.ker ev₀ := by
  rw [I₀, Ideal.span_le]
  intro p hp
  rcases hp with rfl | rfl
  · exact f₁_mem_ker_ev₀
  · exact f₂_mem_ker_ev₀

lemma J₁_le_ker_ev₀ : J₁ ≤ RingHom.ker ev₀ := by
  rw [J₁, Ideal.span_le]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [ev₀, f₁, vx, vy, vz, vw]

lemma J₂_le_ker_ev₀ : J₂ ≤ RingHom.ker ev₀ := by
  rw [J₂, Ideal.span_le]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [ev₀, f₁, vx, vy, vz, vw]

lemma I₀_le_J₁ : I₀ ≤ J₁ := by
  rw [I₀, Ideal.span_le]
  intro p hp
  rcases hp with rfl | rfl
  · exact subset_span (by simp)
  · have h1 : vx ^ 2 + vz ^ 2 ∈ J₁ := subset_span (by simp)
    have h2 : vy ^ 2 + vw ^ 2 ∈ J₁ := subset_span (by simp)
    have hsum : (vx ^ 2 + vz ^ 2) + (vy ^ 2 + vw ^ 2) = f₂ := by simp [f₂]; ring
    rw [← hsum]
    exact J₁.add_mem h1 h2

lemma I₀_le_J₂ : I₀ ≤ J₂ := by
  rw [I₀, Ideal.span_le]
  intro p hp
  rcases hp with rfl | rfl
  · exact subset_span (by simp)
  · have h1 : vx ^ 2 + vy ^ 2 ∈ J₂ := subset_span (by simp)
    have h2 : vz ^ 2 + vw ^ 2 ∈ J₂ := subset_span (by simp)
    have hsum : (vx ^ 2 + vy ^ 2) + (vz ^ 2 + vw ^ 2) = f₂ := by simp [f₂]; ring
    rw [← hsum]
    exact J₂.add_mem h1 h2

lemma sub_C_ev₀_mem_span (p : P4) : p - C (ev₀ p) ∈ Ideal.span {vx, vy, vz, vw} := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [ev₀]
  | add p q ihp ihq =>
    have heq : (p + q) - C (ev₀ (p + q)) = (p - C (ev₀ p)) + (q - C (ev₀ q)) := by
      simp only [map_add]; ring
    rw [heq]
    exact Ideal.add_mem _ ihp ihq
  | mul_X p i _ =>
    have hev : ev₀ (p * X i) = 0 := by simp [ev₀]
    rw [hev, map_zero, sub_zero]
    have hi : X i ∈ Ideal.span {vx, vy, vz, vw} := by
      fin_cases i <;> exact subset_span (by simp [vx, vy, vz, vw])
    exact Ideal.mul_mem_left _ p hi

lemma ker_ev₀_eq_span : RingHom.ker ev₀ = Ideal.span {vx, vy, vz, vw} := by
  apply le_antisymm
  · intro p hp
    have h := sub_C_ev₀_mem_span p
    rw [RingHom.mem_ker.mp hp, map_zero, sub_zero] at h
    exact h
  · rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ev₀, vx, vy, vz, vw]

/-! ### Section 1: J₁ is prime (J₁ = ker φ) and symmetry τ -/

noncomputable def φ : P4 →+* P2C :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Complex.ofRealHom)
    (fun i => match i with
      | 0 => C (-Complex.I) * X 0
      | 1 => C (-Complex.I) * X 1
      | 2 => X 0
      | 3 => X 1)

noncomputable def embZW : P2R →+* P4 :=
  (MvPolynomial.rename (fun i : Fin 2 => match i with | 0 => (2 : Fin 4) | 1 => (3 : Fin 4))).toRingHom

@[simp] lemma embZW_X0 : embZW (X 0) = vz := by simp [embZW, vz]
@[simp] lemma embZW_X1 : embZW (X 1) = vw := by simp [embZW, vw]

lemma φ_embZW (q : P2R) : φ (embZW q) = MvPolynomial.map Complex.ofRealHom q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [φ, embZW]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    fin_cases i <;> simp [φ, embZW]

lemma J₁_le_ker_φ : J₁ ≤ RingHom.ker φ := by
  rw [J₁, Ideal.span_le]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp [RingHom.mem_ker, φ, f₁, vx, vy, vz, vw]; ring
  · simp [RingHom.mem_ker, φ, vx, vz]; ring_nf; simp [← map_pow, Complex.I_sq]
  · simp [RingHom.mem_ker, φ, vx, vy, vz, vw]; ring_nf; simp [← map_pow, Complex.I_sq]
  · simp [RingHom.mem_ker, φ, vy, vw]; ring_nf; simp [← map_pow, Complex.I_sq]

lemma exists_normalForm_J₁ (p : P4) :
    ∃ a b c : P2R, p - (embZW a + vx * embZW b + vy * embZW c) ∈ J₁ := by
  have hx2 : vx ^ 2 + vz ^ 2 ∈ J₁ := subset_span (by simp)
  have hxy : vx * vy + vz * vw ∈ J₁ := subset_span (by simp)
  have hy2 : vy ^ 2 + vw ^ 2 ∈ J₁ := subset_span (by simp)
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r, 0, 0, ?_⟩
    simp [embZW]
  | add p q ihp ihq =>
    rcases ihp with ⟨a₁, b₁, c₁, h₁⟩
    rcases ihq with ⟨a₂, b₂, c₂, h₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
    have heq : (p + q) - (embZW (a₁ + a₂) + vx * embZW (b₁ + b₂) + vy * embZW (c₁ + c₂)) =
        (p - (embZW a₁ + vx * embZW b₁ + vy * embZW c₁)) +
        (q - (embZW a₂ + vx * embZW b₂ + vy * embZW c₂)) := by
      simp only [map_add]; ring
    rw [heq]
    exact J₁.add_mem h₁ h₂
  | mul_X p i ih =>
    rcases ih with ⟨a, b, c, h⟩
    fin_cases i <;> dsimp only
    · refine ⟨-(X 0 ^ 2 * b + X 0 * X 1 * c), a, 0, ?_⟩
      have h' := J₁.mul_mem_right vx h
      have h1 := J₁.mul_mem_right (embZW b) hx2
      have h2 := J₁.mul_mem_right (embZW c) hxy
      have heq : p * vx - (embZW (-(X 0 ^ 2 * b + X 0 * X 1 * c)) + vx * embZW a + vy * embZW 0) =
          (p - (embZW a + vx * embZW b + vy * embZW c)) * vx +
          (vx ^ 2 + vz ^ 2) * embZW b + (vx * vy + vz * vw) * embZW c := by
        simp only [map_neg, map_add, map_mul, map_pow, map_zero, embZW_X0, embZW_X1]
        ring
      change p * vx - _ ∈ J₁
      rw [heq]
      exact J₁.add_mem (J₁.add_mem h' h1) h2
    · refine ⟨-(X 0 * X 1 * b + X 1 ^ 2 * c), 0, a, ?_⟩
      have h' := J₁.mul_mem_right vy h
      have h1 := J₁.mul_mem_right (embZW b) hxy
      have h2 := J₁.mul_mem_right (embZW c) hy2
      have heq : p * vy - (embZW (-(X 0 * X 1 * b + X 1 ^ 2 * c)) + vx * embZW 0 + vy * embZW a) =
          (p - (embZW a + vx * embZW b + vy * embZW c)) * vy +
          (vx * vy + vz * vw) * embZW b + (vy ^ 2 + vw ^ 2) * embZW c := by
        simp only [map_neg, map_add, map_mul, map_pow, map_zero, embZW_X0, embZW_X1]
        ring
      change p * vy - _ ∈ J₁
      rw [heq]
      exact J₁.add_mem (J₁.add_mem h' h1) h2
    · refine ⟨a * X 0, b * X 0, c * X 0, ?_⟩
      have h' := J₁.mul_mem_right vz h
      have heq : p * vz - (embZW (a * X 0) + vx * embZW (b * X 0) + vy * embZW (c * X 0)) =
          (p - (embZW a + vx * embZW b + vy * embZW c)) * vz := by
        simp only [map_mul, embZW_X0]; ring
      change p * vz - _ ∈ J₁
      rw [heq]
      exact h'
    · refine ⟨a * X 1, b * X 1, c * X 1, ?_⟩
      have h' := J₁.mul_mem_right vw h
      have heq : p * vw - (embZW (a * X 1) + vx * embZW (b * X 1) + vy * embZW (c * X 1)) =
          (p - (embZW a + vx * embZW b + vy * embZW c)) * vw := by
        simp only [map_mul, embZW_X1]; ring
      change p * vw - _ ∈ J₁
      rw [heq]
      exact h'

lemma exists_factor_of_X0_mul_add_X1_mul {b c : P2R}
    (h : (X 0 : P2R) * b + X 1 * c = 0) :
    ∃ d : P2R, b = X 1 * d ∧ c = -(X 0 * d) := by
  have hmem : ∀ m ∈ b.support, 1 ≤ m 1 := by
    intro m hm
    by_contra hlt
    have hm1 : m 1 = 0 := by omega
    have hcoeff := congrArg (MvPolynomial.coeff (m + Finsupp.single 0 1)) h
    rw [coeff_add, coeff_zero] at hcoeff
    have hX0 : MvPolynomial.coeff (m + Finsupp.single 0 1) ((X 0 : P2R) * b) =
        MvPolynomial.coeff m b := by
      rw [mul_comm, coeff_mul_X]
    have hX1 : MvPolynomial.coeff (m + Finsupp.single 0 1) ((X 1 : P2R) * c) = 0 := by
      rw [mul_comm, coeff_mul_X']
      split_ifs with hle
      · exfalso
        have hne := Finsupp.mem_support_iff.mp hle
        simp [hm1] at hne
      · rfl
    rw [hX0, hX1, add_zero] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff
  let d : P2R := ∑ m ∈ b.support, monomial (m - Finsupp.single 1 1) (coeff m b)
  have hb : b = X 1 * d := by
    conv_lhs => rw [b.as_sum]
    simp only [d, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [X, monomial_mul, one_mul]
    refine congrArg (fun k => monomial k (coeff m b)) ?_
    ext i
    fin_cases i <;> dsimp only
    · simp
    · simp only [Fin.mk_one, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      have := hmem m hm
      omega
  refine ⟨d, hb, ?_⟩
  have hX1 : (X 1 : P2R) * (X 0 * d + c) = 0 := by
    linear_combination h - X 0 * hb
  have hX1ne : (X 1 : P2R) ≠ 0 := X_ne_zero 1
  have hsum : X 0 * d + c = 0 := (mul_eq_zero.mp hX1).resolve_left hX1ne
  linear_combination hsum

lemma J₁_eq_ker_φ : J₁ = RingHom.ker φ := by
  apply le_antisymm J₁_le_ker_φ
  intro p hp
  rcases exists_normalForm_J₁ p with ⟨a, b, c, hmem⟩
  have hφ0 : φ (embZW a + vx * embZW b + vy * embZW c) = 0 := by
    have hdiff := J₁_le_ker_φ hmem
    rw [RingHom.mem_ker, map_sub] at hdiff
    rw [RingHom.mem_ker] at hp
    linear_combination -hdiff + hp
  have hφ_eq : φ (embZW a + vx * embZW b + vy * embZW c) =
      MvPolynomial.map Complex.ofRealHom a -
        C Complex.I * MvPolynomial.map Complex.ofRealHom (X 0 * b + X 1 * c) := by
    rw [map_add, map_add, map_mul, map_mul, φ_embZW, φ_embZW, φ_embZW]
    have hvx : φ vx = C (-Complex.I) * X 0 := by simp [φ, vx]
    have hvy : φ vy = C (-Complex.I) * X 1 := by simp [φ, vy]
    rw [hvx, hvy, map_add, map_mul, map_mul, map_X, map_X, map_neg]
    ring
  rw [hφ_eq] at hφ0
  have ha : a = 0 := by
    ext m
    have hc := congrArg (fun q : P2C => (MvPolynomial.coeff m q).re) hφ0
    simp only [coeff_sub, coeff_C_mul, coeff_map, coeff_zero, Complex.zero_re,
      Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero] at hc
    exact hc
  have hbc : (X 0 : P2R) * b + X 1 * c = 0 := by
    ext m
    have hc := congrArg (fun q : P2C => (MvPolynomial.coeff m q).im) hφ0
    simp only [coeff_sub, coeff_C_mul, coeff_map, coeff_zero, Complex.zero_im,
      Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero] at hc
    exact hc
  rcases exists_factor_of_X0_mul_add_X1_mul hbc with ⟨d, rfl, rfl⟩
  have hf₁ : f₁ ∈ J₁ := subset_span (by simp)
  have hcomb : embZW a + vx * embZW (X 1 * d) + vy * embZW (-(X 0 * d)) = f₁ * embZW d := by
    simp only [ha, map_zero, zero_add, map_neg, map_mul, embZW_X0, embZW_X1, f₁]
    ring
  have hp_eq : p = (p - (embZW a + vx * embZW (X 1 * d) + vy * embZW (-(X 0 * d)))) +
      f₁ * embZW d := by
    rw [← hcomb]; ring
  rw [hp_eq]
  exact J₁.add_mem hmem (J₁.mul_mem_right (embZW d) hf₁)

instance J₁_isPrime : J₁.IsPrime := by
  rw [J₁_eq_ker_φ]
  exact RingHom.ker_isPrime φ

noncomputable def τ : P4 ≃+* P4 :=
  (MvPolynomial.renameEquiv ℝ (Equiv.swap (1 : Fin 4) 2)).toRingEquiv

@[simp] lemma τ_vx : τ vx = vx := by
  change MvPolynomial.rename (Equiv.swap (1 : Fin 4) 2) (X 0) = X 0
  rw [rename_X]; congr 1
@[simp] lemma τ_vy : τ vy = vz := by simp [τ, vy, vz]
@[simp] lemma τ_vz : τ vz = vy := by simp [τ, vy, vz]
@[simp] lemma τ_vw : τ vw = vw := by
  change MvPolynomial.rename (Equiv.swap (1 : Fin 4) 2) (X 3) = X 3
  rw [rename_X]; congr 1
@[simp] lemma τ_symm_eq : τ.symm = τ := by
  ext p
  simp [τ]

lemma τ_f₁ : τ f₁ = f₁ := by simp [f₁]; ring
lemma τ_f₂ : τ f₂ = f₂ := by simp [f₂]; ring

lemma ev₀_τ (p : P4) : ev₀ (τ p) = ev₀ p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [τ, ev₀]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i _ =>
    fin_cases i <;> simp [ev₀, τ]

lemma map_τ_I₀ : I₀.map (τ : P4 →+* P4) = I₀ := by
  rw [I₀, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl, rfl⟩
    · left; exact τ_f₁
    · right; exact τ_f₂
  · rintro (rfl | rfl)
    · exact ⟨f₁, Or.inl rfl, τ_f₁⟩
    · exact ⟨f₂, Or.inr rfl, τ_f₂⟩

lemma map_τ_J₁ : J₁.map (τ : P4 →+* P4) = J₂ := by
  rw [J₁, Ideal.map_span, J₂]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
    · left; exact τ_f₁
    · right; left; simp [map_add, map_pow]
    · right; right; left; simp [map_add, map_mul]
    · right; right; right; simp [map_add, map_pow]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨f₁, Or.inl rfl, τ_f₁⟩
    · exact ⟨vx ^ 2 + vz ^ 2, Or.inr (Or.inl rfl), by simp [map_add, map_pow]⟩
    · exact ⟨vx * vy + vz * vw, Or.inr (Or.inr (Or.inl rfl)), by simp [map_add, map_mul]⟩
    · exact ⟨vy ^ 2 + vw ^ 2, Or.inr (Or.inr (Or.inr rfl)), by simp [map_add, map_pow]⟩

lemma map_τ_J₂ : J₂.map (τ : P4 →+* P4) = J₁ := by
  rw [← map_τ_J₁, Ideal.map_map]
  have hcomp : (τ : P4 →+* P4).comp (τ : P4 →+* P4) = RingHom.id P4 := by
    ext p
    · simp [τ]
    · simp [τ]
  rw [hcomp, Ideal.map_id]

instance J₂_isPrime : J₂.IsPrime := by
  rw [← map_τ_J₁]
  exact Ideal.map_isPrime_of_equiv τ

/-! ### Section 2: J₁ ⊓ J₂ = I₀ -/

noncomputable def θ : P4 →+* P4 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin 4 => match i with
      | 0 => X 0 * X 2
      | 1 => X 0 * X 3
      | 2 => X 1 * X 2
      | 3 => X 1 * X 3)

@[simp] lemma θ_vx : θ vx = X 0 * X 2 := by simp [θ, vx]
@[simp] lemma θ_vy : θ vy = X 0 * X 3 := by simp [θ, vy]
@[simp] lemma θ_vz : θ vz = X 1 * X 2 := by simp [θ, vz]
@[simp] lemma θ_vw : θ vw = X 1 * X 3 := by simp [θ, vw]

lemma θ_f₁ : θ f₁ = 0 := by simp [f₁]; ring

lemma θ_f₂ : θ f₂ = (X 0 ^ 2 + X 1 ^ 2) * (X 2 ^ 2 + X 3 ^ 2) := by
  simp [f₂]; ring

noncomputable def segreExp (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![m 0 + m 1, m 2 + m 3, m 0 + m 2, m 1 + m 3]

lemma θ_monomial (m : Fin 4 →₀ ℕ) (r : ℝ) :
    θ (monomial m r) = monomial (segreExp m) r := by
  rw [monomial_eq, map_mul, θ, eval₂Hom_C, map_finsuppProd]
  have hprod : (m.prod fun i e => (eval₂Hom C (fun i : Fin 4 => match i with
      | 0 => (X 0 : P4) * X 2
      | 1 => X 0 * X 3
      | 2 => X 1 * X 2
      | 3 => X 1 * X 3)) (X i ^ e)) =
      (X 0 * X 2) ^ m 0 * (X 0 * X 3) ^ m 1 * (X 1 * X 2) ^ m 2 * (X 1 * X 3) ^ m 3 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (by simp)]
    simp [Fin.prod_univ_four]
  rw [hprod]
  have hRHS : monomial (segreExp m) r =
      C r * (X 0 ^ (m 0 + m 1) * X 1 ^ (m 2 + m 3) * X 2 ^ (m 0 + m 2) * X 3 ^ (m 1 + m 3)) := by
    rw [monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    simp [Fin.prod_univ_four, segreExp]
  rw [hRHS]
  congr 1
  simp only [mul_pow, pow_add]
  ring

lemma segreExp_inj {m₁ m₂ : Fin 4 →₀ ℕ}
    (h₁ : m₁ 0 = 0 ∨ m₁ 3 = 0) (h₂ : m₂ 0 = 0 ∨ m₂ 3 = 0)
    (heq : segreExp m₁ = segreExp m₂) : m₁ = m₂ := by
  have e0 : m₁ 0 + m₁ 1 = m₂ 0 + m₂ 1 := by
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) heq; simpa [segreExp] using this
  have e1 : m₁ 2 + m₁ 3 = m₂ 2 + m₂ 3 := by
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) heq; simpa [segreExp] using this
  have e2 : m₁ 0 + m₁ 2 = m₂ 0 + m₂ 2 := by
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) heq; simpa [segreExp] using this
  have e3 : m₁ 1 + m₁ 3 = m₂ 1 + m₂ 3 := by
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq; simpa [segreExp] using this
  ext i
  fin_cases i <;> dsimp only
  · change m₁ 0 = m₂ 0; omega
  · change m₁ 1 = m₂ 1; omega
  · change m₁ 2 = m₂ 2; omega
  · change m₁ 3 = m₂ 3; omega

lemma reduce_monomial_mod_f₁ (m : Fin 4 →₀ ℕ) (r : ℝ) :
    ∃ q : P4, monomial m r - q ∈ Ideal.span {f₁} ∧
      ∀ n ∈ q.support, n 0 = 0 ∨ n 3 = 0 := by
  generalize hk : min (m 0) (m 3) = k
  induction k generalizing m with
  | zero =>
    refine ⟨monomial m r, by simp, ?_⟩
    intro n hn
    have hnm : n = m := by
      have := support_monomial_subset hn
      simpa using this
    subst hnm
    omega
  | succ k ih =>
    have hm0 : 1 ≤ m 0 := by omega
    have hm3 : 1 ≤ m 3 := by omega
    let m' : Fin 4 →₀ ℕ := m - Finsupp.single 0 1 - Finsupp.single 3 1
    let m2 : Fin 4 →₀ ℕ := m' + Finsupp.single 1 1 + Finsupp.single 2 1
    have hmin : min (m2 0) (m2 3) = k := by
      have h0 : m2 0 = m 0 - 1 := by simp [m2, m']
      have h3 : m2 3 = m 3 - 1 := by simp [m2, m']
      omega
    rcases ih m2 hmin with ⟨q, hq_mem, hq_supp⟩
    have hm_eq : m' + Finsupp.single 0 1 + Finsupp.single 3 1 = m := by
      ext i; fin_cases i <;> simp [m'] <;> omega
    have hstep : monomial m r - monomial m2 r = monomial m' r * f₁ := by
      have h1 : monomial m' r * (vx * vw) = monomial m r := by
        rw [← hm_eq, vx, vw, X, X, ← mul_assoc, monomial_mul, monomial_mul, mul_one, mul_one]
      have h2 : monomial m' r * (vy * vz) = monomial m2 r := by
        rw [vy, vz, X, X, ← mul_assoc, monomial_mul, monomial_mul, mul_one, mul_one]
      rw [f₁, mul_sub, h1, h2]
    refine ⟨q, ?_, hq_supp⟩
    have hdiff : monomial m r - q = monomial m' r * f₁ + (monomial m2 r - q) := by
      linear_combination hstep
    rw [hdiff]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (subset_span rfl)) hq_mem

lemma reduce_mod_f₁ (p : P4) :
    ∃ q : P4, p - q ∈ Ideal.span {f₁} ∧ ∀ n ∈ q.support, n 0 = 0 ∨ n 3 = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r => exact reduce_monomial_mod_f₁ m r
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, h₁, hs₁⟩
    rcases ih₂ with ⟨q₂, h₂, hs₂⟩
    refine ⟨q₁ + q₂, ?_, ?_⟩
    · have heq : (p₁ + p₂) - (q₁ + q₂) = (p₁ - q₁) + (p₂ - q₂) := by ring
      rw [heq]
      exact Ideal.add_mem _ h₁ h₂
    · intro n hn
      rcases Finset.mem_union.mp (support_add hn) with h | h
      · exact hs₁ n h
      · exact hs₂ n h

lemma ker_θ_eq_span_f₁ : RingHom.ker θ = Ideal.span {f₁} := by
  apply le_antisymm
  · intro p hp
    rcases reduce_mod_f₁ p with ⟨q, hmem, hsupp⟩
    have hθq : θ q = 0 := by
      have hdiff : θ (p - q) = 0 := by
        have hle : Ideal.span {f₁} ≤ RingHom.ker θ := by
          rw [Ideal.span_le]; rintro _ rfl; exact θ_f₁
        exact hle hmem
      rw [map_sub] at hdiff
      rw [RingHom.mem_ker] at hp
      linear_combination -hdiff + hp
    have hq0 : q = 0 := by
      ext m
      by_cases hm : m ∈ q.support
      · have h0 := congrArg (MvPolynomial.coeff (segreExp m)) hθq
        rw [q.as_sum, map_sum, coeff_sum] at h0
        simp only [θ_monomial, coeff_monomial] at h0
        rw [Finset.sum_eq_single m] at h0
        · simpa using h0
        · intro n hn hnm
          rw [if_neg]
          intro heq
          exact hnm (segreExp_inj (hsupp n hn) (hsupp m hm) heq)
        · intro hnot; exact absurd hm hnot
      · exact Finsupp.notMem_support_iff.mp hm
    subst hq0
    simpa using hmem
  · rw [Ideal.span_le]
    rintro _ rfl
    exact θ_f₁

lemma mem_range_θ_of_balanced {q : P4}
    (hbal : ∀ m ∈ q.support, m 0 + m 1 = m 2 + m 3) :
    ∃ h : P4, θ h = q := by
  have hmon : ∀ m : Fin 4 →₀ ℕ, m 0 + m 1 = m 2 + m 3 → ∃ m' : Fin 4 →₀ ℕ, segreExp m' = m := by
    intro m hm
    by_cases hle : m 3 ≤ m 0
    · refine ⟨Finsupp.equivFunOnFinite.symm ![m 0 - m 3, m 3, m 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [segreExp] <;> omega
    · refine ⟨Finsupp.equivFunOnFinite.symm ![0, m 0, m 2, m 3 - m 0], ?_⟩
      ext i; fin_cases i <;> simp [segreExp] <;> omega
  classical
  let g : (Fin 4 →₀ ℕ) → P4 := fun m =>
    if h : m 0 + m 1 = m 2 + m 3 then monomial (Classical.choose (hmon m h)) (coeff m q) else 0
  refine ⟨∑ m ∈ q.support, g m, ?_⟩
  rw [map_sum]
  conv_rhs => rw [q.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [g, dif_pos (hbal m hm), θ_monomial]
  rw [Classical.choose_spec (hmon m (hbal m hm))]

noncomputable def η : P4 →+* P3C :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Complex.ofRealHom)
    (fun i : Fin 4 => match i with
      | 0 => X 0
      | 1 => X 1
      | 2 => C Complex.I * X 2
      | 3 => X 2)

noncomputable def embSTV : P3R →+* P4 :=
  (MvPolynomial.rename (fun i : Fin 3 => match i with | 0 => (0 : Fin 4) | 1 => (1 : Fin 4) | 2 => (3 : Fin 4))).toRingHom

@[simp] lemma embSTV_X0 : embSTV (X 0) = X 0 := by simp [embSTV]
@[simp] lemma embSTV_X1 : embSTV (X 1) = X 1 := by simp [embSTV]
@[simp] lemma embSTV_X2 : embSTV (X 2) = X 3 := by simp [embSTV]

lemma η_embSTV (q : P3R) : η (embSTV q) = MvPolynomial.map Complex.ofRealHom q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [η, embSTV]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    fin_cases i <;> simp [η, embSTV]

lemma exists_normalForm_u2v2 (p : P4) :
    ∃ a b : P3R, p - (embSTV a + X 2 * embSTV b) ∈ Ideal.span {(X 2 : P4) ^ 2 + X 3 ^ 2} := by
  have hu2 : (X 2 : P4) ^ 2 + X 3 ^ 2 ∈ Ideal.span {(X 2 : P4) ^ 2 + X 3 ^ 2} := subset_span rfl
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, by simp [embSTV]⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨a₁, b₁, h₁⟩
    rcases ihq with ⟨a₂, b₂, h₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    have heq : (p + q) - (embSTV (a₁ + a₂) + X 2 * embSTV (b₁ + b₂)) =
        (p - (embSTV a₁ + X 2 * embSTV b₁)) + (q - (embSTV a₂ + X 2 * embSTV b₂)) := by
      simp only [map_add]; ring
    rw [heq]
    exact Ideal.add_mem _ h₁ h₂
  | mul_X p i ih =>
    rcases ih with ⟨a, b, h⟩
    fin_cases i <;> dsimp only
    · refine ⟨a * X 0, b * X 0, ?_⟩
      have heq : p * X 0 - (embSTV (a * X 0) + X 2 * embSTV (b * X 0)) =
          (p - (embSTV a + X 2 * embSTV b)) * X 0 := by simp only [map_mul, embSTV_X0]; ring
      change p * X 0 - _ ∈ _
      rw [heq]; exact Ideal.mul_mem_right _ _ h
    · refine ⟨a * X 1, b * X 1, ?_⟩
      have heq : p * X 1 - (embSTV (a * X 1) + X 2 * embSTV (b * X 1)) =
          (p - (embSTV a + X 2 * embSTV b)) * X 1 := by simp only [map_mul, embSTV_X1]; ring
      change p * X 1 - _ ∈ _
      rw [heq]; exact Ideal.mul_mem_right _ _ h
    · refine ⟨-(X 2 ^ 2 * b), a, ?_⟩
      have h1 := Ideal.mul_mem_right (X 2) _ h
      have h2 := Ideal.mul_mem_right (embSTV b) _ hu2
      have heq : p * X 2 - (embSTV (-(X 2 ^ 2 * b)) + X 2 * embSTV a) =
          (p - (embSTV a + X 2 * embSTV b)) * X 2 + ((X 2 : P4) ^ 2 + X 3 ^ 2) * embSTV b := by
        simp only [map_neg, map_mul, map_pow, embSTV_X2]; ring
      change p * X 2 - _ ∈ _
      rw [heq]; exact Ideal.add_mem _ h1 h2
    · refine ⟨a * X 2, b * X 2, ?_⟩
      have heq : p * X 3 - (embSTV (a * X 2) + X 2 * embSTV (b * X 2)) =
          (p - (embSTV a + X 2 * embSTV b)) * X 3 := by simp only [map_mul, embSTV_X2]; ring
      change p * X 3 - _ ∈ _
      rw [heq]; exact Ideal.mul_mem_right _ _ h

lemma dvd_of_mul_s2t2_eq_mul_u2v2 {q₁ q₂ : P4}
    (h : ((X 0 : P4) ^ 2 + X 1 ^ 2) * q₁ = ((X 2 : P4) ^ 2 + X 3 ^ 2) * q₂) :
    ∃ q : P4, q₁ = ((X 2 : P4) ^ 2 + X 3 ^ 2) * q := by
  have hηu2 : η ((X 2 : P4) ^ 2 + X 3 ^ 2) = 0 := by
    simp [η]; ring_nf; simp [← map_pow, Complex.I_sq]
  have hη : η ((X 0 : P4) ^ 2 + X 1 ^ 2) * η q₁ = 0 := by
    rw [← map_mul, h, map_mul, hηu2, zero_mul]
  have hηne : η ((X 0 : P4) ^ 2 + X 1 ^ 2) ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0)) h0
    simp [η] at hc
  have hηq₁ : η q₁ = 0 := (mul_eq_zero.mp hη).resolve_left hηne
  rcases exists_normalForm_u2v2 q₁ with ⟨a, b, hmem⟩
  have hmem_ker : Ideal.span {(X 2 : P4) ^ 2 + X 3 ^ 2} ≤ RingHom.ker η := by
    rw [Ideal.span_le]; rintro _ rfl; exact hηu2
  have hηab : η (embSTV a + X 2 * embSTV b) = 0 := by
    have hdiff := hmem_ker hmem
    rw [RingHom.mem_ker, map_sub] at hdiff
    linear_combination -hdiff + hηq₁
  have hη_eq : η (embSTV a + X 2 * embSTV b) =
      MvPolynomial.map Complex.ofRealHom a +
        C Complex.I * MvPolynomial.map Complex.ofRealHom (X 2 * b) := by
    rw [map_add, map_mul, η_embSTV, η_embSTV]
    have hX2 : η (X 2) = C Complex.I * X 2 := by simp [η]
    rw [hX2, map_mul, map_X]
    ring
  rw [hη_eq] at hηab
  have ha : a = 0 := by
    ext m
    have hc := congrArg (fun q : P3C => (MvPolynomial.coeff m q).re) hηab
    simp only [coeff_add, coeff_C_mul, coeff_map, coeff_zero, Complex.zero_re,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero] at hc
    exact hc
  have hxb : (X 2 : P3R) * b = 0 := by
    ext m
    have hc := congrArg (fun q : P3C => (MvPolynomial.coeff m q).im) hηab
    simp only [coeff_add, coeff_C_mul, coeff_map, coeff_zero, Complex.zero_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at hc
    exact hc
  have hb : b = 0 := (mul_eq_zero.mp hxb).resolve_left (X_ne_zero 2)
  rw [ha, hb, map_zero, mul_zero, add_zero, sub_zero] at hmem
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  exact ⟨q, hq⟩

lemma balanced_of_mul_g {f q : P4}
    (h : θ f = ((X 0 : P4) ^ 2 + X 1 ^ 2) * ((X 2 : P4) ^ 2 + X 3 ^ 2) * q) :
    ∀ m ∈ q.support, m 0 + m 1 = m 2 + m 3 := by
  classical
  let q_bal : P4 := ∑ m ∈ q.support.filter (fun m => m 0 + m 1 = m 2 + m 3),
    monomial m (coeff m q)
  let q_unbal : P4 := ∑ m ∈ q.support.filter (fun m => m 0 + m 1 ≠ m 2 + m 3),
    monomial m (coeff m q)
  have hsplit : q = q_bal + q_unbal := by
    conv_lhs => rw [q.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  let g : P4 := ((X 0 : P4) ^ 2 + X 1 ^ 2) * ((X 2 : P4) ^ 2 + X 3 ^ 2)
  have hg_bal : ∀ m ∈ g.support, m 0 + m 1 = m 2 + m 3 := by
    have hg_eq : g = θ f₂ := θ_f₂.symm
    rw [hg_eq]
    intro m hm
    rw [f₂.as_sum, map_sum] at hm
    rcases Finset.mem_biUnion.mp (support_sum hm) with ⟨n, _, hn⟩
    rw [θ_monomial] at hn
    have hmn : m = segreExp n := by simpa using support_monomial_subset hn
    subst hmn
    simp [segreExp]; omega
  have hθf_bal : ∀ m ∈ (θ f).support, m 0 + m 1 = m 2 + m 3 := by
    intro m hm
    rw [f.as_sum, map_sum] at hm
    rcases Finset.mem_biUnion.mp (support_sum hm) with ⟨n, _, hn⟩
    rw [θ_monomial] at hn
    have hmn : m = segreExp n := by simpa using support_monomial_subset hn
    subst hmn
    simp [segreExp]; omega
  have hmul_bal : ∀ (r : P4), (∀ m ∈ r.support, m 0 + m 1 = m 2 + m 3) →
      ∀ m ∈ (g * r).support, m 0 + m 1 = m 2 + m 3 := by
    intro r hr m hm
    rcases Finset.mem_add.mp (support_mul g r hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have h1 := hg_bal m₁ hm₁
    have h2 := hr m₂ hm₂
    simp only [Finsupp.coe_add, Pi.add_apply]; omega
  have hmul_unbal : ∀ m ∈ (g * q_unbal).support, m 0 + m 1 ≠ m 2 + m 3 := by
    intro m hm
    rcases Finset.mem_add.mp (support_mul g q_unbal hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have h1 := hg_bal m₁ hm₁
    rcases Finset.mem_biUnion.mp (support_sum hm₂) with ⟨n, hn, hmn⟩
    have heq : m₂ = n := by simpa using support_monomial_subset hmn
    subst heq
    have h2 := (Finset.mem_filter.mp hn).2
    simp only [Finsupp.coe_add, Pi.add_apply]; omega
  have hqbal_bal : ∀ m ∈ q_bal.support, m 0 + m 1 = m 2 + m 3 := by
    intro m hm
    rcases Finset.mem_biUnion.mp (support_sum hm) with ⟨n, hn, hmn⟩
    have heq : m = n := by simpa using support_monomial_subset hmn
    subst heq
    exact (Finset.mem_filter.mp hn).2
  have hgqunbal : g * q_unbal = 0 := by
    have heq : g * q_unbal = θ f - g * q_bal := by
      have : θ f = g * (q_bal + q_unbal) := by rw [← hsplit]; exact h
      linear_combination -this
    ext m
    by_cases hm : m ∈ (g * q_unbal).support
    · exfalso
      have hu := hmul_unbal m hm
      rw [heq, sub_eq_add_neg] at hm
      rcases Finset.mem_union.mp (support_add hm) with h1 | h2
      · exact hu (hθf_bal m h1)
      · rw [support_neg] at h2
        exact hu (hmul_bal q_bal hqbal_bal m h2)
    · exact Finsupp.notMem_support_iff.mp hm
  have hgne : g ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (1 : ℝ))) h0
    simp [g] at hc
  have hqunbal0 : q_unbal = 0 := (mul_eq_zero.mp hgqunbal).resolve_left hgne
  intro m hm
  by_contra hne
  have hm_f : m ∈ q.support.filter (fun m => m 0 + m 1 ≠ m 2 + m 3) :=
    Finset.mem_filter.mpr ⟨hm, hne⟩
  have h0 := congrArg (MvPolynomial.coeff m) hqunbal0
  simp only [q_unbal, coeff_sum, coeff_monomial, coeff_zero] at h0
  rw [Finset.sum_eq_single m] at h0
  · simp only [↓reduceIte] at h0
    exact (mem_support_iff.mp hm) h0
  · intro n _ hnm; exact if_neg hnm
  · intro hnot; exact absurd hm_f hnot

lemma J₁_inf_J₂ : J₁ ⊓ J₂ = I₀ := by
  apply le_antisymm
  · intro f ⟨hf₁, hf₂⟩
    have hθJ₁ : J₁ ≤ Ideal.comap θ (Ideal.span {(X 0 : P4) ^ 2 + X 1 ^ 2}) := by
      rw [J₁, Ideal.span_le]
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp [θ_f₁]
      · refine Ideal.mem_span_singleton.mpr ⟨X 2 ^ 2, ?_⟩
        simp only [map_add, map_pow, θ_vx, θ_vz]; ring
      · refine Ideal.mem_span_singleton.mpr ⟨X 2 * X 3, ?_⟩
        simp only [map_add, map_mul, θ_vx, θ_vy, θ_vz, θ_vw]; ring
      · refine Ideal.mem_span_singleton.mpr ⟨X 3 ^ 2, ?_⟩
        simp only [map_add, map_pow, θ_vy, θ_vw]; ring
    have hθJ₂ : J₂ ≤ Ideal.comap θ (Ideal.span {(X 2 : P4) ^ 2 + X 3 ^ 2}) := by
      rw [J₂, Ideal.span_le]
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp [θ_f₁]
      · refine Ideal.mem_span_singleton.mpr ⟨X 0 ^ 2, ?_⟩
        simp only [map_add, map_pow, θ_vx, θ_vy]; ring
      · refine Ideal.mem_span_singleton.mpr ⟨X 0 * X 1, ?_⟩
        simp only [map_add, map_mul, θ_vx, θ_vy, θ_vz, θ_vw]; ring
      · refine Ideal.mem_span_singleton.mpr ⟨X 1 ^ 2, ?_⟩
        simp only [map_add, map_pow, θ_vz, θ_vw]; ring
    rcases Ideal.mem_span_singleton.mp (hθJ₁ hf₁) with ⟨q₁, hq₁⟩
    rcases Ideal.mem_span_singleton.mp (hθJ₂ hf₂) with ⟨q₂, hq₂⟩
    rcases dvd_of_mul_s2t2_eq_mul_u2v2 (hq₁.symm.trans hq₂) with ⟨q, rfl⟩
    have hθf : θ f = ((X 0 : P4) ^ 2 + X 1 ^ 2) * ((X 2 : P4) ^ 2 + X 3 ^ 2) * q := by
      rw [hq₁]; ring
    rcases mem_range_θ_of_balanced (balanced_of_mul_g hθf) with ⟨h, hθh⟩
    have hker : f - f₂ * h ∈ RingHom.ker θ := by
      rw [RingHom.mem_ker, map_sub, map_mul, θ_f₂, hθh, hθf, sub_self]
    rw [ker_θ_eq_span_f₁] at hker
    have hspan_le : Ideal.span {f₁} ≤ I₀ := Ideal.span_mono (by simp)
    have hf₂_mem : f₂ ∈ I₀ := subset_span (by simp)
    have heq : f = (f - f₂ * h) + f₂ * h := by ring
    rw [heq]
    exact I₀.add_mem (hspan_le hker) (I₀.mul_mem_right h hf₂_mem)
  · exact le_inf I₀_le_J₁ I₀_le_J₂

/-! ### Section 3: The counterexample ring R, its regularity, and Krull dimension -/

abbrev A₀ := P4 ⧸ I₀

noncomputable abbrev mkA : P4 →+* A₀ := Ideal.Quotient.mk I₀

noncomputable def evA : A₀ →+* ℝ := Ideal.Quotient.lift I₀ ev₀ (fun _ h => I₀_le_ker_ev₀ h)

@[simp] lemma evA_mkA (p : P4) : evA (mkA p) = ev₀ p := Ideal.Quotient.lift_mk I₀ ev₀ _

noncomputable def m₀ : Ideal A₀ := RingHom.ker evA

instance m₀_isPrime : m₀.IsPrime := RingHom.ker_isPrime evA

def R : Type := Localization.AtPrime m₀

noncomputable instance : CommRing R :=
  inferInstanceAs (CommRing (Localization.AtPrime m₀))

instance : IsLocalRing R :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime m₀))

noncomputable instance : Algebra A₀ R :=
  inferInstanceAs (Algebra A₀ (Localization.AtPrime m₀))

instance : IsLocalization m₀.primeCompl R :=
  inferInstanceAs (IsLocalization m₀.primeCompl (Localization.AtPrime m₀))

instance : IsLocalization.AtPrime R m₀ :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime m₀) m₀)

instance : IsNoetherianRing R :=
  IsLocalization.isNoetherianRing m₀.primeCompl R inferInstance

noncomputable def toR : P4 →+* R := (algebraMap A₀ R).comp mkA

lemma mkA_ker : RingHom.ker mkA = I₀ := Ideal.mk_ker

lemma comap_m₀ : m₀.comap mkA = RingHom.ker ev₀ := by
  ext p
  simp [m₀]

lemma mem_maximalIdeal_toR_iff (p : P4) :
    toR p ∈ IsLocalRing.maximalIdeal R ↔ ev₀ p = 0 := by
  change algebraMap A₀ R (mkA p) ∈ IsLocalRing.maximalIdeal R ↔ _
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m₀ R]
  rw [← Ideal.mem_comap]
  have hcomap : (m₀.map (algebraMap A₀ R)).comap (algebraMap A₀ R) = m₀ :=
    IsLocalization.under_map_of_isPrime_disjoint m₀.primeCompl R m₀_isPrime disjoint_compl_left
  rw [hcomap]
  simp [m₀]

noncomputable def aR : R := toR (vx - vw)
noncomputable def bR : R := toR (vy - vz)

lemma vx_sub_vw_notMem_J₁ : vx - vw ∉ J₁ := by
  rw [J₁_eq_ker_φ, RingHom.mem_ker]
  intro h
  have hc := congrArg (MvPolynomial.eval ![0, (1 : ℂ)]) h
  simp [φ, vx, vw] at hc

lemma vx_sub_vw_notMem_J₂ : vx - vw ∉ J₂ := by
  intro h
  have h1 : τ (vx - vw) ∈ J₂.map (τ : P4 →+* P4) := Ideal.mem_map_of_mem _ h
  rw [map_τ_J₂] at h1
  simp only [map_sub, τ_vx, τ_vw] at h1
  exact vx_sub_vw_notMem_J₁ h1

lemma isSMulRegular_aA : IsSMulRegular A₀ (mkA (vx - vw)) := by
  intro u v huv
  induction u using Submodule.Quotient.induction_on with | _ p
  induction v using Submodule.Quotient.induction_on with | _ q
  change mkA (vx - vw) * mkA p = mkA (vx - vw) * mkA q at huv
  rw [← map_mul, ← map_mul] at huv
  have hmem : (vx - vw) * (p - q) ∈ I₀ := by
    rw [mul_sub]
    exact Ideal.Quotient.eq.mp huv
  rw [← J₁_inf_J₂] at hmem
  have hpq₁ : p - q ∈ J₁ := (J₁_isPrime.mem_or_mem hmem.1).resolve_left vx_sub_vw_notMem_J₁
  have hpq₂ : p - q ∈ J₂ := (J₂_isPrime.mem_or_mem hmem.2).resolve_left vx_sub_vw_notMem_J₂
  exact Ideal.Quotient.eq.mpr (J₁_inf_J₂ ▸ ⟨hpq₁, hpq₂⟩)

lemma isSMulRegular_aR : IsSMulRegular R aR := by
  intro u v huv
  rcases IsLocalization.mk'_surjective m₀.primeCompl u with ⟨⟨u₀, su⟩, rfl⟩
  rcases IsLocalization.mk'_surjective m₀.primeCompl v with ⟨⟨v₀, sv⟩, rfl⟩
  change algebraMap A₀ R (mkA (vx - vw)) * IsLocalization.mk' R u₀ su =
    algebraMap A₀ R (mkA (vx - vw)) * IsLocalization.mk' R v₀ sv at huv
  rw [← IsLocalization.mk'_one (M := m₀.primeCompl) R, ← IsLocalization.mk'_mul,
    ← IsLocalization.mk'_mul, one_mul, one_mul, IsLocalization.mk'_eq_iff_eq] at huv
  rcases IsLocalization.exists_of_eq (M := m₀.primeCompl) huv with ⟨t, ht⟩
  have ht' : mkA (vx - vw) * (t.1 * (sv.1 * u₀)) = mkA (vx - vw) * (t.1 * (su.1 * v₀)) := by
    linear_combination ht
  have heq := isSMulRegular_aA ht'
  change IsLocalization.mk' R u₀ su = IsLocalization.mk' R v₀ sv
  rw [IsLocalization.mk'_eq_iff_eq]
  exact (IsLocalization.eq_iff_exists m₀.primeCompl R).mpr ⟨t, by linear_combination heq⟩

-- Proof that (y - z) is regular modulo (f₁, f₂, x - w)
noncomputable def α : P4 →+* P3R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin 4 => match i with
      | 0 => X 0
      | 1 => C (2⁻¹ : ℝ) * (X 1 + X 2)
      | 2 => C (2⁻¹ : ℝ) * (X 1 - X 2)
      | 3 => X 0)

noncomputable def β : P3R →+* P4 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin 3 => match i with
      | 0 => vx
      | 1 => vy + vz
      | 2 => vy - vz)

private lemma C_half_mul_two {σ : Type*} : (C (2⁻¹ : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
  have h2 : (2 : MvPolynomial σ ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
  rw [h2, ← map_mul]
  norm_num

private lemma C_quarter_mul_four {σ : Type*} : (C (4⁻¹ : ℝ) : MvPolynomial σ ℝ) * 4 = 1 := by
  have h4 : (4 : MvPolynomial σ ℝ) = C (4 : ℝ) := (map_ofNat C 4).symm
  rw [h4, ← map_mul]
  norm_num

lemma α_β (q : P3R) : α (β q) = q := by
  have h2 : (C (2⁻¹ : ℝ) : P3R) * 2 = 1 := C_half_mul_two
  induction q using MvPolynomial.induction_on with
  | C r => simp [α, β]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, ih]
    congr 1
    fin_cases i <;> dsimp only
    · simp [α, β, vx]
    · have : α (β (X 1)) = X 1 := by
        simp [α, β, vy, vz]; linear_combination X 1 * h2
      exact this
    · have : α (β (X 2)) = X 2 := by
        simp [α, β, vy, vz]; linear_combination X 2 * h2
      exact this

lemma sub_β_α_mem (p : P4) : p - β (α p) ∈ Ideal.span {vx - vw} := by
  have h2 : (C (2⁻¹ : ℝ) : P4) * 2 = 1 := C_half_mul_two
  induction p using MvPolynomial.induction_on with
  | C r => simp [α, β]
  | add p q ihp ihq =>
    have heq : (p + q) - β (α (p + q)) = (p - β (α p)) + (q - β (α q)) := by
      simp only [map_add]; ring
    rw [heq]; exact Ideal.add_mem _ ihp ihq
  | mul_X p i ih =>
    have hstep : p * X i - β (α (p * X i)) =
        (p - β (α p)) * X i + β (α p) * (X i - β (α (X i))) := by
      simp only [map_mul]; ring
    rw [hstep]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ ?_)
    fin_cases i <;> dsimp only
    · change vx - β (α vx) ∈ _; simp [α, β, vx]
    · change vy - β (α vy) ∈ _
      have : vy - β (α vy) = 0 := by simp [α, β, vy, vz]; linear_combination -vy * h2
      simp [this]
    · change vz - β (α vz) ∈ _
      have : vz - β (α vz) = 0 := by simp [α, β, vy, vz]; linear_combination -vz * h2
      simp [this]
    · change vw - β (α vw) ∈ _
      have : vw - β (α vw) = -(vx - vw) := by simp [α, β, vx, vw]
      rw [this]
      exact neg_mem (subset_span rfl)

lemma mem_span_f1_f2_xw_iff (p : P4) :
    p ∈ Ideal.span {f₁, f₂, vx - vw} ↔
      α p ∈ Ideal.span {4 * (X 0 : P3R) ^ 2 + X 2 ^ 2, (X 1 : P3R) ^ 2} := by
  set K : Ideal P3R := Ideal.span {4 * (X 0 : P3R) ^ 2 + X 2 ^ 2, (X 1 : P3R) ^ 2}
  set L : Ideal P4 := Ideal.span {f₁, f₂, vx - vw}
  have h2 : (C (2⁻¹ : ℝ) : P3R) * 2 = 1 := C_half_mul_two
  have h4 : (C (4⁻¹ : ℝ) : P3R) * 4 = 1 := C_quarter_mul_four
  constructor
  · intro hp
    have hle : L ≤ Ideal.comap α K := by
      dsimp only [L]
      rw [Ideal.span_le]
      intro g hg
      have hk1 : 4 * (X 0 : P3R) ^ 2 + X 2 ^ 2 ∈ K := subset_span (by simp)
      have hk2 : (X 1 : P3R) ^ 2 ∈ K := subset_span (by simp)
      rcases hg with rfl | rfl | rfl
      · have hαf₁ : α f₁ = C (4⁻¹ : ℝ) * (4 * (X 0 : P3R) ^ 2 + X 2 ^ 2) -
            C (4⁻¹ : ℝ) * (X 1 : P3R) ^ 2 := by
          have h2sq : (C (2⁻¹ : ℝ) : P3R) ^ 2 = C (4⁻¹ : ℝ) := by
            rw [← map_pow]; norm_num
          simp only [α, f₁, vx, vy, vz, vw, map_sub, map_mul, eval₂Hom_X']
          linear_combination -X 0 ^ 2 * h4 + (X 2 ^ 2 - X 1 ^ 2) * h2sq
        change α f₁ ∈ K
        rw [hαf₁]
        exact K.sub_mem (K.mul_mem_left _ hk1) (K.mul_mem_left _ hk2)
      · have hαf₂ : α f₂ = C (2⁻¹ : ℝ) * (4 * (X 0 : P3R) ^ 2 + X 2 ^ 2) +
            C (2⁻¹ : ℝ) * (X 1 : P3R) ^ 2 := by
          have h2sq : (C (2⁻¹ : ℝ) : P3R) ^ 2 * 2 = C (2⁻¹ : ℝ) := by
            have : (2 : P3R) = C (2 : ℝ) := (map_ofNat C 2).symm
            rw [this, ← map_pow, ← map_mul]; norm_num
          simp only [α, f₂, vx, vy, vz, vw, map_add, map_pow, eval₂Hom_X']
          linear_combination -2 * X 0 ^ 2 * h2 + (X 1 ^ 2 + X 2 ^ 2) * h2sq
        change α f₂ ∈ K
        rw [hαf₂]
        exact K.add_mem (K.mul_mem_left _ hk1) (K.mul_mem_left _ hk2)
      · simp [α, vx, vw]
    exact hle hp
  · intro hα
    have hle : K ≤ Ideal.comap β L := by
      dsimp only [K]
      rw [Ideal.span_le]
      intro g hg
      have hf1 : f₁ ∈ L := subset_span (by simp)
      have hf2 : f₂ ∈ L := subset_span (by simp)
      have hxw : vx - vw ∈ L := subset_span (by simp)
      rcases hg with rfl | rfl
      · have hβ1 : β (4 * (X 0 : P3R) ^ 2 + X 2 ^ 2) =
            2 * f₁ + f₂ + (vx - vw) * (3 * vx + vw) := by
          simp only [map_add, map_mul, map_pow, map_ofNat, β, eval₂Hom_X', f₁, f₂, vx, vy, vz, vw]
          ring
        change β (4 * (X 0 : P3R) ^ 2 + X 2 ^ 2) ∈ L
        rw [hβ1]
        exact L.add_mem (L.add_mem (L.mul_mem_left _ hf1) hf2) (L.mul_mem_right _ hxw)
      · have hβ2 : β ((X 1 : P3R) ^ 2) = f₂ - 2 * f₁ - (vx - vw) ^ 2 := by
          simp only [map_pow, β, eval₂Hom_X', f₁, f₂, vx, vy, vz, vw]
          ring
        change β ((X 1 : P3R) ^ 2) ∈ L
        rw [hβ2]
        exact L.sub_mem (L.sub_mem hf2 (L.mul_mem_left _ hf1))
          (by rw [sq]; exact L.mul_mem_right _ hxw)
    have hβ : β (α p) ∈ L := hle hα
    have hsub : p - β (α p) ∈ L :=
      (Ideal.span_mono (by simp : ({vx - vw} : Set P4) ⊆ {f₁, f₂, vx - vw})) (sub_β_α_mem p)
    have heq : p = (p - β (α p)) + β (α p) := by ring
    rw [heq]
    exact L.add_mem hsub hβ

noncomputable def embXV : P2R →+* P3R :=
  (MvPolynomial.rename (fun i : Fin 2 => match i with | 0 => (0 : Fin 3) | 1 => (2 : Fin 3))).toRingHom

@[simp] lemma embXV_X0 : embXV (X 0) = X 0 := by simp [embXV]
@[simp] lemma embXV_X1 : embXV (X 1) = X 2 := by simp [embXV]

noncomputable def ψ2 : P2R →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun i : Fin 2 => match i with
      | 0 => Polynomial.X
      | 1 => Polynomial.C (2 * Complex.I) * Polynomial.X)

lemma ker_ψ2 : RingHom.ker ψ2 = Ideal.span {4 * (X 0 : P2R) ^ 2 + X 1 ^ 2} := by
  set I2 : Ideal P2R := Ideal.span {4 * (X 0 : P2R) ^ 2 + X 1 ^ 2}
  have hgen : 4 * (X 0 : P2R) ^ 2 + X 1 ^ 2 ∈ RingHom.ker ψ2 := by
    rw [RingHom.mem_ker]
    simp only [map_add, map_mul, map_pow, map_ofNat, ψ2, eval₂Hom_X']
    have hsq : (2 * Polynomial.C Complex.I * Polynomial.X) ^ 2 = -(4 * Polynomial.X ^ 2) := by
      rw [mul_pow, mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one]
      ring
    rw [hsq]
    ring
  apply le_antisymm _ (by rw [Ideal.span_le]; rintro _ rfl; exact hgen)
  intro p hp
  have hred : ∀ q : P2R, ∃ a b : Polynomial ℝ,
      q - (Polynomial.aeval (X 0 : P2R) a + X 1 * Polynomial.aeval (X 0 : P2R) b) ∈ I2 := by
    intro q
    have hg : 4 * (X 0 : P2R) ^ 2 + X 1 ^ 2 ∈ I2 := subset_span rfl
    induction q using MvPolynomial.induction_on with
    | C r => exact ⟨Polynomial.C r, 0, by simp [algebraMap_eq]⟩
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, b₁, h₁⟩
      rcases ih₂ with ⟨a₂, b₂, h₂⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      have heq : (p₁ + p₂) - (Polynomial.aeval (X 0 : P2R) (a₁ + a₂) +
          X 1 * Polynomial.aeval (X 0 : P2R) (b₁ + b₂)) =
          (p₁ - (Polynomial.aeval (X 0 : P2R) a₁ + X 1 * Polynomial.aeval (X 0 : P2R) b₁)) +
          (p₂ - (Polynomial.aeval (X 0 : P2R) a₂ + X 1 * Polynomial.aeval (X 0 : P2R) b₂)) := by
        simp only [map_add]; ring
      rw [heq]; exact I2.add_mem h₁ h₂
    | mul_X p₁ i ih =>
      rcases ih with ⟨a, b, h⟩
      fin_cases i <;> dsimp only
      · refine ⟨a * Polynomial.X, b * Polynomial.X, ?_⟩
        have heq : p₁ * X 0 - (Polynomial.aeval (X 0 : P2R) (a * Polynomial.X) +
            X 1 * Polynomial.aeval (X 0 : P2R) (b * Polynomial.X)) =
            (p₁ - (Polynomial.aeval (X 0 : P2R) a + X 1 * Polynomial.aeval (X 0 : P2R) b)) * X 0 := by
          simp only [map_mul, Polynomial.aeval_X]; ring
        change p₁ * X 0 - _ ∈ I2
        rw [heq]; exact I2.mul_mem_right _ h
      · refine ⟨-(4 * Polynomial.X ^ 2 * b), a, ?_⟩
        have h1 := I2.mul_mem_right (X 1 : P2R) h
        have h2 := I2.mul_mem_right (Polynomial.aeval (X 0 : P2R) b) hg
        have heq : p₁ * X 1 - (Polynomial.aeval (X 0 : P2R) (-(4 * Polynomial.X ^ 2 * b)) +
            X 1 * Polynomial.aeval (X 0 : P2R) a) =
            (p₁ - (Polynomial.aeval (X 0 : P2R) a + X 1 * Polynomial.aeval (X 0 : P2R) b)) * X 1 +
            (4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) * Polynomial.aeval (X 0 : P2R) b := by
          simp only [map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; ring
        change p₁ * X 1 - _ ∈ I2
        rw [heq]; exact I2.add_mem h1 h2
  rcases hred p with ⟨a, b, hmem⟩
  have hψaeval : ∀ r : Polynomial ℝ,
      ψ2 (Polynomial.aeval (X 0 : P2R) r) = r.map Complex.ofRealHom := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, algebraMap_eq, map_mul, map_pow, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [ψ2]
  have hψ0 : ψ2 (Polynomial.aeval (X 0 : P2R) a + X 1 * Polynomial.aeval (X 0 : P2R) b) = 0 := by
    have hdiff : ψ2 (p - (Polynomial.aeval (X 0 : P2R) a +
        X 1 * Polynomial.aeval (X 0 : P2R) b)) = 0 := by
      have hle : I2 ≤ RingHom.ker ψ2 := by dsimp only [I2]; rw [Ideal.span_le]; rintro _ rfl; exact hgen
      exact hle hmem
    rw [map_sub] at hdiff
    rw [RingHom.mem_ker] at hp
    linear_combination -hdiff + hp
  have hψ_eq : ψ2 (Polynomial.aeval (X 0 : P2R) a + X 1 * Polynomial.aeval (X 0 : P2R) b) =
      a.map Complex.ofRealHom +
        Polynomial.C (2 * Complex.I) * (Polynomial.X * b.map Complex.ofRealHom) := by
    rw [map_add, map_mul, hψaeval, hψaeval]
    have hX1 : ψ2 (X 1) = Polynomial.C (2 * Complex.I) * Polynomial.X := by simp [ψ2]
    rw [hX1]; ring
  rw [hψ_eq] at hψ0
  have ha : a = 0 := by
    ext n
    have hc := congrArg (fun r : Polynomial ℂ => (r.coeff n).re) hψ0
    have hXb : ((Polynomial.X * b.map Complex.ofRealHom).coeff n).im = 0 := by
      cases n with
      | zero => simp
      | succ n => simp [Polynomial.coeff_X_mul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero, Complex.zero_re, Complex.add_re, Complex.mul_re,
      Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hXb] at hc
    rw [Polynomial.coeff_zero]
    linarith
  have hXb : Polynomial.X * b = 0 := by
    ext n
    have hc := congrArg (fun r : Polynomial ℂ => (r.coeff n).im) hψ0
    have hXbr : ((Polynomial.X * b.map Complex.ofRealHom).coeff n).re = (Polynomial.X * b).coeff n := by
      cases n with
      | zero => simp
      | succ n => simp [Polynomial.coeff_X_mul]
    have hXbi : ((Polynomial.X * b.map Complex.ofRealHom).coeff n).im = 0 := by
      cases n with
      | zero => simp
      | succ n => simp [Polynomial.coeff_X_mul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero, Complex.zero_im, Complex.add_im, Complex.mul_im,
      Complex.ofRealHom_eq_coe, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hXbr, hXbi] at hc
    rw [Polynomial.coeff_zero]
    linarith
  have hb : b = 0 := (mul_eq_zero.mp hXb).resolve_left Polynomial.X_ne_zero
  rw [ha, hb, map_zero, mul_zero, add_zero, sub_zero] at hmem
  exact hmem

lemma reg_X2_mod_K {q : P3R}
    (hq : (X 2 : P3R) * q ∈ Ideal.span {4 * (X 0 : P3R) ^ 2 + X 2 ^ 2, (X 1 : P3R) ^ 2}) :
    q ∈ Ideal.span {4 * (X 0 : P3R) ^ 2 + X 2 ^ 2, (X 1 : P3R) ^ 2} := by
  set K : Ideal P3R := Ideal.span {4 * (X 0 : P3R) ^ 2 + X 2 ^ 2, (X 1 : P3R) ^ 2}
  have hdecomp : ∀ r : P3R, ∃ r₀ r₁ : P2R,
      r - (embXV r₀ + X 1 * embXV r₁) ∈ Ideal.span {(X 1 : P3R) ^ 2} := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 0, by simp [embXV]⟩
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, b₁, h₁⟩
      rcases ih₂ with ⟨a₂, b₂, h₂⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      have heq : (p₁ + p₂) - (embXV (a₁ + a₂) + X 1 * embXV (b₁ + b₂)) =
          (p₁ - (embXV a₁ + X 1 * embXV b₁)) + (p₂ - (embXV a₂ + X 1 * embXV b₂)) := by
        simp only [map_add]; ring
      rw [heq]; exact Ideal.add_mem _ h₁ h₂
    | mul_X p₁ i ih =>
      rcases ih with ⟨a, b, h⟩
      fin_cases i <;> dsimp only
      · refine ⟨a * X 0, b * X 0, ?_⟩
        have heq : p₁ * X 0 - (embXV (a * X 0) + X 1 * embXV (b * X 0)) =
            (p₁ - (embXV a + X 1 * embXV b)) * X 0 := by simp only [map_mul, embXV_X0]; ring
        change p₁ * X 0 - _ ∈ _
        rw [heq]; exact Ideal.mul_mem_right _ _ h
      · refine ⟨0, a, ?_⟩
        have h1 := Ideal.mul_mem_right (X 1 : P3R) _ h
        have h2 : (X 1 : P3R) ^ 2 * embXV b ∈ Ideal.span {(X 1 : P3R) ^ 2} :=
          Ideal.mul_mem_right _ _ (subset_span rfl)
        have heq : p₁ * X 1 - (embXV 0 + X 1 * embXV a) =
            (p₁ - (embXV a + X 1 * embXV b)) * X 1 + (X 1 : P3R) ^ 2 * embXV b := by
          simp only [map_zero]; ring
        change p₁ * X 1 - _ ∈ _
        rw [heq]; exact Ideal.add_mem _ h1 h2
      · refine ⟨a * X 1, b * X 1, ?_⟩
        have heq : p₁ * X 2 - (embXV (a * X 1) + X 1 * embXV (b * X 1)) =
            (p₁ - (embXV a + X 1 * embXV b)) * X 2 := by simp only [map_mul, embXV_X1]; ring
        change p₁ * X 2 - _ ∈ _
        rw [heq]; exact Ideal.mul_mem_right _ _ h
  have hmemK_coeff : ∀ (r₀ r₁ : P2R), embXV r₀ + X 1 * embXV r₁ ∈ K →
      r₀ ∈ Ideal.span {4 * (X 0 : P2R) ^ 2 + X 1 ^ 2} ∧
      r₁ ∈ Ideal.span {4 * (X 0 : P2R) ^ 2 + X 1 ^ 2} := by
    intro r₀ r₁ hmem
    rcases Ideal.mem_span_pair.mp hmem with ⟨u, v, huv⟩
    let proj0 : P3R →+* P2R := MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin 3 => match i with | 0 => X 0 | 1 => 0 | 2 => X 1)
    have hproj0_emb : ∀ s : P2R, proj0 (embXV s) = s := by
      intro s
      induction s using MvPolynomial.induction_on with
      | C c => simp [proj0, embXV]
      | add a b iha ihb => simp [map_add, iha, ihb]
      | mul_X a i iha =>
        rw [map_mul, map_mul, iha]
        congr 1
        fin_cases i <;> simp [proj0, embXV]
    have h0 := congrArg proj0 huv
    simp only [map_add, map_mul, map_pow, map_ofNat, hproj0_emb] at h0
    have hp0 : proj0 (X 0) = X 0 := by simp [proj0]
    have hp1 : proj0 (X 1) = 0 := by simp [proj0]
    have hp2 : proj0 (X 2) = X 1 := by simp [proj0]
    rw [hp0, hp1, hp2] at h0
    have hr0 : r₀ ∈ Ideal.span {4 * (X 0 : P2R) ^ 2 + X 1 ^ 2} := by
      refine Ideal.mem_span_singleton.mpr ⟨proj0 u, ?_⟩
      linear_combination -h0
    rcases hdecomp u with ⟨u₀, u₁, hu⟩
    rcases Ideal.mem_span_singleton.mp hu with ⟨u₂, hu₂⟩
    have hr1_eq : r₁ = u₁ * (4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) := by
      ext m
      let m3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, 1, m 1]
      have hcoeff := congrArg (MvPolynomial.coeff m3) huv
      have hcoeff_emb : ∀ (s : P2R) (k : ℕ),
          MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![m 0, k, m 1]) (embXV s) =
            if k = 0 then MvPolynomial.coeff m s else 0 := by
        intro s k
        conv_lhs => rw [s.as_sum, map_sum, coeff_sum]
        have hmon_emb : ∀ n : Fin 2 →₀ ℕ,
            embXV (monomial n (coeff n s)) =
              monomial (Finsupp.equivFunOnFinite.symm ![n 0, 0, n 1]) (coeff n s) := by
          intro n
          rw [embXV, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial]
          refine congrArg (fun t => monomial t (coeff n s)) ?_
          have hn : n = Finsupp.single 0 (n 0) + Finsupp.single 1 (n 1) := by
            ext i; fin_cases i <;> simp
          conv_lhs => rw [hn]
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
          ext j; fin_cases j <;> simp
        simp_rw [hmon_emb, coeff_monomial]
        split_ifs with hk
        · subst hk
          by_cases hm : m ∈ s.support
          · rw [Finset.sum_eq_single m]
            · simp
            · intro n _ hnm
              rw [if_neg]
              intro heq
              apply hnm; ext i; fin_cases i
              · have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simpa using this
              · have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq; simpa using this
            · intro hnot; exact absurd hm hnot
          · have h0 : MvPolynomial.coeff m s = 0 := Finsupp.notMem_support_iff.mp hm
            rw [h0]
            apply Finset.sum_eq_zero
            intro n _
            rw [if_neg]
            intro heq
            apply hm
            have : n = m := by
              ext i; fin_cases i
              · have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simpa using this
              · have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq; simpa using this
            rwa [← this]
        · apply Finset.sum_eq_zero
          intro n _
          rw [if_neg]
          intro heq
          have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
          simp at this
          exact hk this.symm
      have hcoeff_emb1 : ∀ s : P2R, MvPolynomial.coeff m3 (embXV s) = 0 := by
        intro s
        simpa [m3] using hcoeff_emb s 1
      have hX1_emb : ∀ s : P2R, MvPolynomial.coeff m3 (X 1 * embXV s) = MvPolynomial.coeff m s := by
        intro s
        have hm3 : m3 = Finsupp.equivFunOnFinite.symm ![m 0, 0, m 1] + Finsupp.single 1 1 := by
          ext j; fin_cases j <;> simp [m3]
        rw [hm3, mul_comm, coeff_mul_X, hcoeff_emb s 0, if_pos rfl]
      have hX1sq : ∀ t : P3R, MvPolynomial.coeff m3 ((X 1 : P3R) ^ 2 * t) = 0 := by
        intro t
        rw [sq, mul_assoc, mul_comm (X 1 : P3R), coeff_mul_X']
        have h1 : (1 : Fin 3) ∈ m3.support := by
          rw [Finsupp.mem_support_iff]; simp [m3]
        rw [if_pos h1, mul_comm, coeff_mul_X']
        have h2 : (1 : Fin 3) ∉ (m3 - Finsupp.single 1 1).support := by
          rw [Finsupp.mem_support_iff]; simp [m3]
        rw [if_neg h2]
      have hu_eq : u = embXV u₀ + X 1 * embXV u₁ + (X 1 : P3R) ^ 2 * u₂ := by
        linear_combination hu₂
      have hg_emb : 4 * (X 0 : P3R) ^ 2 + X 2 ^ 2 =
          embXV (4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) := by
        simp only [map_add, map_mul, map_pow, map_ofNat, embXV_X0, embXV_X1]
      rw [hu_eq, hg_emb] at hcoeff
      have hLHS : (embXV u₀ + X 1 * embXV u₁ + (X 1 : P3R) ^ 2 * u₂) *
          embXV (4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) + v * (X 1 : P3R) ^ 2 =
          embXV (u₀ * (4 * (X 0 : P2R) ^ 2 + X 1 ^ 2)) +
          X 1 * embXV (u₁ * (4 * (X 0 : P2R) ^ 2 + X 1 ^ 2)) +
          (X 1 : P3R) ^ 2 * (u₂ * embXV (4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) + v) := by
        simp only [map_mul]; ring
      rw [hLHS] at hcoeff
      simp only [coeff_add, hcoeff_emb1, zero_add, hX1_emb, hX1sq, add_zero] at hcoeff
      exact hcoeff.symm
    refine ⟨hr0, Ideal.mem_span_singleton.mpr ⟨u₁, ?_⟩⟩
    rw [hr1_eq]; ring
  rcases hdecomp q with ⟨q₀, q₁, hq_dec⟩
  have hX1sq_K : Ideal.span {(X 1 : P3R) ^ 2} ≤ K := Ideal.span_mono (by simp)
  have hXq_K : embXV (X 1 * q₀) + X 1 * embXV (X 1 * q₁) ∈ K := by
    have hdiff : X 2 * q - (embXV (X 1 * q₀) + X 1 * embXV (X 1 * q₁)) =
        X 2 * (q - (embXV q₀ + X 1 * embXV q₁)) := by
      simp only [map_mul, embXV_X1]; ring
    have hmem_diff : X 2 * q - (embXV (X 1 * q₀) + X 1 * embXV (X 1 * q₁)) ∈ K := by
      rw [hdiff]
      exact K.mul_mem_left _ (hX1sq_K hq_dec)
    have heq : embXV (X 1 * q₀) + X 1 * embXV (X 1 * q₁) =
        X 2 * q - (X 2 * q - (embXV (X 1 * q₀) + X 1 * embXV (X 1 * q₁))) := by ring
    rw [heq]
    exact K.sub_mem hq hmem_diff
  rcases hmemK_coeff (X 1 * q₀) (X 1 * q₁) hXq_K with ⟨hq0', hq1'⟩
  have hX1_not_ker : (X 1 : P2R) ∉ RingHom.ker ψ2 := by
    rw [RingHom.mem_ker]
    intro h0
    have hc := congrArg (Polynomial.eval 1) h0
    simp [ψ2] at hc
  have hprime := RingHom.ker_isPrime ψ2
  rw [← ker_ψ2] at hq0' hq1'
  have hq0 : q₀ ∈ Ideal.span {4 * (X 0 : P2R) ^ 2 + X 1 ^ 2} :=
    ker_ψ2 ▸ (hprime.mem_or_mem hq0').resolve_left hX1_not_ker
  have hq1 : q₁ ∈ Ideal.span {4 * (X 0 : P2R) ^ 2 + X 1 ^ 2} :=
    ker_ψ2 ▸ (hprime.mem_or_mem hq1').resolve_left hX1_not_ker
  rcases Ideal.mem_span_singleton.mp hq0 with ⟨c₀, rfl⟩
  rcases Ideal.mem_span_singleton.mp hq1 with ⟨c₁, rfl⟩
  have hgenK : 4 * (X 0 : P3R) ^ 2 + X 2 ^ 2 ∈ K := subset_span (by simp)
  have hmem_emb : embXV ((4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) * c₀) +
      X 1 * embXV ((4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) * c₁) ∈ K := by
    simp only [map_mul, map_add, map_pow, map_ofNat, embXV_X0, embXV_X1]
    exact K.add_mem (K.mul_mem_right _ hgenK) (K.mul_mem_left _ (K.mul_mem_right _ hgenK))
  have heq : q = (q - (embXV ((4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) * c₀) +
      X 1 * embXV ((4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) * c₁))) +
      (embXV ((4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) * c₀) +
      X 1 * embXV ((4 * (X 0 : P2R) ^ 2 + X 1 ^ 2) * c₁)) := by ring
  rw [heq]
  exact K.add_mem (hX1sq_K hq_dec) hmem_emb

lemma reg_yz_mod_f1_f2_xw {g : P4}
    (hg : (vy - vz) * g ∈ Ideal.span {f₁, f₂, vx - vw}) :
    g ∈ Ideal.span {f₁, f₂, vx - vw} := by
  have h2 : (C (2⁻¹ : ℝ) : P3R) * 2 = 1 := C_half_mul_two
  rw [mem_span_f1_f2_xw_iff] at hg ⊢
  have hαyz : α (vy - vz) = (X 2 : P3R) := by
    simp [α, vy, vz]; linear_combination X 2 * h2
  rw [map_mul, hαyz] at hg
  exact reg_X2_mod_K hg

lemma mem_smul_top_iff_exists {S : Type*} [CommRing S] (a x : S) :
    x ∈ a • (⊤ : Submodule S S) ↔ ∃ z : S, a * z = x := by
  simp [Submodule.mem_smul_pointwise_iff_exists]

lemma isSMulRegular_bR : IsSMulRegular (QuotSMulTop aR R) bR := by
  intro u v huv
  induction u using Submodule.Quotient.induction_on with | _ x
  induction v using Submodule.Quotient.induction_on with | _ y
  have hsub : bR * (x - y) ∈ aR • (⊤ : Submodule R R) := by
    change Submodule.Quotient.mk (bR • x) = Submodule.Quotient.mk (bR • y) at huv
    have h0 : Submodule.Quotient.mk (p := aR • (⊤ : Submodule R R)) (bR * (x - y)) = 0 := by
      have : bR * (x - y) = bR • x - bR • y := by simp [smul_eq_mul, mul_sub]
      rw [this, Submodule.Quotient.mk_sub, huv, sub_self]
    exact Submodule.Quotient.mk_eq_zero _ |>.mp h0
  rw [Submodule.Quotient.eq]
  rcases (mem_smul_top_iff_exists aR _).mp hsub with ⟨z, hz⟩
  rcases IsLocalization.mk'_surjective m₀.primeCompl (x - y) with ⟨⟨u₀, su⟩, hxy⟩
  rcases IsLocalization.mk'_surjective m₀.primeCompl z with ⟨⟨z₀, sz⟩, hz'⟩
  rw [← hxy, ← hz'] at hz
  change algebraMap A₀ R (mkA (vx - vw)) * IsLocalization.mk' R z₀ sz =
    algebraMap A₀ R (mkA (vy - vz)) * IsLocalization.mk' R u₀ su at hz
  rw [← IsLocalization.mk'_one (M := m₀.primeCompl) R (mkA (vx - vw)),
    ← IsLocalization.mk'_one (M := m₀.primeCompl) R (mkA (vy - vz)),
    ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul, one_mul, one_mul,
    IsLocalization.mk'_eq_iff_eq] at hz
  rcases IsLocalization.exists_of_eq (M := m₀.primeCompl) hz with ⟨t, ht⟩
  rcases Ideal.Quotient.mk_surjective t.1 with ⟨pt, hpt⟩
  rcases Ideal.Quotient.mk_surjective su.1 with ⟨psu, hpsu⟩
  rcases Ideal.Quotient.mk_surjective sz.1 with ⟨psz, hpsz⟩
  rcases Ideal.Quotient.mk_surjective u₀ with ⟨pu, hpu⟩
  rcases Ideal.Quotient.mk_surjective z₀ with ⟨pz, hpz⟩
  have hmemP : (vy - vz) * (pt * psz * pu) ∈ Ideal.span {f₁, f₂, vx - vw} := by
    have heqA : mkA ((vy - vz) * (pt * psz * pu) - (vx - vw) * (pt * psu * pz)) = 0 := by
      simp only [map_sub, map_mul, hpt, hpsu, hpsz, hpu, hpz] at ht ⊢
      linear_combination -ht
    have hI0 : (vy - vz) * (pt * psz * pu) - (vx - vw) * (pt * psu * pz) ∈ I₀ :=
      Ideal.Quotient.eq_zero_iff_mem.mp heqA
    have hI0_le : I₀ ≤ Ideal.span {f₁, f₂, vx - vw} := by
      rw [I₀]; exact Ideal.span_mono fun g hg => by rcases hg with rfl | rfl <;> simp
    have hxw_mem : (vx - vw) * (pt * psu * pz) ∈ Ideal.span {f₁, f₂, vx - vw} :=
      Ideal.mul_mem_right _ _ (subset_span (by simp))
    have heq : (vy - vz) * (pt * psz * pu) =
        ((vy - vz) * (pt * psz * pu) - (vx - vw) * (pt * psu * pz)) +
        (vx - vw) * (pt * psu * pz) := by ring
    rw [heq]
    exact Ideal.add_mem _ (hI0_le hI0) hxw_mem
  have hpu_mem := reg_yz_mod_f1_f2_xw hmemP
  have hpu_A : mkA (pt * psz * pu) ∈ Ideal.span {mkA (vx - vw)} := by
    have hmap : (Ideal.span {f₁, f₂, vx - vw}).map mkA ≤ Ideal.span {mkA (vx - vw)} := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, rfl | rfl | rfl, rfl⟩
      · have : mkA f₁ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
        simp [this]
      · have : mkA f₂ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
        simp [this]
      · exact subset_span rfl
    exact hmap (Ideal.mem_map_of_mem mkA hpu_mem)
  rcases Ideal.mem_span_singleton.mp hpu_A with ⟨rA, hrA⟩
  have hrA' : t.1 * sz.1 * u₀ = mkA (vx - vw) * rA := by
    rw [← hpt, ← hpsz, ← hpu, ← map_mul, ← map_mul]
    exact hrA
  rw [mem_smul_top_iff_exists]
  refine ⟨IsLocalization.mk' R rA (t * sz * su), ?_⟩
  rw [← hxy]
  change algebraMap A₀ R (mkA (vx - vw)) * IsLocalization.mk' R rA (t * sz * su) =
    IsLocalization.mk' R u₀ su
  rw [← IsLocalization.mk'_one (M := m₀.primeCompl) R, ← IsLocalization.mk'_mul, one_mul,
    IsLocalization.mk'_eq_iff_eq]
  simp only [Submonoid.coe_mul]
  rw [← hrA']
  ring_nf

lemma isRegular_aR_bR : RingTheory.Sequence.IsRegular R [aR, bR] := by
  rw [RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff,
    RingTheory.Sequence.isRegular_iff]
  refine ⟨isSMulRegular_aR, isSMulRegular_bR, ⟨fun _ h => by simp at h⟩, ?_⟩
  have hle : Ideal.ofList [aR, bR] ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, Ideal.span_le]
    intro r hr
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (mem_maximalIdeal_toR_iff _).mpr (by simp [ev₀, vx, vw])
    · exact (mem_maximalIdeal_toR_iff _).mpr (by simp [ev₀, vy, vz])
  have hne : (⊤ : Ideal R) ≠ Ideal.ofList [aR, bR] := by
    intro htop
    have : (⊤ : Ideal R) ≤ IsLocalRing.maximalIdeal R := htop.le.trans hle
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique this)
  have hne_smul : (⊤ : Submodule R R) ≠ Ideal.ofList [aR, bR] • ⊤ := by
    simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hne
  have h1 := (Submodule.top_eq_ofList_cons_smul_iff (M := R) aR [bR]).not.mp hne_smul
  exact (Submodule.top_eq_ofList_cons_smul_iff (M := QuotSMulTop aR R) bR []).not.mp h1

lemma sq_mem_span_ab (i : Fin 4) : (X i : P4) ^ 2 ∈ Ideal.span {f₁, f₂, vx - vw, vy - vz} := by
  set M : Ideal P4 := Ideal.span {f₁, f₂, vx - vw, vy - vz}
  have hf1 : f₁ ∈ M := subset_span (by simp)
  have hf2 : f₂ ∈ M := subset_span (by simp)
  have hxw : vx - vw ∈ M := subset_span (by simp)
  have hyz : vy - vz ∈ M := subset_span (by simp)
  have h4 : (C (4⁻¹ : ℝ) : P4) * 4 = 1 := C_quarter_mul_four
  have hx2 : vx ^ 2 ∈ M := by
    have heq : vx ^ 2 = C (4⁻¹ : ℝ) * (2 * f₁ + f₂ + (vx - vw) * (3 * vx + vw) -
        (vy - vz) ^ 2) := by
      simp only [f₁, f₂, vx, vy, vz, vw]
      linear_combination -X 0 ^ 2 * h4
    rw [heq]
    exact M.mul_mem_left _ (M.sub_mem (M.add_mem (M.add_mem (M.mul_mem_left _ hf1) hf2)
      (M.mul_mem_right _ hxw)) (by rw [sq]; exact M.mul_mem_right _ hyz))
  have hy2 : vy ^ 2 ∈ M := by
    have heq : vy ^ 2 = C (4⁻¹ : ℝ) * (f₂ - 2 * f₁ - (vx - vw) ^ 2 +
        (vy - vz) * (3 * vy + vz)) := by
      simp only [f₁, f₂, vx, vy, vz, vw]
      linear_combination -X 1 ^ 2 * h4
    rw [heq]
    exact M.mul_mem_left _ (M.add_mem (M.sub_mem (M.sub_mem hf2 (M.mul_mem_left _ hf1))
      (by rw [sq]; exact M.mul_mem_right _ hxw)) (M.mul_mem_right _ hyz))
  fin_cases i <;> dsimp only
  · exact hx2
  · exact hy2
  · have heq : vz ^ 2 = vy ^ 2 - (vy - vz) * (vy + vz) := by ring
    exact heq ▸ M.sub_mem hy2 (M.mul_mem_right _ hyz)
  · have heq : vw ^ 2 = vx ^ 2 - (vx - vw) * (vx + vw) := by ring
    exact heq ▸ M.sub_mem hx2 (M.mul_mem_right _ hxw)

lemma ringKrullDim_quot_aR_bR : ringKrullDim (R ⧸ Ideal.ofList [aR, bR]) = 0 := by
  have hle_max : Ideal.ofList [aR, bR] ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, Ideal.span_le]
    intro r hr
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (mem_maximalIdeal_toR_iff _).mpr (by simp [ev₀, vx, vw])
    · exact (mem_maximalIdeal_toR_iff _).mpr (by simp [ev₀, vy, vz])
  have hmax_le_rad : IsLocalRing.maximalIdeal R ≤ (Ideal.ofList [aR, bR]).radical := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m₀ R, Ideal.map_le_iff_le_comap]
    intro a ha
    rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
    have hp : p ∈ RingHom.ker ev₀ := by
      rw [← comap_m₀]; exact ha
    rw [ker_ev₀_eq_span] at hp
    have hrad : Ideal.span {vx, vy, vz, vw} ≤ (Ideal.ofList [aR, bR]).radical.comap toR := by
      rw [Ideal.span_le]
      intro g hg
      have hsq : g ^ 2 ∈ Ideal.span {f₁, f₂, vx - vw, vy - vz} := by
        rcases hg with rfl | rfl | rfl | rfl
        · exact sq_mem_span_ab 0
        · exact sq_mem_span_ab 1
        · exact sq_mem_span_ab 2
        · exact sq_mem_span_ab 3
      change toR g ∈ (Ideal.ofList [aR, bR]).radical
      refine ⟨2, ?_⟩
      rw [← map_pow]
      have hmap : (Ideal.span {f₁, f₂, vx - vw, vy - vz}).map toR ≤ Ideal.ofList [aR, bR] := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨q, rfl | rfl | rfl | rfl, rfl⟩
        · have hf1 : mkA f₁ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
          simp [toR, hf1]
        · have hf2 : mkA f₂ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
          simp [toR, hf2]
        · exact subset_span (by simp [aR])
        · exact subset_span (by simp [bR])
      exact hmap (Ideal.mem_map_of_mem toR hsq)
    exact hrad hp
  have hsub : Subsingleton (PrimeSpectrum (R ⧸ Ideal.ofList [aR, bR])) := by
    constructor
    intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    ext1
    have heq_comap : ∀ (q : Ideal (R ⧸ Ideal.ofList [aR, bR])), q.IsPrime →
        q.comap (Ideal.Quotient.mk _) = IsLocalRing.maximalIdeal R := by
      intro q hq
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (Ideal.comap_isPrime _ q).ne_top
      · exact hmax_le_rad.trans
          ((Ideal.comap_isPrime _ q).radical_le_iff.mpr
            (Ideal.mk_ker.symm.le.trans (Ideal.ker_le_comap _)))
    have h1 := heq_comap q₁ hq₁
    have h2 := heq_comap q₂ hq₂
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective (h1.trans h2.symm)
  have hne : Nontrivial (R ⧸ Ideal.ofList [aR, bR]) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro htop
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (htop.symm.le.trans hle_max))
  have _ : Nonempty (PrimeSpectrum (R ⧸ Ideal.ofList [aR, bR])) := inferInstance
  exact Order.krullDim_eq_zero

lemma ringKrullDim_R : ringKrullDim R = 2 := by
  have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [aR, bR] isRegular_aR_bR
  rw [ringKrullDim_quot_aR_bR] at h
  simpa using h.symm

lemma R_isCohenMacaulay : OMA.S_mo_312203.IsCohenMacaulayLocalRing R :=
  ⟨inferInstance, inferInstance, [aR, bR], isRegular_aR_bR, by simp [ringKrullDim_R]⟩

/-! ### Section 4: Minimal primes of R and Krull dimension of R ⧸ p₁ -/

noncomputable def J₁A : Ideal A₀ := J₁.map mkA
noncomputable def J₂A : Ideal A₀ := J₂.map mkA
noncomputable def p₁ : Ideal R := J₁A.map (algebraMap A₀ R)
noncomputable def p₂ : Ideal R := J₂A.map (algebraMap A₀ R)

lemma comap_J₁A : J₁A.comap mkA = J₁ := by
  rw [J₁A, Ideal.comap_map_of_surjective mkA Ideal.Quotient.mk_surjective]
  change J₁ ⊔ RingHom.ker mkA = J₁
  rw [mkA_ker, sup_eq_left.mpr I₀_le_J₁]

lemma comap_J₂A : J₂A.comap mkA = J₂ := by
  rw [J₂A, Ideal.comap_map_of_surjective mkA Ideal.Quotient.mk_surjective]
  change J₂ ⊔ RingHom.ker mkA = J₂
  rw [mkA_ker, sup_eq_left.mpr I₀_le_J₂]

instance J₁A_isPrime : J₁A.IsPrime := by
  rw [J₁A]
  exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact I₀_le_J₁)

instance J₂A_isPrime : J₂A.IsPrime := by
  rw [J₂A]
  exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact I₀_le_J₂)

lemma J₁A_le_m₀ : J₁A ≤ m₀ := by
  rw [J₁A, Ideal.map_le_iff_le_comap, comap_m₀]
  exact J₁_le_ker_ev₀

lemma J₂A_le_m₀ : J₂A ≤ m₀ := by
  rw [J₂A, Ideal.map_le_iff_le_comap, comap_m₀]
  exact J₂_le_ker_ev₀

lemma J₁A_inf_J₂A : J₁A ⊓ J₂A = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ⟨h1, h2⟩
  rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
  have hp1 : p ∈ J₁ := by rw [← comap_J₁A]; exact h1
  have hp2 : p ∈ J₂ := by rw [← comap_J₂A]; exact h2
  have hp0 : p ∈ I₀ := J₁_inf_J₂ ▸ ⟨hp1, hp2⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp0

instance p₁_isPrime : p₁.IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint m₀.primeCompl R J₁A J₁A_isPrime
    (Set.disjoint_left.mpr fun _ hm hx => hm (J₁A_le_m₀ hx))

instance p₂_isPrime : p₂.IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint m₀.primeCompl R J₂A J₂A_isPrime
    (Set.disjoint_left.mpr fun _ hm hx => hm (J₂A_le_m₀ hx))

lemma comap_p₁ : p₁.comap (algebraMap A₀ R) = J₁A :=
  IsLocalization.under_map_of_isPrime_disjoint m₀.primeCompl R J₁A_isPrime
    (Set.disjoint_left.mpr fun _ hm hx => hm (J₁A_le_m₀ hx))

lemma comap_p₂ : p₂.comap (algebraMap A₀ R) = J₂A :=
  IsLocalization.under_map_of_isPrime_disjoint m₀.primeCompl R J₂A_isPrime
    (Set.disjoint_left.mpr fun _ hm hx => hm (J₂A_le_m₀ hx))

lemma p₁_inf_p₂ : p₁ ⊓ p₂ = ⊥ := by
  rw [p₁, p₂, ← IsLocalization.map_inf m₀.primeCompl R, J₁A_inf_J₂A, Ideal.map_bot]

lemma x2_add_y2_notMem_J₁ : vx ^ 2 + vy ^ 2 ∉ J₁ := by
  rw [J₁_eq_ker_φ, RingHom.mem_ker]
  intro h
  have hc := congrArg (MvPolynomial.eval ![1, (0 : ℂ)]) h
  simp [φ, vx, vy] at hc

lemma x2_add_y2_mem_p₂ : toR (vx ^ 2 + vy ^ 2) ∈ p₂ :=
  Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (subset_span (by simp)))

lemma x2_add_y2_notMem_p₁ : toR (vx ^ 2 + vy ^ 2) ∉ p₁ := by
  intro h
  have h1 : mkA (vx ^ 2 + vy ^ 2) ∈ J₁A := by rw [← comap_p₁]; exact h
  have h2 : vx ^ 2 + vy ^ 2 ∈ J₁ := by rw [← comap_J₁A]; exact h1
  exact x2_add_y2_notMem_J₁ h2

lemma not_p₂_le_p₁ : ¬ (p₂ ≤ p₁) := fun h => x2_add_y2_notMem_p₁ (h x2_add_y2_mem_p₂)

lemma not_p₁_le_p₂ : ¬ (p₁ ≤ p₂) := by
  intro h
  have hmem : toR (vx ^ 2 + vz ^ 2) ∈ p₁ :=
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (subset_span (by simp)))
  have hmem2 := h hmem
  have h1 : mkA (vx ^ 2 + vz ^ 2) ∈ J₂A := by rw [← comap_p₂]; exact hmem2
  have h2 : vx ^ 2 + vz ^ 2 ∈ J₂ := by rw [← comap_J₂A]; exact h1
  have h3 : τ (vx ^ 2 + vz ^ 2) ∈ J₂.map (τ : P4 →+* P4) := Ideal.mem_map_of_mem _ h2
  rw [map_τ_J₂] at h3
  simp only [map_add, map_pow, τ_vx, τ_vz] at h3
  exact x2_add_y2_notMem_J₁ h3

lemma mem_minimalPrimes_R_iff {q : Ideal R} :
    q ∈ minimalPrimes R ↔ q = p₁ ∨ q = p₂ := by
  constructor
  · intro hq
    have hprime : q.IsPrime := hq.1.1
    have hle : p₁ ⊓ p₂ ≤ q := by rw [p₁_inf_p₂]; exact bot_le
    rcases (hprime.inf_le.mp hle) with h1 | h2
    · left; exact le_antisymm (hq.2 ⟨p₁_isPrime, bot_le⟩ h1) h1
    · right; exact le_antisymm (hq.2 ⟨p₂_isPrime, bot_le⟩ h2) h2
  · rintro (rfl | rfl)
    · refine ⟨⟨p₁_isPrime, bot_le⟩, fun q ⟨hq, _⟩ hle => ?_⟩
      rcases hq.inf_le.mp (p₁_inf_p₂ ▸ bot_le) with h1 | h2
      · exact h1
      · exfalso; exact not_p₂_le_p₁ (h2.trans hle)
    · refine ⟨⟨p₂_isPrime, bot_le⟩, fun q ⟨hq, _⟩ hle => ?_⟩
      rcases hq.inf_le.mp (p₁_inf_p₂ ▸ bot_le) with h1 | h2
      · exfalso; exact not_p₁_le_p₂ (h1.trans hle)
      · exact h2

-- Ring automorphism τR of R swapping p₁ and p₂
noncomputable def τA : A₀ ≃+* A₀ :=
  Ideal.quotientEquiv I₀ I₀ τ map_τ_I₀.symm

lemma map_τA_m₀ : m₀.map (τA : A₀ →+* A₀) = m₀ := by
  ext a
  rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
  constructor
  · intro h
    rcases (Ideal.mem_map_iff_of_surjective _ τA.surjective).mp h with ⟨b, hb, hba⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨q, rfl⟩
    have hq : ev₀ q = 0 := by simpa [m₀] using hb
    have hτq : τA (mkA q) = mkA (τ q) := rfl
    rw [hτq] at hba
    have hdiff : τ q - p ∈ I₀ := Ideal.Quotient.eq.mp hba
    have hev : ev₀ (τ q - p) = 0 := I₀_le_ker_ev₀ hdiff
    rw [map_sub, ev₀_τ, hq, zero_sub, neg_eq_zero] at hev
    simpa [m₀] using hev
  · intro h
    have hp : ev₀ p = 0 := by simpa [m₀] using h
    have hτp : mkA (τ p) ∈ m₀ := by
      simpa [m₀, ev₀_τ] using hp
    have heq : τA (mkA (τ p)) = mkA p := by
      change mkA (τ (τ p)) = mkA p
      have : τ (τ p) = p := by
        calc τ (τ p) = τ (τ.symm p) := by rw [τ_symm_eq]
          _ = p := τ.apply_symm_apply p
      rw [this]
    rw [← heq]
    exact Ideal.mem_map_of_mem _ hτp

lemma map_τA_primeCompl : m₀.primeCompl.map τA.toMonoidHom = m₀.primeCompl := by
  ext a
  simp only [Submonoid.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    intro hmem
    apply hb
    have hτsymm : τA.symm = τA := by
      ext a
      rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
      change (Ideal.quotientEquiv I₀ I₀ τ map_τ_I₀.symm).symm (mkA p) = mkA (τ p)
      simp [Ideal.quotientEquiv, τ_symm_eq]
    have h1 : τA (τA b) ∈ m₀.map (τA : A₀ →+* A₀) := Ideal.mem_map_of_mem _ hmem
    rw [map_τA_m₀] at h1
    have h2 : τA (τA b) = b := by
      calc τA (τA b) = τA.symm (τA b) := by rw [hτsymm]
        _ = b := τA.symm_apply_apply b
    rwa [h2] at h1
  · intro ha
    refine ⟨τA.symm a, ?_, τA.apply_symm_apply a⟩
    intro hmem
    apply ha
    have h1 : τA (τA.symm a) ∈ m₀.map (τA : A₀ →+* A₀) := Ideal.mem_map_of_mem _ hmem
    rw [map_τA_m₀, RingEquiv.apply_symm_apply] at h1
    exact h1

noncomputable def τR : R ≃+* R :=
  IsLocalization.ringEquivOfRingEquiv R R τA map_τA_primeCompl

lemma map_τR_p₂ : p₂.map (τR : R →+* R) = p₁ := by
  have hτA_J₂ : J₂A.map (τA : A₀ →+* A₀) = J₁A := by
    rw [J₂A, J₁A, Ideal.map_map]
    have hcomp : (τA : A₀ →+* A₀).comp mkA = mkA.comp (τ : P4 →+* P4) := by
      apply RingHom.ext; intro p; rfl
    rw [hcomp, ← Ideal.map_map, map_τ_J₂]
  rw [p₂, p₁, Ideal.map_map]
  have hcomp : (τR : R →+* R).comp (algebraMap A₀ R) =
      (algebraMap A₀ R).comp (τA : A₀ →+* A₀) := by
    apply RingHom.ext; intro a
    exact IsLocalization.ringEquivOfRingEquiv_eq map_τA_primeCompl a
  rw [hcomp, ← Ideal.map_map, hτA_J₂]

-- Krull dimension of R ⧸ p₁ is 2
noncomputable def φ₁ : P4 →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun i : Fin 4 => match i with
      | 0 => 0
      | 1 => Polynomial.C (-Complex.I) * Polynomial.X
      | 2 => 0
      | 3 => Polynomial.X)

lemma ringKrullDim_quot_p₁ : ringKrullDim (R ⧸ p₁) = 2 := by
  apply le_antisymm
  · rw [← ringKrullDim_R]
    exact ringKrullDim_quotient_le (I := p₁)
  · let Q₁ : Ideal P4 := RingHom.ker φ₁
    have hQ₁_prime : Q₁.IsPrime := RingHom.ker_isPrime φ₁
    have hJ₁_le_Q₁ : J₁ ≤ Q₁ := by
      rw [J₁, Ideal.span_le]
      rintro _ (rfl | rfl | rfl | rfl)
      · simp [Q₁, φ₁, f₁, vx, vy, vz, vw]
      · simp [Q₁, φ₁, vx, vz]
      · simp [Q₁, φ₁, vx, vy, vz, vw]
      · simp [Q₁, φ₁, vy, vw]; ring_nf; simp [← map_pow, Complex.I_sq]
    have hQ₁_le_ker : Q₁ ≤ RingHom.ker ev₀ := by
      intro p hp
      have h0 : (φ₁ p).eval 0 = 0 := by rw [RingHom.mem_ker.mp hp]; simp
      have heval : ∀ r : P4, (φ₁ r).eval 0 = Complex.ofReal (ev₀ r) := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp [φ₁, ev₀]
        | add a b iha ihb => simp [map_add, iha, ihb]
        | mul_X a i _ => fin_cases i <;> simp [φ₁, ev₀]
      rw [heval] at h0
      exact Complex.ofReal_eq_zero.mp h0
    let Q₁A : Ideal A₀ := Q₁.map mkA
    have hQ₁A_comap : Q₁A.comap mkA = Q₁ := by
      dsimp only [Q₁A]
      rw [Ideal.comap_map_of_surjective mkA Ideal.Quotient.mk_surjective]
      change Q₁ ⊔ RingHom.ker mkA = Q₁
      rw [mkA_ker, sup_eq_left.mpr (I₀_le_J₁.trans hJ₁_le_Q₁)]
    have hQ₁A_prime : Q₁A.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact I₀_le_J₁.trans hJ₁_le_Q₁)
    have hQ₁A_le_m₀ : Q₁A ≤ m₀ := by
      dsimp only [Q₁A]
      rw [Ideal.map_le_iff_le_comap, comap_m₀]; exact hQ₁_le_ker
    let q₁ : Ideal R := Q₁A.map (algebraMap A₀ R)
    have hq₁_prime : q₁.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint m₀.primeCompl R Q₁A hQ₁A_prime
        (Set.disjoint_left.mpr fun _ hm hx => hm (hQ₁A_le_m₀ hx))
    have hq₁_comap : q₁.comap (algebraMap A₀ R) = Q₁A :=
      IsLocalization.under_map_of_isPrime_disjoint m₀.primeCompl R hQ₁A_prime
        (Set.disjoint_left.mpr fun _ hm hx => hm (hQ₁A_le_m₀ hx))
    have hp₁_lt_q₁ : p₁ < q₁ := by
      refine lt_of_le_of_ne (Ideal.map_mono (Ideal.map_mono hJ₁_le_Q₁)) ?_
      intro heq
      have hz_q₁ : toR vz ∈ q₁ :=
        Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (by simp [Q₁, φ₁, vz]))
      rw [← heq] at hz_q₁
      have hz_J₁ : vz ∈ J₁ := by
        rw [← comap_J₁A, ← comap_p₁]; exact hz_q₁
      rw [J₁_eq_ker_φ, RingHom.mem_ker] at hz_J₁
      have hc := congrArg (MvPolynomial.eval ![1, (0 : ℂ)]) hz_J₁
      simp [φ, vz] at hc
    have hq₁_lt_max : q₁ < IsLocalRing.maximalIdeal R := by
      refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq₁_prime.ne_top) ?_
      intro heq
      have hw_max : toR vw ∈ IsLocalRing.maximalIdeal R :=
        (mem_maximalIdeal_toR_iff vw).mpr (by simp [ev₀, vw])
      rw [← heq] at hw_max
      have hw_Q₁ : vw ∈ Q₁ := by
        rw [← hQ₁A_comap, ← hq₁_comap]; exact hw_max
      have h0 := congrArg (Polynomial.eval 1) (RingHom.mem_ker.mp hw_Q₁)
      simp [φ₁, vw] at h0
    let mkp : R →+* R ⧸ p₁ := Ideal.Quotient.mk p₁
    let c0 : PrimeSpectrum (R ⧸ p₁) := ⟨p₁.map mkp, Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker])⟩
    let c1 : PrimeSpectrum (R ⧸ p₁) := ⟨q₁.map mkp, Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hp₁_lt_q₁.le)⟩
    let c2 : PrimeSpectrum (R ⧸ p₁) := ⟨(IsLocalRing.maximalIdeal R).map mkp,
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hp₁_lt_q₁.le.trans hq₁_lt_max.le)⟩
    have hc01 : c0 < c1 := by
      change p₁.map mkp < q₁.map mkp
      refine lt_of_le_of_ne (Ideal.map_mono hp₁_lt_q₁.le) ?_
      intro h
      have hcom := congrArg (Ideal.comap mkp) h
      rw [Ideal.comap_map_of_surjective mkp Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective mkp Ideal.Quotient.mk_surjective] at hcom
      change p₁ ⊔ RingHom.ker mkp = q₁ ⊔ RingHom.ker mkp at hcom
      rw [Ideal.mk_ker, sup_idem, sup_eq_left.mpr hp₁_lt_q₁.le] at hcom
      exact hp₁_lt_q₁.ne hcom
    have hc12 : c1 < c2 := by
      change q₁.map mkp < (IsLocalRing.maximalIdeal R).map mkp
      refine lt_of_le_of_ne (Ideal.map_mono hq₁_lt_max.le) ?_
      intro h
      have hcom := congrArg (Ideal.comap mkp) h
      rw [Ideal.comap_map_of_surjective mkp Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective mkp Ideal.Quotient.mk_surjective] at hcom
      change q₁ ⊔ RingHom.ker mkp = IsLocalRing.maximalIdeal R ⊔ RingHom.ker mkp at hcom
      rw [Ideal.mk_ker, sup_eq_left.mpr hp₁_lt_q₁.le,
        sup_eq_left.mpr (hp₁_lt_q₁.le.trans hq₁_lt_max.le)] at hcom
      exact hq₁_lt_max.ne hcom
    let chain : LTSeries (PrimeSpectrum (R ⧸ p₁)) := {
      length := 2
      toFun := ![c0, c1, c2]
      step := fun i => by fin_cases i <;> assumption
    }
    have hle : (chain.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p₁) := le_sSup ⟨chain, rfl⟩
    simpa [chain] using hle

lemma ringKrullDim_quot_eq_of_radical_eq {I : Ideal R} (hrad : I.radical = p₁) :
    ringKrullDim (R ⧸ I) = 2 := by
  have hI_le : I ≤ p₁ := hrad ▸ Ideal.le_radical
  have hker_p₁ : ∀ P : PrimeSpectrum (R ⧸ p₁), p₁ ≤ P.asIdeal.comap (Ideal.Quotient.mk p₁) :=
    fun _ => Ideal.mk_ker.symm.le.trans (Ideal.ker_le_comap _)
  have hker_I : ∀ Q : PrimeSpectrum (R ⧸ I), p₁ ≤ Q.asIdeal.comap (Ideal.Quotient.mk I) := by
    intro Q
    rw [← hrad]
    exact (Ideal.comap_isPrime (Ideal.Quotient.mk I) Q.asIdeal).radical_le_iff.mpr
      (Ideal.mk_ker.symm.le.trans (Ideal.ker_le_comap _))
  let f : PrimeSpectrum (R ⧸ p₁) ≃o PrimeSpectrum (R ⧸ I) := {
    toFun := fun P =>
      ⟨(P.asIdeal.comap (Ideal.Quotient.mk p₁)).map (Ideal.Quotient.mk I),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hI_le.trans (hker_p₁ P))⟩
    invFun := fun Q =>
      ⟨(Q.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk p₁),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hker_I Q)⟩
    left_inv := fun P => by
      ext1
      change (((P.asIdeal.comap _).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I)).map
        (Ideal.Quotient.mk p₁) = P.asIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      have hsup : P.asIdeal.comap (Ideal.Quotient.mk p₁) ⊔ Ideal.comap (Ideal.Quotient.mk I) ⊥ =
          P.asIdeal.comap (Ideal.Quotient.mk p₁) := by
        change P.asIdeal.comap (Ideal.Quotient.mk p₁) ⊔ RingHom.ker (Ideal.Quotient.mk I) = _
        rw [Ideal.mk_ker]
        exact sup_eq_left.mpr (hI_le.trans (hker_p₁ P))
      rw [hsup, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    right_inv := fun Q => by
      ext1
      change (((Q.asIdeal.comap _).map (Ideal.Quotient.mk p₁)).comap (Ideal.Quotient.mk p₁)).map
        (Ideal.Quotient.mk I) = Q.asIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      have hsup : Q.asIdeal.comap (Ideal.Quotient.mk I) ⊔ Ideal.comap (Ideal.Quotient.mk p₁) ⊥ =
          Q.asIdeal.comap (Ideal.Quotient.mk I) := by
        change Q.asIdeal.comap (Ideal.Quotient.mk I) ⊔ RingHom.ker (Ideal.Quotient.mk p₁) = _
        rw [Ideal.mk_ker]
        exact sup_eq_left.mpr (hker_I Q)
      rw [hsup, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    map_rel_iff' := fun {P₁ P₂} => by
      change (P₁.asIdeal.comap _).map (Ideal.Quotient.mk I) ≤
        (P₂.asIdeal.comap _).map (Ideal.Quotient.mk I) ↔ P₁.asIdeal ≤ P₂.asIdeal
      constructor
      · intro h
        have h1 := Ideal.comap_mono (f := Ideal.Quotient.mk I) h
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h1
        have hs1 : P₁.asIdeal.comap (Ideal.Quotient.mk p₁) ⊔ Ideal.comap (Ideal.Quotient.mk I) ⊥ =
            P₁.asIdeal.comap (Ideal.Quotient.mk p₁) := by
          change _ ⊔ RingHom.ker (Ideal.Quotient.mk I) = _
          rw [Ideal.mk_ker]
          exact sup_eq_left.mpr (hI_le.trans (hker_p₁ P₁))
        have hs2 : P₂.asIdeal.comap (Ideal.Quotient.mk p₁) ⊔ Ideal.comap (Ideal.Quotient.mk I) ⊥ =
            P₂.asIdeal.comap (Ideal.Quotient.mk p₁) := by
          change _ ⊔ RingHom.ker (Ideal.Quotient.mk I) = _
          rw [Ideal.mk_ker]
          exact sup_eq_left.mpr (hI_le.trans (hker_p₁ P₂))
        rw [hs1, hs2] at h1
        have h2 := Ideal.map_mono (f := Ideal.Quotient.mk p₁) h1
        rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h2
      · intro h
        exact Ideal.map_mono (Ideal.comap_mono h)
  }
  rw [← ringKrullDim_quot_p₁]
  exact (Order.krullDim_eq_of_orderIso f).symm

/-! ### Section 5: If I.radical = p₁ and R ⧸ I is CM, then I = p₁ -/

lemma eq_p₁_of_CM {I : Ideal R} (hrad : I.radical = p₁)
    (hCM : OMA.S_mo_312203.IsCohenMacaulayLocalRing (R ⧸ I)) : I = p₁ := by
  rcases hCM with ⟨hLocB, hNoethB, rs, hreg, hlen⟩
  have : IsLocalRing (R ⧸ I) := hLocB
  have : IsNoetherianRing (R ⧸ I) := hNoethB
  have hdimB : ringKrullDim (R ⧸ I) = 2 := ringKrullDim_quot_eq_of_radical_eq hrad
  rw [hdimB] at hlen
  have hrs_len : rs.length = 2 := by
    have : ((rs.length : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by simpa using hlen
    exact Nat.cast_injective (WithBot.coe_injective this)
  rcases rs with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hrs_len
  rw [RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff,
    RingTheory.Sequence.isRegular_iff] at hreg
  rcases hreg with ⟨hu_reg, hv_reg, _, hnt_smul⟩
  have huv_max : u ∈ IsLocalRing.maximalIdeal (R ⧸ I) ∧ v ∈ IsLocalRing.maximalIdeal (R ⧸ I) := by
    have hnot_top : Ideal.ofList [u, v] ≠ ⊤ := by
      intro htop
      have hsmul : (⊤ : Submodule (R ⧸ I) (R ⧸ I)) = Ideal.ofList [u, v] • ⊤ := by
        simp [htop]
      have h1 := (Submodule.top_eq_ofList_cons_smul_iff (M := R ⧸ I) u [v]).mp hsmul
      have h2 := (Submodule.top_eq_ofList_cons_smul_iff (M := QuotSMulTop u (R ⧸ I)) v []).mp h1
      exact hnt_smul h2
    have hle := IsLocalRing.le_maximalIdeal hnot_top
    exact ⟨hle (subset_span (by simp)), hle (subset_span (by simp))⟩
  let p₁B : Ideal (R ⧸ I) := p₁.map (Ideal.Quotient.mk I)
  have hI_le : I ≤ p₁ := hrad ▸ Ideal.le_radical
  have hp₁B_prime : p₁B.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI_le)
  have hp₁B_le : ∀ q : Ideal (R ⧸ I), q.IsPrime → p₁B ≤ q := by
    intro q hq
    dsimp only [p₁B]
    rw [Ideal.map_le_iff_le_comap, ← hrad]
    exact (Ideal.comap_isPrime (Ideal.Quotient.mk I) q).radical_le_iff.mpr
      (Ideal.mk_ker.symm.le.trans (Ideal.ker_le_comap _))
  have hass_eq : ∀ q ∈ associatedPrimes (R ⧸ I) (R ⧸ I), q = p₁B := by
    intro q hq
    rcases (isAssociatedPrime_iff (I := q) (M := R ⧸ I)).mp hq with ⟨hq_prime, b, hb⟩
    rcases eq_or_lt_of_le (hp₁B_le q hq_prime) with hEq | hLt
    · exact hEq.symm
    · exfalso
      have hq_ann : ∀ x : R ⧸ I, x ∈ q ↔ x * b = 0 := by
        intro x
        rw [hb, Submodule.mem_colon_singleton]
        simp [smul_eq_mul]
      have hb_ne : b ≠ 0 := by
        intro hb0
        have : q = ⊤ := eq_top_iff.mpr fun x _ => (hq_ann x).mpr (by simp [hb0])
        exact hq_prime.ne_top this
      have hu_not_q : u ∉ q := fun huq => hb_ne (hu_reg (by simpa [smul_eq_mul] using (hq_ann u).mp huq))
      have hrad_qu : (q ⊔ Ideal.span {u}).radical = IsLocalRing.maximalIdeal (R ⧸ I) := by
        apply le_antisymm
        · exact (IsLocalRing.maximalIdeal.isMaximal (R ⧸ I)).isPrime.radical_le_iff.mpr
            (sup_le (IsLocalRing.le_maximalIdeal hq_prime.ne_top)
              (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr huv_max.1)))
        · rw [Ideal.radical_eq_sInf]
          refine le_sInf fun r ⟨hle, hr_prime⟩ => ?_
          have hq_lt_r : q < r := lt_of_le_of_ne (le_sup_left.trans hle) (fun h =>
            hu_not_q (h ▸ (le_sup_right.trans hle) (subset_span rfl)))
          rcases eq_or_lt_of_le (IsLocalRing.le_maximalIdeal hr_prime.ne_top) with rfl | hr_lt
          · exact le_rfl
          · exfalso
            let chain : LTSeries (PrimeSpectrum (R ⧸ I)) := {
              length := 3
              toFun := ![⟨p₁B, hp₁B_prime⟩, ⟨q, hq_prime⟩, ⟨r, hr_prime⟩,
                ⟨IsLocalRing.maximalIdeal (R ⧸ I), (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩]
              step := fun i => by fin_cases i <;> assumption
            }
            have h3 : (chain.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := le_sSup ⟨chain, rfl⟩
            rw [hdimB] at h3
            simp [chain] at h3
            norm_cast at h3
      have hv_rad : v ∈ (q ⊔ Ideal.span {u}).radical := hrad_qu.symm ▸ huv_max.2
      rcases hv_rad with ⟨n, hvn⟩
      rcases Submodule.mem_sup.mp hvn with ⟨q₀, hq₀, r₀, hr₀, hvn_eq⟩
      rcases Ideal.mem_span_singleton.mp hr₀ with ⟨c, rfl⟩
      have hind : ∀ k : ℕ, ∃ bk : R ⧸ I, b = u ^ k * bk ∧ ∀ x, x * bk = 0 ↔ x ∈ q := by
        intro k
        induction k with
        | zero => exact ⟨b, by simp, fun x => (hq_ann x).symm⟩
        | succ k ih =>
          rcases ih with ⟨bk, hbk, hbk_ann⟩
          have hvnbk : v ^ n * bk = u * (c * bk) := by
            have hq0bk : q₀ * bk = 0 := (hbk_ann q₀).mpr hq₀
            linear_combination -hvn_eq * bk + hq0bk
          have hbk_in_u : bk ∈ u • (⊤ : Submodule (R ⧸ I) (R ⧸ I)) := by
            have hreg_vn : IsSMulRegular (QuotSMulTop u (R ⧸ I)) (v ^ n) := hv_reg.pow n
            rw [← Submodule.Quotient.mk_eq_zero]
            apply hreg_vn
            dsimp only
            rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
              mem_smul_top_iff_exists]
            exact ⟨c * bk, hvnbk.symm⟩
          rcases (mem_smul_top_iff_exists u bk).mp hbk_in_u with ⟨bk1, hbk1⟩
          refine ⟨bk1, ?_, ?_⟩
          · rw [hbk, ← hbk1, pow_succ]; ring
          · intro x
            rw [← hbk_ann x, ← hbk1]
            constructor
            · intro hx; calc x * (u * bk1) = u * (x * bk1) := by ring
                _ = u * 0 := by rw [hx]
                _ = 0 := mul_zero u
            · intro hx
              apply hu_reg
              simpa [smul_eq_mul] using (show u * (x * bk1) = 0 by linear_combination hx)
      have hb_inf : b ∈ ⨅ k : ℕ, (IsLocalRing.maximalIdeal (R ⧸ I)) ^ k := by
        rw [Ideal.mem_iInf]
        intro k
        rcases hind k with ⟨bk, hbk, _⟩
        rw [hbk]
        exact Ideal.mul_mem_right bk _ (Ideal.pow_mem_pow huv_max.1 k)
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top] at hb_inf
      exact hb_ne hb_inf
  let sR : R := toR (vx ^ 2 + vy ^ 2)
  have hs_reg : IsSMulRegular (R ⧸ I) (Ideal.Quotient.mk I sR) := by
    by_contra hnot
    have hmem : Ideal.Quotient.mk I sR ∈ ⋃ q ∈ associatedPrimes (R ⧸ I) (R ⧸ I), (q : Set (R ⧸ I)) := by
      rw [biUnion_associatedPrimes_eq_compl_regular (R ⧸ I) (R ⧸ I)]
      exact hnot
    rcases Set.mem_iUnion₂.mp hmem with ⟨q, hq, hsq⟩
    rw [hass_eq q hq] at hsq
    have hs_p₁ : sR ∈ p₁ := by
      have : sR ∈ p₁B.comap (Ideal.Quotient.mk I) := hsq
      dsimp only [p₁B] at this
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at this
      change sR ∈ p₁ ⊔ RingHom.ker (Ideal.Quotient.mk I) at this
      rw [Ideal.mk_ker, sup_eq_left.mpr hI_le] at this
      exact this
    exact x2_add_y2_notMem_p₁ hs_p₁
  apply le_antisymm hI_le
  intro a ha
  have hsa : sR * a = 0 := by
    have hmem : sR * a ∈ p₁ ⊓ p₂ := ⟨p₁.mul_mem_left sR ha, p₂.mul_mem_right a x2_add_y2_mem_p₂⟩
    rwa [p₁_inf_p₂] at hmem
  have hmk0 : Ideal.Quotient.mk I sR * Ideal.Quotient.mk I a = 0 := by
    rw [← map_mul, hsa, map_zero]
  have ha0 : Ideal.Quotient.mk I a = 0 := hs_reg (by simpa [smul_eq_mul] using hmk0)
  exact Ideal.Quotient.eq_zero_iff_mem.mp ha0

/-! ### Section 6: R ⧸ p₁ is not Cohen-Macaulay -/

lemma not_CM_quot_p₁ : ¬ OMA.S_mo_312203.IsCohenMacaulayLocalRing (R ⧸ p₁) := by
  rintro ⟨hLocA, hNoethA, rs, hreg, hlen⟩
  have : IsLocalRing (R ⧸ p₁) := hLocA
  have : IsNoetherianRing (R ⧸ p₁) := hNoethA
  have : IsDomain (R ⧸ p₁) := Ideal.Quotient.isDomain p₁
  rw [ringKrullDim_quot_p₁] at hlen
  have hrs_len : rs.length = 2 := by
    have : ((rs.length : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by simpa using hlen
    exact Nat.cast_injective (WithBot.coe_injective this)
  rcases rs with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hrs_len
  rw [RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff,
    RingTheory.Sequence.isRegular_iff] at hreg
  rcases hreg with ⟨hu_reg, hv_reg, _, hnt_smul⟩
  have huv_max : u ∈ IsLocalRing.maximalIdeal (R ⧸ p₁) ∧ v ∈ IsLocalRing.maximalIdeal (R ⧸ p₁) := by
    have hnot_top : Ideal.ofList [u, v] ≠ ⊤ := by
      intro htop
      have hsmul : (⊤ : Submodule (R ⧸ p₁) (R ⧸ p₁)) = Ideal.ofList [u, v] • ⊤ := by
        simp [htop]
      have h1 := (Submodule.top_eq_ofList_cons_smul_iff (M := R ⧸ p₁) u [v]).mp hsmul
      have h2 := (Submodule.top_eq_ofList_cons_smul_iff (M := QuotSMulTop u (R ⧸ p₁)) v []).mp h1
      exact hnt_smul h2
    have hle := IsLocalRing.le_maximalIdeal hnot_top
    exact ⟨hle (subset_span (by simp)), hle (subset_span (by simp))⟩
  let toA : P4 →+* R ⧸ p₁ := (Ideal.Quotient.mk p₁).comp toR
  have hker_toA : ∀ p : P4, toA p = 0 ↔ p ∈ J₁ := by
    intro p
    change Ideal.Quotient.mk p₁ (toR p) = 0 ↔ p ∈ J₁
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change mkA p ∈ p₁.comap (algebraMap A₀ R) ↔ p ∈ J₁
    rw [comap_p₁]
    change p ∈ J₁A.comap mkA ↔ p ∈ J₁
    rw [comap_J₁A]
  have hxA_ne : toA vx ≠ 0 := by
    rw [ne_eq, hker_toA, J₁_eq_ker_φ, RingHom.mem_ker]
    intro h
    have hc := congrArg (MvPolynomial.eval ![1, (0 : ℂ)]) h
    simp [φ, vx] at hc
  have hmul_z : ∀ t ∈ IsLocalRing.maximalIdeal (R ⧸ p₁), ∃ r : R ⧸ p₁, t * toA vz = toA vx * r := by
    intro t ht
    rcases Ideal.Quotient.mk_surjective t with ⟨tR, rfl⟩
    have htR : tR ∈ IsLocalRing.maximalIdeal R := by
      by_contra hnot
      have hu_unit : IsUnit tR := (IsLocalRing.notMem_maximalIdeal).mp hnot
      have htu : IsUnit (Ideal.Quotient.mk p₁ tR) := hu_unit.map (Ideal.Quotient.mk p₁)
      exact (IsLocalRing.notMem_maximalIdeal.mpr htu) ht
    rcases IsLocalization.mk'_surjective m₀.primeCompl tR with ⟨⟨a, s⟩, rfl⟩
    rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
    have hp_m₀ : p ∈ RingHom.ker ev₀ := by
      have h1 : algebraMap A₀ R (mkA p) ∈ IsLocalRing.maximalIdeal R := by
        have hmul := (IsLocalRing.maximalIdeal R).mul_mem_left (algebraMap A₀ R s.1) htR
        rwa [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left] at hmul
      exact (mem_maximalIdeal_toR_iff p).mp h1
    rw [ker_ev₀_eq_span] at hp_m₀
    have hp_mul : ∃ r : P4, p * vz - vx * r ∈ J₁ := by
      let S : Ideal P4 := {
        carrier := { q : P4 | ∃ r : P4, q * vz - vx * r ∈ J₁ }
        add_mem' := fun {q₁ q₂} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ => ⟨r₁ + r₂, by
          have heq : (q₁ + q₂) * vz - vx * (r₁ + r₂) = (q₁ * vz - vx * r₁) + (q₂ * vz - vx * r₂) := by ring
          rw [heq]; exact J₁.add_mem h₁ h₂⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun c {q} ⟨r, h⟩ => ⟨c * r, by
          have heq : c • q * vz - vx * (c * r) = c * (q * vz - vx * r) := by
            simp only [smul_eq_mul]; ring
          rw [heq]; exact J₁.mul_mem_left c h⟩
      }
      have hle : Ideal.span {vx, vy, vz, vw} ≤ S := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl | rfl | rfl)
        · exact ⟨vz, by simp⟩
        · exact ⟨vw, by
            have : vy * vz - vx * vw = -f₁ := by simp only [f₁]; ring
            rw [this]; exact J₁.neg_mem (subset_span (by simp))⟩
        · exact ⟨-vx, by
            have : vz * vz - vx * (-vx) = vx ^ 2 + vz ^ 2 := by ring
            rw [this]; exact subset_span (by simp)⟩
        · exact ⟨-vy, by
            have : vw * vz - vx * (-vy) = vx * vy + vz * vw := by ring
            rw [this]; exact subset_span (by simp)⟩
      exact hle hp_m₀
    rcases hp_mul with ⟨r, hr⟩
    have hrA : toA p * toA vz = toA vx * toA r := by
      have h0 : toA (p * vz - vx * r) = 0 := (hker_toA _).mpr hr
      rw [map_sub, map_mul, map_mul] at h0
      exact sub_eq_zero.mp h0
    let sInv : R ⧸ p₁ := Ideal.Quotient.mk p₁ (IsLocalization.mk' R 1 s)
    refine ⟨sInv * toA r, ?_⟩
    have hmk' : Ideal.Quotient.mk p₁ (IsLocalization.mk' R (mkA p) s) = sInv * toA p := by
      change Ideal.Quotient.mk p₁ (IsLocalization.mk' R (mkA p) s) =
        Ideal.Quotient.mk p₁ (IsLocalization.mk' R 1 s) * Ideal.Quotient.mk p₁ (algebraMap A₀ R (mkA p))
      rw [← map_mul, ← IsLocalization.mk'_one (M := m₀.primeCompl) R, ← IsLocalization.mk'_mul,
        one_mul, mul_one]
    rw [hmk']
    calc (sInv * toA p) * toA vz = sInv * (toA p * toA vz) := by ring
      _ = sInv * (toA vx * toA r) := by rw [hrA]
      _ = toA vx * (sInv * toA r) := by ring
  rcases hmul_z u huv_max.1 with ⟨a, ha⟩
  rcases hmul_z v huv_max.2 with ⟨b, hb⟩
  have hcross : toA vx * (v * a) = toA vx * (u * b) := by
    calc toA vx * (v * a) = v * (toA vx * a) := by ring
      _ = v * (u * toA vz) := by rw [← ha]
      _ = u * (v * toA vz) := by ring
      _ = u * (toA vx * b) := by rw [hb]
      _ = toA vx * (u * b) := by ring
  have hva_ub : v * a = u * b := mul_left_cancel₀ hxA_ne hcross
  have ha_in_u : a ∈ u • (⊤ : Submodule (R ⧸ p₁) (R ⧸ p₁)) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    apply hv_reg
    dsimp only
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      mem_smul_top_iff_exists]
    exact ⟨b, hva_ub.symm⟩
  rcases (mem_smul_top_iff_exists u a).mp ha_in_u with ⟨c, hc⟩
  have huz : u * toA vz = u * (toA vx * c) := by
    rw [ha, ← hc]; ring
  have hz_eq : toA vz = toA vx * c := hu_reg (by simpa [smul_eq_mul] using huz)
  rcases Ideal.Quotient.mk_surjective c with ⟨cR, rfl⟩
  rcases IsLocalization.mk'_surjective m₀.primeCompl cR with ⟨⟨cA, s⟩, rfl⟩
  rcases Ideal.Quotient.mk_surjective cA with ⟨pc, rfl⟩
  rcases Ideal.Quotient.mk_surjective s.1 with ⟨ps, hps⟩
  have hps_ne : ev₀ ps ≠ 0 := by
    intro h0
    apply s.2
    rw [← hps]
    simpa [m₀] using h0
  have hmul_s : toA (ps * vz - vx * pc) = 0 := by
    have hs_eq : toA ps * (Ideal.Quotient.mk p₁ (IsLocalization.mk' R (mkA pc) s)) = toA pc := by
      change Ideal.Quotient.mk p₁ (algebraMap A₀ R (mkA ps)) *
        Ideal.Quotient.mk p₁ (IsLocalization.mk' R (mkA pc) s) =
        Ideal.Quotient.mk p₁ (algebraMap A₀ R (mkA pc))
      rw [← map_mul, hps, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mul_cancel_left]
    rw [map_sub, map_mul, map_mul, hz_eq]
    calc toA ps * (toA vx * Ideal.Quotient.mk p₁ (IsLocalization.mk' R (mkA pc) s)) -
          toA vx * toA pc
        = toA vx * (toA ps * Ideal.Quotient.mk p₁ (IsLocalization.mk' R (mkA pc) s)) -
          toA vx * toA pc := by ring
      _ = toA vx * toA pc - toA vx * toA pc := by rw [hs_eq]
      _ = 0 := sub_self _
  have hmemJ₁ : ps * vz - vx * pc ∈ J₁ := (hker_toA _).mp hmul_s
  rw [J₁_eq_ker_φ, RingHom.mem_ker, map_sub, map_mul, map_mul] at hmemJ₁
  have hφ_factor : (X 0 : P2C) * (φ ps + C Complex.I * φ pc) = 0 := by
    have hvz : φ vz = X 0 := by simp [φ, vz]
    have hvx : φ vx = -(C Complex.I * X 0) := by simp [φ, vx]
    rw [hvz, hvx] at hmemJ₁
    linear_combination hmemJ₁
  have hφ_sum : φ ps + C Complex.I * φ pc = 0 :=
    (mul_eq_zero.mp hφ_factor).resolve_left (X_ne_zero 0)
  have hevalφ : ∀ q : P4, MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) (φ q) =
      Complex.ofReal (ev₀ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [φ, ev₀]
    | add a b iha ihb => rw [map_add, map_add, map_add, Complex.ofReal_add, iha, ihb]
    | mul_X a i _ =>
      rw [map_mul, map_mul, map_mul]
      fin_cases i <;> simp [φ, ev₀]
  have h0 := congrArg (fun q : P2C => (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) q).re) hφ_sum
  rw [map_add, map_mul, eval_C, hevalφ, hevalφ, map_zero] at h0
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at h0
  exact hps_ne h0

/-! ### Section 7: Transporting Cohen-Macaulayness along ring isomorphisms -/

lemma isCohenMacaulay_of_ringEquiv {S T : Type*} [CommRing S] [CommRing T] (e : S ≃+* T)
    (h : OMA.S_mo_312203.IsCohenMacaulayLocalRing S) :
    OMA.S_mo_312203.IsCohenMacaulayLocalRing T := by
  rcases h with ⟨hLoc, hNoeth, rs, hreg, hlen⟩
  have : IsLocalRing S := hLoc
  have : IsNoetherianRing S := hNoeth
  have : Nontrivial T :=
    let ⟨a, b, hab⟩ := hLoc.toNontrivial
    ⟨⟨e a, e b, fun h => hab (e.injective h)⟩⟩
  refine ⟨IsLocalRing.of_surjective' (e : S →+* T) e.surjective,
    isNoetherianRing_of_surjective S T (e : S →+* T) e.surjective, rs.map e, ?_, ?_⟩
  · exact (e.toAddEquiv.isRegular_congr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => by
        simp [smul_eq_mul]))).mp hreg
  · rw [List.length_map, hlen, ringKrullDim_eq_of_ringEquiv e]

end MO312203Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312203.main) := by
  intro h
  obtain ⟨I, hmin, hCM⟩ := h MO312203Disproof.R MO312203Disproof.R_isCohenMacaulay
  rcases MO312203Disproof.mem_minimalPrimes_R_iff.mp hmin with h1 | h2
  · have hI : I = MO312203Disproof.p₁ := MO312203Disproof.eq_p₁_of_CM h1 hCM
    subst hI
    exact MO312203Disproof.not_CM_quot_p₁ hCM
  · let fτ : MO312203Disproof.R →+* MO312203Disproof.R := MO312203Disproof.τR
    let I' : Ideal MO312203Disproof.R := I.map fτ
    have hrad' : I'.radical = MO312203Disproof.p₁ := by
      have hmap_rad : I'.radical = I.radical.map fτ := by
        ext x
        rcases MO312203Disproof.τR.surjective x with ⟨y, rfl⟩
        rw [Ideal.mem_radical_iff, Ideal.mem_map_iff_of_surjective fτ MO312203Disproof.τR.surjective]
        constructor
        · rintro ⟨n, hn⟩
          rw [Ideal.mem_map_iff_of_surjective fτ MO312203Disproof.τR.surjective] at hn
          rcases hn with ⟨z, hz, hzy⟩
          have hzn : z = y ^ n := MO312203Disproof.τR.injective (by
            change fτ z = fτ (y ^ n)
            rw [hzy, map_pow]; rfl)
          exact ⟨y, ⟨n, hzn ▸ hz⟩, rfl⟩
        · rintro ⟨z, ⟨n, hzn⟩, hzy⟩
          have hz : z = y := MO312203Disproof.τR.injective hzy
          refine ⟨n, ?_⟩
          rw [Ideal.mem_map_iff_of_surjective fτ MO312203Disproof.τR.surjective]
          exact ⟨y ^ n, hz ▸ hzn, map_pow fτ y n⟩
      rw [hmap_rad, h2, MO312203Disproof.map_τR_p₂]
    have hCM' : OMA.S_mo_312203.IsCohenMacaulayLocalRing (MO312203Disproof.R ⧸ I') :=
      MO312203Disproof.isCohenMacaulay_of_ringEquiv
        (Ideal.quotientEquiv I I' MO312203Disproof.τR rfl) hCM
    have hI' : I' = MO312203Disproof.p₁ := MO312203Disproof.eq_p₁_of_CM hrad' hCM'
    rw [hI'] at hCM'
    exact MO312203Disproof.not_CM_quot_p₁ hCM'
