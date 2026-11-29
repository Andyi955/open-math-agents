import OMAStatements.S_mo_427232
import Mathlib

namespace MO427232

noncomputable section

open Matrix Polynomial Finset Equiv

private lemma permanent_eq_sum_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
  rw [← Matrix.permanent_transpose]
  rfl

private lemma det_eq_sum_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp

/-! ### Section 1: Vanishing permanent of the even-order sign matrix -/

private def Tmat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i < j then (-1 : ℂ) else 1

private def Umat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ≤ j then (-1 : ℂ) else 1

private def cycShift {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun j := if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else ⟨0, hn⟩
  invFun j := if h : 0 < j.val then ⟨j.val - 1, by omega⟩ else ⟨n - 1, by omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    by_cases h : j.val + 1 < n
    · simp only [h, dite_true]
      have hpos : 0 < j.val + 1 := by omega
      simp only [hpos, dite_true]; omega
    · simp only [h, dite_false]
      have hpos : ¬ (0 < 0) := by omega
      simp only [hpos, dite_false]; omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    by_cases h : 0 < j.val
    · simp only [h, dite_true]
      have hlt : j.val - 1 + 1 < n := by omega
      simp only [hlt, dite_true]; omega
    · simp only [h, dite_false]
      have hlt : ¬ (n - 1 + 1 < n) := by omega
      simp only [hlt, dite_false]; omega

private lemma Tmat_cycShift {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    Tmat n i (cycShift hn j) =
      if j = ⟨n - 1, by omega⟩ then -(Umat n i j) else Umat n i j := by
  simp only [Tmat, Umat, Matrix.of_apply, cycShift, Equiv.coe_fn_mk]
  by_cases hj : j.val + 1 < n
  · have hne : j ≠ ⟨n - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [dif_pos hj, if_neg hne]
    have hiff : i < (⟨j.val + 1, hj⟩ : Fin n) ↔ i ≤ j := by
      simp only [Fin.lt_def, Fin.le_def]; omega
    simp only [hiff]
  · have heq : j = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [dif_neg hj, if_pos heq]
    have h1 : ¬ (i < (⟨0, hn⟩ : Fin n)) := by simp [Fin.lt_def]
    have h2 : i ≤ j := by rw [heq]; simp only [Fin.le_def]; omega
    simp [h1, h2]

private lemma per_T_eq_neg_per_U {n : ℕ} (hn : 0 < n) :
    (Tmat n).permanent = -(Umat n).permanent := by
  rw [permanent_eq_sum_col, permanent_eq_sum_col]
  rw [← Equiv.sum_comp (Equiv.mulLeft (cycShift hn))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set last : Fin n := ⟨n - 1, by omega⟩
  set i₀ : Fin n := σ⁻¹ last
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h1 : Tmat n i₀ ((Equiv.mulLeft (cycShift hn) σ) i₀) = -(Umat n i₀ (σ i₀)) := by
    change Tmat n i₀ (cycShift hn (σ i₀)) = -(Umat n i₀ (σ i₀))
    rw [Tmat_cycShift hn]
    have hσi : σ i₀ = last := by simp [i₀]
    rw [if_pos hσi]
  have h2 : ∀ i ∈ Finset.univ.erase i₀,
      Tmat n i ((Equiv.mulLeft (cycShift hn) σ) i) = Umat n i (σ i) := by
    intro i hi
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hσne : σ i ≠ last := by
      intro h; apply hne; rw [← σ.symm_apply_apply i, h]; rfl
    change Tmat n i (cycShift hn (σ i)) = Umat n i (σ i)
    rw [Tmat_cycShift hn, if_neg hσne]
  rw [h1, Finset.prod_congr rfl h2, neg_mul]

private lemma per_U_eq_pow_neg_one_mul_per_T (n : ℕ) :
    (Umat n).permanent = (-1 : ℂ) ^ n * (Tmat n).permanent := by
  rw [permanent_eq_sum_col, permanent_eq_sum_col, Finset.mul_sum]
  let rev : Equiv.Perm (Fin n) := Fin.revPerm
  let conj : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    (Equiv.mulRight rev).trans (Equiv.mulLeft rev)
  rw [← Equiv.sum_comp conj]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hrev_inv : ∀ i : Fin n, rev (rev i) = i := fun i => Fin.rev_rev i
  have hprod : ∏ i : Fin n, Umat n i ((conj σ) i) =
      ∏ i : Fin n, -(Tmat n (rev i) (rev ((conj σ) i))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Umat, Tmat, Matrix.of_apply, rev, Fin.revPerm_apply]
    have hiff : i.rev < ((conj σ) i).rev ↔ ¬ (i ≤ (conj σ) i) := by
      rw [Fin.rev_lt_rev, not_le]
    by_cases h : i ≤ (conj σ) i
    · simp [h, hiff]
    · simp [h, hiff]
  rw [hprod, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Equiv.prod_comp rev]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hc : rev ((conj σ) (rev i)) = σ i := by
    change rev (rev (σ (rev (rev i)))) = σ i
    rw [hrev_inv, hrev_inv]
  rw [hrev_inv, hc]

private lemma per_T_even_eq_zero {m : ℕ} (hm : 0 < m) :
    (Tmat (2 * m)).permanent = 0 := by
  have h1 := per_T_eq_neg_per_U (by omega : 0 < 2 * m)
  have h2 := per_U_eq_pow_neg_one_mul_per_T (2 * m)
  have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [h2, hpow, one_mul] at h1
  have h3 : (2 : ℂ) * (Tmat (2 * m)).permanent = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-! ### Section 2: Polynomial divisibility and constancy lemma -/

private lemma isCoprime_X_sub_C_sq {a b : ℂ} (hab : a ≠ b) :
    IsCoprime ((Polynomial.X - Polynomial.C a) ^ 2) ((Polynomial.X - Polynomial.C b) ^ 2) := by
  have hlin : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
    refine ⟨Polynomial.C ((b - a)⁻¹), Polynomial.C (-(b - a)⁻¹), ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    calc
      Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
          Polynomial.C (-(b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
          = Polynomial.C ((b - a)⁻¹ * (b - a)) := by
            simp only [map_neg, map_sub, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
  exact (hlin.pow_left).pow_right

private lemma poly_eq_const_mul_sq_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (hinj : Set.InjOn a s)
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ 2 * s.card)
    (hdvd : ∀ k ∈ s, (Polynomial.X - Polynomial.C (a k)) ^ 2 ∣ P) :
    ∃ c : ℂ, P = Polynomial.C c * ∏ k ∈ s, (Polynomial.X - Polynomial.C (a k)) ^ 2 := by
  set Q : Polynomial ℂ := ∏ k ∈ s, (Polynomial.X - Polynomial.C (a k)) ^ 2
  have hpair : Set.Pairwise (s : Set ι)
      (Function.onFun IsCoprime fun i => (Polynomial.X - Polynomial.C (a i)) ^ 2) := by
    intro i hi j hj hij
    exact isCoprime_X_sub_C_sq (fun h => hij (hinj hi hj h))
  have hQdvd : Q ∣ P := Finset.prod_dvd_of_coprime hpair hdvd
  rcases hQdvd with ⟨R, hPR⟩
  have hQmonic : Q.Monic :=
    Polynomial.monic_prod_of_monic s _ fun k _ => (Polynomial.monic_X_sub_C (a k)).pow 2
  have hQdeg : Q.natDegree = 2 * s.card := by
    rw [Polynomial.natDegree_prod_of_monic s _ fun k _ => (Polynomial.monic_X_sub_C (a k)).pow 2]
    have hterm : ∀ k ∈ s, ((Polynomial.X - Polynomial.C (a k)) ^ 2).natDegree = 2 := by
      intro k _
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  by_cases hR : R = 0
  · refine ⟨0, ?_⟩; simp [hPR, hR]
  · have hQne : Q ≠ 0 := hQmonic.ne_zero
    have hdegPR : P.natDegree = Q.natDegree + R.natDegree := by
      rw [hPR, Polynomial.natDegree_mul hQne hR]
    have hRdeg : R.natDegree = 0 := by omega
    have hRC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
    exact ⟨R.coeff 0, by rw [hPR, mul_comm]; exact congrArg (· * Q) hRC⟩

/-! ### Section 3: Order-preserving submatrix embedding deleting two indices -/

private def skipTwo {m : ℕ} (r₀ k : Fin (2 * (m + 1))) (_hrk : r₀ < k)
    (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  if h1 : i.val < r₀.val then ⟨i.val, by omega⟩
  else if h2 : i.val + 1 < k.val then ⟨i.val + 1, by omega⟩
  else ⟨i.val + 2, by omega⟩

private lemma skipTwo_val {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (i : Fin (2 * m)) :
    (skipTwo r₀ k hrk i).val =
      if i.val < r₀.val then i.val
      else if i.val + 1 < k.val then i.val + 1
      else i.val + 2 := by
  unfold skipTwo
  split_ifs <;> rfl

private lemma skipTwo_strictMono {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k) :
    StrictMono (skipTwo r₀ k hrk) := by
  intro i j hij
  rw [Fin.lt_def, skipTwo_val, skipTwo_val]
  have hij' : i.val < j.val := hij
  have hlt : r₀.val < k.val := hrk
  split_ifs <;> omega

private lemma skipTwo_ne_left {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (i : Fin (2 * m)) : skipTwo r₀ k hrk i ≠ r₀ := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipTwo_val] at hv
  have hlt : r₀.val < k.val := hrk
  split_ifs at hv <;> omega

private lemma skipTwo_ne_right {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (i : Fin (2 * m)) : skipTwo r₀ k hrk i ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipTwo_val] at hv
  have hlt : r₀.val < k.val := hrk
  split_ifs at hv <;> omega

private lemma skipTwo_lt_iff {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (i : Fin (2 * m)) : (skipTwo r₀ k hrk i).val < r₀.val ↔ i.val < r₀.val := by
  rw [skipTwo_val]
  have hlt : r₀.val < k.val := hrk
  split_ifs <;> omega

private def skipTwoEquiv {m : ℕ} (r₀ k : Fin (2 * (m + 1))) (hrk : r₀ < k) :
    Fin (2 * m) ≃ {j : Fin (2 * (m + 1)) // j ≠ r₀ ∧ j ≠ k} where
  toFun i := ⟨skipTwo r₀ k hrk i, skipTwo_ne_left hrk i, skipTwo_ne_right hrk i⟩
  invFun j :=
    if h1 : j.val.val < r₀.val then ⟨j.val.val, by
      have : r₀.val < k.val := hrk; omega⟩
    else if h2 : j.val.val < k.val then ⟨j.val.val - 1, by
      have : r₀.val < k.val := hrk; omega⟩
    else ⟨j.val.val - 2, by
      have : r₀.val < k.val := hrk
      have hne1 : j.val.val ≠ r₀.val := fun h => j.property.1 (Fin.ext h)
      have hne2 : j.val.val ≠ k.val := fun h => j.property.2 (Fin.ext h)
      omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hlt : r₀.val < k.val := hrk
    by_cases h1 : i.val < r₀.val
    · have hv : (skipTwo r₀ k hrk i).val = i.val := by rw [skipTwo_val, if_pos h1]
      simp only [hv, h1, dite_true]
    · by_cases h2 : i.val + 1 < k.val
      · have hv : (skipTwo r₀ k hrk i).val = i.val + 1 := by
          rw [skipTwo_val, if_neg h1, if_pos h2]
        have hn1 : ¬ (i.val + 1 < r₀.val) := by omega
        simp only [hv, hn1, h2, dite_false, dite_true]; omega
      · have hv : (skipTwo r₀ k hrk i).val = i.val + 2 := by
          rw [skipTwo_val, if_neg h1, if_neg h2]
        have hn1 : ¬ (i.val + 2 < r₀.val) := by omega
        have hn2 : ¬ (i.val + 2 < k.val) := by omega
        simp only [hv, hn1, hn2, dite_false]; omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    have hlt : r₀.val < k.val := hrk
    have hne1 : j.val.val ≠ r₀.val := fun h => j.property.1 (Fin.ext h)
    have hne2 : j.val.val ≠ k.val := fun h => j.property.2 (Fin.ext h)
    rw [skipTwo_val]
    by_cases h1 : j.val.val < r₀.val
    · rw [dif_pos h1]; dsimp only; split_ifs; all_goals omega
    · rw [dif_neg h1]
      by_cases h2 : j.val.val < k.val
      · rw [dif_pos h2]; dsimp only; split_ifs; all_goals omega
      · rw [dif_neg h2]; dsimp only; split_ifs; all_goals omega

private def liftTwoCycle {m : ℕ} (r₀ k : Fin (2 * (m + 1))) (hrk : r₀ < k)
    (τ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * (m + 1))) :=
  Equiv.swap r₀ k * τ.extendDomain (skipTwoEquiv r₀ k hrk)

private lemma liftTwoCycle_apply_left {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (τ : Equiv.Perm (Fin (2 * m))) : liftTwoCycle r₀ k hrk τ r₀ = k := by
  simp only [liftTwoCycle, Equiv.Perm.mul_apply]
  have hfix : τ.extendDomain (skipTwoEquiv r₀ k hrk) r₀ = r₀ :=
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun h => h.1 rfl)
  rw [hfix, Equiv.swap_apply_left]

private lemma liftTwoCycle_apply_right {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (τ : Equiv.Perm (Fin (2 * m))) : liftTwoCycle r₀ k hrk τ k = r₀ := by
  simp only [liftTwoCycle, Equiv.Perm.mul_apply]
  have hfix : τ.extendDomain (skipTwoEquiv r₀ k hrk) k = k :=
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun h => h.2 rfl)
  rw [hfix, Equiv.swap_apply_right]

private lemma liftTwoCycle_apply_skipTwo {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (τ : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) :
    liftTwoCycle r₀ k hrk τ (skipTwo r₀ k hrk i) = skipTwo r₀ k hrk (τ i) := by
  simp only [liftTwoCycle, Equiv.Perm.mul_apply]
  have h1 : τ.extendDomain (skipTwoEquiv r₀ k hrk) (skipTwo r₀ k hrk i) =
      skipTwo r₀ k hrk (τ i) :=
    Equiv.Perm.extendDomain_apply_image τ (skipTwoEquiv r₀ k hrk) i
  rw [h1, Equiv.swap_apply_of_ne_of_ne (skipTwo_ne_left hrk (τ i)) (skipTwo_ne_right hrk (τ i))]

private lemma sign_liftTwoCycle {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (τ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm.sign (liftTwoCycle r₀ k hrk τ) = -Equiv.Perm.sign τ := by
  simp only [liftTwoCycle, map_mul, Equiv.Perm.sign_swap (ne_of_lt hrk),
    Equiv.Perm.sign_extendDomain, neg_one_mul]

private lemma liftTwoCycle_bijective {m : ℕ} (r₀ k : Fin (2 * (m + 1))) (hrk : r₀ < k) :
    ∀ σ : Equiv.Perm (Fin (2 * (m + 1))),
      σ r₀ = k ∧ σ k = r₀ ↔ ∃! τ : Equiv.Perm (Fin (2 * m)), liftTwoCycle r₀ k hrk τ = σ := by
  intro σ
  constructor
  · rintro ⟨h1, h2⟩
    let ρ : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap r₀ k * σ
    have hρ1 : ρ r₀ = r₀ := by simp [ρ, h1]
    have hρ2 : ρ k = k := by simp [ρ, h2]
    have hρmem : ∀ j : Fin (2 * (m + 1)), (j ≠ r₀ ∧ j ≠ k) → (ρ j ≠ r₀ ∧ ρ j ≠ k) := by
      intro j ⟨hj1, hj2⟩
      exact ⟨fun h => hj1 (ρ.injective (h.trans hρ1.symm)),
             fun h => hj2 (ρ.injective (h.trans hρ2.symm))⟩
    have hρinv : ∀ j : Fin (2 * (m + 1)), (j ≠ r₀ ∧ j ≠ k) → (ρ⁻¹ j ≠ r₀ ∧ ρ⁻¹ j ≠ k) := by
      intro j ⟨hj1, hj2⟩
      refine ⟨fun h => hj1 ?_, fun h => hj2 ?_⟩
      · have := congrArg ρ h; simpa [hρ1] using this
      · have := congrArg ρ h; simpa [hρ2] using this
    let ρsub : Equiv.Perm {j : Fin (2 * (m + 1)) // j ≠ r₀ ∧ j ≠ k} :=
      { toFun := fun j => ⟨ρ j.val, hρmem j.val j.property⟩
        invFun := fun j => ⟨ρ⁻¹ j.val, hρinv j.val j.property⟩
        left_inv := fun j => Subtype.ext (ρ.symm_apply_apply j.val)
        right_inv := fun j => Subtype.ext (ρ.apply_symm_apply j.val) }
    let e := skipTwoEquiv r₀ k hrk
    let τ : Equiv.Perm (Fin (2 * m)) := e.trans (ρsub.trans e.symm)
    refine ⟨τ, ?_, ?_⟩
    · apply Equiv.ext
      intro x
      by_cases hx1 : x = r₀
      · subst hx1; rw [liftTwoCycle_apply_left, h1]
      · by_cases hx2 : x = k
        · subst hx2; rw [liftTwoCycle_apply_right, h2]
        · set i := e.symm ⟨x, hx1, hx2⟩
          have hxi : skipTwo r₀ k hrk i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx1, hx2⟩)
          rw [← hxi, liftTwoCycle_apply_skipTwo]
          have hτi : e (τ i) = ρsub (e i) := by
            simp only [τ, Equiv.trans_apply, e.apply_symm_apply]
          have hv := congrArg Subtype.val hτi
          change skipTwo r₀ k hrk (τ i) = ρ (skipTwo r₀ k hrk i) at hv
          rw [hv, hxi]
          simp only [ρ, Equiv.Perm.mul_apply]
          have hσne1 : σ x ≠ r₀ := fun h => hx2 (σ.injective (h.trans h2.symm))
          have hσne2 : σ x ≠ k := fun h => hx1 (σ.injective (h.trans h1.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hσne1 hσne2]
    · intro τ' hτ'
      apply Equiv.ext
      intro i
      have h := congrArg (fun f => f (skipTwo r₀ k hrk i)) hτ'
      rw [liftTwoCycle_apply_skipTwo] at h
      have h' : skipTwo r₀ k hrk (τ i) = σ (skipTwo r₀ k hrk i) := by
        have hτi : e (τ i) = ρsub (e i) := by
          simp only [τ, Equiv.trans_apply, e.apply_symm_apply]
        have hv := congrArg Subtype.val hτi
        change skipTwo r₀ k hrk (τ i) = ρ (skipTwo r₀ k hrk i) at hv
        rw [hv]
        simp only [ρ, Equiv.Perm.mul_apply]
        have hσne1 : σ (skipTwo r₀ k hrk i) ≠ r₀ :=
          fun hc => skipTwo_ne_right hrk i (σ.injective (hc.trans h2.symm))
        have hσne2 : σ (skipTwo r₀ k hrk i) ≠ k :=
          fun hc => skipTwo_ne_left hrk i (σ.injective (hc.trans h1.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hσne1 hσne2]
      exact (skipTwo_strictMono hrk).injective (h.trans h'.symm)
  · rintro ⟨τ, rfl, _⟩
    exact ⟨liftTwoCycle_apply_left hrk τ, liftTwoCycle_apply_right hrk τ⟩

private lemma prod_erase_two_eq_prod_skipTwo {m : ℕ} {r₀ k : Fin (2 * (m + 1))} (hrk : r₀ < k)
    (f : Fin (2 * (m + 1)) → ℂ) :
    ∏ i ∈ (Finset.univ.erase r₀).erase k, f i = ∏ i : Fin (2 * m), f (skipTwo r₀ k hrk i) := by
  symm
  refine Finset.prod_bij (fun i _ => skipTwo r₀ k hrk i) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨skipTwo_ne_right hrk i, skipTwo_ne_left hrk i⟩
  · intro i₁ _ i₂ _ h
    exact (skipTwo_strictMono hrk).injective h
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    refine ⟨(skipTwoEquiv r₀ k hrk).symm ⟨j, hj.2, hj.1⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((skipTwoEquiv r₀ k hrk).apply_symm_apply ⟨j, hj.2, hj.1⟩)
  · intro i _; rfl

/-! ### Section 4: Unified matrix family `Gmat` and its vanishing for `r ≥ 1` -/

private def aboveFin (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun b => r < b.val)

private def Gmat (n r : ℕ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i.val < r ∨ j.val < r then (if i < j then -1 else 1)
    else (x i + x j) / (x i - x j)

private lemma Gmat_eq_Tmat (n : ℕ) (x : Fin n → ℂ) : Gmat n n x = Tmat n := by
  ext i j
  simp only [Gmat, Tmat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma Gmat_update_zero {n r : ℕ} (hr : r < n) (x : Fin n → ℂ)
    (hnonzero : ∀ k : Fin n, r < k.val → x k ≠ 0) :
    Gmat n r (Function.update x ⟨r, hr⟩ 0) = Gmat n (r + 1) x := by
  ext i j
  simp only [Gmat, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [if_neg hij]
    by_cases hlt : i.val < r ∨ j.val < r
    · have hlt' : i.val < r + 1 ∨ j.val < r + 1 := by omega
      rw [if_pos hlt, if_pos hlt']
    · push Not at hlt
      by_cases hi : i = ⟨r, hr⟩
      · have hjne : j ≠ ⟨r, hr⟩ := fun h => hij (hi.trans h.symm)
        have hjgt : r < j.val := by
          have hval : j.val ≠ r := fun h => hjne (Fin.ext h)
          omega
        have hlt' : i.val < r + 1 ∨ j.val < r + 1 := Or.inl (by rw [hi]; dsimp; omega)
        have hijlt : i < j := by rw [hi]; exact hjgt
        rw [if_neg (by omega), if_pos hlt', if_pos hijlt]
        rw [hi, Function.update_self, Function.update_of_ne hjne]
        have hxj : x j ≠ 0 := hnonzero j hjgt
        have hneg : (0 : ℂ) - x j ≠ 0 := by simp [hxj]
        field_simp [hneg]; ring
      · by_cases hj : j = ⟨r, hr⟩
        · have higt : r < i.val := by
            have hval : i.val ≠ r := fun h => hi (Fin.ext h)
            omega
          have hlt' : i.val < r + 1 ∨ j.val < r + 1 := Or.inr (by rw [hj]; dsimp; omega)
          have hijlt : ¬ (i < j) := by rw [hj, Fin.lt_def]; dsimp; omega
          rw [if_neg (by omega), if_pos hlt', if_neg hijlt]
          rw [hj, Function.update_self, Function.update_of_ne hi]
          have hxi : x i ≠ 0 := hnonzero i higt
          have hsub : x i - 0 ≠ 0 := by simp [hxi]
          field_simp [hsub]; ring
        · have hval1 : i.val ≠ r := fun h => hi (Fin.ext h)
          have hval2 : j.val ≠ r := fun h => hj (Fin.ext h)
          have hlt' : ¬ (i.val < r + 1 ∨ j.val < r + 1) := by omega
          rw [if_neg (by omega), if_neg hlt']
          rw [Function.update_of_ne hi, Function.update_of_ne hj]

private lemma Gmat_skipTwo {m r : ℕ} (hr : r < 2 * (m + 1))
    (k : Fin (2 * (m + 1))) (hrk : (⟨r, hr⟩ : Fin (2 * (m + 1))) < k)
    (x : Fin (2 * (m + 1)) → ℂ) (i j : Fin (2 * m)) :
    Gmat (2 * (m + 1)) r x (skipTwo ⟨r, hr⟩ k hrk i) (skipTwo ⟨r, hr⟩ k hrk j) =
      Gmat (2 * m) r (x ∘ skipTwo ⟨r, hr⟩ k hrk) i j := by
  simp only [Gmat, Matrix.of_apply, Function.comp_apply]
  have hinj := (skipTwo_strictMono hrk).injective
  have hmono := skipTwo_strictMono hrk
  have heq : skipTwo ⟨r, hr⟩ k hrk i = skipTwo ⟨r, hr⟩ k hrk j ↔ i = j := hinj.eq_iff
  have hlt : skipTwo ⟨r, hr⟩ k hrk i < skipTwo ⟨r, hr⟩ k hrk j ↔ i < j := hmono.lt_iff_lt
  have hri : (skipTwo ⟨r, hr⟩ k hrk i).val < r ↔ i.val < r := skipTwo_lt_iff hrk i
  have hrj : (skipTwo ⟨r, hr⟩ k hrk j).val < r ↔ j.val < r := skipTwo_lt_iff hrk j
  simp only [heq, hlt, hri, hrj]

private def Qfac {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℂ) (k ℓ : Fin n) : Polynomial ℂ :=
  ∏ b ∈ S, (Polynomial.X - Polynomial.C (x b)) ^
    (2 - (if b = k then 1 else 0) - (if b = ℓ then 1 else 0))

private def rowNum {n : ℕ} (r₀ : Fin n) (x : Fin n → ℂ) (k : Fin n) : Polynomial ℂ :=
  if r₀ < k then Polynomial.X + Polynomial.C (x k) else 1

private def colNum {n : ℕ} (r₀ : Fin n) (x : Fin n → ℂ) (ℓ : Fin n) : Polynomial ℂ :=
  if r₀ < ℓ then -(Polynomial.X + Polynomial.C (x ℓ))
  else if ℓ < r₀ then -1 else 1

private def Gterm {n r : ℕ} (hr : r < n) (x : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) : Polynomial ℂ :=
  if σ ⟨r, hr⟩ = ⟨r, hr⟩ then
    (∏ b ∈ aboveFin n r, (Polynomial.X - Polynomial.C (x b)) ^ 2) *
      Polynomial.C (∏ i ∈ Finset.univ.erase ⟨r, hr⟩, Gmat n r x i (σ i))
  else
    Qfac (aboveFin n r) x (σ ⟨r, hr⟩) (σ⁻¹ ⟨r, hr⟩) *
      rowNum ⟨r, hr⟩ x (σ ⟨r, hr⟩) * colNum ⟨r, hr⟩ x (σ⁻¹ ⟨r, hr⟩) *
      Polynomial.C (∏ i ∈ (Finset.univ.erase ⟨r, hr⟩).erase (σ⁻¹ ⟨r, hr⟩), Gmat n r x i (σ i))

private lemma Qfac_split_left {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℂ)
    {k u : Fin n} (hkS : k ∈ S) (hu : u ≠ k) :
    Qfac S x k u = (Polynomial.X - Polynomial.C (x k)) *
      (∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ (2 - (if b = u then 1 else 0))) := by
  rw [Qfac, ← Finset.mul_prod_erase S _ hkS]
  have h1 : (Polynomial.X - Polynomial.C (x k)) ^
      (2 - (if k = k then 1 else 0) - (if k = u then 1 else 0)) =
      Polynomial.X - Polynomial.C (x k) := by
    simp [hu.symm]
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  have hbk : b ≠ k := Finset.ne_of_mem_erase hb
  simp [hbk]

private lemma Qfac_symm {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℂ) (a b : Fin n) :
    Qfac S x a b = Qfac S x b a := by
  refine Finset.prod_congr rfl fun c _ => ?_
  congr 1; omega

private lemma natDegree_Qfac {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℂ) (k ℓ : Fin n) :
    (Qfac S x k ℓ).natDegree =
      2 * S.card - (if k ∈ S then 1 else 0) - (if ℓ ∈ S then 1 else 0) := by
  have hmon : ∀ b ∈ S,
      ((Polynomial.X - Polynomial.C (x b)) ^
        (2 - (if b = k then 1 else 0) - (if b = ℓ then 1 else 0))).Monic :=
    fun b _ => (Polynomial.monic_X_sub_C (x b)).pow _
  rw [Qfac, Polynomial.natDegree_prod_of_monic S _ hmon]
  have hsum : ∑ b ∈ S, ((Polynomial.X - Polynomial.C (x b)) ^
      (2 - (if b = k then 1 else 0) - (if b = ℓ then 1 else 0))).natDegree =
      ∑ b ∈ S, (2 - (if b = k then 1 else 0) - (if b = ℓ then 1 else 0)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [hsum]
  have hsub : ∀ b ∈ S,
      ((2 - (if b = k then 1 else 0) - (if b = ℓ then 1 else 0) : ℕ) : ℤ) =
        2 - (if b = k then (1 : ℤ) else 0) - (if b = ℓ then (1 : ℤ) else 0) := by
    intro b _
    by_cases h1 : b = k
    · by_cases h2 : b = ℓ
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; norm_num
      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; norm_num
    · by_cases h2 : b = ℓ
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; norm_num
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; norm_num
  have hint : ((∑ b ∈ S, (2 - (if b = k then 1 else 0) - (if b = ℓ then 1 else 0)) : ℕ) : ℤ) =
      2 * (S.card : ℤ) - (if k ∈ S then (1 : ℤ) else 0) - (if ℓ ∈ S then (1 : ℤ) else 0) := by
    rw [Nat.cast_sum, Finset.sum_congr rfl hsub]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq']
    ring
  by_cases h1 : k ∈ S <;> by_cases h2 : ℓ ∈ S
  · have hc : 0 < S.card := Finset.card_pos.mpr ⟨k, h1⟩
    simp only [h1, h2, if_true] at hint ⊢; omega
  · have hc : 0 < S.card := Finset.card_pos.mpr ⟨k, h1⟩
    simp only [h1, h2, if_true, if_false] at hint ⊢; omega
  · have hc : 0 < S.card := Finset.card_pos.mpr ⟨ℓ, h2⟩
    simp only [h1, h2, if_true, if_false] at hint ⊢; omega
  · simp only [h1, h2, if_false] at hint ⊢; omega

private lemma natDegree_Gterm_le {n r : ℕ} (hr : r < n) (x : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (Gterm hr x σ).natDegree ≤ 2 * (aboveFin n r).card := by
  set r₀ : Fin n := ⟨r, hr⟩
  set S : Finset (Fin n) := aboveFin n r
  unfold Gterm
  by_cases hfix : σ r₀ = r₀
  · rw [if_pos hfix]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    rw [Polynomial.natDegree_C, add_zero]
    have hmon : ∀ b ∈ S, ((Polynomial.X - Polynomial.C (x b)) ^ 2).Monic :=
      fun b _ => (Polynomial.monic_X_sub_C (x b)).pow 2
    rw [Polynomial.natDegree_prod_of_monic S _ hmon]
    have hterm : ∀ b ∈ S, ((Polynomial.X - Polynomial.C (x b)) ^ 2).natDegree = 2 := fun b _ => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [if_neg hfix]
    have hd1 : (rowNum r₀ x (σ r₀)).natDegree ≤ if σ r₀ ∈ S then 1 else 0 := by
      simp only [rowNum, S, aboveFin, Finset.mem_filter, Finset.mem_univ, true_and, r₀, Fin.lt_def]
      split_ifs
      · rw [Polynomial.natDegree_X_add_C]
      · simp
    have hd2 : (colNum r₀ x (σ⁻¹ r₀)).natDegree ≤ if σ⁻¹ r₀ ∈ S then 1 else 0 := by
      simp only [colNum, S, aboveFin, Finset.mem_filter, Finset.mem_univ, true_and, r₀, Fin.lt_def]
      split_ifs
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_add_C]
      · simp
      · simp
    have hdQ := natDegree_Qfac S x (σ r₀) (σ⁻¹ r₀)
    have hle1 : (Qfac S x (σ r₀) (σ⁻¹ r₀) * rowNum r₀ x (σ r₀) * colNum r₀ x (σ⁻¹ r₀) *
        Polynomial.C (∏ i ∈ (Finset.univ.erase r₀).erase (σ⁻¹ r₀), Gmat n r x i (σ i))).natDegree ≤
        (Qfac S x (σ r₀) (σ⁻¹ r₀)).natDegree + (rowNum r₀ x (σ r₀)).natDegree +
          (colNum r₀ x (σ⁻¹ r₀)).natDegree := by
      calc _ ≤ (Qfac S x (σ r₀) (σ⁻¹ r₀) * rowNum r₀ x (σ r₀) * colNum r₀ x (σ⁻¹ r₀)).natDegree +
              (Polynomial.C _).natDegree := Polynomial.natDegree_mul_le
        _ = (Qfac S x (σ r₀) (σ⁻¹ r₀) * rowNum r₀ x (σ r₀) * colNum r₀ x (σ⁻¹ r₀)).natDegree := by
              rw [Polynomial.natDegree_C, add_zero]
        _ ≤ (Qfac S x (σ r₀) (σ⁻¹ r₀) * rowNum r₀ x (σ r₀)).natDegree +
              (colNum r₀ x (σ⁻¹ r₀)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (Qfac S x (σ r₀) (σ⁻¹ r₀)).natDegree + (rowNum r₀ x (σ r₀)).natDegree +
              (colNum r₀ x (σ⁻¹ r₀)).natDegree := by
              have := Polynomial.natDegree_mul_le (p := Qfac S x (σ r₀) (σ⁻¹ r₀))
                (q := rowNum r₀ x (σ r₀))
              omega
    have hcard : (if σ r₀ ∈ S then 1 else 0) + (if σ⁻¹ r₀ ∈ S then 1 else 0) ≤ 2 * S.card := by
      by_cases h1 : σ r₀ ∈ S <;> by_cases h2 : σ⁻¹ r₀ ∈ S
      · have : 0 < S.card := Finset.card_pos.mpr ⟨σ r₀, h1⟩
        simp only [h1, h2, if_true]; omega
      · have : 0 < S.card := Finset.card_pos.mpr ⟨σ r₀, h1⟩
        simp only [h1, h2, if_true, if_false]; omega
      · have : 0 < S.card := Finset.card_pos.mpr ⟨σ⁻¹ r₀, h2⟩
        simp only [h1, h2, if_true, if_false]; omega
      · simp only [h1, h2, if_false]; omega
    change (Qfac S x (σ r₀) (σ⁻¹ r₀) * rowNum r₀ x (σ r₀) * colNum r₀ x (σ⁻¹ r₀) *
        Polynomial.C (∏ i ∈ (Finset.univ.erase r₀).erase (σ⁻¹ r₀), Gmat n r x i (σ i))).natDegree ≤
      2 * S.card
    omega

private lemma eval_Qfac_mul_dens {n r : ℕ} (hr : r < n) (x : Fin n → ℂ)
    (k ℓ : Fin n) (t : ℂ) :
    (Qfac (aboveFin n r) x k ℓ).eval t *
        (if (⟨r, hr⟩ : Fin n) < k then t - x k else 1) *
        (if (⟨r, hr⟩ : Fin n) < ℓ then t - x ℓ else 1) =
      ∏ b ∈ aboveFin n r, (t - x b) ^ 2 := by
  set S : Finset (Fin n) := aboveFin n r
  set r₀ : Fin n := ⟨r, hr⟩
  have h1 : (if r₀ < k then t - x k else 1) = ∏ b ∈ S, (t - x b) ^ (if b = k then 1 else 0) := by
    have hterm : ∀ b ∈ S, (t - x b) ^ (if b = k then 1 else 0) = if b = k then t - x k else 1 := by
      intro b _; split_ifs with h <;> simp [h]
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq']
    simp only [S, aboveFin, Finset.mem_filter, Finset.mem_univ, true_and, r₀, Fin.lt_def]
  have h2 : (if r₀ < ℓ then t - x ℓ else 1) = ∏ b ∈ S, (t - x b) ^ (if b = ℓ then 1 else 0) := by
    have hterm : ∀ b ∈ S, (t - x b) ^ (if b = ℓ then 1 else 0) = if b = ℓ then t - x ℓ else 1 := by
      intro b _; split_ifs with h <;> simp [h]
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq']
    simp only [S, aboveFin, Finset.mem_filter, Finset.mem_univ, true_and, r₀, Fin.lt_def]
  rw [Qfac, Polynomial.eval_prod, h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← pow_add, ← pow_add]
  congr 1
  by_cases h1 : b = k
  · by_cases h2 : b = ℓ
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2]
  · by_cases h2 : b = ℓ
    · rw [if_neg h1, if_pos h2]
    · rw [if_neg h1, if_neg h2]

private lemma eval_Gterm {n r : ℕ} (hr : r < n) (x : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) (t : ℂ) (ht : ∀ b : Fin n, r < b.val → t ≠ x b) :
    (Gterm hr x σ).eval t =
      (∏ b ∈ aboveFin n r, (t - x b) ^ 2) *
        ∏ i : Fin n, Gmat n r (Function.update x ⟨r, hr⟩ t) i (σ i) := by
  set r₀ : Fin n := ⟨r, hr⟩
  set S : Finset (Fin n) := aboveFin n r
  set x' := Function.update x r₀ t
  unfold Gterm
  by_cases hfix : σ r₀ = r₀
  · rw [if_pos hfix, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
    congr 1
    · refine Finset.prod_congr rfl fun b _ => by simp
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hdiag : Gmat n r x' r₀ (σ r₀) = 1 := by rw [hfix]; simp [Gmat]
      rw [hdiag, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi_ne : i ≠ r₀ := Finset.ne_of_mem_erase hi
      have hσi_ne : σ i ≠ r₀ := fun h => hi_ne (σ.injective (h.trans hfix.symm))
      simp only [Gmat, Matrix.of_apply, x', Function.update_of_ne hi_ne, Function.update_of_ne hσi_ne]
  · rw [if_neg hfix]
    set k := σ r₀
    set ℓ := σ⁻¹ r₀
    have hk_ne : k ≠ r₀ := hfix
    have hℓ_ne : ℓ ≠ r₀ := fun h => hk_ne (by simpa [k, ℓ] using congrArg σ h.symm)
    have hrow : Gmat n r x' r₀ k = (rowNum r₀ x k).eval t / (if r₀ < k then t - x k else 1) := by
      simp only [Gmat, Matrix.of_apply, if_neg hk_ne.symm, rowNum, x',
        Function.update_self, Function.update_of_ne hk_ne]
      by_cases hlt : r₀ < k
      · have hnot : ¬ (r₀.val < r ∨ k.val < r) := by
          have : r < k.val := hlt; simp [r₀]; omega
        rw [if_neg hnot, if_pos hlt, if_pos hlt]
        simp
      · have hklt : k.val < r := by
          have hne : k.val ≠ r := fun h => hk_ne (Fin.ext h)
          have : ¬ (r < k.val) := hlt
          omega
        have hor : r₀.val < r ∨ k.val < r := Or.inr hklt
        rw [if_pos hor, if_neg hlt, if_neg hlt, if_neg hlt]
        simp
    have hcol : Gmat n r x' ℓ r₀ = (colNum r₀ x ℓ).eval t / (if r₀ < ℓ then t - x ℓ else 1) := by
      simp only [Gmat, Matrix.of_apply, if_neg hℓ_ne, colNum, x',
        Function.update_self, Function.update_of_ne hℓ_ne]
      by_cases hlt : r₀ < ℓ
      · have hnot : ¬ (ℓ.val < r ∨ r₀.val < r) := by
          have : r < ℓ.val := hlt; simp [r₀]; omega
        rw [if_neg hnot, if_pos hlt, if_pos hlt]
        simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        have hne : t - x ℓ ≠ 0 := sub_ne_zero.mpr (ht ℓ hlt)
        have hne' : x ℓ - t ≠ 0 := sub_ne_zero.mpr (ht ℓ hlt).symm
        field_simp [hne, hne']; ring
      · have hℓlt : ℓ < r₀ := by
          have hne : ℓ.val ≠ r := fun h => hℓ_ne (Fin.ext h)
          have : ¬ (r < ℓ.val) := hlt
          simp only [Fin.lt_def, r₀]; omega
        have hor : ℓ.val < r ∨ r₀.val < r := Or.inl hℓlt
        rw [if_pos hor, if_pos hℓlt, if_neg hlt, if_pos hℓlt, if_neg hlt]
        simp
    have hd1 : (if r₀ < k then t - x k else 1) ≠ 0 := by
      split_ifs with h
      · exact sub_ne_zero.mpr (ht k h)
      · exact one_ne_zero
    have hd2 : (if r₀ < ℓ then t - x ℓ else 1) ≠ 0 := by
      split_ifs with h
      · exact sub_ne_zero.mpr (ht ℓ h)
      · exact one_ne_zero
    have hprod_split :
        ∏ i : Fin n, Gmat n r x' i (σ i) =
          Gmat n r x' r₀ k * Gmat n r x' ℓ r₀ *
            ∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Gmat n r x i (σ i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hℓmem : ℓ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hℓ_ne, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase r₀) _ hℓmem]
      have hσℓ : σ ℓ = r₀ := by simp [ℓ]
      rw [hσℓ, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ ℓ := Finset.ne_of_mem_erase hi
      have hi2 : i ≠ r₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hσi : σ i ≠ r₀ := fun h => hi1 (σ.injective (h.trans hσℓ.symm))
      simp only [Gmat, Matrix.of_apply, x', Function.update_of_ne hi2, Function.update_of_ne hσi]
    rw [hprod_split, hrow, hcol]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    have hQ := eval_Qfac_mul_dens hr x k ℓ t
    rw [← hQ]
    field_simp [hd1, hd2]
    simp only [r₀]
    ring

private lemma Gterm_dvd_sq_of_disjoint {n r : ℕ} (hr : r < n) (x : Fin n → ℂ)
    (k : Fin n) (hk : r < k.val) (σ : Equiv.Perm (Fin n))
    (h1 : σ ⟨r, hr⟩ ≠ k) (h2 : σ k ≠ ⟨r, hr⟩) :
    (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ Gterm hr x σ := by
  set r₀ : Fin n := ⟨r, hr⟩
  set S : Finset (Fin n) := aboveFin n r
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  unfold Gterm
  by_cases hfix : σ r₀ = r₀
  · rw [if_pos hfix]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hkS) _
  · rw [if_neg hfix]
    have h3 : σ⁻¹ r₀ ≠ k := fun h => h2 (by simpa using congrArg σ h.symm)
    have hdvdQ : (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ Qfac S x (σ r₀) (σ⁻¹ r₀) := by
      have hmem := Finset.dvd_prod_of_mem
        (fun b => (Polynomial.X - Polynomial.C (x b)) ^
          (2 - (if b = σ r₀ then 1 else 0) - (if b = σ⁻¹ r₀ then 1 else 0))) hkS
      rw [if_neg h1.symm, if_neg h3.symm] at hmem
      exact hmem
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvdQ _) _) _

private lemma Gterm_pair_dvd_sq {n r : ℕ} (hr : r < n) (x : Fin n → ℂ)
    (hinj : Set.InjOn x (aboveFin n r))
    (k : Fin n) (hk : r < k.val) (σ : Equiv.Perm (Fin n))
    (h1 : σ ⟨r, hr⟩ = k) (h2 : σ k ≠ ⟨r, hr⟩) :
    (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣
      (Gterm hr x σ + Gterm hr x (Equiv.swap ⟨r, hr⟩ k * σ * Equiv.swap ⟨r, hr⟩ k)) := by
  set r₀ : Fin n := ⟨r, hr⟩
  set S : Finset (Fin n) := aboveFin n r
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hrk : r₀ < k := hk
  have hrk_ne : r₀ ≠ k := ne_of_lt hrk
  set σ' : Equiv.Perm (Fin n) := Equiv.swap r₀ k * σ * Equiv.swap r₀ k
  set ℓ : Fin n := σ⁻¹ r₀
  set s : Fin n := σ k
  have hℓ_ne_r₀ : ℓ ≠ r₀ := fun h => hrk_ne (by simpa [ℓ, h1] using congrArg σ h)
  have hℓ_ne_k : ℓ ≠ k := fun h => h2 (by simpa [ℓ] using congrArg σ h.symm)
  have hs_ne_r₀ : s ≠ r₀ := h2
  have hs_ne_k : s ≠ k := fun h => hrk_ne.symm (σ.injective (h.trans h1.symm))
  have hσ'_r₀ : σ' r₀ = s := by
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left, s,
      Equiv.swap_apply_of_ne_of_ne hs_ne_r₀ hs_ne_k]
  have hσ'_k : σ' k = r₀ := by
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_right, h1, Equiv.swap_apply_right]
  have hσ'_inv_r₀ : σ'⁻¹ r₀ = k := by
    apply σ'.injective; simp [hσ'_k]
  have hσ'_ℓ : σ' ℓ = k := by
    have hσℓ : σ ℓ = r₀ := by simp [ℓ]
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hℓ_ne_r₀ hℓ_ne_k, hσℓ]
  set Q₁ := ∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ (2 - (if b = ℓ then 1 else 0))
  set Q₂ := ∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ (2 - (if b = s then 1 else 0))
  set F₁ : Polynomial ℂ :=
    Q₁ * rowNum r₀ x k * colNum r₀ x ℓ *
      Polynomial.C (∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Gmat n r x i (σ i))
  set F₂ : Polynomial ℂ :=
    Q₂ * rowNum r₀ x s * colNum r₀ x k *
      Polynomial.C (∏ i ∈ (Finset.univ.erase r₀).erase k, Gmat n r x i (σ' i))
  have hG1 : Gterm hr x σ = (Polynomial.X - Polynomial.C (x k)) * F₁ := by
    unfold Gterm
    rw [if_neg (show σ r₀ ≠ r₀ by rw [h1]; exact hrk_ne.symm)]
    change Qfac S x (σ r₀) ℓ * rowNum r₀ x (σ r₀) * colNum r₀ x ℓ *
        Polynomial.C (∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Gmat n r x i (σ i)) = _
    rw [h1, Qfac_split_left S x hkS hℓ_ne_k]
    simp only [F₁, Q₁]; ring
  have hG2 : Gterm hr x σ' = (Polynomial.X - Polynomial.C (x k)) * F₂ := by
    unfold Gterm
    rw [if_neg (show σ' r₀ ≠ r₀ by rw [hσ'_r₀]; exact hs_ne_r₀)]
    change Qfac S x (σ' r₀) (σ'⁻¹ r₀) * rowNum r₀ x (σ' r₀) * colNum r₀ x (σ'⁻¹ r₀) *
        Polynomial.C (∏ i ∈ (Finset.univ.erase r₀).erase (σ'⁻¹ r₀), Gmat n r x i (σ' i)) = _
    rw [hσ'_r₀, hσ'_inv_r₀, Qfac_symm S x s k, Qfac_split_left S x hkS hs_ne_k]
    simp only [F₂, Q₂]; ring
  rw [hG1, hG2, ← mul_add, sq]
  refine mul_dvd_mul_left _ ?_
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add]
  have hDk : ∀ u : Fin n, u ≠ r₀ → u ≠ k →
      (∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = u then 1 else 0))) *
        (if r₀ < u then x k - x u else 1) =
      ∏ b ∈ S.erase k, (x k - x b) ^ 2 := by
    intro u _ huk
    have hfac : (if r₀ < u then x k - x u else 1) =
        ∏ b ∈ S.erase k, (x k - x b) ^ (if b = u then 1 else 0) := by
      have hterm : ∀ b ∈ S.erase k,
          (x k - x b) ^ (if b = u then 1 else 0) = if b = u then x k - x u else 1 := by
        intro b _; split_ifs with h <;> simp [h]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq']
      simp only [Finset.mem_erase, S, aboveFin, Finset.mem_filter, Finset.mem_univ, true_and, r₀,
        Fin.lt_def, huk, ne_eq, not_false_eq_true, true_and]
    rw [hfac, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← pow_add]; congr 1; split_ifs <;> omega
  have hcol_eval : (colNum r₀ x ℓ).eval (x k) =
      Gmat n r x ℓ k * (if r₀ < ℓ then x k - x ℓ else 1) := by
    simp only [colNum, Gmat, Matrix.of_apply, if_neg hℓ_ne_k]
    by_cases hlt : r₀ < ℓ
    · have hnot : ¬ (ℓ.val < r ∨ k.val < r) := by
        have : r < ℓ.val := hlt; omega
      have hne : x ℓ - x k ≠ 0 := by
        intro h
        have hℓS : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        exact hℓ_ne_k (hinj hℓS hkS (sub_eq_zero.mp h))
      rw [if_pos hlt, if_neg hnot, if_pos hlt]
      simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hne]; ring
    · have hℓlt : ℓ < r₀ := by
        have hne : ℓ.val ≠ r := fun h => hℓ_ne_r₀ (Fin.ext h)
        have : ¬ (r < ℓ.val) := hlt
        simp only [Fin.lt_def, r₀]; omega
      have hℓk : ℓ < k := lt_trans hℓlt hrk
      have hor : ℓ.val < r ∨ k.val < r := Or.inl hℓlt
      rw [if_neg hlt, if_pos hℓlt, if_pos hor, if_pos hℓk, if_neg hlt]
      simp
  have hrow_eval : (rowNum r₀ x s).eval (x k) =
      Gmat n r x k s * (if r₀ < s then x k - x s else 1) := by
    simp only [rowNum, Gmat, Matrix.of_apply, if_neg hs_ne_k.symm]
    by_cases hlt : r₀ < s
    · have hnot : ¬ (k.val < r ∨ s.val < r) := by
        have : r < s.val := hlt; omega
      have hne : x k - x s ≠ 0 := by
        intro h
        have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        exact hs_ne_k.symm (hinj hkS hsS (sub_eq_zero.mp h))
      rw [if_pos hlt, if_neg hnot, if_pos hlt]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hne]
    · have hslt : s < r₀ := by
        have hne : s.val ≠ r := fun h => hs_ne_r₀ (Fin.ext h)
        have : ¬ (r < s.val) := hlt
        simp only [Fin.lt_def, r₀]; omega
      have hks : ¬ (k < s) := not_lt.mpr (le_of_lt (lt_trans hslt hrk))
      have hor : k.val < r ∨ s.val < r := Or.inr hslt
      rw [if_neg hlt, if_pos hor, if_neg hks, if_neg hlt]
      simp
  have hrest_eq :
      ∏ i ∈ ((Finset.univ.erase r₀).erase ℓ).erase k, Gmat n r x i (σ i) =
      ∏ i ∈ ((Finset.univ.erase r₀).erase k).erase ℓ, Gmat n r x i (σ' i) := by
    rw [Finset.erase_right_comm]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_ℓ : i ≠ ℓ := Finset.ne_of_mem_erase hi
    have hi_k : i ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hi_r₀ : i ≠ r₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    have hσi_r₀ : σ i ≠ r₀ := fun h => hi_ℓ (σ.injective (h.trans (by simp [ℓ])))
    have hσi_k : σ i ≠ k := fun h => hi_r₀ (σ.injective (h.trans h1.symm))
    have hσ'i : σ' i = σ i := by
      simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi_r₀ hi_k,
        Equiv.swap_apply_of_ne_of_ne hσi_r₀ hσi_k]
    rw [hσ'i]
  have hprod1 : ∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Gmat n r x i (σ i) =
      Gmat n r x k s * ∏ i ∈ ((Finset.univ.erase r₀).erase ℓ).erase k, Gmat n r x i (σ i) := by
    have hkmem : k ∈ (Finset.univ.erase r₀).erase ℓ :=
      Finset.mem_erase.mpr ⟨hℓ_ne_k.symm, Finset.mem_erase.mpr ⟨hrk_ne.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hkmem]
  have hprod2 : ∏ i ∈ (Finset.univ.erase r₀).erase k, Gmat n r x i (σ' i) =
      Gmat n r x ℓ k * ∏ i ∈ ((Finset.univ.erase r₀).erase k).erase ℓ, Gmat n r x i (σ' i) := by
    have hℓmem : ℓ ∈ (Finset.univ.erase r₀).erase k :=
      Finset.mem_erase.mpr ⟨hℓ_ne_k, Finset.mem_erase.mpr ⟨hℓ_ne_r₀, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hℓmem, hσ'_ℓ]
  have hQ1e : Q₁.eval (x k) = ∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = ℓ then 1 else 0)) := by
    simp only [Q₁, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hQ2e : Q₂.eval (x k) = ∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = s then 1 else 0)) := by
    simp only [Q₂, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hrowk : (rowNum r₀ x k).eval (x k) = x k + x k := by simp [rowNum, hrk]
  have hcolk : (colNum r₀ x k).eval (x k) = -(x k + x k) := by simp [colNum, hrk]
  simp only [F₁, F₂, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hQ1e, hQ2e, hrowk, hcolk, hcol_eval, hrow_eval, hprod1, hprod2, hrest_eq]
  have hD1 := hDk ℓ hℓ_ne_r₀ hℓ_ne_k
  have hD2 := hDk s hs_ne_r₀ hs_ne_k
  set D := ∏ b ∈ S.erase k, (x k - x b) ^ 2
  set R := ∏ i ∈ ((Finset.univ.erase r₀).erase k).erase ℓ, Gmat n r x i (σ' i)
  calc
    (∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = ℓ then 1 else 0))) * (x k + x k) *
        (Gmat n r x ℓ k * (if r₀ < ℓ then x k - x ℓ else 1)) * (Gmat n r x k s * R) +
      (∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = s then 1 else 0))) *
        (Gmat n r x k s * (if r₀ < s then x k - x s else 1)) * (-(x k + x k)) *
        (Gmat n r x ℓ k * R)
        = ((∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = ℓ then 1 else 0))) *
              (if r₀ < ℓ then x k - x ℓ else 1)) *
            ((x k + x k) * Gmat n r x ℓ k * Gmat n r x k s * R) -
          ((∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = s then 1 else 0))) *
              (if r₀ < s then x k - x s else 1)) *
            ((x k + x k) * Gmat n r x ℓ k * Gmat n r x k s * R) := by ring
    _ = D * ((x k + x k) * Gmat n r x ℓ k * Gmat n r x k s * R) -
          D * ((x k + x k) * Gmat n r x ℓ k * Gmat n r x k s * R) := by rw [hD1, hD2]
    _ = 0 := sub_self _

private lemma sum_Gterm_split_at_k {m r : ℕ} (hr : r < 2 * (m + 1)) (x : Fin (2 * (m + 1)) → ℂ)
    (hinj : Set.InjOn x (aboveFin (2 * (m + 1)) r))
    (k : Fin (2 * (m + 1))) (hk : r < k.val) :
    ∃ A : Polynomial ℂ,
      (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Gterm hr x σ) =
        -(∏ b ∈ (aboveFin (2 * (m + 1)) r).erase k,
            (Polynomial.X - Polynomial.C (x b)) ^ 2) *
          (Polynomial.X + Polynomial.C (x k)) ^ 2 *
          Polynomial.C (Gmat (2 * m) r (x ∘ skipTwo ⟨r, hr⟩ k hk)).permanent +
        (Polynomial.X - Polynomial.C (x k)) ^ 2 * A := by
  set r₀ : Fin (2 * (m + 1)) := ⟨r, hr⟩
  set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) r
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hrk : r₀ < k := hk
  have hrk_ne : r₀ ≠ k := ne_of_lt hrk
  set B2 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ = k ∧ σ k = r₀)
  set C1 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ = k ∧ σ k ≠ r₀)
  set C2 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ ≠ k ∧ σ k = r₀)
  set D0 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ ≠ k ∧ σ k ≠ r₀)
  have hpart : ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Gterm hr x σ =
      (∑ σ ∈ B2, Gterm hr x σ) + (∑ σ ∈ C1, Gterm hr x σ + ∑ σ ∈ C2, Gterm hr x σ) +
      ∑ σ ∈ D0, Gterm hr x σ := by
    have hdisj1 : Disjoint B2 C1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hdisj2 : Disjoint (B2 ∪ C1) C2 := Finset.disjoint_left.mpr fun σ h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B2, C1, C2] at h1 h2
      rcases h1 with h1 | h1 <;> exact h2.1 h1.1
    have hdisj3 : Disjoint (B2 ∪ C1 ∪ C2) D0 := Finset.disjoint_left.mpr fun σ h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B2, C1, C2, D0] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · exact h2.1 h1.1
      · exact h2.1 h1.1
      · exact h2.2 h1.2
    have hunion : B2 ∪ C1 ∪ C2 ∪ D0 = Finset.univ := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B2, C1, C2, D0,
        iff_true]
      by_cases h1 : σ r₀ = k <;> by_cases h2 : σ k = r₀ <;> tauto
    rw [← hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    abel
  have hB2 : ∑ σ ∈ B2, Gterm hr x σ =
      -(∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ 2) *
        (Polynomial.X + Polynomial.C (x k)) ^ 2 *
        Polynomial.C (Gmat (2 * m) r (x ∘ skipTwo r₀ k hrk)).permanent := by
    have hbij : ∑ σ ∈ B2, Gterm hr x σ =
        ∑ τ : Equiv.Perm (Fin (2 * m)), Gterm hr x (liftTwoCycle r₀ k hrk τ) := by
      symm
      refine Finset.sum_bij (fun τ _ => liftTwoCycle r₀ k hrk τ) ?_ ?_ ?_ ?_
      · intro τ _
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨liftTwoCycle_apply_left hrk τ, liftTwoCycle_apply_right hrk τ⟩
      · intro τ₁ _ τ₂ _ h
        have h' := (liftTwoCycle_bijective r₀ k hrk (liftTwoCycle r₀ k hrk τ₁)).mp
          ⟨liftTwoCycle_apply_left hrk τ₁, liftTwoCycle_apply_right hrk τ₁⟩
        rcases h' with ⟨τ₀, _, huniq⟩
        exact (huniq τ₁ rfl).trans (huniq τ₂ h.symm).symm
      · intro σ hσ
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rcases ((liftTwoCycle_bijective r₀ k hrk σ).mp hσ) with ⟨τ, hτ, _⟩
        exact ⟨τ, Finset.mem_univ _, hτ⟩
      · intro τ _; rfl
    rw [hbij, permanent_eq_sum_col, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    set σ := liftTwoCycle r₀ k hrk τ
    have hσ1 : σ r₀ = k := liftTwoCycle_apply_left hrk τ
    have hσ2 : σ k = r₀ := liftTwoCycle_apply_right hrk τ
    have hσinv : σ⁻¹ r₀ = k := by apply σ.injective; simp [hσ2]
    unfold Gterm
    rw [if_neg (show σ r₀ ≠ r₀ by rw [hσ1]; exact hrk_ne.symm)]
    change Qfac S x (σ r₀) (σ⁻¹ r₀) * rowNum r₀ x (σ r₀) * colNum r₀ x (σ⁻¹ r₀) *
        Polynomial.C (∏ i ∈ (Finset.univ.erase r₀).erase (σ⁻¹ r₀), Gmat (2 * (m + 1)) r x i (σ i)) = _
    rw [hσ1, hσinv]
    have hQ : Qfac S x k k = ∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ 2 := by
      rw [Qfac, ← Finset.mul_prod_erase S _ hkS]
      simp only [if_true, Nat.sub_self, pow_zero, one_mul]
      refine Finset.prod_congr rfl fun b hb => ?_
      have hbk : b ≠ k := Finset.ne_of_mem_erase hb
      simp [hbk]
    have hrc : rowNum r₀ x k * colNum r₀ x k = -(Polynomial.X + Polynomial.C (x k)) ^ 2 := by
      simp only [rowNum, colNum, if_pos hrk]; ring
    have hprod : ∏ i ∈ (Finset.univ.erase r₀).erase k, Gmat (2 * (m + 1)) r x i (σ i) =
        ∏ i : Fin (2 * m), Gmat (2 * m) r (x ∘ skipTwo r₀ k hrk) i (τ i) := by
      rw [prod_erase_two_eq_prod_skipTwo hrk]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [liftTwoCycle_apply_skipTwo hrk τ i, Gmat_skipTwo hr k hrk x i (τ i)]
    rw [hQ, mul_assoc (∏ b ∈ S.erase k, _), hrc, hprod]
    ring
  have hC : (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣
      (∑ σ ∈ C1, Gterm hr x σ + ∑ σ ∈ C2, Gterm hr x σ) := by
    have hC2_eq : ∑ σ ∈ C2, Gterm hr x σ =
        ∑ σ ∈ C1, Gterm hr x (Equiv.swap r₀ k * σ * Equiv.swap r₀ k) := by
      symm
      refine Finset.sum_bij (fun σ _ => Equiv.swap r₀ k * σ * Equiv.swap r₀ k) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        refine ⟨?_, ?_⟩
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          intro h
          have hσk_ne_k : σ k ≠ k := fun hc => hrk_ne.symm (σ.injective (hc.trans hσ.1.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hσ.2 hσk_ne_k] at h
          exact hσk_ne_k h
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hσ.1]
      · intro σ₁ _ σ₂ _ h
        have := congrArg (fun τ => Equiv.swap r₀ k * τ * Equiv.swap r₀ k) h
        simpa [mul_assoc] using this
      · intro σ hσ
        refine ⟨Equiv.swap r₀ k * σ * Equiv.swap r₀ k, ?_, by simp [mul_assoc]⟩
        simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        refine ⟨?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσ.2]
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          intro h
          have hσr_ne_r : σ r₀ ≠ r₀ := fun hc => hrk_ne (σ.injective (hc.trans hσ.2.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hσr_ne_r hσ.1] at h
          exact hσr_ne_r h
      · intro _ _; rfl
    rw [hC2_eq, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun σ hσ => ?_
    simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact Gterm_pair_dvd_sq hr x hinj k hk σ hσ.1 hσ.2
  have hD0 : (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ ∑ σ ∈ D0, Gterm hr x σ := by
    refine Finset.dvd_sum fun σ hσ => ?_
    simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact Gterm_dvd_sq_of_disjoint hr x k hk σ hσ.1 hσ.2
  rcases dvd_add hC hD0 with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  rw [hpart, hB2, add_assoc, hA]

private lemma per_Gmat_eq_zero :
    ∀ (m : ℕ) (r : ℕ), 1 ≤ r → r ≤ 2 * m →
      ∀ (x : Fin (2 * m) → ℂ),
        Set.InjOn x (Finset.univ.filter (fun b : Fin (2 * m) => r ≤ b.val)) →
        (∀ b : Fin (2 * m), r ≤ b.val → x b ≠ 0) →
        (Gmat (2 * m) r x).permanent = 0
  | 0, r, hr1, hr2, _, _, _ => by omega
  | m + 1, r, hr1, hr2, x, hinj, hne0 => by
    suffices haux : ∀ (d : ℕ) (r : ℕ), 1 ≤ r → r ≤ 2 * (m + 1) → 2 * (m + 1) - r = d →
        ∀ (x : Fin (2 * (m + 1)) → ℂ),
          Set.InjOn x (Finset.univ.filter (fun b : Fin (2 * (m + 1)) => r ≤ b.val)) →
          (∀ b : Fin (2 * (m + 1)), r ≤ b.val → x b ≠ 0) →
          (Gmat (2 * (m + 1)) r x).permanent = 0 from
      haux (2 * (m + 1) - r) r hr1 hr2 rfl x hinj hne0
    intro d
    induction d with
    | zero =>
      intro r _ hr2 hd x _ _
      have hr_eq : r = 2 * (m + 1) := by omega
      subst hr_eq
      rw [Gmat_eq_Tmat]
      exact per_T_even_eq_zero (Nat.succ_pos m)
    | succ d ih_d =>
      intro r hr1 hr2 hd x hinj hne0
      have hrlt : r < 2 * (m + 1) := by omega
      set r₀ : Fin (2 * (m + 1)) := ⟨r, hrlt⟩
      set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) r
      have hinjS : Set.InjOn x S := by
        intro a ha b hb hab
        exact hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp ha).2⟩)
                   (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hb).2⟩) hab
      set P : Polynomial ℂ := ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Gterm hrlt x σ
      have hdegP : P.natDegree ≤ 2 * S.card :=
        le_trans (Polynomial.natDegree_sum_le _ _)
          (Finset.sup_le fun σ _ => natDegree_Gterm_le hrlt x σ)
      have hdvdP : ∀ k ∈ S, (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ P := by
        intro k hkS
        have hk : r < k.val := (Finset.mem_filter.mp hkS).2
        have hrk : r₀ < k := hk
        rcases sum_Gterm_split_at_k hrlt x hinjS k hk with ⟨A, hPeq⟩
        have hsub0 : (Gmat (2 * m) r (x ∘ skipTwo r₀ k hrk)).permanent = 0 := by
          have hr_le_2m : r ≤ 2 * m := by
            have : k.val < 2 * (m + 1) := k.isLt; omega
          refine per_Gmat_eq_zero m r hr1 hr_le_2m (x ∘ skipTwo r₀ k hrk) ?_ ?_
          · intro a ha b hb hab
            have ha' : r ≤ (skipTwo r₀ k hrk a).val := by
              have hnot := (skipTwo_lt_iff hrk a).not
              have hr0v : r₀.val = r := rfl
              have ha0 : r ≤ a.val := (Finset.mem_filter.mp ha).2
              omega
            have hb' : r ≤ (skipTwo r₀ k hrk b).val := by
              have hnot := (skipTwo_lt_iff hrk b).not
              have hr0v : r₀.val = r := rfl
              have hb0 : r ≤ b.val := (Finset.mem_filter.mp hb).2
              omega
            have hseq := hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩)
                              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩) hab
            exact (skipTwo_strictMono hrk).injective hseq
          · intro b hb
            have hb' : r ≤ (skipTwo r₀ k hrk b).val := by
              have hnot := (skipTwo_lt_iff hrk b).not
              have hr0v : r₀.val = r := rfl
              omega
            exact hne0 _ hb'
        change (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣
          ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Gterm hrlt x σ
        rw [hPeq, hsub0, map_zero, mul_zero, zero_add]
        exact dvd_mul_right _ _
      rcases poly_eq_const_mul_sq_prod S x hinjS P hdegP hdvdP with ⟨c, hPc⟩
      have hP0 : P.eval 0 =
          (∏ b ∈ S, (0 - x b) ^ 2) * (Gmat (2 * (m + 1)) (r + 1) x).permanent := by
        simp only [P, Polynomial.eval_finsetSum]
        rw [permanent_eq_sum_col, Finset.mul_sum,
          ← Gmat_update_zero hrlt x (fun b hb => hne0 b (le_of_lt hb))]
        refine Finset.sum_congr rfl fun σ _ =>
          eval_Gterm hrlt x σ 0 (fun b hb => (hne0 b (le_of_lt hb)).symm)
      have hnext0 : (Gmat (2 * (m + 1)) (r + 1) x).permanent = 0 := by
        refine ih_d (r + 1) (by omega) (by omega) (by omega) x ?_ ?_
        · intro a ha b hb hab
          exact hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp ha).2; omega⟩)
                     (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hb).2; omega⟩) hab
        · intro b hb; exact hne0 b (by omega)
      have hc0 : c = 0 := by
        have hQ0 : ∏ b ∈ S, (0 - x b) ^ 2 ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun b hb =>
            pow_ne_zero 2 (by simp [hne0 b (le_of_lt (Finset.mem_filter.mp hb).2)])
        have hev := congrArg (Polynomial.eval 0) hPc
        rw [hP0, hnext0, mul_zero, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod] at hev
        have hQ0' : ∏ b ∈ S, ((Polynomial.X - Polynomial.C (x b)) ^ 2).eval 0 =
            ∏ b ∈ S, (0 - x b) ^ 2 := Finset.prod_congr rfl fun b _ => by simp
        rw [hQ0'] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_right hQ0
      have hPr : P.eval (x r₀) =
          (∏ b ∈ S, (x r₀ - x b) ^ 2) * (Gmat (2 * (m + 1)) r x).permanent := by
        simp only [P, Polynomial.eval_finsetSum]
        rw [permanent_eq_sum_col, Finset.mul_sum]
        have hupd : Function.update x r₀ (x r₀) = x := Function.update_eq_self r₀ x
        have htx : ∀ b : Fin (2 * (m + 1)), r < b.val → x r₀ ≠ x b := by
          intro b hb heq
          have hr₀b := hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl r⟩)
                            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hb⟩) heq
          have : r₀.val = b.val := congrArg Fin.val hr₀b
          simp only [r₀] at this; omega
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [eval_Gterm hrlt x σ (x r₀) htx, hupd]
      have hQr : ∏ b ∈ S, (x r₀ - x b) ^ 2 ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun b hb => pow_ne_zero 2 (sub_ne_zero.mpr ?_)
        intro heq
        have hbgt : r < b.val := (Finset.mem_filter.mp hb).2
        have hr₀b := hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl r⟩)
                          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hbgt⟩) heq
        have : r₀.val = b.val := congrArg Fin.val hr₀b
        simp only [r₀] at this; omega
      have hev := congrArg (Polynomial.eval (x r₀)) hPc
      rw [hc0, map_zero, zero_mul, Polynomial.eval_zero, hPr] at hev
      exact (mul_eq_zero.mp hev).resolve_left hQr

/-! ### Section 5: The She-Sun-Xia permanent-to-determinant identity -/

private def Cmat (n : ℕ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then 0 else (x i - x j)⁻¹

private lemma Cmat_skipTwo {m : ℕ} (k : Fin (2 * (m + 1))) (hk : (0 : Fin (2 * (m + 1))) < k)
    (x : Fin (2 * (m + 1)) → ℂ) (i j : Fin (2 * m)) :
    Cmat (2 * (m + 1)) x (skipTwo 0 k hk i) (skipTwo 0 k hk j) =
      Cmat (2 * m) (x ∘ skipTwo 0 k hk) i j := by
  simp only [Cmat, Matrix.of_apply, Function.comp_apply, (skipTwo_strictMono hk).injective.eq_iff]

private def Rterm {m : ℕ} (x : Fin (2 * (m + 1)) → ℂ)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) : Polynomial ℂ :=
  if σ 0 = 0 then 0
  else
    Polynomial.C ((-4 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.univ.erase (0 : Fin (2 * (m + 1))), x i) *
        (Equiv.Perm.sign σ : ℂ) *
        (∏ i ∈ (Finset.univ.erase (0 : Fin (2 * (m + 1)))).erase (σ⁻¹ 0),
          Cmat (2 * (m + 1)) x i (σ i))) *
      (-Polynomial.X) * Qfac (aboveFin (2 * (m + 1)) 0) x (σ 0) (σ⁻¹ 0)

private lemma natDegree_Rterm_le {m : ℕ} (x : Fin (2 * (m + 1)) → ℂ)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    (Rterm x σ).natDegree ≤ 2 * (aboveFin (2 * (m + 1)) 0).card := by
  set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) 0
  unfold Rterm
  by_cases hfix : σ 0 = 0
  · rw [if_pos hfix]; simp
  · rw [if_neg hfix]
    have h1 : σ 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.pos_of_ne_zero (fun h : (σ 0).val = 0 => hfix (Fin.ext h))⟩
    have h2 : σ⁻¹ 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.pos_of_ne_zero (fun h : (σ⁻¹ 0).val = 0 => hfix (by
        have h0 : σ⁻¹ 0 = 0 := Fin.ext h
        simpa using (congrArg σ h0).symm))⟩
    have hdQ := natDegree_Qfac S x (σ 0) (σ⁻¹ 0)
    simp only [h1, h2, if_true] at hdQ
    set coeffC : ℂ := (-4 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.univ.erase (0 : Fin (2 * (m + 1))), x i) *
      (Equiv.Perm.sign σ : ℂ) *
      (∏ i ∈ (Finset.univ.erase (0 : Fin (2 * (m + 1)))).erase (σ⁻¹ 0),
        Cmat (2 * (m + 1)) x i (σ i))
    change (Polynomial.C coeffC * (-Polynomial.X) * Qfac S x (σ 0) (σ⁻¹ 0)).natDegree ≤ 2 * S.card
    have hle : (Polynomial.C coeffC * (-Polynomial.X) * Qfac S x (σ 0) (σ⁻¹ 0)).natDegree ≤
        (Polynomial.C coeffC).natDegree + (-(Polynomial.X : Polynomial ℂ)).natDegree +
          (Qfac S x (σ 0) (σ⁻¹ 0)).natDegree := by
      calc _ ≤ (Polynomial.C coeffC * (-Polynomial.X)).natDegree +
              (Qfac S x (σ 0) (σ⁻¹ 0)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C coeffC).natDegree + (-(Polynomial.X : Polynomial ℂ)).natDegree +
              (Qfac S x (σ 0) (σ⁻¹ 0)).natDegree := by
              have := Polynomial.natDegree_mul_le (p := Polynomial.C coeffC)
                (q := -(Polynomial.X : Polynomial ℂ))
              omega
    rw [Polynomial.natDegree_C, Polynomial.natDegree_neg, Polynomial.natDegree_X] at hle
    have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨σ 0, h1⟩
    omega

private lemma eval_Rterm {m : ℕ} (x : Fin (2 * (m + 1)) → ℂ)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) (t : ℂ)
    (ht : ∀ b : Fin (2 * (m + 1)), 0 < b.val → t ≠ x b) :
    (Rterm x σ).eval t =
      (∏ b ∈ aboveFin (2 * (m + 1)) 0, (t - x b) ^ 2) *
        ((-4 : ℂ) ^ (m + 1) * (∏ i : Fin (2 * (m + 1)), Function.update x 0 t i) *
          (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin (2 * (m + 1)), Cmat (2 * (m + 1)) (Function.update x 0 t) i (σ i)) := by
  set r₀ : Fin (2 * (m + 1)) := 0
  set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) 0
  set x' := Function.update x r₀ t
  unfold Rterm
  by_cases hfix : σ r₀ = r₀
  · rw [if_pos hfix, Polynomial.eval_zero]
    have hzero : ∏ i : Fin (2 * (m + 1)), Cmat (2 * (m + 1)) x' i (σ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [Cmat, hfix])
    rw [hzero, mul_zero, mul_zero]
  · rw [if_neg hfix]
    set k := σ r₀
    set ℓ := σ⁻¹ r₀
    have hk_ne : k ≠ r₀ := hfix
    have hℓ_ne : ℓ ≠ r₀ := fun h => hk_ne (by simpa [k, ℓ] using (congrArg σ h).symm)
    have hk_pos : (⟨0, Nat.succ_pos _⟩ : Fin (2 * (m + 1))) < k :=
      Nat.pos_of_ne_zero fun h => hk_ne (Fin.ext h)
    have hℓ_pos : (⟨0, Nat.succ_pos _⟩ : Fin (2 * (m + 1))) < ℓ :=
      Nat.pos_of_ne_zero fun h => hℓ_ne (Fin.ext h)
    have hprodx : ∏ i : Fin (2 * (m + 1)), x' i = t * ∏ i ∈ Finset.univ.erase r₀, x i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      simp only [x', Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    have hprodC : ∏ i : Fin (2 * (m + 1)), Cmat (2 * (m + 1)) x' i (σ i) =
        (t - x k)⁻¹ * (x ℓ - t)⁻¹ *
          ∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Cmat (2 * (m + 1)) x i (σ i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hℓmem : ℓ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hℓ_ne, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase r₀) _ hℓmem]
      have hσℓ : σ ℓ = r₀ := by simp [ℓ]
      rw [hσℓ, ← mul_assoc]
      congr 1
      · change Cmat (2 * (m + 1)) x' r₀ k * Cmat (2 * (m + 1)) x' ℓ r₀ = _
        simp only [Cmat, Matrix.of_apply, if_neg hk_ne.symm, if_neg hℓ_ne, x',
          Function.update_self, Function.update_of_ne hk_ne, Function.update_of_ne hℓ_ne]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi1 : i ≠ ℓ := Finset.ne_of_mem_erase hi
        have hi2 : i ≠ r₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have hσi : σ i ≠ r₀ := fun h => hi1 (σ.injective (h.trans hσℓ.symm))
        simp [Cmat, x', Function.update_of_ne hi2, Function.update_of_ne hσi]
    have hQ := eval_Qfac_mul_dens (by omega : 0 < 2 * (m + 1)) x k ℓ t
    rw [if_pos hk_pos, if_pos hℓ_pos] at hQ
    have htk : t - x k ≠ 0 := sub_ne_zero.mpr (ht k hk_pos)
    have htℓ : t - x ℓ ≠ 0 := sub_ne_zero.mpr (ht ℓ hℓ_pos)
    have hℓt : x ℓ - t ≠ 0 := sub_ne_zero.mpr (ht ℓ hℓ_pos).symm
    rw [hprodx, hprodC, ← hQ]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
    field_simp [htk, htℓ, hℓt]; ring

private lemma Rterm_dvd_sq_of_disjoint {m : ℕ} (x : Fin (2 * (m + 1)) → ℂ)
    (k : Fin (2 * (m + 1))) (hk : 0 < k.val) (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (h1 : σ 0 ≠ k) (h2 : σ k ≠ 0) :
    (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ Rterm x σ := by
  set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) 0
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  unfold Rterm
  by_cases hfix : σ 0 = 0
  · rw [if_pos hfix]; exact dvd_zero _
  · rw [if_neg hfix]
    have h3 : σ⁻¹ 0 ≠ k := fun h => h2 (by simpa using (congrArg σ h).symm)
    have hdvdQ : (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ Qfac S x (σ 0) (σ⁻¹ 0) := by
      have hmem := Finset.dvd_prod_of_mem
        (fun b => (Polynomial.X - Polynomial.C (x b)) ^
          (2 - (if b = σ 0 then 1 else 0) - (if b = σ⁻¹ 0 then 1 else 0))) hkS
      rw [if_neg h1.symm, if_neg h3.symm] at hmem
      exact hmem
    exact dvd_mul_of_dvd_right hdvdQ _

private lemma Rterm_pair_dvd_sq {m : ℕ} (x : Fin (2 * (m + 1)) → ℂ)
    (hinj : Function.Injective x)
    (k : Fin (2 * (m + 1))) (hk : 0 < k.val) (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (h1 : σ 0 = k) (h2 : σ k ≠ 0) :
    (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣
      (Rterm x σ + Rterm x (Equiv.swap 0 k * σ * Equiv.swap 0 k)) := by
  set r₀ : Fin (2 * (m + 1)) := 0
  set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) 0
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hrk_ne : r₀ ≠ k := ne_of_lt hk
  set σ' : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap r₀ k * σ * Equiv.swap r₀ k
  set ℓ : Fin (2 * (m + 1)) := σ⁻¹ r₀
  set s : Fin (2 * (m + 1)) := σ k
  have hℓ_ne_r₀ : ℓ ≠ r₀ := fun h => hrk_ne (by simpa [ℓ, h1] using congrArg σ h)
  have hℓ_ne_k : ℓ ≠ k := fun h => h2 (by simpa [ℓ] using (congrArg σ h).symm)
  have hs_ne_r₀ : s ≠ r₀ := h2
  have hs_ne_k : s ≠ k := fun h => hrk_ne.symm (σ.injective (h.trans h1.symm))
  have hσ'_r₀ : σ' r₀ = s := by
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left, s,
      Equiv.swap_apply_of_ne_of_ne hs_ne_r₀ hs_ne_k]
  have hσ'_k : σ' k = r₀ := by
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_right, h1, Equiv.swap_apply_right]
  have hσ'_inv_r₀ : σ'⁻¹ r₀ = k := by
    apply σ'.injective; simp [hσ'_k]
  have hσ'_ℓ : σ' ℓ = k := by
    have hσℓ : σ ℓ = r₀ := by simp [ℓ]
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hℓ_ne_r₀ hℓ_ne_k, hσℓ]
  have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    simp [σ', map_mul, Equiv.Perm.sign_swap hrk_ne]
  set Q₁ := ∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ (2 - (if b = ℓ then 1 else 0))
  set Q₂ := ∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ (2 - (if b = s then 1 else 0))
  set c₀ : ℂ := (-4 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.univ.erase r₀, x i) * (Equiv.Perm.sign σ : ℂ)
  set F₁ : Polynomial ℂ :=
    Polynomial.C (c₀ * ∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Cmat (2 * (m + 1)) x i (σ i)) *
      (-Polynomial.X) * Q₁
  set F₂ : Polynomial ℂ :=
    Polynomial.C (c₀ * ∏ i ∈ (Finset.univ.erase r₀).erase k, Cmat (2 * (m + 1)) x i (σ' i)) *
      (-Polynomial.X) * Q₂
  have hR1 : Rterm x σ = (Polynomial.X - Polynomial.C (x k)) * F₁ := by
    unfold Rterm
    rw [if_neg (show σ r₀ ≠ r₀ by rw [h1]; exact hrk_ne.symm)]
    change Polynomial.C (c₀ * ∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Cmat (2 * (m + 1)) x i (σ i)) *
        (-Polynomial.X) * Qfac S x (σ r₀) ℓ = _
    rw [h1, Qfac_split_left S x hkS hℓ_ne_k]
    simp only [F₁, Q₁]; ring
  have hR2 : Rterm x σ' = (Polynomial.X - Polynomial.C (x k)) * F₂ := by
    unfold Rterm
    rw [if_neg (show σ' r₀ ≠ r₀ by rw [hσ'_r₀]; exact hs_ne_r₀)]
    change Polynomial.C (((-4 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.univ.erase r₀, x i) *
        (Equiv.Perm.sign σ' : ℂ)) *
        ∏ i ∈ (Finset.univ.erase r₀).erase (σ'⁻¹ r₀), Cmat (2 * (m + 1)) x i (σ' i)) *
        (-Polynomial.X) * Qfac S x (σ' r₀) (σ'⁻¹ r₀) = _
    rw [hsign, hσ'_r₀, hσ'_inv_r₀, Qfac_symm S x s k, Qfac_split_left S x hkS hs_ne_k]
    simp only [F₂, Q₂, c₀]; ring
  rw [hR1, hR2, ← mul_add, sq]
  refine mul_dvd_mul_left _ ?_
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add]
  have hDk : ∀ u : Fin (2 * (m + 1)), u ≠ r₀ → u ≠ k →
      (∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = u then 1 else 0))) * (x k - x u) =
      ∏ b ∈ S.erase k, (x k - x b) ^ 2 := by
    intro u hu0 huk
    have huS : u ∈ S.erase k := Finset.mem_erase.mpr
      ⟨huk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero fun h => hu0 (Fin.ext h)⟩⟩
    have hfac : x k - x u = ∏ b ∈ S.erase k, (x k - x b) ^ (if b = u then 1 else 0) := by
      have hterm : ∀ b ∈ S.erase k,
          (x k - x b) ^ (if b = u then 1 else 0) = if b = u then x k - x u else 1 := by
        intro b _; split_ifs with h <;> simp [h]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq', if_pos huS]
    rw [hfac, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← pow_add]; congr 1; split_ifs <;> omega
  have hrest_eq :
      ∏ i ∈ ((Finset.univ.erase r₀).erase ℓ).erase k, Cmat (2 * (m + 1)) x i (σ i) =
      ∏ i ∈ ((Finset.univ.erase r₀).erase k).erase ℓ, Cmat (2 * (m + 1)) x i (σ' i) := by
    rw [Finset.erase_right_comm]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_ℓ : i ≠ ℓ := Finset.ne_of_mem_erase hi
    have hi_k : i ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hi_r₀ : i ≠ r₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    have hσi_r₀ : σ i ≠ r₀ := fun h => hi_ℓ (σ.injective (h.trans (by simp [ℓ])))
    have hσi_k : σ i ≠ k := fun h => hi_r₀ (σ.injective (h.trans h1.symm))
    have hσ'i : σ' i = σ i := by
      simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi_r₀ hi_k,
        Equiv.swap_apply_of_ne_of_ne hσi_r₀ hσi_k]
    rw [hσ'i]
  have hprod1 : ∏ i ∈ (Finset.univ.erase r₀).erase ℓ, Cmat (2 * (m + 1)) x i (σ i) =
      (x k - x s)⁻¹ * ∏ i ∈ ((Finset.univ.erase r₀).erase ℓ).erase k, Cmat (2 * (m + 1)) x i (σ i) := by
    have hkmem : k ∈ (Finset.univ.erase r₀).erase ℓ :=
      Finset.mem_erase.mpr ⟨hℓ_ne_k.symm, Finset.mem_erase.mpr ⟨hrk_ne.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hkmem]
    simp [Cmat, hs_ne_k.symm, s]
  have hprod2 : ∏ i ∈ (Finset.univ.erase r₀).erase k, Cmat (2 * (m + 1)) x i (σ' i) =
      (x ℓ - x k)⁻¹ * ∏ i ∈ ((Finset.univ.erase r₀).erase k).erase ℓ, Cmat (2 * (m + 1)) x i (σ' i) := by
    have hℓmem : ℓ ∈ (Finset.univ.erase r₀).erase k :=
      Finset.mem_erase.mpr ⟨hℓ_ne_k, Finset.mem_erase.mpr ⟨hℓ_ne_r₀, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hℓmem, hσ'_ℓ]
    simp [Cmat, hℓ_ne_k]
  have hQ1e : Q₁.eval (x k) = ∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = ℓ then 1 else 0)) := by
    simp only [Q₁, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hQ2e : Q₂.eval (x k) = ∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = s then 1 else 0)) := by
    simp only [Q₂, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hks_ne : x k - x s ≠ 0 := sub_ne_zero.mpr (fun h => hs_ne_k.symm (hinj h))
  have hkℓ_ne : x k - x ℓ ≠ 0 := sub_ne_zero.mpr (fun h => hℓ_ne_k.symm (hinj h))
  have hℓk_ne : x ℓ - x k ≠ 0 := sub_ne_zero.mpr (fun h => hℓ_ne_k (hinj h))
  have hD1 := hDk ℓ hℓ_ne_r₀ hℓ_ne_k
  have hD2 := hDk s hs_ne_r₀ hs_ne_k
  simp only [F₁, F₂, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
  rw [hQ1e, hQ2e, hprod1, hprod2, hrest_eq]
  set D := ∏ b ∈ S.erase k, (x k - x b) ^ 2
  set R := ∏ i ∈ ((Finset.univ.erase r₀).erase k).erase ℓ, Cmat (2 * (m + 1)) x i (σ' i)
  have hQ1v : ∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = ℓ then 1 else 0)) = D / (x k - x ℓ) :=
    eq_div_of_mul_eq hkℓ_ne hD1
  have hQ2v : ∏ b ∈ S.erase k, (x k - x b) ^ (2 - (if b = s then 1 else 0)) = D / (x k - x s) :=
    eq_div_of_mul_eq hks_ne hD2
  rw [hQ1v, hQ2v]
  field_simp [hks_ne, hkℓ_ne, hℓk_ne]; ring

private lemma sum_Rterm_split_at_k {m : ℕ} (x : Fin (2 * (m + 1)) → ℂ)
    (hinj : Function.Injective x) (k : Fin (2 * (m + 1))) (hk : 0 < k.val) :
    ∃ A : Polynomial ℂ,
      (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Rterm x σ) =
        (-4 : ℂ) • (Polynomial.C (x k) * Polynomial.X) *
          (∏ b ∈ (aboveFin (2 * (m + 1)) 0).erase k,
            (Polynomial.X - Polynomial.C (x b)) ^ 2) *
          Polynomial.C ((-4 : ℂ) ^ m * (∏ i : Fin (2 * m), x (skipTwo 0 k hk i)) *
            (Cmat (2 * m) (x ∘ skipTwo 0 k hk)).det) +
        (Polynomial.X - Polynomial.C (x k)) ^ 2 * A := by
  set r₀ : Fin (2 * (m + 1)) := 0
  set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) 0
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hrk : r₀ < k := hk
  have hrk_ne : r₀ ≠ k := ne_of_lt hrk
  set B2 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ = k ∧ σ k = r₀)
  set C1 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ = k ∧ σ k ≠ r₀)
  set C2 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ ≠ k ∧ σ k = r₀)
  set D0 : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.filter (fun σ => σ r₀ ≠ k ∧ σ k ≠ r₀)
  have hpart : ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Rterm x σ =
      (∑ σ ∈ B2, Rterm x σ) + (∑ σ ∈ C1, Rterm x σ + ∑ σ ∈ C2, Rterm x σ) +
      ∑ σ ∈ D0, Rterm x σ := by
    have hdisj1 : Disjoint B2 C1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hdisj2 : Disjoint (B2 ∪ C1) C2 := Finset.disjoint_left.mpr fun σ h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B2, C1, C2] at h1 h2
      rcases h1 with h1 | h1 <;> exact h2.1 h1.1
    have hdisj3 : Disjoint (B2 ∪ C1 ∪ C2) D0 := Finset.disjoint_left.mpr fun σ h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B2, C1, C2, D0] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · exact h2.1 h1.1
      · exact h2.1 h1.1
      · exact h2.2 h1.2
    have hunion : B2 ∪ C1 ∪ C2 ∪ D0 = Finset.univ := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B2, C1, C2, D0,
        iff_true]
      by_cases h1 : σ r₀ = k <;> by_cases h2 : σ k = r₀ <;> tauto
    rw [← hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    abel
  have hB2 : ∑ σ ∈ B2, Rterm x σ =
      (-4 : ℂ) • (Polynomial.C (x k) * Polynomial.X) *
        (∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ 2) *
        Polynomial.C ((-4 : ℂ) ^ m * (∏ i : Fin (2 * m), x (skipTwo r₀ k hrk i)) *
          (Cmat (2 * m) (x ∘ skipTwo r₀ k hrk)).det) := by
    have hbij : ∑ σ ∈ B2, Rterm x σ =
        ∑ τ : Equiv.Perm (Fin (2 * m)), Rterm x (liftTwoCycle r₀ k hrk τ) := by
      symm
      refine Finset.sum_bij (fun τ _ => liftTwoCycle r₀ k hrk τ) ?_ ?_ ?_ ?_
      · intro τ _
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨liftTwoCycle_apply_left hrk τ, liftTwoCycle_apply_right hrk τ⟩
      · intro τ₁ _ τ₂ _ h
        have h' := (liftTwoCycle_bijective r₀ k hrk (liftTwoCycle r₀ k hrk τ₁)).mp
          ⟨liftTwoCycle_apply_left hrk τ₁, liftTwoCycle_apply_right hrk τ₁⟩
        rcases h' with ⟨τ₀, _, huniq⟩
        exact (huniq τ₁ rfl).trans (huniq τ₂ h.symm).symm
      · intro σ hσ
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rcases ((liftTwoCycle_bijective r₀ k hrk σ).mp hσ) with ⟨τ, hτ, _⟩
        exact ⟨τ, Finset.mem_univ _, hτ⟩
      · intro τ _; rfl
    rw [hbij, det_eq_sum_col, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    set σ := liftTwoCycle r₀ k hrk τ
    have hσ1 : σ r₀ = k := liftTwoCycle_apply_left hrk τ
    have hσ2 : σ k = r₀ := liftTwoCycle_apply_right hrk τ
    have hσinv : σ⁻¹ r₀ = k := by apply σ.injective; simp [hσ2]
    have hsign : (Equiv.Perm.sign σ : ℂ) = -(Equiv.Perm.sign τ : ℂ) := by
      rw [sign_liftTwoCycle hrk τ]; simp
    have hQ : Qfac S x k k = ∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ 2 := by
      rw [Qfac, ← Finset.mul_prod_erase S _ hkS]
      simp only [if_true, Nat.sub_self, pow_zero, one_mul]
      refine Finset.prod_congr rfl fun b hb => ?_
      have hbk : b ≠ k := Finset.ne_of_mem_erase hb
      simp [hbk]
    have hprodx : ∏ i ∈ Finset.univ.erase r₀, x i =
        x k * ∏ i : Fin (2 * m), x (skipTwo r₀ k hrk i) := by
      have hkmem : k ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hrk_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hkmem, prod_erase_two_eq_prod_skipTwo hrk]
    have hprodC : ∏ i ∈ (Finset.univ.erase r₀).erase k, Cmat (2 * (m + 1)) x i (σ i) =
        ∏ i : Fin (2 * m), Cmat (2 * m) (x ∘ skipTwo r₀ k hrk) i (τ i) := by
      rw [prod_erase_two_eq_prod_skipTwo hrk]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [liftTwoCycle_apply_skipTwo hrk τ i, Cmat_skipTwo k hrk x i (τ i)]
    unfold Rterm
    rw [if_neg (show σ r₀ ≠ r₀ by rw [hσ1]; exact hrk_ne.symm)]
    change Polynomial.C ((-4 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.univ.erase r₀, x i) *
        (Equiv.Perm.sign σ : ℂ) *
        ∏ i ∈ (Finset.univ.erase r₀).erase (σ⁻¹ r₀), Cmat (2 * (m + 1)) x i (σ i)) *
        (-Polynomial.X) * Qfac S x (σ r₀) (σ⁻¹ r₀) = _
    rw [hσ1, hσinv, hsign, hQ, hprodx, hprodC, pow_succ']
    simp only [Polynomial.smul_eq_C_mul, map_mul, map_neg]
    ring
  have hC : (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣
      (∑ σ ∈ C1, Rterm x σ + ∑ σ ∈ C2, Rterm x σ) := by
    have hC2_eq : ∑ σ ∈ C2, Rterm x σ =
        ∑ σ ∈ C1, Rterm x (Equiv.swap r₀ k * σ * Equiv.swap r₀ k) := by
      symm
      refine Finset.sum_bij (fun σ _ => Equiv.swap r₀ k * σ * Equiv.swap r₀ k) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        refine ⟨?_, ?_⟩
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          intro h
          have hσk_ne_k : σ k ≠ k := fun hc => hrk_ne.symm (σ.injective (hc.trans hσ.1.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hσ.2 hσk_ne_k] at h
          exact hσk_ne_k h
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hσ.1]
      · intro σ₁ _ σ₂ _ h
        have := congrArg (fun τ => Equiv.swap r₀ k * τ * Equiv.swap r₀ k) h
        simpa [mul_assoc] using this
      · intro σ hσ
        refine ⟨Equiv.swap r₀ k * σ * Equiv.swap r₀ k, ?_, by simp [mul_assoc]⟩
        simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        refine ⟨?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσ.2]
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          intro h
          have hσr_ne_r : σ r₀ ≠ r₀ := fun hc => hrk_ne (σ.injective (hc.trans hσ.2.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hσr_ne_r hσ.1] at h
          exact hσr_ne_r h
      · intro _ _; rfl
    rw [hC2_eq, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun σ hσ => ?_
    simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact Rterm_pair_dvd_sq x hinj k hk σ hσ.1 hσ.2
  have hD0 : (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ ∑ σ ∈ D0, Rterm x σ := by
    refine Finset.dvd_sum fun σ hσ => ?_
    simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact Rterm_dvd_sq_of_disjoint x k hk σ hσ.1 hσ.2
  rcases dvd_add hC hD0 with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  rw [hpart, hB2, add_assoc, hA]

private lemma per_G0_eq_det_Cmat :
    ∀ (m : ℕ) (x : Fin (2 * m) → ℂ),
      Function.Injective x → (∀ i, x i ≠ 0) →
      (Gmat (2 * m) 0 x).permanent =
        (-4 : ℂ) ^ m * (∏ i : Fin (2 * m), x i) * (Cmat (2 * m) x).det
  | 0, x, _, _ => by
    simp [Matrix.permanent, Matrix.det_apply']
  | m + 1, x, hinj, hne0 => by
    have h0lt : 0 < 2 * (m + 1) := Nat.succ_pos _
    set r₀ : Fin (2 * (m + 1)) := ⟨0, h0lt⟩
    have hr₀0 : r₀ = 0 := rfl
    set S : Finset (Fin (2 * (m + 1))) := aboveFin (2 * (m + 1)) 0
    have hinjS : Set.InjOn x S := fun a _ b _ h => hinj h
    set P_G : Polynomial ℂ := ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Gterm h0lt x σ
    set P_R : Polynomial ℂ := ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Rterm x σ
    set P : Polynomial ℂ := P_G - P_R
    have hdegG : P_G.natDegree ≤ 2 * S.card :=
      le_trans (Polynomial.natDegree_sum_le _ _)
        (Finset.sup_le fun σ _ => natDegree_Gterm_le h0lt x σ)
    have hdegR : P_R.natDegree ≤ 2 * S.card :=
      le_trans (Polynomial.natDegree_sum_le _ _)
        (Finset.sup_le fun σ _ => natDegree_Rterm_le x σ)
    have hdegP : P.natDegree ≤ 2 * S.card :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdegG hdegR)
    have hdvdP : ∀ k ∈ S, (Polynomial.X - Polynomial.C (x k)) ^ 2 ∣ P := by
      intro k hkS
      have hk : 0 < k.val := (Finset.mem_filter.mp hkS).2
      have hrk : r₀ < k := hk
      rcases sum_Gterm_split_at_k h0lt x hinjS k hk with ⟨A₁, hGeq⟩
      rcases sum_Rterm_split_at_k x hinj k hk with ⟨A₂, hReq⟩
      have hsub := per_G0_eq_det_Cmat m (x ∘ skipTwo r₀ k hrk)
        (hinj.comp (skipTwo_strictMono hrk).injective)
        (fun i => hne0 _)
      set Qrest := ∏ b ∈ S.erase k, (Polynomial.X - Polynomial.C (x b)) ^ 2
      set val := (-4 : ℂ) ^ m * (∏ i : Fin (2 * m), x (skipTwo r₀ k hrk i)) *
        (Cmat (2 * m) (x ∘ skipTwo r₀ k hrk)).det
      have hdiff : P = (Polynomial.X - Polynomial.C (x k)) ^ 2 *
          (-Qrest * Polynomial.C val + A₁ - A₂) := by
        change (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Gterm h0lt x σ) -
          (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), Rterm x σ) = _
        rw [hGeq, hReq, hsub]
        simp only [Polynomial.smul_eq_C_mul]
        change (-Qrest * (Polynomial.X + Polynomial.C (x k)) ^ 2 * Polynomial.C val +
            (Polynomial.X - Polynomial.C (x k)) ^ 2 * A₁) -
          (Polynomial.C (-4 : ℂ) * (Polynomial.C (x k) * Polynomial.X) * Qrest * Polynomial.C val +
            (Polynomial.X - Polynomial.C (x k)) ^ 2 * A₂) = _
        have h4 : Polynomial.C (-4 : ℂ) = (-4 : Polynomial ℂ) := by
          rw [map_neg, map_ofNat]
        rw [h4]
        ring
      rw [hdiff]
      exact dvd_mul_right _ _
    rcases poly_eq_const_mul_sq_prod S x hinjS P hdegP hdvdP with ⟨c, hPc⟩
    have hPG0 : P_G.eval 0 = 0 := by
      have hev : P_G.eval 0 =
          (∏ b ∈ S, (0 - x b) ^ 2) * (Gmat (2 * (m + 1)) 1 x).permanent := by
        simp only [P_G, Polynomial.eval_finsetSum]
        rw [permanent_eq_sum_col, Finset.mul_sum,
          ← Gmat_update_zero h0lt x (fun b _ => hne0 b)]
        refine Finset.sum_congr rfl fun σ _ =>
          eval_Gterm h0lt x σ 0 (fun b _ => (hne0 b).symm)
      have hG1 : (Gmat (2 * (m + 1)) 1 x).permanent = 0 :=
        per_Gmat_eq_zero (m + 1) 1 (le_refl 1) (by omega) x
          (fun a _ b _ h => hinj h) (fun b _ => hne0 b)
      rw [hev, hG1, mul_zero]
    have hPR0 : P_R.eval 0 = 0 := by
      simp only [P_R, Polynomial.eval_finsetSum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      unfold Rterm
      split_ifs <;> simp
    have hc0 : c = 0 := by
      have hQ0 : ∏ b ∈ S, (0 - x b) ^ 2 ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero 2 (by simp [hne0 b])
      have hev := congrArg (Polynomial.eval 0) hPc
      simp only [P, Polynomial.eval_sub, hPG0, hPR0, sub_zero, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_right hQ0
    have htx : ∀ b : Fin (2 * (m + 1)), 0 < b.val → x r₀ ≠ x b := by
      intro b hb h
      have := congrArg Fin.val (hinj h)
      simp only [r₀] at this; omega
    have hupd : Function.update x r₀ (x r₀) = x := Function.update_eq_self r₀ x
    have hupd0 : Function.update x 0 (x r₀) = x := hupd
    have hPGx : P_G.eval (x r₀) =
        (∏ b ∈ S, (x r₀ - x b) ^ 2) * (Gmat (2 * (m + 1)) 0 x).permanent := by
      simp only [P_G, Polynomial.eval_finsetSum]
      rw [permanent_eq_sum_col, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [eval_Gterm h0lt x σ (x r₀) htx, hupd]
    have hPRx : P_R.eval (x r₀) =
        (∏ b ∈ S, (x r₀ - x b) ^ 2) *
          ((-4 : ℂ) ^ (m + 1) * (∏ i : Fin (2 * (m + 1)), x i) * (Cmat (2 * (m + 1)) x).det) := by
      simp only [P_R, Polynomial.eval_finsetSum]
      rw [det_eq_sum_col, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [eval_Rterm x σ (x r₀) htx, hupd0]
      ring
    have hQx : ∏ b ∈ S, (x r₀ - x b) ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb =>
        pow_ne_zero 2 (sub_ne_zero.mpr (htx b (Finset.mem_filter.mp hb).2))
    have hev := congrArg (Polynomial.eval (x r₀)) hPc
    rw [hc0, map_zero, zero_mul, Polynomial.eval_zero] at hev
    simp only [P, Polynomial.eval_sub, hPGx, hPRx, ← mul_sub] at hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left hQx)

/-! ### Section 6: Circulant eigenvalue evaluation at roots of unity -/

private lemma eig_sum_eval {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∀ r : ℕ, r < n →
      (∑ d ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          (ζ ^ (d : ℕ) - 1)⁻¹ * ((ζ ^ (d : ℕ))⁻¹) ^ r) =
        (r : ℂ) - ((n : ℂ) - 1) / 2 := by
  set z₀ : Fin n := ⟨0, hn⟩
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero (Nat.ne_of_gt hn)
  have hpow_ne1 : ∀ d ∈ Finset.univ.erase z₀, ζ ^ (d : ℕ) ≠ 1 := by
    intro d hd
    have hne : d ≠ z₀ := Finset.ne_of_mem_erase hd
    have hpos : 0 < d.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    intro h1
    have hdvd : n ∣ d.val := hζ.dvd_of_pow_eq_one d.val h1
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  intro r
  induction r with
  | zero =>
    intro _
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_sub]
    set S₀ : ℂ := ∑ d ∈ Finset.univ.erase z₀, (ζ ^ (d : ℕ) - 1)⁻¹
    have hpair : S₀ = ∑ d ∈ Finset.univ.erase z₀, ((ζ ^ (d : ℕ))⁻¹ - 1)⁻¹ := by
      refine Finset.sum_bij (fun d hd => ⟨n - d.val, by
          have : d.val ≠ 0 := fun h => Finset.ne_of_mem_erase hd (Fin.ext h)
          omega⟩) ?_ ?_ ?_ ?_
      · intro d hd
        have hne : d.val ≠ 0 := fun h => Finset.ne_of_mem_erase hd (Fin.ext h)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h; have := congrArg Fin.val h; dsimp [z₀] at this; omega
      · intro d₁ _ d₂ _ h
        have hv := congrArg Fin.val h; dsimp at hv
        exact Fin.ext (by omega)
      · intro d hd
        have hne : d.val ≠ 0 := fun h => Finset.ne_of_mem_erase hd (Fin.ext h)
        refine ⟨⟨n - d.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp [z₀] at this; omega
        · ext; dsimp; omega
      · intro d hd
        dsimp
        have hpow : ζ ^ (n - d.val) = (ζ ^ d.val)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt d.isLt), hζ.pow_eq_one]
        rw [hpow, inv_inv]
    have h2S : S₀ + S₀ = -((n : ℂ) - 1) := by
      nth_rw 2 [hpair]
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ d ∈ Finset.univ.erase z₀,
          (ζ ^ (d : ℕ) - 1)⁻¹ + ((ζ ^ (d : ℕ))⁻¹ - 1)⁻¹ = (-1 : ℂ) := by
        intro d hd
        set u : ℂ := ζ ^ (d : ℕ)
        have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr (hpow_ne1 d hd)
        have hu0 : u ≠ 0 := pow_ne_zero _ hζ_ne0
        have hinv : (u⁻¹ - 1)⁻¹ = u / (1 - u) := by
          have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (hpow_ne1 d hd).symm
          have huinv : u⁻¹ - 1 = (1 - u) / u := by field_simp [hu0]
          rw [huinv, inv_div]
        rw [hinv]
        have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (hpow_ne1 d hd).symm
        field_simp [hu1, h1u]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
      ring
    linear_combination h2S / 2
  | succ r ih =>
    intro hr
    have hstep :
        (∑ d ∈ Finset.univ.erase z₀, (ζ ^ (d : ℕ) - 1)⁻¹ * ((ζ ^ (d : ℕ))⁻¹) ^ (r + 1)) -
        (∑ d ∈ Finset.univ.erase z₀, (ζ ^ (d : ℕ) - 1)⁻¹ * ((ζ ^ (d : ℕ))⁻¹) ^ r) = 1 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ d ∈ Finset.univ.erase z₀,
          (ζ ^ (d : ℕ) - 1)⁻¹ * ((ζ ^ (d : ℕ))⁻¹) ^ (r + 1) -
          (ζ ^ (d : ℕ) - 1)⁻¹ * ((ζ ^ (d : ℕ))⁻¹) ^ r =
          -(((ζ ^ (r + 1))⁻¹) ^ (d : ℕ)) := by
        intro d hd
        have hne1 : ζ ^ (d : ℕ) - 1 ≠ 0 := sub_ne_zero.mpr (hpow_ne1 d hd)
        have hne0 : ζ ^ (d : ℕ) ≠ 0 := pow_ne_zero _ hζ_ne0
        have hpow_comm : ((ζ ^ (d : ℕ))⁻¹) ^ (r + 1) = ((ζ ^ (r + 1))⁻¹) ^ (d : ℕ) := by
          rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
        rw [← hpow_comm, pow_succ]
        field_simp [hne1, hne0]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      set w : ℂ := (ζ ^ (r + 1))⁻¹
      have hw_ne1 : w ≠ 1 := by
        intro hw1
        have h1 : ζ ^ (r + 1) = 1 := inv_eq_one.mp hw1
        have hdvd : n ∣ r + 1 := hζ.dvd_of_pow_eq_one (r + 1) h1
        have hle := Nat.le_of_dvd (Nat.succ_pos r) hdvd
        omega
      have hwn : w ^ n = 1 := by
        show ((ζ ^ (r + 1))⁻¹) ^ n = 1
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
      have hgeom : ∑ d : Fin n, w ^ (d : ℕ) = 0 := by
        have hmul : (w - 1) * ∑ d : Fin n, w ^ (d : ℕ) = w ^ n - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun d => w ^ d)]
          rw [mul_comm, geom_sum_mul]
        rw [hwn, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw_ne1)
      have hsplit : ∑ d : Fin n, w ^ (d : ℕ) =
          w ^ (z₀ : ℕ) + ∑ d ∈ Finset.univ.erase z₀, w ^ (d : ℕ) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)).symm
      rw [hsplit] at hgeom
      simp only [z₀, pow_zero] at hgeom
      linear_combination -hgeom
    rw [ih (by omega)] at hstep
    push_cast
    linear_combination hstep

private lemma prod_half_odd_eq_doubleFactorial :
    ∀ m : ℕ,
      (-4 : ℂ) ^ m * ∏ r : Fin (2 * m), ((r : ℂ) - ((2 * m : ℕ) : ℂ) / 2 + 1 / 2) =
        (((2 * m - 1).doubleFactorial : ℕ) : ℂ) ^ 2
  | 0 => by simp
  | m + 1 => by
    have hsplit :
        ∏ r : Fin (2 * (m + 1)), ((r : ℂ) - ((2 * (m + 1) : ℕ) : ℂ) / 2 + 1 / 2) =
          (-((2 * m + 1 : ℂ) ^ 2) / 4) *
            ∏ r : Fin (2 * m), ((r : ℂ) - ((2 * m : ℕ) : ℂ) / 2 + 1 / 2) := by
      change ∏ r : Fin ((2 * m + 1) + 1),
          ((r : ℂ) - ((2 * (m + 1) : ℕ) : ℂ) / 2 + 1 / 2) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      have hmid : ∏ i : Fin (2 * m),
          (((i : ℂ) + 1) - ((2 * (m + 1) : ℕ) : ℂ) / 2 + 1 / 2) =
          ∏ i : Fin (2 * m), ((i : ℂ) - ((2 * m : ℕ) : ℂ) / 2 + 1 / 2) := by
        refine Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [hmid]
      push_cast
      ring
    rw [hsplit, pow_succ]
    have ih := prod_half_odd_eq_doubleFactorial m
    calc
      (-4 : ℂ) ^ m * (-4 : ℂ) * (-((2 * m + 1 : ℂ) ^ 2) / 4 *
          ∏ r : Fin (2 * m), ((r : ℂ) - ((2 * m : ℕ) : ℂ) / 2 + 1 / 2))
          = (2 * m + 1 : ℂ) ^ 2 *
              ((-4 : ℂ) ^ m * ∏ r : Fin (2 * m), ((r : ℂ) - ((2 * m : ℕ) : ℂ) / 2 + 1 / 2)) := by
            ring
      _ = (2 * m + 1 : ℂ) ^ 2 * (((2 * m - 1).doubleFactorial : ℕ) : ℂ) ^ 2 := by rw [ih]
      _ = (((2 * (m + 1) - 1).doubleFactorial : ℕ) : ℂ) ^ 2 := by
        cases m with
        | zero => norm_num [Nat.doubleFactorial]
        | succ m =>
          have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
          rw [h1, Nat.doubleFactorial_add_two]
          have h2 : ((2 * (m + 1) - 1 : ℕ) : ℂ) + 2 = 2 * ((m + 1 : ℕ) : ℂ) + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))]
            push_cast; ring
          push_cast
          rw [h2]
          push_cast
          ring

private theorem main_proof : ∀ (n : ℕ) (ζ : ℂ), 0 < n → Even n → IsPrimitiveRoot ζ n →
    Matrix.permanent (Matrix.of fun j k : Fin n =>
      if j = k then (1 : ℂ)
      else (1 + ζ ^ (j : ℕ) / ζ ^ (k : ℕ)) / (1 - ζ ^ (j : ℕ) / ζ ^ (k : ℕ)))
      = (((n - 1).doubleFactorial : ℕ) : ℂ) ^ 2 := by
  intro n ζ hn heven hζ
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero (Nat.ne_of_gt hn)
  set x : Fin (2 * m) → ℂ := fun i => ζ ^ (i : ℕ)
  have hx_ne0 : ∀ i : Fin (2 * m), x i ≠ 0 := fun i => pow_ne_zero _ hζ_ne0
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hi : (i : ℕ) ∈ (Finset.range (2 * m) : Set ℕ) := by simp [i.isLt]
    have hj : (j : ℕ) ∈ (Finset.range (2 * m) : Set ℕ) := by simp [j.isLt]
    exact Fin.ext (hζ.injOn_pow hi hj hij)
  have hM : (Matrix.of fun j k : Fin (2 * m) =>
      if j = k then (1 : ℂ)
      else (1 + ζ ^ (j : ℕ) / ζ ^ (k : ℕ)) / (1 - ζ ^ (j : ℕ) / ζ ^ (k : ℕ))) =
      (Gmat (2 * m) 0 x).transpose := by
    ext j k
    simp only [Matrix.transpose_apply, Gmat, Matrix.of_apply, Nat.not_lt_zero, or_self, if_false]
    by_cases hjk : j = k
    · simp [hjk]
    · rw [if_neg hjk, if_neg (Ne.symm hjk)]
      have hxk : x k ≠ 0 := hx_ne0 k
      have hsub : x k - x j ≠ 0 := sub_ne_zero.mpr (fun h => hjk (hx_inj h).symm)
      have hdiv : 1 - x j / x k ≠ 0 := by
        intro h; apply hsub
        have : x j / x k = 1 := (sub_eq_zero.mp h).symm
        exact sub_eq_zero.mpr ((div_eq_one_iff_eq hxk).mp this).symm
      change (1 + x j / x k) / (1 - x j / x k) = (x k + x j) / (x k - x j)
      field_simp [hxk, hsub, hdiv]
  rw [hM, Matrix.permanent_transpose, per_G0_eq_det_Cmat m x hx_inj hx_ne0]
  set A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    Matrix.of fun j k => if j = k then 0 else (x j / x k - 1)⁻¹
  have hCfac : Cmat (2 * m) x = A * Matrix.diagonal (fun k => (x k)⁻¹) := by
    ext j k
    simp only [Cmat, A, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hjk : j = k
    · simp [hjk]
    · rw [if_neg hjk, if_neg hjk]
      have hxk : x k ≠ 0 := hx_ne0 k
      have hsub : x j - x k ≠ 0 := sub_ne_zero.mpr (fun h => hjk (hx_inj h))
      have hdiv : x j / x k - 1 ≠ 0 := by
        intro h; apply hsub
        exact sub_eq_zero.mpr ((div_eq_one_iff_eq hxk).mp (sub_eq_zero.mp h))
      field_simp [hxk, hsub, hdiv]
  rw [hCfac, Matrix.det_mul, Matrix.det_diagonal]
  have hcancel : (∏ i : Fin (2 * m), x i) * (A.det * ∏ i : Fin (2 * m), (x i)⁻¹) = A.det := by
    calc
      (∏ i : Fin (2 * m), x i) * (A.det * ∏ i : Fin (2 * m), (x i)⁻¹)
          = A.det * ∏ i : Fin (2 * m), (x i * (x i)⁻¹) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = A.det := by
            simp [mul_inv_cancel₀ (hx_ne0 _)]
  rw [mul_assoc, hcancel]
  set V : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.vandermonde x
  set lam : Fin (2 * m) → ℂ := fun r => (r : ℂ) - ((2 * m : ℕ) : ℂ) / 2 + 1 / 2
  have hAV : A * V = V * Matrix.diagonal lam := by
    ext j r
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, V, Matrix.vandermonde_apply, A, Matrix.of_apply]
    have hsum : ∑ k : Fin (2 * m), (if j = k then (0 : ℂ) else (x j / x k - 1)⁻¹) * x k ^ (r : ℕ) =
        x j ^ (r : ℕ) * ∑ d ∈ Finset.univ.erase (⟨0, hn⟩ : Fin (2 * m)),
          (ζ ^ (d : ℕ) - 1)⁻¹ * ((ζ ^ (d : ℕ))⁻¹) ^ (r : ℕ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [if_true, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => ⟨(j.val + 2 * m - k.val) % (2 * m), Nat.mod_lt _ hn⟩)
        ?_ ?_ ?_ ?_
      · intro k hk
        have hne : k ≠ j := Finset.ne_of_mem_erase hk
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        have hv : (j.val + 2 * m - k.val) % (2 * m) = 0 := congrArg Fin.val h
        have hdvd : 2 * m ∣ j.val + 2 * m - k.val := Nat.dvd_of_mod_eq_zero hv
        rcases hdvd with ⟨q, hq⟩
        have hjlt : j.val < 2 * m := j.isLt
        have hklt : k.val < 2 * m := k.isLt
        have hkj : k.val = j.val := by
          rcases q with _ | _ | q
          · omega
          · omega
          · have : 2 * m * (q + 1 + 1) ≥ 2 * (2 * m) := by nlinarith
            omega
        exact hne (Fin.ext hkj)
      · intro k₁ _ k₂ _ h
        have hv : (j.val + 2 * m - k₁.val) % (2 * m) = (j.val + 2 * m - k₂.val) % (2 * m) :=
          congrArg Fin.val h
        have hk1 : k₁.val < 2 * m := k₁.isLt
        have hk2 : k₂.val < 2 * m := k₂.isLt
        have hj : j.val < 2 * m := j.isLt
        by_cases h1 : k₁.val ≤ j.val <;> by_cases h2 : k₂.val ≤ j.val
        · have hm1 : (j.val + 2 * m - k₁.val) % (2 * m) = j.val - k₁.val := by
            have : j.val + 2 * m - k₁.val = (j.val - k₁.val) + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (j.val + 2 * m - k₂.val) % (2 * m) = j.val - k₂.val := by
            have : j.val + 2 * m - k₂.val = (j.val - k₂.val) + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2] at hv; exact Fin.ext (by omega)
        · have hm1 : (j.val + 2 * m - k₁.val) % (2 * m) = j.val - k₁.val := by
            have : j.val + 2 * m - k₁.val = (j.val - k₁.val) + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (j.val + 2 * m - k₂.val) % (2 * m) = j.val + 2 * m - k₂.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hm1, hm2] at hv; exact Fin.ext (by omega)
        · have hm1 : (j.val + 2 * m - k₁.val) % (2 * m) = j.val + 2 * m - k₁.val :=
            Nat.mod_eq_of_lt (by omega)
          have hm2 : (j.val + 2 * m - k₂.val) % (2 * m) = j.val - k₂.val := by
            have : j.val + 2 * m - k₂.val = (j.val - k₂.val) + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2] at hv; exact Fin.ext (by omega)
        · have hm1 : (j.val + 2 * m - k₁.val) % (2 * m) = j.val + 2 * m - k₁.val :=
            Nat.mod_eq_of_lt (by omega)
          have hm2 : (j.val + 2 * m - k₂.val) % (2 * m) = j.val + 2 * m - k₂.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hm1, hm2] at hv; exact Fin.ext (by omega)
      · intro d hd
        have hd_ne : d.val ≠ 0 := fun h => Finset.ne_of_mem_erase hd (Fin.ext h)
        set k : Fin (2 * m) := ⟨(j.val + 2 * m - d.val) % (2 * m), Nat.mod_lt _ hn⟩
        refine ⟨k, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hkj
          have hv : (j.val + 2 * m - d.val) % (2 * m) = j.val := congrArg Fin.val hkj
          by_cases hle : d.val ≤ j.val
          · have hm : (j.val + 2 * m - d.val) % (2 * m) = j.val - d.val := by
              have : j.val + 2 * m - d.val = (j.val - d.val) + 2 * m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm] at hv; omega
          · have hm : (j.val + 2 * m - d.val) % (2 * m) = j.val + 2 * m - d.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [hm] at hv; omega
        · ext; dsimp [k]
          by_cases hle : d.val ≤ j.val
          · have hk1 : (j.val + 2 * m - d.val) % (2 * m) = j.val - d.val := by
              have : j.val + 2 * m - d.val = (j.val - d.val) + 2 * m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hk1]
            have : j.val + 2 * m - (j.val - d.val) = d.val + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt d.isLt]
          · have hk1 : (j.val + 2 * m - d.val) % (2 * m) = j.val + 2 * m - d.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [hk1]
            have : j.val + 2 * m - (j.val + 2 * m - d.val) = d.val := by omega
            rw [this, Nat.mod_eq_of_lt d.isLt]
      · intro k hk
        have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
        rw [if_neg hne]
        dsimp
        have hpow : ζ ^ ((j.val + 2 * m - k.val) % (2 * m)) = x j / x k := by
          have hmod : ζ ^ ((j.val + 2 * m - k.val) % (2 * m)) = ζ ^ (j.val + 2 * m - k.val) := by
            have hdiv := Nat.div_add_mod (j.val + 2 * m - k.val) (2 * m)
            conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
          rw [hmod]
          have hxk : ζ ^ k.val ≠ 0 := hx_ne0 k
          rw [eq_div_iff hxk, ← pow_add]
          have hadd : j.val + 2 * m - k.val + k.val = j.val + 2 * m := by omega
          rw [hadd, pow_add, hζ.pow_eq_one, mul_one]
        rw [hpow]
        have hxj : x j ≠ 0 := hx_ne0 j
        have hxk : x k ≠ 0 := hx_ne0 k
        have hinv : (x j / x k)⁻¹ = x k / x j := inv_div (x j) (x k)
        rw [hinv, div_pow]
        field_simp [hxj, hxk]
    rw [hsum, eig_sum_eval hn hζ r.val r.isLt]
    simp only [lam]; ring
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h => (ne_of_gt hij) (hx_inj h))
  have hAdet : A.det = ∏ r : Fin (2 * m), lam r := by
    have hdet := congrArg Matrix.det hAV
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    exact mul_left_cancel₀ hVdet (by rw [mul_comm, hdet])
  rw [hAdet]
  exact prod_half_odd_eq_doubleFactorial m

end

end MO427232

theorem OMA.solution : type_of% @OMA.S_mo_427232.main :=
  MO427232.main_proof
