import OMAStatements.S_oeis_a239230
import Mathlib

namespace OEISA239230

open PowerSeries

/-! ### Part 0: Basic PowerSeries utilities -/

private noncomputable def psInv (f : PowerSeries ℚ) : PowerSeries ℚ := Ring.inverse f

private lemma isUnit_of_constantCoeff_ne_zero {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    IsUnit f :=
  isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

private lemma mul_psInv {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    f * psInv f = 1 :=
  Ring.mul_inverse_cancel f (isUnit_of_constantCoeff_ne_zero h)

private lemma psInv_mul {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    psInv f * f = 1 :=
  Ring.inverse_mul_cancel f (isUnit_of_constantCoeff_ne_zero h)

private lemma constantCoeff_psInv {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    constantCoeff (psInv f) = (constantCoeff f)⁻¹ := by
  have h1 : constantCoeff f * constantCoeff (psInv f) = 1 := by
    rw [← map_mul, mul_psInv h, map_one]
  exact eq_inv_of_mul_eq_one_right h1

private lemma psInv_ne_zero_cc {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    constantCoeff (psInv f) ≠ 0 := by
  rw [constantCoeff_psInv h]
  exact inv_ne_zero h

private lemma coeff_X_mul' (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  have h := coeff_X_pow_mul f 1 n
  rw [pow_one] at h
  exact h

private lemma coeff_X_pow_mul_lt (f : PowerSeries ℚ) (m n : ℕ) (h : m < n) :
    coeff m (X ^ n * f) = 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (X ^ n) * coeff j f)]
  apply Finset.sum_eq_zero
  intro i hi
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_X_pow, if_neg (by omega), zero_mul]

private lemma deriv_ofNat (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
  rw [show (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) from (map_ofNat C n).symm,
    derivative_C]

private lemma deriv_mul (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = derivative ℚ f * g + f * derivative ℚ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

private lemma deriv_psInv_pow {U : PowerSeries ℚ} (hU : constantCoeff U ≠ 0) (m : ℕ) :
    derivative ℚ ((psInv U) ^ m) = -(m : ℚ) • (derivative ℚ U * (psInv U) ^ (m + 1)) := by
  have h1 : U ^ m * (psInv U) ^ m = 1 := by
    rw [← mul_pow, mul_psInv hU, one_pow]
  have hd : derivative ℚ (U ^ m * (psInv U) ^ m) = 0 := by
    rw [h1, derivative_one]
  rw [deriv_mul, derivative_pow] at hd
  cases m with
  | zero =>
    simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at hd
    have hmul := congrArg (fun x => (psInv U) ^ (m + 1) * x) hd
    simp only [mul_zero, mul_add] at hmul
    have hc1 : (psInv U) ^ (m + 1) * (U ^ (m + 1) * derivative ℚ ((psInv U) ^ (m + 1))) =
        derivative ℚ ((psInv U) ^ (m + 1)) := by
      rw [← mul_assoc, ← mul_pow, psInv_mul hU, one_pow, one_mul]
    have hc2 : (psInv U) ^ (m + 1) * (((m + 1 : ℕ) : PowerSeries ℚ) * U ^ m * derivative ℚ U *
        (psInv U) ^ (m + 1)) =
        ((m + 1 : ℕ) : PowerSeries ℚ) * (derivative ℚ U * (psInv U) ^ (m + 2)) := by
      have hcancel : (psInv U) ^ (m + 1) * U ^ m = psInv U := by
        rw [pow_succ', mul_assoc, ← mul_pow, psInv_mul hU, one_pow, mul_one]
      calc (psInv U) ^ (m + 1) * (((m + 1 : ℕ) : PowerSeries ℚ) * U ^ m * derivative ℚ U *
              (psInv U) ^ (m + 1))
          = ((m + 1 : ℕ) : PowerSeries ℚ) * (((psInv U) ^ (m + 1) * U ^ m) *
              (derivative ℚ U * (psInv U) ^ (m + 1))) := by ring
        _ = ((m + 1 : ℕ) : PowerSeries ℚ) * (psInv U * (derivative ℚ U * (psInv U) ^ (m + 1))) := by
              rw [hcancel]
        _ = ((m + 1 : ℕ) : PowerSeries ℚ) * (derivative ℚ U * (psInv U) ^ (m + 2)) := by
              rw [pow_succ]; ring
    rw [hc1, hc2] at hmul
    rw [Algebra.smul_def]
    have hcast : algebraMap ℚ (PowerSeries ℚ) (-((m + 1 : ℕ) : ℚ)) =
        -((m + 1 : ℕ) : PowerSeries ℚ) := by
      simp [map_neg, map_natCast]
    rw [hcast]
    have hfin : derivative ℚ ((psInv U) ^ (m + 1)) =
        -(((m + 1 : ℕ) : PowerSeries ℚ) * (derivative ℚ U * (psInv U) ^ (m + 2))) :=
      eq_neg_of_add_eq_zero_right hmul
    rw [hfin]
    ring

private lemma sq_eq_sq_of_constantCoeff {f g : PowerSeries ℚ}
    (hsq : f ^ 2 = g ^ 2) (hcc : constantCoeff f = constantCoeff g) (hne : constantCoeff f ≠ 0) :
    f = g := by
  have h0 : (f - g) * (f + g) = 0 := by
    calc (f - g) * (f + g) = f ^ 2 - g ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hu : IsUnit (f + g) := by
    apply isUnit_of_constantCoeff_ne_zero
    rw [map_add, ← hcc]
    intro h2
    exact hne (by linarith)
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp h0)

private lemma X_mul_cancel {f g : PowerSeries ℚ} (h : X * f = X * g) : f = g := by
  ext n
  have h1 := congrArg (coeff (n + 1)) h
  simpa [coeff_X_mul'] using h1

private lemma hasSubst_X_mul (U : PowerSeries ℚ) : HasSubst (X * U) := by
  apply HasSubst.of_constantCoeff_zero
  change constantCoeff (X * U) = 0
  rw [map_mul, constantCoeff_X, zero_mul]

private lemma subst_C' {a : PowerSeries ℚ} (r : ℚ) :
    subst a (C r) = C r :=
  subst_C r

private lemma subst_zero_ps {a : PowerSeries ℚ} : subst a (0 : PowerSeries ℚ) = 0 := by
  rw [show (0 : PowerSeries ℚ) = C (0 : ℚ) by simp, subst_C', map_zero]

private lemma subst_one_ps {a : PowerSeries ℚ} : subst a (1 : PowerSeries ℚ) = 1 := by
  rw [show (1 : PowerSeries ℚ) = C (1 : ℚ) by simp, subst_C', map_one]

private lemma subst_ofNat {a : PowerSeries ℚ} (n : ℕ) [n.AtLeastTwo] :
    subst a (OfNat.ofNat n : PowerSeries ℚ) = OfNat.ofNat n := by
  rw [show (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) from (map_ofNat C n).symm,
    subst_C', map_ofNat]

private lemma subst_sub_ps {a : PowerSeries ℚ} (ha : HasSubst a) (f g : PowerSeries ℚ) :
    subst a (f - g) = subst a f - subst a g := by
  rw [sub_eq_add_neg, subst_add ha, ← neg_one_mul g, subst_mul ha,
    show (-1 : PowerSeries ℚ) = C (-1 : ℚ) by simp, subst_C']
  simp [sub_eq_add_neg]

private lemma subst_neg_ps {a : PowerSeries ℚ} (ha : HasSubst a) (f : PowerSeries ℚ) :
    subst a (-f) = -subst a f := by
  have h := subst_sub_ps ha 0 f
  rw [zero_sub, subst_zero_ps, zero_sub] at h
  exact h

private lemma constantCoeff_subst_of_cc_zero {a : PowerSeries ℚ} (ha0 : constantCoeff a = 0)
    (f : PowerSeries ℚ) : constantCoeff (subst a f) = constantCoeff f := by
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero ha0
  change MvPowerSeries.constantCoeff (subst a f) = constantCoeff f
  rw [constantCoeff_subst ha]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have hpow : MvPowerSeries.constantCoeff (a ^ d) = 0 := by
      change constantCoeff (a ^ d) = 0
      rw [map_pow, ha0, zero_pow hd]
    simp [hpow]

private lemma subst_psInv {a : PowerSeries ℚ} (ha0 : constantCoeff a = 0) {f : PowerSeries ℚ}
    (hf : constantCoeff f ≠ 0) :
    subst a (psInv f) = psInv (subst a f) := by
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero ha0
  have hsf : constantCoeff (subst a f) ≠ 0 := by
    rw [constantCoeff_subst_of_cc_zero ha0]; exact hf
  have hmul : subst a f * subst a (psInv f) = 1 := by
    rw [← subst_mul ha, mul_psInv hf, subst_one_ps]
  calc subst a (psInv f)
      = 1 * subst a (psInv f) := (one_mul _).symm
    _ = (psInv (subst a f) * subst a f) * subst a (psInv f) := by rw [psInv_mul hsf]
    _ = psInv (subst a f) * (subst a f * subst a (psInv f)) := by ring
    _ = psInv (subst a f) := by rw [hmul, mul_one]

private lemma subst_injective {U : PowerSeries ℚ} (hU : constantCoeff U ≠ 0)
    {f g : PowerSeries ℚ} (h : subst (X * U) f = subst (X * U) g) : f = g := by
  have hL : HasSubst (X * U) := hasSubst_X_mul U
  have h0 : subst (X * U) (f - g) = 0 := by rw [subst_sub_ps hL, h, sub_self]
  suffices H : ∀ d : PowerSeries ℚ, subst (X * U) d = 0 → ∀ n : ℕ, coeff n d = 0 by
    ext n
    have h1 := H (f - g) h0 n
    rw [map_sub] at h1
    exact sub_eq_zero.mp h1
  intro d hd n
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    cases n with
    | zero =>
      have hcc := congrArg constantCoeff hd
      rw [constantCoeff_subst_of_cc_zero (by rw [map_mul, constantCoeff_X, zero_mul]),
        map_zero] at hcc
      rw [coeff_zero_eq_constantCoeff]
      exact hcc
    | succ k =>
      have hd0 : constantCoeff d = 0 := by
        have hcc := congrArg constantCoeff hd
        rw [constantCoeff_subst_of_cc_zero (by rw [map_mul, constantCoeff_X, zero_mul]),
          map_zero] at hcc
        exact hcc
      let d1 : PowerSeries ℚ := mk (fun m => coeff (m + 1) d)
      have hdeq : d = X * d1 := by
        ext m
        cases m with
        | zero => simpa [coeff_zero_eq_constantCoeff] using hd0
        | succ m => simp [d1]
      rw [hdeq, subst_mul hL, subst_X hL] at hd
      have hd' : X * (U * subst (X * U) d1) = X * 0 := by
        calc X * (U * subst (X * U) d1) = (X * U) * subst (X * U) d1 := by ring
          _ = 0 := hd
          _ = X * 0 := by simp
      have h1 := X_mul_cancel hd'
      have h2 : subst (X * U) d1 = 0 := (isUnit_of_constantCoeff_ne_zero hU).mul_right_eq_zero.mp h1
      have h3 := ih k (Nat.lt_succ_self k) d1 h2
      simpa [d1] using h3

/-! ### Part 1: Computable `List ℤ` polynomials and exact ODE identity -/

private def lAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: lAdd xs ys

private def lScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: lScale c xs

private def lSub (xs ys : List ℤ) : List ℤ := lAdd xs (lScale (-1) ys)

private def lMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => lAdd (lScale x ys) (0 :: lMul xs ys)

private def lPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => lMul p (lPow p n)

private def lDerivAux (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => ((k : ℤ) * x) :: lDerivAux (k + 1) xs

private def lDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: xs => lDerivAux 1 xs

private def lIsZero : List ℤ → Bool
  | [] => true
  | x :: xs => decide (x = 0) && lIsZero xs

private noncomputable def toPS : List ℤ → PowerSeries ℚ
  | [] => 0
  | x :: xs => C (x : ℚ) + X * toPS xs

private lemma toPS_eq_zero_of_lIsZero : ∀ l : List ℤ, lIsZero l = true → toPS l = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [lIsZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [toPS, h.1, toPS_eq_zero_of_lIsZero xs h.2]

private lemma toPS_lAdd : ∀ xs ys : List ℤ, toPS (lAdd xs ys) = toPS xs + toPS ys
  | [], ys => by simp [lAdd, toPS]
  | x :: xs, [] => by simp [lAdd, toPS]
  | x :: xs, y :: ys => by
    simp only [lAdd, toPS, Int.cast_add, map_add, toPS_lAdd xs ys]
    ring

private lemma toPS_lScale (c : ℤ) : ∀ xs : List ℤ, toPS (lScale c xs) = C (c : ℚ) * toPS xs
  | [] => by simp [lScale, toPS]
  | x :: xs => by
    simp only [lScale, toPS, Int.cast_mul, map_mul, toPS_lScale c xs]
    ring

private lemma toPS_lSub (xs ys : List ℤ) : toPS (lSub xs ys) = toPS xs - toPS ys := by
  simp [lSub, toPS_lAdd, toPS_lScale, sub_eq_add_neg]

private lemma toPS_lMul : ∀ xs ys : List ℤ, toPS (lMul xs ys) = toPS xs * toPS ys
  | [], ys => by simp [lMul, toPS]
  | x :: xs, ys => by
    simp only [lMul, toPS, toPS_lAdd, toPS_lScale, toPS_lMul xs ys, Int.cast_zero, map_zero, zero_add]
    ring

private lemma toPS_lPow (p : List ℤ) : ∀ n : ℕ, toPS (lPow p n) = (toPS p) ^ n
  | 0 => by simp [lPow, toPS]
  | n + 1 => by simp [lPow, toPS_lMul, toPS_lPow p n, pow_succ']

private lemma toPS_lDerivAux : ∀ (l : List ℤ) (k : ℕ),
    toPS (lDerivAux k l) = C (k : ℚ) * toPS l + X * derivative ℚ (toPS l)
  | [], k => by simp [lDerivAux, toPS]
  | x :: xs, k => by
    simp only [lDerivAux, toPS, Int.cast_mul, Int.cast_natCast, map_mul, map_add,
      deriv_mul, derivative_C, derivative_X, zero_add, one_mul,
      toPS_lDerivAux xs (k + 1), Nat.cast_add, Nat.cast_one, map_one]
    ring

private lemma toPS_lDeriv : ∀ l : List ℤ, toPS (lDeriv l) = derivative ℚ (toPS l)
  | [] => by simp [lDeriv, toPS]
  | x :: xs => by
    simp only [lDeriv, toPS, toPS_lDerivAux xs 1, Nat.cast_one, map_one, one_mul,
      map_add, derivative_C, zero_add, deriv_mul, derivative_X, one_mul]

private lemma toPS_eq_of_lIsZero {a b : List ℤ} (h : lIsZero (lSub a b) = true) :
    toPS a = toPS b := by
  have h0 := toPS_eq_zero_of_lIsZero (lSub a b) h
  rw [toPS_lSub] at h0
  exact sub_eq_zero.mp h0

-- Exact integer coefficients c_{j,k} such that multiplier j (m + j) = sum_{k=0}^4 c_{j,k} * m^k
private def cjk (j k : ℕ) : ℤ :=
  match j, k with
  | 0, 0 => 80283325584
  | 0, 1 => -298512866472
  | 0, 2 => 342315933792
  | 0, 3 => -141607619832
  | 0, 4 => 17521226928
  | 1, 0 => -133019955264
  | 1, 1 => 635061104744
  | 1, 2 => -1014801595980
  | 1, 3 => 621277126288
  | 1, 4 => -108516679788
  | 2, 0 => -998671055928
  | 2, 1 => 2636335148684
  | 2, 2 => -1746858549010
  | 2, 3 => 513337723900
  | 2, 4 => -57647707646
  | 3, 0 => 4721766903480
  | 3, 1 => -12578674363484
  | 3, 2 => 8737195062540
  | 3, 3 => -3436487333440
  | 3, 4 => 1104332263320
  | 4, 0 => -806049932496
  | 4, 1 => 8152517812904
  | 4, 2 => -12168980181335
  | 4, 3 => 541878644620
  | 4, 4 => -587491214125
  | 5, 0 => 3135420860496
  | 5, 1 => 5841878663034
  | 5, 2 => 3314943889862
  | 5, 3 => 4740695618958
  | 5, 4 => -2373849695822
  | 6, 0 => 1603822687368
  | 6, 1 => 5010672448268
  | 6, 2 => 6138528512140
  | 6, 3 => 6379070909848
  | 6, 4 => 2628244359392
  | 7, 0 => -2277709340184
  | 7, 1 => -9246510632160
  | 7, 2 => -12392172993960
  | 7, 3 => -6616584659520
  | 7, 4 => -1193212957536
  | _, _ => 0

private lemma multiplier_eq_sum_cjk (j : ℕ) (hj : j < 8) (m : ℚ) :
    OMA.S_oeis_a239230.multiplier j (m + (j : ℚ)) =
      ∑ k ∈ Finset.range 5, (cjk j k : ℚ) * m ^ k := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [OMA.S_oeis_a239230.multiplier, cjk]; push_cast; ring

-- Polynomial factors in parameter t (represented as List ℤ)
private def lp : List ℤ := [1, 1]         -- 1 + t
private def lr : List ℤ := [1, -3, 1]     -- 1 - 3t + t^2
private def ls : List ℤ := [1, -2, 2]     -- 1 - 2t + 2t^2
private def lq : List ℤ := [1, -1, 1]     -- 1 - t + t^2
private def lXnum : List ℤ := [0, 1, -2, 1] -- t(1 - t)^2
private def lFactorT : List ℤ := [0, 1, -2, 2, -1] -- t(1 - t)(1 - t + t^2)

private def lStep (k : ℕ) (Nk : List ℤ) : List ℤ :=
  let a : ℤ := 2 * (k : ℤ) + 1
  let b : ℤ := 2 * (k : ℤ) + 1
  let c : ℤ := (k : ℤ) + 1
  let prs := lMul (lMul lp lr) ls
  let dlog := lAdd
    (lAdd (lScale a (lMul (lMul (lDeriv lp) lr) ls))
          (lScale b (lMul (lMul lp (lDeriv lr)) ls)))
    (lScale c (lMul (lMul lp lr) (lDeriv ls)))
  lMul lFactorT (lSub (lMul (lDeriv Nk) prs) (lMul Nk dlog))

private def lN : ℕ → List ℤ
  | 0 => [0, 1, -3, 2] -- t(1 - t)(1 - 2t)
  | k + 1 => lStep k (lN k)

private def lLHS : List ℤ :=
  (List.range 8).foldl (fun acc j =>
    let xjq := lMul (lPow lXnum j) (lPow lq (14 - 2 * j))
    let inner := (List.range 5).foldl (fun acc2 k =>
      let tk := lMul (lMul (lMul (lPow lp (8 - 2 * k)) (lPow lr (8 - 2 * k)))
        (lPow ls (4 - k))) (lN k)
      lAdd acc2 (lScale (cjk j k) tk)) []
    lAdd acc (lMul xjq inner)) []

private def lRHSBase : List ℤ :=
  lAdd
    (lAdd
      (lAdd
        (lAdd
          (lScale 103948668000 (lMul (lPow lXnum 3) (lPow lq 8)))
          (lScale (-414143562744) (lMul (lPow lXnum 4) (lPow lq 6))))
        (lScale (-1058136530640) (lMul (lPow lXnum 5) (lPow lq 4))))
      (lScale (-801911343684) (lMul (lPow lXnum 6) (lPow lq 2))))
    (lScale 1138854670092 (lMul (lPow lXnum 7) (lPow lq 0)))

private def lRHS : List ℤ :=
  lMul (lMul (lMul (lPow lp 9) (lPow lr 9)) (lPow ls 5)) lRHSBase

private lemma lLHS_eq_lRHS : lIsZero (lSub lLHS lRHS) = true := by decide

/-! ### Part 2: Rational parametrization in `PowerSeries ℚ` -/

private noncomputable def psP : PowerSeries ℚ := 1 + X
private noncomputable def psR : PowerSeries ℚ := 1 - 3 * X + X ^ 2
private noncomputable def psS : PowerSeries ℚ := 1 - 2 * X + 2 * X ^ 2
private noncomputable def psQ : PowerSeries ℚ := 1 - X + X ^ 2
private noncomputable def psUX : PowerSeries ℚ := (1 - X) ^ 2 * (psInv psQ) ^ 2
private noncomputable def psLX : PowerSeries ℚ := X * psUX

private lemma cc_psP : constantCoeff psP = 1 := by simp [psP]
private lemma cc_psR : constantCoeff psR = 1 := by simp [psR]
private lemma cc_psS : constantCoeff psS = 1 := by simp [psS]
private lemma cc_psQ : constantCoeff psQ = 1 := by simp [psQ]
private lemma cc_one_sub_X : constantCoeff (1 - X : PowerSeries ℚ) = 1 := by simp
private lemma cc_psUX : constantCoeff psUX = 1 := by
  simp [psUX, constantCoeff_psInv (show constantCoeff psQ ≠ 0 by rw [cc_psQ]; norm_num), cc_psQ]
private lemma cc_psLX : constantCoeff psLX = 0 := by simp [psLX]

private lemma toPS_lp : toPS lp = psP := by simp [lp, toPS, psP]
private lemma toPS_lr : toPS lr = psR := by simp [lr, toPS, psR, map_ofNat]; ring
private lemma toPS_ls : toPS ls = psS := by simp [ls, toPS, psS, map_ofNat]; ring
private lemma toPS_lq : toPS lq = psQ := by simp [lq, toPS, psQ]; ring
private lemma toPS_lXnum : toPS lXnum = X * (1 - X) ^ 2 := by simp [lXnum, toPS, map_ofNat]; ring
private lemma toPS_lFactorT : toPS lFactorT = X * (1 - X) * psQ := by
  simp [lFactorT, toPS, psQ, map_ofNat]; ring
private lemma toPS_lN0 : toPS (lN 0) = X * (1 - X) * (1 - 2 * X) := by
  simp [lN, toPS, map_ofNat]; ring

private lemma psLX_mul_psQ_sq : psLX * psQ ^ 2 = X * (1 - X) ^ 2 := by
  have hQ : constantCoeff psQ ≠ 0 := by rw [cc_psQ]; norm_num
  calc psLX * psQ ^ 2 = X * (1 - X) ^ 2 * ((psInv psQ * psQ) ^ 2) := by
        simp only [psLX, psUX]; ring
    _ = X * (1 - X) ^ 2 := by rw [psInv_mul hQ, one_pow, mul_one]

private lemma deriv_psLX : derivative ℚ psLX = (1 - X) * psP * psR * (psInv psQ) ^ 3 := by
  have hQ : constantCoeff psQ ≠ 0 := by rw [cc_psQ]; norm_num
  have h1 := congrArg (derivative ℚ) psLX_mul_psQ_sq
  rw [deriv_mul, derivative_pow, deriv_mul, derivative_X, one_mul, derivative_pow] at h1
  have hdQ : derivative ℚ psQ = -1 + 2 * X := by
    simp only [psQ, map_add, map_sub, derivative_one, derivative_X, derivative_pow]
    ring
  have hd1mX : derivative ℚ (1 - X : PowerSeries ℚ) = -1 := by
    simp only [map_sub, derivative_one, derivative_X]; ring
  rw [hdQ, hd1mX, show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat] at h1
  have h2 : derivative ℚ psLX * psQ ^ 3 = (1 - X) * psP * psR := by
    have hmul := congrArg (fun z => z * psQ) h1
    have hsub : psLX * (2 * psQ * (-1 + 2 * X)) * psQ =
        2 * (psLX * psQ ^ 2) * (-1 + 2 * X) := by ring
    have hpow : derivative ℚ psLX * psQ ^ 2 * psQ = derivative ℚ psLX * psQ ^ 3 := by ring
    simp only [add_mul] at hmul
    rw [hpow, hsub, psLX_mul_psQ_sq] at hmul
    have hmul' : derivative ℚ psLX * psQ ^ 3 + 2 * (X * (1 - X) ^ 2) * (-1 + 2 * X) =
        ((1 - X) ^ 2 + X * (2 * (1 - X) * -1)) * psQ := by
      calc derivative ℚ psLX * psQ ^ 3 + 2 * (X * (1 - X) ^ 2) * (-1 + 2 * X)
          = (1 - X) ^ 2 * psQ + X * (2 * (1 - X) ^ 1 * -1) * psQ := hmul
        _ = ((1 - X) ^ 2 + X * (2 * (1 - X) * -1)) * psQ := by ring
    have halg : ((1 - X) ^ 2 + X * (2 * (1 - X) * -1)) * psQ -
        2 * (X * (1 - X) ^ 2) * (-1 + 2 * X) = (1 - X) * psP * psR := by
      simp only [psP, psR, psQ]; ring
    calc derivative ℚ psLX * psQ ^ 3
        = ((1 - X) ^ 2 + X * (2 * (1 - X) * -1)) * psQ -
            2 * (X * (1 - X) ^ 2) * (-1 + 2 * X) := eq_sub_of_add_eq hmul'
      _ = (1 - X) * psP * psR := halg
  calc derivative ℚ psLX
      = derivative ℚ psLX * (psQ * psInv psQ) ^ 3 := by rw [mul_psInv hQ, one_pow, mul_one]
    _ = (derivative ℚ psLX * psQ ^ 3) * (psInv psQ) ^ 3 := by ring
    _ = (1 - X) * psP * psR * (psInv psQ) ^ 3 := by rw [h2]

private lemma subst_S_T_V_A {S T V A : PowerSeries ℚ}
    (hS0 : constantCoeff S = 1) (hS2 : S ^ 2 = 1 - 4 * X)
    (hT0 : constantCoeff T = 2) (hT2 : T ^ 2 = 12 * X + 2 * S + 2)
    (hV : 4 * V = 5 + S - T) (hA : A * V = -X * derivative ℚ V) :
    subst psLX S = psR * psInv psQ ∧
    subst psLX T = 2 * (1 - X ^ 2) * psInv psQ ∧
    subst psLX V = psS * psInv psQ ∧
    subst psLX A * psP * psR * psS = X * (1 - X) * (1 - 2 * X) := by
  have hQ : constantCoeff psQ ≠ 0 := by rw [cc_psQ]; norm_num
  have hL : HasSubst psLX := hasSubst_X_mul psUX
  have hS_sub : subst psLX S = psR * psInv psQ := by
    apply sq_eq_sq_of_constantCoeff
    · rw [← subst_pow hL, hS2, subst_sub_ps hL, subst_one_ps, subst_mul hL,
        subst_ofNat 4, subst_X hL]
      have hsq : (psR * psInv psQ) ^ 2 = psR ^ 2 * (psInv psQ) ^ 2 := by ring
      rw [hsq]
      have hnum : (1 - 4 * psLX) * psQ ^ 2 = psR ^ 2 := by
        calc (1 - 4 * psLX) * psQ ^ 2 = psQ ^ 2 - 4 * (psLX * psQ ^ 2) := by ring
          _ = psQ ^ 2 - 4 * (X * (1 - X) ^ 2) := by rw [psLX_mul_psQ_sq]
          _ = psR ^ 2 := by simp only [psQ, psR]; ring
      calc 1 - 4 * psLX
          = (1 - 4 * psLX) * (psQ * psInv psQ) ^ 2 := by rw [mul_psInv hQ, one_pow, mul_one]
        _ = ((1 - 4 * psLX) * psQ ^ 2) * (psInv psQ) ^ 2 := by ring
        _ = psR ^ 2 * (psInv psQ) ^ 2 := by rw [hnum]
    · rw [constantCoeff_subst_of_cc_zero cc_psLX, hS0, map_mul, cc_psR,
        constantCoeff_psInv hQ, cc_psQ]
      norm_num
    · rw [constantCoeff_subst_of_cc_zero cc_psLX, hS0]; norm_num
  have hT_sub : subst psLX T = 2 * (1 - X ^ 2) * psInv psQ := by
    apply sq_eq_sq_of_constantCoeff
    · rw [← subst_pow hL, hT2, subst_add hL, subst_add hL, subst_mul hL, subst_mul hL,
        subst_ofNat 12, subst_ofNat 2, subst_X hL, hS_sub]
      have hnum : (12 * psLX + 2 * (psR * psInv psQ) + 2) * psQ ^ 2 = 4 * (1 - X ^ 2) ^ 2 := by
        have hinv : psInv psQ * psQ = 1 := psInv_mul hQ
        calc (12 * psLX + 2 * (psR * psInv psQ) + 2) * psQ ^ 2
            = 12 * (psLX * psQ ^ 2) + 2 * psR * (psInv psQ * psQ) * psQ + 2 * psQ ^ 2 := by ring
          _ = 12 * (X * (1 - X) ^ 2) + 2 * psR * 1 * psQ + 2 * psQ ^ 2 := by
                rw [psLX_mul_psQ_sq, hinv]
          _ = 4 * (1 - X ^ 2) ^ 2 := by simp only [psR, psQ]; ring
      calc 12 * psLX + 2 * (psR * psInv psQ) + 2
          = (12 * psLX + 2 * (psR * psInv psQ) + 2) * (psQ * psInv psQ) ^ 2 := by
              rw [mul_psInv hQ, one_pow, mul_one]
        _ = ((12 * psLX + 2 * (psR * psInv psQ) + 2) * psQ ^ 2) * (psInv psQ) ^ 2 := by ring
        _ = (4 * (1 - X ^ 2) ^ 2) * (psInv psQ) ^ 2 := by rw [hnum]
        _ = (2 * (1 - X ^ 2) * psInv psQ) ^ 2 := by ring
    · rw [constantCoeff_subst_of_cc_zero cc_psLX, hT0, map_mul, map_mul,
        constantCoeff_psInv hQ, cc_psQ]
      simp [map_ofNat]
    · rw [constantCoeff_subst_of_cc_zero cc_psLX, hT0]; norm_num
  have hV_sub : subst psLX V = psS * psInv psQ := by
    have h4 := congrArg (subst psLX) hV
    rw [subst_mul hL, subst_ofNat 4, subst_sub_ps hL, subst_add hL, subst_ofNat 5,
      hS_sub, hT_sub] at h4
    have halg : 5 + psR * psInv psQ - 2 * (1 - X ^ 2) * psInv psQ = 4 * (psS * psInv psQ) := by
      have hnum : (5 * psQ + psR - 2 * (1 - X ^ 2)) = 4 * psS := by
        simp only [psQ, psR, psS]; ring
      calc 5 + psR * psInv psQ - 2 * (1 - X ^ 2) * psInv psQ
          = 5 * (psQ * psInv psQ) + psR * psInv psQ - 2 * (1 - X ^ 2) * psInv psQ := by
              rw [mul_psInv hQ, mul_one]
        _ = (5 * psQ + psR - 2 * (1 - X ^ 2)) * psInv psQ := by ring
        _ = (4 * psS) * psInv psQ := by rw [hnum]
        _ = 4 * (psS * psInv psQ) := by ring
    rw [halg] at h4
    have hu4 : IsUnit (4 : PowerSeries ℚ) := by
      apply isUnit_of_constantCoeff_ne_zero
      rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm, constantCoeff_C]
      norm_num
    exact hu4.mul_left_cancel h4
  have hV_deriv : derivative ℚ (subst psLX V) = -(1 - 2 * X) * (psInv psQ) ^ 2 := by
    have hVq : subst psLX V * psQ = psS := by
      rw [hV_sub, mul_assoc, psInv_mul hQ, mul_one]
    have hd := congrArg (derivative ℚ) hVq
    rw [deriv_mul] at hd
    have hdQ : derivative ℚ psQ = -1 + 2 * X := by
      simp only [psQ, map_add, map_sub, derivative_one, derivative_X, derivative_pow]; ring
    have hdS : derivative ℚ psS = -2 + 4 * X := by
      rw [← toPS_ls, ← toPS_lDeriv]
      simp [ls, lDeriv, lDerivAux, toPS, map_ofNat]
      ring
    rw [hdQ, hdS] at hd
    have hnum : derivative ℚ (subst psLX V) * psQ ^ 2 = -(1 - 2 * X) := by
      have hmul := congrArg (fun z => z * psQ) hd
      simp only [add_mul] at hmul
      have h1 : subst psLX V * (-1 + 2 * X) * psQ = psS * (-1 + 2 * X) := by
        rw [hV_sub]
        calc psS * psInv psQ * (-1 + 2 * X) * psQ
            = psS * (-1 + 2 * X) * (psInv psQ * psQ) := by ring
          _ = psS * (-1 + 2 * X) := by rw [psInv_mul hQ, mul_one]
      have h2 : derivative ℚ (subst psLX V) * psQ * psQ = derivative ℚ (subst psLX V) * psQ ^ 2 := by ring
      rw [h1, h2] at hmul
      have hmul' : derivative ℚ (subst psLX V) * psQ ^ 2 + psS * (-1 + 2 * X) = (-2 + 4 * X) * psQ := by
        calc derivative ℚ (subst psLX V) * psQ ^ 2 + psS * (-1 + 2 * X)
            = -2 * psQ + 4 * X * psQ := hmul
          _ = (-2 + 4 * X) * psQ := by ring
      calc derivative ℚ (subst psLX V) * psQ ^ 2
          = (-2 + 4 * X) * psQ - psS * (-1 + 2 * X) := eq_sub_of_add_eq hmul'
        _ = -(1 - 2 * X) := by simp only [psQ, psS]; ring
    calc derivative ℚ (subst psLX V)
        = derivative ℚ (subst psLX V) * (psQ * psInv psQ) ^ 2 := by
            rw [mul_psInv hQ, one_pow, mul_one]
      _ = (derivative ℚ (subst psLX V) * psQ ^ 2) * (psInv psQ) ^ 2 := by ring
      _ = -(1 - 2 * X) * (psInv psQ) ^ 2 := by rw [hnum]
  have hA_sub : subst psLX A * psP * psR * psS = X * (1 - X) * (1 - 2 * X) := by
    have hsub := congrArg (subst psLX) hA
    rw [subst_mul hL, subst_mul hL, subst_neg_ps hL, subst_X hL] at hsub
    have hmul := congrArg (fun z => z * derivative ℚ psLX) hsub
    have hchain : subst psLX (derivative ℚ V) * derivative ℚ psLX = derivative ℚ (subst psLX V) :=
      (derivative_subst hL).symm
    have heq : subst psLX A * subst psLX V * derivative ℚ psLX =
        -psLX * derivative ℚ (subst psLX V) := by
      calc subst psLX A * subst psLX V * derivative ℚ psLX
          = -psLX * subst psLX (derivative ℚ V) * derivative ℚ psLX := hmul
        _ = -psLX * (subst psLX (derivative ℚ V) * derivative ℚ psLX) := by ring
        _ = -psLX * derivative ℚ (subst psLX V) := by rw [hchain]
    rw [hV_deriv, hV_sub, deriv_psLX] at heq
    have hmulQ4 := congrArg (fun z => z * psQ ^ 4) heq
    have hLHS : subst psLX A * (psS * psInv psQ) * ((1 - X) * psP * psR * (psInv psQ) ^ 3) * psQ ^ 4 =
        (1 - X) * (subst psLX A * psP * psR * psS) := by
      calc subst psLX A * (psS * psInv psQ) * ((1 - X) * psP * psR * (psInv psQ) ^ 3) * psQ ^ 4
          = (1 - X) * (subst psLX A * psP * psR * psS) * (psInv psQ * psQ) ^ 4 := by ring
        _ = (1 - X) * (subst psLX A * psP * psR * psS) := by rw [psInv_mul hQ, one_pow, mul_one]
    have hRHS : -psLX * (-(1 - 2 * X) * (psInv psQ) ^ 2) * psQ ^ 4 =
        (1 - X) * (X * (1 - X) * (1 - 2 * X)) := by
      calc -psLX * (-(1 - 2 * X) * (psInv psQ) ^ 2) * psQ ^ 4
          = (psLX * psQ ^ 2) * (1 - 2 * X) * (psInv psQ * psQ) ^ 2 := by ring
        _ = (X * (1 - X) ^ 2) * (1 - 2 * X) * 1 := by rw [psLX_mul_psQ_sq, psInv_mul hQ, one_pow]
        _ = (1 - X) * (X * (1 - X) * (1 - 2 * X)) := by ring
    rw [hLHS, hRHS] at hmulQ4
    have hu1mX : IsUnit (1 - X : PowerSeries ℚ) :=
      isUnit_of_constantCoeff_ne_zero (by rw [cc_one_sub_X]; norm_num)
    exact hu1mX.mul_left_cancel hmulQ4
  exact ⟨hS_sub, hT_sub, hV_sub, hA_sub⟩

/-! ### Part 3: Proof of Mathar's 7-step recurrence and residual at index 7 -/

private noncomputable def theta (f : PowerSeries ℚ) : PowerSeries ℚ := X * derivative ℚ f

private lemma coeff_theta (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (theta f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [theta]
  | succ n =>
    simp only [theta, coeff_X_mul', coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

private lemma coeff_theta_iterate (f : PowerSeries ℚ) :
    ∀ (k n : ℕ), coeff n (theta^[k] f) = (n : ℚ) ^ k * coeff n f
  | 0, n => by simp
  | k + 1, n => by
    rw [Function.iterate_succ_apply', coeff_theta, coeff_theta_iterate f k n]
    ring

private lemma subst_theta_mul (F : PowerSeries ℚ) :
    subst psLX (theta F) * psP * psR = X * (1 - X) * psQ * derivative ℚ (subst psLX F) := by
  have hQ : constantCoeff psQ ≠ 0 := by rw [cc_psQ]; norm_num
  have hL : HasSubst psLX := hasSubst_X_mul psUX
  have h1 : subst psLX (theta F) * derivative ℚ psLX = psLX * derivative ℚ (subst psLX F) := by
    simp only [theta, subst_mul hL, subst_X hL, mul_assoc, ← derivative_subst hL]
  rw [deriv_psLX] at h1
  have h2 := congrArg (fun z => z * psQ ^ 3) h1
  have hLHS : subst psLX (theta F) * ((1 - X) * psP * psR * (psInv psQ) ^ 3) * psQ ^ 3 =
      (1 - X) * (subst psLX (theta F) * psP * psR) := by
    calc subst psLX (theta F) * ((1 - X) * psP * psR * (psInv psQ) ^ 3) * psQ ^ 3
        = (1 - X) * (subst psLX (theta F) * psP * psR) * (psInv psQ * psQ) ^ 3 := by ring
      _ = (1 - X) * (subst psLX (theta F) * psP * psR) := by rw [psInv_mul hQ, one_pow, mul_one]
  have hRHS : psLX * derivative ℚ (subst psLX F) * psQ ^ 3 =
      (1 - X) * (X * (1 - X) * psQ * derivative ℚ (subst psLX F)) := by
    calc psLX * derivative ℚ (subst psLX F) * psQ ^ 3
        = (psLX * psQ ^ 2) * psQ * derivative ℚ (subst psLX F) := by ring
      _ = (X * (1 - X) ^ 2) * psQ * derivative ℚ (subst psLX F) := by rw [psLX_mul_psQ_sq]
      _ = (1 - X) * (X * (1 - X) * psQ * derivative ℚ (subst psLX F)) := by ring
  rw [hLHS, hRHS] at h2
  have hu1mX : IsUnit (1 - X : PowerSeries ℚ) :=
    isUnit_of_constantCoeff_ne_zero (by rw [cc_one_sub_X]; norm_num)
  exact hu1mX.mul_left_cancel h2

private lemma subst_theta_iterate_A {A : PowerSeries ℚ}
    (hA0 : subst psLX A * psP * psR * psS = X * (1 - X) * (1 - 2 * X)) :
    ∀ k : ℕ, subst psLX (theta^[k] A) * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) * psS ^ (k + 1) =
      toPS (lN k) := by
  intro k
  induction k with
  | zero =>
    simpa [toPS_lN0] using hA0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let F := theta^[k] A
    have hF : subst psLX F * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) * psS ^ (k + 1) = toPS (lN k) := ih
    have hd := congrArg (derivative ℚ) hF
    rw [deriv_mul, deriv_mul, deriv_mul, derivative_pow, derivative_pow, derivative_pow] at hd
    have hmul := congrArg (fun z => X * (1 - X) * psQ * (psP * psR * psS) * z) hd
    -- Express LHS via subst_theta_mul F
    have hth := subst_theta_mul F
    have hkey : X * (1 - X) * psQ * (psP * psR * psS) *
        (((derivative ℚ (subst psLX F) * psP ^ (2 * k + 1) +
           subst psLX F * (((2 * k + 1 : ℕ) : PowerSeries ℚ) * psP ^ (2 * k) * derivative ℚ psP)) *
           psR ^ (2 * k + 1) +
          subst psLX F * psP ^ (2 * k + 1) *
            (((2 * k + 1 : ℕ) : PowerSeries ℚ) * psR ^ (2 * k) * derivative ℚ psR)) *
          psS ^ (k + 1) +
         subst psLX F * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) *
           (((k + 1 : ℕ) : PowerSeries ℚ) * psS ^ k * derivative ℚ psS)) =
        subst psLX (theta F) * psP ^ (2 * (k + 1) + 1) * psR ^ (2 * (k + 1) + 1) * psS ^ (k + 2) +
        X * (1 - X) * psQ * toPS (lN k) *
          (((2 * k + 1 : ℕ) : PowerSeries ℚ) * derivative ℚ psP * psR * psS +
           ((2 * k + 1 : ℕ) : PowerSeries ℚ) * psP * derivative ℚ psR * psS +
           ((k + 1 : ℕ) : PowerSeries ℚ) * psP * psR * derivative ℚ psS) := by
      have hmain : X * (1 - X) * psQ * (psP * psR * psS) *
          (derivative ℚ (subst psLX F) * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) * psS ^ (k + 1)) =
          subst psLX (theta F) * psP ^ (2 * (k + 1) + 1) * psR ^ (2 * (k + 1) + 1) * psS ^ (k + 2) := by
        calc X * (1 - X) * psQ * (psP * psR * psS) *
              (derivative ℚ (subst psLX F) * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) * psS ^ (k + 1))
            = (X * (1 - X) * psQ * derivative ℚ (subst psLX F)) *
                psP ^ (2 * k + 2) * psR ^ (2 * k + 2) * psS ^ (k + 2) := by
                  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega,
                      show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_succ, pow_succ]; ring
          _ = (subst psLX (theta F) * psP * psR) *
                psP ^ (2 * k + 2) * psR ^ (2 * k + 2) * psS ^ (k + 2) := by rw [hth]
          _ = subst psLX (theta F) * psP ^ (2 * (k + 1) + 1) * psR ^ (2 * (k + 1) + 1) *
                psS ^ (k + 2) := by
                  rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]; ring
      have ht1 : X * (1 - X) * psQ * (psP * psR * psS) *
          (subst psLX F * (((2 * k + 1 : ℕ) : PowerSeries ℚ) * psP ^ (2 * k) * derivative ℚ psP) *
            psR ^ (2 * k + 1) * psS ^ (k + 1)) =
          X * (1 - X) * psQ * toPS (lN k) *
            (((2 * k + 1 : ℕ) : PowerSeries ℚ) * derivative ℚ psP * psR * psS) := by
        rw [← hF, pow_succ psP (2 * k)]; ring
      have ht2 : X * (1 - X) * psQ * (psP * psR * psS) *
          (subst psLX F * psP ^ (2 * k + 1) *
            (((2 * k + 1 : ℕ) : PowerSeries ℚ) * psR ^ (2 * k) * derivative ℚ psR) * psS ^ (k + 1)) =
          X * (1 - X) * psQ * toPS (lN k) *
            (((2 * k + 1 : ℕ) : PowerSeries ℚ) * psP * derivative ℚ psR * psS) := by
        rw [← hF, pow_succ psR (2 * k)]; ring
      have ht3 : X * (1 - X) * psQ * (psP * psR * psS) *
          (subst psLX F * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) *
            (((k + 1 : ℕ) : PowerSeries ℚ) * psS ^ k * derivative ℚ psS)) =
          X * (1 - X) * psQ * toPS (lN k) *
            (((k + 1 : ℕ) : PowerSeries ℚ) * psP * psR * derivative ℚ psS) := by
        rw [← hF, pow_succ psS k]; ring
      calc _ = X * (1 - X) * psQ * (psP * psR * psS) *
                (derivative ℚ (subst psLX F) * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) * psS ^ (k + 1)) +
              X * (1 - X) * psQ * (psP * psR * psS) *
                (subst psLX F * (((2 * k + 1 : ℕ) : PowerSeries ℚ) * psP ^ (2 * k) * derivative ℚ psP) *
                  psR ^ (2 * k + 1) * psS ^ (k + 1)) +
              X * (1 - X) * psQ * (psP * psR * psS) *
                (subst psLX F * psP ^ (2 * k + 1) *
                  (((2 * k + 1 : ℕ) : PowerSeries ℚ) * psR ^ (2 * k) * derivative ℚ psR) * psS ^ (k + 1)) +
              X * (1 - X) * psQ * (psP * psR * psS) *
                (subst psLX F * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) *
                  (((k + 1 : ℕ) : PowerSeries ℚ) * psS ^ k * derivative ℚ psS)) := by ring
        _ = _ := by rw [hmain, ht1, ht2, ht3]; ring
    simp only [Nat.add_sub_cancel] at hmul
    rw [hkey] at hmul
    have hstep : toPS (lN (k + 1)) =
        X * (1 - X) * psQ * (derivative ℚ (toPS (lN k)) * (psP * psR * psS) -
          toPS (lN k) *
            (((2 * k + 1 : ℕ) : PowerSeries ℚ) * derivative ℚ psP * psR * psS +
             ((2 * k + 1 : ℕ) : PowerSeries ℚ) * psP * derivative ℚ psR * psS +
             ((k + 1 : ℕ) : PowerSeries ℚ) * psP * psR * derivative ℚ psS)) := by
      simp only [lN, lStep, toPS_lMul, toPS_lSub, toPS_lAdd, toPS_lScale, toPS_lDeriv,
        toPS_lFactorT, toPS_lp, toPS_lr, toPS_ls]
      push_cast
      simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]
      ring
    rw [hstep]
    have hsub := eq_sub_of_add_eq hmul
    calc subst psLX (theta F) * psP ^ (2 * (k + 1) + 1) * psR ^ (2 * (k + 1) + 1) * psS ^ (k + 2)
        = X * (1 - X) * psQ * (psP * psR * psS) * derivative ℚ (toPS (lN k)) -
          X * (1 - X) * psQ * toPS (lN k) *
            (((2 * k + 1 : ℕ) : PowerSeries ℚ) * derivative ℚ psP * psR * psS +
             ((2 * k + 1 : ℕ) : PowerSeries ℚ) * psP * derivative ℚ psR * psS +
             ((k + 1 : ℕ) : PowerSeries ℚ) * psP * psR * derivative ℚ psS) := hsub
      _ = _ := by ring

private lemma toPS_foldl_lAdd {α : Type*} (f : α → List ℤ) (xs : List α) (init : List ℤ) :
    toPS (xs.foldl (fun acc x => lAdd acc (f x)) init) =
      toPS init + (xs.map (fun x => toPS (f x))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toPS_lAdd]
    ring

private lemma list_map_range_sum (f : ℕ → PowerSeries ℚ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, list_map_range_sum f n]

private lemma recurrence_and_residual7 {A : PowerSeries ℚ}
    (hA0 : subst psLX A * psP * psR * psS = X * (1 - X) * (1 - 2 * X)) :
    (∀ n : ℕ, 8 ≤ n → OMA.S_oeis_a239230.residual A n = 0) ∧
      OMA.S_oeis_a239230.residual A 7 = 1138854670092 := by
  let LA : PowerSeries ℚ :=
    ∑ j ∈ Finset.range 8, X ^ j * ∑ k ∈ Finset.range 5, C (cjk j k : ℚ) * theta^[k] A
  let RHS : PowerSeries ℚ :=
    C (103948668000 : ℚ) * X ^ 3 + C (-414143562744 : ℚ) * X ^ 4 +
    C (-1058136530640 : ℚ) * X ^ 5 + C (-801911343684 : ℚ) * X ^ 6 +
    C (1138854670092 : ℚ) * X ^ 7
  have hcoeff_LA : ∀ n : ℕ, 7 ≤ n → coeff n LA = OMA.S_oeis_a239230.residual A n := by
    intro n hn
    simp only [LA, OMA.S_oeis_a239230.residual, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj8 : j < 8 := Finset.mem_range.mp hj
    have hjn : j ≤ n := by omega
    have hsub : n = (n - j) + j := by omega
    conv_lhs => rw [hsub, coeff_X_pow_mul]
    simp only [map_sum, coeff_C_mul, coeff_theta_iterate]
    have hsum : ∑ k ∈ Finset.range 5, (cjk j k : ℚ) * (((n - j : ℕ) : ℚ) ^ k * coeff (n - j) A) =
        (∑ k ∈ Finset.range 5, (cjk j k : ℚ) * ((n - j : ℕ) : ℚ) ^ k) * coeff (n - j) A := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hsum, ← multiplier_eq_sum_cjk j hj8 ((n - j : ℕ) : ℚ)]
    have hcast : ((n - j : ℕ) : ℚ) + (j : ℚ) = (n : ℚ) := by
      rw [Nat.cast_sub hjn]; ring
    rw [hcast]
  have hLA_eq_RHS : LA = RHS := by
    apply subst_injective (show constantCoeff psUX ≠ 0 by rw [cc_psUX]; norm_num)
    have hL : HasSubst psLX := hasSubst_X_mul psUX
    let D : PowerSeries ℚ := psP ^ 9 * psR ^ 9 * psS ^ 5 * psQ ^ 14
    have hD_unit : IsUnit D := by
      apply isUnit_of_constantCoeff_ne_zero
      simp [D, cc_psP, cc_psR, cc_psS, cc_psQ]
    apply hD_unit.mul_right_cancel
    have hN := subst_theta_iterate_A hA0
    have hsubst_sum : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries ℚ),
        subst psLX (∑ i ∈ s, f i) = ∑ i ∈ s, subst psLX (f i) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp [subst_zero_ps]
      | insert a s ha ih => rw [Finset.sum_insert ha, subst_add hL, ih, Finset.sum_insert ha]
    have hLA_D : subst psLX LA * D = toPS lLHS := by
      dsimp only [LA]
      rw [hsubst_sum, Finset.sum_mul]
      rw [show lLHS = (List.range 8).foldl (fun acc j =>
          let xjq := lMul (lPow lXnum j) (lPow lq (14 - 2 * j))
          let inner := (List.range 5).foldl (fun acc2 k =>
            let tk := lMul (lMul (lMul (lPow lp (8 - 2 * k)) (lPow lr (8 - 2 * k)))
              (lPow ls (4 - k))) (lN k)
            lAdd acc2 (lScale (cjk j k) tk)) []
          lAdd acc (lMul xjq inner)) [] from rfl]
      rw [toPS_foldl_lAdd, show toPS [] = 0 from rfl, zero_add, list_map_range_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj8 : j < 8 := Finset.mem_range.mp hj
      rw [subst_mul hL, subst_pow hL, subst_X hL, hsubst_sum, Finset.mul_sum, Finset.sum_mul]
      rw [toPS_lMul, toPS_lMul, toPS_lPow, toPS_lPow, toPS_lXnum, toPS_lq,
        toPS_foldl_lAdd, show toPS [] = 0 from rfl, zero_add, list_map_range_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk5 : k < 5 := Finset.mem_range.mp hk
      rw [subst_mul hL, subst_C', toPS_lScale, toPS_lMul, toPS_lMul, toPS_lMul,
        toPS_lPow, toPS_lPow, toPS_lPow, toPS_lp, toPS_lr, toPS_ls]
      have hQsplit : psQ ^ 14 = psQ ^ (2 * j) * psQ ^ (14 - 2 * j) := by
        rw [← pow_add]; congr 1; omega
      have hPsplit : psP ^ 9 = psP ^ (2 * k + 1) * psP ^ (8 - 2 * k) := by
        rw [← pow_add]; congr 1; omega
      have hRsplit : psR ^ 9 = psR ^ (2 * k + 1) * psR ^ (8 - 2 * k) := by
        rw [← pow_add]; congr 1; omega
      have hSsplit : psS ^ 5 = psS ^ (k + 1) * psS ^ (4 - k) := by
        rw [← pow_add]; congr 1; omega
      have hLXQ : psLX ^ j * psQ ^ (2 * j) = (X * (1 - X) ^ 2) ^ j := by
        rw [pow_mul, ← mul_pow, psLX_mul_psQ_sq]
      calc psLX ^ j * (C (cjk j k : ℚ) * subst psLX (theta^[k] A)) * D
          = C (cjk j k : ℚ) * ((psLX ^ j * psQ ^ (2 * j)) * psQ ^ (14 - 2 * j)) *
              (psP ^ (8 - 2 * k) * psR ^ (8 - 2 * k) * psS ^ (4 - k) *
                (subst psLX (theta^[k] A) * psP ^ (2 * k + 1) * psR ^ (2 * k + 1) * psS ^ (k + 1))) := by
              dsimp only [D]; rw [hQsplit, hPsplit, hRsplit, hSsplit]; ring
        _ = (X * (1 - X) ^ 2) ^ j * psQ ^ (14 - 2 * j) *
              (C (cjk j k : ℚ) * (psP ^ (8 - 2 * k) * psR ^ (8 - 2 * k) * psS ^ (4 - k) * toPS (lN k))) := by
              rw [hLXQ, hN k]; ring
    have hRHS_D : subst psLX RHS * D = toPS lRHS := by
      simp only [RHS, subst_add hL, subst_mul hL, subst_C', subst_pow hL, subst_X hL]
      simp only [lRHS, lRHSBase, toPS_lMul, toPS_lAdd, toPS_lScale, toPS_lPow,
        toPS_lp, toPS_lr, toPS_ls, toPS_lq, toPS_lXnum]
      have hLXQ : ∀ j : ℕ, psLX ^ j * psQ ^ (2 * j) = (X * (1 - X) ^ 2) ^ j := by
        intro j; rw [pow_mul, ← mul_pow, psLX_mul_psQ_sq]
      have h3 : psLX ^ 3 * psQ ^ 14 = (X * (1 - X) ^ 2) ^ 3 * psQ ^ 8 := by
        rw [show (14 : ℕ) = 2 * 3 + 8 by omega, pow_add, ← mul_assoc, hLXQ 3]
      have h4 : psLX ^ 4 * psQ ^ 14 = (X * (1 - X) ^ 2) ^ 4 * psQ ^ 6 := by
        rw [show (14 : ℕ) = 2 * 4 + 6 by omega, pow_add, ← mul_assoc, hLXQ 4]
      have h5 : psLX ^ 5 * psQ ^ 14 = (X * (1 - X) ^ 2) ^ 5 * psQ ^ 4 := by
        rw [show (14 : ℕ) = 2 * 5 + 4 by omega, pow_add, ← mul_assoc, hLXQ 5]
      have h6 : psLX ^ 6 * psQ ^ 14 = (X * (1 - X) ^ 2) ^ 6 * psQ ^ 2 := by
        rw [show (14 : ℕ) = 2 * 6 + 2 by omega, pow_add, ← mul_assoc, hLXQ 6]
      have h7 : psLX ^ 7 * psQ ^ 14 = (X * (1 - X) ^ 2) ^ 7 * psQ ^ 0 := by
        rw [show (14 : ℕ) = 2 * 7 by omega, hLXQ 7, pow_zero, mul_one]
      dsimp only [D]
      push_cast
      calc (C (103948668000 : ℚ) * psLX ^ 3 + C (-414143562744 : ℚ) * psLX ^ 4 +
            C (-1058136530640 : ℚ) * psLX ^ 5 + C (-801911343684 : ℚ) * psLX ^ 6 +
            C (1138854670092 : ℚ) * psLX ^ 7) * (psP ^ 9 * psR ^ 9 * psS ^ 5 * psQ ^ 14)
          = (psP ^ 9 * psR ^ 9 * psS ^ 5) *
              (C (103948668000 : ℚ) * (psLX ^ 3 * psQ ^ 14) +
               C (-414143562744 : ℚ) * (psLX ^ 4 * psQ ^ 14) +
               C (-1058136530640 : ℚ) * (psLX ^ 5 * psQ ^ 14) +
               C (-801911343684 : ℚ) * (psLX ^ 6 * psQ ^ 14) +
               C (1138854670092 : ℚ) * (psLX ^ 7 * psQ ^ 14)) := by ring
        _ = _ := by rw [h3, h4, h5, h6, h7]
    change subst psLX LA * D = subst psLX RHS * D
    rw [hLA_D, hRHS_D]
    exact toPS_eq_of_lIsZero lLHS_eq_lRHS
  constructor
  · intro n hn
    rw [← hcoeff_LA n (by omega), hLA_eq_RHS]
    simp only [RHS, map_add, coeff_C_mul, coeff_X_pow]
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    simp [h3, h4, h5, h6, h7]
  · rw [← hcoeff_LA 7 le_rfl, hLA_eq_RHS]
    simp [RHS, coeff_C_mul, coeff_X_pow]

/-! ### Part 4: Algebraic Residue Change-of-Variables (Lagrange–Bürmann) -/

private lemma coeff_deriv_X_mul_inv_pow {U : PowerSeries ℚ} (hU : constantCoeff U ≠ 0)
    (r : ℕ) (hr : 2 ≤ r) :
    coeff (r - 1) (derivative ℚ (X * U) * (psInv U) ^ r) = 0 := by
  have h1 : derivative ℚ (X * U) * (psInv U) ^ r =
      (psInv U) ^ (r - 1) + X * (derivative ℚ U * (psInv U) ^ r) := by
    rw [deriv_mul, derivative_X, one_mul, add_mul]
    congr 1
    · conv_lhs => rw [show r = (r - 1) + 1 by omega]
      rw [pow_succ', ← mul_assoc, mul_psInv hU, one_mul]
    · ring
  have hd := deriv_psInv_pow hU (r - 1)
  rw [show r - 1 + 1 = r by omega] at hd
  have hc := congrArg (coeff (r - 2)) hd
  rw [coeff_derivative, show r - 2 + 1 = r - 1 by omega, map_smul, smul_eq_mul] at hc
  have hne : ((r - 1 : ℕ) : ℚ) ≠ 0 := by
    have : 0 < r - 1 := by omega
    exact_mod_cast (ne_of_gt this)
  have hcast : (((r - 2 : ℕ) : ℚ) + 1) = ((r - 1 : ℕ) : ℚ) := by
    have : r - 2 + 1 = r - 1 := by omega
    exact_mod_cast this
  rw [hcast] at hc
  have hrel : coeff (r - 2) (derivative ℚ U * (psInv U) ^ r) = -coeff (r - 1) ((psInv U) ^ (r - 1)) := by
    have h2 : ((r - 1 : ℕ) : ℚ) * coeff (r - 2) (derivative ℚ U * (psInv U) ^ r) =
        ((r - 1 : ℕ) : ℚ) * (-coeff (r - 1) ((psInv U) ^ (r - 1))) := by
      linarith
    exact mul_left_cancel₀ hne h2
  rw [h1, map_add]
  have h2 : coeff (r - 1) (X * (derivative ℚ U * (psInv U) ^ r)) =
      coeff (r - 2) (derivative ℚ U * (psInv U) ^ r) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega]
    exact coeff_X_mul' _ (r - 2)
  rw [h2, hrel]
  ring

private lemma coeff_subst_mul_deriv_inv_pow {U : PowerSeries ℚ} (hU : constantCoeff U ≠ 0)
    (H : PowerSeries ℚ) (n : ℕ) (hn : 0 < n) :
    coeff (n - 1) (subst (X * U) H * derivative ℚ (X * U) * (psInv U) ^ n) = coeff (n - 1) H := by
  have hL : HasSubst (X * U) := hasSubst_X_mul U
  let R : PowerSeries ℚ := mk (fun m => coeff (m + n) H)
  have hH_decomp : H = (∑ k ∈ Finset.range n, C (coeff k H) * X ^ k) + X ^ n * R := by
    ext m
    rw [map_add, map_sum]
    by_cases hmn : m < n
    · have hR0 : coeff m (X ^ n * R) = 0 := coeff_X_pow_mul_lt R m n hmn
      rw [hR0, add_zero, Finset.sum_eq_single m]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro k _ hkm; simp [coeff_C_mul, coeff_X_pow, Ne.symm hkm]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr hmn))
    · have hsum0 : ∑ k ∈ Finset.range n, coeff m (C (coeff k H) * X ^ k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkm : k ≠ m := by have := Finset.mem_range.mp hk; omega
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hkm]
      rw [hsum0, zero_add]
      have hm_eq : m = (m - n) + n := by omega
      conv_rhs => rw [hm_eq, coeff_X_pow_mul]
      simp [R, ← hm_eq]
  have hsubst_sum : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries ℚ),
      subst (X * U) (∑ i ∈ s, f i) = ∑ i ∈ s, subst (X * U) (f i) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [subst_zero_ps]
    | insert a s ha ih => rw [Finset.sum_insert ha, subst_add hL, ih, Finset.sum_insert ha]
  conv_lhs => rw [hH_decomp]
  rw [subst_add hL, hsubst_sum, subst_mul hL, subst_pow hL, subst_X hL]
  rw [add_mul, add_mul, map_add]
  have htail : coeff (n - 1) ((X * U) ^ n * subst (X * U) R * derivative ℚ (X * U) * (psInv U) ^ n) = 0 := by
    have hrew : (X * U) ^ n * subst (X * U) R * derivative ℚ (X * U) * (psInv U) ^ n =
        X ^ n * (U ^ n * subst (X * U) R * derivative ℚ (X * U) * (psInv U) ^ n) := by
      rw [mul_pow]; ring
    rw [hrew]
    exact coeff_X_pow_mul_lt _ (n - 1) n (by omega)
  rw [htail, add_zero, Finset.sum_mul, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single (n - 1)]
  · rw [subst_mul hL, subst_C', subst_pow hL, subst_X hL]
    have hrew : C (coeff (n - 1) H) * (X * U) ^ (n - 1) * derivative ℚ (X * U) * (psInv U) ^ n =
        C (coeff (n - 1) H) * (X ^ (n - 1) * (1 + X * (derivative ℚ U * psInv U))) := by
      rw [mul_pow, deriv_mul, derivative_X, one_mul]
      have hUcancel : U ^ (n - 1) * (psInv U) ^ n = psInv U := by
        conv_lhs => arg 2; rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_psInv hU, one_pow, one_mul]
      calc C (coeff (n - 1) H) * (X ^ (n - 1) * U ^ (n - 1)) * (U + X * derivative ℚ U) * (psInv U) ^ n
          = C (coeff (n - 1) H) * (X ^ (n - 1) * ((U ^ (n - 1) * (psInv U) ^ n) * U +
              X * (derivative ℚ U * (U ^ (n - 1) * (psInv U) ^ n)))) := by ring
        _ = C (coeff (n - 1) H) * (X ^ (n - 1) * (psInv U * U + X * (derivative ℚ U * psInv U))) := by
              rw [hUcancel]
        _ = C (coeff (n - 1) H) * (X ^ (n - 1) * (1 + X * (derivative ℚ U * psInv U))) := by
              rw [psInv_mul hU]
    rw [hrew, coeff_C_mul]
    have hcoeff_one : coeff (n - 1) (X ^ (n - 1) * (1 + X * (derivative ℚ U * psInv U))) = 1 := by
      have h := coeff_X_pow_mul (1 + X * (derivative ℚ U * psInv U)) (n - 1) 0
      simpa using h
    rw [hcoeff_one, mul_one]
  · intro k hk hkne
    have hkn : k < n := Finset.mem_range.mp hk
    have hlt : k < n - 1 := by omega
    rw [subst_mul hL, subst_C', subst_pow hL, subst_X hL]
    have hrew : C (coeff k H) * (X * U) ^ k * derivative ℚ (X * U) * (psInv U) ^ n =
        C (coeff k H) * (X ^ k * (derivative ℚ (X * U) * (psInv U) ^ (n - k))) := by
      rw [mul_pow]
      have hUcancel : U ^ k * (psInv U) ^ n = (psInv U) ^ (n - k) := by
        conv_lhs => rw [show n = k + (n - k) by omega]
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_psInv hU, one_pow, one_mul]
      calc C (coeff k H) * (X ^ k * U ^ k) * derivative ℚ (X * U) * (psInv U) ^ n
          = C (coeff k H) * (X ^ k * (derivative ℚ (X * U) * (U ^ k * (psInv U) ^ n))) := by ring
        _ = C (coeff k H) * (X ^ k * (derivative ℚ (X * U) * (psInv U) ^ (n - k))) := by
              rw [hUcancel]
    rw [hrew, coeff_C_mul, show n - 1 = (n - k - 1) + k by omega, coeff_X_pow_mul,
      coeff_deriv_X_mul_inv_pow hU (n - k) (by omega), mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-! ### Part 5: Proof of Kurkov's closed-form formula -/

private lemma coeff_inv_one_sub_X_pow (m : ℕ) :
    ∀ k : ℕ, coeff k ((psInv (1 - X : PowerSeries ℚ)) ^ (m + 1)) = (Nat.choose (m + k) k : ℚ) := by
  have h1mX : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by rw [cc_one_sub_X]; norm_num
  have hbase : ∀ k : ℕ, coeff k (psInv (1 - X : PowerSeries ℚ)) = 1 := by
    have heq : psInv (1 - X : PowerSeries ℚ) = 1 + X * psInv (1 - X : PowerSeries ℚ) := by
      have hm := mul_psInv h1mX
      rw [sub_mul, one_mul] at hm
      exact eq_add_of_sub_eq hm
    intro k
    induction k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, constantCoeff_psInv h1mX, cc_one_sub_X]; norm_num
    | succ k ih =>
      conv_lhs => rw [heq]
      simp [ih]
  induction m with
  | zero =>
    intro k
    simp [hbase k]
  | succ m ih =>
    intro k
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i ((psInv (1 - X : PowerSeries ℚ)) ^ (m + 1)) *
        coeff j (psInv (1 - X : PowerSeries ℚ)))]
    simp_rw [ih, hbase, mul_one]
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk]
      have hch : Nat.choose (m + 1 + (k + 1)) (k + 1) =
          Nat.choose (m + 1 + k) k + Nat.choose (m + (k + 1)) (k + 1) := by
        rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, Nat.choose_succ_succ,
          show m + 1 + k = m + (k + 1) by omega, add_comm]
      rw [hch]
      push_cast
      ring

private lemma kurkov_formula {S T V A : PowerSeries ℚ}
    (hS0 : constantCoeff S = 1) (hS2 : S ^ 2 = 1 - 4 * X)
    (hT0 : constantCoeff T = 2) (hT2 : T ^ 2 = 12 * X + 2 * S + 2)
    (hV : 4 * V = 5 + S - T) (hA : A * V = -X * derivative ℚ V) :
    ∀ n : ℕ, 0 < n → coeff n A = OMA.S_oeis_a239230.kurkov n := by
  have hQ : constantCoeff psQ ≠ 0 := by rw [cc_psQ]; norm_num
  have hS_cc : constantCoeff psS ≠ 0 := by rw [cc_psS]; norm_num
  have h1mX : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by rw [cc_one_sub_X]; norm_num
  have h1m2X : constantCoeff (1 - 2 * X : PowerSeries ℚ) ≠ 0 := by simp
  have hUX_cc : constantCoeff psUX ≠ 0 := by rw [cc_psUX]; norm_num
  have hL : HasSubst psLX := hasSubst_X_mul psUX
  have hLy : HasSubst (X * (1 - X : PowerSeries ℚ)) := hasSubst_X_mul (1 - X : PowerSeries ℚ)
  rcases subst_S_T_V_A hS0 hS2 hT0 hT2 hV hA with ⟨_, _, hV_sub, hA_sub⟩
  -- 1. Write A = X * HA and compute coeff n A via Residue Lemma with L_X
  have hA0_cc : constantCoeff A = 0 := by
    have hV0 : constantCoeff V = 1 := by
      have := congrArg constantCoeff hV
      simp only [map_mul, map_sub, map_add, map_ofNat, hS0, hT0] at this
      linarith
    have := congrArg constantCoeff hA
    simp only [map_mul, map_neg, constantCoeff_X, neg_zero, zero_mul, hV0, mul_one] at this
    exact this
  let HA : PowerSeries ℚ := mk (fun k => coeff (k + 1) A)
  have hA_eq : A = X * HA := by
    ext k
    cases k with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hA0_cc
    | succ k => simp [HA]
  have hHA_sub : subst psLX HA * derivative ℚ psLX = (1 - 2 * X) * psInv psS * psInv psQ := by
    have h1 : subst psLX A * derivative ℚ psLX = psLX * ((1 - 2 * X) * psInv psS * psInv psQ) := by
      rw [deriv_psLX]
      have hmul : subst psLX A * ((1 - X) * psP * psR * (psInv psQ) ^ 3) * (psS * psQ ^ 3) =
          psLX * ((1 - 2 * X) * psInv psS * psInv psQ) * (psS * psQ ^ 3) := by
        calc subst psLX A * ((1 - X) * psP * psR * (psInv psQ) ^ 3) * (psS * psQ ^ 3)
            = (1 - X) * (subst psLX A * psP * psR * psS) * (psInv psQ * psQ) ^ 3 := by ring
          _ = (1 - X) * (X * (1 - X) * (1 - 2 * X)) * 1 := by rw [hA_sub, psInv_mul hQ, one_pow]
          _ = (X * (1 - X) ^ 2) * (1 - 2 * X) := by ring
          _ = (psLX * psQ ^ 2) * (1 - 2 * X) * (psInv psS * psS) * (psInv psQ * psQ) := by
                rw [psLX_mul_psQ_sq, psInv_mul hS_cc, psInv_mul hQ]; ring
          _ = psLX * ((1 - 2 * X) * psInv psS * psInv psQ) * (psS * psQ ^ 3) := by ring
      have hu : IsUnit (psS * psQ ^ 3) := by
        apply isUnit_of_constantCoeff_ne_zero; simp [cc_psS, cc_psQ]
      exact hu.mul_right_cancel hmul
    rw [hA_eq, subst_mul hL, subst_X hL] at h1
    have h2 : X * (psUX * (subst psLX HA * derivative ℚ psLX)) =
        X * (psUX * ((1 - 2 * X) * psInv psS * psInv psQ)) := by
      calc X * (psUX * (subst psLX HA * derivative ℚ psLX))
          = psLX * subst psLX HA * derivative ℚ psLX := by simp only [psLX]; ring
        _ = psLX * ((1 - 2 * X) * psInv psS * psInv psQ) := h1
        _ = X * (psUX * ((1 - 2 * X) * psInv psS * psInv psQ)) := by simp only [psLX]; ring
    exact (isUnit_of_constantCoeff_ne_zero hUX_cc).mul_left_cancel (X_mul_cancel h2)
  have hpsInv_UX : psInv psUX = (psInv (1 - X)) ^ 2 * psQ ^ 2 := by
    have hm : psUX * ((psInv (1 - X)) ^ 2 * psQ ^ 2) = 1 := by
      calc psUX * ((psInv (1 - X)) ^ 2 * psQ ^ 2)
          = ((1 - X) * psInv (1 - X)) ^ 2 * (psInv psQ * psQ) ^ 2 := by simp only [psUX]; ring
        _ = 1 := by rw [mul_psInv h1mX, psInv_mul hQ]; ring
    calc psInv psUX = psInv psUX * 1 := (mul_one _).symm
      _ = psInv psUX * (psUX * ((psInv (1 - X)) ^ 2 * psQ ^ 2)) := by rw [hm]
      _ = (psInv psUX * psUX) * ((psInv (1 - X)) ^ 2 * psQ ^ 2) := by ring
      _ = (psInv (1 - X)) ^ 2 * psQ ^ 2 := by rw [psInv_mul hUX_cc, one_mul]
  -- 2. Define Catalan series B from S = 1 - 2 * X * B
  let B : PowerSeries ℚ := mk (fun k => -coeff (k + 1) S / 2)
  have hS_B : 1 - S = 2 * X * B := by
    ext k
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff, hS0]
    | succ k =>
      have h2x : coeff (k + 1) (2 * X * B) = 2 * coeff k B := by
        rw [show (2 : PowerSeries ℚ) * X * B = X * (C (2 : ℚ) * B) by rw [map_ofNat]; ring,
          coeff_X_mul', coeff_C_mul]
      rw [h2x]
      simp [B]
      ring
  have hB_eq : B = 1 + X * B ^ 2 := by
    have hS_eq : S = 1 - 2 * X * B := by
      have := congrArg (fun z => 1 - z) hS_B
      simpa using this
    have hsq : (1 - 2 * X * B) ^ 2 = 1 - 4 * X := by rw [← hS_eq, hS2]
    have h4x : X * (4 * (B - (1 + X * B ^ 2))) = X * 0 := by
      have : (1 - 2 * X * B) ^ 2 - (1 - 4 * X) = 0 := sub_eq_zero.mpr hsq
      calc X * (4 * (B - (1 + X * B ^ 2))) = -((1 - 2 * X * B) ^ 2 - (1 - 4 * X)) := by ring
        _ = 0 := by rw [this, neg_zero]
        _ = X * 0 := by simp
    have h4 := X_mul_cancel h4x
    have hu4 : IsUnit (4 : PowerSeries ℚ) := by
      apply isUnit_of_constantCoeff_ne_zero
      rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm, constantCoeff_C]
      norm_num
    exact sub_eq_zero.mp (hu4.mul_right_eq_zero.mp h4)
  have hB_sub : subst (X * (1 - X : PowerSeries ℚ)) B = psInv (1 - X) := by
    let By := subst (X * (1 - X : PowerSeries ℚ)) B
    have hBy_eq : By = 1 + X * (1 - X) * By ^ 2 := by
      have h := congrArg (subst (X * (1 - X : PowerSeries ℚ))) hB_eq
      simpa [By, subst_add hLy, subst_mul hLy, subst_pow hLy, subst_X hLy, subst_one_ps] using h
    have hfact : ((1 - X) * By - 1) * (1 - X * By) = 0 := by
      calc ((1 - X) * By - 1) * (1 - X * By)
          = By - (1 + X * (1 - X) * By ^ 2) := by ring
        _ = 0 := by rw [← hBy_eq, sub_self]
    have hu : IsUnit (1 - X * By) := by
      apply isUnit_of_constantCoeff_ne_zero; simp
    have hmul1 : (1 - X) * By = 1 := sub_eq_zero.mp (hu.mul_left_eq_zero.mp hfact)
    calc By = (psInv (1 - X) * (1 - X)) * By := by rw [psInv_mul h1mX, one_mul]
      _ = psInv (1 - X) * ((1 - X) * By) := by ring
      _ = psInv (1 - X) := by rw [hmul1, mul_one]
  -- 3. Coefficient of B^n via Residue Lemma with L_y = X * (1 - X)
  have hcoeff_Bn : ∀ (n i : ℕ), 0 < n →
      coeff i (B ^ n) = (n : ℚ) * (Nat.choose (n + 2 * i) i : ℚ) / ((n + 2 * i : ℕ) : ℚ) := by
    intro n i hn
    have hres := coeff_subst_mul_deriv_inv_pow h1mX (B ^ n) (i + 1) (Nat.succ_pos i)
    simp only [Nat.add_sub_cancel] at hres
    rw [subst_pow hLy, hB_sub] at hres
    have hdLy : derivative ℚ (X * (1 - X : PowerSeries ℚ)) = 1 - 2 * X := by
      rw [deriv_mul, derivative_X, one_mul, map_sub, derivative_one, derivative_X]; ring
    rw [hdLy] at hres
    have hpow : (psInv (1 - X)) ^ n * (1 - 2 * X) * (psInv (1 - X)) ^ (i + 1) =
        (1 - 2 * X) * (psInv (1 - X)) ^ (n + i + 1) := by
      rw [show n + i + 1 = n + (i + 1) by omega, pow_add]; ring
    rw [hpow] at hres
    rw [← hres]
    cases i with
    | zero =>
      have hne : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        div_self hne]
      rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_psInv h1mX, cc_one_sub_X]
      simp
    | succ j =>
      have hsplit : (1 - 2 * X) * (psInv (1 - X)) ^ (n + (j + 1) + 1) =
          (psInv (1 - X)) ^ (n + j + 2) - C (2 : ℚ) * (X * (psInv (1 - X)) ^ (n + j + 2)) := by
        simp only [map_ofNat]; ring
      rw [hsplit, map_sub, coeff_C_mul, coeff_X_mul',
        show n + j + 2 = (n + j + 1) + 1 by omega,
        coeff_inv_one_sub_X_pow (n + j + 1) (j + 1),
        coeff_inv_one_sub_X_pow (n + j + 1) j]
      have hch_id : (n + 2 * (j + 1)) * Nat.choose (n + 2 * j + 1) j =
          Nat.choose (n + 2 * (j + 1)) (j + 1) * (j + 1) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ n + 2 * j + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ n + 2 * (j + 1) by omega)
        have hsub : n + 2 * (j + 1) - (j + 1) = n + 2 * j + 1 - j := by omega
        rw [hsub] at h2
        have hfac : (n + 2 * (j + 1)).factorial = (n + 2 * (j + 1)) * (n + 2 * j + 1).factorial := by
          rw [show n + 2 * (j + 1) = (n + 2 * j + 1) + 1 by omega, Nat.factorial_succ]
        have hmul_eq : (n + 2 * (j + 1)) * Nat.choose (n + 2 * j + 1) j *
            (j.factorial * (n + 2 * j + 1 - j).factorial) =
            Nat.choose (n + 2 * (j + 1)) (j + 1) * (j + 1) *
            (j.factorial * (n + 2 * j + 1 - j).factorial) := by
          calc (n + 2 * (j + 1)) * Nat.choose (n + 2 * j + 1) j *
                (j.factorial * (n + 2 * j + 1 - j).factorial)
              = (n + 2 * (j + 1)) * (Nat.choose (n + 2 * j + 1) j *
                j.factorial * (n + 2 * j + 1 - j).factorial) := by ring
            _ = (n + 2 * (j + 1)) * (n + 2 * j + 1).factorial := by rw [h1]
            _ = (n + 2 * (j + 1)).factorial := hfac.symm
            _ = Nat.choose (n + 2 * (j + 1)) (j + 1) * (j + 1).factorial *
                (n + 2 * j + 1 - j).factorial := h2.symm
            _ = Nat.choose (n + 2 * (j + 1)) (j + 1) * ((j + 1) * j.factorial) *
                (n + 2 * j + 1 - j).factorial := by rw [Nat.factorial_succ]
            _ = _ := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul_eq
      have hch_q : ((n + 2 * (j + 1) : ℕ) : ℚ) * (Nat.choose (n + 2 * j + 1) j : ℚ) =
          (Nat.choose (n + 2 * (j + 1)) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
        exact_mod_cast hch_id
      have hne : ((n + 2 * (j + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      have hidx1 : n + j + 1 + (j + 1) = n + 2 * (j + 1) := by omega
      have hidx2 : n + j + 1 + j = n + 2 * j + 1 := by omega
      rw [hidx1, hidx2, eq_div_iff hne]
      have hcast : ((n + 2 * (j + 1) : ℕ) : ℚ) = (n : ℚ) + 2 * ((j + 1 : ℕ) : ℚ) := by
        push_cast; ring
      linear_combination -2 * hch_q + (Nat.choose (n + 2 * (j + 1)) (j + 1) : ℚ) * hcast
  -- 4. Relate coeff n A to coeff (n - 1) (B^n * (1 - X)^(2n - 1) * psInv (1 - 2X))
  intro n hn
  let Qn : PowerSeries ℚ := (1 - X) ^ (2 * n - 1) * psInv (1 - 2 * X)
  have hA_eq_BnQn : coeff n A = coeff (n - 1) (B ^ n * Qn) := by
    have h1 : coeff n A = coeff (n - 1) HA := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, hA_eq, coeff_X_mul']
    rw [h1, ← coeff_subst_mul_deriv_inv_pow hUX_cc HA n hn]
    change coeff (n - 1) (subst psLX HA * derivative ℚ psLX * (psInv psUX) ^ n) = _
    rw [hHA_sub, hpsInv_UX]
    have h2 := coeff_subst_mul_deriv_inv_pow h1mX (B ^ n * Qn) n hn
    rw [← h2]
    congr 1
    have hdLy : derivative ℚ (X * (1 - X : PowerSeries ℚ)) = 1 - 2 * X := by
      rw [deriv_mul, derivative_X, one_mul, map_sub, derivative_one, derivative_X]; ring
    have hsub1mX : subst (X * (1 - X : PowerSeries ℚ)) (1 - X : PowerSeries ℚ) = psQ := by
      rw [subst_sub_ps hLy, subst_one_ps, subst_X hLy]; simp only [psQ]; ring
    have hsub1m2X : subst (X * (1 - X : PowerSeries ℚ)) (1 - 2 * X : PowerSeries ℚ) = psS := by
      rw [subst_sub_ps hLy, subst_one_ps, subst_mul hLy, subst_ofNat 2, subst_X hLy]
      simp only [psS]; ring
    rw [subst_mul hLy, subst_pow hLy, hB_sub, subst_mul hLy, subst_pow hLy, hsub1mX,
      subst_psInv (by rw [map_mul, constantCoeff_X, zero_mul]) h1m2X, hsub1m2X, hdLy]
    have hqpow : psInv psQ * (psQ ^ 2) ^ n = psQ ^ (2 * n - 1) := by
      conv_lhs => rw [← pow_mul, show 2 * n = (2 * n - 1) + 1 by omega]
      rw [pow_succ', ← mul_assoc, psInv_mul hQ, one_mul]
    have h1pow : ((psInv (1 - X)) ^ 2) ^ n = (psInv (1 - X)) ^ n * (psInv (1 - X)) ^ n := by
      rw [← pow_mul, ← pow_add, two_mul]
    calc (1 - 2 * X) * psInv psS * psInv psQ * ((psInv (1 - X)) ^ 2 * psQ ^ 2) ^ n
        = (1 - 2 * X) * psInv psS * (psInv psQ * (psQ ^ 2) ^ n) * ((psInv (1 - X)) ^ 2) ^ n := by
            rw [mul_pow]; ring
      _ = (psInv (1 - X)) ^ n * (psQ ^ (2 * n - 1) * psInv psS) * (1 - 2 * X) *
            (psInv (1 - X)) ^ n := by rw [hqpow, h1pow]; ring
  -- 5. Compute coeff k Qn for k <= n - 1
  have hcoeff_Qn : ∀ i : ℕ, i < n →
      coeff (n - 1 - i) Qn =
        (-1 : ℚ) ^ (n + i - 1) *
          (∑ j ∈ Finset.range (2 * n - 1),
            Polynomial.C ((-1 : ℚ) ^ j) * (1 + Polynomial.X : Polynomial ℚ) ^ (2 * n - 2 - j)).coeff
            (n + i - 1) := by
    intro i hi
    let G : PowerSeries ℚ := ∑ j ∈ Finset.range (2 * n - 1), X ^ j * (1 - X) ^ (2 * n - 2 - j)
    have hG_mul : (1 - 2 * X) * G = (1 - X) ^ (2 * n - 1) - X ^ (2 * n - 1) := by
      have hgeom : ∀ m : ℕ, (1 - 2 * X : PowerSeries ℚ) *
          ∑ j ∈ Finset.range m, X ^ j * (1 - X : PowerSeries ℚ) ^ (m - 1 - j) =
            (1 - X) ^ m - X ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          cases m with
          | zero => simp; ring
          | succ m =>
            rw [Finset.sum_range_succ, mul_add]
            have hshift : ∑ j ∈ Finset.range (m + 1), X ^ j * (1 - X : PowerSeries ℚ) ^ (m + 1 - j) =
                (1 - X) * ∑ j ∈ Finset.range (m + 1), X ^ j * (1 - X : PowerSeries ℚ) ^ (m - j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]; ring
            simp only [Nat.add_sub_cancel] at ihm ⊢
            rw [hshift, ← mul_assoc, mul_comm (1 - 2 * X) (1 - X), mul_assoc, ihm]
            simp only [Nat.sub_self, pow_zero, mul_one]
            rw [pow_succ (1 - X) (m + 1), pow_succ X (m + 1)]
            ring
      simpa [G, show 2 * n - 1 - 1 = 2 * n - 2 by omega] using hgeom (2 * n - 1)
    have hQn_eq : Qn = G + X ^ (2 * n - 1) * psInv (1 - 2 * X) := by
      have h1 : (1 - 2 * X) * Qn = (1 - 2 * X) * (G + X ^ (2 * n - 1) * psInv (1 - 2 * X)) := by
        calc (1 - 2 * X) * Qn = (1 - X) ^ (2 * n - 1) * ((1 - 2 * X) * psInv (1 - 2 * X)) := by
              dsimp only [Qn]; ring
          _ = (1 - X) ^ (2 * n - 1) := by rw [mul_psInv h1m2X, mul_one]
          _ = ((1 - X) ^ (2 * n - 1) - X ^ (2 * n - 1)) + X ^ (2 * n - 1) := by ring
          _ = (1 - 2 * X) * G + X ^ (2 * n - 1) * ((1 - 2 * X) * psInv (1 - 2 * X)) := by
                rw [hG_mul, mul_psInv h1m2X, mul_one]
          _ = (1 - 2 * X) * (G + X ^ (2 * n - 1) * psInv (1 - 2 * X)) := by ring
      exact (isUnit_of_constantCoeff_ne_zero h1m2X).mul_left_cancel h1
    rw [hQn_eq, map_add, coeff_X_pow_mul_lt _ (n - 1 - i) (2 * n - 1) (by omega), add_zero]
    simp only [G, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < 2 * n - 1 := Finset.mem_range.mp hj
    have h1mX_coeff : ∀ (a b : ℕ), coeff b ((1 - X : PowerSeries ℚ) ^ a) =
        (-1 : ℚ) ^ b * (Nat.choose a b : ℚ) := by
      intro a b
      rw [show (1 - X : PowerSeries ℚ) = -X + 1 by ring, add_pow]
      simp only [map_sum, one_pow, mul_one]
      have hterm : ∀ r ∈ Finset.range (a + 1),
          coeff b ((-X : PowerSeries ℚ) ^ r * (Nat.choose a r : PowerSeries ℚ)) =
            if r = b then (-1 : ℚ) ^ b * (Nat.choose a b : ℚ) else 0 := by
        intro r _
        have hrew : (-X : PowerSeries ℚ) ^ r * (Nat.choose a r : PowerSeries ℚ) =
            C ((-1 : ℚ) ^ r * (Nat.choose a r : ℚ)) * X ^ r := by
          rw [neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]; ring
        rw [hrew, coeff_C_mul, coeff_X_pow]
        by_cases hrb : r = b
        · subst hrb; simp
        · simp [hrb, Ne.symm hrb]
      rw [Finset.sum_congr rfl hterm]
      by_cases hba : b ≤ a
      · rw [Finset.sum_ite_eq' (Finset.range (a + 1)) b, if_pos (Finset.mem_range.mpr (by omega))]
      · rw [Finset.sum_ite_eq' (Finset.range (a + 1)) b, if_neg (by intro h; have := Finset.mem_range.mp h; omega)]
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h1pX_coeff : ∀ (a b : ℕ),
        ((1 + Polynomial.X : Polynomial ℚ) ^ a).coeff b = (Nat.choose a b : ℚ) := by
      intro a b
      rw [add_comm (1 : Polynomial ℚ) Polynomial.X, add_pow]
      simp only [Polynomial.finsetSum_coeff, one_pow, mul_one]
      have hterm : ∀ r ∈ Finset.range (a + 1),
          (Polynomial.X ^ r * (Nat.choose a r : Polynomial ℚ)).coeff b =
            if r = b then (Nat.choose a b : ℚ) else 0 := by
        intro r _
        rw [show (Nat.choose a r : Polynomial ℚ) = Polynomial.C (Nat.choose a r : ℚ) by simp,
          mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hrb : r = b
        · subst hrb; simp
        · simp [hrb, Ne.symm hrb]
      rw [Finset.sum_congr rfl hterm]
      by_cases hba : b ≤ a
      · rw [Finset.sum_ite_eq' (Finset.range (a + 1)) b, if_pos (Finset.mem_range.mpr (by omega))]
      · rw [Finset.sum_ite_eq' (Finset.range (a + 1)) b, if_neg (by intro h; have := Finset.mem_range.mp h; omega)]
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [h1pX_coeff]
    by_cases hjk : j ≤ n - 1 - i
    · have hsub : n - 1 - i = (n - 1 - i - j) + j := by omega
      conv_lhs => rw [hsub, coeff_X_pow_mul]
      rw [h1mX_coeff]
      have hsym : Nat.choose (2 * n - 2 - j) (n - 1 - i - j) =
          Nat.choose (2 * n - 2 - j) (n + i - 1) := by
        rw [← Nat.choose_symm (by omega : n - 1 - i - j ≤ 2 * n - 2 - j)]
        congr 1; omega
      rw [hsym]
      have hsign : (-1 : ℚ) ^ (n - 1 - i - j) = (-1 : ℚ) ^ (n + i - 1) * (-1 : ℚ) ^ j := by
        rw [← pow_add]
        have hpar : (n + i - 1 + j) = (n - 1 - i - j) + 2 * (i + j) := by omega
        rw [hpar, pow_add, pow_mul]
        norm_num
      rw [hsign]
      ring
    · rw [coeff_X_pow_mul_lt _ (n - 1 - i) j (by omega)]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  -- 6. Combine by coeff_mul!
  rw [hA_eq_BnQn, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => coeff i (B ^ n) * coeff k Qn), Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
  simp only [OMA.S_oeis_a239230.kurkov]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  rw [hcoeff_Bn n i hn, hcoeff_Qn i hin]
  ring

end OEISA239230

theorem OMA.solution : type_of% @OMA.S_oeis_a239230.main := by
  intro S T V A hS0 hS2 hT0 hT2 hV hA
  rcases OEISA239230.subst_S_T_V_A hS0 hS2 hT0 hT2 hV hA with ⟨_, _, _, hA_sub⟩
  rcases OEISA239230.recurrence_and_residual7 hA_sub with ⟨hrec, hres7⟩
  exact ⟨hrec, hres7, OEISA239230.kurkov_formula hS0 hS2 hT0 hT2 hV hA⟩
