import OMAStatements.S_oeis_a290575
import Mathlib

namespace OMA.P_oeis_a290575

open scoped BigOperators
open OMA.S_oeis_a290575

/-!
### Section 1: Elementary Binomial and Legendre Polynomial Identities
-/

private lemma choose_succ_mul_eq (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  have h := Nat.add_one_mul_choose_eq n k
  linarith

private lemma choose_double_succ (r : ℕ) :
    (r + 1) * (2 * (r + 1)).choose (r + 1) = 2 * (2 * r + 1) * (2 * r).choose r := by
  have h1 : (r + 1) * (2 * r + 2).choose (r + 1) = (2 * r + 2) * (2 * r + 1).choose r :=
    choose_succ_mul_eq (2 * r + 1) r
  have h2 : (r + 1) * (2 * r + 1).choose (r + 1) = (2 * r + 1) * (2 * r).choose r :=
    choose_succ_mul_eq (2 * r) r
  have hsym : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
    rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1)]
    congr 1; omega
  rw [hsym] at h2
  have h3 : (r + 1) * ((r + 1) * (2 * (r + 1)).choose (r + 1)) =
      (r + 1) * (2 * (2 * r + 1) * (2 * r).choose r) := by
    have h2r : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h2r, h1]
    calc (r + 1) * ((2 * r + 2) * (2 * r + 1).choose r)
        = (2 * r + 2) * ((r + 1) * (2 * r + 1).choose r) := by ring
      _ = (2 * r + 2) * ((2 * r + 1) * (2 * r).choose r) := by rw [h2]
      _ = (r + 1) * (2 * (2 * r + 1) * (2 * r).choose r) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h3

private lemma choose_step_sym (r s : ℕ) :
    (s + 1) * (r + s + 1).choose (s + 1) = (r + 1) * (r + s + 1).choose s := by
  have h1 := choose_succ_mul_eq (r + s) s
  have h2 := choose_succ_mul_eq (r + s) r
  have hs1 : (r + s + 1).choose (r + 1) = (r + s + 1).choose s := by
    rw [← Nat.choose_symm (by omega : s ≤ r + s + 1)]
    congr 1; omega
  have hs2 : (r + s).choose r = (r + s).choose s := by
    rw [← Nat.choose_symm (by omega : s ≤ r + s)]
    congr 1; omega
  rw [hs1, hs2] at h2
  linarith

private lemma B_recurrence (r s : ℕ) :
    ((2 * s + 1 : ℤ) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r + 2) *
      (1 - Polynomial.X) ^ (2 * s)).coeff (r + s + 1)) +
    ((2 * r + 1 : ℤ) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r) *
      (1 - Polynomial.X) ^ (2 * s + 2)).coeff (r + s + 1)) = 0 := by
  set g : Polynomial ℤ := (1 + Polynomial.X) ^ (2 * r + 1) * (1 - Polynomial.X) ^ (2 * s + 1)
  have hder : Polynomial.derivative g =
      (2 * r + 1 : Polynomial ℤ) * (1 + Polynomial.X) ^ (2 * r) * (1 - Polynomial.X) ^ (2 * s + 1) -
      (2 * s + 1 : Polynomial ℤ) * (1 + Polynomial.X) ^ (2 * r + 1) * (1 - Polynomial.X) ^ (2 * s) := by
    have hp1 : Polynomial.derivative ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r + 1)) =
        (2 * r + 1 : Polynomial ℤ) * (1 + Polynomial.X) ^ (2 * r) := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_add, mul_one, Nat.add_sub_cancel]
      simp [map_add, map_mul, map_natCast]
    have hp2 : Polynomial.derivative ((1 - Polynomial.X : Polynomial ℤ) ^ (2 * s + 1)) =
        -((2 * s + 1 : Polynomial ℤ) * (1 - Polynomial.X) ^ (2 * s)) := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, Nat.add_sub_cancel]
      simp [map_add, map_mul, map_natCast]
    simp only [g, Polynomial.derivative_mul, hp1, hp2]
    ring
  have hid : 2 * (Polynomial.X * Polynomial.derivative g - (r + s + 1 : Polynomial ℤ) * g) =
      -((2 * s + 1 : Polynomial ℤ) * ((1 + Polynomial.X) ^ (2 * r + 2) * (1 - Polynomial.X) ^ (2 * s)) +
        (2 * r + 1 : Polynomial ℤ) * ((1 + Polynomial.X) ^ (2 * r) * (1 - Polynomial.X) ^ (2 * s + 2))) := by
    rw [hder]
    simp only [g]
    have h1 : (1 + Polynomial.X : Polynomial ℤ) ^ (2 * r + 2) = (1 + Polynomial.X) ^ (2 * r) * (1 + Polynomial.X) ^ 2 := by
      rw [← pow_add]
    have h2 : (1 + Polynomial.X : Polynomial ℤ) ^ (2 * r + 1) = (1 + Polynomial.X) ^ (2 * r) * (1 + Polynomial.X) := by
      rw [← pow_succ]
    have h3 : (1 - Polynomial.X : Polynomial ℤ) ^ (2 * s + 2) = (1 - Polynomial.X) ^ (2 * s) * (1 - Polynomial.X) ^ 2 := by
      rw [← pow_add]
    have h4 : (1 - Polynomial.X : Polynomial ℤ) ^ (2 * s + 1) = (1 - Polynomial.X) ^ (2 * s) * (1 - Polynomial.X) := by
      rw [← pow_succ]
    rw [h1, h2, h3, h4]
    ring
  have hcoeff := congr_arg (fun p : Polynomial ℤ => p.coeff (r + s + 1)) hid
  have hlhs : (2 * (Polynomial.X * Polynomial.derivative g - (r + s + 1 : Polynomial ℤ) * g)).coeff
      (r + s + 1) = 0 := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative]
    have hnat : ((r + s + 1 : Polynomial ℤ) * g).coeff (r + s + 1) =
        (r + s + 1 : ℤ) * g.coeff (r + s + 1) := by
      have : (r + s + 1 : Polynomial ℤ) = Polynomial.C (r + s + 1 : ℤ) := by
        simp [map_add, map_natCast]
      rw [this, Polynomial.coeff_C_mul]
    rw [hnat]
    push_cast
    ring
  rw [hlhs] at hcoeff
  have hrhs : (-((2 * s + 1 : Polynomial ℤ) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r + 2) * (1 - Polynomial.X) ^ (2 * s)) +
        (2 * r + 1 : Polynomial ℤ) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r) * (1 - Polynomial.X) ^ (2 * s + 2)))).coeff
      (r + s + 1) =
      -((2 * s + 1 : ℤ) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r + 2) * (1 - Polynomial.X) ^ (2 * s)).coeff (r + s + 1) +
        (2 * r + 1 : ℤ) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r) * (1 - Polynomial.X) ^ (2 * s + 2)).coeff (r + s + 1)) := by
    have hc1 : (2 * s + 1 : Polynomial ℤ) = Polynomial.C (2 * s + 1 : ℤ) := by
      simp [map_add, map_mul, map_natCast]
    have hc2 : (2 * r + 1 : Polynomial ℤ) = Polynomial.C (2 * r + 1 : ℤ) := by
      simp [map_add, map_mul, map_natCast]
    rw [Polynomial.coeff_neg, Polynomial.coeff_add, hc1, hc2,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rw [hrhs] at hcoeff
  linarith

private lemma one_add_X_pow_coeff (n k : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ n).coeff k = (n.choose k : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ b : ℕ, (Polynomial.X ^ b * (1 : Polynomial ℤ) ^ (n - b) * (n.choose b : Polynomial ℤ)).coeff k =
      if b = k then (n.choose b : ℤ) else 0 := by
    intro b
    have hre : Polynomial.X ^ b * (1 : Polynomial ℤ) ^ (n - b) * (n.choose b : Polynomial ℤ) =
        Polynomial.C (n.choose b : ℤ) * Polynomial.X ^ b := by
      simp only [one_pow, mul_one, map_natCast]; ring
    rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : b = k
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hk : k < n + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_range] at hb
    simp [show b ≠ k by omega]

private lemma one_sub_X_pow_coeff (n k : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff k = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  rw [sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ b : ℕ,
      ((-Polynomial.X : Polynomial ℤ) ^ b * (1 : Polynomial ℤ) ^ (n - b) * (n.choose b : Polynomial ℤ)).coeff k =
      if b = k then (-1 : ℤ) ^ b * (n.choose b : ℤ) else 0 := by
    intro b
    have hre : (-Polynomial.X : Polynomial ℤ) ^ b * (1 : Polynomial ℤ) ^ (n - b) * (n.choose b : Polynomial ℤ) =
        Polynomial.C ((-1 : ℤ) ^ b * (n.choose b : ℤ)) * Polynomial.X ^ b := by
      rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : b = k
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hk : k < n + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp only [Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_range] at hb
    simp [show b ≠ k by omega]

private lemma B_lemma (r s : ℕ) :
    ((r + s).choose s : ℤ) *
      ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r) * (1 - Polynomial.X) ^ (2 * s)).coeff (r + s) =
    (-1 : ℤ) ^ s * ((2 * r).choose r * (2 * s).choose s : ℤ) := by
  induction s generalizing r with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, mul_zero, pow_zero, mul_one, Nat.cast_one, one_mul]
    exact one_add_X_pow_coeff (2 * r) r
  | succ s ih =>
    have hrec := B_recurrence r s
    have hih := ih (r + 1)
    have hrs : r + 1 + s = r + s + 1 := by omega
    rw [hrs] at hih
    have h2r : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h2r] at hih
    have hstep : ((s + 1 : ℤ) * ((r + s + 1).choose (s + 1) : ℤ)) =
        (r + 1 : ℤ) * ((r + s + 1).choose s : ℤ) := by
      exact_mod_cast choose_step_sym r s
    have hd1 : ((r + 1 : ℤ) * ((2 * (r + 1)).choose (r + 1) : ℤ)) =
        2 * (2 * r + 1 : ℤ) * ((2 * r).choose r : ℤ) := by
      exact_mod_cast choose_double_succ r
    have hd2 : ((s + 1 : ℤ) * ((2 * (s + 1)).choose (s + 1) : ℤ)) =
        2 * (2 * s + 1 : ℤ) * ((2 * s).choose s : ℤ) := by
      exact_mod_cast choose_double_succ s
    have h2s : 2 * (s + 1) = 2 * s + 2 := by omega
    rw [h2s] at hd2 ⊢
    set A := ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r + 2) *
      (1 - Polynomial.X) ^ (2 * s)).coeff (r + s + 1)
    set B := ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * r) *
      (1 - Polynomial.X) ^ (2 * s + 2)).coeff (r + s + 1)
    have hmul : ((2 * r + 1 : ℤ) * (s + 1 : ℤ)) * (((r + (s + 1)).choose (s + 1) : ℤ) * B) =
        ((2 * r + 1 : ℤ) * (s + 1 : ℤ)) *
        ((-1 : ℤ) ^ (s + 1) * ((2 * r).choose r * (2 * s + 2).choose (s + 1) : ℤ)) := by
      have hidx : r + (s + 1) = r + s + 1 := by omega
      rw [hidx]
      have h1 : (2 * r + 1 : ℤ) * B = -(2 * s + 1 : ℤ) * A := by linarith
      calc ((2 * r + 1 : ℤ) * (s + 1 : ℤ)) * (((r + s + 1).choose (s + 1) : ℤ) * B)
          = ((s + 1 : ℤ) * ((r + s + 1).choose (s + 1) : ℤ)) * ((2 * r + 1 : ℤ) * B) := by ring
        _ = ((r + 1 : ℤ) * ((r + s + 1).choose s : ℤ)) * (-(2 * s + 1 : ℤ) * A) := by
            rw [hstep, h1]
        _ = -(2 * s + 1 : ℤ) * (r + 1 : ℤ) * (((r + s + 1).choose s : ℤ) * A) := by ring
        _ = -(2 * s + 1 : ℤ) * (r + 1 : ℤ) *
            ((-1 : ℤ) ^ s * ((2 * r + 2).choose (r + 1) * (2 * s).choose s : ℤ)) := by rw [hih]
        _ = (-1 : ℤ) ^ (s + 1) *
            (((r + 1 : ℤ) * ((2 * r + 2).choose (r + 1) : ℤ)) *
             ((2 * s + 1 : ℤ) * ((2 * s).choose s : ℤ))) := by
            rw [pow_succ]; ring
        _ = (-1 : ℤ) ^ (s + 1) *
            ((2 * (2 * r + 1 : ℤ) * ((2 * r).choose r : ℤ)) *
             ((2 * s + 1 : ℤ) * ((2 * s).choose s : ℤ))) := by
            rw [← h2r, hd1]
        _ = (2 * r + 1 : ℤ) * (-1 : ℤ) ^ (s + 1) * ((2 * r).choose r : ℤ) *
            (2 * (2 * s + 1 : ℤ) * ((2 * s).choose s : ℤ)) := by ring
        _ = (2 * r + 1 : ℤ) * (-1 : ℤ) ^ (s + 1) * ((2 * r).choose r : ℤ) *
            ((s + 1 : ℤ) * ((2 * s + 2).choose (s + 1) : ℤ)) := by rw [← hd2]
        _ = ((2 * r + 1 : ℤ) * (s + 1 : ℤ)) *
            ((-1 : ℤ) ^ (s + 1) * ((2 * r).choose r * (2 * s + 2).choose (s + 1) : ℤ)) := by
            ring
    have hne : (2 * r + 1 : ℤ) * (s + 1 : ℤ) ≠ 0 := by positivity
    have hres := mul_left_cancel₀ hne hmul
    simpa only [show r + (s + 1) = r + s + 1 by omega] using hres

private lemma B_odd (n m : ℕ) (hm : m ≤ n) (hodd : (n - m) % 2 = 1) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) *
      (1 - Polynomial.X) ^ (n - m)).coeff n = 0 := by
  rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((1 - Polynomial.X : Polynomial ℤ) ^ (n - m)).coeff k *
      ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m)).coeff (n - k) =
      ∑ k ∈ Finset.range (n - m + 1),
      ((-1 : ℤ) ^ k * ((n - m).choose k : ℤ)) * ((n + m).choose (n - k) : ℤ) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n - m + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_add_X_pow_coeff, one_sub_X_pow_coeff]
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [one_sub_X_pow_coeff, Nat.choose_eq_zero_of_lt (by omega : n - m < k)]
      simp
  change ∑ k ∈ Finset.range (n + 1),
      ((1 - Polynomial.X : Polynomial ℤ) ^ (n - m)).coeff k *
      ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m)).coeff (n - k) = 0
  rw [hsum]
  set S := ∑ k ∈ Finset.range (n - m + 1),
      ((-1 : ℤ) ^ k * ((n - m).choose k : ℤ)) * ((n + m).choose (n - k) : ℤ)
  have hrefl : S = -S := by
    dsimp only [S]
    have h1 := Finset.sum_range_reflect
      (fun k => ((-1 : ℤ) ^ k * ((n - m).choose k : ℤ)) * ((n + m).choose (n - k) : ℤ))
      (n - m + 1)
    conv_lhs => rw [← h1]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hk' : n - m + 1 - 1 - k = (n - m) - k := by omega
    rw [hk']
    have hc1 : (n - m).choose (n - m - k) = (n - m).choose k :=
      Nat.choose_symm (by omega)
    have hc2 : (n + m).choose (n - (n - m - k)) = (n + m).choose (n - k) := by
      have heq : n - (n - m - k) = m + k := by omega
      rw [heq, ← Nat.choose_symm (by omega : m + k ≤ n + m)]
      congr 1; omega
    have hpow : (-1 : ℤ) ^ (n - m - k) = -((-1 : ℤ) ^ k) := by
      have hpar : (n - m - k) + k = n - m := by omega
      have hmul : (-1 : ℤ) ^ (n - m - k) * (-1 : ℤ) ^ k = -1 := by
        rw [← pow_add, hpar]
        obtain ⟨q, hq⟩ : ∃ q, n - m = 2 * q + 1 := ⟨(n - m) / 2, by omega⟩
        rw [hq, pow_succ, pow_mul]
        norm_num
      have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ (n - m - k)
          = (-1 : ℤ) ^ (n - m - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (n - m - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
        _ = -((-1 : ℤ) ^ k) := by rw [hmul]; ring
    rw [hc1, hc2, hpow]
    ring
  linarith

private lemma sum_central_binom_mul (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 * j).choose j * (2 * (n - j)).choose (n - j) = 4 ^ n := by
  have hz : (∑ j ∈ Finset.range (n + 1),
      ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℤ)) = (4 : ℤ) ^ n := by
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℤ) =
        (Polynomial.C (n.choose j : ℤ) *
          (((1 + Polynomial.X : Polynomial ℤ) ^ 2) ^ (n - j) *
           (-((1 - Polynomial.X : Polynomial ℤ) ^ 2)) ^ j)).coeff n := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hb := B_lemma (n - j) j
      have hnj : n - j + j = n := by omega
      rw [hnj] at hb
      have hpow1 : ((1 + Polynomial.X : Polynomial ℤ) ^ 2) ^ (n - j) =
          (1 + Polynomial.X) ^ (2 * (n - j)) := by rw [← pow_mul]
      have hpow2 : (-((1 - Polynomial.X : Polynomial ℤ) ^ 2)) ^ j =
          Polynomial.C ((-1 : ℤ) ^ j) * (1 - Polynomial.X) ^ (2 * j) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        congr 1; simp
      rw [hpow1, hpow2]
      have hrew : Polynomial.C (n.choose j : ℤ) *
          ((1 + Polynomial.X) ^ (2 * (n - j)) *
           (Polynomial.C ((-1 : ℤ) ^ j) * (1 - Polynomial.X) ^ (2 * j))) =
          Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) *
          ((1 + Polynomial.X) ^ (2 * (n - j)) * (1 - Polynomial.X) ^ (2 * j)) := by
        rw [map_mul]; ring
      rw [hrew, Polynomial.coeff_C_mul]
      have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℤ)
          = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) *
            ((2 * (n - j)).choose (n - j) * (2 * j).choose j : ℤ) := by
            rw [hsq, one_mul]; ring
        _ = (-1 : ℤ) ^ j * ((-1 : ℤ) ^ j *
            ((2 * (n - j)).choose (n - j) * (2 * j).choose j : ℤ)) := by ring
        _ = (-1 : ℤ) ^ j * ((n.choose j : ℤ) *
            ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - j)) *
             (1 - Polynomial.X) ^ (2 * j)).coeff n) := by rw [← hb]
        _ = (-1 : ℤ) ^ j * (n.choose j : ℤ) *
            ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - j)) *
             (1 - Polynomial.X) ^ (2 * j)).coeff n := by ring
      rfl
    rw [Finset.sum_congr rfl hterm, ← Polynomial.finsetSum_coeff]
    have hbin : ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (n.choose j : ℤ) *
          (((1 + Polynomial.X : Polynomial ℤ) ^ 2) ^ (n - j) *
           (-((1 - Polynomial.X : Polynomial ℤ) ^ 2)) ^ j) =
        ((1 + Polynomial.X : Polynomial ℤ) ^ 2 + (-((1 - Polynomial.X : Polynomial ℤ) ^ 2))) ^ n := by
      rw [add_comm ((1 + Polynomial.X : Polynomial ℤ) ^ 2),
        add_pow (-((1 - Polynomial.X : Polynomial ℤ) ^ 2)) ((1 + Polynomial.X : Polynomial ℤ) ^ 2) n]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_natCast]; ring
    rw [hbin]
    have h4x : (1 + Polynomial.X : Polynomial ℤ) ^ 2 + (-((1 - Polynomial.X : Polynomial ℤ) ^ 2)) =
        Polynomial.C 4 * Polynomial.X := by
      simp only [map_ofNat]; ring
    rw [h4x, mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  exact_mod_cast hz

private lemma iterate_derivative_X_pow (k m : ℕ) :
    (Polynomial.derivative : Polynomial ℤ → Polynomial ℤ)^[k] (Polynomial.X ^ m) =
      if k ≤ m then Polynomial.C (m.descFactorial k : ℤ) * Polynomial.X ^ (m - k) else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih m]
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      by_cases hkm1 : k + 1 ≤ m
      · simp only [hkm1, ↓reduceIte]
        have hsub : m - k - 1 = m - (k + 1) := by omega
        rw [hsub]
        have hdf : (m.descFactorial (k + 1) : ℤ) = (m.descFactorial k : ℤ) * ((m - k : ℕ) : ℤ) := by
          rw [Nat.descFactorial_succ]; push_cast; ring
        rw [hdf, map_mul]; ring
      · have hmk : m - k = 0 := by omega
        simp [hkm1, hmk]
    · have hkm1 : ¬ k + 1 ≤ m := by omega
      simp [hkm, hkm1]

private lemma iterate_derivative_X_add_C_pow (c : ℤ) (k m : ℕ) (hkm : k ≤ m) :
    (Polynomial.derivative : Polynomial ℤ → Polynomial ℤ)^[k] ((Polynomial.X + Polynomial.C c) ^ m) =
      Polynomial.C (m.descFactorial k : ℤ) * (Polynomial.X + Polynomial.C c) ^ (m - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
    have hsub : m - k - 1 = m - (k + 1) := by omega
    rw [hsub]
    have hdf : (m.descFactorial (k + 1) : ℤ) = (m.descFactorial k : ℤ) * ((m - k : ℕ) : ℤ) := by
      rw [Nat.descFactorial_succ]; push_cast; ring
    rw [hdf, map_mul]; ring

private lemma iterate_derivative_sum (m : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial ℤ) :
    (Polynomial.derivative : Polynomial ℤ → Polynomial ℤ)^[m] (∑ k ∈ s, f k) =
      ∑ k ∈ s, (Polynomial.derivative : Polynomial ℤ → Polynomial ℤ)^[m] (f k) := by
  induction m with
  | zero => simp
  | succ m ihm => simp only [Function.iterate_succ_apply', ihm, map_sum]

private lemma iterate_derivative_C_mul (m : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    (Polynomial.derivative : Polynomial ℤ → Polynomial ℤ)^[m] (Polynomial.C c * p) =
      Polynomial.C c * (Polynomial.derivative : Polynomial ℤ → Polynomial ℤ)^[m] p := by
  induction m with
  | zero => simp
  | succ m ihm => simp only [Function.iterate_succ_apply', ihm, Polynomial.derivative_C_mul]

private lemma legendre_L1_eq_L2 (n : ℕ) :
    (∑ k ∈ Finset.range (n / 2 + 1),
      Polynomial.C ((-1 : ℤ) ^ k * (n.choose k * (2 * n - 2 * k).choose n : ℤ)) *
        Polynomial.X ^ (n - 2 * k)) =
    ∑ m ∈ Finset.range (n + 1),
      Polynomial.C (((n.choose m) ^ 2 : ℤ)) *
        (Polynomial.X + 1) ^ m * (Polynomial.X - 1) ^ (n - m) := by
  set D := (Polynomial.derivative : Polynomial ℤ → Polynomial ℤ)
  have h1 : D^[n] ((Polynomial.X ^ 2 - 1) ^ n) =
      Polynomial.C (n.factorial : ℤ) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℤ) ^ k * (n.choose k * (2 * n - 2 * k).choose n : ℤ)) *
          Polynomial.X ^ (n - 2 * k) := by
    have hbin : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * Polynomial.X ^ (2 * n - 2 * k) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [← pow_mul, show 2 * (n - k) = 2 * n - 2 * k by omega, map_mul]
      have h1 : (-1 : Polynomial ℤ) ^ k = Polynomial.C ((-1 : ℤ) ^ k) := by simp
      have h2 : (n.choose k : Polynomial ℤ) = Polynomial.C (n.choose k : ℤ) := by simp
      rw [h1, h2]; ring
    rw [hbin, iterate_derivative_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [iterate_derivative_C_mul, iterate_derivative_X_pow]
      have hle : n ≤ 2 * n - 2 * k := by omega
      simp only [hle, ↓reduceIte]
      have hsub : 2 * n - 2 * k - n = n - 2 * k := by omega
      rw [hsub]
      have hdf : ((2 * n - 2 * k).descFactorial n : ℤ) =
          (n.factorial : ℤ) * ((2 * n - 2 * k).choose n : ℤ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (2 * n - 2 * k) n)
      rw [hdf]
      simp only [map_mul]
      ring
    · intro k hk0 hk
      simp only [Finset.mem_range, not_lt] at hk0 hk
      rw [iterate_derivative_C_mul, iterate_derivative_X_pow]
      have hlt : ¬ n ≤ 2 * n - 2 * k := by omega
      simp [hlt]
  have h2 : D^[n] ((Polynomial.X ^ 2 - 1) ^ n) =
      Polynomial.C (n.factorial : ℤ) *
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (((n.choose m) ^ 2 : ℤ)) *
          (Polynomial.X + 1) ^ m * (Polynomial.X - 1) ^ (n - m) := by
    have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ n =
        (Polynomial.X + 1) ^ n * (Polynomial.X - 1) ^ n := by
      rw [← mul_pow]; ring
    rw [hfac, Polynomial.iterate_derivative_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_range] at hm
    have hmle : m ≤ n := by omega
    have hadd : Polynomial.X + (1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 := by simp
    have hsub : Polynomial.X - (1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) := by
      simp [sub_eq_add_neg]
    rw [hadd, hsub, iterate_derivative_X_add_C_pow 1 (n - m) n (by omega),
      iterate_derivative_X_add_C_pow (-1) m n hmle]
    rw [← hadd, ← hsub, show n - (n - m) = m by omega]
    have hsmul : n.choose m •
        (Polynomial.C (n.descFactorial (n - m) : ℤ) * (Polynomial.X + 1) ^ m *
          (Polynomial.C (n.descFactorial m : ℤ) * (Polynomial.X - 1) ^ (n - m))) =
        Polynomial.C ((n.choose m : ℤ) * (n.descFactorial (n - m) : ℤ) *
          (n.descFactorial m : ℤ)) * ((Polynomial.X + 1) ^ m * (Polynomial.X - 1) ^ (n - m)) := by
      rw [nsmul_eq_mul, map_mul, map_mul]
      have : (n.choose m : Polynomial ℤ) = Polynomial.C (n.choose m : ℤ) := by simp
      rw [this]; ring
    rw [hsmul]
    have hcoef : (n.choose m : ℤ) * (n.descFactorial (n - m) : ℤ) * (n.descFactorial m : ℤ) =
        (n.factorial : ℤ) * ((n.choose m) ^ 2 : ℤ) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n m
      have h2 := Nat.descFactorial_eq_factorial_mul_choose n (n - m)
      have h3 := Nat.choose_mul_factorial_mul_factorial hmle
      have hsym : n.choose (n - m) = n.choose m := Nat.choose_symm hmle
      rw [hsym] at h2
      have hnat : n.choose m * n.descFactorial (n - m) * n.descFactorial m =
          n.factorial * (n.choose m) ^ 2 := by
        rw [h1, h2]
        calc n.choose m * ((n - m).factorial * n.choose m) * (m.factorial * n.choose m)
            = (n.choose m * m.factorial * (n - m).factorial) * (n.choose m) ^ 2 := by ring
          _ = n.factorial * (n.choose m) ^ 2 := by rw [h3]
      exact_mod_cast hnat
    rw [hcoef, map_mul]; ring
  have heq := h1.symm.trans h2
  ext d
  have hcd := congr_arg (fun p : Polynomial ℤ => p.coeff d) heq
  simp only [Polynomial.coeff_C_mul] at hcd
  exact mul_left_cancel₀ (by positivity : (n.factorial : ℤ) ≠ 0) hcd

private lemma legendre_L2_eq_L4 (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
      Polynomial.C (((n.choose m) ^ 2 : ℤ)) *
        (Polynomial.X + 1) ^ m * (Polynomial.X - 1) ^ (n - m)) =
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k * (n + k).choose k : ℤ) * (-2 : ℤ) ^ (n - k)) *
        (Polynomial.X + 1) ^ k := by
  have hexp : ∀ m ∈ Finset.range (n + 1),
      Polynomial.C (((n.choose m) ^ 2 : ℤ)) *
        (Polynomial.X + 1) ^ m * (Polynomial.X - 1) ^ (n - m) =
      ∑ j ∈ Finset.range (n - m + 1),
        Polynomial.C (((n.choose m) ^ 2 : ℤ) * ((n - m).choose j : ℤ) * (-2 : ℤ) ^ (n - m - j)) *
          (Polynomial.X + 1) ^ (m + j) := by
    intro m _
    have hxm : Polynomial.X - (1 : Polynomial ℤ) = (Polynomial.X + 1) + Polynomial.C (-2) := by
      simp; ring
    rw [hxm, add_pow (Polynomial.X + 1) (Polynomial.C (-2)) (n - m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, map_mul, map_mul, map_pow]
    have hc : ((n - m).choose j : Polynomial ℤ) = Polynomial.C ((n - m).choose j : ℤ) := by simp
    have hp : (Polynomial.C (-2 : ℤ)) ^ (n - m - j) = Polynomial.C ((-2 : ℤ) ^ (n - m - j)) :=
      (map_pow _ _ _).symm
    rw [hc, hp]; ring
  rw [Finset.sum_congr rfl hexp]
  have hreidx : ∑ m ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n - m + 1),
        Polynomial.C (((n.choose m) ^ 2 : ℤ) * ((n - m).choose j : ℤ) * (-2 : ℤ) ^ (n - m - j)) *
          (Polynomial.X + 1) ^ (m + j) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.range (k + 1),
          Polynomial.C (((n.choose m) ^ 2 : ℤ) * ((n - m).choose (k - m) : ℤ) * (-2 : ℤ) ^ (n - k))) *
          (Polynomial.X + 1) ^ k := by
    rw [Finset.sum_sigma']
    trans (∑ p ∈ (Finset.range (n + 1)).sigma (fun k : ℕ => Finset.range (k + 1)),
        Polynomial.C (((n.choose p.2) ^ 2 : ℤ) * ((n - p.2).choose (p.1 - p.2) : ℤ) * (-2 : ℤ) ^ (n - p.1)) *
          (Polynomial.X + 1) ^ p.1 : Polynomial ℤ)
    · refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro ⟨m, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨m1, j1⟩ _ ⟨m2, j2⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨h1, h2⟩
        have hj : j1 = j2 := by omega
        subst h2; subst hj; rfl
      · intro ⟨k, m⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨m, k - m⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro ⟨m, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have h1 : m + j - m = j := by omega
        have h2 : n - (m + j) = n - m - j := by omega
        rw [h1, h2]
    · rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
  rw [hreidx]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  congr 1
  rw [← map_sum]
  congr 1
  have hnat : ∑ m ∈ Finset.range (k + 1), (n.choose m) ^ 2 * (n - m).choose (k - m) =
      n.choose k * (n + k).choose k := by
    have hstep : ∀ m ∈ Finset.range (k + 1),
        (n.choose m) ^ 2 * (n - m).choose (k - m) =
        n.choose k * (n.choose m * k.choose (k - m)) := by
      intro m hm
      simp only [Finset.mem_range] at hm
      have h1 : n.choose m * (n - m).choose (k - m) = n.choose k * k.choose m := by
        have hmul : m.factorial * (n - m).factorial * ((k - m).factorial * (n - k).factorial) *
            (n.choose m * (n - m).choose (k - m)) =
            m.factorial * (n - m).factorial * ((k - m).factorial * (n - k).factorial) *
            (n.choose k * k.choose m) := by
          have f1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n)
          have f2 := Nat.choose_mul_factorial_mul_factorial (by omega : k - m ≤ n - m)
          have f3 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
          have f4 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ k)
          rw [show n - m - (k - m) = n - k by omega] at f2
          calc m.factorial * (n - m).factorial * ((k - m).factorial * (n - k).factorial) *
                (n.choose m * (n - m).choose (k - m))
              = (n.choose m * m.factorial * (n - m).factorial) *
                ((n - m).choose (k - m) * (k - m).factorial * (n - k).factorial) := by ring
            _ = n.factorial * (n - m).factorial := by rw [f1, f2]
            _ = (n.choose k * k.factorial * (n - k).factorial) * (n - m).factorial := by rw [f3]
            _ = (n.choose k * (k.choose m * m.factorial * (k - m).factorial) * (n - k).factorial) *
                (n - m).factorial := by rw [← f4]
            _ = m.factorial * (n - m).factorial * ((k - m).factorial * (n - k).factorial) *
                (n.choose k * k.choose m) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      have hsym2 : k.choose (k - m) = k.choose m := Nat.choose_symm (by omega)
      rw [hsym2]
      calc (n.choose m) ^ 2 * (n - m).choose (k - m)
          = n.choose m * (n.choose m * (n - m).choose (k - m)) := by ring
        _ = n.choose m * (n.choose k * k.choose m) := by rw [h1]
        _ = n.choose k * (n.choose m * k.choose m) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    congr 1
    have hcv := Nat.add_choose_eq n k k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcv
    exact hcv.symm
  have hcast : (∑ m ∈ Finset.range (k + 1),
      ((n.choose m) ^ 2 : ℤ) * ((n - m).choose (k - m) : ℤ) * (-2 : ℤ) ^ (n - k)) =
      (∑ m ∈ Finset.range (k + 1), ((n.choose m) ^ 2 * (n - m).choose (k - m) : ℕ) : ℤ) *
        (-2 : ℤ) ^ (n - k) := by
    rw [Finset.sum_mul]
    push_cast
    rfl
  rw [hcast, ← Nat.cast_sum, hnat]
  push_cast; ring

/-!
### Section 2: The Core Double-Sum Identity `dSeq n = a n`
-/

private def J (n r : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (n + 1),
    ((2 * a).choose a * (2 * (n - a)).choose (n - a) : ℤ) *
      if r ≤ 2 * a then (n.choose (2 * a - r) : ℤ) else 0

private def dSeq (n : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (n + 1),
    ((2 * a).choose a * (2 * (n - a)).choose (n - a) : ℤ) *
      ∑ b ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ) *
          if n ≤ 2 * a + 2 * b then (n.choose (2 * a + 2 * b - n) : ℤ) else 0

private lemma mv2_coeff_prod_sep (f g : Polynomial ℤ) (a b : ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b])
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) f *
       Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) g) =
    f.coeff a * g.coeff b := by
  have hf : Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) f =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        MvPolynomial.C (f.coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [map_sum, map_mul, map_pow]
  have hg : Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) g =
      ∑ j ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.C (g.coeff j) * (MvPolynomial.X (1 : Fin 2)) ^ j := by
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow]
    simp [map_sum, map_mul, map_pow]
  rw [hf, hg, Finset.sum_mul]
  simp only [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ i j : ℕ,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b])
        (MvPolynomial.C (f.coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ i *
         (MvPolynomial.C (g.coeff j) * (MvPolynomial.X (1 : Fin 2)) ^ j)) =
      if i = a ∧ j = b then f.coeff i * g.coeff j else 0 := by
    intro i j
    have hmon : MvPolynomial.C (f.coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ i *
        (MvPolynomial.C (g.coeff j) * (MvPolynomial.X (1 : Fin 2)) ^ j) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![i, j]) (f.coeff i * g.coeff j) := by
      have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ i =
          MvPolynomial.monomial (Finsupp.single 0 i) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial]
      have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ j =
          MvPolynomial.monomial (Finsupp.single 1 j) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [hX0, hX1, MvPolynomial.C_apply, MvPolynomial.C_apply,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      refine congr_arg₂ (fun d c => MvPolynomial.monomial d c) ?_ (by ring)
      ext t
      fin_cases t <;> simp
    rw [hmon, MvPolynomial.coeff_monomial]
    have heq : (Finsupp.equivFunOnFinite.symm ![i, j] =
        Finsupp.equivFunOnFinite.symm ![a, b]) ↔ (i = a ∧ j = b) := by
      constructor
      · intro h
        have h0 := congr_arg (fun s => s 0) h
        have h1 := congr_arg (fun s => s 1) h
        simp at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simp [heq]
  simp_rw [hterm]
  by_cases ha : a < f.natDegree + 1
  · by_cases hb : b < g.natDegree + 1
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro h; exact absurd (Finset.mem_range.mpr hb) h
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hia]
      · intro h; exact absurd (Finset.mem_range.mpr ha) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < b), mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hjb : j ≠ b := by omega
      simp [hjb]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < a), zero_mul]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    simp only [Finset.mem_range] at hi
    have hia : i ≠ a := by omega
    simp [hia]

private lemma mv2_coeff_xy_pow (n A : ℕ) (hA : A ≤ 2 * n) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n])
      ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ A *
       (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ (2 * n - A)) =
    if A % 2 = 0 then ((2 * (A / 2)).choose (A / 2) * (2 * (n - A / 2)).choose (n - A / 2) : ℤ)
    else 0 := by
  set x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  rw [add_pow x y A, add_comm 1 (x * y), add_pow (x * y) 1 (2 * n - A)]
  simp only [one_pow, mul_one, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i j : ℕ,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n])
        (x ^ i * y ^ (A - i) * (A.choose i : MvPolynomial (Fin 2) ℤ) *
         ((x * y) ^ j * ((2 * n - A).choose j : MvPolynomial (Fin 2) ℤ))) =
      if i + j = n ∧ A - i + j = n then ((A.choose i * (2 * n - A).choose j : ℕ) : ℤ) else 0 := by
    intro i j
    have hmon : x ^ i * y ^ (A - i) * (A.choose i : MvPolynomial (Fin 2) ℤ) *
        ((x * y) ^ j * ((2 * n - A).choose j : MvPolynomial (Fin 2) ℤ)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![i + j, A - i + j])
          ((A.choose i * (2 * n - A).choose j : ℕ) : ℤ) := by
      have hre : x ^ i * y ^ (A - i) * (A.choose i : MvPolynomial (Fin 2) ℤ) *
          ((x * y) ^ j * ((2 * n - A).choose j : MvPolynomial (Fin 2) ℤ)) =
          MvPolynomial.C ((A.choose i * (2 * n - A).choose j : ℕ) : ℤ) *
            (x ^ (i + j) * y ^ (A - i + j)) := by
        rw [mul_pow, pow_add, pow_add, map_natCast, Nat.cast_mul]
        ring
      rw [hre, MvPolynomial.C_apply]
      have hx : x ^ (i + j) = MvPolynomial.monomial (Finsupp.single 0 (i + j)) 1 :=
        MvPolynomial.X_pow_eq_monomial
      have hy : y ^ (A - i + j) = MvPolynomial.monomial (Finsupp.single 1 (A - i + j)) 1 :=
        MvPolynomial.X_pow_eq_monomial
      rw [hx, hy, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      refine congr_arg₂ (fun d c => MvPolynomial.monomial d c) ?_ (by ring)
      ext t; fin_cases t <;> simp
    rw [hmon, MvPolynomial.coeff_monomial]
    have heq : (Finsupp.equivFunOnFinite.symm ![i + j, A - i + j] =
        Finsupp.equivFunOnFinite.symm ![n, n]) ↔ (i + j = n ∧ A - i + j = n) := by
      constructor
      · intro h
        have h0 := congr_arg (fun s => s 0) h
        have h1 := congr_arg (fun s => s 1) h
        simp at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩; ext t; fin_cases t <;> simp [h0, h1]
    simp [heq]
  simp_rw [hterm]
  by_cases hpar : A % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hA2 : 2 * (A / 2) = A := by omega
    rw [Finset.sum_eq_single (A / 2)]
    · rw [Finset.sum_eq_single (n - A / 2)]
      · have hc1 : A / 2 + (n - A / 2) = n := by omega
        have hc2 : A - A / 2 + (n - A / 2) = n := by omega
        simp only [hc1, hc2, and_self, ↓reduceIte]
        rw [hA2, show 2 * n - A = 2 * (n - A / 2) by omega]
        push_cast; rfl
      · intro j hj hne
        simp only [Finset.mem_range] at hj
        have : ¬ (A / 2 + j = n ∧ A - A / 2 + j = n) := by omega
        simp [this]
      · intro h; simp only [Finset.mem_range] at h; omega
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (i + j = n ∧ A - i + j = n) := by omega
      simp [this]
    · intro h; simp only [Finset.mem_range] at h; omega
  · simp only [hpar, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    simp only [Finset.mem_range] at hi
    have : ¬ (i + j = n ∧ A - i + j = n) := by omega
    simp [this]

private lemma J_eq_mv2 (n r : ℕ) (hr : r ≤ n) :
    J n r = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n])
      ((1 + MvPolynomial.X (0 : Fin 2)) ^ n * (1 + MvPolynomial.X (1 : Fin 2)) ^ n *
       (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ r *
       (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ (n - r)) := by
  set x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have h1 : (1 + x) ^ n * (1 + y) ^ n = ((x + y) + (1 + x * y)) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [h1, add_pow (x + y) (1 + x * y) n, Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hrew : ∀ m ∈ Finset.range (n + 1),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n])
        ((x + y) ^ m * (1 + x * y) ^ (n - m) * (n.choose m : MvPolynomial (Fin 2) ℤ) *
         (x + y) ^ r * (1 + x * y) ^ (n - r)) =
      (n.choose m : ℤ) *
        if (m + r) % 2 = 0 then
          ((2 * ((m + r) / 2)).choose ((m + r) / 2) *
            (2 * (n - (m + r) / 2)).choose (n - (m + r) / 2) : ℤ)
        else 0 := by
    intro m hm
    simp only [Finset.mem_range] at hm
    have hmul : (x + y) ^ m * (1 + x * y) ^ (n - m) * (n.choose m : MvPolynomial (Fin 2) ℤ) *
        (x + y) ^ r * (1 + x * y) ^ (n - r) =
        MvPolynomial.C (n.choose m : ℤ) *
          ((x + y) ^ (m + r) * (1 + x * y) ^ (2 * n - (m + r))) := by
      have hpow : (1 + x * y) ^ (n - m) * (1 + x * y) ^ (n - r) =
          (1 + x * y) ^ (2 * n - (m + r)) := by
        rw [← pow_add]; congr 1; omega
      rw [pow_add, map_natCast]
      calc (x + y) ^ m * (1 + x * y) ^ (n - m) * (n.choose m : MvPolynomial (Fin 2) ℤ) *
            (x + y) ^ r * (1 + x * y) ^ (n - r)
          = (n.choose m : MvPolynomial (Fin 2) ℤ) *
            (((x + y) ^ m * (x + y) ^ r) * ((1 + x * y) ^ (n - m) * (1 + x * y) ^ (n - r))) := by ring
        _ = (n.choose m : MvPolynomial (Fin 2) ℤ) *
            ((x + y) ^ m * (x + y) ^ r * (1 + x * y) ^ (2 * n - (m + r))) := by rw [hpow]
    rw [hmul, MvPolynomial.coeff_C_mul, mv2_coeff_xy_pow n (m + r) (by omega)]
  rw [Finset.sum_congr rfl hrew]
  unfold J
  refine Finset.sum_bij_ne_zero (fun a _ _ => 2 * a - r) ?_ ?_ ?_ ?_
  · intro a ha hne
    simp only [Finset.mem_range] at ha ⊢
    by_cases hra : r ≤ 2 * a
    · simp only [hra, ↓reduceIte] at hne
      have hle : 2 * a - r ≤ n := by
        by_contra hgt
        rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * a - r)] at hne
        simp at hne
      omega
    · simp [hra] at hne
  · intro a1 _ hne1 a2 _ hne2 heq
    have hra1 : r ≤ 2 * a1 := by
      by_contra h; simp [h] at hne1
    have hra2 : r ≤ 2 * a2 := by
      by_contra h; simp [h] at hne2
    omega
  · intro m hm hne
    simp only [Finset.mem_range] at hm
    have hpar : (m + r) % 2 = 0 := by
      by_contra h; simp [h] at hne
    refine ⟨(m + r) / 2, Finset.mem_range.mpr (by omega), ?_, by omega⟩
    have hra : r ≤ 2 * ((m + r) / 2) := by omega
    have hsub : 2 * ((m + r) / 2) - r = m := by omega
    simp only [hra, ↓reduceIte, hsub]
    intro hz
    simp only [hpar, ↓reduceIte] at hne
    apply hne
    linarith
  · intro a _ hne
    have hra : r ≤ 2 * a := by
      by_contra h; simp [h] at hne
    have hpar : (2 * a - r + r) % 2 = 0 := by omega
    have hdiv : (2 * a - r + r) / 2 = a := by omega
    simp only [hra, ↓reduceIte, hpar, hdiv]
    ring

private lemma legendre_hom_eq (n : ℕ) (U V : MvPolynomial (Fin 2) ℤ) :
    (∑ b ∈ Finset.range (n / 2 + 1),
      MvPolynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
        U ^ (n - 2 * b) * V ^ (2 * b)) =
    ∑ m ∈ Finset.range (n + 1),
      MvPolynomial.C (((n.choose m) ^ 2 : ℤ)) * (U + V) ^ m * (U - V) ^ (n - m) := by
  suffices huniv :
      (∑ b ∈ Finset.range (n / 2 + 1),
        MvPolynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
          (MvPolynomial.X (0 : Fin 2)) ^ (n - 2 * b) * (MvPolynomial.X (1 : Fin 2)) ^ (2 * b)) =
      ∑ m ∈ Finset.range (n + 1),
        MvPolynomial.C (((n.choose m) ^ 2 : ℤ)) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ m *
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)) ^ (n - m) by
    have h := congr_arg (MvPolynomial.aeval ![U, V]) huniv
    simpa [map_sum, map_mul, map_pow, map_add, map_sub] using h
  set LHS : MvPolynomial (Fin 2) ℤ :=
    ∑ b ∈ Finset.range (n / 2 + 1),
      MvPolynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
        (MvPolynomial.X (0 : Fin 2)) ^ (n - 2 * b) * (MvPolynomial.X (1 : Fin 2)) ^ (2 * b)
  set RHS : MvPolynomial (Fin 2) ℤ :=
    ∑ m ∈ Finset.range (n + 1),
      MvPolynomial.C (((n.choose m) ^ 2 : ℤ)) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ m *
        (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)) ^ (n - m)
  have hhomL : LHS.IsHomogeneous n := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun b hb => ?_
    simp only [Finset.mem_range] at hb
    rw [mul_assoc]
    refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    have h1 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (n - 2 * b)).IsHomogeneous (n - 2 * b) := by
      simpa using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).pow (n - 2 * b)
    have h2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (2 * b)).IsHomogeneous (2 * b) := by
      simpa using (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)).pow (2 * b)
    simpa [show n - 2 * b + 2 * b = n by omega] using h1.mul h2
  have hhomR : RHS.IsHomogeneous n := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [mul_assoc]
    refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    have hadd : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℤ 0).add (MvPolynomial.isHomogeneous_X ℤ 1)
    have hsub : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℤ 0).sub (MvPolynomial.isHomogeneous_X ℤ 1)
    have h1 := hadd.pow m
    have h2 := hsub.pow (n - m)
    simpa [one_mul, show m + (n - m) = n by omega] using h1.mul h2
  have heval : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] LHS =
      MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] RHS := by
    have hL : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] LHS =
        ∑ b ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
            Polynomial.X ^ (n - 2 * b) := by
      simp only [LHS, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, Polynomial.algebraMap_eq]
    have hR : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] RHS =
        ∑ m ∈ Finset.range (n + 1),
          Polynomial.C (((n.choose m) ^ 2 : ℤ)) *
            (Polynomial.X + 1) ^ m * (Polynomial.X - 1) ^ (n - m) := by
      simp only [RHS, map_sum, map_mul, map_pow, map_add, map_sub, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq]
    rw [hL, hR]
    exact legendre_L1_eq_L2 n
  have hweight : ∀ e : Fin 2 →₀ ℕ, Finsupp.weight (1 : Fin 2 → ℕ) e = e 0 + e 1 := by
    intro e
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  have hcoeff_eval : ∀ (p : MvPolynomial (Fin 2) ℤ), p.IsHomogeneous n →
      ∀ (e : Fin 2 →₀ ℕ), e 0 + e 1 = n →
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] p).coeff (e 0) = p.coeff e := by
    intro p hp e he
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hmon : ∀ d : Fin 2 →₀ ℕ,
        (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)]
          (MvPolynomial.monomial d (p.coeff d))).coeff (e 0) =
        if d 0 = e 0 then p.coeff d else 0 := by
      intro d
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : d 0 = e 0
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hmon]
    by_cases hmem : e ∈ p.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro d hd hde
        have hdeg : d 0 + d 1 = n := by
          rw [← hweight d]
          exact hp (MvPolynomial.mem_support_iff.mp hd)
        have hne0 : d 0 ≠ e 0 := by
          intro h0
          apply hde
          ext t
          fin_cases t
          · exact h0
          · change d 1 = e 1; omega
        simp [hne0]
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdeg : d 0 + d 1 = n := by
        rw [← hweight d]
        exact hp (MvPolynomial.mem_support_iff.mp hd)
      have hne0 : d 0 ≠ e 0 := by
        intro h0
        apply hmem
        have hde : d = e := by
          ext t; fin_cases t
          · exact h0
          · change d 1 = e 1; omega
        rwa [← hde]
      simp [hne0]
  ext e
  by_cases he : e 0 + e 1 = n
  · rw [← hcoeff_eval LHS hhomL e he, ← hcoeff_eval RHS hhomR e he, heval]
  · have hL0 : LHS.coeff e = 0 := by
      by_contra hne
      exact he ((hweight e).symm.trans (hhomL hne))
    have hR0 : RHS.coeff e = 0 := by
      by_contra hne
      exact he ((hweight e).symm.trans (hhomR hne))
    rw [hL0, hR0]

private lemma dSeq_eq_a (n : ℕ) : dSeq n = (a n : ℤ) := by
  have h1 : dSeq n = ∑ b ∈ Finset.range (n / 2 + 1),
      (-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ) * J n (n - 2 * b) := by
    unfold dSeq J
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_range] at hb
    refine Finset.sum_congr rfl fun c _ => ?_
    have hiff : (n ≤ 2 * c + 2 * b) ↔ (n - 2 * b ≤ 2 * c) := by omega
    by_cases h : n ≤ 2 * c + 2 * b
    · have h' : n - 2 * b ≤ 2 * c := hiff.mp h
      simp only [h, h', ↓reduceIte, show 2 * c + 2 * b - n = 2 * c - (n - 2 * b) by omega]
      ring
    · have h' : ¬ n - 2 * b ≤ 2 * c := fun hc => h (hiff.mpr hc)
      simp [h, h']
  rw [h1]
  have h2 : ∑ b ∈ Finset.range (n / 2 + 1),
      (-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ) * J n (n - 2 * b) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n])
        ((1 + MvPolynomial.X (0 : Fin 2)) ^ n * (1 + MvPolynomial.X (1 : Fin 2)) ^ n *
          ∑ b ∈ Finset.range (n / 2 + 1),
            MvPolynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ (n - 2 * b) *
              (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ^ (2 * b)) := by
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_range] at hb
    rw [J_eq_mv2 n (n - 2 * b) (by omega), show n - (n - 2 * b) = 2 * b by omega]
    rw [← MvPolynomial.coeff_C_mul]
    congr 1; ring
  rw [h2, legendre_hom_eq n (MvPolynomial.X 0 + MvPolynomial.X 1)
    (1 + MvPolynomial.X 0 * MvPolynomial.X 1)]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have h3 : ∀ m ∈ Finset.range (n + 1),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n])
        ((1 + MvPolynomial.X (0 : Fin 2)) ^ n * (1 + MvPolynomial.X (1 : Fin 2)) ^ n *
          (MvPolynomial.C (((n.choose m) ^ 2 : ℤ)) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) +
              (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) ^ m *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) -
              (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) ^ (n - m))) =
      (-1 : ℤ) ^ (n - m) * ((n.choose m) ^ 2 : ℤ) *
        (((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) *
          (1 - Polynomial.X) ^ (n - m)).coeff n) ^ 2 := by
    intro m _
    set x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
    set y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
    have hUV1 : x + y + (1 + x * y) = (1 + x) * (1 + y) := by ring
    have hUV2 : x + y - (1 + x * y) = (-1) * ((1 - x) * (1 - y)) := by ring
    rw [hUV1, hUV2, mul_pow, mul_pow, mul_pow]
    have hneg : (-1 : MvPolynomial (Fin 2) ℤ) ^ (n - m) = MvPolynomial.C ((-1 : ℤ) ^ (n - m)) := by
      simp
    rw [hneg]
    have hsep : (1 + x) ^ n * (1 + y) ^ n *
        (MvPolynomial.C (((n.choose m) ^ 2 : ℤ)) * ((1 + x) ^ m * (1 + y) ^ m) *
          (MvPolynomial.C ((-1 : ℤ) ^ (n - m)) * ((1 - x) ^ (n - m) * (1 - y) ^ (n - m)))) =
        MvPolynomial.C ((-1 : ℤ) ^ (n - m) * ((n.choose m) ^ 2 : ℤ)) *
          (Polynomial.aeval x ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) * (1 - Polynomial.X) ^ (n - m)) *
           Polynomial.aeval y ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) * (1 - Polynomial.X) ^ (n - m))) := by
      simp only [map_mul, map_pow, map_add, map_sub, map_one, Polynomial.aeval_X, pow_add]
      ring
    rw [hsep, MvPolynomial.coeff_C_mul, mv2_coeff_prod_sep]
    ring
  rw [Finset.sum_congr rfl h3]
  have h4 : ∑ m ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - m) * ((n.choose m) ^ 2 : ℤ) *
        (((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) *
          (1 - Polynomial.X) ^ (n - m)).coeff n) ^ 2 =
      ∑ s ∈ Finset.range (n / 2 + 1),
        ((n.choose s * (2 * n - 2 * s).choose n : ℤ)) ^ 2 := by
    symm
    refine Finset.sum_bij_ne_zero (fun s _ _ => n - 2 * s) ?_ ?_ ?_ ?_
    · intro s hs _
      simp only [Finset.mem_range] at hs ⊢; omega
    · intro s1 hs1 _ s2 hs2 _ heq
      simp only [Finset.mem_range] at hs1 hs2; omega
    · intro m hm hne
      simp only [Finset.mem_range] at hm
      have heven : (n - m) % 2 = 0 := by
        by_contra hodd
        have h1 : (n - m) % 2 = 1 := by omega
        rw [B_odd n m (by omega) h1] at hne
        simp at hne
      refine ⟨(n - m) / 2, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      intro hz
      have hsq : n.choose ((n - m) / 2) * (2 * n - 2 * ((n - m) / 2)).choose n = 0 := by
        exact_mod_cast (sq_eq_zero_iff.mp hz)
      have hs := B_lemma (n - (n - m) / 2) ((n - m) / 2)
      have hsum1 : n - (n - m) / 2 + (n - m) / 2 = n := by omega
      have h2r : 2 * (n - (n - m) / 2) = n + m := by omega
      have h2s : 2 * ((n - m) / 2) = n - m := by omega
      rw [hsum1, h2r, h2s] at hs
      apply hne
      have hfac : (n.choose ((n - m) / 2) : ℤ) * ((n.choose m : ℤ) *
          ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) * (1 - Polynomial.X) ^ (n - m)).coeff n) =
          (-1 : ℤ) ^ ((n - m) / 2) *
            ((n.choose ((n - m) / 2) : ℤ) * ((n.choose ((n - m) / 2) * (2 * n - 2 * ((n - m) / 2)).choose n : ℕ) : ℤ)) := by
        have hcomb : n.choose m * ((2 * (n - (n - m) / 2)).choose (n - (n - m) / 2) *
            (2 * ((n - m) / 2)).choose ((n - m) / 2)) =
            n.choose ((n - m) / 2) * (n.choose ((n - m) / 2) * (2 * n - 2 * ((n - m) / 2)).choose n) := by
          set s := (n - m) / 2
          have hm_eq : m = n - 2 * s := by omega
          have h2ns : 2 * (n - s) = 2 * n - 2 * s := by omega
          rw [hm_eq, h2ns]
          have hc1 : n.choose (n - 2 * s) = n.choose (2 * s) := Nat.choose_symm (by omega)
          rw [hc1]
          have hmul : (2 * s).factorial * (n - 2 * s).factorial *
              ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
              (n.choose (2 * s) * ((2 * n - 2 * s).choose (n - s) * (2 * s).choose s)) =
              (2 * s).factorial * (n - 2 * s).factorial *
              ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
              (n.choose s * (n.choose s * (2 * n - 2 * s).choose n)) := by
            have f1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * s ≤ n)
            have f2 := Nat.choose_mul_factorial_mul_factorial (by omega : n - s ≤ 2 * n - 2 * s)
            have f3 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ 2 * s)
            have f4 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ n)
            have f5 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n - 2 * s)
            rw [show 2 * n - 2 * s - (n - s) = n - s by omega] at f2
            rw [show 2 * s - s = s by omega] at f3
            rw [show 2 * n - 2 * s - n = n - 2 * s by omega] at f5
            calc (2 * s).factorial * (n - 2 * s).factorial *
                  ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
                  (n.choose (2 * s) * ((2 * n - 2 * s).choose (n - s) * (2 * s).choose s))
                = (n.choose (2 * s) * (2 * s).factorial * (n - 2 * s).factorial) *
                  ((2 * n - 2 * s).choose (n - s) * (n - s).factorial * (n - s).factorial) *
                  ((2 * s).choose s * s.factorial * s.factorial) := by ring
              _ = n.factorial * (2 * n - 2 * s).factorial * (2 * s).factorial := by rw [f1, f2, f3]
              _ = (n.choose s * s.factorial * (n - s).factorial) *
                  ((2 * n - 2 * s).choose n * n.factorial * (n - 2 * s).factorial) *
                  (2 * s).factorial := by rw [f4, f5]
              _ = (n.choose s * s.factorial * (n - s).factorial) *
                  ((2 * n - 2 * s).choose n * (n.choose s * s.factorial * (n - s).factorial) *
                    (n - 2 * s).factorial) * (2 * s).factorial := by rw [← f4]
              _ = (2 * s).factorial * (n - 2 * s).factorial *
                  ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
                  (n.choose s * (n.choose s * (2 * n - 2 * s).choose n)) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
        calc (n.choose ((n - m) / 2) : ℤ) * ((n.choose m : ℤ) *
              ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) * (1 - Polynomial.X) ^ (n - m)).coeff n)
            = (n.choose m : ℤ) * ((n.choose ((n - m) / 2) : ℤ) *
              ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) * (1 - Polynomial.X) ^ (n - m)).coeff n) := by ring
          _ = (n.choose m : ℤ) * ((-1 : ℤ) ^ ((n - m) / 2) *
              ((n + m).choose (n - (n - m) / 2) * (n - m).choose ((n - m) / 2) : ℤ)) := by rw [hs]
          _ = (-1 : ℤ) ^ ((n - m) / 2) *
              ((n.choose m * ((2 * (n - (n - m) / 2)).choose (n - (n - m) / 2) *
                (2 * ((n - m) / 2)).choose ((n - m) / 2)) : ℕ) : ℤ) := by
              rw [h2r, h2s]; push_cast; ring
          _ = (-1 : ℤ) ^ ((n - m) / 2) *
              ((n.choose ((n - m) / 2) : ℤ) *
                ((n.choose ((n - m) / 2) * (2 * n - 2 * ((n - m) / 2)).choose n : ℕ) : ℤ)) := by
              rw [hcomb]; push_cast; ring
      have hpos : (n.choose ((n - m) / 2) : ℤ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hzero : (n.choose m : ℤ) *
          ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) * (1 - Polynomial.X) ^ (n - m)).coeff n = 0 := by
        apply mul_left_cancel₀ hpos
        rw [hfac, hsq]; simp
      have : ((n.choose m) ^ 2 : ℤ) *
          (((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) *
            (1 - Polynomial.X) ^ (n - m)).coeff n) ^ 2 = 0 := by
        calc ((n.choose m) ^ 2 : ℤ) *
              (((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) *
                (1 - Polynomial.X) ^ (n - m)).coeff n) ^ 2
            = ((n.choose m : ℤ) *
              ((1 + Polynomial.X : Polynomial ℤ) ^ (n + m) *
                (1 - Polynomial.X) ^ (n - m)).coeff n) ^ 2 := by ring
          _ = 0 := by rw [hzero]; ring
      rw [mul_assoc, this, mul_zero]
    · intro s hs _
      simp only [Finset.mem_range] at hs
      have hsub : n - (n - 2 * s) = 2 * s := by omega
      have hadd : n + (n - 2 * s) = 2 * (n - s) := by omega
      rw [hsub, hadd]
      have hpow1 : (-1 : ℤ) ^ (2 * s) = 1 := by rw [pow_mul]; norm_num
      rw [hpow1, one_mul]
      have hb := B_lemma (n - s) s
      rw [show n - s + s = n by omega] at hb
      have hcomb : n.choose (n - 2 * s) * ((2 * (n - s)).choose (n - s) * (2 * s).choose s) =
          n.choose s * (n.choose s * (2 * n - 2 * s).choose n) := by
        have hc1 : n.choose (n - 2 * s) = n.choose (2 * s) := Nat.choose_symm (by omega)
        have h2ns : 2 * (n - s) = 2 * n - 2 * s := by omega
        rw [hc1, h2ns]
        have hmul : (2 * s).factorial * (n - 2 * s).factorial *
            ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
            (n.choose (2 * s) * ((2 * n - 2 * s).choose (n - s) * (2 * s).choose s)) =
            (2 * s).factorial * (n - 2 * s).factorial *
            ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
            (n.choose s * (n.choose s * (2 * n - 2 * s).choose n)) := by
          have f1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * s ≤ n)
          have f2 := Nat.choose_mul_factorial_mul_factorial (by omega : n - s ≤ 2 * n - 2 * s)
          have f3 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ 2 * s)
          have f4 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ n)
          have f5 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n - 2 * s)
          rw [show 2 * n - 2 * s - (n - s) = n - s by omega] at f2
          rw [show 2 * s - s = s by omega] at f3
          rw [show 2 * n - 2 * s - n = n - 2 * s by omega] at f5
          calc (2 * s).factorial * (n - 2 * s).factorial *
                ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
                (n.choose (2 * s) * ((2 * n - 2 * s).choose (n - s) * (2 * s).choose s))
              = (n.choose (2 * s) * (2 * s).factorial * (n - 2 * s).factorial) *
                ((2 * n - 2 * s).choose (n - s) * (n - s).factorial * (n - s).factorial) *
                ((2 * s).choose s * s.factorial * s.factorial) := by ring
            _ = n.factorial * (2 * n - 2 * s).factorial * (2 * s).factorial := by rw [f1, f2, f3]
            _ = (n.choose s * s.factorial * (n - s).factorial) *
                ((2 * n - 2 * s).choose n * n.factorial * (n - 2 * s).factorial) *
                (2 * s).factorial := by rw [f4, f5]
            _ = (n.choose s * s.factorial * (n - s).factorial) *
                ((2 * n - 2 * s).choose n * (n.choose s * s.factorial * (n - s).factorial) *
                  (n - 2 * s).factorial) * (2 * s).factorial := by rw [← f4]
            _ = (2 * s).factorial * (n - 2 * s).factorial *
                ((n - s).factorial * (n - s).factorial * (s.factorial * s.factorial)) *
                (n.choose s * (n.choose s * (2 * n - 2 * s).choose n)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      have hlin : (n.choose (n - 2 * s) : ℤ) *
          ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - s)) * (1 - Polynomial.X) ^ (2 * s)).coeff n =
          (-1 : ℤ) ^ s * ((n.choose s * (2 * n - 2 * s).choose n : ℤ)) := by
        have hpos : (n.choose s : ℤ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        apply mul_left_cancel₀ hpos
        calc (n.choose s : ℤ) * ((n.choose (n - 2 * s) : ℤ) *
              ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - s)) * (1 - Polynomial.X) ^ (2 * s)).coeff n)
            = (n.choose (n - 2 * s) : ℤ) * ((n.choose s : ℤ) *
              ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - s)) * (1 - Polynomial.X) ^ (2 * s)).coeff n) := by ring
          _ = (n.choose (n - 2 * s) : ℤ) * ((-1 : ℤ) ^ s *
              ((2 * (n - s)).choose (n - s) * (2 * s).choose s : ℤ)) := by rw [hb]
          _ = (-1 : ℤ) ^ s * ((n.choose (n - 2 * s) *
              ((2 * (n - s)).choose (n - s) * (2 * s).choose s) : ℕ) : ℤ) := by push_cast; ring
          _ = (n.choose s : ℤ) * ((-1 : ℤ) ^ s * ((n.choose s * (2 * n - 2 * s).choose n : ℤ))) := by
              rw [hcomb]; push_cast; ring
      have hsq : (((-1 : ℤ) ^ s) ^ 2) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc ((n.choose s * (2 * n - 2 * s).choose n : ℤ)) ^ 2
          = ((-1 : ℤ) ^ s * ((n.choose s * (2 * n - 2 * s).choose n : ℤ))) ^ 2 := by
            rw [mul_pow ((-1 : ℤ) ^ s), hsq, one_mul]
        _ = ((n.choose (n - 2 * s) : ℤ) *
            ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - s)) * (1 - Polynomial.X) ^ (2 * s)).coeff n) ^ 2 := by
            rw [← hlin]
        _ = ((n.choose (n - 2 * s)) ^ 2 : ℤ) *
            (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - s)) * (1 - Polynomial.X) ^ (2 * s)).coeff n) ^ 2 := by
            ring
      rfl
  rw [h4]
  unfold a
  rw [Nat.cast_sum]
  refine Finset.sum_bij_ne_zero (fun s _ _ => n - s) ?_ ?_ ?_ ?_
  · intro s hs _; simp only [Finset.mem_range] at hs ⊢; omega
  · intro s1 hs1 _ s2 hs2 _ heq; simp only [Finset.mem_range] at hs1 hs2; omega
  · intro k hk hne
    simp only [Finset.mem_range] at hk
    have h2k : n ≤ 2 * k := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k < n)] at hne
      simp at hne
    refine ⟨n - k, Finset.mem_range.mpr (by omega), ?_, by omega⟩
    have hsym : n.choose (n - k) = n.choose k := Nat.choose_symm (by omega)
    rw [hsym, show 2 * n - 2 * (n - k) = 2 * k by omega]
    simpa [Nat.cast_pow, Nat.cast_mul] using hne
  · intro s hs _
    simp only [Finset.mem_range] at hs
    have hsym : n.choose (n - s) = n.choose s := Nat.choose_symm (by omega)
    rw [hsym, show 2 * (n - s) = 2 * n - 2 * s by omega]
    push_cast; rfl

/-!
### Section 3: Proof of Part 3 (`coeff (n, n, n) (P ^ n) = a n`)
-/

private lemma mv3_coeff_xyz_poly (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n, n])
      ((MvPolynomial.X (0 : Fin 3) + MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℤ) ^ (2 * a) *
       (MvPolynomial.X (0 : Fin 3)) ^ (2 * b) *
       (MvPolynomial.X (1 : Fin 3) + (MvPolynomial.X (2 : Fin 3) - 1)) ^ (2 * n - 2 * b) *
       (MvPolynomial.X (2 : Fin 3) + 1) ^ (2 * n - 2 * a)) =
    if 2 * b ≤ n ∧ n ≤ 2 * a + 2 * b ∧ a + b ≤ n then
      ((2 * a).choose (n - 2 * b) * (2 * n - 2 * b).choose (2 * a) : ℤ) *
        ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - a)) * (1 - Polynomial.X) ^ (2 * a)).coeff n
    else 0 := by
  set x : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  set z : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  rw [add_pow x y (2 * a), add_pow y (z - 1) (2 * n - 2 * b)]
  simp only [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i j : ℕ, i ≤ 2 * a → j ≤ 2 * n - 2 * b →
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n, n])
        (x ^ i * y ^ (2 * a - i) * ((2 * a).choose i : MvPolynomial (Fin 3) ℤ) * x ^ (2 * b) *
         (y ^ j * (z - 1) ^ (2 * n - 2 * b - j) * ((2 * n - 2 * b).choose j : MvPolynomial (Fin 3) ℤ)) *
         (z + 1) ^ (2 * n - 2 * a)) =
      if i + 2 * b = n ∧ 2 * a - i + j = n then
        ((2 * a).choose i * (2 * n - 2 * b).choose j : ℤ) *
          ((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * n - 2 * b - j) *
            (Polynomial.X + 1) ^ (2 * n - 2 * a)).coeff n
      else 0 := by
    intro i j hi hj
    set q : Polynomial ℤ :=
      (Polynomial.X - 1 : Polynomial ℤ) ^ (2 * n - 2 * b - j) *
        (Polynomial.X + 1) ^ (2 * n - 2 * a)
    have hre : x ^ i * y ^ (2 * a - i) * ((2 * a).choose i : MvPolynomial (Fin 3) ℤ) * x ^ (2 * b) *
        (y ^ j * (z - 1) ^ (2 * n - 2 * b - j) * ((2 * n - 2 * b).choose j : MvPolynomial (Fin 3) ℤ)) *
        (z + 1) ^ (2 * n - 2 * a) =
        MvPolynomial.C (((2 * a).choose i * (2 * n - 2 * b).choose j : ℕ) : ℤ) *
          (x ^ (i + 2 * b) * y ^ (2 * a - i + j) * Polynomial.aeval z q) := by
      simp only [q, map_mul, map_pow, map_add, map_sub, map_one, Polynomial.aeval_X,
        pow_add, map_natCast, Nat.cast_mul]
      ring
    rw [hre, MvPolynomial.coeff_C_mul]
    have hq : Polynomial.aeval z q =
        ∑ k ∈ Finset.range (q.natDegree + 1), MvPolynomial.C (q.coeff k) * z ^ k := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      simp [map_sum, map_mul, map_pow]
    rw [hq, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hmonk : ∀ k : ℕ,
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n, n])
          (x ^ (i + 2 * b) * y ^ (2 * a - i + j) * (MvPolynomial.C (q.coeff k) * z ^ k)) =
        if i + 2 * b = n ∧ 2 * a - i + j = n ∧ k = n then q.coeff k else 0 := by
      intro k
      have hm : x ^ (i + 2 * b) * y ^ (2 * a - i + j) * (MvPolynomial.C (q.coeff k) * z ^ k) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![i + 2 * b, 2 * a - i + j, k]) (q.coeff k) := by
        have hx : x ^ (i + 2 * b) = MvPolynomial.monomial (Finsupp.single 0 (i + 2 * b)) 1 :=
          MvPolynomial.X_pow_eq_monomial
        have hy : y ^ (2 * a - i + j) = MvPolynomial.monomial (Finsupp.single 1 (2 * a - i + j)) 1 :=
          MvPolynomial.X_pow_eq_monomial
        have hz : z ^ k = MvPolynomial.monomial (Finsupp.single 2 k) 1 :=
          MvPolynomial.X_pow_eq_monomial
        rw [hx, hy, hz, MvPolynomial.C_apply, MvPolynomial.monomial_mul,
          MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
        refine congr_arg₂ (fun d c => MvPolynomial.monomial d c) ?_ (by ring)
        ext t; fin_cases t <;> simp
      rw [hm, MvPolynomial.coeff_monomial]
      have heq : (Finsupp.equivFunOnFinite.symm ![i + 2 * b, 2 * a - i + j, k] =
          Finsupp.equivFunOnFinite.symm ![n, n, n]) ↔
          (i + 2 * b = n ∧ 2 * a - i + j = n ∧ k = n) := by
        constructor
        · intro h
          have h0 := congr_arg (fun s => s 0) h
          have h1 := congr_arg (fun s => s 1) h
          have h2 := congr_arg (fun s => s 2) h
          simp at h0 h1 h2
          exact ⟨h0, h1, h2⟩
        · rintro ⟨h0, h1, h2⟩; ext t; fin_cases t <;> simp [h0, h1, h2]
      simp [heq]
    simp_rw [hmonk]
    by_cases hcond : i + 2 * b = n ∧ 2 * a - i + j = n
    · simp only [hcond, true_and, ↓reduceIte]
      by_cases hn : n < q.natDegree + 1
      · rw [Finset.sum_eq_single n]
        · simp [Nat.cast_mul]
        · intro k _ hkn; simp [hkn]
        · intro h; exact absurd (Finset.mem_range.mpr hn) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n), mul_zero]
        refine mul_eq_zero_of_right _ ?_
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_range] at hk
        simp [show k ≠ n by omega]
    · simp only [hcond, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      · simp
      · intro k _
        have : ¬ (i + 2 * b = n ∧ 2 * a - i + j = n ∧ k = n) := fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
        simp [this]
  have hsum : ∑ i ∈ Finset.range (2 * a + 1), ∑ j ∈ Finset.range (2 * n - 2 * b + 1),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n, n])
        (x ^ i * y ^ (2 * a - i) * ((2 * a).choose i : MvPolynomial (Fin 3) ℤ) * x ^ (2 * b) *
         (y ^ j * (z - 1) ^ (2 * n - 2 * b - j) * ((2 * n - 2 * b).choose j : MvPolynomial (Fin 3) ℤ)) *
         (z + 1) ^ (2 * n - 2 * a)) =
      ∑ i ∈ Finset.range (2 * a + 1), ∑ j ∈ Finset.range (2 * n - 2 * b + 1),
        if i + 2 * b = n ∧ 2 * a - i + j = n then
          ((2 * a).choose i * (2 * n - 2 * b).choose j : ℤ) *
            ((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * n - 2 * b - j) *
              (Polynomial.X + 1) ^ (2 * n - 2 * a)).coeff n
        else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    exact hterm i j (by omega) (by omega)
  rw [hsum]
  by_cases hcond : 2 * b ≤ n ∧ n ≤ 2 * a + 2 * b ∧ a + b ≤ n
  · simp only [hcond]
    rw [Finset.sum_eq_single (n - 2 * b)]
    · rw [Finset.sum_eq_single (2 * n - 2 * a - 2 * b)]
      · have h1 : n - 2 * b + 2 * b = n := by omega
        have h2 : 2 * a - (n - 2 * b) + (2 * n - 2 * a - 2 * b) = n := by omega
        have h3 : 2 * n - 2 * b - (2 * n - 2 * a - 2 * b) = 2 * a := by omega
        simp only [h1, h2, and_self, ↓reduceIte, h3]
        have hsym : (2 * n - 2 * b).choose (2 * n - 2 * a - 2 * b) =
            (2 * n - 2 * b).choose (2 * a) := by
          rw [← Nat.choose_symm (by omega : 2 * a ≤ 2 * n - 2 * b)]
          congr 1; omega
        rw [hsym]
        congr 1
        have hpoly : (Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) *
            (Polynomial.X + 1) ^ (2 * n - 2 * a) =
            (1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - a)) * (1 - Polynomial.X) ^ (2 * a) := by
          have hsq : (Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) =
              (1 - Polynomial.X : Polynomial ℤ) ^ (2 * a) := by
            rw [pow_mul, pow_mul]; congr 1; ring
          rw [hsq, show 2 * n - 2 * a = 2 * (n - a) by omega, add_comm Polynomial.X 1, mul_comm]
        rw [hpoly]
      · intro j hj hne
        simp only [Finset.mem_range] at hj
        have : ¬ (n - 2 * b + 2 * b = n ∧ 2 * a - (n - 2 * b) + j = n) := by omega
        simp [this]
      · intro h; simp only [Finset.mem_range] at h; omega
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (i + 2 * b = n ∧ 2 * a - i + j = n) := by omega
      simp [this]
    · intro h; simp only [Finset.mem_range] at h; omega
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    simp only [Finset.mem_range] at hi
    have : ¬ (i + 2 * b = n ∧ 2 * a - i + j = n) := by omega
    simp [this]

private lemma part3 (n : ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) (P ^ n) = (a n : ℤ) := by
  have heqv : (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) =
      Finsupp.equivFunOnFinite.symm ![n, n, n] := by
    ext t; fin_cases t <;> rfl
  rw [heqv, ← dSeq_eq_a n]
  set x : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  set z : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hP : P = ((x + y) ^ 2 + (-(z + 1) ^ 2)) * (x ^ 2 + (-(y + (z - 1)) ^ 2)) := by
    unfold P
    dsimp only [x, y, z]
    ring
  rw [hP, mul_pow, add_pow ((x + y) ^ 2) (-(z + 1) ^ 2) n,
    add_pow (x ^ 2) (-(y + (z - 1)) ^ 2) n, Finset.sum_mul]
  simp only [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ c ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![n, n, n])
        (((x + y) ^ 2) ^ c * (-(z + 1) ^ 2) ^ (n - c) * (n.choose c : MvPolynomial (Fin 3) ℤ) *
         ((x ^ 2) ^ b * (-(y + (z - 1)) ^ 2) ^ (n - b) * (n.choose b : MvPolynomial (Fin 3) ℤ))) =
      if 2 * b ≤ n ∧ n ≤ 2 * c + 2 * b ∧ c + b ≤ n then
        ((2 * c).choose c * (2 * (n - c)).choose (n - c) : ℤ) *
          ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ) *
            (n.choose (2 * c + 2 * b - n) : ℤ))
      else 0 := by
    intro c hc b hb
    simp only [Finset.mem_range] at hc hb
    have hre : ((x + y) ^ 2) ^ c * (-(z + 1) ^ 2) ^ (n - c) * (n.choose c : MvPolynomial (Fin 3) ℤ) *
        ((x ^ 2) ^ b * (-(y + (z - 1)) ^ 2) ^ (n - b) * (n.choose b : MvPolynomial (Fin 3) ℤ)) =
        MvPolynomial.C ((-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (n.choose c * n.choose b : ℤ)) *
          ((x + y) ^ (2 * c) * x ^ (2 * b) * (y + (z - 1)) ^ (2 * n - 2 * b) * (z + 1) ^ (2 * n - 2 * c)) := by
      have hn1 : (-(z + 1) ^ 2) ^ (n - c) = MvPolynomial.C ((-1 : ℤ) ^ (n - c)) * (z + 1) ^ (2 * n - 2 * c) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, show 2 * (n - c) = 2 * n - 2 * c by omega]
        simp
      have hn2 : (-(y + (z - 1)) ^ 2) ^ (n - b) =
          MvPolynomial.C ((-1 : ℤ) ^ (n - b)) * (y + (z - 1)) ^ (2 * n - 2 * b) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, show 2 * (n - b) = 2 * n - 2 * b by omega]
        simp
      rw [hn1, hn2, ← pow_mul, ← pow_mul, map_mul, map_mul, map_mul, map_natCast, map_natCast]
      ring
    rw [hre, MvPolynomial.coeff_C_mul, mv3_coeff_xyz_poly n c b (by omega) (by omega)]
    by_cases hcond : 2 * b ≤ n ∧ n ≤ 2 * c + 2 * b ∧ c + b ≤ n
    · simp only [hcond]
      have hbl := B_lemma (n - c) c
      rw [show n - c + c = n by omega] at hbl
      have hsign : (-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (-1 : ℤ) ^ c = (-1 : ℤ) ^ b := by
        have h3 : (-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (-1 : ℤ) ^ c * (-1 : ℤ) ^ b = 1 := by
          rw [← pow_add, ← pow_add, ← pow_add, show n - c + (n - b) + c + b = 2 * n by omega,
            pow_mul]; norm_num
        have hsq : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (-1 : ℤ) ^ c
            = ((-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (-1 : ℤ) ^ c * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by
              rw [mul_assoc, mul_assoc, hsq]; ring
          _ = (-1 : ℤ) ^ b := by rw [h3, one_mul]
      have hcomb : (2 * n - 2 * b).choose (2 * c) * (2 * c).choose (n - 2 * b) =
          (2 * n - 2 * b).choose n * n.choose (2 * c + 2 * b - n) := by
        have hm : (2 * c).factorial * (2 * n - 2 * b - 2 * c).factorial *
            ((n - 2 * b).factorial * (2 * c - (n - 2 * b)).factorial * n.factorial) *
            ((2 * n - 2 * b).choose (2 * c) * (2 * c).choose (n - 2 * b)) =
            (2 * c).factorial * (2 * n - 2 * b - 2 * c).factorial *
            ((n - 2 * b).factorial * (2 * c - (n - 2 * b)).factorial * n.factorial) *
            ((2 * n - 2 * b).choose n * n.choose (2 * c + 2 * b - n)) := by
          have f1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * c ≤ 2 * n - 2 * b)
          have f2 := Nat.choose_mul_factorial_mul_factorial (by omega : n - 2 * b ≤ 2 * c)
          have f3 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n - 2 * b)
          have f4 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * c + 2 * b - n ≤ n)
          rw [show 2 * n - 2 * b - n = n - 2 * b by omega] at f3
          rw [show n - (2 * c + 2 * b - n) = 2 * n - 2 * b - 2 * c by omega] at f4
          rw [show 2 * c - (n - 2 * b) = 2 * c + 2 * b - n by omega] at f2 ⊢
          calc (2 * c).factorial * (2 * n - 2 * b - 2 * c).factorial *
                ((n - 2 * b).factorial * (2 * c + 2 * b - n).factorial * n.factorial) *
                ((2 * n - 2 * b).choose (2 * c) * (2 * c).choose (n - 2 * b))
              = ((2 * n - 2 * b).choose (2 * c) * (2 * c).factorial * (2 * n - 2 * b - 2 * c).factorial) *
                ((2 * c).choose (n - 2 * b) * (n - 2 * b).factorial * (2 * c + 2 * b - n).factorial) *
                n.factorial := by ring
            _ = (2 * n - 2 * b).factorial * (2 * c).factorial * n.factorial := by rw [f1, f2]
            _ = ((2 * n - 2 * b).choose n * n.factorial * (n - 2 * b).factorial) *
                (2 * c).factorial *
                (n.choose (2 * c + 2 * b - n) * (2 * c + 2 * b - n).factorial *
                  (2 * n - 2 * b - 2 * c).factorial) := by rw [f3, f4]
            _ = (2 * c).factorial * (2 * n - 2 * b - 2 * c).factorial *
                ((n - 2 * b).factorial * (2 * c + 2 * b - n).factorial * n.factorial) *
                ((2 * n - 2 * b).choose n * n.choose (2 * c + 2 * b - n)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
      calc (-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (n.choose c * n.choose b : ℤ) *
            (((2 * c).choose (n - 2 * b) * (2 * n - 2 * b).choose (2 * c) : ℤ) *
              ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - c)) * (1 - Polynomial.X) ^ (2 * c)).coeff n)
          = (-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (n.choose b : ℤ) *
            (((2 * n - 2 * b).choose (2 * c) * (2 * c).choose (n - 2 * b) : ℕ) : ℤ) *
            ((n.choose c : ℤ) *
              ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (n - c)) * (1 - Polynomial.X) ^ (2 * c)).coeff n) := by
            push_cast; ring
        _ = (-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (n.choose b : ℤ) *
            (((2 * n - 2 * b).choose n * n.choose (2 * c + 2 * b - n) : ℕ) : ℤ) *
            ((-1 : ℤ) ^ c * ((2 * (n - c)).choose (n - c) * (2 * c).choose c : ℤ)) := by
            rw [hcomb, hbl]
        _ = ((-1 : ℤ) ^ (n - c) * (-1 : ℤ) ^ (n - b) * (-1 : ℤ) ^ c) *
            ((2 * c).choose c * (2 * (n - c)).choose (n - c) : ℤ) *
            ((n.choose b * (2 * n - 2 * b).choose n : ℤ) * (n.choose (2 * c + 2 * b - n) : ℤ)) := by
            push_cast; ring
        _ = ((2 * c).choose c * (2 * (n - c)).choose (n - c) : ℤ) *
            ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ) *
              (n.choose (2 * c + 2 * b - n) : ℤ)) := by
            rw [hsign]; ring
    · simp [hcond]
  rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun b hb => hterm c hc b hb]
  unfold dSeq
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ n + 1))]
  · refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_range] at hb
    have h2b : 2 * b ≤ n := by omega
    by_cases h1 : n ≤ 2 * c + 2 * b
    · by_cases h2 : c + b ≤ n
      · simp [h2b, h1, h2]
      · simp only [h2b, h1, h2, and_false, ↓reduceIte]
        rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * c + 2 * b - n)]
        simp
    · simp [h2b, h1]
  · intro b _ hb
    simp only [Finset.mem_range, not_lt] at hb
    have : ¬ 2 * b ≤ n := by omega
    simp [this]

/-!
### Section 4: Proof of Part 2 (`coeff (n, n, n, n) den⁻¹ = a n`)
-/

private lemma ps_subst_C {R : Type*} [CommRing R] (a : PowerSeries R) (r : R) :
    PowerSeries.subst a (PowerSeries.C r) = PowerSeries.C r :=
  PowerSeries.subst_C r

private lemma ps_subst_sum {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.HasSubst a) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries R) :
    PowerSeries.subst a (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.subst a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : PowerSeries R) = PowerSeries.C 0 := (map_zero _).symm
    conv_lhs => rw [h0]
    rw [ps_subst_C, map_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, PowerSeries.subst_add ha, ih]

private lemma ps_coeff_X_pow_mul_lt {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R)
    (h : n < k) : PowerSeries.coeff n (PowerSeries.X ^ k * f) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [PowerSeries.coeff_X_pow]
  simp [show i ≠ k by omega]

private lemma ps_coeff_pow_of_const_zero {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (a ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
    · rw [ih (n - i) (by omega), mul_zero]

private lemma ps_coeff_subst_eq_sum {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst a f) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m f * PowerSeries.coeff n (a ^ m) := by
  have hsub : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  set P : PowerSeries R := ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m f) * PowerSeries.X ^ m
  set Q : PowerSeries R := PowerSeries.mk (fun k => PowerSeries.coeff (n + 1 + k) f)
  have hf : f = P + PowerSeries.X ^ (n + 1) * Q := by
    ext k
    rw [map_add]
    by_cases hk : k < n + 1
    · rw [ps_coeff_X_pow_mul_lt (n + 1) k Q hk, add_zero]
      simp only [P, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · have hP0 : PowerSeries.coeff k P = 0 := by
        simp only [P, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        refine Finset.sum_eq_zero fun m hm => ?_
        simp only [Finset.mem_range] at hm
        simp [show k ≠ m by omega]
      rw [hP0, zero_add]
      have hk' : k = (k - (n + 1)) + (n + 1) := by omega
      conv_rhs => rw [hk']
      rw [PowerSeries.coeff_X_pow_mul]
      simp [Q, show n + 1 + (k - (n + 1)) = k by omega]
  conv_lhs => rw [hf]
  rw [PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub,
    PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub, map_add]
  have htail : PowerSeries.coeff n (a ^ (n + 1) * PowerSeries.subst a Q) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [ps_coeff_pow_of_const_zero ha (n + 1) i (by omega), zero_mul]
  rw [htail, add_zero]
  have hsubstP : PowerSeries.subst a P =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m f) * a ^ m := by
    simp only [P, ps_subst_sum hsub]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.subst_mul hsub, ps_subst_C, PowerSeries.subst_pow hsub,
      PowerSeries.subst_X hsub]
  rw [hsubstP, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_C_mul]

private lemma ps_geom_pow {R : Type*} [CommRing R] (c : R) (k : ℕ) :
    (PowerSeries.mk (fun r => c ^ r)) ^ (k + 1) =
      PowerSeries.mk (fun r => ((k + r).choose k : R) * c ^ r) := by
  induction k with
  | zero =>
    ext r; simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext r
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    have hpow : ∀ i ∈ Finset.range (r + 1),
        ((k + i).choose k : R) * c ^ i * c ^ (r - i) = ((k + i).choose k : R) * c ^ r := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [mul_assoc, ← pow_add, show i + (r - i) = r by omega]
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
    congr 1
    have hnat : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), (k + i).choose k = (k + 1 + N).choose (k + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [Finset.sum_range_succ, ihN]
        have h1 : k + 1 + (N + 1) = (k + 1 + N) + 1 := by omega
        rw [h1, Nat.choose_succ_succ]
        have h2 : k + (N + 1) = k + 1 + N := by omega
        rw [h2]; ring
    rw [← Nat.cast_sum, hnat r]

private lemma ps_central_sq {R : Type*} [CommRing R] (p : R) :
    (1 - PowerSeries.C (4 * p) * PowerSeries.X) *
      (PowerSeries.mk (fun n => ((2 * n).choose n : R) * p ^ n)) ^ 2 = 1 := by
  set B : PowerSeries R := PowerSeries.mk (fun n => ((2 * n).choose n : R) * p ^ n)
  have hsq : B ^ 2 = PowerSeries.mk (fun n => (4 * p) ^ n) := by
    rw [sq]
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [B, PowerSeries.coeff_mk]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((2 * j).choose j : R) * p ^ j * (((2 * (n - j)).choose (n - j) : R) * p ^ (n - j)) =
        (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℕ) : R) * p ^ n := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hp : p ^ j * p ^ (n - j) = p ^ n := by rw [← pow_add, show j + (n - j) = n by omega]
      rw [Nat.cast_mul]
      calc ((2 * j).choose j : R) * p ^ j * (((2 * (n - j)).choose (n - j) : R) * p ^ (n - j))
          = ((2 * j).choose j : R) * ((2 * (n - j)).choose (n - j) : R) * (p ^ j * p ^ (n - j)) := by ring
        _ = ((2 * j).choose j : R) * ((2 * (n - j)).choose (n - j) : R) * p ^ n := by rw [hp]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, sum_central_binom_mul n]
    rw [mul_pow, Nat.cast_pow]; norm_num
  rw [hsq]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    rw [pow_succ']; ring

private lemma I_poly_series_eq :
    let v : Polynomial ℚ := Polynomial.X
    let q : Polynomial ℚ := 4 * v * (1 - v)
    let B1 : PowerSeries (Polynomial ℚ) := PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ))
    let u : PowerSeries (Polynomial ℚ) := PowerSeries.mk (fun r => (-q) ^ r)
    let w : PowerSeries (Polynomial ℚ) := PowerSeries.X
    u * PowerSeries.subst (w * u ^ 2) B1 =
      PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * (v ^ 2) ^ m) *
      PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * ((1 - v) ^ 2) ^ m) := by
  intro v q B1 u w
  have hu : (1 + PowerSeries.C q * w) * u = 1 := by
    ext k
    cases k with
    | zero => simp [u, w]
    | succ k =>
      rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [u, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ']; ring
  set Lps : PowerSeries (Polynomial ℚ) := u * PowerSeries.subst (w * u ^ 2) B1
  set Rps : PowerSeries (Polynomial ℚ) :=
    PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * (v ^ 2) ^ m) *
    PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * ((1 - v) ^ 2) ^ m)
  have hwc0 : PowerSeries.constantCoeff (w * u ^ 2) = 0 := by
    rw [map_mul, show PowerSeries.constantCoeff w = 0 from PowerSeries.constantCoeff_X, zero_mul]
  have hsub : PowerSeries.HasSubst (w * u ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hwc0
  have hB1 : (1 - PowerSeries.C (4 : Polynomial ℚ) * w) * B1 ^ 2 = 1 := by
    simpa [B1, w] using ps_central_sq (1 : Polynomial ℚ)
  have hLsq : ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) * Lps ^ 2 = 1 := by
    have hs := congr_arg (PowerSeries.subst (w * u ^ 2)) hB1
    have h1C : (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 := (map_one _).symm
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_sub hsub,
      PowerSeries.subst_mul hsub, ps_subst_C, PowerSeries.subst_X hsub,
      PowerSeries.subst_pow hsub] at hs
    have hsub1 : PowerSeries.subst (w * u ^ 2) (1 : PowerSeries (Polynomial ℚ)) = 1 := by
      conv_lhs => rw [h1C]
      rw [ps_subst_C, map_one]
    rw [hsub1] at hs
    have hmul : ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) * Lps ^ 2 =
        ((1 + PowerSeries.C q * w) * u) ^ 2 *
          ((1 - PowerSeries.C (4 : Polynomial ℚ) * (w * u ^ 2)) * (PowerSeries.subst (w * u ^ 2) B1) ^ 2) := by
      simp only [Lps]
      have : ((1 + PowerSeries.C q * w) * u) ^ 2 * (1 - PowerSeries.C (4 : Polynomial ℚ) * (w * u ^ 2)) =
          ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) * u ^ 2 := by
        calc ((1 + PowerSeries.C q * w) * u) ^ 2 * (1 - PowerSeries.C (4 : Polynomial ℚ) * (w * u ^ 2))
            = (1 + PowerSeries.C q * w) ^ 2 * u ^ 2 -
              ((1 + PowerSeries.C q * w) * u) ^ 2 * (PowerSeries.C (4 : Polynomial ℚ) * w) * u ^ 2 := by ring
          _ = (1 + PowerSeries.C q * w) ^ 2 * u ^ 2 -
              1 ^ 2 * (PowerSeries.C (4 : Polynomial ℚ) * w) * u ^ 2 := by rw [hu]
          _ = ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) * u ^ 2 := by ring
      calc ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) *
            (u * PowerSeries.subst (w * u ^ 2) B1) ^ 2
          = (((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) * u ^ 2) *
            (PowerSeries.subst (w * u ^ 2) B1) ^ 2 := by ring
        _ = ((1 + PowerSeries.C q * w) * u) ^ 2 *
            (1 - PowerSeries.C (4 : Polynomial ℚ) * (w * u ^ 2)) *
            (PowerSeries.subst (w * u ^ 2) B1) ^ 2 := by rw [← this]
        _ = ((1 + PowerSeries.C q * w) * u) ^ 2 *
            ((1 - PowerSeries.C (4 : Polynomial ℚ) * (w * u ^ 2)) *
              (PowerSeries.subst (w * u ^ 2) B1) ^ 2) := by ring
    rw [hmul, hu, hs]; ring
  have hRsq : ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) * Rps ^ 2 = 1 := by
    have h1 := ps_central_sq (v ^ 2)
    have h2 := ps_central_sq ((1 - v) ^ 2)
    have hfac : (1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w =
        (1 - PowerSeries.C (4 * v ^ 2) * w) * (1 - PowerSeries.C (4 * (1 - v) ^ 2) * w) := by
      have hq' : PowerSeries.C q = PowerSeries.C (4 * v * (1 - v)) := rfl
      rw [hq']
      have hC : PowerSeries.C (4 * v * (1 - v)) ^ 2 = PowerSeries.C ((4 * v * (1 - v)) ^ 2) := (map_pow _ _ _).symm
      have hC1 : PowerSeries.C (4 * v ^ 2) * PowerSeries.C (4 * (1 - v) ^ 2) =
          PowerSeries.C ((4 * v ^ 2) * (4 * (1 - v) ^ 2)) := (map_mul _ _ _).symm
      have hC2 : PowerSeries.C (4 * v ^ 2) + PowerSeries.C (4 * (1 - v) ^ 2) =
          PowerSeries.C (4 * v ^ 2 + 4 * (1 - v) ^ 2) := (map_add _ _ _).symm
      have hC3 : (2 : PowerSeries (Polynomial ℚ)) * PowerSeries.C (4 * v * (1 - v)) - PowerSeries.C 4 =
          PowerSeries.C (2 * (4 * v * (1 - v)) - 4) := by
        rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_sub]
      have hpoly1 : (4 * v * (1 - v)) ^ 2 = (4 * v ^ 2) * (4 * (1 - v) ^ 2) := by ring
      have hpoly2 : 2 * (4 * v * (1 - v)) - 4 = -(4 * v ^ 2 + 4 * (1 - v) ^ 2) := by ring
      calc (1 + PowerSeries.C (4 * v * (1 - v)) * w) ^ 2 - PowerSeries.C 4 * w
          = 1 + (2 * PowerSeries.C (4 * v * (1 - v)) - PowerSeries.C 4) * w +
            PowerSeries.C (4 * v * (1 - v)) ^ 2 * w ^ 2 := by ring
        _ = 1 + PowerSeries.C (2 * (4 * v * (1 - v)) - 4) * w +
            PowerSeries.C ((4 * v * (1 - v)) ^ 2) * w ^ 2 := by rw [hC3, hC]
        _ = 1 + PowerSeries.C (-(4 * v ^ 2 + 4 * (1 - v) ^ 2)) * w +
            PowerSeries.C ((4 * v ^ 2) * (4 * (1 - v) ^ 2)) * w ^ 2 := by rw [hpoly1, hpoly2]
        _ = 1 - (PowerSeries.C (4 * v ^ 2) + PowerSeries.C (4 * (1 - v) ^ 2)) * w +
            PowerSeries.C (4 * v ^ 2) * PowerSeries.C (4 * (1 - v) ^ 2) * w ^ 2 := by
            rw [map_neg, ← hC2, ← hC1]; ring
        _ = (1 - PowerSeries.C (4 * v ^ 2) * w) * (1 - PowerSeries.C (4 * (1 - v) ^ 2) * w) := by ring
    rw [hfac]
    calc (1 - PowerSeries.C (4 * v ^ 2) * w) * (1 - PowerSeries.C (4 * (1 - v) ^ 2) * w) * Rps ^ 2
        = ((1 - PowerSeries.C (4 * v ^ 2) * w) *
            (PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * (v ^ 2) ^ m)) ^ 2) *
          ((1 - PowerSeries.C (4 * (1 - v) ^ 2) * w) *
            (PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * ((1 - v) ^ 2) ^ m)) ^ 2) := by
          simp only [Rps]; ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1
  have hsq_eq : Lps ^ 2 = Rps ^ 2 := by
    have hM_unit : IsUnit ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [w]
    have hdiff : ((1 + PowerSeries.C q * w) ^ 2 - PowerSeries.C (4 : Polynomial ℚ) * w) * (Lps ^ 2 - Rps ^ 2) = 0 := by
      rw [mul_sub, hLsq, hRsq, sub_self]
    exact sub_eq_zero.mp (hM_unit.mul_right_eq_zero.mp hdiff)
  have hLR : Lps = Rps := by
    have hprod : (Lps + Rps) * (Lps - Rps) = 0 := by
      calc (Lps + Rps) * (Lps - Rps) = Lps ^ 2 - Rps ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsq_eq
    have hsum_unit : IsUnit (Lps + Rps) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hL0 : PowerSeries.constantCoeff Lps = 1 := by
        simp only [Lps, map_mul]
        have hu0 : PowerSeries.constantCoeff u = 1 := by simp [u]
        have hB0 : PowerSeries.constantCoeff (PowerSeries.subst (w * u ^ 2) B1) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, ps_coeff_subst_eq_sum hwc0]
          simp [B1]
        rw [hu0, hB0, mul_one]
      have hR0 : PowerSeries.constantCoeff Rps = 1 := by simp [Rps]
      rw [map_add, hL0, hR0]
      have h2 : (1 + 1 : Polynomial ℚ) = Polynomial.C (2 : ℚ) := by
        rw [one_add_one_eq_two, map_ofNat]
      rw [h2]
      exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map Polynomial.C
    exact sub_eq_zero.mp (hsum_unit.mul_right_eq_zero.mp hprod)
  exact hLR

private lemma I_poly_eq (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
      Polynomial.C (((2 * m).choose m * (n + m).choose (2 * m) : ℕ) : ℚ) *
        (-4 * Polynomial.X * (1 - Polynomial.X)) ^ (n - m)) =
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℕ) : ℚ) *
        Polynomial.X ^ (2 * j) * (1 - Polynomial.X) ^ (2 * (n - j)) := by
  set v : Polynomial ℚ := Polynomial.X
  set q : Polynomial ℚ := 4 * v * (1 - v)
  set B1 : PowerSeries (Polynomial ℚ) := PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ))
  set u : PowerSeries (Polynomial ℚ) := PowerSeries.mk (fun r => (-q) ^ r)
  set w : PowerSeries (Polynomial ℚ) := PowerSeries.X
  set Lps : PowerSeries (Polynomial ℚ) := u * PowerSeries.subst (w * u ^ 2) B1
  set Rps : PowerSeries (Polynomial ℚ) :=
    PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * (v ^ 2) ^ m) *
    PowerSeries.mk (fun m => (((2 * m).choose m : ℕ) : Polynomial ℚ) * ((1 - v) ^ 2) ^ m)
  have hwc0 : PowerSeries.constantCoeff (w * u ^ 2) = 0 := by
    rw [map_mul, show PowerSeries.constantCoeff w = 0 from PowerSeries.constantCoeff_X, zero_mul]
  have hsub : PowerSeries.HasSubst (w * u ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hwc0
  have hcoeff := congr_arg (PowerSeries.coeff n) I_poly_series_eq
  have hLn : PowerSeries.coeff n Lps =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (((2 * m).choose m * (n + m).choose (2 * m) : ℕ) : ℚ) *
          (-4 * v * (1 - v)) ^ (n - m) := by
    have hLexpand : Lps =
        (∑ m ∈ Finset.range (n + 1), PowerSeries.C (((2 * m).choose m : ℕ) : Polynomial ℚ) * w ^ m * u ^ (2 * m + 1)) +
        w ^ (n + 1) * (u * u ^ (2 * (n + 1)) *
          PowerSeries.subst (w * u ^ 2) (PowerSeries.mk (fun k => PowerSeries.coeff (n + 1 + k) B1))) := by
      set P : PowerSeries (Polynomial ℚ) :=
        ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m B1) * w ^ m
      set Q : PowerSeries (Polynomial ℚ) := PowerSeries.mk (fun k => PowerSeries.coeff (n + 1 + k) B1)
      have hB1split : B1 = P + w ^ (n + 1) * Q := by
        apply PowerSeries.ext
        intro k
        rw [map_add]
        by_cases hk : k < n + 1
        · rw [ps_coeff_X_pow_mul_lt (n + 1) k Q hk, add_zero]
          simp only [P, w, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hmk; simp [Ne.symm hmk]
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        · have hP0 : PowerSeries.coeff k P = 0 := by
            simp only [P, w, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
            refine Finset.sum_eq_zero fun m hm => ?_
            simp only [Finset.mem_range] at hm
            simp [show k ≠ m by omega]
          rw [hP0, zero_add]
          have hk' : k = (k - (n + 1)) + (n + 1) := by omega
          conv_rhs => rw [hk']
          rw [PowerSeries.coeff_X_pow_mul]
          simp [Q, show n + 1 + (k - (n + 1)) = k by omega]
      have hsubP : PowerSeries.subst (w * u ^ 2) P =
          ∑ m ∈ Finset.range (n + 1), PowerSeries.C (((2 * m).choose m : ℕ) : Polynomial ℚ) * (w * u ^ 2) ^ m := by
        simp only [P, ps_subst_sum hsub]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [PowerSeries.subst_mul hsub, ps_subst_C, PowerSeries.subst_pow hsub,
          PowerSeries.subst_X hsub]
        simp [B1]
      have halg1 : ∀ (a b c : PowerSeries (Polynomial ℚ)) (m : ℕ),
          c * (a * (b * c ^ 2) ^ m) = a * b ^ m * c ^ (2 * m + 1) := by
        intro a b c m
        rw [mul_pow, ← pow_mul, pow_succ]
        ac_rfl
      have halg2 : ∀ (b c d : PowerSeries (Polynomial ℚ)) (k : ℕ),
          c * ((b * c ^ 2) ^ k * d) = b ^ k * (c * c ^ (2 * k) * d) := by
        intro b c d k
        rw [mul_pow, ← pow_mul]
        ac_rfl
      calc Lps = u * PowerSeries.subst (w * u ^ 2) (P + w ^ (n + 1) * Q) := by rw [← hB1split]
        _ = u * PowerSeries.subst (w * u ^ 2) P +
            u * ((w * u ^ 2) ^ (n + 1) * PowerSeries.subst (w * u ^ 2) Q) := by
            rw [PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub,
              PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub, mul_add]
        _ = (∑ m ∈ Finset.range (n + 1),
              PowerSeries.C (((2 * m).choose m : ℕ) : Polynomial ℚ) * w ^ m * u ^ (2 * m + 1)) +
            w ^ (n + 1) * (u * u ^ (2 * (n + 1)) * PowerSeries.subst (w * u ^ 2) Q) := by
            rw [hsubP, Finset.mul_sum]
            exact congr_arg₂ (· + ·)
              (Finset.sum_congr rfl fun m _ => halg1 _ w u m)
              (halg2 w u _ (n + 1))
    rw [hLexpand, map_add, ps_coeff_X_pow_mul_lt (n + 1) n _ (by omega), add_zero, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    have hnm : n = (n - m) + m := by omega
    conv_lhs => rw [hnm]
    rw [PowerSeries.coeff_X_pow_mul, ps_geom_pow (-q) (2 * m), PowerSeries.coeff_mk]
    have hidx : 2 * m + (n - m) = n + m := by omega
    rw [hidx]
    have hqneg : -q = -4 * v * (1 - v) := by simp only [q]; ring
    rw [hqneg]
    simp only [Nat.cast_mul, map_mul, map_natCast]
    ring
  have hRn : PowerSeries.coeff n Rps =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℕ) : ℚ) *
          v ^ (2 * j) * (1 - v) ^ (2 * (n - j)) := by
    simp only [Rps]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PowerSeries.coeff_mk, ← pow_mul, Nat.cast_mul, map_mul, map_natCast]
    ring
  rw [← hLn, ← hRn]
  exact hcoeff

private lemma I_sum_eq (n r : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (r.choose j : ℚ) * (-4 : ℚ) ^ j * ((r + 2 * (n - j)).choose r : ℚ) *
        ((2 * (n - j)).choose (n - j) : ℚ)) =
    ∑ j ∈ Finset.range (n + 1),
      ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * (r.choose (2 * j) : ℚ) := by
  set φ : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  have hφC : ∀ c : ℚ, φ (Polynomial.C c) = PowerSeries.C c := Polynomial.coe_C
  have hφX : φ Polynomial.X = PowerSeries.X := Polynomial.coe_X
  set E : PowerSeries ℚ := PowerSeries.mk (fun k => (1 : ℚ) ^ k)
  have hE : (1 - PowerSeries.X : PowerSeries ℚ) * E = 1 := by
    ext k
    cases k with
    | zero => simp [E]
    | succ k =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
      simp [E]
  have hpoly := congr_arg (fun p : Polynomial ℚ => E ^ (2 * n + 1) * φ p) (I_poly_eq n)
  have hcoeff := congr_arg (PowerSeries.coeff r) hpoly
  have hL : PowerSeries.coeff r (E ^ (2 * n + 1) *
      φ (∑ m ∈ Finset.range (n + 1),
        Polynomial.C (((2 * m).choose m * (n + m).choose (2 * m) : ℕ) : ℚ) *
          (-4 * Polynomial.X * (1 - Polynomial.X)) ^ (n - m))) =
      ∑ j ∈ Finset.range (n + 1),
        (r.choose j : ℚ) * (-4 : ℚ) ^ j * ((r + 2 * (n - j)).choose r : ℚ) *
          ((2 * (n - j)).choose (n - j) : ℚ) := by
    rw [map_sum, Finset.mul_sum, map_sum]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        PowerSeries.coeff r (E ^ (2 * n + 1) *
          φ (Polynomial.C (((2 * m).choose m * (n + m).choose (2 * m) : ℕ) : ℚ) *
            (-4 * Polynomial.X * (1 - Polynomial.X)) ^ (n - m))) =
        if n - m ≤ r then
          ((2 * m).choose m * (n + m).choose (2 * m) : ℚ) * (-4 : ℚ) ^ (n - m) *
            ((r + 2 * m).choose (n + m) : ℚ)
        else 0 := by
      intro m hm
      simp only [Finset.mem_range] at hm
      have hre : E ^ (2 * n + 1) *
          φ (Polynomial.C (((2 * m).choose m * (n + m).choose (2 * m) : ℕ) : ℚ) *
            (-4 * Polynomial.X * (1 - Polynomial.X)) ^ (n - m)) =
          PowerSeries.C (((2 * m).choose m * (n + m).choose (2 * m) : ℚ) * (-4 : ℚ) ^ (n - m)) *
            (PowerSeries.X ^ (n - m) * E ^ (n + m + 1)) := by
        have hcoe : φ (Polynomial.C (((2 * m).choose m * (n + m).choose (2 * m) : ℕ) : ℚ) *
              (-4 * Polynomial.X * (1 - Polynomial.X)) ^ (n - m)) =
            PowerSeries.C (((2 * m).choose m * (n + m).choose (2 * m) : ℚ) * (-4 : ℚ) ^ (n - m)) *
              (PowerSeries.X ^ (n - m) * (1 - PowerSeries.X) ^ (n - m)) := by
          simp only [map_mul, map_pow, map_sub, map_one, map_neg, map_ofNat, hφC, hφX]
          rw [mul_pow, mul_pow]
          simp only [map_mul, Nat.cast_mul]
          ring
        rw [hcoe]
        have hEsplit : E ^ (2 * n + 1) = E ^ (n - m) * E ^ (n + m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hcancel : (1 - PowerSeries.X : PowerSeries ℚ) ^ (n - m) * E ^ (n - m) = 1 := by
          rw [← mul_pow, hE, one_pow]
        calc E ^ (2 * n + 1) *
              (PowerSeries.C (((2 * m).choose m * (n + m).choose (2 * m) : ℚ) * (-4 : ℚ) ^ (n - m)) *
                (PowerSeries.X ^ (n - m) * (1 - PowerSeries.X) ^ (n - m)))
            = PowerSeries.C (((2 * m).choose m * (n + m).choose (2 * m) : ℚ) * (-4 : ℚ) ^ (n - m)) *
              (PowerSeries.X ^ (n - m) * (((1 - PowerSeries.X) ^ (n - m) * E ^ (n - m)) * E ^ (n + m + 1))) := by
              rw [hEsplit]; ring
          _ = PowerSeries.C (((2 * m).choose m * (n + m).choose (2 * m) : ℚ) * (-4 : ℚ) ^ (n - m)) *
              (PowerSeries.X ^ (n - m) * E ^ (n + m + 1)) := by rw [hcancel, one_mul]
      rw [hre, PowerSeries.coeff_C_mul]
      by_cases hle : n - m ≤ r
      · simp only [hle, ↓reduceIte]
        have hr' : r = (r - (n - m)) + (n - m) := by omega
        conv_lhs => rw [hr']
        rw [PowerSeries.coeff_X_pow_mul]
        have hEg : E ^ (n + m + 1) = PowerSeries.mk (fun k => ((n + m + k).choose (n + m) : ℚ) * (1 : ℚ) ^ k) :=
          ps_geom_pow (1 : ℚ) (n + m)
        rw [hEg, PowerSeries.coeff_mk, one_pow, mul_one, show n + m + (r - (n - m)) = r + 2 * m by omega]
      · simp only [hle, ↓reduceIte]
        rw [ps_coeff_X_pow_mul_lt (n - m) r _ (by omega), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hsub1 : n + 1 - 1 - j = n - j := by omega
    have hsub2 : n - (n - j) = j := by omega
    rw [hsub1, hsub2]
    by_cases hjr : j ≤ r
    · simp only [hjr, ↓reduceIte]
      have hcomb : (n + (n - j)).choose (2 * (n - j)) * (r + 2 * (n - j)).choose (n + (n - j)) =
          r.choose j * (r + 2 * (n - j)).choose r := by
        have hm : (2 * (n - j)).factorial * j.factorial *
            ((n + (n - j)).factorial * (r - j).factorial * r.factorial) *
            ((n + (n - j)).choose (2 * (n - j)) * (r + 2 * (n - j)).choose (n + (n - j))) =
            (2 * (n - j)).factorial * j.factorial *
            ((n + (n - j)).factorial * (r - j).factorial * r.factorial) *
            (r.choose j * (r + 2 * (n - j)).choose r) := by
          have f1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * (n - j) ≤ n + (n - j))
          have f2 := Nat.choose_mul_factorial_mul_factorial (by omega : n + (n - j) ≤ r + 2 * (n - j))
          have f3 := Nat.choose_mul_factorial_mul_factorial hjr
          have f4 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ r + 2 * (n - j))
          rw [show n + (n - j) - 2 * (n - j) = j by omega] at f1
          rw [show r + 2 * (n - j) - (n + (n - j)) = r - j by omega] at f2
          rw [show r + 2 * (n - j) - r = 2 * (n - j) by omega] at f4
          calc (2 * (n - j)).factorial * j.factorial *
                ((n + (n - j)).factorial * (r - j).factorial * r.factorial) *
                ((n + (n - j)).choose (2 * (n - j)) * (r + 2 * (n - j)).choose (n + (n - j)))
              = ((n + (n - j)).choose (2 * (n - j)) * (2 * (n - j)).factorial * j.factorial) *
                ((r + 2 * (n - j)).choose (n + (n - j)) * (n + (n - j)).factorial * (r - j).factorial) *
                r.factorial := by ring
            _ = (n + (n - j)).factorial * (r + 2 * (n - j)).factorial * r.factorial := by rw [f1, f2]
            _ = (n + (n - j)).factorial *
                ((r + 2 * (n - j)).choose r * r.factorial * (2 * (n - j)).factorial) *
                (r.choose j * j.factorial * (r - j).factorial) := by rw [f4, f3]
            _ = (2 * (n - j)).factorial * j.factorial *
                ((n + (n - j)).factorial * (r - j).factorial * r.factorial) *
                (r.choose j * (r + 2 * (n - j)).choose r) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
      have hcombQ : ((n + (n - j)).choose (2 * (n - j)) : ℚ) * ((r + 2 * (n - j)).choose (n + (n - j)) : ℚ) =
          (r.choose j : ℚ) * ((r + 2 * (n - j)).choose r : ℚ) := by exact_mod_cast hcomb
      calc ((2 * (n - j)).choose (n - j) : ℚ) * ((n + (n - j)).choose (2 * (n - j)) : ℚ) *
            (-4 : ℚ) ^ j * ((r + 2 * (n - j)).choose (n + (n - j)) : ℚ)
          = ((2 * (n - j)).choose (n - j) : ℚ) * (-4 : ℚ) ^ j *
            (((n + (n - j)).choose (2 * (n - j)) : ℚ) * ((r + 2 * (n - j)).choose (n + (n - j)) : ℚ)) := by ring
        _ = ((2 * (n - j)).choose (n - j) : ℚ) * (-4 : ℚ) ^ j *
            ((r.choose j : ℚ) * ((r + 2 * (n - j)).choose r : ℚ)) := by rw [hcombQ]
        _ = (r.choose j : ℚ) * (-4 : ℚ) ^ j * ((r + 2 * (n - j)).choose r : ℚ) *
            ((2 * (n - j)).choose (n - j) : ℚ) := by ring
    · simp only [hjr, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]
      simp
  have hR : PowerSeries.coeff r (E ^ (2 * n + 1) *
      φ (∑ j ∈ Finset.range (n + 1),
        Polynomial.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℕ) : ℚ) *
          Polynomial.X ^ (2 * j) * (1 - Polynomial.X) ^ (2 * (n - j)))) =
      ∑ j ∈ Finset.range (n + 1),
        ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * (r.choose (2 * j) : ℚ) := by
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hre : E ^ (2 * n + 1) *
        φ (Polynomial.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℕ) : ℚ) *
          Polynomial.X ^ (2 * j) * (1 - Polynomial.X) ^ (2 * (n - j))) =
        PowerSeries.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ)) *
          (PowerSeries.X ^ (2 * j) * E ^ (2 * j + 1)) := by
      have hcoe : φ (Polynomial.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℕ) : ℚ) *
            Polynomial.X ^ (2 * j) * (1 - Polynomial.X) ^ (2 * (n - j))) =
          PowerSeries.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ)) *
            (PowerSeries.X ^ (2 * j) * (1 - PowerSeries.X) ^ (2 * (n - j))) := by
        simp only [map_mul, map_pow, map_sub, map_one, hφC, hφX, Nat.cast_mul]
        ring
      rw [hcoe]
      have hEsplit : E ^ (2 * n + 1) = E ^ (2 * (n - j)) * E ^ (2 * j + 1) := by
        rw [← pow_add]; congr 1; omega
      have hcancel : (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * (n - j)) * E ^ (2 * (n - j)) = 1 := by
        rw [← mul_pow, hE, one_pow]
      calc E ^ (2 * n + 1) *
            (PowerSeries.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ)) *
              (PowerSeries.X ^ (2 * j) * (1 - PowerSeries.X) ^ (2 * (n - j))))
          = PowerSeries.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ)) *
            (PowerSeries.X ^ (2 * j) *
              (((1 - PowerSeries.X) ^ (2 * (n - j)) * E ^ (2 * (n - j))) * E ^ (2 * j + 1))) := by
            rw [hEsplit]; ring
        _ = PowerSeries.C (((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ)) *
            (PowerSeries.X ^ (2 * j) * E ^ (2 * j + 1)) := by rw [hcancel, one_mul]
    rw [hre, PowerSeries.coeff_C_mul]
    by_cases hjr : 2 * j ≤ r
    · have hr' : r = (r - 2 * j) + 2 * j := by omega
      conv_lhs => rw [hr']
      rw [PowerSeries.coeff_X_pow_mul]
      have hEg : E ^ (2 * j + 1) = PowerSeries.mk (fun k => ((2 * j + k).choose (2 * j) : ℚ) * (1 : ℚ) ^ k) :=
        ps_geom_pow (1 : ℚ) (2 * j)
      rw [hEg, PowerSeries.coeff_mk, one_pow, mul_one, show 2 * j + (r - 2 * j) = r by omega]
    · rw [ps_coeff_X_pow_mul_lt (2 * j) r _ (by omega), Nat.choose_eq_zero_of_lt (by omega : r < 2 * j)]
      simp
  rw [← hL, ← hR]
  exact hcoeff

private noncomputable def exp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d]

@[simp] private lemma exp4_0 (a b c d : ℕ) : exp4 a b c d 0 = a := rfl
@[simp] private lemma exp4_1 (a b c d : ℕ) : exp4 a b c d 1 = b := rfl
@[simp] private lemma exp4_2 (a b c d : ℕ) : exp4 a b c d 2 = c := rfl
@[simp] private lemma exp4_3 (a b c d : ℕ) : exp4 a b c d 3 = d := rfl

private def mv4Mk (f : (Fin 4 →₀ ℕ) → ℚ) : MvPowerSeries (Fin 4) ℚ := f

@[simp] private lemma coeff_mv4Mk (e : Fin 4 →₀ ℕ) (f : (Fin 4 →₀ ℕ) → ℚ) :
    MvPowerSeries.coeff e (mv4Mk f) = f e := rfl

private lemma mv4_coeff_X_mul (i : Fin 4) (S : MvPowerSeries (Fin 4) ℚ) (e : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X i * S) =
      if e i = 0 then 0 else MvPowerSeries.coeff (e - Finsupp.single i 1) S := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hi : e i = 0
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [MvPowerSeries.coeff_X]
    by_cases hp1 : p.1 = Finsupp.single i 1
    · rw [hp1] at hp
      have := congr_arg (fun s : Fin 4 →₀ ℕ => s i) hp
      simp at this; omega
    · simp [hp1]
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (Finsupp.single i 1, e - Finsupp.single i 1)]
    · simp [MvPowerSeries.coeff_X]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [MvPowerSeries.coeff_X]
      by_cases hp1 : p.1 = Finsupp.single i 1
      · exfalso; apply hne
        have hp2 : p.2 = e - Finsupp.single i 1 := by
          ext t
          have ht := congr_arg (fun s : Fin 4 →₀ ℕ => s t) hp
          rw [hp1] at ht
          simp only [Finsupp.add_apply, Finsupp.tsub_apply] at ht ⊢
          by_cases hti : t = i
          · subst hti; simp at ht ⊢; omega
          · simp [Finsupp.single_eq_of_ne hti] at ht ⊢; omega
        exact Prod.ext hp1 hp2
      · simp [hp1]
    · intro hnot; exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext t
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hti : t = i
      · subst hti; simp; omega
      · simp [Finsupp.single_eq_of_ne hti]

private lemma mv4_coeff_mul_sep (f g : MvPowerSeries (Fin 4) ℚ)
    (hf : ∀ e, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e f = 0)
    (hg : ∀ e, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e g = 0)
    (a b c d : ℕ) :
    MvPowerSeries.coeff (exp4 a b c d) (f * g) =
      MvPowerSeries.coeff (exp4 a 0 0 d) f * MvPowerSeries.coeff (exp4 0 b c 0) g := by
  rw [MvPowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (exp4 a 0 0 d, exp4 0 b c 0)]
  · intro ⟨e1, e2⟩ hmem hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    by_cases h1 : e1 1 ≠ 0 ∨ e1 2 ≠ 0
    · rw [hf e1 h1, zero_mul]
    · by_cases h2 : e2 0 ≠ 0 ∨ e2 3 ≠ 0
      · rw [hg e2 h2, mul_zero]
      · exfalso
        apply hne
        push Not at h1 h2
        have he1 : e1 = exp4 a 0 0 d := by
          ext t
          have ht := congr_arg (fun s : Fin 4 →₀ ℕ => s t) hmem
          fin_cases t
          · simp at ht ⊢; omega
          · simp [h1.1]
          · simp [h1.2]
          · simp at ht ⊢; omega
        have he2 : e2 = exp4 0 b c 0 := by
          ext t
          have ht := congr_arg (fun s : Fin 4 →₀ ℕ => s t) hmem
          fin_cases t
          · simp [h2.1]
          · simp at ht ⊢; omega
          · simp at ht ⊢; omega
          · simp [h2.2]
        exact Prod.ext he1 he2
  · intro hnot
    exfalso; apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext t; fin_cases t <;> simp

private lemma mv4_vanish_mul_right {k : ℕ} {f g : MvPowerSeries (Fin 4) ℚ}
    (hf : ∀ e, e 1 + e 2 < k → MvPowerSeries.coeff e f = 0) :
    ∀ e, e 1 + e 2 < k → MvPowerSeries.coeff e (f * g) = 0 := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : p.1 1 + p.2 1 = e 1 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp; simpa using this
  have h2 : p.1 2 + p.2 2 = e 2 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp; simpa using this
  rw [hf p.1 (by omega), zero_mul]

private lemma mv4_vanish_mul_add {k1 k2 : ℕ} {f g : MvPowerSeries (Fin 4) ℚ}
    (hf : ∀ e, e 1 + e 2 < k1 → MvPowerSeries.coeff e f = 0)
    (hg : ∀ e, e 1 + e 2 < k2 → MvPowerSeries.coeff e g = 0) :
    ∀ e, e 1 + e 2 < k1 + k2 → MvPowerSeries.coeff e (f * g) = 0 := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : p.1 1 + p.2 1 = e 1 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp; simpa using this
  have h2 : p.1 2 + p.2 2 = e 2 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp; simpa using this
  by_cases hc : p.1 1 + p.1 2 < k1
  · rw [hf p.1 hc, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private lemma mv4_vanish_pow {f : MvPowerSeries (Fin 4) ℚ}
    (hf : ∀ e, e 1 + e 2 < 1 → MvPowerSeries.coeff e f = 0) :
    ∀ k e, e 1 + e 2 < k → MvPowerSeries.coeff e (f ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    intro e he
    rw [pow_succ']
    exact mv4_vanish_mul_add hf ih e (by omega)

private lemma mv4_only_xt_mul {f g : MvPowerSeries (Fin 4) ℚ}
    (hf : ∀ e, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e f = 0)
    (hg : ∀ e, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e g = 0) :
    ∀ e, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e (f * g) = 0 := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : p.1 1 + p.2 1 = e 1 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp; simpa using this
  have h2 : p.1 2 + p.2 2 = e 2 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp; simpa using this
  by_cases c1 : p.1 1 ≠ 0 ∨ p.1 2 ≠ 0
  · rw [hf p.1 c1, zero_mul]
  · push Not at c1
    have c2 : p.2 1 ≠ 0 ∨ p.2 2 ≠ 0 := by omega
    rw [hg p.2 c2, mul_zero]

private lemma mv4_only_yz_mul {f g : MvPowerSeries (Fin 4) ℚ}
    (hf : ∀ e, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e f = 0)
    (hg : ∀ e, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e g = 0) :
    ∀ e, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e (f * g) = 0 := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h0 : p.1 0 + p.2 0 = e 0 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 0) hp; simpa using this
  have h3 : p.1 3 + p.2 3 = e 3 := by
    have := congr_arg (fun s : Fin 4 →₀ ℕ => s 3) hp; simpa using this
  by_cases c1 : p.1 0 ≠ 0 ∨ p.1 3 ≠ 0
  · rw [hf p.1 c1, zero_mul]
  · push Not at c1
    have c2 : p.2 0 ≠ 0 ∨ p.2 3 ≠ 0 := by omega
    rw [hg p.2 c2, mul_zero]

private lemma mv4_only_xt_pow {f : MvPowerSeries (Fin 4) ℚ}
    (hf : ∀ e, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e f = 0) (k : ℕ) :
    ∀ e, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e (f ^ k) = 0 := by
  induction k with
  | zero =>
    intro e he
    rw [pow_zero, MvPowerSeries.coeff_one]
    have hne : e ≠ 0 := by
      intro hz; subst hz; simp at he
    simp [hne]
  | succ k ih =>
    rw [pow_succ']
    exact mv4_only_xt_mul hf ih

private lemma mv4_only_yz_pow {f : MvPowerSeries (Fin 4) ℚ}
    (hf : ∀ e, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e f = 0) (k : ℕ) :
    ∀ e, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e (f ^ k) = 0 := by
  induction k with
  | zero =>
    intro e he
    rw [pow_zero, MvPowerSeries.coeff_one]
    have hne : e ≠ 0 := by
      intro hz; subst hz; simp at he
    simp [hne]
  | succ k ih =>
    rw [pow_succ']
    exact mv4_only_yz_mul hf ih

private lemma mv4_inv_one_sub_xt :
    (1 - MvPowerSeries.X (0 : Fin 4) - MvPowerSeries.X (3 : Fin 4) : MvPowerSeries (Fin 4) ℚ)⁻¹ =
      mv4Mk (fun e => if e 1 = 0 ∧ e 2 = 0 then ((e 0 + e 3).choose (e 0) : ℚ) else 0) := by
  set α : MvPowerSeries (Fin 4) ℚ := 1 - MvPowerSeries.X 0 - MvPowerSeries.X 3
  set S : MvPowerSeries (Fin 4) ℚ :=
    mv4Mk (fun e => if e 1 = 0 ∧ e 2 = 0 then ((e 0 + e 3).choose (e 0) : ℚ) else 0)
  have hα0 : MvPowerSeries.constantCoeff α ≠ 0 := by simp [α]
  have hmul : α * S = 1 := by
    ext e
    have hexp : α * S = S - MvPowerSeries.X 0 * S - MvPowerSeries.X 3 * S := by
      simp only [α]; ring
    rw [hexp, map_sub, map_sub, mv4_coeff_X_mul, mv4_coeff_X_mul]
    simp only [S, coeff_mv4Mk, MvPowerSeries.coeff_one]
    set ea : Fin 4 →₀ ℕ := e - Finsupp.single (0 : Fin 4) 1
    set eb : Fin 4 →₀ ℕ := e - Finsupp.single (3 : Fin 4) 1
    have hea1 : ea 1 = e 1 := by simp [ea]
    have hea2 : ea 2 = e 2 := by simp [ea]
    have heb1 : eb 1 = e 1 := by simp [eb]
    have heb2 : eb 2 = e 2 := by simp [eb]
    rw [hea1, hea2, heb1, heb2]
    by_cases h12 : e 1 = 0 ∧ e 2 = 0
    · simp only [h12, and_self, ↓reduceIte]
      by_cases h0 : e 0 = 0
      · by_cases h3 : e 3 = 0
        · have he0 : e = 0 := by
            ext t; fin_cases t <;> simp [h0, h12.1, h12.2, h3]
          simp [he0]
        · have he0 : e ≠ 0 := fun hz => h3 (by simp [hz])
          have heb0 : eb 0 = 0 := by simp [eb, h0]
          simp [h0, h3, he0, heb0]
      · by_cases h3 : e 3 = 0
        · have he0 : e ≠ 0 := fun hz => h0 (by simp [hz])
          have hea3 : ea 3 = 0 := by simp [ea, h3]
          simp [h0, h3, he0, hea3]
        · have he0 : e ≠ 0 := fun hz => h0 (by simp [hz])
          simp only [h0, h3, he0, ↓reduceIte]
          have ha0 : ea 0 = e 0 - 1 := by simp [ea]
          have ha3 : ea 3 = e 3 := by simp [ea]
          have hb0 : eb 0 = e 0 := by simp [eb]
          have hb3 : eb 3 = e 3 - 1 := by simp [eb]
          rw [ha0, ha3, hb0, hb3]
          obtain ⟨a, ha⟩ : ∃ a, e 0 = a + 1 := ⟨e 0 - 1, by omega⟩
          obtain ⟨d, hd⟩ : ∃ d, e 3 = d + 1 := ⟨e 3 - 1, by omega⟩
          rw [ha, hd]
          have h1 : a + 1 - 1 = a := by omega
          have h2 : d + 1 - 1 = d := by omega
          rw [h1, h2]
          have hch : (a + 1 + (d + 1)).choose (a + 1) =
              (a + (d + 1)).choose a + (a + 1 + d).choose (a + 1) := by
            rw [show a + 1 + (d + 1) = (a + d + 1) + 1 by omega,
              show a + (d + 1) = a + d + 1 by omega,
              show a + 1 + d = a + d + 1 by omega, Nat.choose_succ_succ]
          have hchQ : ((a + 1 + (d + 1)).choose (a + 1) : ℚ) =
              ((a + (d + 1)).choose a : ℚ) + ((a + 1 + d).choose (a + 1) : ℚ) := by
            exact_mod_cast hch
          linarith
    · have he0 : e ≠ 0 := fun hz => h12 (by simp [hz])
      simp [h12, he0]
  calc α⁻¹ = α⁻¹ * (α * S) := by rw [hmul, mul_one]
    _ = (α⁻¹ * α) * S := by rw [mul_assoc]
    _ = S := by rw [MvPowerSeries.inv_mul_cancel α hα0, one_mul]

private lemma mv4_inv_one_sub_xt_pow (r : ℕ) :
    ((1 - MvPowerSeries.X (0 : Fin 4) - MvPowerSeries.X (3 : Fin 4) : MvPowerSeries (Fin 4) ℚ)⁻¹) ^ (r + 1) =
      mv4Mk (fun e => if e 1 = 0 ∧ e 2 = 0 then
        ((r + e 0 + e 3).choose r * (e 0 + e 3).choose (e 0) : ℚ) else 0) := by
  induction r with
  | zero =>
    rw [pow_one, mv4_inv_one_sub_xt]
    ext e; simp
  | succ r ih =>
    rw [pow_succ, ih, mv4_inv_one_sub_xt]
    ext e
    rw [MvPowerSeries.coeff_mul]
    simp only [coeff_mv4Mk]
    by_cases h12 : e 1 = 0 ∧ e 2 = 0
    · simp only [h12, and_self, ↓reduceIte]
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
          (if p.1 1 = 0 ∧ p.1 2 = 0 then ((r + p.1 0 + p.1 3).choose r * (p.1 0 + p.1 3).choose (p.1 0) : ℚ) else 0) *
          (if p.2 1 = 0 ∧ p.2 2 = 0 then ((p.2 0 + p.2 3).choose (p.2 0) : ℚ) else 0) =
          ∑ i ∈ Finset.range (e 0 + 1), ∑ j ∈ Finset.range (e 3 + 1),
            ((r + i + j).choose r * (i + j).choose i : ℚ) * ((e 0 - i + (e 3 - j)).choose (e 0 - i) : ℚ) := by
        rw [Finset.sum_sigma']
        symm
        refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (exp4 p.1 0 0 p.2, exp4 (e 0 - p.1) 0 0 (e 3 - p.2)))
          ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
          ext t; fin_cases t <;> simp [h12.1, h12.2] <;> omega
        · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
          have h0 := congr_arg (fun x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) => x.1 0) heq
          have h3 := congr_arg (fun x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) => x.1 3) heq
          simp only [exp4_0, exp4_3] at h0 h3
          exact Sigma.ext h0 (heq_of_eq h3)
        · intro ⟨e1, e2⟩ hp
          simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have h0 : e1 0 + e2 0 = e 0 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 0) hp; simpa using this
          have h1 : e1 1 + e2 1 = 0 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp; simpa [h12.1] using this
          have h2 : e1 2 + e2 2 = 0 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp; simpa [h12.2] using this
          have h3 : e1 3 + e2 3 = e 3 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 3) hp; simpa using this
          refine ⟨⟨e1 0, e1 3⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
          · exact Prod.ext
              (by ext t; fin_cases t <;> simp <;> omega)
              (by ext t; fin_cases t <;> simp <;> omega)
        · intro ⟨i, j⟩ _
          simp
      rw [hsum]
      have hnat : ∑ i ∈ Finset.range (e 0 + 1), ∑ j ∈ Finset.range (e 3 + 1),
          (r + i + j).choose r * (i + j).choose i * (e 0 - i + (e 3 - j)).choose (e 0 - i) =
          (r + 1 + e 0 + e 3).choose (r + 1) * (e 0 + e 3).choose (e 0) := by
        have hstep : ∑ i ∈ Finset.range (e 0 + 1), ∑ j ∈ Finset.range (e 3 + 1),
            (r + i + j).choose r * (i + j).choose i * (e 0 - i + (e 3 - j)).choose (e 0 - i) =
            ∑ s ∈ Finset.range (e 0 + e 3 + 1),
              (r + s).choose r * ∑ i ∈ Finset.range (e 0 + 1),
                s.choose i * (e 0 + e 3 - s).choose (e 0 - i) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij_ne_zero (fun p _ _ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
          · intro ⟨i, j⟩ hp _
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
          · intro ⟨i1, j1⟩ _ _ ⟨i2, j2⟩ _ _ heq
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            rcases heq with ⟨h1, h2⟩
            change i1 + j1 = i2 + j2 at h1
            change i1 = i2 at h2
            have hj : j1 = j2 := by omega
            exact Sigma.ext h2 (heq_of_eq hj)
          · intro ⟨s, i⟩ hp hne
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            have his : i ≤ s := by
              by_contra hgt
              rw [Nat.choose_eq_zero_of_lt (by omega : s < i)] at hne; simp at hne
            have hje3 : s - i ≤ e 3 := by
              by_contra hgt
              rw [Nat.choose_eq_zero_of_lt (by omega : e 0 + e 3 - s < e 0 - i)] at hne; simp at hne
            refine ⟨⟨i, s - i⟩, ?_, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]; omega
            · rw [show i + (s - i) = s by omega,
                show r + i + (s - i) = r + s by omega,
                show e 0 - i + (e 3 - (s - i)) = e 0 + e 3 - s by omega]
              simpa [mul_assoc] using hne
            · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
          · intro ⟨i, j⟩ hp _
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            rw [show e 0 - i + (e 3 - j) = e 0 + e 3 - (i + j) by omega,
              show r + (i + j) = r + i + j by omega]
            ring
        rw [hstep]
        have hinner : ∀ s ∈ Finset.range (e 0 + e 3 + 1),
            ∑ i ∈ Finset.range (e 0 + 1), s.choose i * (e 0 + e 3 - s).choose (e 0 - i) =
            (e 0 + e 3).choose (e 0) := by
          intro s hs
          simp only [Finset.mem_range] at hs
          have hcv := Nat.add_choose_eq s (e 0 + e 3 - s) (e 0)
          rw [show s + (e 0 + e 3 - s) = e 0 + e 3 by omega,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcv
          exact hcv.symm
        rw [Finset.sum_congr rfl fun s hs => by rw [hinner s hs], ← Finset.sum_mul]
        congr 1
        have hhock : ∀ N : ℕ, ∑ s ∈ Finset.range (N + 1), (r + s).choose r =
            (r + 1 + N).choose (r + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ N ihN =>
            rw [Finset.sum_range_succ, ihN, show r + 1 + (N + 1) = (r + 1 + N) + 1 by omega,
              Nat.choose_succ_succ, show r + (N + 1) = r + 1 + N by omega]
            ring
        simpa [add_assoc] using hhock (e 0 + e 3)
      have hcast : ∑ i ∈ Finset.range (e 0 + 1), ∑ j ∈ Finset.range (e 3 + 1),
          ((r + i + j).choose r * (i + j).choose i : ℚ) * ((e 0 - i + (e 3 - j)).choose (e 0 - i) : ℚ) =
          ((∑ i ∈ Finset.range (e 0 + 1), ∑ j ∈ Finset.range (e 3 + 1),
            (r + i + j).choose r * (i + j).choose i * (e 0 - i + (e 3 - j)).choose (e 0 - i) : ℕ) : ℚ) := by
        push_cast; rfl
      rw [hcast, hnat]
      push_cast; ring
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : p.1 1 + p.2 1 = e 1 := by
        have := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp; simpa using this
      have h2 : p.1 2 + p.2 2 = e 2 := by
        have := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp; simpa using this
      by_cases c1 : p.1 1 = 0 ∧ p.1 2 = 0
      · have c2 : ¬ (p.2 1 = 0 ∧ p.2 2 = 0) := by omega
        simp [c2]
      · simp [c1]

private lemma mv4_inv_one_add_2z :
    (1 + 2 * MvPowerSeries.X (2 : Fin 4) : MvPowerSeries (Fin 4) ℚ)⁻¹ =
      mv4Mk (fun e => if e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0 then (-2 : ℚ) ^ (e 2) else 0) := by
  set β : MvPowerSeries (Fin 4) ℚ := 1 + 2 * MvPowerSeries.X 2
  set S : MvPowerSeries (Fin 4) ℚ :=
    mv4Mk (fun e => if e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0 then (-2 : ℚ) ^ (e 2) else 0)
  have hβ0 : MvPowerSeries.constantCoeff β ≠ 0 := by simp [β]
  have hmul : β * S = 1 := by
    ext e
    have hexp : β * S = S + MvPowerSeries.C (2 : ℚ) * (MvPowerSeries.X 2 * S) := by
      simp only [β, map_ofNat]; ring
    rw [hexp, map_add, MvPowerSeries.coeff_C_mul, mv4_coeff_X_mul]
    simp only [S, coeff_mv4Mk, MvPowerSeries.coeff_one]
    set ec : Fin 4 →₀ ℕ := e - Finsupp.single (2 : Fin 4) 1
    have hec0 : ec 0 = e 0 := by simp [ec]
    have hec1 : ec 1 = e 1 := by simp [ec]
    have hec3 : ec 3 = e 3 := by simp [ec]
    rw [hec0, hec1, hec3]
    by_cases h013 : e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0
    · by_cases h2 : e 2 = 0
      · have he0 : e = 0 := by ext t; fin_cases t <;> simp [h013.1, h013.2.1, h2, h013.2.2]
        simp [he0]
      · have he0 : e ≠ 0 := fun hz => h2 (by simp [hz])
        simp only [h013, h2, he0, and_self, ↓reduceIte]
        have he2 : ec 2 = e 2 - 1 := by simp [ec]
        rw [he2]
        obtain ⟨c, hc⟩ : ∃ c, e 2 = c + 1 := ⟨e 2 - 1, by omega⟩
        rw [hc, Nat.add_sub_cancel, pow_succ']; ring
    · have he0 : e ≠ 0 := fun hz => h013 (by simp [hz])
      simp [h013, he0]
  calc β⁻¹ = β⁻¹ * (β * S) := by rw [hmul, mul_one]
    _ = (β⁻¹ * β) * S := by rw [mul_assoc]
    _ = S := by rw [MvPowerSeries.inv_mul_cancel β hβ0, one_mul]

private lemma mv4_inv_one_add_2z_pow (k : ℕ) :
    ((1 + 2 * MvPowerSeries.X (2 : Fin 4) : MvPowerSeries (Fin 4) ℚ)⁻¹) ^ (k + 1) =
      mv4Mk (fun e => if e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0 then
        ((k + e 2).choose k : ℚ) * (-2 : ℚ) ^ (e 2) else 0) := by
  induction k with
  | zero =>
    rw [pow_one, mv4_inv_one_add_2z]
    ext e; simp
  | succ k ih =>
    rw [pow_succ, ih, mv4_inv_one_add_2z]
    ext e
    rw [MvPowerSeries.coeff_mul]
    simp only [coeff_mv4Mk]
    by_cases h013 : e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0
    · simp only [h013, and_self, ↓reduceIte]
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
          (if p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.1 3 = 0 then ((k + p.1 2).choose k : ℚ) * (-2 : ℚ) ^ p.1 2 else 0) *
          (if p.2 0 = 0 ∧ p.2 1 = 0 ∧ p.2 3 = 0 then (-2 : ℚ) ^ p.2 2 else 0) =
          ∑ i ∈ Finset.range (e 2 + 1), ((k + i).choose k : ℚ) * (-2 : ℚ) ^ i * (-2 : ℚ) ^ (e 2 - i) := by
        symm
        refine Finset.sum_nbij (fun i => (exp4 0 0 i 0, exp4 0 0 (e 2 - i) 0)) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hi ⊢
          ext t; fin_cases t <;> simp [h013.1, h013.2.1, h013.2.2]
          omega
        · intro i1 _ i2 _ heq
          have h2 := congr_arg (fun x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) => x.1 2) heq
          simpa using h2
        · intro ⟨e1, e2⟩ hp
          simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have h0 : e1 0 + e2 0 = 0 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 0) hp; simpa [h013.1] using this
          have h1 : e1 1 + e2 1 = 0 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp; simpa [h013.2.1] using this
          have h2 : e1 2 + e2 2 = e 2 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp; simpa using this
          have h3 : e1 3 + e2 3 = 0 := by
            have := congr_arg (fun s : Fin 4 →₀ ℕ => s 3) hp; simpa [h013.2.2] using this
          refine ⟨e1 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          exact Prod.ext
            (by ext t; fin_cases t <;> simp <;> omega)
            (by ext t; fin_cases t <;> simp <;> omega)
        · intro i _; simp
      rw [hsum]
      have hpow : ∀ i ∈ Finset.range (e 2 + 1),
          ((k + i).choose k : ℚ) * (-2 : ℚ) ^ i * (-2 : ℚ) ^ (e 2 - i) =
          ((k + i).choose k : ℚ) * (-2 : ℚ) ^ e 2 := by
        intro i hi; simp only [Finset.mem_range] at hi
        rw [mul_assoc, ← pow_add, show i + (e 2 - i) = e 2 by omega]
      rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
      congr 1
      have hhock : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), (k + i).choose k =
          (k + 1 + N).choose (k + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Finset.sum_range_succ, ihN, show k + 1 + (N + 1) = (k + 1 + N) + 1 by omega,
            Nat.choose_succ_succ, show k + (N + 1) = k + 1 + N by omega]
          ring
      rw [← Nat.cast_sum, hhock (e 2)]
    · simp only [h013, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h0 : p.1 0 + p.2 0 = e 0 := by
        have := congr_arg (fun s : Fin 4 →₀ ℕ => s 0) hp; simpa using this
      have h1 : p.1 1 + p.2 1 = e 1 := by
        have := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp; simpa using this
      have h3 : p.1 3 + p.2 3 = e 3 := by
        have := congr_arg (fun s : Fin 4 →₀ ℕ => s 3) hp; simpa using this
      by_cases c1 : p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.1 3 = 0
      · have c2 : ¬ (p.2 0 = 0 ∧ p.2 1 = 0 ∧ p.2 3 = 0) := by omega
        simp [c2]
      · simp [c1]

private lemma mv4_coeff_xt_term (n r : ℕ) :
    MvPowerSeries.coeff (exp4 n 0 0 n)
      ((1 - 4 * MvPowerSeries.X (0 : Fin 4) * MvPowerSeries.X (3 : Fin 4) : MvPowerSeries (Fin 4) ℚ) ^ r *
       ((1 - MvPowerSeries.X (0 : Fin 4) - MvPowerSeries.X (3 : Fin 4))⁻¹) ^ (r + 1)) =
    ∑ j ∈ Finset.range (n + 1),
      ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * (r.choose (2 * j) : ℚ) := by
  rw [← I_sum_eq n r]
  set x : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 0
  set t : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 3
  have hexp : (1 - 4 * x * t) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        MvPowerSeries.C ((r.choose j : ℚ) * (-4 : ℚ) ^ j) * (x ^ j * t ^ j) := by
    have hbase : 1 - 4 * x * t = MvPowerSeries.C (-4 : ℚ) * (x * t) + 1 := by
      simp only [map_neg, map_ofNat]; ring
    rw [hbase, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_pow, mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [hexp, Finset.sum_mul, map_sum, mv4_inv_one_sub_xt_pow]
  have hterm : ∀ j ∈ Finset.range (r + 1),
      MvPowerSeries.coeff (exp4 n 0 0 n)
        (MvPowerSeries.C ((r.choose j : ℚ) * (-4 : ℚ) ^ j) * (x ^ j * t ^ j) *
         mv4Mk (fun e => if e 1 = 0 ∧ e 2 = 0 then
           ((r + e 0 + e 3).choose r * (e 0 + e 3).choose (e 0) : ℚ) else 0)) =
      if j ≤ n then
        (r.choose j : ℚ) * (-4 : ℚ) ^ j * ((r + 2 * (n - j)).choose r : ℚ) *
          ((2 * (n - j)).choose (n - j) : ℚ)
      else 0 := by
    intro j _
    rw [mul_assoc, MvPowerSeries.coeff_C_mul]
    set S : MvPowerSeries (Fin 4) ℚ := mv4Mk (fun e => if e 1 = 0 ∧ e 2 = 0 then
      ((r + e 0 + e 3).choose r * (e 0 + e 3).choose (e 0) : ℚ) else 0)
    have hxt : MvPowerSeries.coeff (exp4 n 0 0 n) (x ^ j * t ^ j * S) =
        if j ≤ n then MvPowerSeries.coeff (exp4 (n - j) 0 0 (n - j)) S else 0 := by
      have hmon : x ^ j * t ^ j = MvPowerSeries.monomial (exp4 j 0 0 j) (1 : ℚ) := by
        have hx : x ^ j = MvPowerSeries.monomial (Finsupp.single 0 j) (1 : ℚ) := by
          simpa [x] using (MvPowerSeries.X_pow_eq (R := ℚ) (0 : Fin 4) j)
        have ht : t ^ j = MvPowerSeries.monomial (Finsupp.single 3 j) (1 : ℚ) := by
          simpa [t] using (MvPowerSeries.X_pow_eq (R := ℚ) (3 : Fin 4) j)
        rw [hx, ht, MvPowerSeries.monomial_mul_monomial]
        refine congr_arg₂ (fun d c => MvPowerSeries.monomial d c) ?_ (one_mul 1)
        ext i; fin_cases i <;> simp
      rw [hmon, MvPowerSeries.coeff_mul]
      by_cases hjn : j ≤ n
      · simp only [hjn, ↓reduceIte]
        rw [Finset.sum_eq_single (exp4 j 0 0 j, exp4 (n - j) 0 0 (n - j))]
        · simp
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [MvPowerSeries.coeff_monomial]
          by_cases hp1 : p.1 = exp4 j 0 0 j
          · exfalso; apply hne
            have hp2 : p.2 = exp4 (n - j) 0 0 (n - j) := by
              ext i
              have hi := congr_arg (fun s : Fin 4 →₀ ℕ => s i) hp
              rw [hp1] at hi
              fin_cases i <;> simp at hi ⊢ <;> omega
            exact Prod.ext hp1 hp2
          · simp [hp1]
        · intro hnot; exfalso; apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext i; fin_cases i <;> simp <;> omega
      · simp only [hjn, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [MvPowerSeries.coeff_monomial]
        by_cases hp1 : p.1 = exp4 j 0 0 j
        · rw [hp1] at hp
          have h0 := congr_arg (fun s : Fin 4 →₀ ℕ => s 0) hp
          simp at h0; omega
        · simp [hp1]
    rw [hxt]
    by_cases hjn : j ≤ n
    · simp only [hjn, ↓reduceIte, S, coeff_mv4Mk, exp4_0, exp4_1, exp4_2, exp4_3, and_self]
      rw [show r + (n - j) + (n - j) = r + 2 * (n - j) by omega,
        show n - j + (n - j) = 2 * (n - j) by omega]
      ring
    · simp [hjn]
  rw [Finset.sum_congr rfl hterm]
  have hmatch : ∑ j ∈ Finset.range (r + 1),
      (if j ≤ n then
        (r.choose j : ℚ) * (-4 : ℚ) ^ j * ((r + 2 * (n - j)).choose r : ℚ) *
          ((2 * (n - j)).choose (n - j) : ℚ)
      else 0) =
      ∑ j ∈ Finset.range (n + 1),
        (r.choose j : ℚ) * (-4 : ℚ) ^ j * ((r + 2 * (n - j)).choose r : ℚ) *
          ((2 * (n - j)).choose (n - j) : ℚ) := by
    by_cases hrn : r ≤ n
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        simp [show j ≤ n by omega]
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]; simp
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ r + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        simp [show j ≤ n by omega]
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        simp [show ¬ j ≤ n by omega]
  exact hmatch

private lemma mv4_coeff_yz_term (n r : ℕ) (hr : r ≤ 2 * n) :
    MvPowerSeries.coeff (exp4 0 n n 0)
      ((MvPowerSeries.X (1 : Fin 4) +
        MvPowerSeries.X (2 : Fin 4) * (1 + 2 * MvPowerSeries.X (2 : Fin 4) : MvPowerSeries (Fin 4) ℚ)⁻¹) ^ r *
       (1 + 2 * MvPowerSeries.X (2 : Fin 4))⁻¹) =
    if n ≤ r then
      ((r.choose n * n.choose (r - n) : ℕ) : ℚ) * (-2 : ℚ) ^ (2 * n - r)
    else 0 := by
  set y : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 1
  set z : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 2
  set βi : MvPowerSeries (Fin 4) ℚ := (1 + 2 * z)⁻¹
  rw [add_pow y (z * βi) r, Finset.sum_mul, map_sum]
  have hterm : ∀ m ∈ Finset.range (r + 1),
      MvPowerSeries.coeff (exp4 0 n n 0)
        (y ^ m * (z * βi) ^ (r - m) * (r.choose m : MvPowerSeries (Fin 4) ℚ) * βi) =
      if m = n then
        ((r.choose n * n.choose (r - n) : ℕ) : ℚ) * (-2 : ℚ) ^ (2 * n - r)
      else 0 := by
    intro m hm
    simp only [Finset.mem_range] at hm
    have hre : y ^ m * (z * βi) ^ (r - m) * (r.choose m : MvPowerSeries (Fin 4) ℚ) * βi =
        MvPowerSeries.C (r.choose m : ℚ) * (y ^ m * z ^ (r - m) * βi ^ ((r - m) + 1)) := by
      rw [mul_pow, pow_succ, map_natCast]; ring
    rw [hre, MvPowerSeries.coeff_C_mul, mv4_inv_one_add_2z_pow (r - m)]
    set S : MvPowerSeries (Fin 4) ℚ := mv4Mk (fun e =>
      if e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0 then (((r - m) + e 2).choose (r - m) : ℚ) * (-2 : ℚ) ^ e 2 else 0)
    have hyz : MvPowerSeries.coeff (exp4 0 n n 0) (y ^ m * z ^ (r - m) * S) =
        if m = n ∧ r - m ≤ n then MvPowerSeries.coeff (exp4 0 0 (n - (r - m)) 0) S else 0 := by
      have hmon : y ^ m * z ^ (r - m) = MvPowerSeries.monomial (exp4 0 m (r - m) 0) (1 : ℚ) := by
        have hy : y ^ m = MvPowerSeries.monomial (Finsupp.single 1 m) (1 : ℚ) := by
          simpa [y] using (MvPowerSeries.X_pow_eq (R := ℚ) (1 : Fin 4) m)
        have hz : z ^ (r - m) = MvPowerSeries.monomial (Finsupp.single 2 (r - m)) (1 : ℚ) := by
          simpa [z] using (MvPowerSeries.X_pow_eq (R := ℚ) (2 : Fin 4) (r - m))
        rw [hy, hz, MvPowerSeries.monomial_mul_monomial]
        refine congr_arg₂ (fun d c => MvPowerSeries.monomial d c) ?_ (one_mul 1)
        ext i; fin_cases i <;> simp
      rw [hmon, MvPowerSeries.coeff_mul]
      by_cases hcond : m = n ∧ r - m ≤ n
      · rw [if_pos hcond]
        rcases hcond with ⟨rfl, hrm⟩
        rw [Finset.sum_eq_single (exp4 0 m (r - m) 0, exp4 0 0 (m - (r - m)) 0)]
        · simp
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [MvPowerSeries.coeff_monomial]
          by_cases hp1 : p.1 = exp4 0 m (r - m) 0
          · exfalso; apply hne
            have hp2 : p.2 = exp4 0 0 (m - (r - m)) 0 := by
              ext i
              have hi := congr_arg (fun s : Fin 4 →₀ ℕ => s i) hp
              rw [hp1] at hi
              fin_cases i <;> simp at hi ⊢ <;> omega
            exact Prod.ext hp1 hp2
          · simp [hp1]
        · intro hnot; exfalso; apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext i; fin_cases i <;> simp
          omega
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [MvPowerSeries.coeff_monomial]
        by_cases hp1 : p.1 = exp4 0 m (r - m) 0
        · rw [hp1] at hp
          have h1 := congr_arg (fun s : Fin 4 →₀ ℕ => s 1) hp
          have h2 := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp
          simp at h1 h2
          by_cases hz1 : p.2 1 = 0
          · omega
          · simp [S, coeff_mv4Mk, hz1]
        · simp [hp1]
    rw [hyz]
    by_cases hmn : m = n
    · subst hmn
      have hrn : r - m ≤ m := by omega
      simp only [hrn, and_self, ↓reduceIte, S, coeff_mv4Mk, exp4_0, exp4_1, exp4_2, exp4_3]
      rw [show r - m + (m - (r - m)) = m by omega, show m - (r - m) = 2 * m - r by omega,
        Nat.cast_mul]
      ring
    · simp [hmn]
  rw [Finset.sum_congr rfl hterm]
  by_cases hnr : n ≤ r
  · simp only [hnr, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro h; simp only [Finset.mem_range] at h; omega
  · simp only [hnr, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_range] at hm
    simp [show m ≠ n by omega]

private lemma part2 (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 4 => n) den⁻¹ = (a n : ℚ) := by
  have heqv : (Finsupp.equivFunOnFinite.symm fun _ : Fin 4 => n) = exp4 n n n n := by
    ext i; fin_cases i <;> rfl
  rw [heqv]
  set x : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 0
  set y : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 1
  set z : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 2
  set t : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.X 3
  set α : MvPowerSeries (Fin 4) ℚ := 1 - x - t
  set γ : MvPowerSeries (Fin 4) ℚ := 1 - 4 * x * t
  set β : MvPowerSeries (Fin 4) ℚ := 1 + 2 * z
  set u : MvPowerSeries (Fin 4) ℚ := y + z * β⁻¹
  have hα0 : MvPowerSeries.constantCoeff α ≠ 0 := by simp [α, x, t]
  have hβ0 : MvPowerSeries.constantCoeff β ≠ 0 := by simp [β, z]
  have hden0 : MvPowerSeries.constantCoeff den ≠ 0 := by
    unfold den; simp
  have hfac : den = α * β * (1 - γ * α⁻¹ * u) := by
    have hα : α * α⁻¹ = 1 := MvPowerSeries.mul_inv_cancel α hα0
    have hβ : β * β⁻¹ = 1 := MvPowerSeries.mul_inv_cancel β hβ0
    have hrhs : α * β * (1 - γ * α⁻¹ * u) = α * β - γ * β * y - γ * z := by
      simp only [u]
      calc α * β * (1 - γ * α⁻¹ * (y + z * β⁻¹))
          = α * β - (α * α⁻¹) * γ * β * y - (α * α⁻¹) * (β * β⁻¹) * γ * z := by ring
        _ = α * β - γ * β * y - γ * z := by rw [hα, hβ]; ring
    rw [hrhs]
    unfold den
    simp only [α, γ, β, x, y, z, t]
    ring
  set S : MvPowerSeries (Fin 4) ℚ :=
    ∑ r ∈ Finset.range (2 * n + 1), (γ ^ r * α⁻¹ ^ (r + 1)) * (u ^ r * β⁻¹)
  have hdiff : den⁻¹ - S = (γ * α⁻¹ * u) ^ (2 * n + 1) * den⁻¹ := by
    have hgeom : (1 - γ * α⁻¹ * u) * (∑ r ∈ Finset.range (2 * n + 1), (γ * α⁻¹ * u) ^ r) =
        1 - (γ * α⁻¹ * u) ^ (2 * n + 1) := by
      have hg := geom_sum_mul (γ * α⁻¹ * u) (2 * n + 1)
      calc (1 - γ * α⁻¹ * u) * (∑ r ∈ Finset.range (2 * n + 1), (γ * α⁻¹ * u) ^ r)
          = -((∑ r ∈ Finset.range (2 * n + 1), (γ * α⁻¹ * u) ^ r) * (γ * α⁻¹ * u - 1)) := by ring
        _ = -((γ * α⁻¹ * u) ^ (2 * n + 1) - 1) := by rw [hg]
        _ = 1 - (γ * α⁻¹ * u) ^ (2 * n + 1) := by ring
    have hS : S = α⁻¹ * β⁻¹ * ∑ r ∈ Finset.range (2 * n + 1), (γ * α⁻¹ * u) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, mul_pow, pow_succ]; ring
    have hdenS : den * S = 1 - (γ * α⁻¹ * u) ^ (2 * n + 1) := by
      rw [hfac, hS]
      calc α * β * (1 - γ * α⁻¹ * u) * (α⁻¹ * β⁻¹ * ∑ r ∈ Finset.range (2 * n + 1), (γ * α⁻¹ * u) ^ r)
          = (α * α⁻¹) * (β * β⁻¹) *
            ((1 - γ * α⁻¹ * u) * ∑ r ∈ Finset.range (2 * n + 1), (γ * α⁻¹ * u) ^ r) := by ring
        _ = 1 - (γ * α⁻¹ * u) ^ (2 * n + 1) := by
            rw [MvPowerSeries.mul_inv_cancel α hα0, MvPowerSeries.mul_inv_cancel β hβ0, hgeom]; ring
    calc den⁻¹ - S = den⁻¹ * (1 - den * S) := by
          rw [mul_sub, mul_one, ← mul_assoc, MvPowerSeries.inv_mul_cancel den hden0, one_mul]
      _ = den⁻¹ * (1 - (1 - (γ * α⁻¹ * u) ^ (2 * n + 1))) := by rw [hdenS]
      _ = (γ * α⁻¹ * u) ^ (2 * n + 1) * den⁻¹ := by ring
  have hu_van : ∀ e : Fin 4 →₀ ℕ, e 1 + e 2 < 1 → MvPowerSeries.coeff e u = 0 := by
    intro e he
    have h1 : e 1 = 0 := by omega
    have h2 : e 2 = 0 := by omega
    simp only [u, map_add]
    have hy0 : MvPowerSeries.coeff e y = 0 := by
      rw [MvPowerSeries.coeff_X]
      have hne : e ≠ Finsupp.single 1 1 := fun hz => by rw [hz] at h1; simp at h1
      simp [hne]
    have hz0 : MvPowerSeries.coeff e (z * β⁻¹) = 0 := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [MvPowerSeries.coeff_X]
      by_cases hp1 : p.1 = Finsupp.single 2 1
      · rw [hp1] at hp
        have := congr_arg (fun s : Fin 4 →₀ ℕ => s 2) hp
        simp at this; omega
      · simp [hp1]
    rw [hy0, hz0, add_zero]
  have hdiff0 : MvPowerSeries.coeff (exp4 n n n n) (den⁻¹ - S) = 0 := by
    rw [hdiff, mul_pow]
    have hre : (γ * α⁻¹) ^ (2 * n + 1) * u ^ (2 * n + 1) * den⁻¹ =
        u ^ (2 * n + 1) * ((γ * α⁻¹) ^ (2 * n + 1) * den⁻¹) := by ring
    rw [hre]
    exact mv4_vanish_mul_right (mv4_vanish_pow hu_van (2 * n + 1)) (exp4 n n n n) (by simp; omega)
  have hden_eq_S : MvPowerSeries.coeff (exp4 n n n n) den⁻¹ = MvPowerSeries.coeff (exp4 n n n n) S :=
    sub_eq_zero.mp (by rwa [← map_sub])
  rw [hden_eq_S]
  have hγ_xt : ∀ e : Fin 4 →₀ ℕ, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e γ = 0 := by
    intro e he
    simp only [γ, map_sub, MvPowerSeries.coeff_one]
    have he0 : e ≠ 0 := fun hz => by subst hz; simp at he
    have hxt0 : MvPowerSeries.coeff e (4 * x * t) = 0 := by
      have hmon : (4 : MvPowerSeries (Fin 4) ℚ) * x * t = MvPowerSeries.monomial (exp4 1 0 0 1) 4 := by
        have hx : x = MvPowerSeries.monomial (Finsupp.single 0 1) (1 : ℚ) := by
          simpa [x] using (MvPowerSeries.X_pow_eq (R := ℚ) (0 : Fin 4) 1)
        have ht : t = MvPowerSeries.monomial (Finsupp.single 3 1) (1 : ℚ) := by
          simpa [t] using (MvPowerSeries.X_pow_eq (R := ℚ) (3 : Fin 4) 1)
        have h4 : (4 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.monomial 0 (4 : ℚ) := by
          ext d
          rw [show (4 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C 4 from (map_ofNat MvPowerSeries.C 4).symm]
          rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_monomial]
        rw [h4, hx, ht, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial]
        refine congr_arg₂ (fun d c => MvPowerSeries.monomial d c) ?_ (by ring)
        ext i; fin_cases i <;> simp
      rw [hmon, MvPowerSeries.coeff_monomial]
      have hne : e ≠ exp4 1 0 0 1 := by
        intro h
        rw [h] at he; simp at he
      simp [hne]
    rw [if_neg he0, hxt0, sub_zero]
  have hαi_xt : ∀ e : Fin 4 →₀ ℕ, e 1 ≠ 0 ∨ e 2 ≠ 0 → MvPowerSeries.coeff e α⁻¹ = 0 := by
    intro e he
    rw [show α⁻¹ = (1 - MvPowerSeries.X (0 : Fin 4) - MvPowerSeries.X (3 : Fin 4))⁻¹ from rfl,
      mv4_inv_one_sub_xt, coeff_mv4Mk]
    have : ¬ (e 1 = 0 ∧ e 2 = 0) := by omega
    simp [this]
  have hβi_yz : ∀ e : Fin 4 →₀ ℕ, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e β⁻¹ = 0 := by
    intro e he
    rw [show β⁻¹ = (1 + 2 * MvPowerSeries.X (2 : Fin 4))⁻¹ from rfl,
      mv4_inv_one_add_2z, coeff_mv4Mk]
    have : ¬ (e 0 = 0 ∧ e 1 = 0 ∧ e 3 = 0) := by omega
    simp [this]
  have hu_yz : ∀ e : Fin 4 →₀ ℕ, e 0 ≠ 0 ∨ e 3 ≠ 0 → MvPowerSeries.coeff e u = 0 := by
    intro e he
    simp only [u, map_add]
    have hy0 : MvPowerSeries.coeff e y = 0 := by
      rw [MvPowerSeries.coeff_X]
      have hne : e ≠ Finsupp.single 1 1 := fun hz => by rw [hz] at he; simp at he
      simp [hne]
    have hz0 : MvPowerSeries.coeff e (z * β⁻¹) = 0 := by
      refine mv4_only_yz_mul ?_ hβi_yz e he
      intro d hd
      rw [MvPowerSeries.coeff_X]
      have hne : d ≠ Finsupp.single 2 1 := fun hz => by rw [hz] at hd; simp at hd
      simp [hne]
    rw [hy0, hz0, add_zero]
  simp only [S, map_sum]
  have hsep : ∀ r ∈ Finset.range (2 * n + 1),
      MvPowerSeries.coeff (exp4 n n n n) ((γ ^ r * α⁻¹ ^ (r + 1)) * (u ^ r * β⁻¹)) =
      (∑ j ∈ Finset.range (n + 1),
        ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * (r.choose (2 * j) : ℚ)) *
      (if n ≤ r then ((r.choose n * n.choose (r - n) : ℕ) : ℚ) * (-2 : ℚ) ^ (2 * n - r) else 0) := by
    intro r hr
    simp only [Finset.mem_range] at hr
    rw [mv4_coeff_mul_sep _ _
      (mv4_only_xt_mul (mv4_only_xt_pow hγ_xt r) (mv4_only_xt_pow hαi_xt (r + 1)))
      (mv4_only_yz_mul (mv4_only_yz_pow hu_yz r) hβi_yz)]
    rw [mv4_coeff_xt_term n r, mv4_coeff_yz_term n r (by omega)]
  rw [Finset.sum_congr rfl hsep]
  have hreidx : ∑ r ∈ Finset.range (2 * n + 1),
      (∑ j ∈ Finset.range (n + 1),
        ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * (r.choose (2 * j) : ℚ)) *
      (if n ≤ r then ((r.choose n * n.choose (r - n) : ℕ) : ℚ) * (-2 : ℚ) ^ (2 * n - r) else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1),
          ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * ((n + k).choose (2 * j) : ℚ)) *
        (((n + k).choose n * n.choose k : ℕ) : ℚ) * (-2 : ℚ) ^ (n - k) := by
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => n + k) ?_ ?_ ?_ ?_
    · intro k hk _; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k1 _ _ k2 _ _ heq; omega
    · intro r hr hne
      simp only [Finset.mem_range] at hr
      have hnr : n ≤ r := by by_contra h; simp [h] at hne
      refine ⟨r - n, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      have h1 : n + (r - n) = r := by omega
      have h2 : n - (r - n) = 2 * n - r := by omega
      simp only [hnr, ↓reduceIte] at hne
      rw [h1, h2, mul_assoc]; exact hne
    · intro k hk _
      simp only [Finset.mem_range] at hk
      have hnr : n ≤ n + k := by omega
      simp only [hnr, ↓reduceIte, Nat.add_sub_cancel_left, show 2 * n - (n + k) = n - k by omega]
      ring
  rw [hreidx]
  have hswap : ∑ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (n + 1),
        ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * ((n + k).choose (2 * j) : ℚ)) *
      (((n + k).choose n * n.choose k : ℕ) : ℚ) * (-2 : ℚ) ^ (n - k) =
      ∑ j ∈ Finset.range (n + 1),
        ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.choose k * (n + k).choose k : ℕ) : ℚ) * (-2 : ℚ) ^ (n - k) * ((n + k).choose (2 * j) : ℚ)) := by
    have h1 : ∀ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1),
          ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) * ((n + k).choose (2 * j) : ℚ)) *
        (((n + k).choose n * n.choose k : ℕ) : ℚ) * (-2 : ℚ) ^ (n - k) =
        ∑ j ∈ Finset.range (n + 1),
          ((2 * j).choose j * (2 * (n - j)).choose (n - j) : ℚ) *
            (((n.choose k * (n + k).choose k : ℕ) : ℚ) * (-2 : ℚ) ^ (n - k) * ((n + k).choose (2 * j) : ℚ)) := by
      intro k _
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsym : (n + k).choose n = (n + k).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ n + k), Nat.add_sub_cancel]
      rw [hsym]; push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  rw [show (a n : ℚ) = (dSeq n : ℚ) by exact_mod_cast (dSeq_eq_a n).symm]
  unfold dSeq
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hleg := (legendre_L1_eq_L2 n).trans (legendre_L2_eq_L4 n)
  have hmul := congr_arg (fun p : Polynomial ℤ => ((1 + Polynomial.X : Polynomial ℤ) ^ n * p).coeff (2 * j)) hleg
  have hL : ((1 + Polynomial.X : Polynomial ℤ) ^ n *
      ∑ b ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
          Polynomial.X ^ (n - 2 * b)).coeff (2 * j) =
      ∑ b ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ) *
          if n ≤ 2 * j + 2 * b then (n.choose (2 * j + 2 * b - n) : ℤ) else 0 := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_range] at hb
    have hre : (1 + Polynomial.X : Polynomial ℤ) ^ n *
        (Polynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
          Polynomial.X ^ (n - 2 * b)) =
        Polynomial.C ((-1 : ℤ) ^ b * (n.choose b * (2 * n - 2 * b).choose n : ℤ)) *
          (Polynomial.X ^ (n - 2 * b) * (1 + Polynomial.X : Polynomial ℤ) ^ n) := by ring
    rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hcond : n - 2 * b ≤ 2 * j
    · have hcond' : n ≤ 2 * j + 2 * b := by omega
      simp only [hcond, hcond', ↓reduceIte]
      rw [one_add_X_pow_coeff, show 2 * j - (n - 2 * b) = 2 * j + 2 * b - n by omega]
    · have hcond' : ¬ n ≤ 2 * j + 2 * b := by omega
      simp [hcond, hcond']
  have hR : ((1 + Polynomial.X : Polynomial ℤ) ^ n *
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k * (n + k).choose k : ℤ) * (-2 : ℤ) ^ (n - k)) *
          (Polynomial.X + 1) ^ k).coeff (2 * j) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k * (n + k).choose k : ℤ) * (-2 : ℤ) ^ (n - k) * ((n + k).choose (2 * j) : ℤ) := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hre : (1 + Polynomial.X : Polynomial ℤ) ^ n *
        (Polynomial.C ((n.choose k * (n + k).choose k : ℤ) * (-2 : ℤ) ^ (n - k)) *
          (Polynomial.X + 1) ^ k) =
        Polynomial.C ((n.choose k * (n + k).choose k : ℤ) * (-2 : ℤ) ^ (n - k)) *
          (1 + Polynomial.X : Polynomial ℤ) ^ (n + k) := by
      rw [pow_add, add_comm Polynomial.X 1]; ring
    rw [hre, Polynomial.coeff_C_mul, one_add_X_pow_coeff]
  rw [hL, hR] at hmul
  have hcast := congr_arg (Int.cast : ℤ → ℚ) hmul.symm
  push_cast at hcast
  refine (Finset.sum_congr rfl fun k _ => rfl).trans ?_
  refine hcast.trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : n ≤ 2 * j + 2 * b <;> simp [h]

/-!
### Section 5: Proof of Part 1 (`∃ G : PowerSeries ℤ, G ^ 2 = PowerSeries.mk fun n => (a n : ℤ)`)
-/

private def cNum (m : ℕ) : ℕ :=
  4 ^ m * ∏ j ∈ Finset.range m, (8 * j + 1) * (8 * j + 3)

private def cNat (m : ℕ) : ℕ :=
  cNum m / m.factorial ^ 2

private lemma sum_div_two_pow_le (k : ℕ) :
    ∀ m : ℕ, ∑ i ∈ Finset.Ico 1 (k + 1), m / 2 ^ i ≤ m := by
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    have hsplit : ∑ i ∈ Finset.Ico 1 (k + 2), m / 2 ^ i =
        m / 2 + ∑ i ∈ Finset.Ico 1 (k + 1), (m / 2) / 2 ^ i := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2)]
      simp only [pow_one]
      congr 1
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_Ico] at hi1 hi2; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i hi; simp only [Finset.mem_Ico] at hi
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show i - 1 + 1 = i by omega]
    rw [hsplit]
    have hrec := ih (m / 2)
    omega

private lemma arith_prog_div_card (a c q m : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    m / q ≤ (Finset.filter (fun j => q ∣ a * j + c) (Finset.range m)).card := by
  have : NeZero q := ⟨by omega⟩
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  obtain ⟨u, hu_eq⟩ := hu
  set r : ℕ := (u⁻¹ * (-(c : ZMod q))).val
  have hr_lt : r < q := ZMod.val_lt _
  have hr_dvd : q ∣ a * r + c := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hr_cast : (r : ZMod q) = (u⁻¹ : (ZMod q)ˣ) * (-(c : ZMod q)) :=
      ZMod.natCast_zmod_val _
    rw [hr_cast, ← hu_eq]
    simp [← mul_assoc]
  set k := m / q
  have hkq : k * q ≤ m := Nat.div_mul_le_self m q
  have hcard : k = (Finset.image (fun t => t * q + r) (Finset.range k)).card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro t1 t2 heq
      dsimp at heq
      have h1 : t1 * q = t2 * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq h1
  rw [hcard]
  refine Finset.card_le_card ?_
  intro j hj
  simp only [Finset.mem_image, Finset.mem_range] at hj
  rcases hj with ⟨t, ht, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · have : (t + 1) * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
    nlinarith
  · rcases hr_dvd with ⟨w, hw⟩
    refine ⟨a * t + w, ?_⟩
    calc a * (t * q + r) + c = a * t * q + (a * r + c) := by ring
      _ = a * t * q + q * w := by rw [hw]
      _ = q * (a * t + w) := by ring

private lemma fact_val_le_arith_prod {p : ℕ} (hp : p.Prime) (a c m : ℕ)
    (hcop : Nat.Coprime a p) (hc : 0 < c) :
    m.factorial.factorization p ≤ (∏ j ∈ Finset.range m, (a * j + c)).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  set b : ℕ := a * m + c + 1
  have hpow_gt : ∀ n : ℕ, n < p ^ (n + 1) := by
    intro n
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
    have h3 : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have ha1 : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    subst ha0
    simp at hcop
    exact hp.ne_one hcop
  have hlogm : Nat.log p m < b := by
    by_cases hm0 : m = 0
    · subst hm0; simp [b]
    · have hma : m ≤ a * m := Nat.le_mul_of_pos_left m (by omega)
      have hlt : m < p ^ b := lt_of_le_of_lt (by omega : m ≤ a * m + c) (hpow_gt (a * m + c))
      exact Nat.log_lt_of_lt_pow hm0 hlt
  have hL : m.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlogm]
  have hprod_ne : ∀ j ∈ Finset.range m, a * j + c ≠ 0 := fun j _ => by omega
  have hR_prod : (∏ j ∈ Finset.range m, (a * j + c)).factorization p =
      ∑ j ∈ Finset.range m, (a * j + c).factorization p := by
    rw [Nat.factorization_prod hprod_ne, Finsupp.finsetSum_apply]
  have hterm : ∀ j ∈ Finset.range m,
      (a * j + c).factorization p =
        ∑ i ∈ Finset.Ico 1 b, if p ^ i ∣ a * j + c then 1 else 0 := by
    intro j hj
    simp only [Finset.mem_range] at hj
    set N := a * j + c
    have hN_ne : N ≠ 0 := by omega
    have hN_lt : N < p ^ b := by
      have : N ≤ a * m + c := by
        have := Nat.mul_le_mul_left a (show j ≤ m by omega)
        omega
      exact lt_of_le_of_lt this (hpow_gt (a * m + c))
    have hval_lt : N.factorization p < b := by
      have hdvd : p ^ (N.factorization p) ∣ N := Nat.ordProj_dvd N p
      have hle : p ^ (N.factorization p) ≤ N := Nat.le_of_dvd (by omega) hdvd
      have hlt : p ^ (N.factorization p) < p ^ b := lt_of_le_of_lt hle hN_lt
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    rw [← Finset.card_filter]
    have hfilt : Finset.filter (fun i => p ^ i ∣ N) (Finset.Ico 1 b) =
        Finset.Ico 1 (N.factorization p + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      rw [hp.pow_dvd_iff_le_factorization hN_ne]
      omega
    rw [hfilt, Nat.card_Ico]
    omega
  rw [hL, hR_prod, Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.card_filter]
  exact arith_prog_div_card a c (p ^ i) m (pow_pos hp.pos i) (hcop.pow_right i)

private lemma cNat_dvd (m : ℕ) : m.factorial ^ 2 ∣ cNum m := by
  have h1 : m.factorial ^ 2 ≠ 0 := by positivity
  have h2 : cNum m ≠ 0 := by
    unfold cNum
    have hprod : 0 < ∏ j ∈ Finset.range m, (8 * j + 1) * (8 * j + 3) :=
      Finset.prod_pos fun j _ => by positivity
    positivity
  rw [← Nat.factorization_le_iff_dvd h1 h2]
  intro p
  by_cases hp : p.Prime
  · have hL : (m.factorial ^ 2).factorization p = 2 * m.factorial.factorization p := by
      simp [Nat.factorization_pow]
    rw [hL]
    have hsplit : cNum m = 4 ^ m * ((∏ j ∈ Finset.range m, (8 * j + 1)) *
        (∏ j ∈ Finset.range m, (8 * j + 3))) := by
      unfold cNum
      rw [Finset.prod_mul_distrib]
    have hp1 : ∏ j ∈ Finset.range m, (8 * j + 1) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun j _ => by positivity)
    have hp3 : ∏ j ∈ Finset.range m, (8 * j + 3) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun j _ => by positivity)
    have hR : (cNum m).factorization p =
        (4 ^ m).factorization p + (∏ j ∈ Finset.range m, (8 * j + 1)).factorization p +
        (∏ j ∈ Finset.range m, (8 * j + 3)).factorization p := by
      rw [hsplit, Nat.factorization_mul (by positivity) (mul_ne_zero hp1 hp3),
        Nat.factorization_mul hp1 hp3, Finsupp.add_apply, Finsupp.add_apply, add_assoc]
    rw [hR]
    by_cases hp2 : p = 2
    · subst hp2
      have h4m : (4 ^ m).factorization 2 = 2 * m := by
        have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
        rw [h4, Nat.Prime.factorization_pow Nat.prime_two]
        simp
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hlog : Nat.log 2 m < m + 1 := by
        by_cases hm0 : m = 0
        · subst hm0; simp
        · exact Nat.log_lt_of_lt_pow hm0
            (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega)))
      have hval2 : m.factorial.factorization 2 ≤ m := by
        rw [Nat.factorization_def _ Nat.prime_two, padicValNat_factorial hlog]
        exact sum_div_two_pow_le m m
      omega
    · have hcop2 : Nat.Coprime 2 p := by
        rw [Nat.coprime_comm]
        exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      have hcop8 : Nat.Coprime 8 p := by
        simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using hcop2.pow_left 3
      have ha1 := fact_val_le_arith_prod hp 8 1 m hcop8 (by omega)
      have ha3 := fact_val_le_arith_prod hp 8 3 m hcop8 (by omega)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma cNat_rec (m : ℕ) :
    (m + 1) ^ 2 * cNat (m + 1) = 4 * (8 * m + 1) * (8 * m + 3) * cNat m := by
  have h1 : cNat m * m.factorial ^ 2 = cNum m := Nat.div_mul_cancel (cNat_dvd m)
  have h2 : cNat (m + 1) * (m + 1).factorial ^ 2 = cNum (m + 1) := Nat.div_mul_cancel (cNat_dvd (m + 1))
  have hnum : cNum (m + 1) = 4 * (8 * m + 1) * (8 * m + 3) * cNum m := by
    unfold cNum
    rw [pow_succ, Finset.prod_range_succ]
    ring
  have hmul : m.factorial ^ 2 * ((m + 1) ^ 2 * cNat (m + 1)) =
      m.factorial ^ 2 * (4 * (8 * m + 1) * (8 * m + 3) * cNat m) := by
    calc m.factorial ^ 2 * ((m + 1) ^ 2 * cNat (m + 1))
        = cNat (m + 1) * ((m + 1) * m.factorial) ^ 2 := by ring
      _ = cNat (m + 1) * (m + 1).factorial ^ 2 := by rw [Nat.factorial_succ]
      _ = cNum (m + 1) := h2
      _ = 4 * (8 * m + 1) * (8 * m + 3) * cNum m := hnum
      _ = 4 * (8 * m + 1) * (8 * m + 3) * (cNat m * m.factorial ^ 2) := by rw [← h1]
      _ = m.factorial ^ 2 * (4 * (8 * m + 1) * (8 * m + 3) * cNat m) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma cNat_zero : cNat 0 = 1 := by
  unfold cNat cNum; norm_num

private noncomputable def psTheta (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * PowerSeries.derivative ℚ f

private lemma psTheta_add (f g : PowerSeries ℚ) :
    psTheta (f + g) = psTheta f + psTheta g := by
  simp only [psTheta, map_add, mul_add]

private lemma psTheta_sub (f g : PowerSeries ℚ) :
    psTheta (f - g) = psTheta f - psTheta g := by
  simp only [psTheta, map_sub, mul_sub]

private lemma psTheta_mul (f g : PowerSeries ℚ) :
    psTheta (f * g) = psTheta f * g + f * psTheta g := by
  simp only [psTheta, Derivation.leibniz, smul_eq_mul]
  ring

private lemma psTheta_pow (f : PowerSeries ℚ) (n : ℕ) :
    psTheta (f ^ n) = (n : PowerSeries ℚ) * f ^ (n - 1) * psTheta f := by
  simp only [psTheta, PowerSeries.derivative_pow]
  ring

private lemma psTheta_X : psTheta PowerSeries.X = PowerSeries.X := by
  simp [psTheta, PowerSeries.derivative_X]

private lemma psTheta_C (r : ℚ) : psTheta (PowerSeries.C r) = 0 := by
  simp [psTheta, PowerSeries.derivative_C]

private lemma psTheta_one : psTheta 1 = 0 := by
  have h1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := (map_one _).symm
  rw [h1, psTheta_C]

private lemma psTheta_ofNat (n : ℕ) [n.AtLeastTwo] :
    psTheta (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
  have h : (OfNat.ofNat n : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat n : ℚ) :=
    (map_ofNat PowerSeries.C n).symm
  rw [h, psTheta_C]

private lemma psTheta_neg (f : PowerSeries ℚ) : psTheta (-f) = -psTheta f := by
  simp only [psTheta, map_neg, mul_neg]

private lemma psTheta_subst {f g : PowerSeries ℚ} (hg : PowerSeries.HasSubst g) :
    psTheta (PowerSeries.subst g f) =
      PowerSeries.subst g (PowerSeries.derivative ℚ f) * psTheta g := by
  simp only [psTheta, PowerSeries.derivative_subst hg]
  ring

private lemma coeff_psTheta (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (psTheta f) = (n : ℚ) * PowerSeries.coeff n f := by
  cases n with
  | zero =>
    simp [psTheta]
  | succ n =>
    simp only [psTheta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

private lemma coeff_X_sq_mul_eq (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff n f :=
  PowerSeries.coeff_X_pow_mul f 2 n

private lemma Hq_ode :
    let Hq : PowerSeries ℚ := PowerSeries.mk fun m => (cNat m : ℚ)
    let Hq1 : PowerSeries ℚ := PowerSeries.derivative ℚ Hq
    let Hq2 : PowerSeries ℚ := PowerSeries.derivative ℚ Hq1
    PowerSeries.X * (1 - 256 * PowerSeries.X) * Hq2 +
      (1 - 384 * PowerSeries.X) * Hq1 - 12 * Hq = 0 := by
  intro Hq Hq1 Hq2
  have hexp : PowerSeries.X * (1 - 256 * PowerSeries.X) * Hq2 +
      (1 - 384 * PowerSeries.X) * Hq1 - 12 * Hq =
      (PowerSeries.X * Hq2 - PowerSeries.C 256 * (PowerSeries.X ^ 2 * Hq2)) +
      (Hq1 - PowerSeries.C 384 * (PowerSeries.X * Hq1)) - PowerSeries.C 12 * Hq := by
    simp only [map_ofNat]; ring
  rw [hexp]
  ext m
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, map_zero]
  have hc1 : ∀ k, PowerSeries.coeff k Hq1 = ((k : ℚ) + 1) * (cNat (k + 1) : ℚ) := by
    intro k
    simp only [Hq1, Hq, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    ring
  have hc2 : ∀ k, PowerSeries.coeff k Hq2 =
      ((k : ℚ) + 1) * ((k : ℚ) + 2) * (cNat (k + 2) : ℚ) := by
    intro k
    simp only [Hq2, PowerSeries.coeff_derivative, hc1]
    push_cast; ring
  have hrec : ∀ k : ℕ, (((k : ℚ) + 1) ^ 2) * (cNat (k + 1) : ℚ) =
      4 * (8 * (k : ℚ) + 1) * (8 * (k : ℚ) + 3) * (cNat k : ℚ) := by
    intro k
    have h := cNat_rec k
    have hQ : (((k + 1) ^ 2 * cNat (k + 1) : ℕ) : ℚ) =
        ((4 * (8 * k + 1) * (8 * k + 3) * cNat k : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hQ
    exact hQ
  cases m with
  | zero =>
    have hx2 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * Hq2) = 0 :=
      ps_coeff_X_pow_mul_lt 2 0 Hq2 (by omega)
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, hx2, hc1 0]
    simp only [Hq, PowerSeries.coeff_mk]
    have hr := hrec 0
    push_cast at hr ⊢
    linarith
  | succ m =>
    cases m with
    | zero =>
      have hx2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * Hq2) = 0 :=
        ps_coeff_X_pow_mul_lt 2 1 Hq2 (by omega)
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hx2, hc2 0, hc1 1, hc1 0]
      simp only [Hq, PowerSeries.coeff_mk]
      have hr := hrec 1
      push_cast at hr ⊢
      linarith
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_X_sq_mul_eq,
        hc2 (m + 1), hc2 m, hc1 (m + 2), hc1 (m + 1)]
      simp only [Hq, PowerSeries.coeff_mk]
      have hr := hrec (m + 2)
      push_cast at hr ⊢
      linarith

private lemma Gq_sq_rec :
    let uq : PowerSeries ℚ := PowerSeries.mk fun n => (4 : ℚ) ^ n
    let wq : PowerSeries ℚ := PowerSeries.X ^ 2 * uq ^ 4
    let Bq : PowerSeries ℚ := PowerSeries.mk fun n => ((2 * n).choose n : ℚ)
    let Hq : PowerSeries ℚ := PowerSeries.mk fun m => (cNat m : ℚ)
    let Gq : PowerSeries ℚ := Bq * PowerSeries.subst wq Hq
    let Yq : PowerSeries ℚ := Gq ^ 2
    ∀ n : ℕ,
      ((n : ℚ) + 2) ^ 3 * PowerSeries.coeff (n + 2) Yq -
      4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) * PowerSeries.coeff (n + 1) Yq +
      16 * ((n : ℚ) + 1) ^ 3 * PowerSeries.coeff n Yq = 0 := by
  intro uq wq Bq Hq Gq Yq
  set x : PowerSeries ℚ := PowerSeries.X
  have hu : (1 - 4 * x) * uq = 1 := by
    ext k
    cases k with
    | zero => simp [uq, x]
    | succ k =>
      have hre : (1 - 4 * x) * uq = uq - PowerSeries.C 4 * (x * uq) := by
        simp only [map_ofNat]; ring
      rw [hre, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [uq, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ']; ring
  have hBsq : (1 - 4 * x) * Bq ^ 2 = 1 := by
    have h := ps_central_sq (1 : ℚ)
    simpa [Bq, x, map_ofNat] using h
  have hθu : psTheta uq = 4 * x * uq ^ 2 := by
    have h := congr_arg psTheta hu
    rw [psTheta_mul, psTheta_one, psTheta_sub, psTheta_one, psTheta_mul, psTheta_ofNat,
      psTheta_X] at h
    have h1 : (1 - 4 * x) * psTheta uq = 4 * x * uq := by
      calc (1 - 4 * x) * psTheta uq
          = ((0 - (0 * x + 4 * x)) * uq + (1 - 4 * x) * psTheta uq) + 4 * x * uq := by ring
        _ = 0 + 4 * x * uq := by rw [h]
        _ = 4 * x * uq := zero_add _
    calc psTheta uq = ((1 - 4 * x) * uq) * psTheta uq := by rw [hu, one_mul]
      _ = uq * ((1 - 4 * x) * psTheta uq) := by ring
      _ = uq * (4 * x * uq) := by rw [h1]
      _ = 4 * x * uq ^ 2 := by ring
  have hθw : psTheta wq = 2 * (1 + 4 * x) * uq * wq := by
    have h : psTheta wq = psTheta (x ^ 2) * uq ^ 4 + x ^ 2 * psTheta (uq ^ 4) :=
      psTheta_mul (x ^ 2) (uq ^ 4)
    rw [psTheta_pow, psTheta_X, psTheta_pow, hθu] at h
    simp only [Nat.cast_ofNat] at h
    have hsub : (1 + 4 * x) * uq = 1 + 8 * x * uq := by
      calc (1 + 4 * x) * uq = (1 - 4 * x) * uq + 8 * x * uq := by ring
        _ = 1 + 8 * x * uq := by rw [hu]
    calc psTheta wq = 2 * x ^ 1 * x * uq ^ 4 + x ^ 2 * (4 * uq ^ 3 * (4 * x * uq ^ 2)) := h
      _ = 2 * (1 + 8 * x * uq) * (x ^ 2 * uq ^ 4) := by ring
      _ = 2 * ((1 + 4 * x) * uq) * wq := by rw [← hsub]
      _ = 2 * (1 + 4 * x) * uq * wq := by ring
  have hθB : psTheta Bq = 2 * x * uq * Bq := by
    have h := congr_arg psTheta hBsq
    rw [psTheta_mul, psTheta_one, psTheta_sub, psTheta_one, psTheta_mul, psTheta_ofNat,
      psTheta_X, psTheta_pow] at h
    simp only [Nat.cast_ofNat] at h
    have h1 : (2 * Bq) * ((1 - 4 * x) * psTheta Bq - 2 * x * Bq) = 0 := by
      calc (2 * Bq) * ((1 - 4 * x) * psTheta Bq - 2 * x * Bq)
          = (0 - (0 * x + 4 * x)) * Bq ^ 2 + (1 - 4 * x) * (2 * Bq ^ 1 * psTheta Bq) := by ring
        _ = 0 := h
    have hBunit : IsUnit (2 * Bq) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul]
      have hc0 : PowerSeries.constantCoeff Bq = 1 := by simp [Bq]
      have hc2 : PowerSeries.constantCoeff (2 : PowerSeries ℚ) = 2 := map_ofNat _ 2
      rw [hc0, hc2, mul_one]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have h2 : (1 - 4 * x) * psTheta Bq = 2 * x * Bq :=
      sub_eq_zero.mp (hBunit.mul_right_eq_zero.mp h1)
    calc psTheta Bq = ((1 - 4 * x) * uq) * psTheta Bq := by rw [hu, one_mul]
      _ = uq * ((1 - 4 * x) * psTheta Bq) := by ring
      _ = uq * (2 * x * Bq) := by rw [h2]
      _ = 2 * x * uq * Bq := by ring
  have hw0 : PowerSeries.constantCoeff wq = 0 := by
    simp [wq]
  have hsub : PowerSeries.HasSubst wq := PowerSeries.HasSubst.of_constantCoeff_zero hw0
  set Hq1 : PowerSeries ℚ := PowerSeries.derivative ℚ Hq
  set Hq2 : PowerSeries ℚ := PowerSeries.derivative ℚ Hq1
  set S0 : PowerSeries ℚ := PowerSeries.subst wq Hq
  set S1 : PowerSeries ℚ := PowerSeries.subst wq Hq1
  set S2 : PowerSeries ℚ := PowerSeries.subst wq Hq2
  have hθS0 : psTheta S0 = 2 * (1 + 4 * x) * uq * wq * S1 := by
    rw [psTheta_subst hsub, hθw]; ring
  have hθS1 : psTheta S1 = 2 * (1 + 4 * x) * uq * wq * S2 := by
    rw [psTheta_subst hsub, hθw]; ring
  have hSode : wq * (1 - 256 * wq) * S2 + (1 - 384 * wq) * S1 - 12 * S0 = 0 := by
    have h := congr_arg (PowerSeries.subst wq) Hq_ode
    have h0C : (0 : PowerSeries ℚ) = PowerSeries.C 0 := (map_zero _).symm
    have h1C : (1 : PowerSeries ℚ) = PowerSeries.C 1 := (map_one _).symm
    have h256 : (256 : PowerSeries ℚ) = PowerSeries.C 256 := (map_ofNat PowerSeries.C 256).symm
    have h384 : (384 : PowerSeries ℚ) = PowerSeries.C 384 := (map_ofNat PowerSeries.C 384).symm
    have h12 : (12 : PowerSeries ℚ) = PowerSeries.C 12 := (map_ofNat PowerSeries.C 12).symm
    have hsub0 : PowerSeries.subst wq (0 : PowerSeries ℚ) = 0 := by
      conv_lhs => rw [h0C]
      rw [ps_subst_C, map_zero]
    have hsub1 : PowerSeries.subst wq (1 : PowerSeries ℚ) = 1 := by
      conv_lhs => rw [h1C]
      rw [ps_subst_C, map_one]
    have hsub256 : PowerSeries.subst wq (256 : PowerSeries ℚ) = 256 := by
      conv_lhs => rw [h256]
      rw [ps_subst_C, map_ofNat]
    have hsub384 : PowerSeries.subst wq (384 : PowerSeries ℚ) = 384 := by
      conv_lhs => rw [h384]
      rw [ps_subst_C, map_ofNat]
    have hsub12 : PowerSeries.subst wq (12 : PowerSeries ℚ) = 12 := by
      conv_lhs => rw [h12]
      rw [ps_subst_C, map_ofNat]
    rw [PowerSeries.subst_sub hsub, PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub,
      PowerSeries.subst_mul hsub, PowerSeries.subst_sub hsub, PowerSeries.subst_mul hsub,
      PowerSeries.subst_mul hsub, PowerSeries.subst_sub hsub, PowerSeries.subst_mul hsub,
      PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub, hsub0, hsub1, hsub256, hsub384,
      hsub12] at h
    exact h
  have hθG : psTheta Gq = 2 * x * uq * Bq * S0 + 2 * (1 + 4 * x) * uq * wq * Bq * S1 := by
    have h := psTheta_mul Bq S0
    rw [hθB, hθS0] at h
    calc psTheta Gq = 2 * x * uq * Bq * S0 + Bq * (2 * (1 + 4 * x) * uq * wq * S1) := h
      _ = 2 * x * uq * Bq * S0 + 2 * (1 + 4 * x) * uq * wq * Bq * S1 := by ring
  have hθ2G : psTheta (psTheta Gq) =
      2 * x * uq ^ 2 * (1 + 2 * x) * Bq * S0 +
      (4 + 56 * x + 96 * x ^ 2) * uq ^ 2 * wq * Bq * S1 +
      4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2 * Bq * S2 := by
    rw [hθG, psTheta_add]
    have hθ14 : psTheta (1 + 4 * x) = 4 * x := by
      rw [psTheta_add, psTheta_one, psTheta_mul, psTheta_ofNat, psTheta_X]; ring
    have hT1 : psTheta (2 * x * uq * Bq * S0) =
        2 * x * uq ^ 2 * (1 + 2 * x) * Bq * S0 +
        4 * x * (1 + 4 * x) * uq ^ 2 * wq * Bq * S1 := by
      have h1 : psTheta (2 * x * uq * Bq * S0) =
          (((psTheta (2 : PowerSeries ℚ) * x + 2 * psTheta x) * uq + 2 * x * psTheta uq) * Bq +
            2 * x * uq * psTheta Bq) * S0 +
          2 * x * uq * Bq * psTheta S0 := by
        rw [psTheta_mul, psTheta_mul, psTheta_mul, psTheta_mul]
      rw [psTheta_ofNat, psTheta_X, hθu, hθB, hθS0] at h1
      calc psTheta (2 * x * uq * Bq * S0)
          = (2 * x * uq + 12 * x ^ 2 * uq ^ 2) * Bq * S0 +
            4 * x * (1 + 4 * x) * uq ^ 2 * wq * Bq * S1 := by
            rw [h1]; ring
        _ = (2 * x * ((1 - 4 * x) * uq) * uq + 12 * x ^ 2 * uq ^ 2) * Bq * S0 +
            4 * x * (1 + 4 * x) * uq ^ 2 * wq * Bq * S1 := by rw [hu, mul_one]
        _ = 2 * x * uq ^ 2 * (1 + 2 * x) * Bq * S0 +
            4 * x * (1 + 4 * x) * uq ^ 2 * wq * Bq * S1 := by ring
    have hT2 : psTheta (2 * (1 + 4 * x) * uq * wq * Bq * S1) =
        (4 + 52 * x + 80 * x ^ 2) * uq ^ 2 * wq * Bq * S1 +
        4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2 * Bq * S2 := by
      have h2 : psTheta (2 * (1 + 4 * x) * uq * wq * Bq * S1) =
          ((((psTheta (2 : PowerSeries ℚ) * (1 + 4 * x) + 2 * psTheta (1 + 4 * x)) * uq +
              2 * (1 + 4 * x) * psTheta uq) * wq +
            2 * (1 + 4 * x) * uq * psTheta wq) * Bq +
          2 * (1 + 4 * x) * uq * wq * psTheta Bq) * S1 +
          2 * (1 + 4 * x) * uq * wq * Bq * psTheta S1 := by
        rw [psTheta_mul, psTheta_mul, psTheta_mul, psTheta_mul, psTheta_mul]
      rw [psTheta_ofNat, hθ14, hθu, hθw, hθB, hθS1] at h2
      calc psTheta (2 * (1 + 4 * x) * uq * wq * Bq * S1)
          = (8 * x * uq + 12 * x * (1 + 4 * x) * uq ^ 2 +
              4 * (1 + 4 * x) ^ 2 * uq ^ 2) * wq * Bq * S1 +
            4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2 * Bq * S2 := by
            rw [h2]; ring
        _ = (8 * x * ((1 - 4 * x) * uq) * uq + 12 * x * (1 + 4 * x) * uq ^ 2 +
              4 * (1 + 4 * x) ^ 2 * uq ^ 2) * wq * Bq * S1 +
            4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2 * Bq * S2 := by rw [hu, mul_one]
        _ = (4 + 52 * x + 80 * x ^ 2) * uq ^ 2 * wq * Bq * S1 +
            4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2 * Bq * S2 := by ring
    rw [hT1, hT2]
    ring
  set P : PowerSeries ℚ := 1 - 24 * x + 16 * x ^ 2
  set Q : PowerSeries ℚ := -12 * x + 16 * x ^ 2
  set R : PowerSeries ℚ := -2 * x + 4 * x ^ 2
  have hL2 : P * psTheta (psTheta Gq) + Q * psTheta Gq + R * Gq = 0 := by
    have hcoeff0 : P * (2 * x * uq ^ 2 * (1 + 2 * x)) + Q * (2 * x * uq) + R =
        -48 * x ^ 2 * uq ^ 2 := by
      calc P * (2 * x * uq ^ 2 * (1 + 2 * x)) + Q * (2 * x * uq) + R
          = P * (2 * x * uq ^ 2 * (1 + 2 * x)) + Q * (2 * x * ((1 - 4 * x) * uq) * uq) +
            R * ((1 - 4 * x) * uq) ^ 2 := by rw [hu, mul_one, one_pow, mul_one]
        _ = -48 * x ^ 2 * uq ^ 2 := by simp only [P, Q, R]; ring
    have hcoeff1 : P * ((4 + 56 * x + 96 * x ^ 2) * uq ^ 2 * wq) +
        Q * (2 * (1 + 4 * x) * uq * wq) =
        4 * x ^ 2 * uq ^ 2 * (1 - 384 * wq) := by
      have hw_eq : wq = x ^ 2 * uq ^ 4 := rfl
      calc P * ((4 + 56 * x + 96 * x ^ 2) * uq ^ 2 * wq) +
            Q * (2 * (1 + 4 * x) * uq * wq)
          = P * ((4 + 56 * x + 96 * x ^ 2) * uq ^ 2 * (x ^ 2 * uq ^ 4)) +
            Q * (2 * (1 + 4 * x) * ((1 - 4 * x) * uq) * uq * (x ^ 2 * uq ^ 4)) := by
            rw [hu, mul_one, ← hw_eq]
        _ = 4 * ((1 - 4 * x) ^ 4 - 384 * x ^ 2) * x ^ 2 * uq ^ 6 := by
            simp only [P, Q]; ring
        _ = 4 * x ^ 2 * uq ^ 2 * (((1 - 4 * x) * uq) ^ 4 - 384 * (x ^ 2 * uq ^ 4)) := by ring
        _ = 4 * x ^ 2 * uq ^ 2 * (1 - 384 * wq) := by rw [hu, one_pow, ← hw_eq]
    have hcoeff2 : P * (4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2) =
        4 * x ^ 2 * uq ^ 2 * (wq * (1 - 256 * wq)) := by
      have hw_eq : wq = x ^ 2 * uq ^ 4 := rfl
      calc P * (4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2)
          = 4 * P * (1 + 4 * x) ^ 2 * (x ^ 2 * uq ^ 4) * uq ^ 2 * wq := by
            rw [sq, hw_eq]; ring
        _ = 4 * ((1 - 4 * x) ^ 4 - 256 * x ^ 2) * x ^ 2 * uq ^ 6 * wq := by
            simp only [P]; ring
        _ = 4 * x ^ 2 * uq ^ 2 * (wq * (((1 - 4 * x) * uq) ^ 4 - 256 * (x ^ 2 * uq ^ 4))) := by ring
        _ = 4 * x ^ 2 * uq ^ 2 * (wq * (1 - 256 * wq)) := by rw [hu, one_pow, ← hw_eq]
    calc P * psTheta (psTheta Gq) + Q * psTheta Gq + R * Gq
        = (P * (2 * x * uq ^ 2 * (1 + 2 * x)) + Q * (2 * x * uq) + R) * Bq * S0 +
          (P * ((4 + 56 * x + 96 * x ^ 2) * uq ^ 2 * wq) + Q * (2 * (1 + 4 * x) * uq * wq)) * Bq * S1 +
          (P * (4 * (1 + 4 * x) ^ 2 * uq ^ 2 * wq ^ 2)) * Bq * S2 := by
          rw [hθ2G, hθG]; simp only [Gq]; ring
      _ = (-48 * x ^ 2 * uq ^ 2) * Bq * S0 +
          (4 * x ^ 2 * uq ^ 2 * (1 - 384 * wq)) * Bq * S1 +
          (4 * x ^ 2 * uq ^ 2 * (wq * (1 - 256 * wq))) * Bq * S2 := by
          rw [hcoeff0, hcoeff1, hcoeff2]
      _ = 4 * x ^ 2 * uq ^ 2 * Bq *
          (wq * (1 - 256 * wq) * S2 + (1 - 384 * wq) * S1 - 12 * S0) := by ring
      _ = 4 * x ^ 2 * uq ^ 2 * Bq * 0 := by rw [hSode]
      _ = 0 := mul_zero _
  have hθP : psTheta P = -24 * x + 32 * x ^ 2 := by
    simp only [P]
    rw [psTheta_add, psTheta_sub, psTheta_one, psTheta_mul, psTheta_ofNat, psTheta_X,
      psTheta_mul, psTheta_ofNat, psTheta_pow, psTheta_X]
    simp only [Nat.cast_ofNat]; ring
  have hθQ : psTheta Q = -12 * x + 32 * x ^ 2 := by
    simp only [Q]
    rw [psTheta_add, psTheta_mul, psTheta_neg, psTheta_ofNat, psTheta_X,
      psTheta_mul, psTheta_ofNat, psTheta_pow, psTheta_X]
    simp only [Nat.cast_ofNat]; ring
  have hθR : psTheta R = -2 * x + 8 * x ^ 2 := by
    simp only [R]
    rw [psTheta_add, psTheta_mul, psTheta_neg, psTheta_ofNat, psTheta_X,
      psTheta_mul, psTheta_ofNat, psTheta_pow, psTheta_X]
    simp only [Nat.cast_ofNat]; ring
  have hθL2 : P * psTheta (psTheta (psTheta Gq)) + (psTheta P + Q) * psTheta (psTheta Gq) +
      (psTheta Q + R) * psTheta Gq + psTheta R * Gq = 0 := by
    have h := congr_arg psTheta hL2
    rw [psTheta_add, psTheta_add, psTheta_mul P, psTheta_mul Q, psTheta_mul R] at h
    have h0 : psTheta 0 = 0 := by
      have hz : (0 : PowerSeries ℚ) = PowerSeries.C 0 := (map_zero _).symm
      conv_lhs => rw [hz]
      rw [psTheta_C]
    rw [h0] at h
    calc P * psTheta (psTheta (psTheta Gq)) + (psTheta P + Q) * psTheta (psTheta Gq) +
          (psTheta Q + R) * psTheta Gq + psTheta R * Gq
        = psTheta P * psTheta (psTheta Gq) + P * psTheta (psTheta (psTheta Gq)) +
          (psTheta Q * psTheta Gq + Q * psTheta (psTheta Gq)) +
          (psTheta R * Gq + R * psTheta Gq) := by ring
      _ = 0 := h
  have hθY : psTheta Yq = 2 * Gq * psTheta Gq := by
    simp only [Yq, psTheta_pow, Nat.cast_ofNat]; ring
  have hθ2Y : psTheta (psTheta Yq) = 2 * (psTheta Gq) ^ 2 + 2 * Gq * psTheta (psTheta Gq) := by
    rw [hθY, psTheta_mul, psTheta_mul, psTheta_ofNat]; ring
  have hθ3Y : psTheta (psTheta (psTheta Yq)) =
      6 * psTheta Gq * psTheta (psTheta Gq) + 2 * Gq * psTheta (psTheta (psTheta Gq)) := by
    rw [hθ2Y, psTheta_add, psTheta_mul (2 : PowerSeries ℚ), psTheta_ofNat, psTheta_pow,
      psTheta_mul (2 * Gq), psTheta_mul (2 : PowerSeries ℚ), psTheta_ofNat]
    simp only [Nat.cast_ofNat]; ring
  have hL3 : (1 - 24 * x + 16 * x ^ 2) * psTheta (psTheta (psTheta Yq)) +
      (-36 * x + 48 * x ^ 2) * psTheta (psTheta Yq) +
      (-20 * x + 48 * x ^ 2) * psTheta Yq +
      (-4 * x + 16 * x ^ 2) * Yq = 0 := by
    have hid : (1 - 24 * x + 16 * x ^ 2) * psTheta (psTheta (psTheta Yq)) +
        (-36 * x + 48 * x ^ 2) * psTheta (psTheta Yq) +
        (-20 * x + 48 * x ^ 2) * psTheta Yq +
        (-4 * x + 16 * x ^ 2) * Yq =
        2 * Gq * (P * psTheta (psTheta (psTheta Gq)) + (psTheta P + Q) * psTheta (psTheta Gq) +
          (psTheta Q + R) * psTheta Gq + psTheta R * Gq) +
        6 * psTheta Gq * (P * psTheta (psTheta Gq) + Q * psTheta Gq + R * Gq) := by
      rw [hθ3Y, hθ2Y, hθY, hθP, hθQ, hθR]
      simp only [Yq, P, Q, R]
      ring
    rw [hid, hθL2, hL2]; ring
  intro n
  have hre : (1 - 24 * x + 16 * x ^ 2) * psTheta (psTheta (psTheta Yq)) +
      (-36 * x + 48 * x ^ 2) * psTheta (psTheta Yq) +
      (-20 * x + 48 * x ^ 2) * psTheta Yq +
      (-4 * x + 16 * x ^ 2) * Yq =
      psTheta (psTheta (psTheta Yq)) -
      PowerSeries.C 24 * (x * psTheta (psTheta (psTheta Yq))) +
      PowerSeries.C 16 * (x ^ 2 * psTheta (psTheta (psTheta Yq))) -
      PowerSeries.C 36 * (x * psTheta (psTheta Yq)) +
      PowerSeries.C 48 * (x ^ 2 * psTheta (psTheta Yq)) -
      PowerSeries.C 20 * (x * psTheta Yq) +
      PowerSeries.C 48 * (x ^ 2 * psTheta Yq) -
      PowerSeries.C 4 * (x * Yq) +
      PowerSeries.C 16 * (x ^ 2 * Yq) := by
    simp only [map_ofNat]; ring
  rw [hre] at hL3
  have hc := congr_arg (PowerSeries.coeff (n + 2)) hL3
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, map_zero] at hc
  simp only [x, PowerSeries.coeff_succ_X_mul, coeff_X_sq_mul_eq, coeff_psTheta] at hc
  push_cast at hc ⊢
  linarith

private def zQ (n k : ℚ) : ℚ :=
  -80 * k + 40 * n + 256 * k ^ 2 - 344 * n * k + 108 * n ^ 2 -
  216 * k ^ 3 + 588 * n * k ^ 2 - 452 * n ^ 2 * k + 106 * n ^ 3 +
  48 * k ^ 4 - 288 * n * k ^ 3 + 428 * n ^ 2 * k ^ 2 - 238 * n ^ 3 * k + 45 * n ^ 4 +
  32 * n * k ^ 4 - 96 * n ^ 2 * k ^ 3 + 100 * n ^ 3 * k ^ 2 - 44 * n ^ 4 * k + 7 * n ^ 5

private def zF (n k : ℕ) : ℚ :=
  ((n.choose k * (2 * k).choose n : ℕ) : ℚ) ^ 2

private def zG (n k : ℕ) : ℚ :=
  ((2 * (k : ℚ) - (n : ℚ)) * (2 * (k : ℚ) - (n : ℚ) - 1) * zQ (n : ℚ) (k : ℚ) *
    (((n + 2).choose k * (2 * k).choose n : ℕ) : ℚ) ^ 2) /
    (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 2

private lemma choose_up1_Q (n k : ℕ) :
    ((n : ℚ) + 1) * (n.choose k : ℚ) = ((n : ℚ) + 1 - k) * ((n + 1).choose k : ℚ) := by
  by_cases hkn : k ≤ n
  · have hnat : (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hkn
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
      have hm : k.factorial * (n - k).factorial * ((n + 1) * n.choose k) =
          k.factorial * (n - k).factorial * ((n + 1 - k) * (n + 1).choose k) := by
        calc k.factorial * (n - k).factorial * ((n + 1) * n.choose k)
            = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
          _ = (n + 1) * n.factorial := by rw [h1]
          _ = (n + 1).factorial := (Nat.factorial_succ n).symm
          _ = (n + 1).choose k * k.factorial * (n + 1 - k).factorial := h2.symm
          _ = (n + 1).choose k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by
              rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
          _ = k.factorial * (n - k).factorial * ((n + 1 - k) * (n + 1).choose k) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
    have hQ : (((n + 1) * n.choose k : ℕ) : ℚ) = (((n + 1 - k) * (n + 1).choose k : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + 1)] at hQ
    push_cast at hQ ⊢
    exact hQ
  · by_cases hkn1 : k = n + 1
    · subst hkn1
      rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
      push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < k),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]
      simp

private lemma choose_right1_Q (m j : ℕ) :
    ((j : ℚ) + 1) * (m.choose (j + 1) : ℚ) = ((m : ℚ) - j) * (m.choose j : ℚ) := by
  by_cases hjm : j + 1 ≤ m
  · have hnat : (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hjm
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m)
      have hm : j.factorial * (m - (j + 1)).factorial * ((j + 1) * m.choose (j + 1)) =
          j.factorial * (m - (j + 1)).factorial * ((m - j) * m.choose j) := by
        calc j.factorial * (m - (j + 1)).factorial * ((j + 1) * m.choose (j + 1))
            = m.choose (j + 1) * ((j + 1) * j.factorial) * (m - (j + 1)).factorial := by ring
          _ = m.choose (j + 1) * (j + 1).factorial * (m - (j + 1)).factorial := by
              rw [Nat.factorial_succ]
          _ = m.factorial := h1
          _ = m.choose j * j.factorial * (m - j).factorial := h2.symm
          _ = m.choose j * j.factorial * ((m - j) * (m - (j + 1)).factorial) := by
              rw [show m - j = (m - (j + 1)) + 1 by omega, Nat.factorial_succ]
          _ = j.factorial * (m - (j + 1)).factorial * ((m - j) * m.choose j) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
    have hQ : (((j + 1) * m.choose (j + 1) : ℕ) : ℚ) = (((m - j) * m.choose j : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ m)] at hQ
    push_cast at hQ ⊢
    exact hQ
  · by_cases hjm' : j = m
    · subst hjm'
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : m < j)]
      simp

private lemma zeilberger_step (n k : ℕ) :
    ((n : ℚ) + 2) ^ 3 * zF (n + 2) k -
    4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) * zF (n + 1) k +
    16 * ((n : ℚ) + 1) ^ 3 * zF n k = zG n (k + 1) - zG n k := by
  by_cases hkn : 2 * k < n
  · have hz0 : (2 * k).choose n = 0 := Nat.choose_eq_zero_of_lt hkn
    have hz1 : (2 * k).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz2 : (2 * k).choose (n + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hF0 : zF n k = 0 := by simp [zF, hz0]
    have hF1 : zF (n + 1) k = 0 := by simp [zF, hz1]
    have hF2 : zF (n + 2) k = 0 := by simp [zF, hz2]
    have hG0 : zG n k = 0 := by simp [zG, hz0]
    have hG1 : zG n (k + 1) = 0 := by
      unfold zG
      by_cases h1 : 2 * (k + 1) < n
      · rw [Nat.choose_eq_zero_of_lt h1]; simp
      · have hcase : 2 * (k + 1) = n ∨ 2 * (k + 1) = n + 1 := by omega
        rcases hcase with hc | hc
        · have hcQ : 2 * ((k + 1 : ℕ) : ℚ) - (n : ℚ) = 0 := by
            have : (2 * (k + 1) : ℚ) = (n : ℚ) := by exact_mod_cast hc
            push_cast at this ⊢; linarith
          rw [hcQ]; simp
        · have hcQ : 2 * ((k + 1 : ℕ) : ℚ) - (n : ℚ) - 1 = 0 := by
            have : (2 * (k + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hc
            push_cast at this ⊢; linarith
          rw [hcQ]; simp
    rw [hF0, hF1, hF2, hG0, hG1]; ring
  · have hle : n ≤ 2 * k := by omega
    set N : ℚ := (n : ℚ)
    set K : ℚ := (k : ℚ)
    set C1 : ℚ := ((n + 2).choose k : ℚ)
    set C2 : ℚ := ((2 * k).choose n : ℚ)
    have hN1 : N + 1 ≠ 0 := by positivity
    have hN2 : N + 2 ≠ 0 := by positivity
    have hK1 : K + 1 ≠ 0 := by positivity
    have hD1 : 2 * K + 1 - N ≠ 0 := by
      have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast hle
      linarith
    have hD2 : 2 * K + 2 - N ≠ 0 := by
      have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast hle
      linarith
    have hc_n1 : ((n + 1).choose k : ℚ) = (N + 2 - K) / (N + 2) * C1 := by
      have h := choose_up1_Q (n + 1) k
      push_cast at h
      field_simp [hN2]
      linarith
    have hc_n0 : (n.choose k : ℚ) = (N + 1 - K) * (N + 2 - K) / ((N + 1) * (N + 2)) * C1 := by
      have h := choose_up1_Q n k
      rw [hc_n1] at h
      field_simp [hN1, hN2] at h ⊢
      linarith
    have hc_2k1 : ((2 * k).choose (n + 1) : ℚ) = (2 * K - N) / (N + 1) * C2 := by
      have h := choose_right1_Q (2 * k) n
      push_cast at h
      field_simp [hN1]
      linarith
    have hc_2k2 : ((2 * k).choose (n + 2) : ℚ) =
        (2 * K - N) * (2 * K - N - 1) / ((N + 1) * (N + 2)) * C2 := by
      have h := choose_right1_Q (2 * k) (n + 1)
      rw [hc_2k1] at h
      push_cast at h
      field_simp [hN1, hN2] at h ⊢
      linarith
    have hc_k1 : ((n + 2).choose (k + 1) : ℚ) = (N + 2 - K) / (K + 1) * C1 := by
      have h := choose_right1_Q (n + 2) k
      push_cast at h
      field_simp [hK1]
      linarith
    have hc_2k_up : ((2 * (k + 1)).choose n : ℚ) =
        (2 * K + 1) * (2 * K + 2) / ((2 * K + 1 - N) * (2 * K + 2 - N)) * C2 := by
      have h1 := choose_up1_Q (2 * k) n
      have h2 := choose_up1_Q (2 * k + 1) n
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      push_cast at h1 h2
      have hmul : (2 * K + 1 - N) * (2 * K + 2 - N) * (((2 * k + 1 + 1).choose n : ℕ) : ℚ) =
          (2 * K + 1) * (2 * K + 2) * C2 := by
        calc (2 * K + 1 - N) * (2 * K + 2 - N) * (((2 * k + 1 + 1).choose n : ℕ) : ℚ)
            = (2 * K + 1 - N) * ((2 * (k : ℚ) + 1 + 1 - (n : ℚ)) * ((2 * k + 1 + 1).choose n : ℚ)) := by
              simp only [K, N]; ring
          _ = (2 * K + 1 - N) * ((2 * (k : ℚ) + 1 + 1) * ((2 * k + 1).choose n : ℚ)) := by rw [← h2]
          _ = (2 * K + 2) * ((2 * (k : ℚ) + 1 - (n : ℚ)) * ((2 * k + 1).choose n : ℚ)) := by
              simp only [K, N]; ring
          _ = (2 * K + 2) * ((2 * (k : ℚ) + 1) * ((2 * k).choose n : ℚ)) := by rw [← h1]
          _ = (2 * K + 1) * (2 * K + 2) * C2 := by simp only [K, C2]; ring
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hD1 hD2)]
      linarith
    set D : ℚ := (N + 1) * (N + 2) * (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N)
    set M : ℚ := ((N + 1) * (N + 2)) ^ 2
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hN1 hN2) hK1) hD1) hD2
    have hM : M ≠ 0 := pow_ne_zero 2 (mul_ne_zero hN1 hN2)
    have hMD : M * D ^ 2 ≠ 0 := mul_ne_zero hM (pow_ne_zero 2 hD)
    have ht1 : D * (C1 * ((2 * k).choose (n + 2) : ℚ)) =
        (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * (2 * K - N) * (2 * K - N - 1) * C1 * C2 := by
      rw [hc_2k2]
      have h1 : ((N + 1) * (N + 2)) * ((2 * K - N) * (2 * K - N - 1) / ((N + 1) * (N + 2)) * C2) =
          (2 * K - N) * (2 * K - N - 1) * C2 := by
        rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hN1 hN2)]
      calc D * (C1 * ((2 * K - N) * (2 * K - N - 1) / ((N + 1) * (N + 2)) * C2))
          = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * C1 *
            (((N + 1) * (N + 2)) * ((2 * K - N) * (2 * K - N - 1) / ((N + 1) * (N + 2)) * C2)) := by
            simp only [D]; ring
        _ = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * C1 * ((2 * K - N) * (2 * K - N - 1) * C2) := by
            rw [h1]
        _ = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * (2 * K - N) * (2 * K - N - 1) * C1 * C2 := by ring
    have ht2 : D * (((n + 1).choose k : ℚ) * ((2 * k).choose (n + 1) : ℚ)) =
        (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * (N + 2 - K) * (2 * K - N) * C1 * C2 := by
      rw [hc_n1, hc_2k1]
      have h1 : (N + 2) * ((N + 2 - K) / (N + 2) * C1) = (N + 2 - K) * C1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hN2]
      have h2 : (N + 1) * ((2 * K - N) / (N + 1) * C2) = (2 * K - N) * C2 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hN1]
      calc D * ((N + 2 - K) / (N + 2) * C1 * ((2 * K - N) / (N + 1) * C2))
          = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) *
            ((N + 2) * ((N + 2 - K) / (N + 2) * C1)) *
            ((N + 1) * ((2 * K - N) / (N + 1) * C2)) := by
            simp only [D]; ring
        _ = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * ((N + 2 - K) * C1) * ((2 * K - N) * C2) := by
            rw [h1, h2]
        _ = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * (N + 2 - K) * (2 * K - N) * C1 * C2 := by ring
    have ht3 : D * ((n.choose k : ℚ) * C2) =
        (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * (N + 1 - K) * (N + 2 - K) * C1 * C2 := by
      rw [hc_n0]
      have h1 : ((N + 1) * (N + 2)) * ((N + 1 - K) * (N + 2 - K) / ((N + 1) * (N + 2)) * C1) =
          (N + 1 - K) * (N + 2 - K) * C1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hN1 hN2)]
      calc D * ((N + 1 - K) * (N + 2 - K) / ((N + 1) * (N + 2)) * C1 * C2)
          = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * C2 *
            (((N + 1) * (N + 2)) * ((N + 1 - K) * (N + 2 - K) / ((N + 1) * (N + 2)) * C1)) := by
            simp only [D]; ring
        _ = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * C2 * ((N + 1 - K) * (N + 2 - K) * C1) := by
            rw [h1]
        _ = (K + 1) * (2 * K + 1 - N) * (2 * K + 2 - N) * (N + 1 - K) * (N + 2 - K) * C1 * C2 := by ring
    have ht4 : D * (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ)) =
        (N + 1) * (N + 2) * (N + 2 - K) * (2 * K + 1) * (2 * K + 2) * C1 * C2 := by
      rw [hc_k1, hc_2k_up]
      have h1 : (K + 1) * ((N + 2 - K) / (K + 1) * C1) = (N + 2 - K) * C1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hK1]
      have h2 : ((2 * K + 1 - N) * (2 * K + 2 - N)) *
          ((2 * K + 1) * (2 * K + 2) / ((2 * K + 1 - N) * (2 * K + 2 - N)) * C2) =
          (2 * K + 1) * (2 * K + 2) * C2 := by
        rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hD1 hD2)]
      calc D * ((N + 2 - K) / (K + 1) * C1 *
            ((2 * K + 1) * (2 * K + 2) / ((2 * K + 1 - N) * (2 * K + 2 - N)) * C2))
          = (N + 1) * (N + 2) *
            ((K + 1) * ((N + 2 - K) / (K + 1) * C1)) *
            (((2 * K + 1 - N) * (2 * K + 2 - N)) *
              ((2 * K + 1) * (2 * K + 2) / ((2 * K + 1 - N) * (2 * K + 2 - N)) * C2)) := by
            simp only [D]; ring
        _ = (N + 1) * (N + 2) * ((N + 2 - K) * C1) * ((2 * K + 1) * (2 * K + 2) * C2) := by
            rw [h1, h2]
        _ = (N + 1) * (N + 2) * (N + 2 - K) * (2 * K + 1) * (2 * K + 2) * C1 * C2 := by ring
    unfold zF zG
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply mul_left_cancel₀ hMD
    have hLmul : M * D ^ 2 *
        ((N + 2) ^ 3 * (C1 * ((2 * k).choose (n + 2) : ℚ)) ^ 2 -
          4 * (2 * N + 3) * (3 * N ^ 2 + 9 * N + 7) * (((n + 1).choose k : ℚ) * ((2 * k).choose (n + 1) : ℚ)) ^ 2 +
          16 * (N + 1) ^ 3 * ((n.choose k : ℚ) * C2) ^ 2) =
        M * (N + 2) ^ 3 * (D * (C1 * ((2 * k).choose (n + 2) : ℚ))) ^ 2 -
        M * 4 * (2 * N + 3) * (3 * N ^ 2 + 9 * N + 7) * (D * (((n + 1).choose k : ℚ) * ((2 * k).choose (n + 1) : ℚ))) ^ 2 +
        M * 16 * (N + 1) ^ 3 * (D * ((n.choose k : ℚ) * C2)) ^ 2 := by ring
    have hRmul : M * D ^ 2 *
        (((2 * (K + 1) - N) * (2 * (K + 1) - N - 1) * zQ N (K + 1) *
            (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ)) ^ 2) / M -
          ((2 * K - N) * (2 * K - N - 1) * zQ N K * (C1 * C2) ^ 2) / M) =
        (2 * (K + 1) - N) * (2 * (K + 1) - N - 1) * zQ N (K + 1) *
          (D * (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ))) ^ 2 -
        (2 * K - N) * (2 * K - N - 1) * zQ N K * (D * (C1 * C2)) ^ 2 := by
      have hm1 : ∀ A : ℚ, M * (A / M) = A := fun A => mul_div_cancel₀ A hM
      calc M * D ^ 2 *
            (((2 * (K + 1) - N) * (2 * (K + 1) - N - 1) * zQ N (K + 1) *
                (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ)) ^ 2) / M -
              ((2 * K - N) * (2 * K - N - 1) * zQ N K * (C1 * C2) ^ 2) / M)
          = D ^ 2 * (M * (((2 * (K + 1) - N) * (2 * (K + 1) - N - 1) * zQ N (K + 1) *
                (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ)) ^ 2) / M)) -
            D ^ 2 * (M * (((2 * K - N) * (2 * K - N - 1) * zQ N K * (C1 * C2) ^ 2) / M)) := by ring
        _ = D ^ 2 * ((2 * (K + 1) - N) * (2 * (K + 1) - N - 1) * zQ N (K + 1) *
                (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ)) ^ 2) -
            D ^ 2 * ((2 * K - N) * (2 * K - N - 1) * zQ N K * (C1 * C2) ^ 2) := by rw [hm1, hm1]
        _ = (2 * (K + 1) - N) * (2 * (K + 1) - N - 1) * zQ N (K + 1) *
              (D * (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ))) ^ 2 -
            (2 * K - N) * (2 * K - N - 1) * zQ N K * (D * (C1 * C2)) ^ 2 := by ring
    change M * D ^ 2 *
        ((N + 2) ^ 3 * (C1 * ((2 * k).choose (n + 2) : ℚ)) ^ 2 -
          4 * (2 * N + 3) * (3 * N ^ 2 + 9 * N + 7) * (((n + 1).choose k : ℚ) * ((2 * k).choose (n + 1) : ℚ)) ^ 2 +
          16 * (N + 1) ^ 3 * ((n.choose k : ℚ) * C2) ^ 2) =
      M * D ^ 2 *
        (((2 * (K + 1) - N) * (2 * (K + 1) - N - 1) * zQ N (K + 1) *
            (((n + 2).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose n : ℚ)) ^ 2) / M -
          ((2 * K - N) * (2 * K - N - 1) * zQ N K * (C1 * C2) ^ 2) / M)
    rw [hLmul, hRmul, ht1, ht2, ht3, ht4]
    unfold zQ
    simp only [M, D]
    ring

private lemma a_rec (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * (a (n + 2) : ℚ) -
    4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) * (a (n + 1) : ℚ) +
    16 * ((n : ℚ) + 1) ^ 3 * (a n : ℚ) = 0 := by
  have ha_eq : ∀ m ≤ n + 2, (a m : ℚ) = ∑ k ∈ Finset.range (n + 3), zF m k := by
    intro m hm
    unfold a zF
    push_cast
    rw [Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 3))]
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : m < k)]
    simp
  rw [ha_eq (n + 2) (by omega), ha_eq (n + 1) (by omega), ha_eq n (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hsum : ∑ k ∈ Finset.range (n + 3),
      (((n : ℚ) + 2) ^ 3 * zF (n + 2) k -
        4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) * zF (n + 1) k +
        16 * ((n : ℚ) + 1) ^ 3 * zF n k) =
      ∑ k ∈ Finset.range (n + 3), (zG n (k + 1) - zG n k) :=
    Finset.sum_congr rfl fun k _ => zeilberger_step n k
  rw [hsum, Finset.sum_range_sub (zG n) (n + 3)]
  have hGtop : zG n (n + 3) = 0 := by
    unfold zG
    rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < n + 3)]
    simp
  have hGbot : zG n 0 = 0 := by
    unfold zG
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * 0 < m + 1)]
      simp
  rw [hGtop, hGbot, sub_zero]

private lemma part1 : ∃ G : PowerSeries ℤ, G ^ 2 = PowerSeries.mk fun n => (a n : ℤ) := by
  set uInt : PowerSeries ℤ := PowerSeries.mk fun n => (4 : ℤ) ^ n
  set wInt : PowerSeries ℤ := PowerSeries.X ^ 2 * uInt ^ 4
  set BInt : PowerSeries ℤ := PowerSeries.mk fun n => ((2 * n).choose n : ℤ)
  set HInt : PowerSeries ℤ := PowerSeries.mk fun m => (cNat m : ℤ)
  set GInt : PowerSeries ℤ := BInt * PowerSeries.subst wInt HInt
  refine ⟨GInt, ?_⟩
  set ι : ℤ →+* ℚ := Int.castRingHom ℚ
  set uq : PowerSeries ℚ := PowerSeries.mk fun n => (4 : ℚ) ^ n
  set wq : PowerSeries ℚ := PowerSeries.X ^ 2 * uq ^ 4
  set Bq : PowerSeries ℚ := PowerSeries.mk fun n => ((2 * n).choose n : ℚ)
  set Hq : PowerSeries ℚ := PowerSeries.mk fun m => (cNat m : ℚ)
  set Gq : PowerSeries ℚ := Bq * PowerSeries.subst wq Hq
  have hu_map : PowerSeries.map ι uInt = uq := by
    ext n; simp [uInt, uq, ι]
  have hw_map : PowerSeries.map ι wInt = wq := by
    simp only [wInt, wq, map_mul, map_pow, PowerSeries.map_X, hu_map]
  have hB_map : PowerSeries.map ι BInt = Bq := by
    ext n; simp [BInt, Bq, ι]
  have hH_map : PowerSeries.map ι HInt = Hq := by
    ext m; simp [HInt, Hq, ι]
  have hwInt0 : PowerSeries.constantCoeff wInt = 0 := by
    simp [wInt]
  have hsubInt : PowerSeries.HasSubst wInt := PowerSeries.HasSubst.of_constantCoeff_zero hwInt0
  have hG_map : PowerSeries.map ι GInt = Gq := by
    simp only [GInt, Gq, map_mul, hB_map]
    congr 1
    rw [← hw_map, ← hH_map]
    exact PowerSeries.map_subst (R := ℤ) (S := ℚ) hsubInt (h := ι) HInt
  have hY_map : PowerSeries.map ι (GInt ^ 2) = Gq ^ 2 := by
    rw [map_pow, hG_map]
  have hwq0 : PowerSeries.constantCoeff wq = 0 := by simp [wq]
  have hG0 : PowerSeries.coeff 0 Gq = 1 := by
    simp only [Gq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    have hB0 : PowerSeries.constantCoeff Bq = 1 := by simp [Bq]
    have hS0 : PowerSeries.constantCoeff (PowerSeries.subst wq Hq) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ps_coeff_subst_eq_sum hwq0]
      simp [Hq, cNat_zero]
    rw [hB0, hS0, mul_one]
  have hG1 : PowerSeries.coeff 1 Gq = 2 := by
    simp only [Gq]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hB0 : PowerSeries.coeff 0 Bq = 1 := by simp [Bq]
    have hB1 : PowerSeries.coeff 1 Bq = 2 := by simp [Bq]
    have hS0 : PowerSeries.coeff 0 (PowerSeries.subst wq Hq) = 1 := by
      rw [ps_coeff_subst_eq_sum hwq0]; simp [Hq, cNat_zero]
    have hS1 : PowerSeries.coeff 1 (PowerSeries.subst wq Hq) = 0 := by
      rw [ps_coeff_subst_eq_sum hwq0, Finset.sum_range_succ, Finset.sum_range_one]
      have hw1 : PowerSeries.coeff 1 wq = 0 := by
        simpa [wq] using ps_coeff_X_pow_mul_lt 2 1 (uq ^ 4) (by omega)
      simp [hw1]
    rw [hB0, hB1, hS0, hS1]; ring
  have hY0 : PowerSeries.coeff 0 (Gq ^ 2) = (a 0 : ℚ) := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_one, hG0]
    unfold a; simp
  have hY1 : PowerSeries.coeff 1 (Gq ^ 2) = (a 1 : ℚ) := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hG0, hG1]
    unfold a; simp [Finset.sum_range_succ]; norm_num
  have hY_eq : ∀ n : ℕ, PowerSeries.coeff n (Gq ^ 2) = (a n : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => exact hY0
      | 1 => exact hY1
      | m + 2 =>
        have hr1 := Gq_sq_rec m
        have hr2 := a_rec m
        have ihm0 : PowerSeries.coeff m (Gq ^ 2) = (a m : ℚ) := ih m (by omega)
        have ihm1 : PowerSeries.coeff (m + 1) (Gq ^ 2) = (a (m + 1) : ℚ) := ih (m + 1) (by omega)
        rw [ihm0, ihm1] at hr1
        have hpos : ((m : ℚ) + 2) ^ 3 ≠ 0 := by positivity
        have hdiff : ((m : ℚ) + 2) ^ 3 * (PowerSeries.coeff (m + 2) (Gq ^ 2) - (a (m + 2) : ℚ)) = 0 := by
          linarith
        exact sub_eq_zero.mp (mul_left_cancel₀ hpos (by rw [hdiff, mul_zero]))
  ext n
  have hQ : ((PowerSeries.coeff n (GInt ^ 2) : ℤ) : ℚ) = ((a n : ℤ) : ℚ) := by
    have hm := congr_arg (PowerSeries.coeff n) hY_map
    rw [PowerSeries.coeff_map] at hm
    simpa [ι] using hm.trans (hY_eq n)
  rw [PowerSeries.coeff_mk]
  exact Int.cast_injective hQ

end OMA.P_oeis_a290575

theorem OMA.solution : type_of% @OMA.S_oeis_a290575.main :=
  ⟨OMA.P_oeis_a290575.part1, OMA.P_oeis_a290575.part2, OMA.P_oeis_a290575.part3⟩
