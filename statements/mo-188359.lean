import Mathlib

/-!
# Selecting dense diagonals in T^2

Source: https://mathoverflow.net/questions/188359 (Minimus Heximus, 29 November 2014).
Credit: @Andyi955

Let `p` be a prime number and let
`G = ⋃_{n ∈ ℕ} {exp(k * 2πi / p^n) | k ∈ ℤ} ≤ Circle`
be the Prüfer `p`-group inside the unit circle `Circle` (`𝕋`). For group homomorphisms
`f, g : G →* G`, let `H_{f,g} = {(f x, g x) | x ∈ G} ⊆ Circle × Circle`.

The question asks two things:
1. Whether there exist homomorphisms `f, g : G →* G` such that `H_{f,g}` is dense in
   `Circle × Circle`.
2. How to characterize all pairs `(f, g)` for which `H_{f,g}` is dense in `Circle × Circle`.

We formalize both parts together: for every prime `p`, such a pair `(f, g)` exists, and a pair
`(f, g)` yields a dense diagonal `H_{f,g}` in `Circle × Circle` if and only if `f` and `g` satisfy
no nontrivial integer relation `∀ x : G, f x ^ a * g x ^ b = 1` (equivalently, `f` and `g` are
`ℤ`-linearly independent in `End(G) ≅ ℤ_p`).
-/

namespace OMA.S_mo_188359

/-- The Prüfer `p`-group realized as the subgroup
`⋃_{n ∈ ℕ} {exp(k * 2πi / p^n) | k ∈ ℤ}` of the unit circle `Circle`. -/
noncomputable def pruferGroup (p : ℕ) : Subgroup Circle where
  carrier := {z : Circle | ∃ (n : ℕ) (k : ℤ), z = Circle.exp ((k : ℝ) * (2 * Real.pi / (p : ℝ) ^ n))}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro a b ⟨n₁, k₁, rfl⟩ ⟨n₂, k₂, rfl⟩
    by_cases hp : p = 0
    · refine ⟨0, 0, ?_⟩
      subst hp
      cases n₁ <;> cases n₂ <;> simp
    · refine ⟨n₁ + n₂, k₁ * (p : ℤ) ^ n₂ + k₂ * (p : ℤ) ^ n₁, ?_⟩
      rw [← Circle.exp_add]
      congr 1
      have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      push_cast
      field_simp [pow_ne_zero _ hp']
      ring
  inv_mem' := by
    rintro a ⟨n, k, rfl⟩
    refine ⟨n, -k, ?_⟩
    rw [← Circle.exp_neg]
    congr 1
    push_cast
    ring

/-- The diagonal image `H_{f,g} = {(f x, g x) | x ∈ G}` viewed as a subset of
`Circle × Circle`. -/
def diagonalSet {p : ℕ} (f g : pruferGroup p →* pruferGroup p) : Set (Circle × Circle) :=
  {q : Circle × Circle | ∃ x : pruferGroup p, q = ((f x : Circle), (g x : Circle))}

/-- For every prime `p`, there exist endomorphisms `f, g` of the Prüfer `p`-group whose diagonal
`H_{f,g}` is dense in `Circle × Circle`; moreover, `H_{f,g}` is dense in `Circle × Circle` if and
only if `f` and `g` satisfy no nontrivial integer relation `∀ x, f x ^ a * g x ^ b = 1`. -/
theorem main :
    ∀ p : ℕ, Nat.Prime p →
      (∃ f g : pruferGroup p →* pruferGroup p, Dense (diagonalSet f g)) ∧
      (∀ f g : pruferGroup p →* pruferGroup p,
        Dense (diagonalSet f g) ↔
          ∀ a b : ℤ, (∀ x : pruferGroup p, f x ^ a * g x ^ b = 1) → a = 0 ∧ b = 0) := by
  sorry

end OMA.S_mo_188359
