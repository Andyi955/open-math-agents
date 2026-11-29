import Mathlib

/-!
# No face-preserving continuous map from a simplex to its boundary

Source: https://mathoverflow.net/questions/366734
Credit: @Andyi955

The standard `n`-simplex is `stdSimplex ℝ (Fin (n + 1))`. Its boundary consists of points
with at least one zero barycentric coordinate, and the face spanned by `S : Set (Fin (n + 1))`
consists of points whose coordinates outside `S` vanish. The statement asserts that for
every `n ≥ 1`, there is no continuous map from the standard `n`-simplex to its boundary
that maps every face into itself.
-/

namespace OMA.S_mo_366734

/-- The boundary of the standard `n`-simplex, consisting of points with at least one
vanishing barycentric coordinate. -/
def simplexBoundary (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  {x | ∃ i : Fin (n + 1), x.1 i = 0}

/-- The face of the standard `n`-simplex spanned by a subset `S` of vertices. -/
def simplexFace (n : ℕ) (S : Set (Fin (n + 1))) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  {x | ∀ i, i ∉ S → x.1 i = 0}

/-- For every `n ≥ 1`, there is no continuous map from the standard `n`-simplex to its
boundary that maps every face into itself. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ¬ ∃ f : stdSimplex ℝ (Fin (n + 1)) → simplexBoundary n,
        Continuous f ∧
        ∀ (S : Set (Fin (n + 1))) (x : stdSimplex ℝ (Fin (n + 1))),
          x ∈ simplexFace n S → (f x : stdSimplex ℝ (Fin (n + 1))) ∈ simplexFace n S := by
  sorry

end OMA.S_mo_366734
