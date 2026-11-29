import Mathlib

/-!
# Frobenius endomorphism is not flat

Source: https://mathoverflow.net/questions/410114
Credit: @Andyi955

Exercise 21.6 from Twenty-Four Hours of Local Cohomology asks for a commutative
Noetherian ring `R` of prime characteristic `p` such that its Frobenius
endomorphism `frobenius R p : R →+* R` (`r ↦ r ^ p`) is not flat, while `R` is
flat as a module over the image subring `(frobenius R p).range`.
-/

namespace OMA.S_mo_410114

theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime) (R : Type) (_ : CommRing R) (_ : CharP R p)
      (_ : IsNoetherianRing R),
      ¬ (frobenius R p).Flat ∧ Module.Flat (frobenius R p).range R := by
  sorry

end OMA.S_mo_410114
