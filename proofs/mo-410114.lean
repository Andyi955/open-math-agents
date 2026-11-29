import OMAStatements.S_mo_410114
import Mathlib

namespace OMA.Mo410114

private abbrev R : Type := DualNumber (ZMod 2)

private lemma charP_R : CharP R 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : R) = TrivSqZeroExt.inl (n : ZMod 2) := by
    have h := map_natCast (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2)) n
    exact h.symm
  rw [hcast]
  constructor
  · intro h
    have h0 : (n : ZMod 2) = 0 := by
      simpa using congrArg TrivSqZeroExt.fst h
    exact (CharP.cast_eq_zero_iff (ZMod 2) 2 n).mp h0
  · intro h
    have h0 : (n : ZMod 2) = 0 := (CharP.cast_eq_zero_iff (ZMod 2) 2 n).mpr h
    simp [h0]

private lemma finite_R : Finite R := by
  refine Finite.of_injective (fun x : R => (x.fst, x.snd)) ?_
  intro x y h
  have h1 : x.fst = y.fst := congrArg Prod.fst h
  have h2 : x.snd = y.snd := congrArg Prod.snd h
  exact TrivSqZeroExt.ext h1 h2

private lemma frob_eq [CharP R 2] (x : R) :
    frobenius R 2 x = TrivSqZeroExt.inl x.fst := by
  apply TrivSqZeroExt.ext
  · change (x ^ 2).fst = x.fst
    rw [pow_two, TrivSqZeroExt.fst_mul]
    generalize x.fst = a
    fin_cases a <;> rfl
  · change (x ^ 2).snd = 0
    rw [pow_two, DualNumber.snd_mul]
    generalize x.fst = a
    generalize x.snd = b
    fin_cases a <;> fin_cases b <;> rfl

private lemma not_flat_frob [CharP R 2] : ¬ (frobenius R 2).Flat := by
  intro hflat
  dsimp only [RingHom.Flat] at hflat
  let mFrob : Module R R := (frobenius R 2).toAlgebra.toModule
  have hrel :
      ∑ i : Fin 1, @SMul.smul R R mFrob.toSMul
        ((fun _ : Fin 1 => (DualNumber.eps : R)) i)
        ((fun _ : Fin 1 => (1 : R)) i) = 0 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change frobenius R 2 DualNumber.eps * 1 = 0
    rw [frob_eq, DualNumber.fst_eps, TrivSqZeroExt.inl_zero, zero_mul]
  have htriv :=
    (@Module.Flat.iff_forall_isTrivialRelation R R _ _ mFrob).mp hflat hrel
  rcases htriv with ⟨k, a, y, hx, hfa⟩
  have h1 : (1 : R) = ∑ j : Fin k, frobenius R 2 (a 0 j) * y j := hx 0
  have hzero : ∀ j : Fin k, frobenius R 2 (a 0 j) = 0 := by
    intro j
    have hj : (DualNumber.eps : R) * a 0 j = 0 := by
      simpa using hfa j
    have hfst : (a 0 j).fst = 0 := by
      have hsnd := congrArg TrivSqZeroExt.snd hj
      simpa [DualNumber.snd_mul] using hsnd
    rw [frob_eq, hfst, TrivSqZeroExt.inl_zero]
  have h10 : (1 : R) = 0 := by
    rw [h1]
    simp [hzero]
  have hcontra : (1 : ZMod 2) = 0 := by
    simpa using congrArg TrivSqZeroExt.fst h10
  exact one_ne_zero hcontra

private lemma flat_over_range [CharP R 2] :
    Module.Flat (frobenius R 2).range R := by
  let S := (frobenius R 2).range
  have hs_eq : ∀ s : S, s.1 = TrivSqZeroExt.inl s.1.fst := by
    intro s
    rcases s.2 with ⟨x, hx⟩
    rw [← hx, frob_eq]
    simp
  have hs_snd : ∀ s : S, s.1.snd = 0 := by
    intro s
    rw [hs_eq s]
    simp
  let toS : ZMod 2 → S := fun a =>
    ⟨TrivSqZeroExt.inl a, ⟨TrivSqZeroExt.inl a, by rw [frob_eq]; simp⟩⟩
  have toS_add : ∀ a b : ZMod 2, toS (a + b) = toS a + toS b := by
    intro a b
    exact Subtype.ext (by simp [toS])
  have toS_mul : ∀ a b : ZMod 2, toS (a * b) = toS a * toS b := by
    intro a b
    exact Subtype.ext (by simp [toS])
  have toS_fst : ∀ s : S, toS s.1.fst = s := by
    intro s
    exact Subtype.ext (hs_eq s).symm
  let e : R ≃ₗ[S] (S × S) :=
    { toFun := fun x => (toS x.fst, toS x.snd)
      invFun := fun p => TrivSqZeroExt.inl p.1.1.fst + TrivSqZeroExt.inr p.2.1.fst
      map_add' := fun x y => by
        apply Prod.ext
        · exact toS_add x.fst y.fst
        · exact toS_add x.snd y.snd
      map_smul' := fun s x => by
        apply Prod.ext
        · change toS (s.1 * x).fst = s * toS x.fst
          rw [TrivSqZeroExt.fst_mul, toS_mul, toS_fst]
        · change toS (s.1 * x).snd = s * toS x.snd
          rw [DualNumber.snd_mul, hs_snd s, zero_mul, add_zero, toS_mul, toS_fst]
      left_inv := fun x => by
        apply TrivSqZeroExt.ext <;> simp [toS]
      right_inv := fun p => by
        apply Prod.ext
        · change toS (TrivSqZeroExt.inl p.1.1.fst + TrivSqZeroExt.inr p.2.1.fst).fst = p.1
          simp [toS_fst]
        · change toS (TrivSqZeroExt.inl p.1.1.fst + TrivSqZeroExt.inr p.2.1.fst).snd = p.2
          simp [toS_fst] }
  exact Module.Flat.of_linearEquiv e

end OMA.Mo410114

theorem OMA.solution : type_of% @OMA.S_mo_410114.main := by
  have : CharP OMA.Mo410114.R 2 := OMA.Mo410114.charP_R
  have : Finite OMA.Mo410114.R := OMA.Mo410114.finite_R
  exact ⟨2, ⟨Nat.prime_two⟩, OMA.Mo410114.R, inferInstance, OMA.Mo410114.charP_R,
    inferInstance, OMA.Mo410114.not_flat_frob, OMA.Mo410114.flat_over_range⟩
