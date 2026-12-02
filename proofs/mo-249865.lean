/-
Disproof of MathOverflow 249865: Flatness for pushouts/amalgamations of rings
Source: https://mathoverflow.net/questions/249865
Credit: @Andyi955

Counterexample:
  U = ℤ[t] (Polynomial ℤ)
  T = ℤ[t, t⁻¹] (LaurentPolynomial ℤ)
  R = ℤ⟨x, t⟩ (MonoidAlgebra ℤ (FreeMonoid Bool))
  P = R *_U T (pushout in RingCat)

Both R (free right U-module) and T (localization of U) are flat as right U-modules,
and U embeds in both R and T. However, the injective left R-linear map
φ : R × R → R, (r₁, r₂) ↦ r₁ * x + r₂ * t, fails to remain injective after
tensoring on the left with P: the element 1 ⊗ (1, 0) + (-jR(x) * jT(t⁻¹)) ⊗ (0, 1)
lies in the kernel yet is nonzero because P is nontrivial (maps to ℤ via x ↦ 0, t ↦ 1).
-/
import OMAStatements.S_mo_249865
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization

open OMA.S_mo_249865 CategoryTheory

namespace MO249865Proof

/-! ### Part 1: Equivalence of `IsRightFlat` with `Module.Flat` over a commutative ring -/

private def btMk {A B N : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] (b : B) (n : N) : BalancedTensor φ N :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (b, n))

private lemma btMk_add_left {A B N : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] (b₁ b₂ : B) (n : N) :
    btMk φ (b₁ + b₂) n = btMk φ b₁ n + btMk φ b₂ n := by
  rw [btMk, btMk, btMk, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (b₁ + b₂, n) - FreeAbelianGroup.of (b₁, n) -
      FreeAbelianGroup.of (b₂, n) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨b₁, b₂, n, rfl⟩))
  have hneg := (tensorRel φ N).neg_mem hmem
  convert hneg using 1
  abel

private lemma btMk_add_right {A B N : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] (b : B) (n₁ n₂ : N) :
    btMk φ b (n₁ + n₂) = btMk φ b n₁ + btMk φ b n₂ := by
  rw [btMk, btMk, btMk, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (b, n₁ + n₂) - FreeAbelianGroup.of (b, n₁) -
      FreeAbelianGroup.of (b, n₂) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inl (Or.inr ⟨b, n₁, n₂, rfl⟩))
  have hneg := (tensorRel φ N).neg_mem hmem
  convert hneg using 1
  abel

private lemma btMk_zero_left {A B N : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] (n : N) :
    btMk φ (0 : B) n = 0 := by
  have h := btMk_add_left φ (0 : B) 0 n
  rw [zero_add] at h
  exact add_eq_left.mp h.symm

private lemma btMk_zero_right {A B N : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] (b : B) :
    btMk φ b (0 : N) = 0 := by
  have h := btMk_add_right φ b (0 : N) 0
  rw [zero_add] at h
  exact add_eq_left.mp h.symm

private lemma btMk_bal {A B N : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] (b : B) (a : A) (n : N) :
    btMk φ (b * φ a) n = btMk φ b (a • n) := by
  rw [btMk, btMk, QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (b * φ a, n) - FreeAbelianGroup.of (b, a • n) ∈
      tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inr ⟨b, a, n, rfl⟩)
  have hneg := (tensorRel φ N).neg_mem hmem
  convert hneg using 1
  abel

private lemma mapBalancedTensor_btMk {A B N₁ N₂ : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N₁] [AddCommGroup N₂] [Module A N₁] [Module A N₂]
    (f : N₁ →ₗ[A] N₂) (b : B) (n : N₁) :
    mapBalancedTensor φ f (btMk φ b n) = btMk φ b (f n) := by
  rfl

private def btLift {A B N G : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] [AddCommGroup G]
    (g : B → N → G)
    (haddL : ∀ b₁ b₂ n, g (b₁ + b₂) n = g b₁ n + g b₂ n)
    (haddR : ∀ b n₁ n₂, g b (n₁ + n₂) = g b n₁ + g b n₂)
    (hbal : ∀ b a n, g (b * φ a) n = g b (a • n)) :
    BalancedTensor φ N →+ G :=
  QuotientAddGroup.lift (tensorRel φ N) (FreeAbelianGroup.lift (fun p => g p.1 p.2)) <| by
    intro x hx
    have hle : tensorRel φ N ≤ (FreeAbelianGroup.lift (fun p => g p.1 p.2)).ker := by
      rw [tensorRel, AddSubgroup.closure_le]
      rintro y ((⟨b₁, b₂, n, rfl⟩ | ⟨b, n₁, n₂, rfl⟩) | ⟨b, a, n, rfl⟩)
      · simp [haddL]
      · simp [haddR]
      · simp [hbal]
    exact hle hx

private lemma btLift_btMk {A B N G : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] [AddCommGroup G]
    (g : B → N → G) (haddL haddR hbal) (b : B) (n : N) :
    btLift φ g haddL haddR hbal (btMk φ b n) = g b n := by
  simp [btLift, btMk]

private lemma bt_addHom_ext {A B N G : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N] [Module A N] [AddCommGroup G]
    {f₁ f₂ : BalancedTensor φ N →+ G}
    (h : ∀ b n, f₁ (btMk φ b n) = f₂ (btMk φ b n)) : f₁ = f₂ := by
  refine AddMonoidHom.ext fun x => ?_
  refine QuotientAddGroup.induction_on x fun y => ?_
  refine FreeAbelianGroup.induction_on y ?_ ?_ ?_ ?_
  · simp
  · rintro ⟨b, n⟩
    exact h b n
  · rintro ⟨b, n⟩ ih
    simp only [QuotientAddGroup.mk_neg, map_neg, ih]
  · intro u v ihu ihv
    simp only [QuotientAddGroup.mk_add, map_add, ihu, ihv]

private lemma isRightFlat_of_flat {U B : Type} [CommRing U] [Ring B] (φ : U →+* B)
    [Module U B] (hsmul : ∀ (u : U) (b : B), u • b = b * φ u) [Module.Flat U B] :
    IsRightFlat φ := by
  intro N₁ N₂ _ _ _ _ f hf
  have hflat : Function.Injective (LinearMap.lTensor B f) :=
    (Module.Flat.iff_lTensor_preserves_injective_linearMap.mp inferInstance) f hf
  let toTP : ∀ (N : Type) [AddCommGroup N] [Module U N],
      BalancedTensor φ N →+ TensorProduct U B N := fun N _ _ =>
    btLift φ (fun b n => TensorProduct.tmul U b n)
      (fun b₁ b₂ n => TensorProduct.add_tmul b₁ b₂ n)
      (fun b n₁ n₂ => TensorProduct.tmul_add b n₁ n₂)
      (fun b u n => by rw [← hsmul u b, TensorProduct.smul_tmul])
  let instMod : Module U (BalancedTensor φ N₁) :=
    { smul := fun u => mapBalancedTensor φ (LinearMap.lsmul U N₁ u)
      one_smul := fun x => by
        have h : mapBalancedTensor φ (LinearMap.lsmul U N₁ 1) = AddMonoidHom.id _ := by
          apply bt_addHom_ext
          intro b n
          simp [mapBalancedTensor_btMk]
        exact DFunLike.congr_fun h x
      mul_smul := fun u v x => by
        have h : mapBalancedTensor φ (LinearMap.lsmul U N₁ (u * v)) =
            (mapBalancedTensor φ (LinearMap.lsmul U N₁ u)).comp
              (mapBalancedTensor φ (LinearMap.lsmul U N₁ v)) := by
          apply bt_addHom_ext
          intro b n
          rw [AddMonoidHom.comp_apply, mapBalancedTensor_btMk, mapBalancedTensor_btMk,
            mapBalancedTensor_btMk]
          change btMk φ b ((u * v) • n) = btMk φ b (u • v • n)
          rw [mul_smul]
        exact DFunLike.congr_fun h x
      smul_zero := fun u => map_zero _
      smul_add := fun u x y => map_add _ x y
      add_smul := fun u v x => by
        have h : mapBalancedTensor φ (LinearMap.lsmul U N₁ (u + v)) =
            mapBalancedTensor φ (LinearMap.lsmul U N₁ u) +
              mapBalancedTensor φ (LinearMap.lsmul U N₁ v) := by
          apply bt_addHom_ext
          intro b n
          simp [mapBalancedTensor_btMk, btMk_add_right]
        exact DFunLike.congr_fun h x
      zero_smul := fun x => by
        have h : mapBalancedTensor φ (LinearMap.lsmul U N₁ 0) = 0 := by
          apply bt_addHom_ext
          intro b n
          simp [mapBalancedTensor_btMk, btMk_zero_right]
        exact DFunLike.congr_fun h x }
  let bilin : B →ₗ[U] N₁ →ₗ[U] BalancedTensor φ N₁ :=
    { toFun := fun b =>
        { toFun := fun n => btMk φ b n
          map_add' := fun n₁ n₂ => btMk_add_right φ b n₁ n₂
          map_smul' := fun u n => by
            change btMk φ b (u • n) = mapBalancedTensor φ (LinearMap.lsmul U N₁ u) (btMk φ b n)
            rw [mapBalancedTensor_btMk]
            rfl }
      map_add' := fun b₁ b₂ => by
        ext n
        exact btMk_add_left φ b₁ b₂ n
      map_smul' := fun u b => by
        ext n
        change btMk φ (u • b) n = mapBalancedTensor φ (LinearMap.lsmul U N₁ u) (btMk φ b n)
        rw [hsmul u b, btMk_bal, mapBalancedTensor_btMk]
        rfl }
  let ofTP : TensorProduct U B N₁ →+ BalancedTensor φ N₁ :=
    (TensorProduct.lift bilin).toAddMonoidHom
  have hleft : ofTP.comp (toTP N₁) = AddMonoidHom.id _ := by
    apply bt_addHom_ext
    intro b n
    simp [ofTP, toTP, btLift_btMk, bilin]
  have htoTP_inj : Function.Injective (toTP N₁) := by
    intro x y hxy
    have := congrArg ofTP hxy
    have hx := DFunLike.congr_fun hleft x
    have hy := DFunLike.congr_fun hleft y
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hx hy
    rw [← hx, ← hy, this]
  have hnat : (toTP N₂).comp (mapBalancedTensor φ f) =
      (LinearMap.lTensor B f).toAddMonoidHom.comp (toTP N₁) := by
    apply bt_addHom_ext
    intro b n
    simp [toTP, mapBalancedTensor_btMk, btLift_btMk]
  intro x y hxy
  apply htoTP_inj
  apply hflat
  have h1 := congrArg (toTP N₂) hxy
  have hx : toTP N₂ (mapBalancedTensor φ f x) = LinearMap.lTensor B f (toTP N₁ x) :=
    DFunLike.congr_fun hnat x
  have hy : toTP N₂ (mapBalancedTensor φ f y) = LinearMap.lTensor B f (toTP N₁ y) :=
    DFunLike.congr_fun hnat y
  rw [← hx, ← hy, h1]

/-! ### Part 2: Counterexample rings U = ℤ[t], T = ℤ[t, t⁻¹], R = ℤ⟨x, t⟩ -/

private abbrev URing : Type := Polynomial ℤ
private abbrev TRing : Type := LaurentPolynomial ℤ
private abbrev RRing : Type := MonoidAlgebra ℤ (FreeMonoid Bool)

private def xWord : FreeMonoid Bool := FreeMonoid.of false
private def tWord : FreeMonoid Bool := FreeMonoid.of true

private noncomputable def xR : RRing := MonoidAlgebra.single xWord 1
private noncomputable def tR : RRing := MonoidAlgebra.single tWord 1

private noncomputable def iT : URing →+* TRing := Polynomial.toLaurent

private noncomputable def iR : URing →+* RRing :=
  (Polynomial.aeval tR).toRingHom

private lemma iT_injective : Function.Injective iT := by
  intro p q hpq
  apply Polynomial.toFinsupp_injective
  have h : AddMonoidAlgebra.mapDomain (Nat.cast : ℕ → ℤ) p.toFinsupp =
      AddMonoidAlgebra.mapDomain (Nat.cast : ℕ → ℤ) q.toFinsupp := by
    simpa [iT, Polynomial.toLaurent_apply] using hpq
  apply AddMonoidAlgebra.ext
  exact Finsupp.mapDomain_injective Nat.cast_injective (congrArg AddMonoidAlgebra.coeff h)

private lemma isRightFlat_iT : IsRightFlat iT := by
  have : Module.Flat URing TRing :=
    IsLocalization.flat TRing (Submonoid.powers (Polynomial.X : URing))
  apply isRightFlat_of_flat iT
  intro u t
  rw [Algebra.smul_def, mul_comm]
  rfl

/-! ### Part 3: Freeness of R as a right U-module and injectivity of iR -/

private def stripHeadTrue : List Bool → ℕ × List Bool
  | true :: l => let p := stripHeadTrue l; (p.1 + 1, p.2)
  | l => (0, l)

private lemma stripHeadTrue_head (l : List Bool) :
    (stripHeadTrue l).2.head? ≠ some true := by
  induction l with
  | nil => simp [stripHeadTrue]
  | cons b l ih =>
    cases b
    · simp [stripHeadTrue]
    · simpa [stripHeadTrue] using ih

private lemma stripHeadTrue_spec (l : List Bool) :
    List.replicate (stripHeadTrue l).1 true ++ (stripHeadTrue l).2 = l := by
  induction l with
  | nil => simp [stripHeadTrue]
  | cons b l ih =>
    cases b
    · simp [stripHeadTrue]
    · simp only [stripHeadTrue, List.replicate_succ, List.cons_append]
      exact congrArg (true :: ·) ih

private lemma stripHeadTrue_replicate_append (n : ℕ) (l : List Bool) (hl : l.head? ≠ some true) :
    stripHeadTrue (List.replicate n true ++ l) = (n, l) := by
  induction n with
  | zero =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases b
      · rfl
      · exfalso; exact hl rfl
  | succ n ih =>
    simp [List.replicate_succ, stripHeadTrue, ih]

private abbrev BaseWord : Type := { l : List Bool // l.head? ≠ some true }

private def wordEquiv : FreeMonoid Bool ≃ BaseWord × ℕ where
  toFun w :=
    let p := stripHeadTrue (FreeMonoid.toList w).reverse
    (⟨p.2, stripHeadTrue_head _⟩, p.1)
  invFun p := FreeMonoid.ofList (p.1.1.reverse ++ List.replicate p.2 true)
  left_inv w := by
    have h := stripHeadTrue_spec (FreeMonoid.toList w).reverse
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_reverse] at hrev
    show FreeMonoid.ofList _ = w
    rw [hrev]
    exact FreeMonoid.ofList_toList w
  right_inv := by
    rintro ⟨⟨l, hl⟩, n⟩
    simp only [FreeMonoid.toList_ofList, List.reverse_append, List.reverse_replicate,
      List.reverse_reverse, stripHeadTrue_replicate_append n l hl]

private lemma tWord_pow_toList (k : ℕ) :
    FreeMonoid.toList (tWord ^ k) = List.replicate k true := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, FreeMonoid.toList_mul, ih, tWord, FreeMonoid.toList_of]
    simp [List.replicate_succ']

private lemma wordEquiv_symm_mul_tWord_pow (b : BaseWord) (n k : ℕ) :
    wordEquiv.symm (b, n) * tWord ^ k = wordEquiv.symm (b, n + k) := by
  apply FreeMonoid.toList.injective
  rw [FreeMonoid.toList_mul, tWord_pow_toList]
  simp only [wordEquiv, Equiv.coe_fn_symm_mk, FreeMonoid.toList_ofList,
    List.append_assoc, ← List.replicate_add]

private lemma tR_pow (k : ℕ) : tR ^ k = MonoidAlgebra.single (tWord ^ k) (1 : ℤ) := by
  induction k with
  | zero =>
    simp [MonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, tR, MonoidAlgebra.single_mul_single, pow_succ, mul_one]

private lemma iR_monomial (n : ℕ) (c : ℤ) :
    iR (Polynomial.monomial n c) = MonoidAlgebra.single (tWord ^ n) c := by
  change Polynomial.aeval tR (Polynomial.monomial n c) = MonoidAlgebra.single (tWord ^ n) c
  rw [Polynomial.aeval_monomial, tR_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private noncomputable def rToFinsupp : RRing →+ (BaseWord →₀ URing) :=
  (Finsupp.liftAddHom fun w =>
    let p := wordEquiv w
    (Finsupp.singleAddHom p.1).comp (Polynomial.monomial p.2).toAddMonoidHom).comp
    (AddMonoidHom.mk' MonoidAlgebra.coeff (fun _ _ => MonoidAlgebra.coeff_add _ _))

private noncomputable def finsuppToR : (BaseWord →₀ URing) →+ RRing :=
  Finsupp.liftAddHom fun b =>
    AddMonoidHom.mk' (fun q : URing =>
      MonoidAlgebra.single (wordEquiv.symm (b, 0)) 1 * iR q)
      (fun q₁ q₂ => by rw [map_add, mul_add])

private lemma rToFinsupp_single (b : BaseWord) (n : ℕ) (c : ℤ) :
    rToFinsupp (MonoidAlgebra.single (wordEquiv.symm (b, n)) c) =
      Finsupp.single b (Polynomial.monomial n c) := by
  simp [rToFinsupp]

private lemma finsuppToR_single (b : BaseWord) (q : URing) :
    finsuppToR (Finsupp.single b q) = MonoidAlgebra.single (wordEquiv.symm (b, 0)) 1 * iR q := by
  simp [finsuppToR]

private lemma finsuppToR_single_monomial (b : BaseWord) (n : ℕ) (c : ℤ) :
    finsuppToR (Finsupp.single b (Polynomial.monomial n c)) =
      MonoidAlgebra.single (wordEquiv.symm (b, n)) c := by
  rw [finsuppToR_single, iR_monomial, MonoidAlgebra.single_mul_single, one_mul,
    wordEquiv_symm_mul_tWord_pow, zero_add]

private lemma rToFinsupp_mul_iR (u : URing) (r : RRing) :
    rToFinsupp (r * iR u) = u • rToFinsupp r := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, mul_add, map_add, ih₁, ih₂, add_smul]
  | monomial k d =>
    induction r using MonoidAlgebra.induction_on with
    | of w =>
      obtain ⟨⟨b, n⟩, rfl⟩ := wordEquiv.symm.surjective w
      change rToFinsupp (MonoidAlgebra.single (wordEquiv.symm (b, n)) 1 *
          iR (Polynomial.monomial k d)) =
        Polynomial.monomial k d •
          rToFinsupp (MonoidAlgebra.single (wordEquiv.symm (b, n)) 1)
      rw [iR_monomial, MonoidAlgebra.single_mul_single, one_mul,
        wordEquiv_symm_mul_tWord_pow, rToFinsupp_single, rToFinsupp_single,
        Finsupp.smul_single, smul_eq_mul, Polynomial.monomial_mul_monomial, mul_one,
        add_comm k n]
    | add r₁ r₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, smul_add, ih₁, ih₂]
    | smul c r ih =>
      rw [smul_mul_assoc, map_zsmul, map_zsmul, ih, smul_comm]

private lemma finsuppToR_smul (u : URing) (x : BaseWord →₀ URing) :
    finsuppToR (u • x) = finsuppToR x * iR u := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [smul_add, map_add, map_add, add_mul, ih₁, ih₂]
  | single b q =>
    rw [Finsupp.smul_single, smul_eq_mul, finsuppToR_single, finsuppToR_single,
      mul_comm u q, map_mul, mul_assoc]

private lemma rToFinsupp_finsuppToR (x : BaseWord →₀ URing) :
    rToFinsupp (finsuppToR x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]
  | single b q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [Finsupp.single_add, map_add, map_add, ih₁, ih₂]
    | monomial n c =>
      rw [finsuppToR_single_monomial, rToFinsupp_single]

private lemma finsuppToR_rToFinsupp (r : RRing) :
    finsuppToR (rToFinsupp r) = r := by
  induction r using MonoidAlgebra.induction_on with
  | of w =>
    obtain ⟨⟨b, n⟩, rfl⟩ := wordEquiv.symm.surjective w
    change finsuppToR (rToFinsupp (MonoidAlgebra.single (wordEquiv.symm (b, n)) 1)) =
      MonoidAlgebra.single (wordEquiv.symm (b, n)) 1
    rw [rToFinsupp_single, finsuppToR_single_monomial]
  | add r₁ r₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]
  | smul c r ih =>
    rw [map_zsmul, map_zsmul, ih]

private lemma iR_injective : Function.Injective iR := by
  intro p q hpq
  have h1 : ∀ u : URing, rToFinsupp (iR u) = Finsupp.single ⟨[], by simp⟩ u := by
    intro u
    have hi : iR u = (1 : RRing) * iR u := (one_mul _).symm
    rw [hi, rToFinsupp_mul_iR]
    have hone : rToFinsupp (1 : RRing) = Finsupp.single ⟨[], by simp⟩ (1 : URing) := by
      have hw : (1 : FreeMonoid Bool) = wordEquiv.symm (⟨[], by simp⟩, 0) := by
        simp [wordEquiv]
      rw [MonoidAlgebra.one_def, hw, rToFinsupp_single]
      simp
    rw [hone, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h := congrArg (fun x => (rToFinsupp x) ⟨[], by simp⟩) hpq
  simpa [h1] using h

private lemma isRightFlat_iR : IsRightFlat iR := by
  let instMod : Module URing RRing :=
    { smul := fun u r => r * iR u
      one_smul := fun r => by show r * iR 1 = r; rw [map_one, mul_one]
      mul_smul := fun u v r => by
        show r * iR (u * v) = r * iR v * iR u
        rw [mul_comm u v, map_mul, mul_assoc]
      smul_zero := fun u => by show (0 : RRing) * iR u = 0; rw [zero_mul]
      smul_add := fun u r₁ r₂ => by
        show (r₁ + r₂) * iR u = r₁ * iR u + r₂ * iR u
        exact add_mul r₁ r₂ (iR u)
      add_smul := fun u v r => by
        show r * iR (u + v) = r * iR u + r * iR v
        rw [map_add, mul_add]
      zero_smul := fun r => by show r * iR 0 = 0; rw [map_zero, mul_zero] }
  let e : RRing ≃ₗ[URing] (BaseWord →₀ URing) :=
    LinearEquiv.ofLinearMap
      { toFun := rToFinsupp
        map_add' := rToFinsupp.map_add
        map_smul' := fun u r => rToFinsupp_mul_iR u r }
      { toFun := finsuppToR
        map_add' := finsuppToR.map_add
        map_smul' := fun u x => finsuppToR_smul u x }
      (LinearMap.ext rToFinsupp_finsuppToR)
      (LinearMap.ext finsuppToR_rToFinsupp)
  have : Module.Flat URing (BaseWord →₀ URing) := Module.Flat.of_free
  have : Module.Flat URing RRing := Module.Flat.of_linearEquiv e
  exact isRightFlat_of_flat iR (fun _ _ => rfl)

/-! ### Part 4: The pushout P is nontrivial and not flat as a right R-module -/

private lemma mul_xR_coeff (r : RRing) (w : FreeMonoid Bool) :
    (r * xR).coeff (w * xWord) = r.coeff w := by
  rw [xR, MonoidAlgebra.coeff_mul_single_eq_coeff_mul w]
  · simp
  · intro a _
    constructor
    · intro h
      have hl := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul] at hl
      exact FreeMonoid.toList.injective (List.append_inj_left' hl rfl)
    · rintro rfl; rfl

private lemma mul_tR_coeff (r : RRing) (w : FreeMonoid Bool) :
    (r * tR).coeff (w * tWord) = r.coeff w := by
  rw [tR, MonoidAlgebra.coeff_mul_single_eq_coeff_mul w]
  · simp
  · intro a _
    constructor
    · intro h
      have hl := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul] at hl
      exact FreeMonoid.toList.injective (List.append_inj_left' hl rfl)
    · rintro rfl; rfl

private lemma mul_xR_coeff_tWord (r : RRing) (w : FreeMonoid Bool) :
    (r * xR).coeff (w * tWord) = 0 := by
  classical
  have hmem : ∀ a : FreeMonoid Bool, a * xWord ≠ w * tWord := by
    intro a ha
    have hl := congrArg (fun z => (FreeMonoid.toList z).getLast?) ha
    simp [FreeMonoid.toList_mul, tWord, xWord] at hl
  rw [xR, MonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  dsimp only
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp [hmem a]

private lemma mul_tR_coeff_xWord (r : RRing) (w : FreeMonoid Bool) :
    (r * tR).coeff (w * xWord) = 0 := by
  classical
  have hmem : ∀ a : FreeMonoid Bool, a * tWord ≠ w * xWord := by
    intro a ha
    have hl := congrArg (fun z => (FreeMonoid.toList z).getLast?) ha
    simp [FreeMonoid.toList_mul, tWord, xWord] at hl
  rw [tR, MonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  dsimp only
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp [hmem a]

private noncomputable def phiMap : (RRing × RRing) →ₗ[RRing] RRing where
  toFun p := p.1 * xR + p.2 * tR
  map_add' p q := by simp [add_mul]; abel
  map_smul' s p := by simp [mul_add, mul_assoc]

private lemma phiMap_injective : Function.Injective phiMap := by
  intro ⟨r₁, r₂⟩ ⟨s₁, s₂⟩ h
  have hsub : (r₁ - s₁) * xR + (r₂ - s₂) * tR = 0 := by
    have : phiMap (r₁, r₂) - phiMap (s₁, s₂) = 0 := sub_eq_zero.mpr h
    simpa [phiMap, sub_mul, add_sub_add_comm] using this
  have hr1 : r₁ - s₁ = 0 := by
    apply MonoidAlgebra.ext
    ext w
    have hw := congrArg (fun f : RRing => f.coeff (w * xWord)) hsub
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, mul_xR_coeff, mul_tR_coeff_xWord, add_zero] at hw
    exact hw
  have hr2 : r₂ - s₂ = 0 := by
    apply MonoidAlgebra.ext
    ext w
    have hw := congrArg (fun f : RRing => f.coeff (w * tWord)) hsub
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, mul_xR_coeff_tWord, mul_tR_coeff, zero_add] at hw
    exact hw
  exact Prod.ext (sub_eq_zero.mp hr1) (sub_eq_zero.mp hr2)

private noncomputable def fToInt : RRing →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (FreeMonoid Bool)
    (FreeMonoid.lift (fun b : Bool => if b then (1 : ℤ) else 0))).toRingHom

private noncomputable def gToInt : TRing →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom

private lemma fToInt_comp_iR_eq_gToInt_comp_iT :
    fToInt.comp iR = gToInt.comp iT := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [fToInt, gToInt, iR, iT]
  · have hL : fToInt (iR Polynomial.X) = 1 := by
      change (MonoidAlgebra.lift ℤ ℤ (FreeMonoid Bool)
        (FreeMonoid.lift (fun b : Bool => if b then (1 : ℤ) else 0)))
        (Polynomial.aeval tR Polynomial.X) = 1
      rw [Polynomial.aeval_X]
      change (MonoidAlgebra.lift ℤ ℤ (FreeMonoid Bool)
        (FreeMonoid.lift (fun b : Bool => if b then (1 : ℤ) else 0)))
        (MonoidAlgebra.of ℤ (FreeMonoid Bool) tWord) = 1
      rw [MonoidAlgebra.lift_of]
      simp [tWord]
    have hR : gToInt (iT Polynomial.X) = 1 := by
      rw [iT, Polynomial.toLaurent_X]
      change (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ))
        (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) = 1
      rw [AddMonoidAlgebra.lift_single]
      simp
    simp only [RingHom.comp_apply, hL, hR]

end MO249865Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249865.main) := by
  intro H
  let P_obj : RingCat.{0} :=
    CategoryTheory.Limits.pushout
      (RingCat.ofHom MO249865Proof.iR) (RingCat.ofHom MO249865Proof.iT)
  let jR : MO249865Proof.RRing →+* P_obj :=
    (CategoryTheory.Limits.pushout.inl
      (RingCat.ofHom MO249865Proof.iR) (RingCat.ofHom MO249865Proof.iT)).hom
  let jT : MO249865Proof.TRing →+* P_obj :=
    (CategoryTheory.Limits.pushout.inr
      (RingCat.ofHom MO249865Proof.iR) (RingCat.ofHom MO249865Proof.iT)).hom
  have hpo : CategoryTheory.IsPushout
      (RingCat.ofHom MO249865Proof.iR) (RingCat.ofHom MO249865Proof.iT)
      (RingCat.ofHom jR) (RingCat.ofHom jT) :=
    CategoryTheory.IsPushout.of_hasPushout
      (RingCat.ofHom MO249865Proof.iR) (RingCat.ofHom MO249865Proof.iT)
  have hflat : IsRightFlat jR :=
    H MO249865Proof.URing MO249865Proof.RRing MO249865Proof.TRing P_obj
      MO249865Proof.iR MO249865Proof.iT jR jT
      MO249865Proof.iR_injective MO249865Proof.iT_injective
      MO249865Proof.isRightFlat_iR MO249865Proof.isRightFlat_iT hpo
  have hinj : Function.Injective (mapBalancedTensor jR MO249865Proof.phiMap) :=
    hflat (MO249865Proof.RRing × MO249865Proof.RRing) MO249865Proof.RRing
      MO249865Proof.phiMap MO249865Proof.phiMap_injective
  have hcomm : jR MO249865Proof.tR = jT (LaurentPolynomial.T 1) := by
    have hcond := CategoryTheory.Limits.pushout.condition
      (f := RingCat.ofHom MO249865Proof.iR) (g := RingCat.ofHom MO249865Proof.iT)
    have hX := congrArg (fun f => f.hom Polynomial.X) hcond
    change jR (MO249865Proof.iR Polynomial.X) = jT (MO249865Proof.iT Polynomial.X) at hX
    have hiRX : MO249865Proof.iR Polynomial.X = MO249865Proof.tR := Polynomial.aeval_X _
    rw [hiRX, MO249865Proof.iT, Polynomial.toLaurent_X] at hX
    exact hX
  have hinv : jT (LaurentPolynomial.T (-1)) * jR MO249865Proof.tR = 1 := by
    rw [hcomm, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      map_one]
  let ξ : BalancedTensor jR (MO249865Proof.RRing × MO249865Proof.RRing) :=
    MO249865Proof.btMk jR 1 (1, 0) +
      MO249865Proof.btMk jR (-(jR MO249865Proof.xR * jT (LaurentPolynomial.T (-1)))) (0, 1)
  have hmap : mapBalancedTensor jR MO249865Proof.phiMap ξ = 0 := by
    simp only [ξ, map_add, MO249865Proof.mapBalancedTensor_btMk, MO249865Proof.phiMap,
      LinearMap.coe_mk, AddHom.coe_mk, one_mul, zero_mul, add_zero, zero_add]
    have h1 : MO249865Proof.btMk jR (1 : P_obj) MO249865Proof.xR =
        MO249865Proof.btMk jR (jR MO249865Proof.xR) (1 : MO249865Proof.RRing) := by
      have := MO249865Proof.btMk_bal jR (1 : P_obj) MO249865Proof.xR (1 : MO249865Proof.RRing)
      simpa using this.symm
    have h2 : MO249865Proof.btMk jR (-(jR MO249865Proof.xR * jT (LaurentPolynomial.T (-1))))
          MO249865Proof.tR =
        MO249865Proof.btMk jR (-(jR MO249865Proof.xR)) (1 : MO249865Proof.RRing) := by
      have := MO249865Proof.btMk_bal jR
        (-(jR MO249865Proof.xR * jT (LaurentPolynomial.T (-1))))
        MO249865Proof.tR (1 : MO249865Proof.RRing)
      rw [smul_eq_mul, mul_one] at this
      rw [← this, neg_mul, mul_assoc, hinv, mul_one]
    rw [h1, h2, ← MO249865Proof.btMk_add_left, add_neg_cancel, MO249865Proof.btMk_zero_left]
  have hxi0 : ξ = 0 := hinj (by rw [hmap, map_zero])
  let proj : BalancedTensor jR (MO249865Proof.RRing × MO249865Proof.RRing) →+ P_obj :=
    MO249865Proof.btLift jR (fun p q => p * jR q.1)
      (fun p₁ p₂ q => add_mul p₁ p₂ (jR q.1))
      (fun p q₁ q₂ => by simp [mul_add])
      (fun p r q => by simp [mul_assoc])
  have h10 : (1 : P_obj) = 0 := by
    have h := congrArg proj hxi0
    simp only [ξ, proj, map_add, map_zero, MO249865Proof.btLift_btMk, map_one, map_zero,
      mul_one, mul_zero, add_zero] at h
    exact h
  have hdesc_eq :
      RingCat.ofHom MO249865Proof.iR ≫ RingCat.ofHom MO249865Proof.fToInt =
        RingCat.ofHom MO249865Proof.iT ≫ RingCat.ofHom MO249865Proof.gToInt :=
    RingCat.hom_ext MO249865Proof.fToInt_comp_iR_eq_gToInt_comp_iT
  let hZ : P_obj →+* ℤ :=
    (CategoryTheory.Limits.pushout.desc
      (RingCat.ofHom MO249865Proof.fToInt) (RingCat.ofHom MO249865Proof.gToInt) hdesc_eq).hom
  have hone : (1 : ℤ) = 0 := by
    have := congrArg hZ h10
    simp at this
  exact one_ne_zero hone
