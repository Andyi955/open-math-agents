import OMAStatements.S_mo_314269

/-!
# Disproof of MathOverflow #314269

We refute the statement over `k = ℚ` using the 1-object DG functor
`F : C → D` induced by the evaluation algebra surjection `ev_0 : ℚ[X] ↠ ℚ` (`X ↦ 0`),
with both `ℚ[X]` and `ℚ` concentrated in degree `0` with zero differential.

1. `F` is bijective on objects, surjective on every Hom-module, and lifts contractions
   (since `D` has no contractions: `d(r) = 0 ≠ 1`).
2. Contractions fail to lift along `pre-tr(F)`: the twisted complex
   `Cone(1 + X : ★ → ★)` in `pre-tr(C)` maps to `Cone(1 : ★ → ★)` in `pre-tr(D)`,
   which is contractible, whereas `Cone(1 + X)` has no contraction because `1 + X`
   is not invertible in `ℚ[X]`.
3. Contractions fail to lift along `F_* : Mod C → Mod D`: the right DG `C`-module
   `M = Cone(1 + X : ℚ[X] → ℚ[X])` satisfies that `F_*(M) = M ⊗_{ℚ[X]} ℚ` is contractible,
   whereas `M` has no contraction because `(1 + X) * p = 1` has no solution in `ℚ[X]`.
-/

open scoped TensorProduct

namespace MO314269Disproof

open OMA.S_mo_314269

/-- Grading of a `ℚ`-module concentrated in degree `0`. -/
private def degZeroGrade (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℤ) : Submodule ℚ V :=
  if n = 0 then ⊤ else ⊥

/-- Direct sum decomposition for a `ℚ`-module concentrated in degree `0`. -/
private noncomputable abbrev degZeroDecomp (V : Type) [AddCommGroup V] [Module ℚ V] :
    DirectSum.Decomposition (degZeroGrade V) where
  decompose' v := DirectSum.of (fun n => degZeroGrade V n) 0 ⟨v, by simp [degZeroGrade]⟩
  left_inv v := by simp
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      exact (DirectSum.of (fun n => degZeroGrade V n) 0).map_zero
    | add a b ha hb =>
      dsimp only at ha hb ⊢
      rw [map_add]
      have hsub : (⟨DirectSum.coeAddMonoidHom (degZeroGrade V) a +
            DirectSum.coeAddMonoidHom (degZeroGrade V) b, by simp [degZeroGrade]⟩ :
            degZeroGrade V 0) =
          ⟨DirectSum.coeAddMonoidHom (degZeroGrade V) a, by simp [degZeroGrade]⟩ +
          ⟨DirectSum.coeAddMonoidHom (degZeroGrade V) b, by simp [degZeroGrade]⟩ := rfl
      rw [hsub, map_add, ha, hb]
    | of n y =>
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hn : n = 0
      · subst hn; rfl
      · have hy : y.1 = 0 := by simpa [degZeroGrade, hn] using y.2
        have hy0 : y = 0 := Subtype.ext hy
        subst hy0
        change DirectSum.of (fun n => degZeroGrade V n) 0 0 =
          DirectSum.of (fun n => degZeroGrade V n) n 0
        simp

/-- The 1-object DG category `C` corresponding to `ℚ[X]` concentrated in degree `0`. -/
private noncomputable abbrev catC : DGCategory.{0} ℚ where
  Obj := Unit
  Hom _ _ := Polynomial ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  grade _ _ := degZeroGrade (Polynomial ℚ)
  decomp _ _ := degZeroDecomp (Polynomial ℚ)
  comp := LinearMap.mul ℚ (Polynomial ℚ)
  id _ := 1
  comp_assoc h g f := mul_assoc h g f
  id_comp f := one_mul f
  comp_id f := mul_one f
  id_mem_grade _ := by simp [degZeroGrade]
  comp_mem_grade {X Y Z p q g f} hg hf := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp; subst hq; simp [degZeroGrade]
      · have hf0 : f = 0 := by simpa [degZeroGrade, hq] using hf
        simp [hf0]
    · have hg0 : g = 0 := by simpa [degZeroGrade, hp] using hg
      simp [hg0]
  d := 0
  d_sq _ := rfl
  d_mem_grade _ := by simp
  d_comp _ _ := by simp

/-- The 1-object DG category `D` corresponding to `ℚ` concentrated in degree `0`. -/
private noncomputable abbrev catD : DGCategory.{0} ℚ where
  Obj := Unit
  Hom _ _ := ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  grade _ _ := degZeroGrade ℚ
  decomp _ _ := degZeroDecomp ℚ
  comp := LinearMap.mul ℚ ℚ
  id _ := 1
  comp_assoc h g f := mul_assoc h g f
  id_comp f := one_mul f
  comp_id f := mul_one f
  id_mem_grade _ := by simp [degZeroGrade]
  comp_mem_grade {X Y Z p q g f} hg hf := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp; subst hq; simp [degZeroGrade]
      · have hf0 : f = 0 := by simpa [degZeroGrade, hq] using hf
        simp [hf0]
    · have hg0 : g = 0 := by simpa [degZeroGrade, hp] using hg
      simp [hg0]
  d := 0
  d_sq _ := rfl
  d_mem_grade _ := by simp
  d_comp _ _ := by simp

/-- The DG functor `F : C → D` induced by evaluation at `0`, `ev_0 : ℚ[X] ↠ ℚ`. -/
private noncomputable def functorF : DGFunctor catC catD where
  obj _ := ()
  map _ _ := (Polynomial.aeval (0 : ℚ)).toLinearMap
  map_id _ := by
    change Polynomial.aeval (0 : ℚ) 1 = 1
    simp
  map_comp {X Y Z} g f := by
    dsimp only [catC, catD] at g f ⊢
    change Polynomial.aeval (0 : ℚ) (g * f) =
      Polynomial.aeval (0 : ℚ) g * Polynomial.aeval (0 : ℚ) f
    exact map_mul (Polynomial.aeval (0 : ℚ)) g f
  map_mem_grade {X Y p f} hf := by
    by_cases hp : p = 0
    · subst hp; exact trivial
    · have hf0 : f = 0 := by simpa [degZeroGrade, hp] using hf
      rw [hf0, map_zero]
      exact Submodule.zero_mem _
  map_d {X Y} _ := map_zero _

private lemma functorF_surj_obj : Function.Surjective functorF.obj :=
  fun () => ⟨(), rfl⟩

private lemma functorF_surj_map (X Y : catC.Obj) : Function.Surjective (functorF.map X Y) := by
  intro q
  dsimp only [functorF, catC, catD] at q ⊢
  exact ⟨Polynomial.C q, by change Polynomial.aeval (0 : ℚ) (Polynomial.C q) = q; simp⟩

private lemma functorF_lifts_contractions : LiftsContractions functorF := by
  intro X r hr
  have h01 : (0 : ℚ) = 1 := hr.2
  exact absurd h01 zero_ne_one

private lemma koszulSign_neg_one : koszulSign ℚ (-1) = -1 := by
  unfold koszulSign
  norm_num

/-! ### Failure of contraction lifting along `pre-tr(F)` -/

/-- The twisted complex `Cone(1 + X : ★ → ★)` in `pre-tr(C)`. -/
private noncomputable abbrev coneObj : PreTrObj catC where
  m := 2
  obj _ := ()
  shift i := if i = 0 then 1 else 0
  twist j i := show Polynomial ℚ from if j = 1 ∧ i = 0 then 1 + Polynomial.X else 0
  twist_strict j i h := by
    fin_cases j <;> fin_cases i <;> simp_all
  twist_grade j i := by
    fin_cases j <;> fin_cases i <;> first | exact trivial | exact Submodule.zero_mem _
  maurer_cartan j i := by
    fin_cases j <;> fin_cases i <;> simp

/-- Formula for `preTrD` on a homogeneous degree `(-1)` endomorphism. -/
private lemma preTrD_of_neg_one {C : DGCategory.{0} ℚ} (X : PreTrObj C)
    (r : PreTrHom X X) (hr : r ∈ preTrGrade X X (-1)) :
    preTrD r = preTrD0 r + preTrComp X.twist r + preTrComp r X.twist := by
  have hpar : parityMap (preTrGrade X X) r = (-1 : ℚ) • r := by
    simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (preTrGrade X X) hr,
      ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype,
      koszulSign_neg_one]
  change preTrD0 r + preTrComp X.twist r - preTrComp (parityMap (preTrGrade X X) r) X.twist = _
  rw [hpar, map_smul, LinearMap.smul_apply, neg_one_smul, sub_neg_eq_add]

/-- Explicit contraction of `pre-tr(F)(Cone(1 + X)) = Cone(1 : ★ → ★)` in `pre-tr(D)`. -/
private def rCone : PreTrHom (preTrFunctorObj functorF coneObj) (preTrFunctorObj functorF coneObj) :=
  fun (j i : Fin 2) => show ℚ from if j = 0 ∧ i = 1 then 1 else 0

private lemma rCone_is_contraction :
    IsContraction (PreTr catD) (preTrFunctorObj functorF coneObj) rCone := by
  have hmem : rCone ∈ preTrGrade (preTrFunctorObj functorF coneObj)
      (preTrFunctorObj functorF coneObj) (-1) := by
    intro j i
    fin_cases j <;> fin_cases i <;> first | exact trivial | exact Submodule.zero_mem _
  refine ⟨hmem, ?_⟩
  change preTrD rCone = preTrId (preTrFunctorObj functorF coneObj)
  rw [preTrD_of_neg_one _ rCone hmem]
  have hfin : ∀ j i : Fin 2,
      (preTrD0 rCone + preTrComp (preTrFunctorObj functorF coneObj).twist rCone +
        preTrComp rCone (preTrFunctorObj functorF coneObj).twist) j i =
      preTrId (preTrFunctorObj functorF coneObj) j i := by
    intro j i
    change koszulSign ℚ ((preTrFunctorObj functorF coneObj).shift j) • catD.d (rCone j i) +
        (∑ l : Fin 2, catD.comp ((preTrFunctorObj functorF coneObj).twist j l) (rCone l i)) +
        (∑ l : Fin 2, catD.comp (rCone j l) ((preTrFunctorObj functorF coneObj).twist l i)) =
      preTrId (preTrFunctorObj functorF coneObj) j i
    fin_cases j <;> fin_cases i <;>
      simp [preTrId, preTrFunctorObj, functorF, rCone]
  exact funext₂ hfin

private lemma not_lifts_preTr : ¬ LiftsContractions (preTrFunctor functorF) := by
  intro hLift
  rcases hLift coneObj rCone rCone_is_contraction with ⟨r', ⟨hr'mem, hr'd⟩, _⟩
  let r : PreTrHom coneObj coneObj := r'
  have hrmem : r ∈ preTrGrade coneObj coneObj (-1) := hr'mem
  have hrd : preTrD r = preTrId coneObj := hr'd
  rw [preTrD_of_neg_one coneObj r hrmem] at hrd
  have h00 := congrFun (congrFun hrd (0 : Fin 2)) (0 : Fin 2)
  let p : Polynomial ℚ := r (0 : Fin 2) (1 : Fin 2)
  have hmul : p * (1 + Polynomial.X) = 1 := by
    simpa [p, preTrD0, preTrComp, preTrId, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.sum_univ_two] using h00
  have hev := congrArg (Polynomial.eval (-1 : ℚ)) hmul
  norm_num [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at hev

/-! ### Failure of contraction lifting along `F_* : Mod C → Mod D` -/

/-- Grading on `ℚ[X] × ℚ[X]` placing the first factor in degree `-1` and the second in degree `0`. -/
private noncomputable def coneModGrade (n : ℤ) : Submodule ℚ (Polynomial ℚ × Polynomial ℚ) :=
  if n = -1 then LinearMap.ker (LinearMap.snd ℚ (Polynomial ℚ) (Polynomial ℚ))
  else if n = 0 then LinearMap.ker (LinearMap.fst ℚ (Polynomial ℚ) (Polynomial ℚ))
  else ⊥

/-- Direct sum decomposition for `coneModGrade`. -/
private noncomputable abbrev coneModDecomp : DirectSum.Decomposition coneModGrade where
  decompose' p :=
    DirectSum.of (fun n => coneModGrade n) (-1) ⟨(p.1, 0), by simp [coneModGrade]⟩ +
    DirectSum.of (fun n => coneModGrade n) 0 ⟨(0, p.2), by simp [coneModGrade]⟩
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      change DirectSum.of (fun n => coneModGrade n) (-1) 0 +
        DirectSum.of (fun n => coneModGrade n) 0 0 = 0
      simp
    | add a b ha hb =>
      dsimp only at ha hb ⊢
      rw [map_add]
      have h1 : (⟨((DirectSum.coeAddMonoidHom coneModGrade a +
            DirectSum.coeAddMonoidHom coneModGrade b).1, 0), by simp [coneModGrade]⟩ :
            coneModGrade (-1)) =
          ⟨((DirectSum.coeAddMonoidHom coneModGrade a).1, 0), by simp [coneModGrade]⟩ +
          ⟨((DirectSum.coeAddMonoidHom coneModGrade b).1, 0), by simp [coneModGrade]⟩ := by
        apply Subtype.ext; exact Prod.ext rfl (by simp)
      have h2 : (⟨(0, (DirectSum.coeAddMonoidHom coneModGrade a +
            DirectSum.coeAddMonoidHom coneModGrade b).2), by simp [coneModGrade]⟩ :
            coneModGrade 0) =
          ⟨(0, (DirectSum.coeAddMonoidHom coneModGrade a).2), by simp [coneModGrade]⟩ +
          ⟨(0, (DirectSum.coeAddMonoidHom coneModGrade b).2), by simp [coneModGrade]⟩ := by
        apply Subtype.ext; exact Prod.ext (by simp) rfl
      rw [h1, h2, map_add, map_add]
      calc
        DirectSum.of (fun n => coneModGrade n) (-1)
              ⟨((DirectSum.coeAddMonoidHom coneModGrade a).1, 0), by simp [coneModGrade]⟩ +
            DirectSum.of (fun n => coneModGrade n) (-1)
              ⟨((DirectSum.coeAddMonoidHom coneModGrade b).1, 0), by simp [coneModGrade]⟩ +
            (DirectSum.of (fun n => coneModGrade n) 0
              ⟨(0, (DirectSum.coeAddMonoidHom coneModGrade a).2), by simp [coneModGrade]⟩ +
            DirectSum.of (fun n => coneModGrade n) 0
              ⟨(0, (DirectSum.coeAddMonoidHom coneModGrade b).2), by simp [coneModGrade]⟩)
            = (DirectSum.of (fun n => coneModGrade n) (-1)
                ⟨((DirectSum.coeAddMonoidHom coneModGrade a).1, 0), by simp [coneModGrade]⟩ +
              DirectSum.of (fun n => coneModGrade n) 0
                ⟨(0, (DirectSum.coeAddMonoidHom coneModGrade a).2), by simp [coneModGrade]⟩) +
              (DirectSum.of (fun n => coneModGrade n) (-1)
                ⟨((DirectSum.coeAddMonoidHom coneModGrade b).1, 0), by simp [coneModGrade]⟩ +
              DirectSum.of (fun n => coneModGrade n) 0
                ⟨(0, (DirectSum.coeAddMonoidHom coneModGrade b).2), by simp [coneModGrade]⟩) := by
          abel
        _ = a + b := by rw [ha, hb]
    | of n y =>
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases h1 : n = -1
      · subst h1
        have hy2 : y.1.2 = 0 := by simpa [coneModGrade] using y.2
        have hzero : (⟨(0, y.1.2), by simp [coneModGrade]⟩ : coneModGrade 0) = 0 :=
          Subtype.ext (Prod.ext rfl hy2)
        have hfst : (⟨(y.1.1, 0), by simp [coneModGrade]⟩ : coneModGrade (-1)) = y :=
          Subtype.ext (Prod.ext rfl hy2.symm)
        rw [hzero, hfst, map_zero, add_zero]
      · by_cases h0 : n = 0
        · subst h0
          have hy1 : y.1.1 = 0 := by simpa [coneModGrade] using y.2
          have hzero : (⟨(y.1.1, 0), by simp [coneModGrade]⟩ : coneModGrade (-1)) = 0 :=
            Subtype.ext (Prod.ext hy1 rfl)
          have hsnd : (⟨(0, y.1.2), by simp [coneModGrade]⟩ : coneModGrade 0) = y :=
            Subtype.ext (Prod.ext hy1.symm rfl)
          rw [hzero, hsnd, map_zero, zero_add]
        · have hy : y.1 = 0 := by simpa [coneModGrade, h1, h0] using y.2
          have hy0 : y = 0 := Subtype.ext hy
          subst hy0
          change DirectSum.of (fun n => coneModGrade n) (-1) 0 +
            DirectSum.of (fun n => coneModGrade n) 0 0 =
            DirectSum.of (fun n => coneModGrade n) n 0
          simp

/-- The right DG `C`-module `M = Cone(1 + X : ℚ[X] → ℚ[X])`. -/
private noncomputable abbrev coneMod : DGModObj catC where
  val _ := Polynomial ℚ × Polynomial ℚ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  grade _ := coneModGrade
  decomp _ := coneModDecomp
  d _ :=
    { toFun := fun p => (0, (1 + Polynomial.X) * p.1)
      map_add' := fun p q => Prod.ext (by simp) (by simp [mul_add])
      map_smul' := fun c p => Prod.ext (by simp) (by simp) }
  d_sq _ p := by simp
  d_mem_grade {X q m} hm := by
    by_cases h1 : q = -1
    · subst h1
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0]
      simp [coneModGrade]
    · by_cases h0 : q = 0
      · subst h0
        have hm1 : m.1 = 0 := by simpa [coneModGrade] using hm
        simp [coneModGrade, hm1]
      · have hm0 : m = 0 := by simpa [coneModGrade, h1, h0] using hm
        subst hm0
        rw [map_zero]
        exact Submodule.zero_mem _
  act :=
    { toFun := fun p =>
        { toFun := fun f =>
            let f' : Polynomial ℚ := f
            (p.1 * f', p.2 * f')
          map_add' := fun f g =>
            let f' : Polynomial ℚ := f
            let g' : Polynomial ℚ := g
            Prod.ext (mul_add p.1 f' g') (mul_add p.2 f' g')
          map_smul' := fun c f =>
            let f' : Polynomial ℚ := f
            Prod.ext (mul_smul_comm c p.1 f') (mul_smul_comm c p.2 f') }
      map_add' := fun p q => by
        apply LinearMap.ext; intro f
        let f' : Polynomial ℚ := f
        exact Prod.ext (add_mul p.1 q.1 f') (add_mul p.2 q.2 f')
      map_smul' := fun c p => by
        apply LinearMap.ext; intro f
        let f' : Polynomial ℚ := f
        exact Prod.ext (smul_mul_assoc c p.1 f') (smul_mul_assoc c p.2 f') }
  act_id p := Prod.ext (mul_one _) (mul_one _)
  act_comp p g f :=
    let g' : Polynomial ℚ := g
    let f' : Polynomial ℚ := f
    Prod.ext (mul_assoc p.1 g' f') (mul_assoc p.2 g' f')
  act_mem_grade {X Y q p m f} hm hf := by
    let f' : Polynomial ℚ := f
    by_cases hp : p = 0
    · subst hp
      rw [add_zero]
      by_cases h1 : q = -1
      · subst h1
        have hm2 : m.2 = 0 := by simpa [coneModGrade] using hm
        change (m.1 * f', m.2 * f') ∈ coneModGrade (-1)
        simp [coneModGrade, hm2]
      · by_cases h0 : q = 0
        · subst h0
          have hm1 : m.1 = 0 := by simpa [coneModGrade] using hm
          change (m.1 * f', m.2 * f') ∈ coneModGrade 0
          simp [coneModGrade, hm1]
        · have hm0 : m = 0 := by simpa [coneModGrade, h1, h0] using hm
          subst hm0
          change (0 * f', 0 * f') ∈ coneModGrade q
          rw [zero_mul]
          exact Submodule.zero_mem _
    · have hf0 : f = 0 := by simpa [degZeroGrade, hp] using hf
      change (m.1 * f', m.2 * f') ∈ coneModGrade (q + p)
      have hf0' : f' = 0 := hf0
      rw [hf0', mul_zero, mul_zero]
      exact Submodule.zero_mem _
  d_act {X Y q m} _ f := by
    exact Prod.ext (by simp) (by simp [mul_assoc])

/-- Raw degree `(-1)` homotopy operator on `IndRaw functorF coneMod Y`, sending
`((a, b) ⊗ c) ↦ ((b, 0) ⊗ c)`. -/
private noncomputable def rModRaw (Y : catD.Obj) :
    IndRaw functorF coneMod Y →ₗ[ℚ] IndRaw functorF coneMod Y :=
  letI := Classical.decEq catC.Obj
  DirectSum.toModule ℚ catC.Obj (IndRaw functorF coneMod Y) fun X =>
    (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X).comp
      (TensorProduct.lift
        (show coneMod.val X →ₗ[ℚ] catD.Hom Y (functorF.obj X) →ₗ[ℚ]
            (coneMod.val X ⊗[ℚ] catD.Hom Y (functorF.obj X)) from
          { toFun := fun p =>
              let p' : Polynomial ℚ × Polynomial ℚ := p
              { toFun := fun c =>
                  ((p'.2, (0 : Polynomial ℚ)) : coneMod.val X) ⊗ₜ[ℚ] c
                map_add' := fun c₁ c₂ => TensorProduct.tmul_add _ c₁ c₂
                map_smul' := fun r c => TensorProduct.tmul_smul r _ c }
            map_add' := fun p q => by
              apply LinearMap.ext; intro c
              let p' : Polynomial ℚ × Polynomial ℚ := p
              let q' : Polynomial ℚ × Polynomial ℚ := q
              change ((p'.2 + q'.2, (0 : Polynomial ℚ)) : coneMod.val X) ⊗ₜ[ℚ] c =
                ((p'.2, (0 : Polynomial ℚ)) : coneMod.val X) ⊗ₜ[ℚ] c +
                ((q'.2, (0 : Polynomial ℚ)) : coneMod.val X) ⊗ₜ[ℚ] c
              rw [← TensorProduct.add_tmul]
              congr 1
              exact Prod.ext rfl (by simp)
            map_smul' := fun r p => by
              apply LinearMap.ext; intro c
              let p' : Polynomial ℚ × Polynomial ℚ := p
              change ((r • p'.2, (0 : Polynomial ℚ)) : coneMod.val X) ⊗ₜ[ℚ] c =
                r • (((p'.2, (0 : Polynomial ℚ)) : coneMod.val X) ⊗ₜ[ℚ] c)
              rw [TensorProduct.smul_tmul']
              congr 1
              exact Prod.ext rfl (by simp) }))

/-- Descended degree `(-1)` homotopy map on `IndVal functorF coneMod Y`. -/
private noncomputable def rModVal (Y : catD.Obj) :
    IndVal functorF coneMod Y →ₗ[ℚ] IndVal functorF coneMod Y :=
  Submodule.mapQ (balSubmodule functorF coneMod Y) (balSubmodule functorF coneMod Y) (rModRaw Y) (by
    let _ := Classical.decEq catC.Obj
    unfold balSubmodule
    rw [Submodule.span_le]
    rintro z ⟨X, X', q, p, r, m, f, g, hm, hf, hg, rfl⟩
    change rModRaw Y _ ∈ balSubmodule functorF coneMod Y
    simp only [rModRaw, map_sub, DirectSum.toModule_lof, LinearMap.comp_apply,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hq : q = 0
    · subst hq
      have hm' : (m.2, (0 : Polynomial ℚ)) ∈ coneMod.grade X' (-1) := by
        simp [coneModGrade]
      have hact : coneMod.act (X := X) (Y := X') (m.2, (0 : Polynomial ℚ)) f =
          (m.2 * f, (0 : Polynomial ℚ)) :=
        Prod.ext rfl (zero_mul f)
      rw [← hact]
      exact Submodule.subset_span
        ⟨X, X', -1, p, r, (m.2, 0), f, g, hm', hf, hg, rfl⟩
    · have hm2 : m.2 = 0 := by
        by_cases h1 : q = -1
        · subst h1; simpa [coneModGrade] using hm
        · have hm0 : m = 0 := by simpa [coneModGrade, h1, hq] using hm
          simp [hm0]
      rw [hm2, zero_mul]
      have hz0 : ((0 : Polynomial ℚ), (0 : Polynomial ℚ)) = 0 := rfl
      rw [hz0, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
        map_zero, sub_self]
      exact Submodule.zero_mem _)

/-- Homogeneous degree `(-1)` contraction of `F_*(coneMod)` in `Mod D`. -/
private noncomputable def rModDeg :
    DGModHomDeg (indDGModObj functorF coneMod) (indDGModObj functorF coneMod) (-1) :=
  ⟨fun Y => rModVal Y,
   ⟨fun {Y q w} hw => by
      let _ := Classical.decEq catC.Obj
      rcases hw with ⟨z, hz, rfl⟩
      refine ⟨rModRaw Y z, ?_, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨X, u, hu, rfl⟩
        simp only [rModRaw, DirectSum.toModule_lof, LinearMap.comp_apply]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨a, b, rfl, m, hm, g, hg, rfl⟩
          simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
          let m' : Polynomial ℚ × Polynomial ℚ := m
          by_cases ha : a = 0
          · subst ha
            exact Submodule.subset_span
              ⟨X, ((m'.2, (0 : Polynomial ℚ)) : coneMod.val X) ⊗ₜ[ℚ] g,
                Submodule.subset_span
                  ⟨-1, b, by omega, ((m'.2, 0) : coneMod.val X),
                    by change (m'.2, (0 : Polynomial ℚ)) ∈ coneModGrade (-1); simp [coneModGrade],
                    g, hg, rfl⟩,
                rfl⟩
          · have hm2 : m'.2 = 0 := by
              change m' ∈ coneModGrade a at hm
              by_cases h1 : a = -1
              · subst h1; simpa [coneModGrade] using hm
              · have hm0 : m' = 0 := by simpa [coneModGrade, h1, ha] using hm
                simp [hm0]
            have hzero : ((m'.2, (0 : Polynomial ℚ)) : coneMod.val X) = (0 : coneMod.val X) :=
              Prod.ext hm2 rfl
            rw [hzero, TensorProduct.zero_tmul, map_zero]
            exact Submodule.zero_mem _
        · simp
        · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx,
    fun {Y' Y} w h => by
      let _ := Classical.decEq catC.Obj
      refine Submodule.Quotient.induction_on (balSubmodule functorF coneMod Y) w fun z => ?_
      change (balSubmodule functorF coneMod Y').mkQ (rModRaw Y' (indRawAct functorF coneMod h z)) =
        (balSubmodule functorF coneMod Y').mkQ (indRawAct functorF coneMod h (rModRaw Y z))
      congr 1
      induction z using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | of X u =>
        rw [← DirectSum.lof_eq_of ℚ]
        simp only [rModRaw, indRawAct, DirectSum.toModule_lof, LinearMap.comp_apply]
        congr 1
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | tmul m g => rfl⟩⟩

private lemma rModDeg_is_contraction :
    IsContraction (DGMod catD) (indDGModObj functorF coneMod)
      (DirectSum.lof ℚ ℤ (fun p => DGModHomDeg (indDGModObj functorF coneMod)
        (indDGModObj functorF coneMod) p) (-1) rModDeg) := by
  let _ := Classical.decEq catC.Obj
  refine ⟨⟨rModDeg, rfl⟩, ?_⟩
  change dgModD (DirectSum.lof ℚ ℤ (fun p => DGModHomDeg (indDGModObj functorF coneMod)
        (indDGModObj functorF coneMod) p) (-1) rModDeg) =
    DirectSum.lof ℚ ℤ (fun p => DGModHomDeg (indDGModObj functorF coneMod)
        (indDGModObj functorF coneMod) p) 0 (dgModIdDeg (indDGModObj functorF coneMod))
  simp only [dgModD, DirectSum.toModule_lof, LinearMap.comp_apply]
  have hdeg : (-1 : ℤ) + 1 = 0 := by omega
  have hof : ∀ {q₁ q₂ : ℤ} (hq : q₁ = q₂)
      (a : DGModHomDeg (indDGModObj functorF coneMod) (indDGModObj functorF coneMod) q₁)
      (b : DGModHomDeg (indDGModObj functorF coneMod) (indDGModObj functorF coneMod) q₂),
      a.1 = b.1 →
      DirectSum.lof ℚ ℤ (fun s => DGModHomDeg (indDGModObj functorF coneMod)
        (indDGModObj functorF coneMod) s) q₁ a =
      DirectSum.lof ℚ ℤ (fun s => DGModHomDeg (indDGModObj functorF coneMod)
        (indDGModObj functorF coneMod) s) q₂ b := by
    rintro q₁ _ rfl a b hab
    rw [Subtype.ext hab]
  refine hof hdeg _ _ ?_
  funext Y
  apply LinearMap.ext
  intro w
  refine Submodule.Quotient.induction_on (balSubmodule functorF coneMod Y) w fun z => ?_
  change (balSubmodule functorF coneMod Y).mkQ (indRawD functorF coneMod Y (rModRaw Y z)) -
      koszulSign ℚ (-1) • (balSubmodule functorF coneMod Y).mkQ
        (rModRaw Y (indRawD functorF coneMod Y z)) =
    (balSubmodule functorF coneMod Y).mkQ z
  rw [koszulSign_neg_one, neg_one_smul, sub_neg_eq_add]
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    calc
      (balSubmodule functorF coneMod Y).mkQ (indRawD functorF coneMod Y (rModRaw Y x)) +
          (balSubmodule functorF coneMod Y).mkQ (indRawD functorF coneMod Y (rModRaw Y y)) +
          ((balSubmodule functorF coneMod Y).mkQ (rModRaw Y (indRawD functorF coneMod Y x)) +
          (balSubmodule functorF coneMod Y).mkQ (rModRaw Y (indRawD functorF coneMod Y y)))
          = ((balSubmodule functorF coneMod Y).mkQ (indRawD functorF coneMod Y (rModRaw Y x)) +
              (balSubmodule functorF coneMod Y).mkQ (rModRaw Y (indRawD functorF coneMod Y x))) +
            ((balSubmodule functorF coneMod Y).mkQ (indRawD functorF coneMod Y (rModRaw Y y)) +
              (balSubmodule functorF coneMod Y).mkQ (rModRaw Y (indRawD functorF coneMod Y y))) := by
        abel
      _ = (balSubmodule functorF coneMod Y).mkQ x + (balSubmodule functorF coneMod Y).mkQ y := by
        rw [hx, hy]
  | of X u =>
    rw [← DirectSum.lof_eq_of ℚ]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc
        (balSubmodule functorF coneMod Y).mkQ
              (indRawD functorF coneMod Y (rModRaw Y (DirectSum.lof ℚ catC.Obj _ X x))) +
            (balSubmodule functorF coneMod Y).mkQ
              (indRawD functorF coneMod Y (rModRaw Y (DirectSum.lof ℚ catC.Obj _ X y))) +
            ((balSubmodule functorF coneMod Y).mkQ
              (rModRaw Y (indRawD functorF coneMod Y (DirectSum.lof ℚ catC.Obj _ X x))) +
            (balSubmodule functorF coneMod Y).mkQ
              (rModRaw Y (indRawD functorF coneMod Y (DirectSum.lof ℚ catC.Obj _ X y))))
            = ((balSubmodule functorF coneMod Y).mkQ
                (indRawD functorF coneMod Y (rModRaw Y (DirectSum.lof ℚ catC.Obj _ X x))) +
              (balSubmodule functorF coneMod Y).mkQ
                (rModRaw Y (indRawD functorF coneMod Y (DirectSum.lof ℚ catC.Obj _ X x)))) +
              ((balSubmodule functorF coneMod Y).mkQ
                (indRawD functorF coneMod Y (rModRaw Y (DirectSum.lof ℚ catC.Obj _ X y))) +
              (balSubmodule functorF coneMod Y).mkQ
                (rModRaw Y (indRawD functorF coneMod Y (DirectSum.lof ℚ catC.Obj _ X y)))) := by
          abel
        _ = (balSubmodule functorF coneMod Y).mkQ (DirectSum.lof ℚ catC.Obj _ X x) +
            (balSubmodule functorF coneMod Y).mkQ (DirectSum.lof ℚ catC.Obj _ X y) := by
          rw [hx, hy]
    | tmul m g =>
      rcases m with ⟨a, b⟩
      have hd_zero : catD.d g = 0 := rfl
      simp only [rModRaw, indRawD, indRawDComp, DirectSum.toModule_lof, LinearMap.comp_apply,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, hd_zero,
        TensorProduct.tmul_zero, add_zero]
      have hbal1 :
          (balSubmodule functorF coneMod Y).mkQ
            (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (((0 : Polynomial ℚ), (1 + Polynomial.X) * b) ⊗ₜ[ℚ] g)) =
          (balSubmodule functorF coneMod Y).mkQ
            (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (((0 : Polynomial ℚ), b) ⊗ₜ[ℚ] g)) := by
        rw [← sub_eq_zero, ← map_sub]
        refine (Submodule.Quotient.mk_eq_zero (balSubmodule functorF coneMod Y)).mpr ?_
        have hact : coneMod.act (X := X) (Y := X) ((0 : Polynomial ℚ), b) (1 + Polynomial.X) =
            ((0 : Polynomial ℚ), (1 + Polynomial.X) * b) :=
          Prod.ext (zero_mul _) (mul_comm _ _)
        have hcomp : catD.comp (functorF.map X X (1 + Polynomial.X)) g = g := by
          change Polynomial.aeval (0 : ℚ) (1 + Polynomial.X) * g = g
          simp
        have hrel :
            DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (coneMod.act (X := X) (Y := X) ((0 : Polynomial ℚ), b) (1 + Polynomial.X) ⊗ₜ[ℚ] g) -
            DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (((0 : Polynomial ℚ), b) ⊗ₜ[ℚ]
                catD.comp (functorF.map X X (1 + Polynomial.X)) g) ∈
            balSubmodule functorF coneMod Y :=
          Submodule.subset_span
            ⟨X, X, 0, 0, 0, ((0 : Polynomial ℚ), b), 1 + Polynomial.X, g,
              by simp [coneModGrade], by simp [degZeroGrade], by simp [degZeroGrade], rfl⟩
        rwa [hact, hcomp] at hrel
      have hbal2 :
          (balSubmodule functorF coneMod Y).mkQ
            (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (((1 + Polynomial.X) * a, (0 : Polynomial ℚ)) ⊗ₜ[ℚ] g)) =
          (balSubmodule functorF coneMod Y).mkQ
            (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              ((a, (0 : Polynomial ℚ)) ⊗ₜ[ℚ] g)) := by
        rw [← sub_eq_zero, ← map_sub]
        refine (Submodule.Quotient.mk_eq_zero (balSubmodule functorF coneMod Y)).mpr ?_
        have hact : coneMod.act (X := X) (Y := X) (a, (0 : Polynomial ℚ)) (1 + Polynomial.X) =
            ((1 + Polynomial.X) * a, (0 : Polynomial ℚ)) :=
          Prod.ext (mul_comm _ _) (zero_mul _)
        have hcomp : catD.comp (functorF.map X X (1 + Polynomial.X)) g = g := by
          change Polynomial.aeval (0 : ℚ) (1 + Polynomial.X) * g = g
          simp
        have hrel :
            DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (coneMod.act (X := X) (Y := X) (a, (0 : Polynomial ℚ)) (1 + Polynomial.X) ⊗ₜ[ℚ] g) -
            DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              ((a, (0 : Polynomial ℚ)) ⊗ₜ[ℚ]
                catD.comp (functorF.map X X (1 + Polynomial.X)) g) ∈
            balSubmodule functorF coneMod Y :=
          Submodule.subset_span
            ⟨X, X, -1, 0, 0, (a, (0 : Polynomial ℚ)), 1 + Polynomial.X, g,
              by simp [coneModGrade], by simp [degZeroGrade], by simp [degZeroGrade], rfl⟩
        rwa [hact, hcomp] at hrel
      change (balSubmodule functorF coneMod Y).mkQ
            (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (((0 : Polynomial ℚ), (1 + Polynomial.X) * b) ⊗ₜ[ℚ] g)) +
          (balSubmodule functorF coneMod Y).mkQ
            (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
              (((1 + Polynomial.X) * a, (0 : Polynomial ℚ)) ⊗ₜ[ℚ] g)) =
        (balSubmodule functorF coneMod Y).mkQ
          (DirectSum.lof ℚ catC.Obj (fun W => coneMod.val W ⊗[ℚ] catD.Hom Y (functorF.obj W)) X
            ((a, b) ⊗ₜ[ℚ] g))
      rw [hbal1, hbal2, ← map_add, ← map_add, ← TensorProduct.add_tmul]
      congr 3
      exact Prod.ext (zero_add a) (add_zero b)

private lemma not_lifts_indDGMod : ¬ LiftsContractions (indDGMod functorF) := by
  intro hLift
  rcases hLift coneMod
      (DirectSum.lof ℚ ℤ (fun p => DGModHomDeg (indDGModObj functorF coneMod)
        (indDGModObj functorF coneMod) p) (-1) rModDeg)
      rModDeg_is_contraction with ⟨r', ⟨hr'mem, hr'd⟩, _⟩
  rcases hr'mem with ⟨φ, rfl⟩
  change dgModD (DirectSum.lof ℚ ℤ (fun p => DGModHomDeg coneMod coneMod p) (-1) φ) =
    DirectSum.lof ℚ ℤ (fun p => DGModHomDeg coneMod coneMod p) 0 (dgModIdDeg coneMod) at hr'd
  simp only [dgModD, DirectSum.toModule_lof, LinearMap.comp_apply] at hr'd
  have hdeg : (-1 : ℤ) + 1 = 0 := by omega
  have hof : DirectSum.lof ℚ ℤ (fun p => DGModHomDeg coneMod coneMod p) ((-1 : ℤ) + 1)
      (dgModDDeg φ) =
    DirectSum.lof ℚ ℤ (fun p => DGModHomDeg coneMod coneMod p) 0
      ⟨(dgModDDeg φ).1, ⟨fun hm => hdeg ▸ (dgModDDeg φ).2.1 hm, (dgModDDeg φ).2.2⟩⟩ := by
    have h := hdeg
    cases h
    rfl
  rw [hof] at hr'd
  have hr'd' : DirectSum.of (fun p => DGModHomDeg coneMod coneMod p) 0
      ⟨(dgModDDeg φ).1, ⟨fun hm => hdeg ▸ (dgModDDeg φ).2.1 hm, (dgModDDeg φ).2.2⟩⟩ =
      DirectSum.of (fun p => DGModHomDeg coneMod coneMod p) 0 (dgModIdDeg coneMod) := by
    simpa only [DirectSum.lof_eq_of] using hr'd
  have heq : (⟨(dgModDDeg φ).1, ⟨fun hm => hdeg ▸ (dgModDDeg φ).2.1 hm, (dgModDDeg φ).2.2⟩⟩ :
      DGModHomDeg coneMod coneMod 0) = dgModIdDeg coneMod :=
    DirectSum.of_injective 0 hr'd'
  let u : catC.Obj := ()
  have hval := congrArg (fun ψ : DGModHomDeg coneMod coneMod 0 =>
    ψ.1 u (((0 : Polynomial ℚ), (1 : Polynomial ℚ)) : coneMod.val u)) heq
  change coneMod.d u (φ.1 u (((0 : Polynomial ℚ), (1 : Polynomial ℚ)) : coneMod.val u)) -
      koszulSign ℚ (-1) •
        φ.1 u (coneMod.d u (((0 : Polynomial ℚ), (1 : Polynomial ℚ)) : coneMod.val u)) =
    (((0 : Polynomial ℚ), (1 : Polynomial ℚ)) : coneMod.val u) at hval
  have hd01 : coneMod.d u (((0 : Polynomial ℚ), (1 : Polynomial ℚ)) : coneMod.val u) = 0 :=
    Prod.ext rfl (mul_zero _)
  rw [hd01, map_zero, smul_zero, sub_zero] at hval
  let q : Polynomial ℚ × Polynomial ℚ :=
    φ.1 u (((0 : Polynomial ℚ), (1 : Polynomial ℚ)) : coneMod.val u)
  have hmul : (1 + Polynomial.X) * q.1 = 1 := congrArg Prod.snd hval
  have hev := congrArg (Polynomial.eval (-1 : ℚ)) hmul
  norm_num [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at hev

end MO314269Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314269.main) := by
  intro hmain
  have h := hmain ℚ MO314269Disproof.catC MO314269Disproof.catD MO314269Disproof.functorF
    MO314269Disproof.functorF_surj_obj
    MO314269Disproof.functorF_surj_map
    MO314269Disproof.functorF_lifts_contractions
  rcases h with hPre | hMod
  · exact MO314269Disproof.not_lifts_preTr hPre
  · exact MO314269Disproof.not_lifts_indDGMod hMod
