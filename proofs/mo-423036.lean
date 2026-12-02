import OMAStatements.S_mo_423036
import Mathlib

/-!
# Disproof of mo-423036 (Localization of a double category)

We construct a finite strict double category `C` whose category of objects `C₀` is a 4-object
groupoid `{L, A ≅ B, R}`, whose category of horizontal arrows `C₁` has 10 objects and 14 morphisms
(with two non-invertible squares `w : x ⟶ y` over `(1_L, g)` and `f : u ⟶ v` over `(g⁻¹, 1_R)`),
and `W` consists of all morphisms of `C₁` except `f`.

Then `C₀` is a groupoid, `W` contains all horizontal identities `id(m)` and is closed under
horizontal composition, yet no (possibly large) double category `D` admits a double functor
`Q : C → D` whose morphism component `Q₁ : C₁ ⥤ D₁` is a localization of `C₁` at `W`:
in `D₁`, the pair `(Q₁(w)⁻¹, Q₁(f))` is horizontally composable and yields a morphism
`Q₁(y ∘ u) ⟶ Q₁(x ∘ v)`, contradicting that `y ∘ u` is an isolated object of `C₁` distinct
from `x ∘ v`.

Credit: @Andyi955
-/

namespace OMA.Mo423036Proof

open CategoryTheory OMA.S_mo_423036

/-- Objects of the 4-object groupoid `C₀ = {L, A ≅ B, R}`. -/
inductive C0Obj : Type 0
  | L | A | B | R
  deriving DecidableEq

/-- Complete enumeration of `C0Obj`. -/
def allC0 : List C0Obj := [.L, .A, .B, .R]

lemma mem_allC0 (a : C0Obj) : a ∈ allC0 := by
  cases a <;> simp [allC0]

/-- Boolean thin groupoid relation on `C0Obj`: `A ≅ B`, `L` and `R` discrete. -/
def c0RelB : C0Obj → C0Obj → Bool
  | .L, .L => true
  | .R, .R => true
  | .A, .A => true
  | .B, .B => true
  | .A, .B => true
  | .B, .A => true
  | _, _ => false

lemma c0RelB_refl (a : C0Obj) : c0RelB a a = true := by
  cases a <;> rfl

lemma c0RelB_trans {a b c : C0Obj} (h1 : c0RelB a b = true) (h2 : c0RelB b c = true) :
    c0RelB a c = true := by
  have hall : allC0.all (fun x => allC0.all (fun y => allC0.all (fun z =>
      !(c0RelB x y && c0RelB y z) || c0RelB x z))) = true := by decide
  have hx := List.all_eq_true.mp hall a (mem_allC0 a)
  have hy := List.all_eq_true.mp hx b (mem_allC0 b)
  have hz := List.all_eq_true.mp hy c (mem_allC0 c)
  simp only [h1, h2, Bool.and_self, Bool.not_true, Bool.false_or] at hz
  exact hz

lemma c0RelB_symm {a b : C0Obj} (h : c0RelB a b = true) : c0RelB b a = true := by
  cases a <;> cases b <;> first | rfl | exact h

instance : Groupoid.{0, 0} C0Obj where
  Hom X Y := PLift (c0RelB X Y = true)
  id X := ⟨c0RelB_refl X⟩
  comp f g := ⟨c0RelB_trans f.down g.down⟩
  inv f := ⟨c0RelB_symm f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

instance (X Y : C0Obj) : Subsingleton (X ⟶ Y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- Objects of `C₁` (horizontal arrows): four identities, four generating arrows, two composites. -/
inductive C1Obj : Type 0
  | idL | idA | idB | idR | x | y | u | v | p | q
  deriving DecidableEq

/-- Complete enumeration of `C1Obj`. -/
def allC1 : List C1Obj := [.idL, .idA, .idB, .idR, .x, .y, .u, .v, .p, .q]

lemma mem_allC1 (a : C1Obj) : a ∈ allC1 := by
  cases a <;> simp [allC1]

/-- Boolean thin category relation on `C1Obj`: `idA ≅ idB`, `w : x → y`, `f : u → v`, identities. -/
def c1RelB : C1Obj → C1Obj → Bool
  | .idA, .idB => true
  | .idB, .idA => true
  | .x, .y => true
  | .u, .v => true
  | a, b => decide (a = b)

lemma c1RelB_refl (a : C1Obj) : c1RelB a a = true := by
  cases a <;> rfl

lemma c1RelB_trans {a b c : C1Obj} (h1 : c1RelB a b = true) (h2 : c1RelB b c = true) :
    c1RelB a c = true := by
  have hall : allC1.all (fun i => allC1.all (fun j => allC1.all (fun k =>
      !(c1RelB i j && c1RelB j k) || c1RelB i k))) = true := by decide
  have hx := List.all_eq_true.mp hall a (mem_allC1 a)
  have hy := List.all_eq_true.mp hx b (mem_allC1 b)
  have hz := List.all_eq_true.mp hy c (mem_allC1 c)
  simp only [h1, h2, Bool.and_self, Bool.not_true, Bool.false_or] at hz
  exact hz

instance : Category.{0} C1Obj where
  Hom X Y := PLift (c1RelB X Y = true)
  id X := ⟨c1RelB_refl X⟩
  comp f g := ⟨c1RelB_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance (X Y : C1Obj) : Subsingleton (X ⟶ Y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- Horizontal source on objects of `C₁`. -/
def srcObj : C1Obj → C0Obj
  | .idL => .L
  | .idA => .A
  | .idB => .B
  | .idR => .R
  | .x => .L
  | .y => .L
  | .u => .B
  | .v => .A
  | .p => .L
  | .q => .L

/-- Horizontal target on objects of `C₁`. -/
def tgtObj : C1Obj → C0Obj
  | .idL => .L
  | .idA => .A
  | .idB => .B
  | .idR => .R
  | .x => .A
  | .y => .B
  | .u => .R
  | .v => .R
  | .p => .R
  | .q => .R

lemma srcObj_rel {a b : C1Obj} (h : c1RelB a b = true) : c0RelB (srcObj a) (srcObj b) = true := by
  have hall : allC1.all (fun i => allC1.all (fun j =>
      !c1RelB i j || c0RelB (srcObj i) (srcObj j))) = true := by decide
  have hx := List.all_eq_true.mp hall a (mem_allC1 a)
  have hy := List.all_eq_true.mp hx b (mem_allC1 b)
  simp only [h, Bool.not_true, Bool.false_or] at hy
  exact hy

lemma tgtObj_rel {a b : C1Obj} (h : c1RelB a b = true) : c0RelB (tgtObj a) (tgtObj b) = true := by
  have hall : allC1.all (fun i => allC1.all (fun j =>
      !c1RelB i j || c0RelB (tgtObj i) (tgtObj j))) = true := by decide
  have hx := List.all_eq_true.mp hall a (mem_allC1 a)
  have hy := List.all_eq_true.mp hx b (mem_allC1 b)
  simp only [h, Bool.not_true, Bool.false_or] at hy
  exact hy

/-- Horizontal source functor `C₁ ⥤ C₀`. -/
def srcF : C1Obj ⥤ C0Obj where
  obj := srcObj
  map h := ⟨srcObj_rel h.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Horizontal target functor `C₁ ⥤ C₀`. -/
def tgtF : C1Obj ⥤ C0Obj where
  obj := tgtObj
  map h := ⟨tgtObj_rel h.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Horizontal identity on objects of `C₀`. -/
def idObj : C0Obj → C1Obj
  | .L => .idL
  | .A => .idA
  | .B => .idB
  | .R => .idR

lemma idObj_rel {a b : C0Obj} (h : c0RelB a b = true) : c1RelB (idObj a) (idObj b) = true := by
  have hall : allC0.all (fun x => allC0.all (fun y =>
      !c0RelB x y || c1RelB (idObj x) (idObj y))) = true := by decide
  have hx := List.all_eq_true.mp hall a (mem_allC0 a)
  have hy := List.all_eq_true.mp hx b (mem_allC0 b)
  simp only [h, Bool.not_true, Bool.false_or] at hy
  exact hy

/-- Horizontal identity functor `C₀ ⥤ C₁`. -/
def idF : C0Obj ⥤ C1Obj where
  obj := idObj
  map h := ⟨idObj_rel h.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Horizontal composition on composable pairs of objects of `C₁`. -/
def compObj : C1Obj → C1Obj → C1Obj
  | .idL, b => b
  | .idA, b => b
  | .idB, b => b
  | .idR, b => b
  | a, .idL => a
  | a, .idA => a
  | a, .idB => a
  | a, .idR => a
  | .x, .v => .p
  | .y, .u => .q
  | a, _ => a

lemma compObj_rel {a1 b1 a2 b2 : C1Obj}
    (he1 : tgtObj a1 = srcObj b1) (he2 : tgtObj a2 = srcObj b2)
    (h1 : c1RelB a1 a2 = true) (h2 : c1RelB b1 b2 = true) :
    c1RelB (compObj a1 b1) (compObj a2 b2) = true := by
  have hall : allC1.all (fun x1 => allC1.all (fun y1 => allC1.all (fun x2 => allC1.all (fun y2 =>
      !(decide (tgtObj x1 = srcObj y1) && decide (tgtObj x2 = srcObj y2) &&
        c1RelB x1 x2 && c1RelB y1 y2) ||
      c1RelB (compObj x1 y1) (compObj x2 y2))))) = true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hall a1 (mem_allC1 a1)) b1 (mem_allC1 b1))
    a2 (mem_allC1 a2)) b2 (mem_allC1 b2)
  simp only [he1, he2, decide_true, h1, h2, Bool.and_self, Bool.not_true, Bool.false_or] at h
  exact h

/-- Horizontal composition functor `C₁ ×_{C₀} C₁ ⥤ C₁`. -/
def compF : ComposableObj srcF tgtF ⥤ C1Obj where
  obj P := compObj P.fst P.snd
  map {P Q} α := ⟨compObj_rel P.eq Q.eq α.fst.down α.snd.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

lemma compObj_src {a b : C1Obj} (he : tgtObj a = srcObj b) : srcObj (compObj a b) = srcObj a := by
  have hall : allC1.all (fun i => allC1.all (fun j =>
      !decide (tgtObj i = srcObj j) || decide (srcObj (compObj i j) = srcObj i))) = true := by
    decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall a (mem_allC1 a)) b (mem_allC1 b)
  simp only [he, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

lemma compObj_tgt {a b : C1Obj} (he : tgtObj a = srcObj b) : tgtObj (compObj a b) = tgtObj b := by
  have hall : allC1.all (fun i => allC1.all (fun j =>
      !decide (tgtObj i = srcObj j) || decide (tgtObj (compObj i j) = tgtObj j))) = true := by
    decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall a (mem_allC1 a)) b (mem_allC1 b)
  simp only [he, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

lemma compObj_assoc {a b c : C1Obj} (he1 : tgtObj a = srcObj b) (he2 : tgtObj b = srcObj c) :
    compObj (compObj a b) c = compObj a (compObj b c) := by
  have hall : allC1.all (fun i => allC1.all (fun j => allC1.all (fun k =>
      !(decide (tgtObj i = srcObj j) && decide (tgtObj j = srcObj k)) ||
      decide (compObj (compObj i j) k = compObj i (compObj j k))))) = true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hall a (mem_allC1 a)) b (mem_allC1 b)) c (mem_allC1 c)
  simp only [he1, he2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h
  exact h

/-- The counterexample strict double category. -/
abbrev ceDouble : DoubleCategory.{0} where
  C₀ := C0Obj
  cat₀ := inferInstance
  C₁ := C1Obj
  cat₁ := inferInstance
  src := srcF
  tgt := tgtF
  idF := idF
  comp := compF
  idF_src := by
    refine CategoryTheory.Functor.ext (fun X => by cases X <;> rfl) (fun _ _ _ => ?_)
    exact Subsingleton.elim _ _
  idF_tgt := by
    refine CategoryTheory.Functor.ext (fun X => by cases X <;> rfl) (fun _ _ _ => ?_)
    exact Subsingleton.elim _ _
  comp_src := by
    refine CategoryTheory.Functor.ext (fun P => compObj_src P.eq)
      (fun _ _ _ => Subsingleton.elim _ _)
  comp_tgt := by
    refine CategoryTheory.Functor.ext (fun P => compObj_tgt P.eq)
      (fun _ _ _ => Subsingleton.elim _ _)
  left_unit := by
    refine CategoryTheory.Functor.ext (fun a => by
      dsimp [leftUnitFunctor, compF, idF, srcF]
      cases a <;> rfl) (fun _ _ _ => Subsingleton.elim _ _)
  right_unit := by
    refine CategoryTheory.Functor.ext (fun a => by
      dsimp [rightUnitFunctor, compF, idF, tgtF]
      cases a <;> rfl) (fun _ _ _ => Subsingleton.elim _ _)
  assoc := by
    refine CategoryTheory.Functor.ext (fun P => compObj_assoc P.eq₁₂ P.eq₂₃)
      (fun _ _ _ => Subsingleton.elim _ _)

/-- `W` consists of all morphisms of `C₁` except `f : u ⟶ v`. -/
def ceW : MorphismProperty ceDouble.C₁ :=
  fun X Y _ => ¬ (X = C1Obj.u ∧ Y = C1Obj.v)

lemma ceW_iso (X Y : ceDouble.C₁) (f : X ⟶ Y) (_ : ceW f) :
    IsIso (ceDouble.src.map f) ∧ IsIso (ceDouble.tgt.map f) :=
  ⟨inferInstance, inferInstance⟩

lemma ceW_id (X Y : ceDouble.C₀) (f : X ⟶ Y) : ceW (ceDouble.idF.map f) := by
  intro ⟨hu, _⟩
  cases X <;> cases hu

lemma ceW_comp (P Q : ComposableObj ceDouble.src ceDouble.tgt) (α : P ⟶ Q)
    (h1 : ceW α.fst) (h2 : ceW α.snd) : ceW (ceDouble.comp.map α) := by
  have hall : allC1.all (fun x1 => allC1.all (fun y1 => allC1.all (fun x2 => allC1.all (fun y2 =>
      !(decide (tgtObj x1 = srcObj y1) && decide (tgtObj x2 = srcObj y2) &&
        c1RelB x1 x2 && c1RelB y1 y2 &&
        !(decide (x1 = C1Obj.u) && decide (x2 = C1Obj.v)) &&
        !(decide (y1 = C1Obj.u) && decide (y2 = C1Obj.v))) ||
      !(decide (compObj x1 y1 = C1Obj.u) && decide (compObj x2 y2 = C1Obj.v)))))) = true := by
    decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hall P.fst (mem_allC1 P.fst)) P.snd (mem_allC1 P.snd))
    Q.fst (mem_allC1 Q.fst)) Q.snd (mem_allC1 Q.snd)
  intro ⟨hu, hv⟩
  have h1b : (decide (P.fst = C1Obj.u) && decide (Q.fst = C1Obj.v)) = false := by
    cases hpu : decide (P.fst = C1Obj.u) <;> cases hqv : decide (Q.fst = C1Obj.v)
    · rfl
    · rfl
    · rfl
    · exact False.elim (h1 ⟨of_decide_eq_true hpu, of_decide_eq_true hqv⟩)
  have h2b : (decide (P.snd = C1Obj.u) && decide (Q.snd = C1Obj.v)) = false := by
    cases hpu : decide (P.snd = C1Obj.u) <;> cases hqv : decide (Q.snd = C1Obj.v)
    · rfl
    · rfl
    · rfl
    · exact False.elim (h2 ⟨of_decide_eq_true hpu, of_decide_eq_true hqv⟩)
  have he1 : tgtObj P.fst = srcObj P.snd := P.eq
  have he2 : tgtObj Q.fst = srcObj Q.snd := Q.eq
  have hf1 : c1RelB P.fst Q.fst = true := α.fst.down
  have hf2 : c1RelB P.snd Q.snd = true := α.snd.down
  have hu' : compObj P.fst P.snd = C1Obj.u := hu
  have hv' : compObj Q.fst Q.snd = C1Obj.v := hv
  simp only [he1, he2, hf1, hf2, h1b, h2b, hu', hv', decide_true, Bool.and_self,
    Bool.not_false, Bool.not_true, Bool.false_or] at h
  exact Bool.noConfusion h

/-- Indicator of the isolated object `q = y ∘ u` in `C₁`. -/
def isQ : C1Obj → Bool
  | .q => true
  | _ => false

lemma isQ_invariant {a b : C1Obj} (h : c1RelB a b = true) : isQ a = isQ b := by
  have hall : allC1.all (fun i => allC1.all (fun j =>
      !c1RelB i j || decide (isQ i = isQ j))) = true := by decide
  have hx := List.all_eq_true.mp hall a (mem_allC1 a)
  have hy := List.all_eq_true.mp hx b (mem_allC1 b)
  simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hy
  exact hy

/-- Functor `C₁ ⥤ Discrete Bool` isolating the object `q = y ∘ u`. -/
def isoFun : ceDouble.C₁ ⥤ Discrete Bool where
  obj a := Discrete.mk (isQ a)
  map h := eqToHom (congrArg Discrete.mk (isQ_invariant h.down))
  map_id _ := by simp
  map_comp _ _ := by simp

lemma isoFun_inverts : ceW.IsInvertedBy isoFun := by
  intro X Y f _
  dsimp [isoFun]
  infer_instance

lemma no_double_loc (D : DoubleCategory.{1}) (Q : DoubleFunctor ceDouble D)
    [Q.F₁.IsLocalization ceW] : False := by
  let wHom : (C1Obj.x : ceDouble.C₁) ⟶ C1Obj.y := ⟨rfl⟩
  let fHom : (C1Obj.u : ceDouble.C₁) ⟶ C1Obj.v := ⟨rfl⟩
  have hw : ceW wHom := by
    intro ⟨hx, _⟩
    cases hx
  have : IsIso (Q.F₁.map wHom) := Localization.inverts Q.F₁ ceW wHom hw
  let γ : Q.F₁.obj C1Obj.y ⟶ Q.F₁.obj C1Obj.x := inv (Q.F₁.map wHom)
  have hty : D.tgt.obj (Q.F₁.obj C1Obj.y) = Q.F₀.obj C0Obj.B :=
    congrArg (fun F => F.obj C1Obj.y) Q.map_tgt
  have htx : D.tgt.obj (Q.F₁.obj C1Obj.x) = Q.F₀.obj C0Obj.A :=
    congrArg (fun F => F.obj C1Obj.x) Q.map_tgt
  have hsu : D.src.obj (Q.F₁.obj C1Obj.u) = Q.F₀.obj C0Obj.B :=
    congrArg (fun F => F.obj C1Obj.u) Q.map_src
  have hsv : D.src.obj (Q.F₁.obj C1Obj.v) = Q.F₀.obj C0Obj.A :=
    congrArg (fun F => F.obj C1Obj.v) Q.map_src
  let p₁ : ComposableObj D.src D.tgt := ⟨Q.F₁.obj C1Obj.y, Q.F₁.obj C1Obj.u, hty.trans hsu.symm⟩
  let p₂ : ComposableObj D.src D.tgt := ⟨Q.F₁.obj C1Obj.x, Q.F₁.obj C1Obj.v, htx.trans hsv.symm⟩
  have h_match : D.tgt.map γ ≫ eqToHom p₂.eq = eqToHom p₁.eq ≫ D.src.map (Q.F₁.map fHom) := by
    let gAB : C0Obj.A ⟶ C0Obj.B := ceDouble.tgt.map wHom
    let gBA : C0Obj.B ⟶ C0Obj.A := ceDouble.src.map fHom
    have htw : D.tgt.map (Q.F₁.map wHom) =
        eqToHom htx ≫ Q.F₀.map gAB ≫ eqToHom hty.symm :=
      CategoryTheory.Functor.congr_hom Q.map_tgt wHom
    have hsf : D.src.map (Q.F₁.map fHom) =
        eqToHom hsu ≫ Q.F₀.map gBA ≫ eqToHom hsv.symm :=
      CategoryTheory.Functor.congr_hom Q.map_src fHom
    have hcomp_id : gAB ≫ gBA = 𝟙 C0Obj.A := rfl
    have hmul : D.tgt.map (Q.F₁.map wHom) ≫ eqToHom p₁.eq ≫ D.src.map (Q.F₁.map fHom) =
        eqToHom p₂.eq := by
      have hp1 : eqToHom p₁.eq = eqToHom hty ≫ eqToHom hsu.symm :=
        (eqToHom_trans hty hsu.symm).symm
      have hp2 : eqToHom p₂.eq = eqToHom htx ≫ eqToHom hsv.symm :=
        (eqToHom_trans htx hsv.symm).symm
      rw [htw, hp1, hsf, hp2]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (Q.F₀.map gAB), ← Q.F₀.map_comp, hcomp_id, Q.F₀.map_id,
        Category.id_comp]
    have hinv_cancel : D.tgt.map (Q.F₁.map wHom) ≫ D.tgt.map γ = 𝟙 _ := by
      rw [← D.tgt.map_comp]
      simp [γ]
    have : IsIso (D.tgt.map (Q.F₁.map wHom)) := inferInstance
    rw [← cancel_epi (D.tgt.map (Q.F₁.map wHom)), ← Category.assoc, hinv_cancel, Category.id_comp]
    exact hmul.symm
  let α : p₁ ⟶ p₂ := ⟨γ, Q.F₁.map fHom, h_match⟩
  have hp1_obj : D.comp.obj p₁ = Q.F₁.obj C1Obj.q :=
    congrArg (fun F => F.obj (⟨C1Obj.y, C1Obj.u, rfl⟩ : ComposableObj ceDouble.src ceDouble.tgt))
      Q.map_comp
  have hp2_obj : D.comp.obj p₂ = Q.F₁.obj C1Obj.p :=
    congrArg (fun F => F.obj (⟨C1Obj.x, C1Obj.v, rfl⟩ : ComposableObj ceDouble.src ceDouble.tgt))
      Q.map_comp
  let δ : Q.F₁.obj C1Obj.q ⟶ Q.F₁.obj C1Obj.p :=
    eqToHom hp1_obj.symm ≫ D.comp.map α ≫ eqToHom hp2_obj
  let F' : D.C₁ ⥤ Discrete Bool := Localization.lift isoFun isoFun_inverts Q.F₁
  let e : Q.F₁ ⋙ F' ≅ isoFun := Localization.fac isoFun isoFun_inverts Q.F₁
  let bad : isoFun.obj C1Obj.q ⟶ isoFun.obj C1Obj.p :=
    e.inv.app C1Obj.q ≫ F'.map δ ≫ e.hom.app C1Obj.p
  have htf : (isoFun.obj C1Obj.q).as = (isoFun.obj C1Obj.p).as := Discrete.eq_of_hom bad
  exact Bool.noConfusion htf

end OMA.Mo423036Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423036.main) := by
  intro h
  obtain ⟨D, Q, _, hLoc, _⟩ :=
    h OMA.Mo423036Proof.ceDouble OMA.Mo423036Proof.ceW
      (fun _ _ f hf => OMA.Mo423036Proof.ceW_iso _ _ f hf)
      (fun _ _ f => OMA.Mo423036Proof.ceW_id _ _ f)
      (fun _ _ α h1 h2 => OMA.Mo423036Proof.ceW_comp _ _ α h1 h2)
  exact @OMA.Mo423036Proof.no_double_loc D Q hLoc
