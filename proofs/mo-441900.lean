import OMAStatements.S_mo_441900

/-!
# Disproof of MO 441900

We disprove `OMA.S_mo_441900.main` by exhibiting:
1. The Grothendieck topos `M = (SingleObj C2)ᵒᵖ ⥤ Type` of sets equipped with an involution
   (equivalent to `Sheaf (⊥ : GrothendieckTopology (SingleObj C2)) Type` via `sheafBotEquivalence`).
2. A Quillen model structure on `M` with:
   - weak equivalences: equivariant maps inducing a bijection on fixed points;
   - fibrations: equivariant maps that are surjective on underlying sets;
   - cofibrations: equivariant maps mapping free points injectively into free points.
3. The 1-sorted finitary algebraic theory `commMonTheory` of commutative monoids.
4. The homomorphism `unitToFreeC2 : trivAlg ⟶ freeC2Alg` from the terminal commutative monoid
   to `(ℕ × ℕ, Prod.swap)`. Any fibration of `C2`-commutative monoids is surjective, so
   `unitToFreeC2` has the left lifting property against all fibrations. In any right transferred
   model structure, `unitToFreeC2` would therefore be a trivial cofibration, hence a weak
   equivalence, contradicting that `(1, 1)` is a fixed point not in its image.
-/

namespace MO441900Disproof

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite OMA.S_mo_441900

/-- The cyclic group of order 2. -/
inductive C2 : Type
  | e : C2
  | s : C2

def c2Mul : C2 → C2 → C2
  | .e, x => x
  | x, .e => x
  | .s, .s => .e

instance : Monoid C2 where
  one := .e
  mul := c2Mul
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

abbrev B2 : Type := SingleObj C2

abbrev M : Type 1 := B2ᵒᵖ ⥤ Type

abbrev pt : B2ᵒᵖ := op (SingleObj.star C2)

abbrev sHom : pt ⟶ pt := Quiver.Hom.op (C2.s : SingleObj.star C2 ⟶ SingleObj.star C2)

abbrev U (X : M) : Type := X.obj pt

abbrev app {X Y : M} (f : X ⟶ Y) (x : U X) : U Y := f.app pt x

abbrev inv (X : M) (x : U X) : U X := X.map sHom x

lemma sHom_comp_sHom : sHom ≫ sHom = 𝟙 pt := rfl

lemma inv_inv (X : M) (x : U X) : inv X (inv X x) = x := by
  have h := ConcreteCategory.congr_hom (X.map_comp sHom sHom).symm x
  rw [sHom_comp_sHom, X.map_id] at h
  exact h

lemma map_inv {X Y : M} (f : X ⟶ Y) (x : U X) :
    app f (inv X x) = inv Y (app f x) :=
  ConcreteCategory.congr_hom (f.naturality sHom) x

/-- Construct an object of `M` from a type with an involution. -/
abbrev mkObj (α : Type) (σ : α → α) (hσ : ∀ x, σ (σ x) = x) : M where
  obj _ := α
  map {X Y} f := by
    rcases X with ⟨⟨⟩⟩
    rcases Y with ⟨⟨⟩⟩
    exact match (f.unop : C2) with
      | .e => TypeCat.ofHom id
      | .s => TypeCat.ofHom σ
  map_id X := by
    rcases X with ⟨⟨⟩⟩
    rfl
  map_comp {X Y Z} f g := by
    rcases X with ⟨⟨⟩⟩
    rcases Y with ⟨⟨⟩⟩
    rcases Z with ⟨⟨⟩⟩
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    change C2 at f
    change C2 at g
    cases f <;> cases g
    · rfl
    · rfl
    · rfl
    · ext x
      exact (hσ x).symm

/-- Construct a morphism in `M` from an equivariant function. -/
def mkHom {X Y : M} (f : U X → U Y) (hf : ∀ x, f (inv X x) = inv Y (f x)) : X ⟶ Y where
  app u := by
    rcases u with ⟨⟨⟩⟩
    exact TypeCat.ofHom f
  naturality {u v} g := by
    rcases u with ⟨⟨⟩⟩
    rcases v with ⟨⟨⟩⟩
    rcases g with ⟨g⟩
    change C2 at g
    cases g
    · ext x
      have hx := ConcreteCategory.congr_hom (X.map_id pt) x
      have hy := ConcreteCategory.congr_hom (Y.map_id pt) (f x)
      exact (congrArg f hx).trans hy.symm
    · ext x
      exact hf x

lemma hom_ext_M {X Y : M} {f g : X ⟶ Y} (h : ∀ x : U X, app f x = app g x) : f = g := by
  ext u x
  rcases u with ⟨⟨⟩⟩
  exact h x

abbrev Fix (X : M) : Type := {x : U X // inv X x = x}

def fixMap {X Y : M} (f : X ⟶ Y) : Fix X → Fix Y :=
  fun x => ⟨app f x.1, by rw [← map_inv, x.2]⟩

lemma fixMap_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fixMap (f ≫ g) = fixMap g ∘ fixMap f := by
  funext x
  rfl

/-- Weak equivalences: bijections on fixed points. -/
def isW : MorphismProperty M :=
  fun _ _ f => Function.Bijective (fixMap f)

/-- Fibrations: surjections on underlying sets. -/
def isF : MorphismProperty M :=
  fun _ _ f => Function.Surjective (app f)

/-- Cofibrations: maps sending free points injectively into free points. -/
def isC : MorphismProperty M :=
  fun X Y f =>
    (∀ x : U X, inv X x ≠ x → inv Y (app f x) ≠ app f x) ∧
    (∀ x₁ x₂ : U X, inv X x₁ ≠ x₁ → inv X x₂ ≠ x₂ → app f x₁ = app f x₂ → x₁ = x₂)

lemma isW_twoOutOfThree : isW.HasTwoOutOfThreeProperty :=
  { comp_mem := fun f g hf hg => by
      change Function.Bijective (fixMap (f ≫ g))
      change Function.Bijective (fixMap f) at hf
      change Function.Bijective (fixMap g) at hg
      rw [fixMap_comp]
      exact hg.comp hf
    of_postcomp := fun f g hg hfg => by
      change Function.Bijective (fixMap f)
      change Function.Bijective (fixMap g) at hg
      change Function.Bijective (fixMap (f ≫ g)) at hfg
      rw [fixMap_comp] at hfg
      exact (Function.Bijective.of_comp_iff' hg (fixMap f)).mp hfg
    of_precomp := fun f g hf hfg => by
      change Function.Bijective (fixMap g)
      change Function.Bijective (fixMap f) at hf
      change Function.Bijective (fixMap (f ≫ g)) at hfg
      rw [fixMap_comp] at hfg
      exact (Function.Bijective.of_comp_iff (fixMap g) hf).mp hfg }

lemma isW_retracts : isW.IsStableUnderRetracts := by
  constructor
  intro X Y Z W f g h hg
  have hL : ∀ a : Fix X, fixMap h.r.left (fixMap h.i.left a) = a :=
    fun a => congrFun (congrArg fixMap h.retract_left) a
  have hR : ∀ b : Fix Y, fixMap h.r.right (fixMap h.i.right b) = b :=
    fun b => congrFun (congrArg fixMap h.retract_right) b
  have hI : ∀ a : Fix X, fixMap g (fixMap h.i.left a) = fixMap h.i.right (fixMap f a) :=
    fun a => congrFun (congrArg fixMap h.i_w) a
  have hRr : ∀ z : Fix Z, fixMap f (fixMap h.r.left z) = fixMap h.r.right (fixMap g z) :=
    fun z => congrFun (congrArg fixMap h.r_w) z
  constructor
  · intro a₁ a₂ ha
    have h1 : fixMap g (fixMap h.i.left a₁) = fixMap g (fixMap h.i.left a₂) := by
      rw [hI a₁, hI a₂, ha]
    have h2 : fixMap h.i.left a₁ = fixMap h.i.left a₂ := hg.1 h1
    calc a₁ = fixMap h.r.left (fixMap h.i.left a₁) := (hL a₁).symm
      _ = fixMap h.r.left (fixMap h.i.left a₂) := by rw [h2]
      _ = a₂ := hL a₂
  · intro b
    obtain ⟨z, hz⟩ := hg.2 (fixMap h.i.right b)
    refine ⟨fixMap h.r.left z, ?_⟩
    rw [hRr z, hz, hR b]

lemma isF_retracts : isF.IsStableUnderRetracts := by
  constructor
  intro X Y Z W f g h hg y
  obtain ⟨z, hz⟩ := hg (app h.i.right y)
  refine ⟨app h.r.left z, ?_⟩
  have hrw : app f (app h.r.left z) = app h.r.right (app g z) :=
    congrFun (congrArg app h.r_w) z
  have hrr : app h.r.right (app h.i.right y) = y :=
    congrFun (congrArg app h.retract_right) y
  rw [hrw, hz, hrr]

lemma isC_retracts : isC.IsStableUnderRetracts := by
  constructor
  intro X Y Z W f g h hg
  have hL : ∀ x : U X, app h.r.left (app h.i.left x) = x :=
    fun x => congrFun (congrArg app h.retract_left) x
  have hI : ∀ x : U X, app g (app h.i.left x) = app h.i.right (app f x) :=
    fun x => congrFun (congrArg app h.i_w) x
  have hiL_free : ∀ x : U X, inv X x ≠ x → inv Z (app h.i.left x) ≠ app h.i.left x := by
    intro x hx hfix
    apply hx
    have hmr : app h.r.left (inv Z (app h.i.left x)) = inv X (app h.r.left (app h.i.left x)) :=
      map_inv h.r.left (app h.i.left x)
    calc inv X x = inv X (app h.r.left (app h.i.left x)) := by rw [hL x]
      _ = app h.r.left (inv Z (app h.i.left x)) := hmr.symm
      _ = app h.r.left (app h.i.left x) := by rw [hfix]
      _ = x := hL x
  constructor
  · intro x hx hfix
    have h1 := hg.1 (app h.i.left x) (hiL_free x hx)
    rw [hI x] at h1
    apply h1
    have hmi : app h.i.right (inv Y (app f x)) = inv W (app h.i.right (app f x)) :=
      map_inv h.i.right (app f x)
    rw [← hmi, hfix]
  · intro x₁ x₂ hx₁ hx₂ hfx
    have h1 : app g (app h.i.left x₁) = app g (app h.i.left x₂) := by
      rw [hI, hI, hfx]
    have h2 := hg.2 _ _ (hiL_free x₁ hx₁) (hiL_free x₂ hx₂) h1
    calc x₁ = app h.r.left (app h.i.left x₁) := (hL x₁).symm
      _ = app h.r.left (app h.i.left x₂) := by rw [h2]
      _ = x₂ := hL x₂

/-- Orbit equivalence relation on `U B` for picking free-orbit lifts equivariantly. -/
def orbSetoid (B : M) : Setoid (U B) where
  r b₁ b₂ := b₁ = b₂ ∨ b₁ = inv B b₂
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {a b} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (inv_inv B b).symm
      trans := fun {a b c} h₁ h₂ => by
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (inv_inv B c) }

noncomputable def orbRep (B : M) (b : U B) : U B :=
  Quotient.out (@Quotient.mk (U B) (orbSetoid B) b)

lemma orbRep_inv (B : M) (b : U B) : orbRep B (inv B b) = orbRep B b := by
  dsimp [orbRep]
  have hq : @Quotient.mk (U B) (orbSetoid B) (inv B b) = @Quotient.mk (U B) (orbSetoid B) b :=
    @Quotient.sound (U B) (orbSetoid B) (inv B b) b (Or.inr rfl)
  rw [hq]

lemma eq_or_eq_inv_orbRep (B : M) (b : U B) :
    b = orbRep B b ∨ b = inv B (orbRep B b) :=
  @Quotient.exact (U B) (orbSetoid B) _ _
    (Quotient.out_eq (@Quotient.mk (U B) (orbSetoid B) b)).symm

noncomputable def freeOrbitChoose {B X Y : M} (p : X ⟶ Y) (v : B ⟶ Y)
    (hp : Function.Surjective (app p)) (r : U B) : U X :=
  Classical.choose (hp (app v r))

lemma freeOrbitChoose_spec {B X Y : M} (p : X ⟶ Y) (v : B ⟶ Y)
    (hp : Function.Surjective (app p)) (r : U B) :
    app p (freeOrbitChoose p v hp r) = app v r :=
  Classical.choose_spec (hp (app v r))

noncomputable def freeOrbitLift {B X Y : M} (p : X ⟶ Y) (v : B ⟶ Y)
    (hp : Function.Surjective (app p)) (b : U B) : U X := by
  classical
  exact if b = orbRep B b then freeOrbitChoose p v hp (orbRep B b)
    else inv X (freeOrbitChoose p v hp (orbRep B b))

lemma freeOrbitLift_inv {B X Y : M} (p : X ⟶ Y) (v : B ⟶ Y)
    (hp : Function.Surjective (app p)) {b : U B} (hb : inv B b ≠ b) :
    freeOrbitLift p v hp (inv B b) = inv X (freeOrbitLift p v hp b) := by
  classical
  have hbr := eq_or_eq_inv_orbRep B b
  have hr_free : inv B (orbRep B b) ≠ orbRep B b := by
    rcases hbr with h | h
    · rw [← h]; exact hb
    · intro hfix
      apply hb
      rw [h, inv_inv, hfix]
  unfold freeOrbitLift
  rw [orbRep_inv]
  rcases hbr with h | hEq
  · have hne : inv B b ≠ orbRep B b := by rw [← h]; exact hb
    rw [if_neg hne, if_pos h]
  · have hne : b ≠ orbRep B b := by
      intro h
      exact hr_free (hEq.symm.trans h)
    have hinv_eq : inv B b = orbRep B b :=
      (congrArg (inv B) hEq).trans (inv_inv B (orbRep B b))
    rw [if_pos hinv_eq, if_neg hne, inv_inv]

lemma freeOrbitLift_map {B X Y : M} (p : X ⟶ Y) (v : B ⟶ Y)
    (hp : Function.Surjective (app p)) (b : U B) :
    app p (freeOrbitLift p v hp b) = app v b := by
  classical
  have hbr := eq_or_eq_inv_orbRep B b
  unfold freeOrbitLift
  by_cases h : b = orbRep B b
  · rw [if_pos h, freeOrbitChoose_spec, ← h]
  · rw [if_neg h]
    have hEq : b = inv B (orbRep B b) := hbr.resolve_left h
    rw [map_inv p, freeOrbitChoose_spec p v hp (orbRep B b), ← map_inv v, ← hEq]

lemma inj_of_isC_isW {A B : M} (i : A ⟶ B) (hiC : isC i) (hiW : isW i) :
    Function.Injective (app i) := by
  intro a₁ a₂ ha
  by_cases h₁ : inv A a₁ = a₁ <;> by_cases h₂ : inv A a₂ = a₂
  · have h := hiW.1 (a₁ := ⟨a₁, h₁⟩) (a₂ := ⟨a₂, h₂⟩) (Subtype.ext ha)
    exact congrArg Subtype.val h
  · exfalso
    have hfree := hiC.1 a₂ h₂
    rw [← ha, ← map_inv i, h₁] at hfree
    exact hfree rfl
  · exfalso
    have hfree := hiC.1 a₁ h₁
    rw [ha, ← map_inv i, h₂] at hfree
    exact hfree rfl
  · exact hiC.2 a₁ a₂ h₁ h₂ ha

lemma lifting_trivCof_fib {A B X Y : M} (i : A ⟶ B) (p : X ⟶ Y)
    (hiC : isC i) (hiW : isW i) (hp : isF p) : HasLiftingProperty i p := by
  constructor
  intro u v sq
  classical
  have hinj : Function.Injective (app i) := inj_of_isC_isW i hiC hiW
  have hsq : ∀ a, app p (app u a) = app v (app i a) :=
    fun a => congrFun (congrArg app sq.w) a
  let hfun : U B → U X := fun b =>
    if hb : ∃ a, app i a = b then app u (Classical.choose hb)
    else freeOrbitLift p v hp b
  have hfun_eq : ∀ a, hfun (app i a) = app u a := by
    intro a
    have hex : ∃ a', app i a' = app i a := ⟨a, rfl⟩
    dsimp [hfun]
    rw [dif_pos hex]
    have ha : Classical.choose hex = a := hinj (Classical.choose_spec hex)
    rw [ha]
  have hrange_inv : ∀ b, (∃ a, app i a = inv B b) ↔ (∃ a, app i a = b) := by
    intro b
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨inv A a, ?_⟩
      rw [map_inv i, ha, inv_inv]
    · rintro ⟨a, ha⟩
      refine ⟨inv A a, ?_⟩
      rw [map_inv i, ha]
  have hfun_inv : ∀ b, hfun (inv B b) = inv X (hfun b) := by
    intro b
    by_cases hex : ∃ a, app i a = b
    · obtain ⟨a, rfl⟩ := hex
      rw [← map_inv i, hfun_eq, hfun_eq, map_inv u]
    · have hex' : ¬ ∃ a, app i a = inv B b := fun h => hex ((hrange_inv b).mp h)
      have hb_free : inv B b ≠ b := by
        intro hfix
        obtain ⟨⟨a, ha⟩, hab⟩ := hiW.2 ⟨b, hfix⟩
        exact hex ⟨a, congrArg Subtype.val hab⟩
      dsimp [hfun]
      rw [dif_neg hex', dif_neg hex]
      exact freeOrbitLift_inv p v hp hb_free
  let h : B ⟶ X := mkHom hfun hfun_inv
  refine ⟨⟨{ l := h, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply hom_ext_M
    intro a
    exact hfun_eq a
  · apply hom_ext_M
    intro b
    change app p (hfun b) = app v b
    by_cases hex : ∃ a, app i a = b
    · obtain ⟨a, rfl⟩ := hex
      rw [hfun_eq a, hsq a]
    · dsimp [hfun]
      rw [dif_neg hex]
      exact freeOrbitLift_map p v hp b

lemma lifting_cof_trivFib {A B X Y : M} (i : A ⟶ B) (p : X ⟶ Y)
    (hiC : isC i) (hpF : isF p) (hpW : isW p) : HasLiftingProperty i p := by
  constructor
  intro u v sq
  classical
  have hsq : ∀ a, app p (app u a) = app v (app i a) :=
    fun a => congrFun (congrArg app sq.w) a
  have hrange_inv : ∀ b, (∃ a, app i a = inv B b) ↔ (∃ a, app i a = b) := by
    intro b
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨inv A a, ?_⟩
      rw [map_inv i, ha, inv_inv]
    · rintro ⟨a, ha⟩
      refine ⟨inv A a, ?_⟩
      rw [map_inv i, ha]
  let hfun : U B → U X := fun b =>
    if hfix : inv B b = b then
      (Classical.choose (hpW.2 ⟨app v b, by rw [← map_inv v, hfix]⟩)).1
    else if hex : ∃ a, app i a = b then
      app u (Classical.choose hex)
    else
      freeOrbitLift p v hpF b
  have hfun_fix : ∀ b (hfix : inv B b = b),
      inv X (hfun b) = hfun b ∧ app p (hfun b) = app v b := by
    intro b hfix
    dsimp [hfun]
    rw [dif_pos hfix]
    set x := Classical.choose (hpW.2 ⟨app v b, by rw [← map_inv v, hfix]⟩)
    have hx := Classical.choose_spec (hpW.2 ⟨app v b, by rw [← map_inv v, hfix]⟩)
    exact ⟨x.2, congrArg Subtype.val hx⟩
  have hfree_preimage : ∀ b, inv B b ≠ b → ∀ a, app i a = b → inv A a ≠ a := by
    intro b hb a ha hfa
    apply hb
    rw [← ha, ← map_inv i, hfa]
  have hfun_inv : ∀ b, hfun (inv B b) = inv X (hfun b) := by
    intro b
    by_cases hfix : inv B b = b
    · rw [hfix]
      exact (hfun_fix b hfix).1.symm
    · have hfix' : inv B (inv B b) ≠ inv B b := by
        rw [inv_inv]
        exact fun h => hfix h.symm
      by_cases hex : ∃ a, app i a = b
      · have hex' : ∃ a, app i a = inv B b := (hrange_inv b).mpr hex
        dsimp [hfun]
        rw [dif_neg hfix', dif_pos hex', dif_neg hfix, dif_pos hex]
        set a₁ := Classical.choose hex'
        set a₂ := Classical.choose hex
        have ha₁ : app i a₁ = inv B b := Classical.choose_spec hex'
        have ha₂ : app i a₂ = b := Classical.choose_spec hex
        have hfa₁ : inv A a₁ ≠ a₁ := hfree_preimage _ hfix' a₁ ha₁
        have hfa₂ : inv A (inv A a₂) ≠ inv A a₂ := by
          rw [inv_inv]
          have hf2 := hfree_preimage b hfix a₂ ha₂
          exact fun h => hf2 h.symm
        have heq : a₁ = inv A a₂ := hiC.2 a₁ (inv A a₂) hfa₁ hfa₂ (by rw [ha₁, map_inv i, ha₂])
        rw [heq, map_inv u]
      · have hex' : ¬ ∃ a, app i a = inv B b := fun h => hex ((hrange_inv b).mp h)
        dsimp [hfun]
        rw [dif_neg hfix', dif_neg hex', dif_neg hfix, dif_neg hex]
        exact freeOrbitLift_inv p v hpF hfix
  let h : B ⟶ X := mkHom hfun hfun_inv
  refine ⟨⟨{ l := h, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply hom_ext_M
    intro a
    change hfun (app i a) = app u a
    by_cases hfa : inv A a = a
    · have hfb : inv B (app i a) = app i a := by rw [← map_inv i, hfa]
      have hhf := hfun_fix (app i a) hfb
      have hu_fix : inv X (app u a) = app u a := by rw [← map_inv u, hfa]
      have hpeq : fixMap p ⟨hfun (app i a), hhf.1⟩ = fixMap p ⟨app u a, hu_fix⟩ := by
        apply Subtype.ext
        change app p (hfun (app i a)) = app p (app u a)
        rw [hhf.2, hsq a]
      exact congrArg Subtype.val (hpW.1 hpeq)
    · have hfb : inv B (app i a) ≠ app i a := hiC.1 a hfa
      have hex : ∃ a', app i a' = app i a := ⟨a, rfl⟩
      dsimp [hfun]
      rw [dif_neg hfb, dif_pos hex]
      set a' := Classical.choose hex
      have ha' : app i a' = app i a := Classical.choose_spec hex
      have hfa' : inv A a' ≠ a' := hfree_preimage _ hfb a' ha'
      have heq : a' = a := hiC.2 a' a hfa' hfa ha'
      rw [heq]
  · apply hom_ext_M
    intro b
    change app p (hfun b) = app v b
    by_cases hfix : inv B b = b
    · exact (hfun_fix b hfix).2
    · by_cases hex : ∃ a, app i a = b
      · dsimp [hfun]
        rw [dif_neg hfix, dif_pos hex]
        rw [hsq, Classical.choose_spec hex]
      · dsimp [hfun]
        rw [dif_neg hfix, dif_neg hex]
        exact freeOrbitLift_map p v hpF b

/-- Factorization of any morphism in `M` into a trivial cofibration followed by a fibration. -/
def facTrivCofFib {X Y : M} (f : X ⟶ Y) :
    MorphismProperty.MapFactorizationData (isC ⊓ isW) isF f := by
  let Z : M := mkObj (U X ⊕ (Bool × U Y))
    (fun z => match z with
      | Sum.inl x => Sum.inl (inv X x)
      | Sum.inr (b, y) => Sum.inr (!b, y))
    (fun z => by
      cases z with
      | inl x => simp [inv_inv]
      | inr p => cases p with | mk b y => cases b <;> rfl)
  let i : X ⟶ Z := mkHom Sum.inl (fun _ => rfl)
  let p : Z ⟶ Y := mkHom
    (fun z => match z with
      | Sum.inl x => app f x
      | Sum.inr (false, y) => y
      | Sum.inr (true, y) => inv Y y)
    (fun z => by
      cases z with
      | inl x => exact map_inv f x
      | inr q =>
        cases q with
        | mk b y =>
          cases b
          · rfl
          · exact (inv_inv Y y).symm)
  refine
    { Z := Z
      i := i
      p := p
      fac := by
        apply hom_ext_M
        intro x
        rfl
      hi := ?_
      hp := ?_ }
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro x hx hfix
      exact hx (Sum.inl.inj hfix)
    · intro x₁ x₂ _ _ h
      exact Sum.inl.inj h
    · intro a₁ a₂ h
      apply Subtype.ext
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩
      cases z with
      | inl x =>
        refine ⟨⟨x, Sum.inl.inj hz⟩, rfl⟩
      | inr q =>
        cases q with
        | mk b y =>
          cases b <;> cases hz
  · intro y
    exact ⟨Sum.inr (false, y), rfl⟩

/-- Factorization of any morphism in `M` into a cofibration followed by a trivial fibration. -/
noncomputable def facCofTrivFib {X Y : M} (f : X ⟶ Y) :
    MorphismProperty.MapFactorizationData isC (isF ⊓ isW) f := by
  classical
  let FreeX := {x : U X // inv X x ≠ x}
  let σZ : Fix Y ⊕ (FreeX ⊕ (Bool × U Y)) → Fix Y ⊕ (FreeX ⊕ (Bool × U Y))
    | Sum.inl y => Sum.inl y
    | Sum.inr (Sum.inl x) =>
        Sum.inr (Sum.inl ⟨inv X x.1, fun h => x.2 (by rw [inv_inv] at h; exact h.symm)⟩)
    | Sum.inr (Sum.inr (b, y)) => Sum.inr (Sum.inr (!b, y))
  have hσZ : ∀ z, σZ (σZ z) = z := by
    intro z
    cases z with
    | inl y => rfl
    | inr q =>
      cases q with
      | inl x =>
        apply congrArg (Sum.inr ∘ Sum.inl)
        apply Subtype.ext
        exact inv_inv X x.1
      | inr p =>
        cases p with
        | mk b y => cases b <;> rfl
  let Z : M := mkObj (Fix Y ⊕ (FreeX ⊕ (Bool × U Y))) σZ hσZ
  let ifun : U X → Fix Y ⊕ (FreeX ⊕ (Bool × U Y)) := fun x =>
    if hx : inv X x = x then
      Sum.inl ⟨app f x, by rw [← map_inv f, hx]⟩
    else
      Sum.inr (Sum.inl ⟨x, hx⟩)
  have hifun : ∀ x, ifun (inv X x) = σZ (ifun x) := by
    intro x
    by_cases hx : inv X x = x
    · have h1 : ifun (inv X x) = ifun x := congrArg ifun hx
      rw [h1]
      dsimp [ifun]
      rw [dif_pos hx]
    · have hx' : inv X (inv X x) ≠ inv X x := by
        rw [inv_inv]
        exact fun h => hx h.symm
      dsimp [ifun]
      rw [dif_neg hx', dif_neg hx]
  let i : X ⟶ Z := mkHom ifun hifun
  let pfun : Fix Y ⊕ (FreeX ⊕ (Bool × U Y)) → U Y
    | Sum.inl y => y.1
    | Sum.inr (Sum.inl x) => app f x.1
    | Sum.inr (Sum.inr (false, y)) => y
    | Sum.inr (Sum.inr (true, y)) => inv Y y
  have hpfun : ∀ z, pfun (σZ z) = inv Y (pfun z) := by
    intro z
    cases z with
    | inl y => exact y.2.symm
    | inr q =>
      cases q with
      | inl x => exact map_inv f x.1
      | inr r =>
        cases r with
        | mk b y =>
          cases b
          · rfl
          · exact (inv_inv Y y).symm
  let p : Z ⟶ Y := mkHom pfun hpfun
  refine
    { Z := Z
      i := i
      p := p
      fac := by
        apply hom_ext_M
        intro x
        change pfun (ifun x) = app f x
        by_cases hx : inv X x = x
        · dsimp [ifun]
          rw [dif_pos hx]
        · dsimp [ifun]
          rw [dif_neg hx]
      hi := ?_
      hp := ?_ }
  · constructor
    · intro x hx hfix
      change σZ (ifun x) = ifun x at hfix
      dsimp [ifun] at hfix
      rw [dif_neg hx] at hfix
      have hval := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj hfix))
      exact hx hval
    · intro x₁ x₂ hx₁ hx₂ h
      change ifun x₁ = ifun x₂ at h
      dsimp [ifun] at h
      rw [dif_neg hx₁, dif_neg hx₂] at h
      exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro y
      exact ⟨Sum.inr (Sum.inr (false, y)), rfl⟩
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ h
      cases z₁ with
      | inl y₁ =>
        cases z₂ with
        | inl y₂ =>
          apply Subtype.ext
          apply congrArg Sum.inl
          apply Subtype.ext
          exact congrArg Subtype.val h
        | inr q₂ =>
          cases q₂ with
          | inl x₂ =>
            exfalso
            exact x₂.2 (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj hz₂)))
          | inr r₂ =>
            cases r₂ with
            | mk b₂ y₂ => cases b₂ <;> cases hz₂
      | inr q₁ =>
        cases q₁ with
        | inl x₁ =>
          exfalso
          exact x₁.2 (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj hz₁)))
        | inr r₁ =>
          cases r₁ with
          | mk b₁ y₁ => cases b₁ <;> cases hz₁
    · intro y
      exact ⟨⟨Sum.inl y, rfl⟩, rfl⟩

abbrev instModelM : ModelCategory M where
  categoryWithFibrations := ⟨isF⟩
  categoryWithCofibrations := ⟨isC⟩
  categoryWithWeakEquivalences := ⟨isW⟩
  cm1a := inferInstance
  cm1b := inferInstance
  cm2 := isW_twoOutOfThree
  cm3a := isW_retracts
  cm3b := isF_retracts
  cm3c := isC_retracts
  cm4a := fun i p hiC hiW hpF => lifting_trivCof_fib i p hiC.mem hiW.mem hpF.mem
  cm4b := fun i p hiC hpF hpW => lifting_cof_trivFib i p hiC.mem hpF.mem hpW.mem
  cm5a := ⟨fun f => ⟨facTrivCofFib f⟩⟩
  cm5b := ⟨fun f => ⟨facCofTrivFib f⟩⟩

lemma M_isGrothendieckTopos : IsGrothendieckTopos M :=
  ⟨B2, inferInstance, ⊥, ⟨(sheafBotEquivalence _).symm⟩⟩

/-! ### The 1-sorted finitary algebraic theory of commutative monoids -/

inductive CommMonOp : Type
  | zero : CommMonOp
  | add : CommMonOp

abbrev commMonArity : CommMonOp → ℕ
  | .zero => 0
  | .add => 2

abbrev commMonSig : MultisortedSignature where
  SortIdx := PUnit
  Op := CommMonOp
  arity := commMonArity
  dom _ _ := PUnit.unit
  cod _ := PUnit.unit

def termZero {n : ℕ} (ctx : Fin n → PUnit) : Term commMonSig ctx PUnit.unit :=
  Term.app CommMonOp.zero (fun k : Fin 0 => Fin.elim0 k)

def termAdd {n : ℕ} {ctx : Fin n → PUnit}
    (t₁ t₂ : Term commMonSig ctx PUnit.unit) : Term commMonSig ctx PUnit.unit :=
  Term.app CommMonOp.add (fun k => if k = 0 then t₁ else t₂)

inductive CommMonEq : Type
  | assoc : CommMonEq
  | comm : CommMonEq
  | left_id : CommMonEq
  | right_id : CommMonEq

abbrev commMonEqs : CommMonEq → Equation commMonSig
  | .assoc =>
    { n := 3
      ctx := fun _ => PUnit.unit
      sort := PUnit.unit
      lhs := termAdd (termAdd (Term.var 0) (Term.var 1)) (Term.var 2)
      rhs := termAdd (Term.var 0) (termAdd (Term.var 1) (Term.var 2)) }
  | .comm =>
    { n := 2
      ctx := fun _ => PUnit.unit
      sort := PUnit.unit
      lhs := termAdd (Term.var 0) (Term.var 1)
      rhs := termAdd (Term.var 1) (Term.var 0) }
  | .left_id =>
    { n := 1
      ctx := fun _ => PUnit.unit
      sort := PUnit.unit
      lhs := termAdd (termZero _) (Term.var 0)
      rhs := Term.var 0 }
  | .right_id =>
    { n := 1
      ctx := fun _ => PUnit.unit
      sort := PUnit.unit
      lhs := termAdd (Term.var 0) (termZero _)
      rhs := Term.var 0 }

abbrev commMonTheory : FinitaryAlgebraicTheory where
  sig := commMonSig
  EqIdx := CommMonEq
  eqs := commMonEqs

/-! ### Yoneda representation of elements in `M` and algebraic operations on any `commMonTheory`-algebra -/

def freeOrbitObj : M := mkObj C2 (c2Mul C2.s) (fun x => by cases x <;> rfl)

def swapOrbit : freeOrbitObj ⟶ freeOrbitObj :=
  mkHom (c2Mul C2.s) (fun x => by cases x <;> rfl)

def elem {X : M} (x : U X) : freeOrbitObj ⟶ X :=
  mkHom (fun g => match g with | .e => x | .s => inv X x)
    (fun g => by cases g with | e => rfl | s => exact (inv_inv X x).symm)

lemma elem_comp {X Y : M} (x : U X) (f : X ⟶ Y) :
    elem x ≫ f = elem (app f x) := by
  apply hom_ext_M
  intro g
  cases g with
  | e => rfl
  | s => exact map_inv f x

lemma swapOrbit_comp_elem {X : M} (x : U X) :
    swapOrbit ≫ elem x = elem (inv X x) := by
  apply hom_ext_M
  intro g
  cases g with
  | e => rfl
  | s => exact (inv_inv X x).symm

noncomputable def emptyLift (X : M) : freeOrbitObj ⟶ (∏ᶜ fun _ : Fin 0 => X) :=
  Pi.lift (f := fun _ : Fin 0 => X) Fin.elim0

noncomputable def zeroA (A : Algebra commMonTheory M) : U (A.carrier PUnit.unit) :=
  app (emptyLift (A.carrier PUnit.unit) ≫ A.op CommMonOp.zero) C2.e

noncomputable def addA (A : Algebra commMonTheory M)
    (x y : U (A.carrier PUnit.unit)) : U (A.carrier PUnit.unit) :=
  app (Pi.lift (f := fun _ : Fin 2 => A.carrier PUnit.unit)
    (fun k => if k = 0 then elem x else elem y) ≫ A.op CommMonOp.add) C2.e

lemma op_zero_app (A : Algebra commMonTheory M)
    (q : U (∏ᶜ fun _ : Fin 0 => A.carrier PUnit.unit)) :
    app (A.op CommMonOp.zero) q = zeroA A := by
  have h1 : elem q = emptyLift (A.carrier PUnit.unit) := by
    apply Pi.hom_ext
    intro k
    exact Fin.elim0 k
  exact congrFun (congrArg app (congrArg (· ≫ A.op CommMonOp.zero) h1)) C2.e

lemma op_add_app (A : Algebra commMonTheory M)
    (q : U (∏ᶜ fun _ : Fin 2 => A.carrier PUnit.unit)) :
    app (A.op CommMonOp.add) q =
      addA A (app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 0) q)
             (app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 1) q) := by
  have h1 : elem q =
      Pi.lift (f := fun _ : Fin 2 => A.carrier PUnit.unit)
        (fun k => if k = 0 then elem (app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 0) q)
          else elem (app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 1) q)) := by
    apply Pi.hom_ext
    intro k
    rw [Pi.lift_π, elem_comp]
    fin_cases k <;> rfl
  exact congrFun (congrArg app (congrArg (· ≫ A.op CommMonOp.add) h1)) C2.e

lemma inv_zeroA (A : Algebra commMonTheory M) :
    inv (A.carrier PUnit.unit) (zeroA A) = zeroA A := by
  have h : swapOrbit ≫ emptyLift (A.carrier PUnit.unit) = emptyLift (A.carrier PUnit.unit) := by
    apply Pi.hom_ext
    intro k
    exact Fin.elim0 k
  have hm := map_inv (emptyLift (A.carrier PUnit.unit) ≫ A.op CommMonOp.zero) C2.e
  have h2 := congrFun (congrArg app (congrArg (· ≫ A.op CommMonOp.zero) h)) C2.e
  calc inv (A.carrier PUnit.unit) (zeroA A)
      = app (emptyLift (A.carrier PUnit.unit) ≫ A.op CommMonOp.zero) (inv freeOrbitObj C2.e) :=
          hm.symm
    _ = app ((swapOrbit ≫ emptyLift (A.carrier PUnit.unit)) ≫ A.op CommMonOp.zero) C2.e := rfl
    _ = zeroA A := h2

lemma inv_addA (A : Algebra commMonTheory M) (x y : U (A.carrier PUnit.unit)) :
    inv (A.carrier PUnit.unit) (addA A x y) =
      addA A (inv (A.carrier PUnit.unit) x) (inv (A.carrier PUnit.unit) y) := by
  let L : freeOrbitObj ⟶ (∏ᶜ fun _ : Fin 2 => A.carrier PUnit.unit) :=
    Pi.lift (fun k => if k = 0 then elem x else elem y)
  have h : swapOrbit ≫ L =
      Pi.lift (f := fun _ : Fin 2 => A.carrier PUnit.unit)
        (fun k => if k = 0 then elem (inv (A.carrier PUnit.unit) x)
          else elem (inv (A.carrier PUnit.unit) y)) := by
    apply Pi.hom_ext
    intro k
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    fin_cases k <;> simp [swapOrbit_comp_elem]
  have hm := map_inv (L ≫ A.op CommMonOp.add) C2.e
  have h2 := congrFun (congrArg app (congrArg (· ≫ A.op CommMonOp.add) h)) C2.e
  calc inv (A.carrier PUnit.unit) (addA A x y)
      = app (L ≫ A.op CommMonOp.add) (inv freeOrbitObj C2.e) := hm.symm
    _ = app ((swapOrbit ≫ L) ≫ A.op CommMonOp.add) C2.e := rfl
    _ = addA A (inv (A.carrier PUnit.unit) x) (inv (A.carrier PUnit.unit) y) := h2

lemma evalTerm_var_app (A : Algebra commMonTheory M) {n : ℕ}
    (xs : Fin n → U (A.carrier PUnit.unit)) (i : Fin n) :
    app (Pi.lift (f := fun _ : Fin n => A.carrier PUnit.unit) (fun j => elem (xs j)) ≫
      evalTerm A.carrier A.op (Term.var i : Term commMonSig (fun _ => PUnit.unit) PUnit.unit)) C2.e =
      xs i := by
  change app (Pi.lift (fun j => elem (xs j)) ≫ Pi.π _ i) C2.e = xs i
  rw [Pi.lift_π]
  rfl

lemma evalTerm_zero_app (A : Algebra commMonTheory M) {n : ℕ}
    (xs : Fin n → U (A.carrier PUnit.unit)) :
    app (Pi.lift (f := fun _ : Fin n => A.carrier PUnit.unit) (fun j => elem (xs j)) ≫
      evalTerm A.carrier A.op (termZero (fun _ : Fin n => PUnit.unit))) C2.e = zeroA A := by
  dsimp [termZero, evalTerm]
  exact op_zero_app A _

lemma evalTerm_add_app (A : Algebra commMonTheory M) {n : ℕ}
    (xs : Fin n → U (A.carrier PUnit.unit))
    (t₁ t₂ : Term commMonSig (fun _ : Fin n => PUnit.unit) PUnit.unit) :
    app (Pi.lift (f := fun _ : Fin n => A.carrier PUnit.unit) (fun j => elem (xs j)) ≫
      evalTerm A.carrier A.op (termAdd t₁ t₂)) C2.e =
      addA A
        (app (Pi.lift (f := fun _ : Fin n => A.carrier PUnit.unit) (fun j => elem (xs j)) ≫
          evalTerm A.carrier A.op t₁) C2.e)
        (app (Pi.lift (f := fun _ : Fin n => A.carrier PUnit.unit) (fun j => elem (xs j)) ≫
          evalTerm A.carrier A.op t₂) C2.e) := by
  dsimp [termAdd, evalTerm]
  change app (A.op CommMonOp.add)
    (app (Pi.lift (fun j => elem (xs j)) ≫
      Pi.lift (fun k : Fin 2 => evalTerm A.carrier A.op (if k = 0 then t₁ else t₂))) C2.e) = _
  rw [op_add_app A]
  have h0 : app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 0)
      (app (Pi.lift (fun j => elem (xs j)) ≫
        Pi.lift (fun k : Fin 2 => evalTerm A.carrier A.op (if k = 0 then t₁ else t₂))) C2.e) =
      app (Pi.lift (fun j => elem (xs j)) ≫ evalTerm A.carrier A.op t₁) C2.e := by
    have e : (Pi.lift (fun j => elem (xs j)) ≫
        Pi.lift (fun k : Fin 2 => evalTerm A.carrier A.op (if k = 0 then t₁ else t₂))) ≫
        Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 0 =
        Pi.lift (fun j => elem (xs j)) ≫ evalTerm A.carrier A.op t₁ := by
      rw [Category.assoc, Pi.lift_π]
      rfl
    exact congrFun (congrArg app e) C2.e
  have h1 : app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 1)
      (app (Pi.lift (fun j => elem (xs j)) ≫
        Pi.lift (fun k : Fin 2 => evalTerm A.carrier A.op (if k = 0 then t₁ else t₂))) C2.e) =
      app (Pi.lift (fun j => elem (xs j)) ≫ evalTerm A.carrier A.op t₂) C2.e := by
    have e : (Pi.lift (fun j => elem (xs j)) ≫
        Pi.lift (fun k : Fin 2 => evalTerm A.carrier A.op (if k = 0 then t₁ else t₂))) ≫
        Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 1 =
        Pi.lift (fun j => elem (xs j)) ≫ evalTerm A.carrier A.op t₂ := by
      rw [Category.assoc, Pi.lift_π]
      rfl
    exact congrFun (congrArg app e) C2.e
  rw [h0, h1]

lemma addA_comm (A : Algebra commMonTheory M) (x y : U (A.carrier PUnit.unit)) :
    addA A x y = addA A y x := by
  let xs : Fin 2 → U (A.carrier PUnit.unit) := fun k => if k = 0 then x else y
  have heq := A.eq_holds CommMonEq.comm
  have h := congrFun (congrArg app
    (congrArg (Pi.lift (f := fun _ : Fin 2 => A.carrier PUnit.unit) (fun i => elem (xs i)) ≫ ·)
      heq)) C2.e
  simp only [evalTerm_add_app, evalTerm_var_app] at h
  exact h

lemma addA_assoc (A : Algebra commMonTheory M) (x y z : U (A.carrier PUnit.unit)) :
    addA A (addA A x y) z = addA A x (addA A y z) := by
  let xs : Fin 3 → U (A.carrier PUnit.unit) :=
    fun k => match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
  have heq := A.eq_holds CommMonEq.assoc
  have h := congrFun (congrArg app
    (congrArg (Pi.lift (f := fun _ : Fin 3 => A.carrier PUnit.unit) (fun i => elem (xs i)) ≫ ·)
      heq)) C2.e
  simp only [evalTerm_add_app, evalTerm_var_app] at h
  exact h

lemma zeroA_addA (A : Algebra commMonTheory M) (x : U (A.carrier PUnit.unit)) :
    addA A (zeroA A) x = x := by
  let xs : Fin 1 → U (A.carrier PUnit.unit) := fun _ => x
  have heq := A.eq_holds CommMonEq.left_id
  have h := congrFun (congrArg app
    (congrArg (Pi.lift (f := fun _ : Fin 1 => A.carrier PUnit.unit) (fun i => elem (xs i)) ≫ ·)
      heq)) C2.e
  simp only [evalTerm_add_app, evalTerm_zero_app, evalTerm_var_app] at h
  exact h

lemma addA_zeroA (A : Algebra commMonTheory M) (x : U (A.carrier PUnit.unit)) :
    addA A x (zeroA A) = x := by
  rw [addA_comm, zeroA_addA]

lemma hom_zeroA {A B : Algebra commMonTheory M} (f : A ⟶ B) :
    app (f.hom PUnit.unit) (zeroA A) = zeroA B := by
  have h1 := f.map_op CommMonOp.zero
  have h2 := congrFun (congrArg app
    (congrArg (emptyLift (A.carrier PUnit.unit) ≫ ·) h1)) C2.e
  have h3 : app (emptyLift (A.carrier PUnit.unit) ≫
      Limits.Pi.map (fun _ : Fin 0 => f.hom PUnit.unit) ≫ B.op CommMonOp.zero) C2.e = zeroA B :=
    op_zero_app B _
  rw [← h3]
  exact h2.symm

lemma hom_addA {A B : Algebra commMonTheory M} (f : A ⟶ B)
    (x y : U (A.carrier PUnit.unit)) :
    app (f.hom PUnit.unit) (addA A x y) =
      addA B (app (f.hom PUnit.unit) x) (app (f.hom PUnit.unit) y) := by
  have h1 := f.map_op CommMonOp.add
  let L : freeOrbitObj ⟶ (∏ᶜ fun _ : Fin 2 => A.carrier PUnit.unit) :=
    Pi.lift (fun k => if k = 0 then elem x else elem y)
  have h2 := congrFun (congrArg app (congrArg (L ≫ ·) h1)) C2.e
  have h3 : L ≫ Limits.Pi.map (fun _ : Fin 2 => f.hom PUnit.unit) =
      Pi.lift (f := fun _ : Fin 2 => B.carrier PUnit.unit)
        (fun k => if k = 0 then elem (app (f.hom PUnit.unit) x)
          else elem (app (f.hom PUnit.unit) y)) := by
    apply Pi.hom_ext
    intro k
    rw [Category.assoc, Pi.map_π, Pi.lift_π_assoc, Pi.lift_π]
    fin_cases k <;> simp [elem_comp]
  have h4 : app (L ≫ Limits.Pi.map (fun _ : Fin 2 => f.hom PUnit.unit) ≫ B.op CommMonOp.add) C2.e =
      addA B (app (f.hom PUnit.unit) x) (app (f.hom PUnit.unit) y) := by
    rw [← Category.assoc, h3]
    rfl
  rw [← h4]
  exact h2.symm

noncomputable def nsmulA (A : Algebra commMonTheory M) :
    ℕ → U (A.carrier PUnit.unit) → U (A.carrier PUnit.unit)
  | 0, _ => zeroA A
  | n + 1, x => addA A (nsmulA A n x) x

lemma nsmulA_add (A : Algebra commMonTheory M) (m n : ℕ) (x : U (A.carrier PUnit.unit)) :
    nsmulA A (m + n) x = addA A (nsmulA A m x) (nsmulA A n x) := by
  induction n with
  | zero =>
    simp [nsmulA, addA_zeroA]
  | succ n ih =>
    rw [← Nat.add_assoc, nsmulA, ih, nsmulA, addA_assoc]

lemma inv_nsmulA (A : Algebra commMonTheory M) (n : ℕ) (x : U (A.carrier PUnit.unit)) :
    inv (A.carrier PUnit.unit) (nsmulA A n x) = nsmulA A n (inv (A.carrier PUnit.unit) x) := by
  induction n with
  | zero => exact inv_zeroA A
  | succ n ih =>
    dsimp [nsmulA]
    rw [inv_addA, ih]

lemma hom_nsmulA {A B : Algebra commMonTheory M} (f : A ⟶ B)
    (n : ℕ) (x : U (A.carrier PUnit.unit)) :
    app (f.hom PUnit.unit) (nsmulA A n x) = nsmulA B n (app (f.hom PUnit.unit) x) := by
  induction n with
  | zero => exact hom_zeroA f
  | succ n ih =>
    dsimp [nsmulA]
    rw [hom_addA, ih]

/-! ### The concrete commutative monoids `trivAlg` and `freeC2Alg` in `M` -/

def trivObj : M := mkObj PUnit id (fun _ => rfl)

noncomputable def trivAlg : Algebra commMonTheory M where
  carrier _ := trivObj
  op _ := mkHom (fun _ => PUnit.unit) (fun _ => rfl)
  eq_holds _ := by
    apply hom_ext_M
    intro _
    rfl

abbrev freeC2Obj : M := mkObj (ℕ × ℕ) Prod.swap (fun p => by cases p; rfl)

noncomputable def freeC2Add : (∏ᶜ fun _ : Fin 2 => freeC2Obj) ⟶ freeC2Obj :=
  mkHom
    (fun q =>
      let p0 : ℕ × ℕ := app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0) q
      let p1 : ℕ × ℕ := app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1) q
      (p0.1 + p1.1, p0.2 + p1.2))
    (fun q => by
      dsimp
      have h0 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0) (inv _ q) =
          Prod.swap (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0) q) :=
        map_inv (Pi.π (fun _ : Fin 2 => freeC2Obj) 0) q
      have h1 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1) (inv _ q) =
          Prod.swap (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1) q) :=
        map_inv (Pi.π (fun _ : Fin 2 => freeC2Obj) 1) q
      rw [h0, h1]
      rfl)

noncomputable def freeC2Zero : (∏ᶜ fun _ : Fin 0 => freeC2Obj) ⟶ freeC2Obj :=
  mkHom (fun _ => (0, 0)) (fun _ => rfl)

noncomputable def freeC2Op : ∀ o : CommMonOp,
    (∏ᶜ fun _ : Fin (commMonArity o) => freeC2Obj) ⟶ freeC2Obj
  | .zero => freeC2Zero
  | .add => freeC2Add

lemma evalTerm_freeC2_zero {n : ℕ} (q : U (∏ᶜ fun _ : Fin n => freeC2Obj)) :
    app (evalTerm (fun _ => freeC2Obj) freeC2Op
      (termZero (fun _ : Fin n => PUnit.unit))) q = (0, 0) := by
  dsimp [termZero, evalTerm, freeC2Op, freeC2Zero]
  rfl

lemma evalTerm_freeC2_add {n : ℕ}
    (t₁ t₂ : Term commMonSig (fun _ : Fin n => PUnit.unit) PUnit.unit)
    (q : U (∏ᶜ fun _ : Fin n => freeC2Obj)) :
    app (evalTerm (fun _ => freeC2Obj) freeC2Op (termAdd t₁ t₂)) q =
      ((app (evalTerm (fun _ => freeC2Obj) freeC2Op t₁) q).1 +
       (app (evalTerm (fun _ => freeC2Obj) freeC2Op t₂) q).1,
       (app (evalTerm (fun _ => freeC2Obj) freeC2Op t₁) q).2 +
       (app (evalTerm (fun _ => freeC2Obj) freeC2Op t₂) q).2) := by
  dsimp [termAdd, evalTerm, freeC2Op]
  change ((app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
      (app (Pi.lift (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂))) q)).1 +
    (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
      (app (Pi.lift (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂))) q)).1,
    (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
      (app (Pi.lift (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂))) q)).2 +
    (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
      (app (Pi.lift (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂))) q)).2) = _
  have h0 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
      (app (Pi.lift (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂))) q) =
      app (evalTerm (fun _ => freeC2Obj) freeC2Op t₁) q := by
    have e : Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂)) ≫
        Pi.π (fun _ : Fin 2 => freeC2Obj) 0 = evalTerm (fun _ => freeC2Obj) freeC2Op t₁ := by
      rw [Pi.lift_π]
      rfl
    exact congrFun (congrArg app e) q
  have h1 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
      (app (Pi.lift (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂))) q) =
      app (evalTerm (fun _ => freeC2Obj) freeC2Op t₂) q := by
    have e : Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k : Fin 2 => evalTerm (fun _ => freeC2Obj) freeC2Op (if k = 0 then t₁ else t₂)) ≫
        Pi.π (fun _ : Fin 2 => freeC2Obj) 1 = evalTerm (fun _ => freeC2Obj) freeC2Op t₂ := by
      rw [Pi.lift_π]
      rfl
    exact congrFun (congrArg app e) q
  rw [h0, h1]

noncomputable def freeC2Alg : Algebra commMonTheory M where
  carrier _ := freeC2Obj
  op := freeC2Op
  eq_holds e := by
    cases e with
    | assoc =>
      apply hom_ext_M
      intro q
      rw [evalTerm_freeC2_add, evalTerm_freeC2_add, evalTerm_freeC2_add, evalTerm_freeC2_add]
      ext <;> exact Nat.add_assoc _ _ _
    | comm =>
      apply hom_ext_M
      intro q
      rw [evalTerm_freeC2_add, evalTerm_freeC2_add]
      ext <;> exact Nat.add_comm _ _
    | left_id =>
      apply hom_ext_M
      intro q
      rw [evalTerm_freeC2_add, evalTerm_freeC2_zero]
      ext <;> exact Nat.zero_add _
    | right_id =>
      apply hom_ext_M
      intro q
      rw [evalTerm_freeC2_add, evalTerm_freeC2_zero]
      ext <;> exact Nat.add_zero _

noncomputable def unitToFreeC2 : trivAlg ⟶ freeC2Alg where
  hom _ := mkHom (fun _ => (0, 0)) (fun _ => rfl)
  map_op o := by
    cases o with
    | zero =>
      apply hom_ext_M
      intro _
      rfl
    | add =>
      apply hom_ext_M
      intro q
      let z : trivObj ⟶ freeC2Obj := mkHom (fun _ => (0, 0)) (fun _ => rfl)
      have h0 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
          (app (Limits.Pi.map (fun _ : Fin 2 => z)) q) = (0, 0) :=
        congrFun (congrArg app (Pi.map_π (fun _ : Fin 2 => z) (0 : Fin 2))) q
      have h1 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
          (app (Limits.Pi.map (fun _ : Fin 2 => z)) q) = (0, 0) :=
        congrFun (congrArg app (Pi.map_π (fun _ : Fin 2 => z) (1 : Fin 2))) q
      change ((app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
          (app (Limits.Pi.map (fun _ : Fin 2 => z)) q)).1 +
        (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
          (app (Limits.Pi.map (fun _ : Fin 2 => z)) q)).1,
        (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
          (app (Limits.Pi.map (fun _ : Fin 2 => z)) q)).2 +
        (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
          (app (Limits.Pi.map (fun _ : Fin 2 => z)) q)).2) = (0, 0)
      rw [h0, h1]
      rfl

lemma freeC2Alg_addA (p₁ p₂ : ℕ × ℕ) :
    addA freeC2Alg p₁ p₂ = (p₁.1 + p₂.1, p₁.2 + p₂.2) := by
  change ((app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
      (app (Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k => if k = 0 then elem p₁ else elem p₂)) C2.e)).1 +
    (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
      (app (Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k => if k = 0 then elem p₁ else elem p₂)) C2.e)).1,
    (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
      (app (Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k => if k = 0 then elem p₁ else elem p₂)) C2.e)).2 +
    (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
      (app (Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k => if k = 0 then elem p₁ else elem p₂)) C2.e)).2) = _
  have h0 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0)
      (app (Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k => if k = 0 then elem p₁ else elem p₂)) C2.e) = p₁ :=
    congrFun (congrArg app
      (Pi.lift_π (f := fun _ : Fin 2 => freeC2Obj)
        (fun k : Fin 2 => if k = 0 then elem (X := freeC2Obj) p₁ else elem (X := freeC2Obj) p₂)
        (0 : Fin 2))) C2.e
  have h1 : app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1)
      (app (Pi.lift (f := fun _ : Fin 2 => freeC2Obj)
        (fun k => if k = 0 then elem p₁ else elem p₂)) C2.e) = p₂ :=
    congrFun (congrArg app
      (Pi.lift_π (f := fun _ : Fin 2 => freeC2Obj)
        (fun k : Fin 2 => if k = 0 then elem (X := freeC2Obj) p₁ else elem (X := freeC2Obj) p₂)
        (1 : Fin 2))) C2.e
  rw [h0, h1]

lemma freeC2Alg_nsmulA_10 (a : ℕ) : nsmulA freeC2Alg a (1, 0) = (a, 0) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    dsimp [nsmulA]
    rw [ih, freeC2Alg_addA]
    rfl

lemma freeC2Alg_nsmulA_01 (b : ℕ) : nsmulA freeC2Alg b (0, 1) = (0, b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    dsimp [nsmulA]
    rw [ih, freeC2Alg_addA]
    rfl

lemma algHom_ext {A B : Algebra commMonTheory M} {f g : A ⟶ B}
    (h : f.hom PUnit.unit = g.hom PUnit.unit) : f = g := by
  change AlgebraHom A B at f
  change AlgebraHom A B at g
  cases f
  cases g
  congr 1
  funext s
  cases s
  exact h

/-- `unitToFreeC2` lifts against every surjective homomorphism of `C2`-commutative monoids. -/
lemma unitToFreeC2_llp {A B : Algebra commMonTheory M} (p : A ⟶ B)
    (hp : Function.Surjective (app (p.hom PUnit.unit))) :
    HasLiftingProperty unitToFreeC2 p := by
  constructor
  intro u v sq
  obtain ⟨x, hx⟩ := hp (app (v.hom PUnit.unit) (1, 0))
  let hfun : ℕ × ℕ → U (A.carrier PUnit.unit) :=
    fun ab => addA A (nsmulA A ab.1 x) (nsmulA A ab.2 (inv (A.carrier PUnit.unit) x))
  have hh_inv : ∀ ab : ℕ × ℕ,
      hfun (Prod.swap ab) = inv (A.carrier PUnit.unit) (hfun ab) := by
    rintro ⟨a, b⟩
    dsimp [hfun]
    rw [inv_addA, inv_nsmulA, inv_nsmulA, inv_inv, addA_comm]
  have hh_zero : hfun (0, 0) = zeroA A := by
    dsimp [hfun, nsmulA]
    exact zeroA_addA A (zeroA A)
  have hh_add : ∀ ab₁ ab₂ : ℕ × ℕ,
      hfun (ab₁.1 + ab₂.1, ab₁.2 + ab₂.2) = addA A (hfun ab₁) (hfun ab₂) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    dsimp [hfun]
    rw [nsmulA_add, nsmulA_add]
    calc addA A (addA A (nsmulA A a₁ x) (nsmulA A a₂ x))
          (addA A (nsmulA A b₁ (inv _ x)) (nsmulA A b₂ (inv _ x)))
        = addA A (nsmulA A a₁ x)
          (addA A (nsmulA A a₂ x)
            (addA A (nsmulA A b₁ (inv _ x)) (nsmulA A b₂ (inv _ x)))) := addA_assoc A _ _ _
      _ = addA A (nsmulA A a₁ x)
          (addA A (addA A (nsmulA A a₂ x) (nsmulA A b₁ (inv _ x)))
            (nsmulA A b₂ (inv _ x))) := by rw [← addA_assoc A (nsmulA A a₂ x)]
      _ = addA A (nsmulA A a₁ x)
          (addA A (addA A (nsmulA A b₁ (inv _ x)) (nsmulA A a₂ x))
            (nsmulA A b₂ (inv _ x))) := by rw [addA_comm A (nsmulA A a₂ x)]
      _ = addA A (nsmulA A a₁ x)
          (addA A (nsmulA A b₁ (inv _ x))
            (addA A (nsmulA A a₂ x) (nsmulA A b₂ (inv _ x)))) := by rw [addA_assoc A (nsmulA A b₁ _)]
      _ = addA A (addA A (nsmulA A a₁ x) (nsmulA A b₁ (inv _ x)))
          (addA A (nsmulA A a₂ x) (nsmulA A b₂ (inv _ x))) := (addA_assoc A _ _ _).symm
  let hM : freeC2Obj ⟶ A.carrier PUnit.unit := mkHom hfun hh_inv
  let h : freeC2Alg ⟶ A :=
    { hom := fun s => match s with | PUnit.unit => hM
      map_op := fun o => by
        cases o with
        | zero =>
          apply hom_ext_M
          intro q
          change app (A.op CommMonOp.zero) _ = hfun (0, 0)
          rw [op_zero_app A, hh_zero]
        | add =>
          apply hom_ext_M
          intro q
          dsimp [freeC2Alg] at q
          change app (A.op CommMonOp.add) (app (Limits.Pi.map (fun _ : Fin 2 => hM)) q) =
            hfun ((app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0) q).1 +
                  (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1) q).1,
                  (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0) q).2 +
                  (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1) q).2)
          rw [op_add_app A, hh_add]
          have h0 : app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 0)
              (app (Limits.Pi.map (fun _ : Fin 2 => hM)) q) =
              hfun (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 0) q) :=
            congrFun (congrArg app (Pi.map_π (fun _ : Fin 2 => hM) 0)) q
          have h1 : app (Pi.π (fun _ : Fin 2 => A.carrier PUnit.unit) 1)
              (app (Limits.Pi.map (fun _ : Fin 2 => hM)) q) =
              hfun (app (Pi.π (fun _ : Fin 2 => freeC2Obj) 1) q) :=
            congrFun (congrArg app (Pi.map_π (fun _ : Fin 2 => hM) 1)) q
          rw [h0, h1] }
  refine ⟨⟨{ l := h, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply algHom_ext
    apply hom_ext_M
    intro u0
    cases u0
    change hfun (0, 0) = app (u.hom PUnit.unit) PUnit.unit
    rw [hh_zero]
    exact (hom_zeroA u).symm
  · apply algHom_ext
    apply hom_ext_M
    rintro ⟨a, b⟩
    change app (p.hom PUnit.unit) (hfun (a, b)) = app (v.hom PUnit.unit) (a, b)
    dsimp [hfun]
    rw [hom_addA p, hom_nsmulA p, hom_nsmulA p, map_inv (p.hom PUnit.unit), hx]
    have h01 : inv (B.carrier PUnit.unit) (app (v.hom PUnit.unit) (1, 0)) =
        app (v.hom PUnit.unit) (0, 1) := by
      rw [← map_inv (v.hom PUnit.unit) (1, 0)]
      rfl
    have hva : app (v.hom PUnit.unit) (a, 0) =
        nsmulA B a (app (v.hom PUnit.unit) (1, 0)) := by
      rw [← freeC2Alg_nsmulA_10 a]
      exact hom_nsmulA v a (1, 0)
    have hvb : app (v.hom PUnit.unit) (0, b) =
        nsmulA B b (app (v.hom PUnit.unit) (0, 1)) := by
      rw [← freeC2Alg_nsmulA_01 b]
      exact hom_nsmulA v b (0, 1)
    have hvab : app (v.hom PUnit.unit) (a, b) =
        addA B (app (v.hom PUnit.unit) (a, 0)) (app (v.hom PUnit.unit) (0, b)) := by
      have hpair : addA freeC2Alg (a, 0) (0, b) = (a, b) := by
        rw [freeC2Alg_addA]
        exact Prod.ext (Nat.add_zero a) (Nat.zero_add b)
      rw [← hpair]
      exact hom_addA v (a, 0) (0, b)
    rw [h01, ← hva, ← hvb, ← hvab]

lemma no_transfer :
    ¬ @ExistsRightTransferredModelStructure commMonTheory M _ instModelM := by
  let _ : ModelCategory M := instModelM
  rintro ⟨mAlg, hW, hF⟩
  let _ : ModelCategory (Algebra commMonTheory M) := mAlg
  have hllp : (fibrations (Algebra commMonTheory M)).llp unitToFreeC2 := by
    intro A B p hp
    have hpF : Fibration p := (fibration_iff p).mpr hp
    have hpM : Fibration (p.hom PUnit.unit) := (hF p).mp hpF PUnit.unit
    exact unitToFreeC2_llp p hpM.mem
  rw [fibrations_llp] at hllp
  have hwAlg : WeakEquivalence unitToFreeC2 := (weakEquivalence_iff _).mpr hllp.2
  have hwM : WeakEquivalence (unitToFreeC2.hom PUnit.unit) := (hW unitToFreeC2).mp hwAlg PUnit.unit
  have hbij : Function.Bijective (fixMap (unitToFreeC2.hom PUnit.unit)) := hwM.mem
  obtain ⟨⟨u, _⟩, hu⟩ := hbij.2 ⟨(1, 1), rfl⟩
  have h01 : (0, 0) = (1, 1) := congrArg Subtype.val hu
  exact Nat.zero_ne_one (congrArg Prod.fst h01)

end MO441900Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441900.main) := by
  intro h
  exact MO441900Disproof.no_transfer
    (@h MO441900Disproof.M _ MO441900Disproof.instModelM inferInstance inferInstance
      MO441900Disproof.M_isGrothendieckTopos MO441900Disproof.commMonTheory)
