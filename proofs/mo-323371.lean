import OMAStatements.S_mo_323371

/-!
# Disproof of MathOverflow 323371 (Periodic modules in Frobenius algebras)

Credit: @Andyi955

We refute `OMA.S_mo_323371.main` with an explicit 4-dimensional split local Frobenius algebra
`A` over `ℚ`:
  `A = ℚ ⊕ ℚ e₁ ⊕ ℚ e₂ ⊕ ℚ z`,
with radical `J = ℚ e₁ ⊕ ℚ e₂ ⊕ ℚ z` satisfying `J³ = 0`, `z` central with `J z = 0`, and
multiplication on `V = ℚ e₁ ⊕ ℚ e₂` given by the asymmetric non-degenerate bilinear form
  `B(u, v) = u₁ v₁ + 2 u₁ v₂ - 2 u₂ v₁ + u₂ v₂`,   `u * v = B(u, v) z`.

1. `A` is Frobenius via `f(c, x, y, z) = z`.
2. The 4-dimensional module `M = ℚ² ⊕ ℚ²` where `e₁` acts as `I` and `e₂` acts as
   `[[0, -1], [1, 0]]` is finitely generated, indecomposable over `ℚ`, and 1-periodic
   (`Omega(M) ≅ M`).
3. No submodule `N ⊆ A` is indecomposable and periodic:
   - `N = 0` is not nontrivial.
   - `N = A` is projective, so all its syzygies are `0`.
   - `N = ℚ z` (dim 1) and `N = J` (dim 3) satisfy `dim (N / J N) > dim (J N)` and `z N = 0`,
     forcing `dim (Omega^n(N) / J Omega^n(N))` to strictly increase with `n`.
   - Every 2-dimensional left ideal `N_w = ℚ w ⊕ ℚ z` (`w ∈ V \ {0}`) has
     `Omega^n(N_w) ≅ N_{R^n w}` where `R = [[2, -1], [1, 2]]` represents multiplication by
     `2 + i`. Since `Im((2 + i)^n) ≡ ±1 (mod 5)` is nonzero for all `n ≥ 1`, `R^n w` is never
     collinear with `w`, and rigidity of `N_w` yields `N_{R^n w} ≇ N_w`.
-/

namespace MO323371Disproof

open OMA.S_mo_323371

/-! ## Section 1: General lemmas on projective covers and syzygies -/

private lemma isSuperfluous_of_le {A P : Type} [Ring A] [AddCommGroup P] [Module A P]
    {K₁ K₂ : Submodule A P} (h : K₁ ≤ K₂) (h₂ : IsSuperfluous K₂) : IsSuperfluous K₁ := by
  intro L hL
  apply h₂ L
  rw [eq_top_iff, ← hL]
  exact sup_le_sup_right h L

private lemma projectiveCover_ker_equiv {A P₁ P₂ M₁ M₂ : Type} [Ring A]
    [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₂] [Module A P₂]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    (π₁ : P₁ →ₗ[A] M₁) (π₂ : P₂ →ₗ[A] M₂)
    (h₁ : IsProjectiveCover π₁) (h₂ : IsProjectiveCover π₂)
    (e : M₁ ≃ₗ[A] M₂) :
    Nonempty (LinearMap.ker π₁ ≃ₗ[A] LinearMap.ker π₂) := by
  have : Module.Projective A P₁ := h₁.1
  have : Module.Projective A P₂ := h₂.1
  let π₁' : P₁ →ₗ[A] M₂ := e.toLinearMap.comp π₁
  obtain ⟨f, hf⟩ := Module.projective_lifting_property π₂ π₁' h₂.2.1
  have hf_surj : Function.Surjective f := by
    have htop : LinearMap.ker π₂ ⊔ LinearMap.range f = ⊤ := by
      rw [eq_top_iff]
      intro p₂ _
      obtain ⟨p₁, hp₁⟩ := h₁.2.1 (e.symm (π₂ p₂))
      have hdiff : p₂ - f p₁ ∈ LinearMap.ker π₂ := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        have hcomp : π₂ (f p₁) = π₁' p₁ := LinearMap.congr_fun hf p₁
        rw [hcomp]
        simp [π₁', hp₁]
      have heq : p₂ = (p₂ - f p₁) + f p₁ := by abel
      rw [heq]
      exact Submodule.add_mem_sup hdiff ⟨p₁, rfl⟩
    have hr := h₂.2.2 (LinearMap.range f) htop
    intro p₂
    have : p₂ ∈ LinearMap.range f := by rw [hr]; trivial
    exact this
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  have hfg : ∀ p₂, f (g p₂) = p₂ := fun p₂ => LinearMap.congr_fun hg p₂
  have hg_surj : Function.Surjective g := by
    have htop : LinearMap.ker π₁ ⊔ LinearMap.range g = ⊤ := by
      rw [eq_top_iff]
      intro p₁ _
      have hdiff : p₁ - g (f p₁) ∈ LinearMap.ker π₁ := by
        rw [LinearMap.mem_ker]
        apply e.injective
        rw [map_zero]
        have h1 : e (π₁ (p₁ - g (f p₁))) = π₁' (p₁ - g (f p₁)) := rfl
        rw [h1, ← LinearMap.congr_fun hf (p₁ - g (f p₁))]
        change π₂ (f (p₁ - g (f p₁))) = 0
        rw [map_sub, hfg, sub_self, map_zero]
      have heq : p₁ = (p₁ - g (f p₁)) + g (f p₁) := by abel
      rw [heq]
      exact Submodule.add_mem_sup hdiff ⟨f p₁, rfl⟩
    have hr := h₁.2.2 (LinearMap.range g) htop
    intro p₁
    have : p₁ ∈ LinearMap.range g := by rw [hr]; trivial
    exact this
  have hgf : ∀ p₁, g (f p₁) = p₁ := by
    intro p₁
    obtain ⟨p₂, rfl⟩ := hg_surj p₁
    rw [hfg]
  refine ⟨{
    toFun := fun x => ⟨f x.1, by
      rw [LinearMap.mem_ker]
      have hcomp : π₂ (f x.1) = π₁' x.1 := LinearMap.congr_fun hf x.1
      rw [hcomp]
      simp [π₁', LinearMap.mem_ker.mp x.2]⟩
    map_add' := fun x y => by ext; exact map_add f x.1 y.1
    map_smul' := fun a x => by ext; exact map_smul f a x.1
    invFun := fun y => ⟨g y.1, by
      rw [LinearMap.mem_ker]
      apply e.injective
      rw [map_zero]
      have hcomp : π₂ (f (g y.1)) = π₁' (g y.1) := LinearMap.congr_fun hf (g y.1)
      rw [hfg] at hcomp
      exact hcomp.symm.trans (LinearMap.mem_ker.mp y.2)⟩
    left_inv := fun x => by ext; exact hgf x.1
    right_inv := fun y => by ext; exact hfg y.1
  }⟩

private lemma syzygy_equiv_of_projectiveCover {A : Type} [Ring A]
    {M₁ N : ModuleCat.{0} A} {M₂ P₂ : Type}
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup P₂] [Module A P₂]
    (hs : IsSyzygy A M₁ N) (e : M₁ ≃ₗ[A] M₂)
    (π₂ : P₂ →ₗ[A] M₂) (h₂ : IsProjectiveCover π₂) :
    Nonempty (N ≃ₗ[A] LinearMap.ker π₂) := by
  rcases hs with ⟨P₁, π₁, h₁, ⟨e₁⟩⟩
  obtain ⟨e₂⟩ := projectiveCover_ker_equiv π₁ π₂ h₁ h₂ e
  exact ⟨e₁.symm.trans e₂⟩

/-! ## Section 2: The 4-dimensional Frobenius algebra `CounterAlg` over `ℚ` -/

private structure CounterAlg where
  c : ℚ
  x : ℚ
  y : ℚ
  z : ℚ

private lemma CounterAlg.ext {a b : CounterAlg}
    (hc : a.c = b.c) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

private def CounterAlg.zero : CounterAlg := ⟨0, 0, 0, 0⟩
private def CounterAlg.one : CounterAlg := ⟨1, 0, 0, 0⟩
private def CounterAlg.add (a b : CounterAlg) : CounterAlg :=
  ⟨a.c + b.c, a.x + b.x, a.y + b.y, a.z + b.z⟩
private def CounterAlg.neg (a : CounterAlg) : CounterAlg :=
  ⟨-a.c, -a.x, -a.y, -a.z⟩
private def CounterAlg.mul (a b : CounterAlg) : CounterAlg :=
  ⟨a.c * b.c,
   a.c * b.x + a.x * b.c,
   a.c * b.y + a.y * b.c,
   a.c * b.z + a.z * b.c + a.x * b.x + 2 * a.x * b.y - 2 * a.y * b.x + a.y * b.y⟩
private def CounterAlg.qsmul (q : ℚ) (a : CounterAlg) : CounterAlg :=
  ⟨q * a.c, q * a.x, q * a.y, q * a.z⟩

private instance : Zero CounterAlg := ⟨CounterAlg.zero⟩
private instance : One CounterAlg := ⟨CounterAlg.one⟩
private instance : Add CounterAlg := ⟨CounterAlg.add⟩
private instance : Neg CounterAlg := ⟨CounterAlg.neg⟩
private instance : Mul CounterAlg := ⟨CounterAlg.mul⟩

@[simp] private lemma CounterAlg.zero_c : (0 : CounterAlg).c = 0 := rfl
@[simp] private lemma CounterAlg.zero_x : (0 : CounterAlg).x = 0 := rfl
@[simp] private lemma CounterAlg.zero_y : (0 : CounterAlg).y = 0 := rfl
@[simp] private lemma CounterAlg.zero_z : (0 : CounterAlg).z = 0 := rfl
@[simp] private lemma CounterAlg.one_c : (1 : CounterAlg).c = 1 := rfl
@[simp] private lemma CounterAlg.one_x : (1 : CounterAlg).x = 0 := rfl
@[simp] private lemma CounterAlg.one_y : (1 : CounterAlg).y = 0 := rfl
@[simp] private lemma CounterAlg.one_z : (1 : CounterAlg).z = 0 := rfl
@[simp] private lemma CounterAlg.add_c (a b : CounterAlg) : (a + b).c = a.c + b.c := rfl
@[simp] private lemma CounterAlg.add_x (a b : CounterAlg) : (a + b).x = a.x + b.x := rfl
@[simp] private lemma CounterAlg.add_y (a b : CounterAlg) : (a + b).y = a.y + b.y := rfl
@[simp] private lemma CounterAlg.add_z (a b : CounterAlg) : (a + b).z = a.z + b.z := rfl
@[simp] private lemma CounterAlg.neg_c (a : CounterAlg) : (-a).c = -a.c := rfl
@[simp] private lemma CounterAlg.neg_x (a : CounterAlg) : (-a).x = -a.x := rfl
@[simp] private lemma CounterAlg.neg_y (a : CounterAlg) : (-a).y = -a.y := rfl
@[simp] private lemma CounterAlg.neg_z (a : CounterAlg) : (-a).z = -a.z := rfl
@[simp] private lemma CounterAlg.mul_c (a b : CounterAlg) : (a * b).c = a.c * b.c := rfl
@[simp] private lemma CounterAlg.mul_x (a b : CounterAlg) :
    (a * b).x = a.c * b.x + a.x * b.c := rfl
@[simp] private lemma CounterAlg.mul_y (a b : CounterAlg) :
    (a * b).y = a.c * b.y + a.y * b.c := rfl
@[simp] private lemma CounterAlg.mul_z (a b : CounterAlg) :
    (a * b).z = a.c * b.z + a.z * b.c + a.x * b.x + 2 * a.x * b.y - 2 * a.y * b.x + a.y * b.y :=
  rfl

private instance : Ring CounterAlg where
  add_assoc a b d := by apply CounterAlg.ext <;> simp <;> ring
  zero_add a := by apply CounterAlg.ext <;> simp
  add_zero a := by apply CounterAlg.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply CounterAlg.ext <;> simp
  add_comm a b := by apply CounterAlg.ext <;> simp <;> ring
  left_distrib a b d := by apply CounterAlg.ext <;> simp <;> ring
  right_distrib a b d := by apply CounterAlg.ext <;> simp <;> ring
  zero_mul a := by apply CounterAlg.ext <;> simp
  mul_zero a := by apply CounterAlg.ext <;> simp
  mul_assoc a b d := by apply CounterAlg.ext <;> simp <;> ring
  one_mul a := by apply CounterAlg.ext <;> simp
  mul_one a := by apply CounterAlg.ext <;> simp

private instance : SMul ℚ CounterAlg := ⟨CounterAlg.qsmul⟩

@[simp] private lemma CounterAlg.smul_c (q : ℚ) (a : CounterAlg) : (q • a).c = q * a.c := rfl
@[simp] private lemma CounterAlg.smul_x (q : ℚ) (a : CounterAlg) : (q • a).x = q * a.x := rfl
@[simp] private lemma CounterAlg.smul_y (q : ℚ) (a : CounterAlg) : (q • a).y = q * a.y := rfl
@[simp] private lemma CounterAlg.smul_z (q : ℚ) (a : CounterAlg) : (q • a).z = q * a.z := rfl

private def CounterAlg.algHom : ℚ →+* CounterAlg where
  toFun q := ⟨q, 0, 0, 0⟩
  map_one' := rfl
  map_mul' q r := by apply CounterAlg.ext <;> simp
  map_zero' := rfl
  map_add' q r := by apply CounterAlg.ext <;> simp

private instance : Algebra ℚ CounterAlg where
  algebraMap := CounterAlg.algHom
  commutes' q a := by
    apply CounterAlg.ext
    · change q * a.c = a.c * q; ring
    · change q * a.x + 0 * a.c = a.c * 0 + a.x * q; ring
    · change q * a.y + 0 * a.c = a.c * 0 + a.y * q; ring
    · change q * a.z + 0 * a.c + 0 * a.x + 2 * 0 * a.y - 2 * 0 * a.x + 0 * a.y =
        a.c * 0 + a.z * q + a.x * 0 + 2 * a.x * 0 - 2 * a.y * 0 + a.y * 0; ring
  smul_def' q a := by
    apply CounterAlg.ext
    · change q * a.c = q * a.c; rfl
    · change q * a.x = q * a.x + 0 * a.c; ring
    · change q * a.y = q * a.y + 0 * a.c; ring
    · change q * a.z = q * a.z + 0 * a.c + 0 * a.x + 2 * 0 * a.y - 2 * 0 * a.x + 0 * a.y; ring

@[simp] private lemma CounterAlg.algebraMap_c (q : ℚ) : (algebraMap ℚ CounterAlg q).c = q := rfl
@[simp] private lemma CounterAlg.algebraMap_x (q : ℚ) : (algebraMap ℚ CounterAlg q).x = 0 := rfl
@[simp] private lemma CounterAlg.algebraMap_y (q : ℚ) : (algebraMap ℚ CounterAlg q).y = 0 := rfl
@[simp] private lemma CounterAlg.algebraMap_z (q : ℚ) : (algebraMap ℚ CounterAlg q).z = 0 := rfl

private def CounterAlg.equivFin4 : CounterAlg ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun a := ![a.c, a.x, a.y, a.z]
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' q a := by ext i; fin_cases i <;> rfl
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv a := by apply CounterAlg.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private instance : Module.Finite ℚ CounterAlg :=
  Module.Finite.equiv CounterAlg.equivFin4.symm

private lemma CounterAlg.finrank_eq : Module.finrank ℚ CounterAlg = 4 := by
  rw [CounterAlg.equivFin4.finrank_eq, Module.finrank_fin_fun]

private lemma CounterAlg.isFrobenius : IsFrobeniusAlgebra ℚ CounterAlg := by
  refine ⟨{
    toFun := fun a => a.z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }, ?_, ?_⟩
  · intro a ha
    have h1 : (a * ⟨0, 0, 0, 1⟩).z = 0 := ha ⟨0, 0, 0, 1⟩
    have h2 : (a * ⟨1, 0, 0, 0⟩).z = 0 := ha ⟨1, 0, 0, 0⟩
    have h3 : (a * ⟨0, 1, 0, 0⟩).z = 0 := ha ⟨0, 1, 0, 0⟩
    have h4 : (a * ⟨0, 0, 1, 0⟩).z = 0 := ha ⟨0, 0, 1, 0⟩
    simp only [CounterAlg.mul_z] at h1 h2 h3 h4
    apply CounterAlg.ext <;> simp <;> linarith
  · intro b hb
    have h1 : (⟨0, 0, 0, 1⟩ * b).z = 0 := hb ⟨0, 0, 0, 1⟩
    have h2 : (⟨1, 0, 0, 0⟩ * b).z = 0 := hb ⟨1, 0, 0, 0⟩
    have h3 : (⟨0, 1, 0, 0⟩ * b).z = 0 := hb ⟨0, 1, 0, 0⟩
    have h4 : (⟨0, 0, 1, 0⟩ * b).z = 0 := hb ⟨0, 0, 1, 0⟩
    simp only [CounterAlg.mul_z] at h1 h2 h3 h4
    apply CounterAlg.ext <;> simp <;> linarith

private def e1 : CounterAlg := ⟨0, 1, 0, 0⟩
private def e2 : CounterAlg := ⟨0, 0, 1, 0⟩
private def ez : CounterAlg := ⟨0, 0, 0, 1⟩

private lemma ez_mul_rad {a : CounterAlg} (ha : a.c = 0) : ez * a = 0 := by
  apply CounterAlg.ext <;> simp [ez, ha]

private lemma rad_mul_rad {a b : CounterAlg} (ha : a.c = 0) (hb : b.c = 0) :
    a * b = algebraMap ℚ CounterAlg (a * b).z * ez := by
  apply CounterAlg.ext
  · simp [ez, ha]
  · simp [ez, ha, hb]
  · simp [ez, ha, hb]
  · simp only [CounterAlg.mul_z, CounterAlg.algebraMap_c, CounterAlg.algebraMap_x,
      CounterAlg.algebraMap_y, CounterAlg.algebraMap_z, ez, ha, hb]
    ring

/-! ## Section 3: Radical submodules and superfluousness for `CounterAlg`-modules -/

private def radMod (Q : Type) [AddCommGroup Q] [Module CounterAlg Q] :
    Submodule CounterAlg Q :=
  Submodule.span CounterAlg {q : Q | ∃ (a : CounterAlg) (x : Q), a.c = 0 ∧ q = a • x}

private def rad2Mod (Q : Type) [AddCommGroup Q] [Module CounterAlg Q] :
    Submodule CounterAlg Q where
  carrier := {q : Q | ∃ x : Q, q = ez • x}
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, (smul_add ez x y).symm⟩
  zero_mem' := ⟨0, (smul_zero ez).symm⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    refine ⟨algebraMap ℚ CounterAlg a.c • x, ?_⟩
    rw [smul_smul, smul_smul]
    congr 1
    apply CounterAlg.ext <;> simp [ez]

private lemma rad_smul_mem_radMod {Q : Type} [AddCommGroup Q] [Module CounterAlg Q]
    {a : CounterAlg} (ha : a.c = 0) (x : Q) : a • x ∈ radMod Q :=
  Submodule.subset_span ⟨a, x, ha, rfl⟩

private lemma ez_smul_radMod_eq_zero {Q : Type} [AddCommGroup Q] [Module CounterAlg Q]
    {q : Q} (hq : q ∈ radMod Q) : ez • q = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨a, x, ha, rfl⟩
    rw [smul_smul, ez_mul_rad ha, zero_smul]
  · exact smul_zero ez
  · intro x y _ _ hx hy
    rw [smul_add, hx, hy, add_zero]
  · intro a x _ hx
    have hmul : ez * a = algebraMap ℚ CounterAlg a.c * ez := by
      apply CounterAlg.ext <;> simp [ez]
    rw [smul_smul, hmul, ← smul_smul, hx, smul_zero]

private lemma rad_smul_radMod_mem_rad2 {Q : Type} [AddCommGroup Q] [Module CounterAlg Q]
    {q : Q} (hq : q ∈ radMod Q) : ∀ a : CounterAlg, a.c = 0 → a • q ∈ rad2Mod Q := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨b, x, hb, rfl⟩ a ha
    rw [smul_smul, rad_mul_rad ha hb]
    have hcomm : algebraMap ℚ CounterAlg (a * b).z * ez =
        ez * algebraMap ℚ CounterAlg (a * b).z := by
      apply CounterAlg.ext <;> simp [ez]
    rw [hcomm, ← smul_smul]
    exact ⟨algebraMap ℚ CounterAlg (a * b).z • x, rfl⟩
  · intro a _
    rw [smul_zero]
    exact (rad2Mod Q).zero_mem
  · intro x y _ _ hx hy a ha
    rw [smul_add]
    exact (rad2Mod Q).add_mem (hx a ha) (hy a ha)
  · intro c x _ hx a ha
    rw [smul_smul]
    exact hx (a * c) (by simp [ha])

private lemma isSuperfluous_radMod (Q : Type) [AddCommGroup Q] [Module CounterAlg Q] :
    IsSuperfluous (radMod Q) := by
  intro L hL
  have hrad2 : rad2Mod Q ≤ L := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ radMod Q ⊔ L := by rw [hL]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨r, hr, l, hl, rfl⟩
    rw [smul_add, ez_smul_radMod_eq_zero hr, zero_add]
    exact L.smul_mem ez hl
  have hrad : radMod Q ≤ L := by
    rw [radMod, Submodule.span_le]
    rintro _ ⟨a, x, ha, rfl⟩
    have hx : x ∈ radMod Q ⊔ L := by rw [hL]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨r, hr, l, hl, rfl⟩
    rw [smul_add]
    exact L.add_mem (hrad2 (rad_smul_radMod_mem_rad2 hr a ha)) (L.smul_mem a hl)
  rw [eq_top_iff, ← hL]
  exact sup_le hrad le_rfl

private lemma map_radMod_le {Q₁ Q₂ : Type} [AddCommGroup Q₁] [Module CounterAlg Q₁]
    [AddCommGroup Q₂] [Module CounterAlg Q₂] (f : Q₁ →ₗ[CounterAlg] Q₂) :
    Submodule.map f (radMod Q₁) ≤ radMod Q₂ := by
  rw [Submodule.map_le_iff_le_comap, radMod, Submodule.span_le]
  rintro _ ⟨a, x, ha, rfl⟩
  change f (a • x) ∈ radMod Q₂
  rw [map_smul]
  exact rad_smul_mem_radMod ha (f x)

private lemma map_radMod_equiv {Q₁ Q₂ : Type} [AddCommGroup Q₁] [Module CounterAlg Q₁]
    [AddCommGroup Q₂] [Module CounterAlg Q₂] (e : Q₁ ≃ₗ[CounterAlg] Q₂) :
    Submodule.map e.toLinearMap (radMod Q₁) = radMod Q₂ := by
  apply le_antisymm (map_radMod_le e.toLinearMap)
  intro y hy
  have h := map_radMod_le e.symm.toLinearMap (Submodule.mem_map_of_mem hy)
  exact ⟨e.symm y, h, e.apply_symm_apply y⟩

/-! ## Section 4: The 4-dimensional indecomposable 1-periodic module `CounterMod` -/

private structure CounterMod where
  x1 : ℚ
  x2 : ℚ
  y1 : ℚ
  y2 : ℚ

private lemma CounterMod.ext {u v : CounterMod}
    (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.y1 = v.y1) (h4 : u.y2 = v.y2) : u = v := by
  cases u; cases v; simp_all

private instance : Zero CounterMod := ⟨⟨0, 0, 0, 0⟩⟩
private instance : Add CounterMod :=
  ⟨fun u v => ⟨u.x1 + v.x1, u.x2 + v.x2, u.y1 + v.y1, u.y2 + v.y2⟩⟩
private instance : Neg CounterMod :=
  ⟨fun u => ⟨-u.x1, -u.x2, -u.y1, -u.y2⟩⟩

@[simp] private lemma CounterMod.zero_x1 : (0 : CounterMod).x1 = 0 := rfl
@[simp] private lemma CounterMod.zero_x2 : (0 : CounterMod).x2 = 0 := rfl
@[simp] private lemma CounterMod.zero_y1 : (0 : CounterMod).y1 = 0 := rfl
@[simp] private lemma CounterMod.zero_y2 : (0 : CounterMod).y2 = 0 := rfl
@[simp] private lemma CounterMod.add_x1 (u v : CounterMod) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] private lemma CounterMod.add_x2 (u v : CounterMod) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp] private lemma CounterMod.add_y1 (u v : CounterMod) : (u + v).y1 = u.y1 + v.y1 := rfl
@[simp] private lemma CounterMod.add_y2 (u v : CounterMod) : (u + v).y2 = u.y2 + v.y2 := rfl
@[simp] private lemma CounterMod.neg_x1 (u : CounterMod) : (-u).x1 = -u.x1 := rfl
@[simp] private lemma CounterMod.neg_x2 (u : CounterMod) : (-u).x2 = -u.x2 := rfl
@[simp] private lemma CounterMod.neg_y1 (u : CounterMod) : (-u).y1 = -u.y1 := rfl
@[simp] private lemma CounterMod.neg_y2 (u : CounterMod) : (-u).y2 = -u.y2 := rfl

private instance : AddCommGroup CounterMod where
  add_assoc u v w := by apply CounterMod.ext <;> simp <;> ring
  zero_add u := by apply CounterMod.ext <;> simp
  add_zero u := by apply CounterMod.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by apply CounterMod.ext <;> simp
  add_comm u v := by apply CounterMod.ext <;> simp <;> ring

private instance : SMul CounterAlg CounterMod :=
  ⟨fun a m => ⟨a.c * m.x1,
               a.c * m.x2,
               a.c * m.y1 + a.x * m.x1 - a.y * m.x2,
               a.c * m.y2 + a.x * m.x2 + a.y * m.x1⟩⟩

@[simp] private lemma CounterMod.smul_x1 (a : CounterAlg) (m : CounterMod) :
    (a • m).x1 = a.c * m.x1 := rfl
@[simp] private lemma CounterMod.smul_x2 (a : CounterAlg) (m : CounterMod) :
    (a • m).x2 = a.c * m.x2 := rfl
@[simp] private lemma CounterMod.smul_y1 (a : CounterAlg) (m : CounterMod) :
    (a • m).y1 = a.c * m.y1 + a.x * m.x1 - a.y * m.x2 := rfl
@[simp] private lemma CounterMod.smul_y2 (a : CounterAlg) (m : CounterMod) :
    (a • m).y2 = a.c * m.y2 + a.x * m.x2 + a.y * m.x1 := rfl

private instance : Module CounterAlg CounterMod where
  one_smul m := by apply CounterMod.ext <;> simp
  mul_smul a b m := by apply CounterMod.ext <;> simp <;> ring
  smul_zero a := by apply CounterMod.ext <;> simp
  smul_add a u v := by apply CounterMod.ext <;> simp <;> ring
  add_smul a b m := by apply CounterMod.ext <;> simp <;> ring
  zero_smul m := by apply CounterMod.ext <;> simp

private def piM : (Fin 2 → CounterAlg) →ₗ[CounterAlg] CounterMod where
  toFun v := v 0 • (⟨1, 0, 0, 0⟩ : CounterMod) + v 1 • (⟨0, 1, 0, 0⟩ : CounterMod)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

private lemma piM_apply (v : Fin 2 → CounterAlg) :
    piM v = ⟨(v 0).c, (v 1).c, (v 0).x - (v 1).y, (v 1).x + (v 0).y⟩ := by
  apply CounterMod.ext <;> simp [piM] <;> ring

private lemma piM_surjective : Function.Surjective piM := by
  intro m
  refine ⟨![⟨m.x1, m.y1, 0, 0⟩, ⟨m.x2, m.y2, 0, 0⟩], ?_⟩
  rw [piM_apply]
  apply CounterMod.ext <;> simp

private instance : Module.Finite CounterAlg CounterMod :=
  Module.Finite.of_surjective piM piM_surjective

private lemma piM_isProjectiveCover : IsProjectiveCover piM := by
  refine ⟨inferInstance, piM_surjective, ?_⟩
  apply isSuperfluous_of_le _ (isSuperfluous_radMod (Fin 2 → CounterAlg))
  intro v hv
  rw [LinearMap.mem_ker, piM_apply] at hv
  have hc0 : (v 0).c = 0 := congrArg CounterMod.x1 hv
  have hc1 : (v 1).c = 0 := congrArg CounterMod.x2 hv
  have hv_eq : v = v 0 • Pi.single (0 : Fin 2) (1 : CounterAlg) +
      v 1 • Pi.single (1 : Fin 2) (1 : CounterAlg) := by
    funext i
    fin_cases i <;> simp
  rw [hv_eq]
  exact (radMod (Fin 2 → CounterAlg)).add_mem
    (rad_smul_mem_radMod hc0 _) (rad_smul_mem_radMod hc1 _)

private def counterModSyzygyEquiv : CounterMod ≃ₗ[CounterAlg] LinearMap.ker piM where
  toFun m := ⟨![⟨0, m.x1, -m.x2, m.y1 - 2 * m.y2⟩, ⟨0, m.x2, m.x1, 2 * m.y1 + m.y2⟩], by
    rw [LinearMap.mem_ker, piM_apply]
    apply CounterMod.ext <;> simp⟩
  map_add' u v := by
    apply Subtype.ext; funext i
    fin_cases i <;> (apply CounterAlg.ext <;> simp <;> ring)
  map_smul' a m := by
    apply Subtype.ext; funext i
    fin_cases i
    · apply CounterAlg.ext
      · simp
      · simp
      · simp
      · simp; ring
    · apply CounterAlg.ext
      · simp
      · simp
      · simp
      · simp; ring
  invFun v := ⟨(v.1 0).x, (v.1 1).x,
    ((v.1 0).z + 2 * (v.1 1).z) / 5,
    (-2 * (v.1 0).z + (v.1 1).z) / 5⟩
  left_inv m := by
    apply CounterMod.ext
    · rfl
    · rfl
    · simp; ring
    · simp; ring
  right_inv v := by
    have hv := LinearMap.mem_ker.mp v.2
    rw [piM_apply] at hv
    have hc0 : (v.1 0).c = 0 := congrArg CounterMod.x1 hv
    have hc1 : (v.1 1).c = 0 := congrArg CounterMod.x2 hv
    have hxy : (v.1 0).x - (v.1 1).y = 0 := congrArg CounterMod.y1 hv
    have hyx : (v.1 1).x + (v.1 0).y = 0 := congrArg CounterMod.y2 hv
    apply Subtype.ext; funext i
    fin_cases i <;> (apply CounterAlg.ext <;> simp <;> linarith)

private lemma counterMod_isPeriodic :
    IsPeriodic CounterAlg (ModuleCat.of CounterAlg CounterMod) := by
  exact Relation.TransGen.single
    ⟨ModuleCat.of CounterAlg (Fin 2 → CounterAlg), piM, piM_isProjectiveCover,
      ⟨counterModSyzygyEquiv.symm⟩⟩

private lemma counterMod_isIndecomposable : IsIndecomposable CounterAlg CounterMod := by
  refine ⟨⟨⟨1, 0, 0, 0⟩, 0, by intro h; have := congrArg CounterMod.x1 h; norm_num at this⟩, ?_⟩
  intro L₁ L₂ hcompl
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hL₁, hL₂⟩
  have hex : ∀ (L M : Submodule CounterAlg CounterMod),
      L ⊔ M = ⊤ → L ⊓ M = ⊥ → L ≠ ⊥ → ∃ u ∈ L, u.x1 ≠ 0 ∨ u.x2 ≠ 0 := by
    intro L M hsup hinf hne
    by_contra htop0
    push Not at htop0
    have hmem : ∃ w ∈ L, w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [eq_bot_iff]
      intro w hw
      exact hall w hw
    rcases hmem with ⟨w, hwL, hw0⟩
    have hw1 : w.x1 = 0 := (htop0 w hwL).1
    have hw2 : w.x2 = 0 := (htop0 w hwL).2
    have hdecomp : (⟨w.y1, w.y2, 0, 0⟩ : CounterMod) ∈ L ⊔ M := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hdecomp with ⟨u, huL, v, hvM, huv⟩
    have hu1 : u.x1 = 0 := (htop0 u huL).1
    have hu2 : u.x2 = 0 := (htop0 u huL).2
    have hv1 : v.x1 = w.y1 := by
      have := congrArg CounterMod.x1 huv; simp [hu1] at this; exact this
    have hv2 : v.x2 = w.y2 := by
      have := congrArg CounterMod.x2 huv; simp [hu2] at this; exact this
    have hev : e1 • v = w := by
      apply CounterMod.ext <;> simp [e1, hv1, hv2, hw1, hw2]
    have hwM : w ∈ M := by rw [← hev]; exact M.smul_mem e1 hvM
    have hwbot : w ∈ L ⊓ M := ⟨hwL, hwM⟩
    rw [hinf, Submodule.mem_bot] at hwbot
    exact hw0 hwbot
  obtain ⟨u, huL₁, hu_nz⟩ := hex L₁ L₂ hcompl.sup_eq_top hcompl.inf_eq_bot hL₁
  obtain ⟨w, hwL₂, hw_nz⟩ := hex L₂ L₁ (by rw [sup_comm]; exact hcompl.sup_eq_top)
    (by rw [inf_comm]; exact hcompl.inf_eq_bot) hL₂
  have hden : u.x1 ^ 2 + u.x2 ^ 2 ≠ 0 := by
    rcases hu_nz with h | h <;> positivity
  let α : ℚ := (u.x1 * w.x1 + u.x2 * w.x2) / (u.x1 ^ 2 + u.x2 ^ 2)
  let β : ℚ := (u.x1 * w.x2 - u.x2 * w.x1) / (u.x1 ^ 2 + u.x2 ^ 2)
  have hcomb : (algebraMap ℚ CounterAlg α * e1 + algebraMap ℚ CounterAlg β * e2) • u =
      e1 • w := by
    apply CounterMod.ext
    · simp [e1, e2]
    · simp [e1, e2]
    · simp only [e1, e2, CounterMod.smul_y1, CounterAlg.add_c, CounterAlg.add_x, CounterAlg.add_y,
        CounterAlg.mul_c, CounterAlg.mul_x, CounterAlg.mul_y, CounterAlg.algebraMap_c,
        CounterAlg.algebraMap_x, CounterAlg.algebraMap_y, zero_mul, mul_zero, add_zero, zero_add,
        mul_one, sub_zero, α, β]
      field_simp [hden]
      ring
    · simp only [e1, e2, CounterMod.smul_y2, CounterAlg.add_c, CounterAlg.add_x, CounterAlg.add_y,
        CounterAlg.mul_c, CounterAlg.mul_x, CounterAlg.mul_y, CounterAlg.algebraMap_c,
        CounterAlg.algebraMap_x, CounterAlg.algebraMap_y, zero_mul, mul_zero, add_zero, zero_add,
        mul_one, α, β]
      field_simp [hden]
      ring
  have hw_in_L₁ : e1 • w ∈ L₁ := by
    rw [← hcomb]
    exact L₁.smul_mem _ huL₁
  have hw_in_L₂ : e1 • w ∈ L₂ := L₂.smul_mem e1 hwL₂
  have hw_zero : e1 • w = 0 := by
    have hmem : e1 • w ∈ L₁ ⊓ L₂ := ⟨hw_in_L₁, hw_in_L₂⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hwx1 : w.x1 = 0 := by
    have := congrArg CounterMod.y1 hw_zero; simp [e1] at this; exact this
  have hwx2 : w.x2 = 0 := by
    have := congrArg CounterMod.y2 hw_zero; simp [e1] at this; exact this
  rcases hw_nz with h | h
  · exact h hwx1
  · exact h hwx2

/-! ## Section 5: Case `N = ⊤` (projective regular module) -/

private lemma subsingleton_of_syzygy_top {Y : ModuleCat.{0} CounterAlg}
    (hs : IsSyzygy CounterAlg (ModuleCat.of CounterAlg (⊤ : Submodule CounterAlg CounterAlg)) Y) :
    Subsingleton Y := by
  have hcov : IsProjectiveCover (LinearMap.id : CounterAlg →ₗ[CounterAlg] CounterAlg) := by
    refine ⟨inferInstance, Function.surjective_id, ?_⟩
    rw [LinearMap.ker_id]
    intro L hL
    simpa using hL
  obtain ⟨e⟩ := syzygy_equiv_of_projectiveCover hs Submodule.topEquiv LinearMap.id hcov
  have : Subsingleton (LinearMap.ker (LinearMap.id : CounterAlg →ₗ[CounterAlg] CounterAlg)) := by
    rw [LinearMap.ker_id]
    infer_instance
  exact e.toEquiv.subsingleton

private lemma subsingleton_of_syzygy_subsingleton {X Y : ModuleCat.{0} CounterAlg}
    [Subsingleton X] (hs : IsSyzygy CounterAlg X Y) : Subsingleton Y := by
  let π₀ : (Fin 0 → CounterAlg) →ₗ[CounterAlg] X := 0
  have hcov : IsProjectiveCover π₀ := by
    refine ⟨inferInstance, fun x => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
    intro L _
    rw [eq_top_iff]
    intro v _
    have : v = 0 := Subsingleton.elim v 0
    rw [this]
    exact L.zero_mem
  obtain ⟨e⟩ := syzygy_equiv_of_projectiveCover hs (LinearEquiv.refl CounterAlg X) π₀ hcov
  exact e.toEquiv.subsingleton

private lemma not_isPeriodic_top :
    ¬ IsPeriodic CounterAlg (ModuleCat.of CounterAlg (⊤ : Submodule CounterAlg CounterAlg)) := by
  intro hper
  have hsub : ∀ {Y : ModuleCat.{0} CounterAlg},
      Relation.TransGen (IsSyzygy CounterAlg)
        (ModuleCat.of CounterAlg (⊤ : Submodule CounterAlg CounterAlg)) Y →
      Subsingleton Y := by
    intro Y h
    induction h with
    | single hs => exact subsingleton_of_syzygy_top hs
    | tail _ hs ih =>
      have : Subsingleton _ := ih
      exact subsingleton_of_syzygy_subsingleton hs
  have : Subsingleton (⊤ : Submodule CounterAlg CounterAlg) := hsub hper
  have h10 : (⟨1, trivial⟩ : (⊤ : Submodule CounterAlg CounterAlg)) = ⟨0, trivial⟩ :=
    Subsingleton.elim _ _
  have := congrArg (fun p => p.1.c) h10
  norm_num at this

/-! ## Section 6: 2-dimensional left ideals `idealOfVec u v` and mod-5 obstruction -/

private def idealOfVec (u v : ℚ) : Submodule CounterAlg CounterAlg where
  carrier := {a : CounterAlg | a.c = 0 ∧ a.x * v = a.y * u}
  add_mem' := by
    rintro a b ⟨hac, haxy⟩ ⟨hbc, hbxy⟩
    exact ⟨by simp [hac, hbc], by simp; linarith⟩
  zero_mem' := ⟨rfl, by simp⟩
  smul_mem' := by
    rintro b a ⟨hac, haxy⟩
    refine ⟨by simp [hac], ?_⟩
    show (b * a).x * v = (b * a).y * u
    simp only [CounterAlg.mul_x, CounterAlg.mul_y, hac, mul_zero, add_zero]
    calc b.c * a.x * v = b.c * (a.x * v) := by ring
      _ = b.c * (a.y * u) := by rw [haxy]
      _ = b.c * a.y * u := by ring

private def idealOfVecCover (u v : ℚ) : CounterAlg →ₗ[CounterAlg] idealOfVec u v where
  toFun a := ⟨a * ⟨0, u, v, 0⟩, ⟨by simp, by simp; ring⟩⟩
  map_add' a b := by apply Subtype.ext; exact add_mul a b _
  map_smul' a b := by apply Subtype.ext; exact mul_assoc a b _

private lemma idealOfVecCover_isProjectiveCover {u v : ℚ} (huv : u ≠ 0 ∨ v ≠ 0) :
    IsProjectiveCover (idealOfVecCover u v) := by
  have hden : u ^ 2 + v ^ 2 ≠ 0 := by rcases huv with h | h <;> positivity
  refine ⟨inferInstance, ?_, ?_⟩
  · rintro ⟨b, hbc, hbxy⟩
    let t : ℚ := (b.x * u + b.y * v) / (u ^ 2 + v ^ 2)
    let s : ℚ := b.z / (u ^ 2 + v ^ 2)
    refine ⟨⟨t, s * u, s * v, 0⟩, ?_⟩
    apply Subtype.ext
    apply CounterAlg.ext
    · simp [idealOfVecCover, hbc]
    · show t * u + s * u * 0 = b.x
      have ht : t * (u ^ 2 + v ^ 2) = b.x * u + b.y * v := div_mul_cancel₀ _ hden
      have hmul : (t * u + s * u * 0) * (u ^ 2 + v ^ 2) = b.x * (u ^ 2 + v ^ 2) := by
        calc (t * u + s * u * 0) * (u ^ 2 + v ^ 2)
            = t * (u ^ 2 + v ^ 2) * u := by ring
          _ = (b.x * u + b.y * v) * u := by rw [ht]
          _ = b.x * u ^ 2 + (b.y * u) * v := by ring
          _ = b.x * u ^ 2 + (b.x * v) * v := by rw [← hbxy]
          _ = b.x * (u ^ 2 + v ^ 2) := by ring
      exact mul_right_cancel₀ hden hmul
    · show t * v + s * v * 0 = b.y
      have ht : t * (u ^ 2 + v ^ 2) = b.x * u + b.y * v := div_mul_cancel₀ _ hden
      have hmul : (t * v + s * v * 0) * (u ^ 2 + v ^ 2) = b.y * (u ^ 2 + v ^ 2) := by
        calc (t * v + s * v * 0) * (u ^ 2 + v ^ 2)
            = t * (u ^ 2 + v ^ 2) * v := by ring
          _ = (b.x * u + b.y * v) * v := by rw [ht]
          _ = (b.x * v) * u + b.y * v ^ 2 := by ring
          _ = (b.y * u) * u + b.y * v ^ 2 := by rw [hbxy]
          _ = b.y * (u ^ 2 + v ^ 2) := by ring
      exact mul_right_cancel₀ hden hmul
    · show t * 0 + 0 * 0 + s * u * u + 2 * (s * u) * v - 2 * (s * v) * u + s * v * v = b.z
      have hs : s * (u ^ 2 + v ^ 2) = b.z := div_mul_cancel₀ _ hden
      calc t * 0 + 0 * 0 + s * u * u + 2 * (s * u) * v - 2 * (s * v) * u + s * v * v
          = s * (u ^ 2 + v ^ 2) := by ring
        _ = b.z := hs
  · apply isSuperfluous_of_le _ (isSuperfluous_radMod CounterAlg)
    intro a ha
    rw [LinearMap.mem_ker] at ha
    have hmul : a * ⟨0, u, v, 0⟩ = 0 := congrArg Subtype.val ha
    have hx : a.c = 0 ∨ u = 0 := by
      have := congrArg CounterAlg.x hmul; simp at this; exact this
    have hy : a.c = 0 ∨ v = 0 := by
      have := congrArg CounterAlg.y hmul; simp at this; exact this
    have hc : a.c = 0 := by
      rcases huv with hu | hv
      · exact hx.resolve_right hu
      · exact hy.resolve_right hv
    have : a = a • (1 : CounterAlg) := by simp
    rw [this]
    exact rad_smul_mem_radMod hc 1

private lemma idealOfVecCover_ker_eq {u v : ℚ} (huv : u ≠ 0 ∨ v ≠ 0) :
    LinearMap.ker (idealOfVecCover u v) = idealOfVec (2 * u - v) (u + 2 * v) := by
  ext a
  constructor
  · intro ha
    have hmul : a * ⟨0, u, v, 0⟩ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    have hx : a.c = 0 ∨ u = 0 := by
      have := congrArg CounterAlg.x hmul; simp at this; exact this
    have hy : a.c = 0 ∨ v = 0 := by
      have := congrArg CounterAlg.y hmul; simp at this; exact this
    have hz : a.x * u + 2 * a.x * v - 2 * a.y * u + a.y * v = 0 := by
      have := congrArg CounterAlg.z hmul; simp at this; exact this
    have hc : a.c = 0 := by
      rcases huv with hu | hv
      · exact hx.resolve_right hu
      · exact hy.resolve_right hv
    exact ⟨hc, by linarith⟩
  · rintro ⟨hc, hxy⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    apply CounterAlg.ext <;> simp [idealOfVecCover, hc]
    linarith

private def rotPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := rotPair n
    (2 * p.1 - p.2, p.1 + 2 * p.2)

private def aZ (n : ℕ) : ℤ := (rotPair n).1
private def bZ (n : ℕ) : ℤ := (rotPair n).2

private lemma aZ_zero : aZ 0 = 1 := rfl
private lemma bZ_zero : bZ 0 = 0 := rfl
private lemma aZ_succ (n : ℕ) : aZ (n + 1) = 2 * aZ n - bZ n := rfl
private lemma bZ_succ (n : ℕ) : bZ (n + 1) = aZ n + 2 * bZ n := rfl

private lemma rotPair_mod5 (n : ℕ) (hn : 1 ≤ n) :
    (aZ n % 5 = 2 ∧ bZ n % 5 = 1) ∨ (aZ n % 5 = 3 ∧ bZ n % 5 = 4) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      left
      decide
    · have hk1 : 1 ≤ k := by omega
      rcases ih hk1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · right
        rw [aZ_succ, bZ_succ]
        omega
      · left
        rw [aZ_succ, bZ_succ]
        omega

private lemma bZ_ne_zero {n : ℕ} (hn : 1 ≤ n) : bZ n ≠ 0 := by
  rcases rotPair_mod5 n hn with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

private lemma aZ_sq_add_bZ_sq_pos (n : ℕ) :
    ((aZ n : ℚ) ^ 2 + (bZ n : ℚ) ^ 2) > 0 := by
  induction n with
  | zero => norm_num [aZ_zero, bZ_zero]
  | succ k ih =>
    rw [aZ_succ, bZ_succ]
    push_cast
    have : (2 * (aZ k : ℚ) - (bZ k : ℚ)) ^ 2 + ((aZ k : ℚ) + 2 * (bZ k : ℚ)) ^ 2 =
        5 * ((aZ k : ℚ) ^ 2 + (bZ k : ℚ) ^ 2) := by ring
    linarith

private lemma rot_vec_nz {u v : ℚ} (huv : u ≠ 0 ∨ v ≠ 0) (n : ℕ) :
    ((aZ n : ℚ) * u - (bZ n : ℚ) * v) ≠ 0 ∨ ((bZ n : ℚ) * u + (aZ n : ℚ) * v) ≠ 0 := by
  have h1 : ((aZ n : ℚ) * u - (bZ n : ℚ) * v) ^ 2 +
      ((bZ n : ℚ) * u + (aZ n : ℚ) * v) ^ 2 =
      ((aZ n : ℚ) ^ 2 + (bZ n : ℚ) ^ 2) * (u ^ 2 + v ^ 2) := by ring
  have h2 : u ^ 2 + v ^ 2 > 0 := by rcases huv with h | h <;> positivity
  have h3 : ((aZ n : ℚ) ^ 2 + (bZ n : ℚ) ^ 2) * (u ^ 2 + v ^ 2) > 0 :=
    mul_pos (aZ_sq_add_bZ_sq_pos n) h2
  by_contra h
  push Not at h
  rcases h with ⟨ha, hb⟩
  rw [ha, hb] at h1
  linarith

private lemma idealOfVec_equiv_collinear {u₁ v₁ u₂ v₂ : ℚ}
    (e : idealOfVec u₁ v₁ ≃ₗ[CounterAlg] idealOfVec u₂ v₂) :
    u₁ * v₂ = v₁ * u₂ := by
  let w₁ : idealOfVec u₁ v₁ := ⟨⟨0, u₁, v₁, 0⟩, ⟨rfl, by ring⟩⟩
  let z₁ : idealOfVec u₁ v₁ := ⟨ez, ⟨rfl, by simp [ez]⟩⟩
  set a : CounterAlg := (e w₁).1
  set b : CounterAlg := (e z₁).1
  have ha_mem : a.c = 0 ∧ a.x * v₂ = a.y * u₂ := (e w₁).2
  have hb_mem : b.c = 0 ∧ b.x * v₂ = b.y * u₂ := (e z₁).2
  have he1z : e1 • z₁ = 0 := by apply Subtype.ext; apply CounterAlg.ext <;> simp [e1, ez, z₁]
  have he2z : e2 • z₁ = 0 := by apply Subtype.ext; apply CounterAlg.ext <;> simp [e2, ez, z₁]
  have hb1 : (e1 * b).z = 0 :=
    congrArg (fun p => p.1.z) (show e1 • e z₁ = 0 by rw [← map_smul, he1z, map_zero])
  have hb2 : (e2 * b).z = 0 :=
    congrArg (fun p => p.1.z) (show e2 • e z₁ = 0 by rw [← map_smul, he2z, map_zero])
  simp only [e1, e2, CounterAlg.mul_z] at hb1 hb2
  have hbx : b.x = 0 := by linarith
  have hby : b.y = 0 := by linarith
  have hbz : b.z ≠ 0 := by
    intro h0
    have hb0 : e z₁ = 0 := by
      apply Subtype.ext
      apply CounterAlg.ext <;> simp [b, hb_mem.1, hbx, hby, h0]
    have hz0 : z₁ = 0 := e.injective (hb0.trans (map_zero e).symm)
    have := congrArg (fun p => p.1.z) hz0
    simp [z₁, ez] at this
  have he1w : e1 • w₁ = algebraMap ℚ CounterAlg (u₁ + 2 * v₁) • z₁ := by
    apply Subtype.ext; apply CounterAlg.ext <;> simp [e1, ez, w₁, z₁]
  have he2w : e2 • w₁ = algebraMap ℚ CounterAlg (-2 * u₁ + v₁) • z₁ := by
    apply Subtype.ext; apply CounterAlg.ext <;> simp [e2, ez, w₁, z₁]
  have hmap1 : e1 • e w₁ = algebraMap ℚ CounterAlg (u₁ + 2 * v₁) • e z₁ := by
    rw [← map_smul, he1w, map_smul]
  have hmap2 : e2 • e w₁ = algebraMap ℚ CounterAlg (-2 * u₁ + v₁) • e z₁ := by
    rw [← map_smul, he2w, map_smul]
  have hq1 := congrArg (fun p => p.1.z) hmap1
  have hq2 := congrArg (fun p => p.1.z) hmap2
  change (e1 * a).z = (algebraMap ℚ CounterAlg (u₁ + 2 * v₁) * b).z at hq1
  change (e2 * a).z = (algebraMap ℚ CounterAlg (-2 * u₁ + v₁) * b).z at hq2
  simp only [e1, e2, CounterAlg.mul_z, CounterAlg.algebraMap_c, CounterAlg.algebraMap_x,
    CounterAlg.algebraMap_y, CounterAlg.algebraMap_z] at hq1 hq2
  have hax : a.x = u₁ * b.z := by linarith
  have hay : a.y = v₁ * b.z := by linarith
  have hmul_eq : (u₁ * v₂ - v₁ * u₂) * b.z = 0 := by
    have := ha_mem.2
    rw [hax, hay] at this
    linarith
  have hsub0 : u₁ * v₂ - v₁ * u₂ = 0 := (mul_eq_zero.mp hmul_eq).resolve_right hbz
  linarith

private lemma not_isPeriodic_idealOfVec {u v : ℚ} (huv : u ≠ 0 ∨ v ≠ 0) :
    ¬ IsPeriodic CounterAlg (ModuleCat.of CounterAlg (idealOfVec u v)) := by
  intro hper
  have hchain : ∀ {Y : ModuleCat.{0} CounterAlg},
      Relation.TransGen (IsSyzygy CounterAlg)
        (ModuleCat.of CounterAlg (idealOfVec u v)) Y →
      ∃ n : ℕ, 1 ≤ n ∧
        Nonempty (Y ≃ₗ[CounterAlg]
          idealOfVec ((aZ n : ℚ) * u - (bZ n : ℚ) * v) ((bZ n : ℚ) * u + (aZ n : ℚ) * v)) := by
    intro Y h
    induction h with
    | single hs =>
      refine ⟨1, le_rfl, ?_⟩
      obtain ⟨e⟩ := syzygy_equiv_of_projectiveCover hs
        (LinearEquiv.refl CounterAlg (idealOfVec u v))
        (idealOfVecCover u v) (idealOfVecCover_isProjectiveCover huv)
      rw [idealOfVecCover_ker_eq huv] at e
      have h1 : (aZ 1 : ℚ) * u - (bZ 1 : ℚ) * v = 2 * u - v := by
        simp [aZ, bZ, rotPair]
      have h2 : (bZ 1 : ℚ) * u + (aZ 1 : ℚ) * v = u + 2 * v := by
        simp [aZ, bZ, rotPair]
      rw [h1, h2]
      exact ⟨e⟩
    | tail _ hs ih =>
      rcases ih with ⟨n, hn, ⟨e_prev⟩⟩
      refine ⟨n + 1, by omega, ?_⟩
      set u' : ℚ := (aZ n : ℚ) * u - (bZ n : ℚ) * v
      set v' : ℚ := (bZ n : ℚ) * u + (aZ n : ℚ) * v
      have huv' : u' ≠ 0 ∨ v' ≠ 0 := rot_vec_nz huv n
      obtain ⟨e⟩ := syzygy_equiv_of_projectiveCover hs e_prev
        (idealOfVecCover u' v') (idealOfVecCover_isProjectiveCover huv')
      rw [idealOfVecCover_ker_eq huv'] at e
      have h1 : 2 * u' - v' = (aZ (n + 1) : ℚ) * u - (bZ (n + 1) : ℚ) * v := by
        rw [aZ_succ, bZ_succ]; push_cast; simp only [u', v']; ring
      have h2 : u' + 2 * v' = (bZ (n + 1) : ℚ) * u + (aZ (n + 1) : ℚ) * v := by
        rw [aZ_succ, bZ_succ]; push_cast; simp only [u', v']; ring
      rw [h1, h2] at e
      exact ⟨e⟩
  rcases hchain hper with ⟨n, hn, ⟨e⟩⟩
  have hcol := idealOfVec_equiv_collinear e
  have hprod : (bZ n : ℚ) * (u ^ 2 + v ^ 2) = 0 := by linarith
  have hb0 : (bZ n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (bZ_ne_zero hn)
  have huv0 : u ^ 2 + v ^ 2 ≠ 0 := by rcases huv with h | h <;> positivity
  exact mul_ne_zero hb0 huv0 hprod

/-! ## Section 7: Dimension growth for `N = ℚ z` (dim 1) and `N = J` (dim 3) -/

/-- Type wrapper equipping any `CounterAlg`-module with a canonical `ℚ`-module structure
via `algebraMap ℚ CounterAlg`, avoiding typeclass diamonds on submodules of `CounterAlg`. -/
private structure AsQ (X : Type) where
  val : X

private lemma AsQ.ext {X : Type} {a b : AsQ X} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

private instance {X : Type} [Zero X] : Zero (AsQ X) := ⟨⟨0⟩⟩
private instance {X : Type} [Add X] : Add (AsQ X) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance {X : Type} [Neg X] : Neg (AsQ X) := ⟨fun a => ⟨-a.val⟩⟩

@[simp] private lemma AsQ.zero_val {X : Type} [Zero X] : (0 : AsQ X).val = 0 := rfl
@[simp] private lemma AsQ.add_val {X : Type} [Add X] (a b : AsQ X) :
    (a + b).val = a.val + b.val := rfl
@[simp] private lemma AsQ.neg_val {X : Type} [Neg X] (a : AsQ X) :
    (-a).val = -a.val := rfl

private instance {X : Type} [AddCommGroup X] : AddCommGroup (AsQ X) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := AsQ.ext (add_assoc a.val b.val c.val)
  zero_add a := AsQ.ext (zero_add a.val)
  add_zero a := AsQ.ext (add_zero a.val)
  neg_add_cancel a := AsQ.ext (neg_add_cancel a.val)
  add_comm a b := AsQ.ext (add_comm a.val b.val)

private instance {X : Type} [AddCommGroup X] [Module CounterAlg X] :
    SMul CounterAlg (AsQ X) :=
  ⟨fun a x => ⟨a • x.val⟩⟩

@[simp] private lemma AsQ.algSmul_val {X : Type} [AddCommGroup X] [Module CounterAlg X]
    (a : CounterAlg) (x : AsQ X) : (a • x).val = a • x.val := rfl

private instance {X : Type} [AddCommGroup X] [Module CounterAlg X] : Module CounterAlg (AsQ X) where
  one_smul x := AsQ.ext (one_smul CounterAlg x.val)
  mul_smul a b x := AsQ.ext (mul_smul a b x.val)
  smul_zero a := AsQ.ext (smul_zero a)
  smul_add a x y := AsQ.ext (smul_add a x.val y.val)
  add_smul a b x := AsQ.ext (add_smul a b x.val)
  zero_smul x := AsQ.ext (zero_smul CounterAlg x.val)

private instance {X : Type} [AddCommGroup X] [Module CounterAlg X] :
    SMul ℚ (AsQ X) :=
  ⟨fun q x => ⟨algebraMap ℚ CounterAlg q • x.val⟩⟩

@[simp] private lemma AsQ.qSmul_val {X : Type} [AddCommGroup X] [Module CounterAlg X]
    (q : ℚ) (x : AsQ X) : (q • x).val = algebraMap ℚ CounterAlg q • x.val := rfl

private instance {X : Type} [AddCommGroup X] [Module CounterAlg X] : Module ℚ (AsQ X) where
  one_smul x := AsQ.ext (by simp)
  mul_smul q r x := AsQ.ext (by simp [map_mul, mul_smul])
  smul_zero q := AsQ.ext (by simp)
  smul_add q x y := AsQ.ext (by simp)
  add_smul q r x := AsQ.ext (by simp [map_add, add_smul])
  zero_smul x := AsQ.ext (by simp)

private instance {X : Type} [AddCommGroup X] [Module CounterAlg X] :
    IsScalarTower ℚ CounterAlg (AsQ X) where
  smul_assoc q a x := AsQ.ext (by
    show (q • a) • x.val = algebraMap ℚ CounterAlg q • (a • x.val)
    rw [Algebra.smul_def, mul_smul])

private def asQEquiv {X : Type} [AddCommGroup X] [Module CounterAlg X] :
    X ≃ₗ[CounterAlg] AsQ X where
  toFun := AsQ.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := AsQ.val
  left_inv _ := rfl
  right_inv _ := rfl

private def asQMapEquiv {X Y : Type} [AddCommGroup X] [Module CounterAlg X]
    [AddCommGroup Y] [Module CounterAlg Y] (e : X ≃ₗ[CounterAlg] Y) :
    AsQ X ≃ₗ[ℚ] AsQ Y where
  toFun x := ⟨e x.val⟩
  map_add' x y := congrArg AsQ.mk (e.map_add x.val y.val)
  map_smul' q x := congrArg AsQ.mk (e.map_smul (algebraMap ℚ CounterAlg q) x.val)
  invFun y := ⟨e.symm y.val⟩
  left_inv x := congrArg AsQ.mk (e.left_inv x.val)
  right_inv y := congrArg AsQ.mk (e.right_inv y.val)

private noncomputable def topDim (X : ModuleCat.{0} CounterAlg) : ℕ :=
  Module.finrank ℚ (AsQ X ⧸ (radMod (AsQ X)).restrictScalars ℚ)

private noncomputable def radDim (X : ModuleCat.{0} CounterAlg) : ℕ :=
  Module.finrank ℚ ((radMod (AsQ X)).restrictScalars ℚ)

private def isFinQ (X : ModuleCat.{0} CounterAlg) : Prop :=
  Module.Finite ℚ (AsQ X)

private lemma map_radMod_asQ {X Y : ModuleCat.{0} CounterAlg}
    (e : X ≃ₗ[CounterAlg] Y) :
    Submodule.map (asQMapEquiv e).toLinearMap ((radMod (AsQ X)).restrictScalars ℚ) =
      (radMod (AsQ Y)).restrictScalars ℚ := by
  let eA : AsQ X ≃ₗ[CounterAlg] AsQ Y := (asQEquiv.symm.trans e).trans asQEquiv
  have hmap := map_radMod_equiv eA
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  · intro hy
    rw [← hmap] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

private lemma topDim_eq_of_equiv {X Y : ModuleCat.{0} CounterAlg}
    (e : X ≃ₗ[CounterAlg] Y) : topDim X = topDim Y := by
  unfold topDim
  let eQ := asQMapEquiv e
  set P := (radMod (AsQ X)).restrictScalars ℚ
  set Q := (radMod (AsQ Y)).restrictScalars ℚ
  have hmap : Submodule.map eQ.toLinearMap P = Q := map_radMod_asQ e
  have hle1 : P ≤ Q.comap eQ.toLinearMap := by
    rw [← Submodule.map_le_iff_le_comap, hmap]
  have hle2 : Q ≤ P.comap eQ.symm.toLinearMap := by
    intro y hy
    rw [← hmap] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change eQ.symm (eQ x) ∈ P
    rw [eQ.symm_apply_apply]
    exact hx
  let qEquiv : (AsQ X ⧸ P) ≃ₗ[ℚ] (AsQ Y ⧸ Q) := {
    toFun := Submodule.mapQ P Q eQ.toLinearMap hle1
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := Submodule.mapQ Q P eQ.symm.toLinearMap hle2
    left_inv := fun z => by
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        change Submodule.Quotient.mk (eQ.symm (eQ x)) = Submodule.Quotient.mk x
        rw [eQ.symm_apply_apply]
    right_inv := fun z => by
      induction z using Submodule.Quotient.induction_on with
      | H y =>
        change Submodule.Quotient.mk (eQ (eQ.symm y)) = Submodule.Quotient.mk y
        rw [eQ.apply_symm_apply]
  }
  exact qEquiv.finrank_eq

private lemma radDim_eq_of_equiv {X Y : ModuleCat.{0} CounterAlg}
    (e : X ≃ₗ[CounterAlg] Y) : radDim X = radDim Y := by
  unfold radDim
  let eQ := asQMapEquiv e
  have hmap := map_radMod_asQ e
  exact (eQ.submoduleMap ((radMod (AsQ X)).restrictScalars ℚ)).finrank_eq.trans
    (LinearEquiv.ofEq _ _ hmap).finrank_eq

private lemma syzygy_dim_growth {X Y : ModuleCat.{0} CounterAlg}
    (hfin : isFinQ X) (hlt : radDim X < topDim X)
    (hs : IsSyzygy CounterAlg X Y) :
    isFinQ Y ∧ radDim Y < topDim Y ∧ topDim X < topDim Y := by
  have : Module.Finite ℚ (AsQ X) := hfin
  set t : ℕ := topDim X
  set r : ℕ := radDim X
  set radX : Submodule ℚ (AsQ X) := (radMod (AsQ X)).restrictScalars ℚ
  have hfinX : Module.finrank ℚ (AsQ X) = t + r :=
    (Submodule.finrank_quotient_add_finrank radX).symm
  let b := Module.finBasisOfFinrankEq ℚ (AsQ X ⧸ radX) (rfl : t = topDim X).symm
  have hlift : ∀ i : Fin t, ∃ x : AsQ X, Submodule.mkQ radX x = b i :=
    fun i => Submodule.mkQ_surjective radX (b i)
  let x : Fin t → AsQ X := fun i => Classical.choose (hlift i)
  have hx : ∀ i : Fin t, Submodule.mkQ radX (x i) = b i :=
    fun i => Classical.choose_spec (hlift i)
  let π₀ : (Fin t → CounterAlg) →ₗ[CounterAlg] AsQ X := {
    toFun := fun v => ∑ i : Fin t, v i • x i
    map_add' := fun u v => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun a v => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
  }
  have hπ₀_surj : Function.Surjective π₀ := by
    have hsup : radMod (AsQ X) ⊔ LinearMap.range π₀ = ⊤ := by
      rw [eq_top_iff]
      intro m _
      let c := b.repr (Submodule.mkQ radX m)
      let v : Fin t → CounterAlg := fun i => algebraMap ℚ CounterAlg (c i)
      have hmk : Submodule.mkQ radX (π₀ v) = Submodule.mkQ radX m := by
        change Submodule.mkQ radX (∑ i : Fin t, algebraMap ℚ CounterAlg (c i) • x i) = _
        rw [map_sum]
        have hterm : ∀ i : Fin t,
            Submodule.mkQ radX (algebraMap ℚ CounterAlg (c i) • x i) = c i • b i := by
          intro i
          change Submodule.mkQ radX (c i • x i) = c i • b i
          rw [map_smul, hx i]
        simp_rw [hterm]
        exact b.sum_repr (Submodule.mkQ radX m)
      have hdiff : m - π₀ v ∈ radMod (AsQ X) := by
        have : Submodule.mkQ radX (m - π₀ v) = 0 := by
          rw [map_sub, hmk, sub_self]
        exact (Submodule.Quotient.mk_eq_zero radX).mp this
      have heq : m = (m - π₀ v) + π₀ v := by abel
      rw [heq]
      exact Submodule.add_mem_sup hdiff ⟨v, rfl⟩
    have hr := isSuperfluous_radMod (AsQ X) (LinearMap.range π₀) hsup
    intro m
    have : m ∈ LinearMap.range π₀ := by rw [hr]; trivial
    exact this
  have hker_c0 : ∀ v ∈ LinearMap.ker π₀, ∀ i : Fin t, (v i).c = 0 := by
    intro v hv
    have hv0 : ∑ i : Fin t, v i • x i = 0 := LinearMap.mem_ker.mp hv
    have hq0 : ∑ i : Fin t, (v i).c • b i = 0 := by
      have hsum : Submodule.mkQ radX (∑ i : Fin t, v i • x i) = 0 := by
        rw [hv0, map_zero]
      rw [map_sum] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsplit : v i = algebraMap ℚ CounterAlg (v i).c + ⟨0, (v i).x, (v i).y, (v i).z⟩ := by
        apply CounterAlg.ext <;> simp
      conv_rhs => rw [hsplit]
      rw [add_smul, map_add]
      have hrad : Submodule.mkQ radX
          ((⟨0, (v i).x, (v i).y, (v i).z⟩ : CounterAlg) • x i) = 0 :=
        (Submodule.Quotient.mk_eq_zero radX).mpr (rad_smul_mem_radMod rfl (x i))
      rw [hrad, add_zero]
      change (v i).c • b i = Submodule.mkQ radX ((v i).c • x i)
      rw [map_smul, hx i]
    intro i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => (v j).c) hq0 i
  have hπ₀_cov : IsProjectiveCover π₀ := by
    refine ⟨inferInstance, hπ₀_surj, ?_⟩
    apply isSuperfluous_of_le _ (isSuperfluous_radMod (Fin t → CounterAlg))
    intro v hv
    have hv_eq : v = ∑ i : Fin t, v i • Pi.single i (1 : CounterAlg) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ => rad_smul_mem_radMod (hker_c0 v hv i) _
  obtain ⟨e⟩ := syzygy_equiv_of_projectiveCover hs asQEquiv π₀ hπ₀_cov
  set K : Submodule CounterAlg (Fin t → CounterAlg) := LinearMap.ker π₀
  let Kmod : ModuleCat.{0} CounterAlg := ModuleCat.of CounterAlg K
  have hfinK : isFinQ Kmod := by
    unfold isFinQ
    let fK : AsQ Kmod →ₗ[ℚ] (Fin t → CounterAlg) := {
      toFun := fun w => w.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun q w => by
        funext i
        change algebraMap ℚ CounterAlg q * w.val.1 i = q • w.val.1 i
        apply CounterAlg.ext <;> simp
    }
    have hfK : Function.Injective fK := fun a b h => by
      cases a; cases b; congr 1; exact Subtype.ext h
    exact Module.Finite.of_injective fK hfK
  have hdimK : Module.finrank ℚ (AsQ Kmod) = 3 * t - r := by
    let πQ : (Fin t → CounterAlg) →ₗ[ℚ] AsQ X := {
      toFun := π₀
      map_add' := π₀.map_add
      map_smul' := fun q v => by
        have hq : q • v = algebraMap ℚ CounterAlg q • v := by
          funext i; apply CounterAlg.ext <;> simp
        rw [hq, map_smul]; rfl
    }
    have hπQ_surj : Function.Surjective πQ := hπ₀_surj
    have hkerQ_equiv : AsQ Kmod ≃ₗ[ℚ] LinearMap.ker πQ := {
      toFun := fun w => ⟨w.val.1, w.val.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun q w => by
        apply Subtype.ext; funext i
        change algebraMap ℚ CounterAlg q * w.val.1 i = q • w.val.1 i
        apply CounterAlg.ext <;> simp
      invFun := fun w => ⟨⟨w.1, w.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    have hrn := LinearMap.finrank_range_add_finrank_ker πQ
    have hrange : LinearMap.range πQ = ⊤ := LinearMap.range_eq_top.mpr hπQ_surj
    rw [hrange, finrank_top, hfinX, ← hkerQ_equiv.finrank_eq] at hrn
    have hdom : Module.finrank ℚ (Fin t → CounterAlg) = 4 * t := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, CounterAlg.finrank_eq, mul_comm]
    rw [hdom] at hrn
    omega
  have hradK_le : radDim Kmod ≤ t := by
    unfold radDim
    have : Module.Finite ℚ (AsQ Kmod) := hfinK
    let zProj : ((radMod (AsQ Kmod)).restrictScalars ℚ) →ₗ[ℚ] (Fin t → ℚ) := {
      toFun := fun w i => (w.1.val.1 i).z
      map_add' := fun _ _ => rfl
      map_smul' := fun q w => by
        funext i
        change (algebraMap ℚ CounterAlg q * w.1.val.1 i).z = q * (w.1.val.1 i).z
        simp
    }
    have hzProj_inj : Function.Injective zProj := by
      intro w₁ w₂ h
      have hrad_prop : ∀ w : AsQ Kmod, w ∈ radMod (AsQ Kmod) →
          ∀ j : Fin t, (w.val.1 j).c = 0 ∧ (w.val.1 j).x = 0 ∧ (w.val.1 j).y = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, u, ha, rfl⟩ j
          have hu := hker_c0 u.val.1 u.val.2 j
          refine ⟨?_, ?_, ?_⟩
          · change (a * u.val.1 j).c = 0; simp [ha]
          · change (a * u.val.1 j).x = 0; simp [ha, hu]
          · change (a * u.val.1 j).y = 0; simp [ha, hu]
        · intro j; exact ⟨rfl, rfl, rfl⟩
        · intro u v _ _ hu hv j
          refine ⟨?_, ?_, ?_⟩
          · change (u.val.1 j).c + (v.val.1 j).c = 0; simp [(hu j).1, (hv j).1]
          · change (u.val.1 j).x + (v.val.1 j).x = 0; simp [(hu j).2.1, (hv j).2.1]
          · change (u.val.1 j).y + (v.val.1 j).y = 0; simp [(hu j).2.2, (hv j).2.2]
        · intro a u _ hu j
          refine ⟨?_, ?_, ?_⟩
          · change (a * u.val.1 j).c = 0; simp [(hu j).1]
          · change (a * u.val.1 j).x = 0; simp [(hu j).1, (hu j).2.1]
          · change (a * u.val.1 j).y = 0; simp [(hu j).1, (hu j).2.2]
      apply Subtype.ext
      cases hw1 : w₁.1 with
      | mk u1 =>
        cases hw2 : w₂.1 with
        | mk u2 =>
          congr 1; apply Subtype.ext; funext i
          have h1 := hrad_prop w₁.1 w₁.2 i
          have h2 := hrad_prop w₂.1 w₂.2 i
          rw [hw1] at h1; rw [hw2] at h2
          have hz := congrFun h i
          change (w₁.1.val.1 i).z = (w₂.1.val.1 i).z at hz
          rw [hw1, hw2] at hz
          apply CounterAlg.ext
          · exact h1.1.trans h2.1.symm
          · exact h1.2.1.trans h2.2.1.symm
          · exact h1.2.2.trans h2.2.2.symm
          · exact hz
    have hle := LinearMap.finrank_le_finrank_of_injective hzProj_inj
    rw [Module.finrank_fin_fun] at hle
    exact hle
  have hsumK : topDim Kmod + radDim Kmod = 3 * t - r := by
    unfold topDim radDim
    have : Module.Finite ℚ (AsQ Kmod) := hfinK
    exact (Submodule.finrank_quotient_add_finrank ((radMod (AsQ Kmod)).restrictScalars ℚ)).trans
      hdimK
  have hfinY : isFinQ Y := by
    unfold isFinQ
    have : Module.Finite ℚ (AsQ Kmod) := hfinK
    exact Module.Finite.equiv (asQMapEquiv (e.symm : Kmod ≃ₗ[CounterAlg] Y))
  have htop_eq : topDim Y = topDim Kmod := topDim_eq_of_equiv (e : Y ≃ₗ[CounterAlg] Kmod)
  have hrad_eq : radDim Y = radDim Kmod := radDim_eq_of_equiv (e : Y ≃ₗ[CounterAlg] Kmod)
  refine ⟨hfinY, ?_, ?_⟩ <;> omega

private lemma not_isPeriodic_of_dim_gap {X : ModuleCat.{0} CounterAlg}
    (hfin : isFinQ X) (hlt : radDim X < topDim X) :
    ¬ IsPeriodic CounterAlg X := by
  intro hper
  have hgrow : ∀ {Y : ModuleCat.{0} CounterAlg},
      Relation.TransGen (IsSyzygy CounterAlg) X Y →
      isFinQ Y ∧ radDim Y < topDim Y ∧ topDim X < topDim Y := by
    intro Y h
    induction h with
    | single hs => exact syzygy_dim_growth hfin hlt hs
    | tail _ hs ih =>
      rcases ih with ⟨hfin', hlt', hgt'⟩
      rcases syzygy_dim_growth hfin' hlt' hs with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, lt_trans hgt' h3⟩
  exact lt_irrefl (topDim X) (hgrow hper).2.2

private def idealSimple : Submodule CounterAlg CounterAlg where
  carrier := {a : CounterAlg | a.c = 0 ∧ a.x = 0 ∧ a.y = 0}
  add_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    exact ⟨by simp [h1, g1], by simp [h2, g2], by simp [h3, g3]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' := by
    rintro b a ⟨h1, h2, h3⟩
    exact ⟨by simp [h1], by simp [h1, h2], by simp [h1, h3]⟩

private def idealRad : Submodule CounterAlg CounterAlg where
  carrier := {a : CounterAlg | a.c = 0}
  add_mem' := by
    intro a b ha hb
    change a.c + b.c = 0
    have ha' : a.c = 0 := ha
    have hb' : b.c = 0 := hb
    rw [ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro b a ha
    change b.c * a.c = 0
    have ha' : a.c = 0 := ha
    rw [ha', mul_zero]

private lemma not_isPeriodic_idealSimple :
    ¬ IsPeriodic CounterAlg (ModuleCat.of CounterAlg idealSimple) := by
  let X : ModuleCat.{0} CounterAlg := ModuleCat.of CounterAlg idealSimple
  change ¬ IsPeriodic CounterAlg X
  let eQ : AsQ X ≃ₗ[ℚ] ℚ := {
    toFun := fun a => a.val.1.z
    map_add' := fun _ _ => rfl
    map_smul' := fun q a => by
      change (algebraMap ℚ CounterAlg q * a.val.1).z = q * a.val.1.z
      simp
    invFun := fun q => ⟨⟨⟨0, 0, 0, q⟩, ⟨rfl, rfl, rfl⟩⟩⟩
    left_inv := fun ⟨⟨a, h1, h2, h3⟩⟩ => by
      apply AsQ.ext; apply Subtype.ext; apply CounterAlg.ext <;> simp [h1, h2, h3]
    right_inv := fun _ => rfl
  }
  have hfin : isFinQ X := Module.Finite.equiv eQ.symm
  have : Module.Finite ℚ (AsQ X) := hfin
  have hrad0 : radMod (AsQ X) = ⊥ := by
    rw [eq_bot_iff, radMod, Submodule.span_le]
    rintro _ ⟨a, ⟨⟨b, h1, h2, h3⟩⟩, ha, rfl⟩
    change (a • (⟨⟨b, h1, h2, h3⟩⟩ : AsQ X)) = 0
    apply AsQ.ext; apply Subtype.ext
    change a * b = 0
    apply CounterAlg.ext <;> simp [ha, h1, h2, h3]
  have hradDim : radDim X = 0 := by
    unfold radDim
    rw [hrad0]
    exact finrank_bot ℚ (AsQ X)
  have hfinDim : Module.finrank ℚ (AsQ X) = 1 := by
    rw [eQ.finrank_eq, Module.finrank_self]
  have hsum : topDim X + radDim X = 1 := by
    unfold topDim radDim
    exact (Submodule.finrank_quotient_add_finrank ((radMod (AsQ X)).restrictScalars ℚ)).trans
      hfinDim
  exact not_isPeriodic_of_dim_gap hfin (by omega)

private lemma not_isPeriodic_idealRad :
    ¬ IsPeriodic CounterAlg (ModuleCat.of CounterAlg idealRad) := by
  let X : ModuleCat.{0} CounterAlg := ModuleCat.of CounterAlg idealRad
  change ¬ IsPeriodic CounterAlg X
  let eQ : AsQ X ≃ₗ[ℚ] (Fin 3 → ℚ) := {
    toFun := fun a => ![a.val.1.x, a.val.1.y, a.val.1.z]
    map_add' := fun _ _ => by funext i; fin_cases i <;> rfl
    map_smul' := fun q a => by
      funext i
      fin_cases i
      · change (algebraMap ℚ CounterAlg q * a.val.1).x = q * a.val.1.x; simp
      · change (algebraMap ℚ CounterAlg q * a.val.1).y = q * a.val.1.y; simp
      · change (algebraMap ℚ CounterAlg q * a.val.1).z = q * a.val.1.z; simp
    invFun := fun v => ⟨⟨⟨0, v 0, v 1, v 2⟩, rfl⟩⟩
    left_inv := fun ⟨⟨a, hc⟩⟩ => by
      have hc' : a.c = 0 := hc
      apply AsQ.ext; apply Subtype.ext; apply CounterAlg.ext <;> simp [hc']
    right_inv := fun v => by funext i; fin_cases i <;> rfl
  }
  have hfin : isFinQ X := Module.Finite.equiv eQ.symm
  have : Module.Finite ℚ (AsQ X) := hfin
  have hrad_le1 : radDim X ≤ 1 := by
    unfold radDim
    let zMap : ((radMod (AsQ X)).restrictScalars ℚ) →ₗ[ℚ] ℚ := {
      toFun := fun w => w.1.val.1.z
      map_add' := fun _ _ => rfl
      map_smul' := fun q w => by
        change (algebraMap ℚ CounterAlg q * w.1.val.1).z = q * w.1.val.1.z; simp
    }
    have hzMap_inj : Function.Injective zMap := by
      intro w₁ w₂ h
      have hrad_xy : ∀ w : AsQ X, w ∈ radMod (AsQ X) → w.val.1.x = 0 ∧ w.val.1.y = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, ⟨⟨b, hbc⟩⟩, ha, rfl⟩
          have hbc' : b.c = 0 := hbc
          refine ⟨?_, ?_⟩
          · change (a * b).x = 0; simp [ha, hbc']
          · change (a * b).y = 0; simp [ha, hbc']
        · exact ⟨rfl, rfl⟩
        · intro u v _ _ hu hv
          refine ⟨?_, ?_⟩
          · change u.val.1.x + v.val.1.x = 0; rw [hu.1, hv.1, add_zero]
          · change u.val.1.y + v.val.1.y = 0; rw [hu.2, hv.2, add_zero]
        · intro a u _ hu
          have huc : u.val.1.c = 0 := u.val.2
          refine ⟨?_, ?_⟩
          · change (a * u.val.1).x = 0; simp [huc, hu.1]
          · change (a * u.val.1).y = 0; simp [huc, hu.2]
      have h1 := hrad_xy w₁.1 w₁.2
      have h2 := hrad_xy w₂.1 w₂.2
      apply Subtype.ext
      cases hw1 : w₁.1 with
      | mk u1 =>
        cases hw2 : w₂.1 with
        | mk u2 =>
          rw [hw1] at h1; rw [hw2] at h2
          change (w₁.1.val.1).z = (w₂.1.val.1).z at h
          rw [hw1, hw2] at h
          congr 1; apply Subtype.ext; apply CounterAlg.ext
          · exact u1.2.trans u2.2.symm
          · exact h1.1.trans h2.1.symm
          · exact h1.2.trans h2.2.symm
          · exact h
    have hle := LinearMap.finrank_le_finrank_of_injective hzMap_inj
    rw [Module.finrank_self] at hle
    exact hle
  have hfinDim : Module.finrank ℚ (AsQ X) = 3 := by
    rw [eQ.finrank_eq, Module.finrank_fin_fun]
  have hsum : topDim X + radDim X = 3 := by
    unfold topDim radDim
    exact (Submodule.finrank_quotient_add_finrank ((radMod (AsQ X)).restrictScalars ℚ)).trans
      hfinDim
  exact not_isPeriodic_of_dim_gap hfin (by omega)

/-! ## Section 8: Complete classification of submodules of `CounterAlg` -/

private lemma counterAlg_no_periodic_submodule
    (N : Submodule CounterAlg CounterAlg)
    (hind : IsIndecomposable CounterAlg N)
    (hper : IsPeriodic CounterAlg (ModuleCat.of CounterAlg N)) : False := by
  by_cases hunit : ∃ a ∈ N, a.c ≠ 0
  · rcases hunit with ⟨a, haN, hac⟩
    have htop : N = ⊤ := by
      rw [eq_top_iff]
      intro b _
      let u : ℚ := a.x / a.c
      let v : ℚ := a.y / a.c
      let w : ℚ := a.z / a.c
      let invA : CounterAlg :=
        ⟨a.c⁻¹, -a.c⁻¹ * u, -a.c⁻¹ * v,
          a.c⁻¹ * (-w + u * u + v * v)⟩
      have hmul1 : invA * a = 1 := by
        apply CounterAlg.ext <;> simp [invA, u, v, w] <;> field_simp [hac] <;> ring
      have h1N : (1 : CounterAlg) ∈ N := by
        rw [← hmul1]
        exact N.smul_mem invA haN
      have hb : b = b • (1 : CounterAlg) := by simp
      rw [hb]
      exact N.smul_mem b h1N
    subst htop
    exact not_isPeriodic_top hper
  · push Not at hunit
    obtain ⟨⟨a0, ha0N⟩, ⟨a1, ha1N⟩, hne⟩ := hind.1
    have hnz : ∃ a ∈ N, a ≠ 0 := by
      refine ⟨a0 - a1, N.sub_mem ha0N ha1N, ?_⟩
      intro h0
      exact hne (Subtype.ext (sub_eq_zero.mp h0))
    have hezN : ez ∈ N := by
      rcases hnz with ⟨a, haN, ha0⟩
      have hac : a.c = 0 := hunit a haN
      by_cases hxy : a.x = 0 ∧ a.y = 0
      · have haz : a.z ≠ 0 := by
          intro h0
          exact ha0 (by apply CounterAlg.ext <;> simp [hac, hxy.1, hxy.2, h0])
        have hEq : algebraMap ℚ CounterAlg a.z⁻¹ * a = ez := by
          apply CounterAlg.ext
          · simp [ez, hac]
          · simp [ez, hac, hxy.1]
          · simp [ez, hac, hxy.2]
          · simp [ez, hac, hxy.1, hxy.2]; field_simp [haz]
        rw [← hEq]
        exact N.smul_mem _ haN
      · have hden : a.x ^ 2 + a.y ^ 2 ≠ 0 := by
          by_cases hx : a.x = 0
          · have hy : a.y ≠ 0 := fun hy => hxy ⟨hx, hy⟩
            positivity
          · positivity
        let m : CounterAlg := ⟨0, a.x / (a.x ^ 2 + a.y ^ 2), a.y / (a.x ^ 2 + a.y ^ 2), 0⟩
        have hEq : m * a = ez := by
          apply CounterAlg.ext
          · simp [m, ez, hac]
          · simp [m, ez, hac]
          · simp [m, ez, hac]
          · simp [m, ez, hac]; field_simp [hden]; ring
        rw [← hEq]
        exact N.smul_mem m haN
    by_cases hall0 : ∀ a ∈ N, a.x = 0 ∧ a.y = 0
    · have hEq : N = idealSimple := by
        ext a
        constructor
        · intro ha
          exact ⟨hunit a ha, (hall0 a ha).1, (hall0 a ha).2⟩
        · rintro ⟨hc, hx, hy⟩
          have ha : a = algebraMap ℚ CounterAlg a.z • ez := by
            apply CounterAlg.ext <;> simp [ez, hc, hx, hy]
          rw [ha]
          exact N.smul_mem _ hezN
      subst hEq
      exact not_isPeriodic_idealSimple hper
    · push Not at hall0
      rcases hall0 with ⟨w, hwN, hwxy⟩
      have hw_nz : w.x ≠ 0 ∨ w.y ≠ 0 := by
        by_cases hx : w.x = 0
        · exact Or.inr (hwxy hx)
        · exact Or.inl hx
      by_cases hcol : ∀ a ∈ N, a.x * w.y = a.y * w.x
      · have hEq : N = idealOfVec w.x w.y := by
          ext a
          constructor
          · intro ha
            exact ⟨hunit a ha, hcol a ha⟩
          · rintro ⟨hac, haxy⟩
            have hden : w.x ^ 2 + w.y ^ 2 ≠ 0 := by rcases hw_nz with h | h <;> positivity
            let t : ℚ := (a.x * w.x + a.y * w.y) / (w.x ^ 2 + w.y ^ 2)
            let d : ℚ := a.z - t * w.z
            have ht : t * (w.x ^ 2 + w.y ^ 2) = a.x * w.x + a.y * w.y := div_mul_cancel₀ _ hden
            have ha : a = algebraMap ℚ CounterAlg t • w + algebraMap ℚ CounterAlg d • ez := by
              apply CounterAlg.ext
              · simp [ez, hac, hunit w hwN]
              · simp only [CounterAlg.add_x, smul_eq_mul, CounterAlg.mul_x,
                  CounterAlg.algebraMap_c, CounterAlg.algebraMap_x, ez, mul_zero, zero_mul, add_zero]
                apply mul_right_cancel₀ hden
                calc a.x * (w.x ^ 2 + w.y ^ 2)
                    = a.x * w.x ^ 2 + (a.x * w.y) * w.y := by ring
                  _ = a.x * w.x ^ 2 + (a.y * w.x) * w.y := by rw [haxy]
                  _ = (a.x * w.x + a.y * w.y) * w.x := by ring
                  _ = t * (w.x ^ 2 + w.y ^ 2) * w.x := by rw [← ht]
                  _ = t * w.x * (w.x ^ 2 + w.y ^ 2) := by ring
              · simp only [CounterAlg.add_y, smul_eq_mul, CounterAlg.mul_y,
                  CounterAlg.algebraMap_c, CounterAlg.algebraMap_y, ez, mul_zero, zero_mul, add_zero]
                apply mul_right_cancel₀ hden
                calc a.y * (w.x ^ 2 + w.y ^ 2)
                    = (a.y * w.x) * w.x + a.y * w.y ^ 2 := by ring
                  _ = (a.x * w.y) * w.x + a.y * w.y ^ 2 := by rw [← haxy]
                  _ = (a.x * w.x + a.y * w.y) * w.y := by ring
                  _ = t * (w.x ^ 2 + w.y ^ 2) * w.y := by rw [← ht]
                  _ = t * w.y * (w.x ^ 2 + w.y ^ 2) := by ring
              · simp only [CounterAlg.add_z, smul_eq_mul, CounterAlg.mul_z,
                  CounterAlg.algebraMap_c, CounterAlg.algebraMap_x, CounterAlg.algebraMap_y,
                  CounterAlg.algebraMap_z, ez, d]
                ring
            rw [ha]
            exact N.add_mem (N.smul_mem _ hwN) (N.smul_mem _ hezN)
        subst hEq
        exact not_isPeriodic_idealOfVec hw_nz hper
      · push Not at hcol
        rcases hcol with ⟨w₂, hw₂N, hdet_ne⟩
        have hdet : w₂.x * w.y - w₂.y * w.x ≠ 0 := sub_ne_zero.mpr hdet_ne
        have hEq : N = idealRad := by
          ext a
          constructor
          · exact hunit a
          · intro hac
            have hac' : a.c = 0 := hac
            let α : ℚ := (a.x * w.y - a.y * w.x) / (w₂.x * w.y - w₂.y * w.x)
            let β : ℚ := (w₂.x * a.y - w₂.y * a.x) / (w₂.x * w.y - w₂.y * w.x)
            let d : ℚ := a.z - α * w₂.z - β * w.z
            have hα : α * (w₂.x * w.y - w₂.y * w.x) = a.x * w.y - a.y * w.x :=
              div_mul_cancel₀ _ hdet
            have hβ : β * (w₂.x * w.y - w₂.y * w.x) = w₂.x * a.y - w₂.y * a.x :=
              div_mul_cancel₀ _ hdet
            have ha : a = algebraMap ℚ CounterAlg α • w₂ +
                algebraMap ℚ CounterAlg β • w + algebraMap ℚ CounterAlg d • ez := by
              apply CounterAlg.ext
              · simp [ez, hac', hunit w hwN, hunit w₂ hw₂N]
              · simp only [CounterAlg.add_x, smul_eq_mul, CounterAlg.mul_x,
                  CounterAlg.algebraMap_c, CounterAlg.algebraMap_x, ez, mul_zero, zero_mul, add_zero]
                apply mul_right_cancel₀ hdet
                calc a.x * (w₂.x * w.y - w₂.y * w.x)
                    = (a.x * w.y - a.y * w.x) * w₂.x + (w₂.x * a.y - w₂.y * a.x) * w.x := by ring
                  _ = α * (w₂.x * w.y - w₂.y * w.x) * w₂.x +
                      β * (w₂.x * w.y - w₂.y * w.x) * w.x := by rw [hα, hβ]
                  _ = (α * w₂.x + β * w.x) * (w₂.x * w.y - w₂.y * w.x) := by ring
              · simp only [CounterAlg.add_y, smul_eq_mul, CounterAlg.mul_y,
                  CounterAlg.algebraMap_c, CounterAlg.algebraMap_y, ez, mul_zero, zero_mul, add_zero]
                apply mul_right_cancel₀ hdet
                calc a.y * (w₂.x * w.y - w₂.y * w.x)
                    = (a.x * w.y - a.y * w.x) * w₂.y + (w₂.x * a.y - w₂.y * a.x) * w.y := by ring
                  _ = α * (w₂.x * w.y - w₂.y * w.x) * w₂.y +
                      β * (w₂.x * w.y - w₂.y * w.x) * w.y := by rw [hα, hβ]
                  _ = (α * w₂.y + β * w.y) * (w₂.x * w.y - w₂.y * w.x) := by ring
              · simp only [CounterAlg.add_z, smul_eq_mul, CounterAlg.mul_z,
                  CounterAlg.algebraMap_c, CounterAlg.algebraMap_x, CounterAlg.algebraMap_y,
                  CounterAlg.algebraMap_z, ez, d]
                ring
            rw [ha]
            exact N.add_mem (N.add_mem (N.smul_mem _ hw₂N) (N.smul_mem _ hwN))
              (N.smul_mem _ hezN)
        subst hEq
        exact not_isPeriodic_idealRad hper

end MO323371Disproof

/-- Disproof of MathOverflow 323371: over `ℚ`, the 4-dimensional local Frobenius algebra
`MO323371Disproof.CounterAlg` admits a finitely generated indecomposable 1-periodic module,
but has no indecomposable periodic submodule. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323371.main) := by
  intro h
  have hsub := h ℚ MO323371Disproof.CounterAlg
    MO323371Disproof.CounterAlg.isFrobenius
    ⟨ModuleCat.of MO323371Disproof.CounterAlg MO323371Disproof.CounterMod,
      inferInstance,
      MO323371Disproof.counterMod_isIndecomposable,
      MO323371Disproof.counterMod_isPeriodic⟩
  rcases hsub with ⟨N, hind, hper⟩
  exact MO323371Disproof.counterAlg_no_periodic_submodule N hind hper
