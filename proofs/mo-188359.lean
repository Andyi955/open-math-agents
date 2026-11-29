import OMAStatements.S_mo_188359
import Mathlib

namespace OMA_mo_188359_proof

open OMA.S_mo_188359

private noncomputable def expHom : Multiplicative ℝ →* Circle where
  toFun x := Circle.exp (Multiplicative.toAdd x)
  map_one' := Circle.exp_zero
  map_mul' x y := Circle.exp_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private lemma circle_exp_zpow (t : ℝ) (a : ℤ) : (Circle.exp t) ^ a = Circle.exp ((a : ℝ) * t) := by
  have h := (map_zpow expHom (Multiplicative.ofAdd t) a).symm
  simp only [expHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at h
  exact h

private lemma circle_exp_pow (t : ℝ) (n : ℕ) : (Circle.exp t) ^ n = Circle.exp ((n : ℝ) * t) := by
  have h := (map_pow expHom (Multiplicative.ofAdd t) n).symm
  simp only [expHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at h
  exact h

private lemma zpow_eq_one_of_forall_circle (a : ℤ) (h : ∀ z : Circle, z ^ a = 1) : a = 0 := by
  have hpos : (0 : ℝ) < (a.natAbs : ℝ) + 1 := by positivity
  have h1 := h (Circle.exp (2 * Real.pi / ((a.natAbs : ℝ) + 1)))
  rw [circle_exp_zpow, Circle.exp_eq_one] at h1
  rcases h1 with ⟨n, hn⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : (a : ℝ) = (n : ℝ) * ((a.natAbs : ℝ) + 1) := by
    have hdiv : (a : ℝ) / ((a.natAbs : ℝ) + 1) = (n : ℝ) := by
      apply mul_right_cancel₀ hpi
      calc
        (a : ℝ) / ((a.natAbs : ℝ) + 1) * (2 * Real.pi)
            = (a : ℝ) * (2 * Real.pi / ((a.natAbs : ℝ) + 1)) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := hn
    field_simp [ne_of_gt hpos] at hdiv
    linarith
  have hint : a = n * ((a.natAbs : ℤ) + 1) := by
    have hcast : (a : ℝ) = ((n * ((a.natAbs : ℤ) + 1) : ℤ) : ℝ) := by
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact hreal
    exact Int.cast_injective hcast
  have habs : a.natAbs = n.natAbs * (a.natAbs + 1) := by
    have hnat := congrArg Int.natAbs hint
    rw [Int.natAbs_mul] at hnat
    have hcast : ((a.natAbs : ℤ) + 1).natAbs = a.natAbs + 1 := by omega
    rwa [hcast] at hnat
  have hn0 : n.natAbs = 0 := by
    by_contra hne
    have hge : 1 ≤ n.natAbs := Nat.pos_of_ne_zero hne
    have : a.natAbs + 1 ≤ n.natAbs * (a.natAbs + 1) := by
      simpa using Nat.mul_le_mul_right (a.natAbs + 1) hge
    omega
  rw [hn0, zero_mul] at habs
  exact Int.natAbs_eq_zero.mp habs

private lemma floor_mul_tendsto {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hc_lim : Filter.Tendsto c Filter.atTop (nhds 0)) (t : ℝ) :
    Filter.Tendsto (fun n => ((⌊t / c n⌋ : ℤ) : ℝ) * c n) Filter.atTop (nhds t) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_) hc_lim
  have hpos := hc_pos n
  have hle : ((⌊t / c n⌋ : ℤ) : ℝ) ≤ t / c n := Int.floor_le (t / c n)
  have hlt : t / c n < ((⌊t / c n⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (t / c n)
  have h1 : ((⌊t / c n⌋ : ℤ) : ℝ) * c n ≤ t := (le_div_iff₀ hpos).mp hle
  have h2 : t < ((⌊t / c n⌋ : ℤ) : ℝ) * c n + c n := by
    have := (div_lt_iff₀ hpos).mp hlt
    linarith
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private noncomputable def coverMap (x : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2))

private lemma coverMap_continuous : Continuous coverMap := by
  unfold coverMap
  refine Continuous.prodMk ?_ ?_
  · exact Circle.exp.continuous.comp (continuous_const.mul continuous_fst)
  · exact Circle.exp.continuous.comp (continuous_const.mul continuous_snd)

private lemma coverMap_zero : coverMap 0 = 1 := by
  simp [coverMap]

private lemma coverMap_add (x y : ℝ × ℝ) : coverMap (x + y) = coverMap x * coverMap y := by
  ext <;> simp [coverMap, mul_add, Circle.exp_add]

private lemma coverMap_neg (x : ℝ × ℝ) : coverMap (-x) = (coverMap x)⁻¹ := by
  ext <;> simp [coverMap, Circle.exp_neg]

private lemma coverMap_surjective_unitCube (q : Circle × Circle) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, coverMap x = q := by
  rcases Circle.exp_surjective q.1 with ⟨r₁, hr₁⟩
  rcases Circle.exp_surjective q.2 with ⟨r₂, hr₂⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨(Int.fract (r₁ / (2 * Real.pi)), Int.fract (r₂ / (2 * Real.pi))), ?_, ?_⟩
  · exact ⟨⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩,
      ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩⟩
  · apply Prod.ext
    · change Circle.exp (2 * Real.pi * Int.fract (r₁ / (2 * Real.pi))) = q.1
      rw [← hr₁, Int.fract]
      have harg : 2 * Real.pi * (r₁ / (2 * Real.pi) - ↑⌊r₁ / (2 * Real.pi)⌋) =
          r₁ + ((-⌊r₁ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hpi]
        ring
      rw [harg, Circle.exp_add]
      have h1 : Circle.exp (((-⌊r₁ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi)) = 1 :=
        Circle.exp_eq_one.mpr ⟨-⌊r₁ / (2 * Real.pi)⌋, rfl⟩
      rw [h1, mul_one]
    · change Circle.exp (2 * Real.pi * Int.fract (r₂ / (2 * Real.pi))) = q.2
      rw [← hr₂, Int.fract]
      have harg : 2 * Real.pi * (r₂ / (2 * Real.pi) - ↑⌊r₂ / (2 * Real.pi)⌋) =
          r₂ + ((-⌊r₂ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hpi]
        ring
      rw [harg, Circle.exp_add]
      have h1 : Circle.exp (((-⌊r₂ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi)) = 1 :=
        Circle.exp_eq_one.mpr ⟨-⌊r₂ / (2 * Real.pi)⌋, rfl⟩
      rw [h1, mul_one]

private lemma exists_nontrivial_char_of_proper_closed_subgroup
    (K : Subgroup (Circle × Circle)) (hK_closed : IsClosed (K : Set (Circle × Circle)))
    (hK_proper : ∃ q₀ : Circle × Circle, q₀ ∉ K) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ q ∈ K, q.1 ^ a * q.2 ^ b = 1 := by
  let Ktilde : AddSubgroup (ℝ × ℝ) :=
    { carrier := {x : ℝ × ℝ | coverMap x ∈ K}
      zero_mem' := by simp [coverMap_zero]
      add_mem' := fun {x y} hx hy => by
        show coverMap (x + y) ∈ K
        rw [coverMap_add]
        exact K.mul_mem hx hy
      neg_mem' := fun {x} hx => by
        show coverMap (-x) ∈ K
        rw [coverMap_neg]
        exact K.inv_mem hx }
  have hKt_closed : IsClosed (Ktilde : Set (ℝ × ℝ)) :=
    hK_closed.preimage coverMap_continuous
  have hZ_mem : ∀ m n : ℤ, ((m : ℝ), (n : ℝ)) ∈ Ktilde := by
    intro m n
    show coverMap ((m : ℝ), (n : ℝ)) ∈ K
    have h1 : Circle.exp (2 * Real.pi * (m : ℝ)) = 1 :=
      Circle.exp_eq_one.mpr ⟨m, by ring⟩
    have h2 : Circle.exp (2 * Real.pi * (n : ℝ)) = 1 :=
      Circle.exp_eq_one.mpr ⟨n, by ring⟩
    change (Circle.exp (2 * Real.pi * (m : ℝ)), Circle.exp (2 * Real.pi * (n : ℝ))) ∈ K
    rw [h1, h2]
    exact K.one_mem
  have hKt_proper : ∃ x₀ : ℝ × ℝ, x₀ ∉ Ktilde := by
    rcases hK_proper with ⟨q₀, hq₀⟩
    rcases coverMap_surjective_unitCube q₀ with ⟨x₀, -, hx₀⟩
    refine ⟨x₀, ?_⟩
    intro hmem
    exact hq₀ (hx₀ ▸ hmem)
  have hzsmul : ∀ (m : ℤ) (v : ℝ × ℝ), m • v = (m : ℝ) • v := by
    intro m v
    ext <;> simp [zsmul_eq_mul]
  let V : Set (ℝ × ℝ) := {v : ℝ × ℝ | ∀ t : ℝ, t • v ∈ Ktilde}
  have hray : ∀ w : ℝ × ℝ, ∀ c : ℕ → ℝ, (∀ n, 0 < c n) →
      Filter.Tendsto c Filter.atTop (nhds 0) → (∀ n, c n • w ∈ Ktilde) → w ∈ V := by
    intro w c hc_pos hc_lim hcw t
    have hmem : ∀ n, (((⌊t / c n⌋ : ℤ) : ℝ) * c n) • w ∈ Ktilde := by
      intro n
      have h1 := Ktilde.zsmul_mem (hcw n) ⌊t / c n⌋
      rw [hzsmul, smul_smul] at h1
      exact h1
    have htend : Filter.Tendsto (fun n => (((⌊t / c n⌋ : ℤ) : ℝ) * c n) • w)
        Filter.atTop (nhds (t • w)) :=
      (floor_mul_tendsto hc_pos hc_lim t).smul_const w
    exact hKt_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
  by_cases hV : ∃ u ∈ V, u ≠ 0
  · rcases hV with ⟨u, huV, hu0⟩
    have hu_sq_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : u.1 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h2 : u.2 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      apply hu0
      exact Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
    have hu_sq_ne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := ne_of_gt hu_sq_pos
    let w : ℝ × ℝ := (-u.2, u.1)
    have hdecomp : ∀ x : ℝ × ℝ,
        ((u.1 * x.1 + u.2 * x.2) / (u.1 ^ 2 + u.2 ^ 2)) • u +
        ((-u.2 * x.1 + u.1 * x.2) / (u.1 ^ 2 + u.2 ^ 2)) • w = x := by
      intro x
      ext <;> dsimp [w] <;> field_simp [hu_sq_ne] <;> ring
    have hw_not_V : w ∉ V := by
      intro hwV
      rcases hKt_proper with ⟨x₀, hx₀⟩
      apply hx₀
      rw [← hdecomp x₀]
      exact Ktilde.add_mem (huV _) (hwV _)
    let L : (ℝ × ℝ) →+ ℝ :=
      { toFun := fun x => -u.2 * x.1 + u.1 * x.2
        map_zero' := by simp
        map_add' := fun x y => by simp; ring }
    let S : AddSubgroup ℝ := Ktilde.map L
    rcases AddSubgroup.dense_or_cyclic S with hS_dense | ⟨δ, hS_cyc⟩
    · exfalso
      apply hw_not_V
      have hex : ∀ n : ℕ, ∃ x ∈ Ktilde, 0 < L x ∧ L x < 1 / ((n : ℝ) + 1) := by
        intro n
        have hopen : IsOpen (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) := isOpen_Ioo
        have hne : (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))).Nonempty := by
          refine ⟨1 / (2 * ((n : ℝ) + 1)), ?_, ?_⟩
          · positivity
          · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have : (n : ℝ) + 1 < 2 * ((n : ℝ) + 1) := by linarith
            exact one_div_lt_one_div_of_lt hpos this
        rcases hS_dense.inter_open_nonempty _ hopen hne with ⟨s, hsIoo, hsS⟩
        rcases hsS with ⟨x, hxK, rfl⟩
        exact ⟨x, hxK, hsIoo.1, hsIoo.2⟩
      choose xn hxn_mem hxn_pos hxn_lt using hex
      let c : ℕ → ℝ := fun n => L (xn n) / (u.1 ^ 2 + u.2 ^ 2)
      have hc_pos : ∀ n, 0 < c n := fun n => div_pos (hxn_pos n) hu_sq_pos
      have hc_lim : Filter.Tendsto c Filter.atTop (nhds 0) := by
        refine squeeze_zero (g := fun n : ℕ => (1 / ((n : ℝ) + 1)) / (u.1 ^ 2 + u.2 ^ 2))
          (fun n => le_of_lt (hc_pos n)) (fun n => ?_) ?_
        · exact div_le_div_of_nonneg_right (le_of_lt (hxn_lt n)) (le_of_lt hu_sq_pos)
        · have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using h1.div_const (u.1 ^ 2 + u.2 ^ 2)
      have hcw : ∀ n, c n • w ∈ Ktilde := by
        intro n
        have hEq : c n • w = xn n - ((u.1 * (xn n).1 + u.2 * (xn n).2) / (u.1 ^ 2 + u.2 ^ 2)) • u := by
          have hd := hdecomp (xn n)
          dsimp [c, L]
          exact eq_sub_of_add_eq' hd
        rw [hEq]
        exact Ktilde.sub_mem (hxn_mem n) (huV _)
      exact hray w c hc_pos hc_lim hcw
    · have hL1 : -u.2 ∈ S := by
        refine ⟨((1 : ℤ), (0 : ℤ)), hZ_mem 1 0, ?_⟩
        simp [L]
      have hL2 : u.1 ∈ S := by
        refine ⟨((0 : ℤ), (1 : ℤ)), hZ_mem 0 1, ?_⟩
        simp [L]
      rw [hS_cyc, AddSubgroup.mem_closure_singleton] at hL1 hL2
      rcases hL1 with ⟨a, ha⟩
      rcases hL2 with ⟨b, hb⟩
      simp only [zsmul_eq_mul] at ha hb
      have hδ_ne : δ ≠ 0 := by
        intro hδ0
        apply hu0
        rw [hδ0, mul_zero] at ha hb
        exact Prod.ext (by show u.1 = 0; linarith) (by show u.2 = 0; linarith)
      have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨ha0, hb0⟩
        rw [ha0, Int.cast_zero, zero_mul] at ha
        rw [hb0, Int.cast_zero, zero_mul] at hb
        apply hu0
        exact Prod.ext (by show u.1 = 0; linarith) (by show u.2 = 0; linarith)
      refine ⟨a, b, hab_ne, ?_⟩
      intro q hq
      rcases coverMap_surjective_unitCube q with ⟨x, -, hx⟩
      have hxK : x ∈ Ktilde := by
        show coverMap x ∈ K
        rwa [hx]
      have hLx : L x ∈ S := ⟨x, hxK, rfl⟩
      rw [hS_cyc, AddSubgroup.mem_closure_singleton] at hLx
      rcases hLx with ⟨m, hm⟩
      simp only [zsmul_eq_mul] at hm
      have hlin : (a : ℝ) * x.1 + (b : ℝ) * x.2 = (m : ℝ) := by
        apply mul_right_cancel₀ hδ_ne
        calc
          ((a : ℝ) * x.1 + (b : ℝ) * x.2) * δ
              = ((a : ℝ) * δ) * x.1 + ((b : ℝ) * δ) * x.2 := by ring
          _ = -u.2 * x.1 + u.1 * x.2 := by rw [ha, hb]
          _ = L x := rfl
          _ = (m : ℝ) * δ := hm.symm
      rw [← hx]
      change (Circle.exp (2 * Real.pi * x.1)) ^ a * (Circle.exp (2 * Real.pi * x.2)) ^ b = 1
      rw [circle_exp_zpow, circle_exp_zpow, ← Circle.exp_add, Circle.exp_eq_one]
      refine ⟨m, ?_⟩
      calc
        (a : ℝ) * (2 * Real.pi * x.1) + (b : ℝ) * (2 * Real.pi * x.2)
            = ((a : ℝ) * x.1 + (b : ℝ) * x.2) * (2 * Real.pi) := by ring
        _ = (m : ℝ) * (2 * Real.pi) := by rw [hlin]
  · have hdisc : ∃ ε > 0, ∀ x ∈ Ktilde, ‖x‖ < ε → x = 0 := by
      by_contra hno
      push Not at hno
      have hex : ∀ n : ℕ, ∃ y ∈ Ktilde, ‖y‖ < 1 / ((n : ℝ) + 1) ∧ y ≠ 0 :=
        fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
      choose y hy_mem hy_norm hy_ne using hex
      let un : ℕ → ℝ × ℝ := fun n => (‖y n‖⁻¹) • y n
      have hun_sphere : ∀ n, un n ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
        intro n
        rw [Metric.mem_sphere, dist_zero_right]
        dsimp [un]
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hy_ne n))
      have hcomp : IsCompact (Metric.sphere (0 : ℝ × ℝ) 1) := isCompact_sphere 0 1
      rcases hcomp.tendsto_subseq hun_sphere with ⟨u, hu_sphere, φ, hφ_mono, hφ_lim⟩
      have hu_norm : ‖u‖ = 1 := by
        rwa [Metric.mem_sphere, dist_zero_right] at hu_sphere
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hu_norm
        norm_num at hu_norm
      have huV : u ∈ V := by
        intro t
        let c : ℕ → ℝ := fun k => ‖y (φ k)‖
        have hc_pos : ∀ k, 0 < c k := fun k => norm_pos_iff.mpr (hy_ne (φ k))
        have hc_lim : Filter.Tendsto c Filter.atTop (nhds 0) := by
          refine squeeze_zero (fun k => le_of_lt (hc_pos k)) (fun k => ?_)
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hle_phi : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
          have h1 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          exact le_trans (le_of_lt (hy_norm (φ k))) h1
        have hmem : ∀ k, (((⌊t / c k⌋ : ℤ) : ℝ) * c k) • un (φ k) ∈ Ktilde := by
          intro k
          have hmul : (((⌊t / c k⌋ : ℤ) : ℝ) * c k) • un (φ k) =
              (⌊t / c k⌋ : ℤ) • y (φ k) := by
            dsimp [un, c]
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt (hc_pos k)), mul_one, hzsmul]
          rw [hmul]
          exact Ktilde.zsmul_mem (hy_mem (φ k)) ⌊t / c k⌋
        have htend : Filter.Tendsto (fun k => (((⌊t / c k⌋ : ℤ) : ℝ) * c k) • un (φ k))
            Filter.atTop (nhds (t • u)) :=
          (floor_mul_tendsto hc_pos hc_lim t).smul hφ_lim
        exact hKt_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
      exact hV ⟨u, huV, hu_ne⟩
    rcases hdisc with ⟨ε, hε_pos, hε⟩
    let Q : Set (ℝ × ℝ) := (Ktilde : Set (ℝ × ℝ)) ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    have hQ_comp : IsCompact Q :=
      (isCompact_Icc.prod isCompact_Icc).inter_left hKt_closed
    have hQ_fin : Q.Finite := by
      have hcov : Q ⊆ ⋃ x ∈ Q, Metric.ball x ε := by
        intro x hx
        exact Set.mem_biUnion hx (Metric.mem_ball_self hε_pos)
      rcases hQ_comp.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcov with
        ⟨F, hFQ, hF_fin, hF_cov⟩
      refine hF_fin.subset ?_
      intro x hxQ
      rcases Set.mem_iUnion₂.mp (hF_cov hxQ) with ⟨y, hyF, hxy⟩
      have hxy_mem : x - y ∈ Ktilde := Ktilde.sub_mem hxQ.1 (hFQ hyF).1
      have hxy_norm : ‖x - y‖ < ε := by
        rwa [← dist_eq_norm]
      have hxy_eq : x = y := sub_eq_zero.mp (hε (x - y) hxy_mem hxy_norm)
      rwa [hxy_eq]
    have hK_sub : (K : Set (Circle × Circle)) ⊆ coverMap '' Q := by
      intro q hq
      rcases coverMap_surjective_unitCube q with ⟨x, hxCube, hxq⟩
      refine ⟨x, ⟨?_, hxCube⟩, hxq⟩
      show coverMap x ∈ K
      rwa [hxq]
    have hK_fin : (K : Set (Circle × Circle)).Finite := (hQ_fin.image coverMap).subset hK_sub
    let _ : Fintype K := hK_fin.fintype
    have hcard_pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
    refine ⟨(Fintype.card K : ℤ), 0, Or.inl (by positivity), ?_⟩
    intro q hq
    have hpow : (⟨q, hq⟩ : K) ^ Fintype.card K = 1 := pow_card_eq_one
    have hqpow : q ^ Fintype.card K = 1 := congrArg Subtype.val hpow
    have hq1 : q.1 ^ Fintype.card K = 1 := congrArg Prod.fst hqpow
    rw [zpow_zero, mul_one, zpow_natCast, hq1]

private noncomputable def diagHom {p : ℕ} (f g : pruferGroup p →* pruferGroup p) :
    pruferGroup p →* Circle × Circle where
  toFun x := ((f x : Circle), (g x : Circle))
  map_one' := by simp
  map_mul' x y := by simp

private lemma diagonalSet_eq_range {p : ℕ} (f g : pruferGroup p →* pruferGroup p) :
    diagonalSet f g = ((diagHom f g).range : Set (Circle × Circle)) := by
  ext q
  simp only [diagonalSet, Set.mem_ofPred_eq, SetLike.mem_coe, MonoidHom.mem_range, diagHom,
    MonoidHom.coe_mk, OneHom.coe_mk]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

private lemma dense_diagonalSet_iff {p : ℕ} (f g : pruferGroup p →* pruferGroup p) :
    Dense (diagonalSet f g) ↔
      ∀ a b : ℤ, (∀ x : pruferGroup p, f x ^ a * g x ^ b = 1) → a = 0 ∧ b = 0 := by
  constructor
  · intro hd a b hrel
    let φ : Circle × Circle → Circle := fun q => q.1 ^ a * q.2 ^ b
    have hφ_cont : Continuous φ :=
      ((continuous_zpow a).comp continuous_fst).mul ((continuous_zpow b).comp continuous_snd)
    have hφ_eq : ∀ q ∈ diagonalSet f g, φ q = 1 := by
      rintro q ⟨x, rfl⟩
      dsimp [φ]
      have hx := congrArg Subtype.val (hrel x)
      simpa using hx
    have hφ_all : ∀ q : Circle × Circle, φ q = 1 := by
      have heq : φ = fun _ => (1 : Circle) :=
        Continuous.ext_on hd hφ_cont continuous_const hφ_eq
      intro q
      exact congrFun heq q
    refine ⟨zpow_eq_one_of_forall_circle a ?_, zpow_eq_one_of_forall_circle b ?_⟩
    · intro z
      have h := hφ_all (z, 1)
      simpa [φ] using h
    · intro z
      have h := hφ_all (1, z)
      simpa [φ] using h
  · intro hlin
    by_contra hnot
    let K : Subgroup (Circle × Circle) := (diagHom f g).range.topologicalClosure
    have hK_closed : IsClosed (K : Set (Circle × Circle)) :=
      Subgroup.isClosed_topologicalClosure _
    have hK_proper : ∃ q₀ : Circle × Circle, q₀ ∉ K := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [diagonalSet_eq_range, dense_iff_closure_eq]
      ext q
      simp only [Set.mem_univ, iff_true]
      exact hall q
    rcases exists_nontrivial_char_of_proper_closed_subgroup K hK_closed hK_proper with
      ⟨a, b, hab_ne, hchar⟩
    have hrel : ∀ x : pruferGroup p, f x ^ a * g x ^ b = 1 := by
      intro x
      apply Subtype.ext
      have hmem : ((f x : Circle), (g x : Circle)) ∈ K :=
        Subgroup.le_topologicalClosure _ ⟨x, rfl⟩
      simpa using hchar _ hmem
    rcases hlin a b hrel with ⟨ha0, hb0⟩
    rcases hab_ne with ha | hb
    · exact ha ha0
    · exact hb hb0

private def lacunaryCoeff (p N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, p ^ (2 ^ i)

private lemma lacunaryCoeff_dvd_sub (p : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    p ^ n ∣ lacunaryCoeff p m - lacunaryCoeff p n := by
  have hsum : lacunaryCoeff p m = lacunaryCoeff p n + ∑ i ∈ Finset.Ico n m, p ^ (2 ^ i) := by
    unfold lacunaryCoeff
    rw [← Finset.sum_range_add_sum_Ico _ hnm]
  rw [hsum, Nat.add_sub_cancel_left]
  refine Finset.dvd_sum fun i hi => ?_
  have hni : n ≤ i := (Finset.mem_Ico.mp hi).1
  have hle : n ≤ 2 ^ i := le_trans hni (le_of_lt (Nat.lt_two_pow_self))
  exact pow_dvd_pow p hle

private lemma lacunaryCoeff_dvd_sub_pow (p k : ℕ) :
    p ^ (2 ^ k) ∣ lacunaryCoeff p (2 ^ k) - lacunaryCoeff p k := by
  have hle : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  have hsum : lacunaryCoeff p (2 ^ k) =
      lacunaryCoeff p k + ∑ i ∈ Finset.Ico k (2 ^ k), p ^ (2 ^ i) := by
    unfold lacunaryCoeff
    rw [← Finset.sum_range_add_sum_Ico _ hle]
  rw [hsum, Nat.add_sub_cancel_left]
  refine Finset.dvd_sum fun i hi => ?_
  have hki : k ≤ i := (Finset.mem_Ico.mp hi).1
  exact pow_dvd_pow p (Nat.pow_le_pow_right (by norm_num) hki)

private lemma lacunaryCoeff_lt {p : ℕ} (hp : 2 ≤ p) :
    ∀ k : ℕ, lacunaryCoeff p (k + 1) < 2 * p ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    simp [lacunaryCoeff]
    omega
  | succ k ih =>
    have hstep : lacunaryCoeff p (k + 2) = lacunaryCoeff p (k + 1) + p ^ (2 ^ (k + 1)) := by
      simp [lacunaryCoeff, Finset.sum_range_succ]
    rw [hstep]
    have hexp : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    have hpow : 2 * p ^ (2 ^ k) ≤ p ^ (2 ^ (k + 1)) := by
      calc
        2 * p ^ (2 ^ k) ≤ p * p ^ (2 ^ k) := Nat.mul_le_mul_right _ hp
        _ = p ^ (2 ^ k + 1) := by rw [pow_succ']
        _ ≤ p ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by omega) hexp
    omega

private lemma prufer_pow_eq_one {p : ℕ} (hp : p ≠ 0) (x : pruferGroup p) :
    ∃ n : ℕ, x ^ (p ^ n) = 1 := by
  rcases x.2 with ⟨n, k, hx⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change (x : Circle) ^ (p ^ n) = 1
  rw [hx, circle_exp_pow, Circle.exp_eq_one]
  refine ⟨k, ?_⟩
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  push_cast
  field_simp [pow_ne_zero n hp']

private lemma pow_lacunaryCoeff_eq {p : ℕ} (x : pruferGroup p) {n m : ℕ}
    (hn : x ^ (p ^ n) = 1) (hm : x ^ (p ^ m) = 1) :
    x ^ lacunaryCoeff p n = x ^ lacunaryCoeff p m := by
  have hle_case : ∀ {a b : ℕ}, a ≤ b → x ^ (p ^ a) = 1 →
      x ^ lacunaryCoeff p a = x ^ lacunaryCoeff p b := by
    intro a b hab ha
    rcases lacunaryCoeff_dvd_sub p hab with ⟨q, hq⟩
    have hmono : lacunaryCoeff p a ≤ lacunaryCoeff p b := by
      unfold lacunaryCoeff
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    have hadd : lacunaryCoeff p b = lacunaryCoeff p a + p ^ a * q := by omega
    rw [hadd, pow_add, pow_mul, ha, one_pow, mul_one]
  rcases le_total n m with hnm | hmn
  · exact hle_case hnm hn
  · exact (hle_case hmn hm).symm

private noncomputable def lacunaryEnd {p : ℕ} (hp : p ≠ 0) : pruferGroup p →* pruferGroup p where
  toFun x := x ^ lacunaryCoeff p (prufer_pow_eq_one hp x).choose
  map_one' := by simp
  map_mul' x y := by
    let n₁ := (prufer_pow_eq_one hp x).choose
    let n₂ := (prufer_pow_eq_one hp y).choose
    let n₃ := (prufer_pow_eq_one hp (x * y)).choose
    let N := max (max n₁ n₂) n₃
    have hx₁ : x ^ (p ^ n₁) = 1 := (prufer_pow_eq_one hp x).choose_spec
    have hy₂ : y ^ (p ^ n₂) = 1 := (prufer_pow_eq_one hp y).choose_spec
    have hxy₃ : (x * y) ^ (p ^ n₃) = 1 := (prufer_pow_eq_one hp (x * y)).choose_spec
    have hlift : ∀ (z : pruferGroup p) {a b : ℕ}, a ≤ b → z ^ (p ^ a) = 1 → z ^ (p ^ b) = 1 := by
      intro z a b hab hz
      rcases pow_dvd_pow p hab with ⟨q, hq⟩
      rw [hq, pow_mul, hz, one_pow]
    have hxN : x ^ (p ^ N) = 1 := hlift x (le_trans (le_max_left _ _) (le_max_left _ _)) hx₁
    have hyN : y ^ (p ^ N) = 1 := hlift y (le_trans (le_max_right _ _) (le_max_left _ _)) hy₂
    have hxyN : (x * y) ^ (p ^ N) = 1 := hlift (x * y) (le_max_right _ _) hxy₃
    rw [pow_lacunaryCoeff_eq (x * y) hxy₃ hxyN, pow_lacunaryCoeff_eq x hx₁ hxN,
      pow_lacunaryCoeff_eq y hy₂ hyN, mul_pow]

private lemma lacunaryEnd_apply_of_pow {p : ℕ} (hp : p ≠ 0) (x : pruferGroup p) {n : ℕ}
    (hn : x ^ (p ^ n) = 1) :
    lacunaryEnd hp x = x ^ lacunaryCoeff p n :=
  pow_lacunaryCoeff_eq x (prufer_pow_eq_one hp x).choose_spec hn

private lemma exists_dense_diagonal {p : ℕ} (hp : Nat.Prime p) :
    ∃ f g : pruferGroup p →* pruferGroup p, Dense (diagonalSet f g) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨MonoidHom.id (pruferGroup p), lacunaryEnd hp0, ?_⟩
  rw [dense_diagonalSet_iff]
  intro a b hrel
  have hdvd : ∀ k : ℕ, ((p : ℤ) ^ (2 ^ k)) ∣ (a + b * (lacunaryCoeff p k : ℤ)) := by
    intro k
    let ζ : pruferGroup p :=
      ⟨Circle.exp ((1 : ℤ) * (2 * Real.pi / (p : ℝ) ^ (2 ^ k))), 2 ^ k, 1, rfl⟩
    have hζ_pow : ζ ^ (p ^ (2 ^ k)) = 1 := by
      apply Subtype.ext
      change (Circle.exp ((1 : ℤ) * (2 * Real.pi / (p : ℝ) ^ (2 ^ k)))) ^ (p ^ (2 ^ k)) = 1
      rw [circle_exp_pow, Circle.exp_eq_one]
      refine ⟨1, ?_⟩
      have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      push_cast
      field_simp [pow_ne_zero (2 ^ k) hp']
    have hgζ : lacunaryEnd hp0 ζ = ζ ^ lacunaryCoeff p k := by
      rw [lacunaryEnd_apply_of_pow hp0 ζ hζ_pow]
      rcases lacunaryCoeff_dvd_sub_pow p k with ⟨q, hq⟩
      have hle : lacunaryCoeff p k ≤ lacunaryCoeff p (2 ^ k) := by
        unfold lacunaryCoeff
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_of_lt Nat.lt_two_pow_self))
      have hadd : lacunaryCoeff p (2 ^ k) = lacunaryCoeff p k + p ^ (2 ^ k) * q := by omega
      rw [hadd, pow_add, pow_mul, hζ_pow, one_pow, mul_one]
    have h1 := hrel ζ
    simp only [MonoidHom.id_apply, hgζ] at h1
    have hval := congrArg Subtype.val h1
    change (ζ : Circle) ^ a * ((ζ : Circle) ^ lacunaryCoeff p k) ^ b = 1 at hval
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add] at hval
    change (Circle.exp ((1 : ℤ) * (2 * Real.pi / (p : ℝ) ^ (2 ^ k)))) ^
      (a + (lacunaryCoeff p k : ℤ) * b) = 1 at hval
    rw [circle_exp_zpow, Circle.exp_eq_one] at hval
    rcases hval with ⟨m, hm⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    have hreal : ((a + b * (lacunaryCoeff p k : ℤ) : ℤ) : ℝ) =
        ((m * (p : ℤ) ^ (2 ^ k) : ℤ) : ℝ) := by
      have hcancel : ((a + (lacunaryCoeff p k : ℤ) * b : ℤ) : ℝ) / (p : ℝ) ^ (2 ^ k) = (m : ℝ) := by
        apply mul_right_cancel₀ hpi
        calc
          ((a + (lacunaryCoeff p k : ℤ) * b : ℤ) : ℝ) / (p : ℝ) ^ (2 ^ k) * (2 * Real.pi)
              = ((a + (lacunaryCoeff p k : ℤ) * b : ℤ) : ℝ) *
                ((1 : ℤ) * (2 * Real.pi / (p : ℝ) ^ (2 ^ k))) := by push_cast; ring
          _ = (m : ℝ) * (2 * Real.pi) := hm
      push_cast at hcancel ⊢
      field_simp [pow_ne_zero (2 ^ k) hp'] at hcancel
      linarith
    have hint : a + b * (lacunaryCoeff p k : ℤ) = (p : ℤ) ^ (2 ^ k) * m := by
      have hcast : a + b * (lacunaryCoeff p k : ℤ) = m * (p : ℤ) ^ (2 ^ k) := by
        exact_mod_cast hreal
      linarith
    exact ⟨m, hint⟩
  have hzero : ∀ k : ℕ, a.natAbs + 2 * b.natAbs < p ^ (2 ^ k) →
      a + b * (lacunaryCoeff p (k + 1) : ℤ) = 0 := by
    intro k hk
    have hdiv := hdvd (k + 1)
    have hbound : (a + b * (lacunaryCoeff p (k + 1) : ℤ)).natAbs < p ^ (2 ^ (k + 1)) := by
      have hcoeff : lacunaryCoeff p (k + 1) < 2 * p ^ (2 ^ k) := lacunaryCoeff_lt hp2 k
      have htri : (a + b * (lacunaryCoeff p (k + 1) : ℤ)).natAbs ≤
          a.natAbs + b.natAbs * lacunaryCoeff p (k + 1) := by
        calc
          (a + b * (lacunaryCoeff p (k + 1) : ℤ)).natAbs
              ≤ a.natAbs + (b * (lacunaryCoeff p (k + 1) : ℤ)).natAbs := Int.natAbs_add_le _ _
          _ = a.natAbs + b.natAbs * lacunaryCoeff p (k + 1) := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hpow_pos : 1 ≤ p ^ (2 ^ k) := Nat.one_le_pow _ _ (by omega)
      have hmul : a.natAbs + b.natAbs * lacunaryCoeff p (k + 1) ≤
          (a.natAbs + 2 * b.natAbs) * p ^ (2 ^ k) := by
        have h1 : a.natAbs ≤ a.natAbs * p ^ (2 ^ k) := Nat.le_mul_of_pos_right _ hpow_pos
        have h2 : b.natAbs * lacunaryCoeff p (k + 1) ≤ b.natAbs * (2 * p ^ (2 ^ k)) :=
          Nat.mul_le_mul_left _ (le_of_lt hcoeff)
        calc
          a.natAbs + b.natAbs * lacunaryCoeff p (k + 1)
              ≤ a.natAbs * p ^ (2 ^ k) + b.natAbs * (2 * p ^ (2 ^ k)) := Nat.add_le_add h1 h2
          _ = (a.natAbs + 2 * b.natAbs) * p ^ (2 ^ k) := by ring
      have hsq : p ^ (2 ^ k) * p ^ (2 ^ k) = p ^ (2 ^ (k + 1)) := by
        rw [← pow_add, pow_succ', two_mul]
      calc
        (a + b * (lacunaryCoeff p (k + 1) : ℤ)).natAbs
            ≤ (a.natAbs + 2 * b.natAbs) * p ^ (2 ^ k) := le_trans htri hmul
        _ < p ^ (2 ^ k) * p ^ (2 ^ k) := Nat.mul_lt_mul_of_pos_right hk hpow_pos
        _ = p ^ (2 ^ (k + 1)) := hsq
    rcases hdiv with ⟨q, hq⟩
    have habs : (a + b * (lacunaryCoeff p (k + 1) : ℤ)).natAbs =
        p ^ (2 ^ (k + 1)) * q.natAbs := by
      have h := congrArg Int.natAbs hq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
      exact h
    have hq0 : q.natAbs = 0 := by
      by_contra hne
      have hge : 1 ≤ q.natAbs := Nat.pos_of_ne_zero hne
      have : p ^ (2 ^ (k + 1)) ≤ p ^ (2 ^ (k + 1)) * q.natAbs :=
        Nat.le_mul_of_pos_right _ hge
      omega
    have hq_zero : q = 0 := Int.natAbs_eq_zero.mp hq0
    rw [hq_zero, mul_zero] at hq
    exact hq
  let k := a.natAbs + 2 * b.natAbs + 1
  have hk1 : a.natAbs + 2 * b.natAbs < p ^ (2 ^ k) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ (2 ^ k) := le_of_lt Nat.lt_two_pow_self
    have h3 : 2 ^ (2 ^ k) ≤ p ^ (2 ^ k) := Nat.pow_le_pow_left hp2 _
    omega
  have hk2 : a.natAbs + 2 * b.natAbs < p ^ (2 ^ (k + 1)) := by
    have hle : p ^ (2 ^ k) ≤ p ^ (2 ^ (k + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    omega
  have heq1 := hzero k hk1
  have heq2 := hzero (k + 1) hk2
  have hdiff : b * ((lacunaryCoeff p (k + 2) : ℤ) - (lacunaryCoeff p (k + 1) : ℤ)) = 0 := by
    linarith
  have hstep : (lacunaryCoeff p (k + 2) : ℤ) - (lacunaryCoeff p (k + 1) : ℤ) =
      (p : ℤ) ^ (2 ^ (k + 1)) := by
    have hnat : lacunaryCoeff p (k + 2) = lacunaryCoeff p (k + 1) + p ^ (2 ^ (k + 1)) := by
      simp [lacunaryCoeff, Finset.sum_range_succ]
    rw [hnat]
    push_cast
    ring
  rw [hstep] at hdiff
  have hpow_ne : (p : ℤ) ^ (2 ^ (k + 1)) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp0)
  have hb0 : b = 0 := (mul_eq_zero.mp hdiff).resolve_right hpow_ne
  rw [hb0, zero_mul, add_zero] at heq1
  exact ⟨heq1, hb0⟩

end OMA_mo_188359_proof

theorem OMA.solution : type_of% @OMA.S_mo_188359.main := by
  intro p hp
  exact ⟨OMA_mo_188359_proof.exists_dense_diagonal hp,
    fun f g => OMA_mo_188359_proof.dense_diagonalSet_iff f g⟩
