import OMAStatements.S_mo_295900
import Mathlib

namespace MO295900

open Filter Topology

/-! ### General length-space helpers via bounded-variation paths -/

def HasPathOfLen {X : Type*} [MetricSpace X] (x y : X) (L : ℝ) : Prop :=
  ∃ γ : Path x y, eVariationOn γ Set.univ ≤ ENNReal.ofReal L

lemma hasPathOfLen_refl {X : Type*} [MetricSpace X] (x : X) : HasPathOfLen x x 0 := by
  refine ⟨Path.refl x, ?_⟩
  have hsub : ((Path.refl x : unitInterval → X) '' Set.univ).Subsingleton := by
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl
  rw [eVariationOn.constant_on hsub]
  simp

lemma hasPathOfLen_symm {X : Type*} [MetricSpace X] {x y : X} {L : ℝ}
    (h : HasPathOfLen x y L) : HasPathOfLen y x L := by
  rcases h with ⟨γ, hγ⟩
  refine ⟨γ.symm, ?_⟩
  have hant : AntitoneOn (fun t : unitInterval => unitInterval.symm t) Set.univ := by
    intro a _ b _ hab
    change (1 - (b : ℝ)) ≤ 1 - (a : ℝ)
    linarith [show (a : ℝ) ≤ (b : ℝ) from hab]
  have hcomp : eVariationOn (γ ∘ unitInterval.symm) Set.univ ≤ eVariationOn γ Set.univ :=
    eVariationOn.comp_le_of_antitoneOn γ unitInterval.symm hant (Set.mapsTo_univ _ _)
  exact le_trans (by simpa [Path.symm] using hcomp) hγ

lemma hasPathOfLen_trans {X : Type*} [MetricSpace X] {x y z : X} {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (h₁ : HasPathOfLen x y L₁) (h₂ : HasPathOfLen y z L₂) :
    HasPathOfLen x z (L₁ + L₂) := by
  rcases h₁ with ⟨γ₁, hγ₁⟩
  rcases h₂ with ⟨γ₂, hγ₂⟩
  refine ⟨γ₁.trans γ₂, ?_⟩
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have huniv : Set.Iic mid ∪ Set.Ici mid = (Set.univ : Set unitInterval) := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total t mid
  have hsplit : eVariationOn (γ₁.trans γ₂) Set.univ =
      eVariationOn (γ₁.trans γ₂) (Set.Iic mid) + eVariationOn (γ₁.trans γ₂) (Set.Ici mid) := by
    rw [← huniv]
    exact eVariationOn.union (γ₁.trans γ₂) isGreatest_Iic isLeast_Ici
  rw [hsplit, ENNReal.ofReal_add hL₁ hL₂]
  refine add_le_add ?_ ?_
  · let φ₁ : unitInterval → unitInterval := fun t =>
      ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
    have hφ₁ : MonotoneOn φ₁ (Set.Iic mid) := by
      intro a _ b _ hab
      change min 1 (2 * (a : ℝ)) ≤ min 1 (2 * (b : ℝ))
      exact min_le_min le_rfl (by linarith [show (a : ℝ) ≤ (b : ℝ) from hab])
    have heq₁ : Set.EqOn (γ₁.trans γ₂) (γ₁ ∘ φ₁) (Set.Iic mid) := by
      intro t ht
      have ht' : (t : ℝ) ≤ 1 / 2 := ht
      simp only [Path.trans_apply, dif_pos ht', Function.comp_apply]
      congr 1
      apply Subtype.ext
      simp only [φ₁, min_eq_right (by linarith : 2 * (t : ℝ) ≤ 1)]
    rw [eVariationOn.eq_of_eqOn heq₁]
    exact le_trans (eVariationOn.comp_le_of_monotoneOn γ₁ φ₁ hφ₁ (Set.mapsTo_univ _ _)) hγ₁
  · let φ₂ : unitInterval → unitInterval := fun t =>
      ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩
    have hφ₂ : MonotoneOn φ₂ (Set.Ici mid) := by
      intro a _ b _ hab
      change max 0 (2 * (a : ℝ) - 1) ≤ max 0 (2 * (b : ℝ) - 1)
      exact max_le_max le_rfl (by linarith [show (a : ℝ) ≤ (b : ℝ) from hab])
    have heq₂ : Set.EqOn (γ₁.trans γ₂) (γ₂ ∘ φ₂) (Set.Ici mid) := by
      intro t ht
      have ht' : 1 / 2 ≤ (t : ℝ) := ht
      by_cases hlt : (t : ℝ) ≤ 1 / 2
      · have hhalf : (t : ℝ) = 1 / 2 := le_antisymm hlt ht'
        simp only [Path.trans_apply, dif_pos hlt, Function.comp_apply]
        have h1 : (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩ : unitInterval) = 1 := by
          apply Subtype.ext; simp [hhalf]
        have h0 : φ₂ t = 0 := by
          apply Subtype.ext; simp [φ₂, hhalf]
        rw [h1, h0, γ₁.target, γ₂.source]
      · simp only [Path.trans_apply, dif_neg hlt, Function.comp_apply]
        congr 1
        apply Subtype.ext
        simp only [φ₂, max_eq_right (by linarith : (0 : ℝ) ≤ 2 * (t : ℝ) - 1)]
    rw [eVariationOn.eq_of_eqOn heq₂]
    exact le_trans (eVariationOn.comp_le_of_monotoneOn γ₂ φ₂ hφ₂ (Set.mapsTo_univ _ _)) hγ₂

lemma hasPathOfLen_of_lipschitz {X : Type*} [MetricSpace X] {x y : X} {L : ℝ}
    (hL : 0 ≤ L) (f : unitInterval → X) (hf0 : f 0 = x) (hf1 : f 1 = y)
    (hlip : ∀ s t : unitInterval, dist (f s) (f t) ≤ |(s : ℝ) - (t : ℝ)| * L) :
    HasPathOfLen x y L := by
  have hcont : Continuous f := by
    rw [Metric.continuous_iff]
    intro s ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun t ht => ?_⟩
    have hdist : |(t : ℝ) - (s : ℝ)| < ε / (L + 1) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using ht
    calc dist (f t) (f s) ≤ |(t : ℝ) - (s : ℝ)| * L := hlip t s
      _ ≤ |(t : ℝ) - (s : ℝ)| * (L + 1) := by
        nlinarith [abs_nonneg ((t : ℝ) - (s : ℝ))]
      _ < (ε / (L + 1)) * (L + 1) := by
        exact mul_lt_mul_of_pos_right hdist (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  refine ⟨⟨⟨f, hcont⟩, hf0, hf1⟩, ?_⟩
  refine iSup_le ?_
  rintro ⟨n, u, hu, _⟩
  have hterm : ∀ i ∈ Finset.range n,
      edist (f (u (i + 1))) (f (u i)) ≤
        ENNReal.ofReal (((u (i + 1) : ℝ) - (u i : ℝ)) * L) := by
    intro i _
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hle : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
    have habs : |(u (i + 1) : ℝ) - (u i : ℝ)| = (u (i + 1) : ℝ) - (u i : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr hle)
    rw [← habs]
    exact hlip (u (i + 1)) (u i)
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (((u (i + 1) : ℝ) - (u i : ℝ)) * L) :=
      Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ)) * L) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i _
      exact mul_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) hL
    _ = ENNReal.ofReal (((u n : ℝ) - (u 0 : ℝ)) * L) := by
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun i => (u i : ℝ)) n]
    _ ≤ ENNReal.ofReal L := by
      apply ENNReal.ofReal_le_ofReal
      have h0 : (0 : ℝ) ≤ (u 0 : ℝ) := (u 0).2.1
      have h1 : (u n : ℝ) ≤ 1 := (u n).2.2
      nlinarith

lemma isLengthSpace_of_hasPathOfLen {X : Type*} [MetricSpace X]
    (h : ∀ x y : X, HasPathOfLen x y (dist x y)) :
    OMA.S_mo_295900.IsLengthSpace X := by
  intro x y
  apply le_antisymm
  · refine le_iInf fun γ => ?_
    simpa [OMA.S_mo_295900.pathLength, γ.source, γ.target] using
      eVariationOn.edist_le γ (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))
  · rcases h x y with ⟨γ, hγ⟩
    exact le_trans (iInf_le _ γ) (by simpa [OMA.S_mo_295900.pathLength, edist_dist] using hγ)

/-! ### Circle arithmetic helpers -/

noncomputable def circ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma circ_pos (n : ℕ) : 0 < circ n := by
  unfold circ; positivity

lemma circ_le_one (n : ℕ) : circ n ≤ 1 := by
  unfold circ
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

def circleDist (L a b : ℝ) : ℝ := min |a - b| (L - |a - b|)

noncomputable def toBase (n : ℕ) (t : ℝ) : ℝ := min t (circ n - t)

lemma circleDist_self (L a : ℝ) (hL : 0 ≤ L) : circleDist L a a = 0 := by
  simp [circleDist, hL]

lemma circleDist_comm (L a b : ℝ) : circleDist L a b = circleDist L b a := by
  simp [circleDist, abs_sub_comm]

lemma circleDist_nonneg {L a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ L) (hb0 : 0 ≤ b) (hb1 : b ≤ L) :
    0 ≤ circleDist L a b := by
  apply le_min (abs_nonneg _)
  have : |a - b| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma circleDist_eq_zero_iff {L a b : ℝ} (ha0 : 0 < a) (ha1 : a < L) (hb0 : 0 < b) (hb1 : b < L) :
    circleDist L a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold circleDist at h
    rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact sub_eq_zero.mp (abs_eq_zero.mp h1)
    · exfalso
      have : |a - b| < L := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  · rintro rfl
    exact circleDist_self L a (by linarith)

lemma circleDist_zero_left {L t : ℝ} (ht0 : 0 ≤ t) : circleDist L 0 t = min t (L - t) := by
  simp [circleDist, abs_of_nonneg ht0]

lemma circleDist_zero_right {L t : ℝ} (ht0 : 0 ≤ t) : circleDist L t 0 = min t (L - t) := by
  rw [circleDist_comm, circleDist_zero_left ht0]

lemma abs_triple_le {L a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ L) (hb0 : 0 ≤ b) (hb1 : b ≤ L) (hc0 : 0 ≤ c) (hc1 : c ≤ L) :
    |a - b| + |b - c| + |a - c| ≤ 2 * L := by
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (b - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (a - c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  linarith

lemma circleDist_triangle {L a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ L) (hb0 : 0 ≤ b) (hb1 : b ≤ L) (hc0 : 0 ≤ c) (hc1 : c ≤ L) :
    circleDist L a c ≤ circleDist L a b + circleDist L b c := by
  have h1 : |a - c| ≤ |a - b| + |b - c| := abs_sub_le a b c
  have h2 : |b - c| ≤ |a - b| + |a - c| := by
    simpa [abs_sub_comm] using abs_sub_le b a c
  have h3 : |a - b| ≤ |a - c| + |b - c| := by
    simpa [abs_sub_comm] using abs_sub_le a c b
  have h4 : |a - b| + |b - c| + |a - c| ≤ 2 * L :=
    abs_triple_le ha0 ha1 hb0 hb1 hc0 hc1
  unfold circleDist
  rcases min_cases |a - b| (L - |a - b|) with ⟨hAB, _⟩ | ⟨hAB, _⟩ <;>
  rcases min_cases |b - c| (L - |b - c|) with ⟨hBC, _⟩ | ⟨hBC, _⟩
  · rw [hAB, hBC]; exact le_trans (min_le_left _ _) h1
  · rw [hAB, hBC]; exact le_trans (min_le_right _ _) (by linarith)
  · rw [hAB, hBC]; exact le_trans (min_le_right _ _) (by linarith)
  · rw [hAB, hBC]; exact le_trans (min_le_left _ _) (by linarith)

lemma toBase_pos {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < circ n) : 0 < toBase n t :=
  lt_min ht0 (sub_pos.mpr ht1)

lemma toBase_le_half {n : ℕ} (t : ℝ) : toBase n t ≤ circ n / 2 := by
  unfold toBase
  rcases le_total t (circ n / 2) with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

/-! ### Base space M: Hawaiian earring with intrinsic metric -/

inductive M : Type
  | base : M
  | petal (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < circ n) : M

noncomputable def distM : M → M → ℝ
  | M.base, M.base => 0
  | M.base, M.petal n t _ _ => toBase n t
  | M.petal n t _ _, M.base => toBase n t
  | M.petal n₁ t₁ _ _, M.petal n₂ t₂ _ _ =>
      if n₁ = n₂ then circleDist (circ n₁) t₁ t₂ else toBase n₁ t₁ + toBase n₂ t₂

lemma distM_self (x : M) : distM x x = 0 := by
  cases x with
  | base => rfl
  | petal n t ht0 ht1 =>
    simp [distM, circleDist_self _ _ (le_of_lt (circ_pos n))]

lemma distM_comm (x y : M) : distM x y = distM y x := by
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · rename_i n₁ t₁ _ _ n₂ t₂ _ _
    simp only [distM]
    by_cases h : n₁ = n₂
    · subst h; simp [circleDist_comm]
    · have h' : n₂ ≠ n₁ := Ne.symm h
      simp [h, h', add_comm]

lemma eq_of_distM_eq_zero {x y : M} (h : distM x y = 0) : x = y := by
  cases x <;> cases y
  · rfl
  · rename_i n t ht0 ht1
    exfalso; change toBase n t = 0 at h; linarith [toBase_pos ht0 ht1]
  · rename_i n t ht0 ht1
    exfalso; change toBase n t = 0 at h; linarith [toBase_pos ht0 ht1]
  · rename_i n₁ t₁ ht₁0 ht₁1 n₂ t₂ ht₂0 ht₂1
    simp only [distM] at h
    by_cases hn : n₁ = n₂
    · subst hn
      simp only [ite_true] at h
      have ht : t₁ = t₂ := (circleDist_eq_zero_iff ht₁0 ht₁1 ht₂0 ht₂1).mp h
      subst ht; rfl
    · simp only [hn, ite_false] at h
      exfalso; linarith [toBase_pos ht₁0 ht₁1, toBase_pos ht₂0 ht₂1]

lemma circleDist_le_toBase_add {n : ℕ} {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ < circ n) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < circ n) :
    circleDist (circ n) t₁ t₂ ≤ toBase n t₁ + toBase n t₂ := by
  have h := circleDist_triangle (L := circ n) (a := t₁) (b := 0) (c := t₂)
    (le_of_lt ht₁0) (le_of_lt ht₁1) le_rfl (le_of_lt (circ_pos n)) (le_of_lt ht₂0) (le_of_lt ht₂1)
  rw [circleDist_zero_right (le_of_lt ht₁0), circleDist_zero_left (le_of_lt ht₂0)] at h
  exact h

lemma toBase_le_circleDist_add {n : ℕ} {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ < circ n) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < circ n) :
    toBase n t₁ ≤ circleDist (circ n) t₁ t₂ + toBase n t₂ := by
  have h := circleDist_triangle (L := circ n) (a := t₁) (b := t₂) (c := 0)
    (le_of_lt ht₁0) (le_of_lt ht₁1) (le_of_lt ht₂0) (le_of_lt ht₂1) le_rfl (le_of_lt (circ_pos n))
  rw [circleDist_zero_right (le_of_lt ht₁0), circleDist_zero_right (le_of_lt ht₂0)] at h
  exact h

lemma distM_triangle (x y z : M) : distM x z ≤ distM x y + distM y z := by
  cases x with
  | base =>
    cases y with
    | base => simp [distM]
    | petal ny ty hy0 hy1 =>
      cases z with
      | base => simp only [distM]; linarith [toBase_pos hy0 hy1]
      | petal nz tz hz0 hz1 =>
        simp only [distM]
        by_cases h : ny = nz
        · subst h; simp only [ite_true]
          have := toBase_le_circleDist_add hz0 hz1 hy0 hy1
          rw [circleDist_comm] at this; linarith
        · simp only [h, ite_false]; linarith [toBase_pos hy0 hy1]
  | petal nx tx hx0 hx1 =>
    cases y with
    | base =>
      cases z with
      | base => simp [distM]
      | petal nz tz hz0 hz1 =>
        simp only [distM]
        by_cases h : nx = nz
        · subst h; simp only [ite_true]
          exact circleDist_le_toBase_add hx0 hx1 hz0 hz1
        · simp [h]
    | petal ny ty hy0 hy1 =>
      cases z with
      | base =>
        simp only [distM]
        by_cases h : nx = ny
        · subst h; simp only [ite_true]
          exact toBase_le_circleDist_add hx0 hx1 hy0 hy1
        · simp only [h, ite_false]; linarith [toBase_pos hy0 hy1]
      | petal nz tz hz0 hz1 =>
        simp only [distM]
        by_cases hxy : nx = ny <;> by_cases hyz : ny = nz
        · subst hxy; subst hyz; simp only [ite_true]
          exact circleDist_triangle (le_of_lt hx0) (le_of_lt hx1)
            (le_of_lt hy0) (le_of_lt hy1) (le_of_lt hz0) (le_of_lt hz1)
        · subst hxy; simp only [hyz, ite_true, ite_false]
          have := toBase_le_circleDist_add hx0 hx1 hy0 hy1
          linarith
        · subst hyz; simp only [hxy, ite_true, ite_false]
          have := toBase_le_circleDist_add hz0 hz1 hy0 hy1
          rw [circleDist_comm] at this; linarith
        · simp only [hxy, hyz, ite_false]
          by_cases hxz : nx = nz
          · subst hxz; simp only [ite_true]
            have := circleDist_le_toBase_add hx0 hx1 hz0 hz1
            linarith [toBase_pos hy0 hy1]
          · simp only [hxz, ite_false]; linarith [toBase_pos hy0 hy1]

noncomputable instance : MetricSpace M where
  dist := distM
  dist_self := distM_self
  dist_comm := distM_comm
  dist_triangle := distM_triangle
  eq_of_dist_eq_zero := eq_of_distM_eq_zero

lemma dist_M_petal_same (n : ℕ) (t₁ t₂ : ℝ) (h10 : 0 < t₁) (h11 : t₁ < circ n)
    (h20 : 0 < t₂) (h21 : t₂ < circ n) :
    dist (M.petal n t₁ h10 h11) (M.petal n t₂ h20 h21) = circleDist (circ n) t₁ t₂ := by
  change distM _ _ = _; simp [distM]

lemma tendsto_of_cauchySeq_cluster {X : Type*} [MetricSpace X] {u : ℕ → X} {a : X}
    (hu : CauchySeq u) (hclus : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, dist (u k) a < ε) :
    Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨k, hkN, hka⟩ := hclus (ε / 2) (half_pos hε) N
  refine ⟨N, fun m hm => ?_⟩
  calc dist (u m) a ≤ dist (u m) (u k) + dist (u k) a := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN m hm k hkN) hka
    _ = ε := add_halves ε

instance : CompleteSpace M := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  by_cases hclus : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, dist (u k) M.base < ε
  · exact ⟨M.base, tendsto_of_cauchySeq_cluster hu hclus⟩
  · push Not at hclus
    obtain ⟨ε, hε, N₀, hN₀⟩ := hclus
    have hu' := Metric.cauchySeq_iff.mp hu
    obtain ⟨N₁, hN₁⟩ := hu' ε hε
    let N := max N₀ N₁
    have hge : ∀ k ≥ N, ε ≤ dist (u k) M.base := fun k hk => hN₀ k (le_trans (le_max_left _ _) hk)
    have hne_base : ∀ k ≥ N, u k ≠ M.base := by
      intro k hk heq
      have := hge k hk
      rw [heq, dist_self] at this
      linarith
    have hcases : ∀ k ≥ N, ∃ n t ht0 ht1, u k = M.petal n t ht0 ht1 := by
      intro k hk
      cases h : u k with
      | base => exact absurd h (hne_base k hk)
      | petal n t ht0 ht1 => exact ⟨n, t, ht0, ht1, rfl⟩
    obtain ⟨n₀, t₀, ht₀0, ht₀1, hN_eq⟩ := hcases N le_rfl
    have hsame_petal : ∀ k ≥ N, ∃ t ht0 ht1, u k = M.petal n₀ t ht0 ht1 := by
      intro k hk
      obtain ⟨n, t, ht0, ht1, heq⟩ := hcases k hk
      have hdist : dist (u k) (u N) < ε :=
        hN₁ k (le_trans (le_max_right _ _) hk) N (le_max_right _ _)
      have hn : n = n₀ := by
        by_contra hne
        have h1 : dist (u k) (u N) = toBase n t + toBase n₀ t₀ := by
          change distM (u k) (u N) = _
          rw [heq, hN_eq]; simp [distM, hne]
        have h2 : ε ≤ toBase n t := by
          have := hge k hk; change ε ≤ distM (u k) M.base at this
          rw [heq] at this; exact this
        have h3 : ε ≤ toBase n₀ t₀ := by
          have := hge N le_rfl; change ε ≤ distM (u N) M.base at this
          rw [hN_eq] at this; exact this
        linarith
      subst hn
      exact ⟨t, ht0, ht1, heq⟩
    let seq : ℕ → ℝ := fun k =>
      if hk : k ≥ N then (hsame_petal k hk).choose else t₀
    have hseq_mem : ∀ k ≥ N, ∃ ht0 ht1, u k = M.petal n₀ (seq k) ht0 ht1 := by
      intro k hk
      simp only [seq, dif_pos hk]
      exact (hsame_petal k hk).choose_spec
    have hseq_bounds : ∀ k ≥ N, ε ≤ seq k ∧ seq k ≤ circ n₀ - ε := by
      intro k hk
      obtain ⟨ht0, ht1, heq⟩ := hseq_mem k hk
      have h1 : ε ≤ toBase n₀ (seq k) := by
        have := hge k hk; change ε ≤ distM (u k) M.base at this
        rw [heq] at this; exact this
      exact ⟨le_trans h1 (min_le_left _ _), by linarith [le_trans h1 (min_le_right _ _)]⟩
    have hseq_dist : ∀ j ≥ N, ∀ k ≥ N, dist (u j) (u k) = |seq j - seq k| := by
      intro j hj k hk
      obtain ⟨htj0, htj1, heqj⟩ := hseq_mem j hj
      obtain ⟨htk0, htk1, heqk⟩ := hseq_mem k hk
      have h1 : dist (u j) (u k) = circleDist (circ n₀) (seq j) (seq k) := by
        change distM (u j) (u k) = _
        rw [heqj, heqk]; simp [distM]
      have hlt : dist (u j) (u k) < ε :=
        hN₁ j (le_trans (le_max_right _ _) hj) k (le_trans (le_max_right _ _) hk)
      obtain ⟨hjL, hjR⟩ := hseq_bounds j hj
      obtain ⟨hkL, hkR⟩ := hseq_bounds k hk
      have hsub : |seq j - seq k| ≤ circ n₀ - 2 * ε :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h1] at hlt ⊢
      unfold circleDist at hlt ⊢
      rcases min_cases |seq j - seq k| (circ n₀ - |seq j - seq k|) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exfalso; linarith
    have hseq_cauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨M₁, hM₁⟩ := hu' δ hδ
      refine ⟨max N M₁, fun j hj k hk => ?_⟩
      rw [Real.dist_eq, ← hseq_dist j (le_trans (le_max_left _ _) hj) k (le_trans (le_max_left _ _) hk)]
      exact hM₁ j (le_trans (le_max_right _ _) hj) k (le_trans (le_max_right _ _) hk)
    obtain ⟨t_lim, ht_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
    have ht_ge : ε ≤ t_lim :=
      ge_of_tendsto ht_lim (eventually_atTop.mpr ⟨N, fun k hk => (hseq_bounds k hk).1⟩)
    have ht_le : t_lim ≤ circ n₀ - ε :=
      le_of_tendsto ht_lim (eventually_atTop.mpr ⟨N, fun k hk => (hseq_bounds k hk).2⟩)
    have ht0 : 0 < t_lim := by linarith
    have ht1 : t_lim < circ n₀ := by linarith
    refine ⟨M.petal n₀ t_lim ht0 ht1, ?_⟩
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rw [Metric.tendsto_atTop] at ht_lim
    obtain ⟨M₂, hM₂⟩ := ht_lim δ hδ
    refine ⟨max N M₂, fun k hk => ?_⟩
    obtain ⟨htk0, htk1, heqk⟩ := hseq_mem k (le_trans (le_max_left _ _) hk)
    have hdist_le : dist (u k) (M.petal n₀ t_lim ht0 ht1) ≤ |seq k - t_lim| := by
      change distM (u k) (M.petal n₀ t_lim ht0 ht1) ≤ _
      rw [heqk]; simp only [distM, ite_true]
      exact min_le_left _ _
    exact lt_of_le_of_lt hdist_le (by simpa [Real.dist_eq] using hM₂ k (le_trans (le_max_right _ _) hk))

lemma hasPathOfLen_M_base_petal_left (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < circ n) :
    HasPathOfLen M.base (M.petal n t ht0 ht1) t := by
  let f : unitInterval → M := fun s =>
    if hs : (s : ℝ) = 0 then M.base
    else M.petal n ((s : ℝ) * t)
      (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) ht0)
      (by nlinarith [s.2.2])
  refine hasPathOfLen_of_lipschitz (le_of_lt ht0) f (by simp [f]) ?_ ?_
  · simp [f]
  · intro s₁ s₂
    by_cases h1 : (s₁ : ℝ) = 0 <;> by_cases h2 : (s₂ : ℝ) = 0
    · simp only [f, dif_pos h1, dif_pos h2, dist_self]
      exact mul_nonneg (abs_nonneg _) (le_of_lt ht0)
    · simp only [f, dif_pos h1, dif_neg h2]
      change toBase n ((s₂ : ℝ) * t) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * t
      rw [h1, zero_sub, abs_neg, abs_of_nonneg s₂.2.1]
      exact min_le_left _ _
    · simp only [f, dif_neg h1, dif_pos h2]
      change toBase n ((s₁ : ℝ) * t) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * t
      rw [h2, sub_zero, abs_of_nonneg s₁.2.1]
      exact min_le_left _ _
    · simp only [f, dif_neg h1, dif_neg h2]
      rw [dist_M_petal_same]
      refine le_trans (min_le_left _ _) ?_
      rw [← sub_mul, abs_mul, abs_of_pos ht0]

lemma hasPathOfLen_M_base_petal_right (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < circ n) :
    HasPathOfLen M.base (M.petal n t ht0 ht1) (circ n - t) := by
  let d := circ n - t
  have hd : 0 < d := sub_pos.mpr ht1
  let f : unitInterval → M := fun s =>
    if hs : (s : ℝ) = 0 then M.base
    else M.petal n (circ n - (s : ℝ) * d)
      (by nlinarith [s.2.2])
      (by nlinarith [lt_of_le_of_ne s.2.1 (Ne.symm hs)])
  refine hasPathOfLen_of_lipschitz (le_of_lt hd) f (by simp [f]) ?_ ?_
  · simp only [f, Set.Icc.coe_one, one_ne_zero, dite_false, one_mul]
    congr 1; simp [d]
  · intro s₁ s₂
    by_cases h1 : (s₁ : ℝ) = 0 <;> by_cases h2 : (s₂ : ℝ) = 0
    · simp only [f, dif_pos h1, dif_pos h2, dist_self]
      exact mul_nonneg (abs_nonneg _) (le_of_lt hd)
    · simp only [f, dif_pos h1, dif_neg h2]
      change toBase n (circ n - (s₂ : ℝ) * d) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * d
      rw [h1, zero_sub, abs_neg, abs_of_nonneg s₂.2.1]
      exact le_trans (min_le_right _ _) (by ring_nf; exact le_rfl)
    · simp only [f, dif_neg h1, dif_pos h2]
      change toBase n (circ n - (s₁ : ℝ) * d) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * d
      rw [h2, sub_zero, abs_of_nonneg s₁.2.1]
      exact le_trans (min_le_right _ _) (by ring_nf; exact le_rfl)
    · simp only [f, dif_neg h1, dif_neg h2]
      rw [dist_M_petal_same]
      refine le_trans (min_le_left _ _) ?_
      have heq : (circ n - (s₁ : ℝ) * d) - (circ n - (s₂ : ℝ) * d) = -(((s₁ : ℝ) - (s₂ : ℝ)) * d) := by
        ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hd]

lemma hasPathOfLen_M_base_petal (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < circ n) :
    HasPathOfLen M.base (M.petal n t ht0 ht1) (toBase n t) := by
  unfold toBase
  rcases min_cases t (circ n - t) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hasPathOfLen_M_base_petal_left n t ht0 ht1
  · rw [h]; exact hasPathOfLen_M_base_petal_right n t ht0 ht1

lemma hasPathOfLen_M_same_petal_seg (n : ℕ) (t₁ t₂ : ℝ)
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ < circ n) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < circ n) :
    HasPathOfLen (M.petal n t₁ ht₁0 ht₁1) (M.petal n t₂ ht₂0 ht₂1) |t₁ - t₂| := by
  let f : unitInterval → M := fun s =>
    M.petal n ((1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂)
      (by by_cases hs : (s : ℝ) = 0
          · simp [hs, ht₁0]
          · have := lt_of_le_of_ne s.2.1 (Ne.symm hs); nlinarith [s.2.2])
      (by by_cases hs : (s : ℝ) = 0
          · simp [hs, ht₁1]
          · have := lt_of_le_of_ne s.2.1 (Ne.symm hs); nlinarith [s.2.2])
  refine hasPathOfLen_of_lipschitz (abs_nonneg _) f ?_ ?_ ?_
  · simp [f]
  · simp [f]
  · intro s₁ s₂
    dsimp only [f]
    rw [dist_M_petal_same]
    refine le_trans (min_le_left _ _) ?_
    have heq : ((1 - (s₁ : ℝ)) * t₁ + (s₁ : ℝ) * t₂) - ((1 - (s₂ : ℝ)) * t₁ + (s₂ : ℝ) * t₂) =
        -((s₁ : ℝ) - (s₂ : ℝ)) * (t₁ - t₂) := by ring
    rw [heq, abs_mul, abs_neg]

lemma isLengthSpace_M : OMA.S_mo_295900.IsLengthSpace M := by
  refine isLengthSpace_of_hasPathOfLen fun x y => ?_
  cases x with
  | base =>
    cases y with
    | base => simpa [dist, distM] using hasPathOfLen_refl M.base
    | petal n t ht0 ht1 => exact hasPathOfLen_M_base_petal n t ht0 ht1
  | petal n₁ t₁ ht₁0 ht₁1 =>
    cases y with
    | base => exact hasPathOfLen_symm (hasPathOfLen_M_base_petal n₁ t₁ ht₁0 ht₁1)
    | petal n₂ t₂ ht₂0 ht₂1 =>
      change HasPathOfLen _ _ (distM _ _)
      simp only [distM]
      by_cases hn : n₁ = n₂
      · subst hn; simp only [ite_true]
        unfold circleDist
        rcases min_cases |t₁ - t₂| (circ n₁ - |t₁ - t₂|) with ⟨h, _⟩ | ⟨h, hle⟩
        · rw [h]; exact hasPathOfLen_M_same_petal_seg n₁ t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1
        · rw [h]
          rcases le_total t₁ t₂ with h12 | h21
          · have habs : |t₁ - t₂| = t₂ - t₁ := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr h12)
            have hsum : circ n₁ - |t₁ - t₂| = t₁ + (circ n₁ - t₂) := by rw [habs]; ring
            rw [hsum]
            exact hasPathOfLen_trans (le_of_lt ht₁0) (le_of_lt (sub_pos.mpr ht₂1))
              (hasPathOfLen_symm (hasPathOfLen_M_base_petal_left n₁ t₁ ht₁0 ht₁1))
              (hasPathOfLen_M_base_petal_right n₁ t₂ ht₂0 ht₂1)
          · have habs : |t₁ - t₂| = t₁ - t₂ := abs_of_nonneg (sub_nonneg.mpr h21)
            have hsum : circ n₁ - |t₁ - t₂| = (circ n₁ - t₁) + t₂ := by rw [habs]; ring
            rw [hsum]
            exact hasPathOfLen_trans (le_of_lt (sub_pos.mpr ht₁1)) (le_of_lt ht₂0)
              (hasPathOfLen_symm (hasPathOfLen_M_base_petal_right n₁ t₁ ht₁0 ht₁1))
              (hasPathOfLen_M_base_petal_left n₁ t₂ ht₂0 ht₂1)
      · simp only [hn, ite_false]
        exact hasPathOfLen_trans (le_of_lt (toBase_pos ht₁0 ht₁1)) (le_of_lt (toBase_pos ht₂0 ht₂1))
          (hasPathOfLen_symm (hasPathOfLen_M_base_petal n₁ t₁ ht₁0 ht₁1))
          (hasPathOfLen_M_base_petal n₂ t₂ ht₂0 ht₂1)

/-! ### Total space E: infinite chain of Hawaiian earrings with 2-sheeted n-th circle at (2n, 2n+1) -/

inductive Arc : Type
  | spine (v : ℤ) : Arc
  | bridge (n : ℕ) (hn : 1 ≤ n) (rev : Bool) : Arc
  | loop (v : ℤ) (n : ℕ) (hn : 1 ≤ n) (hv0 : v ≠ 2 * (n : ℤ)) (hv1 : v ≠ 2 * (n : ℤ) + 1) : Arc

instance : DecidableEq Arc := fun a b => by
  cases a with
  | spine v₁ =>
    cases b with
    | spine v₂ =>
      by_cases h : v₁ = v₂
      · subst h; exact isTrue rfl
      · exact isFalse fun heq => h (Arc.spine.inj heq)
    | bridge _ _ _ => exact isFalse fun h => by cases h
    | loop _ _ _ _ _ => exact isFalse fun h => by cases h
  | bridge n₁ hn₁ r₁ =>
    cases b with
    | spine _ => exact isFalse fun h => by cases h
    | bridge n₂ hn₂ r₂ =>
      by_cases h : n₁ = n₂ ∧ r₁ = r₂
      · rcases h with ⟨rfl, rfl⟩; exact isTrue rfl
      · exact isFalse fun heq => by cases heq; exact h ⟨rfl, rfl⟩
    | loop _ _ _ _ _ => exact isFalse fun h => by cases h
  | loop v₁ n₁ hn₁ hv0₁ hv1₁ =>
    cases b with
    | spine _ => exact isFalse fun h => by cases h
    | bridge _ _ _ => exact isFalse fun h => by cases h
    | loop v₂ n₂ hn₂ hv0₂ hv1₂ =>
      by_cases h : v₁ = v₂ ∧ n₁ = n₂
      · rcases h with ⟨rfl, rfl⟩; exact isTrue rfl
      · exact isFalse fun heq => by cases heq; exact h ⟨rfl, rfl⟩

def src : Arc → ℤ
  | Arc.spine v => v
  | Arc.bridge n _ false => 2 * (n : ℤ)
  | Arc.bridge n _ true => 2 * (n : ℤ) + 1
  | Arc.loop v _ _ _ _ => v

def dst : Arc → ℤ
  | Arc.spine v => v + 1
  | Arc.bridge n _ false => 2 * (n : ℤ) + 1
  | Arc.bridge n _ true => 2 * (n : ℤ)
  | Arc.loop v _ _ _ _ => v

def petalIdx : Arc → ℕ
  | Arc.spine _ => 0
  | Arc.bridge n _ _ => n
  | Arc.loop _ n _ _ _ => n

noncomputable abbrev arcLen (e : Arc) : ℝ := circ (petalIdx e)

lemma arcLen_pos (e : Arc) : 0 < arcLen e := circ_pos (petalIdx e)

lemma arcLen_le_one (e : Arc) : arcLen e ≤ 1 := circ_le_one (petalIdx e)

noncomputable def stepLen (v : ℤ) : ℝ :=
  if 2 ≤ v ∧ v % 2 = 0 then circ (v.toNat / 2) else 1

lemma stepLen_pos (v : ℤ) : 0 < stepLen v := by
  unfold stepLen
  split_ifs
  · exact circ_pos _
  · norm_num

lemma stepLen_le_one (v : ℤ) : stepLen v ≤ 1 := by
  unfold stepLen
  split_ifs
  · exact circ_le_one _
  · exact le_rfl

lemma stepLen_two_mul (n : ℕ) (hn : 1 ≤ n) : stepLen (2 * (n : ℤ)) = circ n := by
  unfold stepLen
  have h1 : 2 ≤ 2 * (n : ℤ) := by omega
  have h2 : (2 * (n : ℤ)) % 2 = 0 := by omega
  rw [if_pos ⟨h1, h2⟩]
  congr 1
  omega

lemma stepLen_odd_or_lt_two {v : ℤ} (h : ¬ (2 ≤ v ∧ v % 2 = 0)) : stepLen v = 1 := by
  unfold stepLen
  exact if_neg h

noncomputable def vposNat : ℕ → ℝ
  | 0 => 0
  | k + 1 => vposNat k + stepLen (k : ℤ)

noncomputable def vpos (v : ℤ) : ℝ :=
  if 0 ≤ v then vposNat v.toNat else (v : ℝ)

lemma vpos_add_one (v : ℤ) : vpos (v + 1) = vpos v + stepLen v := by
  by_cases hv : 0 ≤ v
  · have hv1 : 0 ≤ v + 1 := by omega
    simp only [vpos, if_pos hv, if_pos hv1]
    have hto : (v + 1).toNat = v.toNat + 1 := by omega
    rw [hto, vposNat]
    have hcast : ((v.toNat : ℤ)) = v := Int.toNat_of_nonneg hv
    rw [hcast]
  · have hneg : v < 0 := by omega
    have hstep : stepLen v = 1 := stepLen_odd_or_lt_two (by omega)
    by_cases hv1 : v = -1
    · subst hv1
      simp [vpos, vposNat, hstep]
    · have h1 : ¬ (0 ≤ v + 1) := by omega
      simp only [vpos, if_neg hv, if_neg h1, hstep]
      push_cast; ring

lemma vpos_strictMono : StrictMono vpos := by
  refine strictMono_int_of_lt_succ fun v => ?_
  rw [vpos_add_one]
  linarith [stepLen_pos v]

lemma vpos_add_two_ge (v : ℤ) : vpos v + 1 ≤ vpos (v + 2) := by
  have h : vpos (v + 2) = vpos v + stepLen v + stepLen (v + 1) := by
    have : v + 2 = (v + 1) + 1 := by omega
    rw [this, vpos_add_one, vpos_add_one]
  rw [h]
  by_cases h1 : 2 ≤ v ∧ v % 2 = 0
  · have h2 : ¬ (2 ≤ v + 1 ∧ (v + 1) % 2 = 0) := by omega
    rw [stepLen_odd_or_lt_two h2]
    linarith [stepLen_pos v]
  · rw [stepLen_odd_or_lt_two h1]
    linarith [stepLen_pos (v + 1)]

lemma vpos_add_two_mul_ge (v : ℤ) (k : ℕ) : vpos v + (k : ℝ) ≤ vpos (v + 2 * (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : v + 2 * ((k + 1 : ℕ) : ℤ) = (v + 2 * (k : ℤ)) + 2 := by push_cast; ring
    rw [h1]
    have h2 := vpos_add_two_ge (v + 2 * (k : ℤ))
    push_cast
    linarith

noncomputable def vdist (v w : ℤ) : ℝ := |vpos v - vpos w|

lemma vdist_self (v : ℤ) : vdist v v = 0 := by simp [vdist]

lemma vdist_comm (v w : ℤ) : vdist v w = vdist w v := abs_sub_comm _ _

lemma vdist_nonneg (v w : ℤ) : 0 ≤ vdist v w := abs_nonneg _

lemma vdist_triangle (u v w : ℤ) : vdist u w ≤ vdist u v + vdist v w := abs_sub_le _ _ _

lemma vdist_eq_zero_iff {v w : ℤ} : vdist v w = 0 ↔ v = w := by
  constructor
  · intro h
    exact vpos_strictMono.injective (sub_eq_zero.mp (abs_eq_zero.mp h))
  · rintro rfl; exact vdist_self v

lemma vdist_succ (v : ℤ) : vdist v (v + 1) = stepLen v := by
  unfold vdist
  rw [vpos_add_one, show vpos v - (vpos v + stepLen v) = -stepLen v by ring,
    abs_neg, abs_of_pos (stepLen_pos v)]

lemma vdist_src_dst_le (e : Arc) : vdist (src e) (dst e) ≤ arcLen e := by
  cases e with
  | spine v =>
    simp only [src, dst, arcLen, petalIdx, circ, Nat.cast_zero, zero_add, div_one]
    rw [vdist_succ]
    exact stepLen_le_one v
  | bridge n hn rev =>
    cases rev
    · simp only [src, dst, arcLen, petalIdx]
      rw [vdist_succ, stepLen_two_mul n hn]
    · simp only [src, dst, arcLen, petalIdx]
      rw [vdist_comm, vdist_succ, stepLen_two_mul n hn]
  | loop v n hn _ _ =>
    simp only [src, dst, vdist_self]
    exact le_of_lt (arcLen_pos _)

lemma abs_dst_sub_src_le_one (e : Arc) : |dst e - src e| ≤ 1 := by
  cases e with
  | spine v => simp [src, dst]
  | bridge n hn rev =>
    cases rev <;> simp [src, dst]
  | loop v n hn _ _ => simp [src, dst]

lemma vdist_ge_of_ne {v w : ℤ} (hne : w ≠ v) :
    min (stepLen (v - 1)) (stepLen v) ≤ vdist v w := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : w ≤ v - 1 := by omega
    have h2 : vpos w ≤ vpos (v - 1) := vpos_strictMono.monotone h1
    have h3 : vpos v = vpos (v - 1) + stepLen (v - 1) := by
      have := vpos_add_one (v - 1); rwa [sub_add_cancel] at this
    have h4 : stepLen (v - 1) ≤ vpos v - vpos w := by linarith
    exact le_trans (min_le_left _ _) (le_trans h4 (le_abs_self _))
  · have h1 : v + 1 ≤ w := by omega
    have h2 : vpos (v + 1) ≤ vpos w := vpos_strictMono.monotone h1
    have h3 : vpos (v + 1) = vpos v + stepLen v := vpos_add_one v
    have h4 : stepLen v ≤ vpos w - vpos v := by linarith
    rw [vdist_comm]
    exact le_trans (min_le_right _ _) (le_trans h4 (le_abs_self _))

lemma vdist_growth (v : ℤ) : ((Int.natAbs v / 2 : ℕ) : ℝ) ≤ vdist v 0 := by
  unfold vdist
  have h0 : vpos 0 = 0 := by simp [vpos, vposNat]
  rw [h0, sub_zero]
  by_cases hv : 0 ≤ v
  · have hge : (2 * (Int.natAbs v / 2) : ℤ) ≤ v := by omega
    have h1 := vpos_add_two_mul_ge 0 (Int.natAbs v / 2)
    rw [h0, zero_add, zero_add] at h1
    have h2 : vpos (2 * (Int.natAbs v / 2 : ℕ)) ≤ vpos v := vpos_strictMono.monotone hge
    have h3 : (0 : ℝ) ≤ vpos v := by
      have := Nat.cast_nonneg (α := ℝ) (Int.natAbs v / 2); linarith
    rw [abs_of_nonneg h3]; linarith
  · simp only [vpos, if_neg hv]
    have habs : |(v : ℝ)| = (Int.natAbs v : ℝ) := by
      have hvneg : (v : ℝ) < 0 := by exact_mod_cast (show v < 0 by omega)
      rw [abs_of_neg hvneg]
      have h1 : (-v : ℤ) = (Int.natAbs v : ℤ) := by omega
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simpa using h2
    rw [habs]
    have : Int.natAbs v / 2 ≤ Int.natAbs v := Nat.div_le_self _ _
    exact_mod_cast this

inductive E : Type
  | vert (v : ℤ) : E
  | pt (e : Arc) (t : ℝ) (ht0 : 0 < t) (ht1 : t < arcLen e) : E

noncomputable def distToVert : E → ℤ → ℝ
  | E.vert v, w => vdist v w
  | E.pt e t _ _, w => min (t + vdist (src e) w) ((arcLen e - t) + vdist (dst e) w)

noncomputable def routeDist (e₁ : Arc) (t₁ : ℝ) (e₂ : Arc) (t₂ : ℝ) : ℝ :=
  min
    (min (t₁ + vdist (src e₁) (src e₂) + t₂)
         (t₁ + vdist (src e₁) (dst e₂) + (arcLen e₂ - t₂)))
    (min ((arcLen e₁ - t₁) + vdist (dst e₁) (src e₂) + t₂)
         ((arcLen e₁ - t₁) + vdist (dst e₁) (dst e₂) + (arcLen e₂ - t₂)))

noncomputable def distE : E → E → ℝ
  | E.vert v, E.vert w => vdist v w
  | E.vert v, E.pt e t ht0 ht1 => distToVert (E.pt e t ht0 ht1) v
  | E.pt e t ht0 ht1, E.vert v => distToVert (E.pt e t ht0 ht1) v
  | E.pt e₁ t₁ _ _, E.pt e₂ t₂ _ _ =>
      if e₁ = e₂ then min |t₁ - t₂| (routeDist e₁ t₁ e₂ t₂)
      else routeDist e₁ t₁ e₂ t₂

lemma routeDist_comm (e₁ : Arc) (t₁ : ℝ) (e₂ : Arc) (t₂ : ℝ) :
    routeDist e₁ t₁ e₂ t₂ = routeDist e₂ t₂ e₁ t₁ := by
  unfold routeDist
  have h1 : t₁ + vdist (src e₁) (src e₂) + t₂ = t₂ + vdist (src e₂) (src e₁) + t₁ := by
    rw [vdist_comm]; ring
  have h2 : t₁ + vdist (src e₁) (dst e₂) + (arcLen e₂ - t₂) =
      (arcLen e₂ - t₂) + vdist (dst e₂) (src e₁) + t₁ := by
    rw [vdist_comm]; ring
  have h3 : (arcLen e₁ - t₁) + vdist (dst e₁) (src e₂) + t₂ =
      t₂ + vdist (src e₂) (dst e₁) + (arcLen e₁ - t₁) := by
    rw [vdist_comm]; ring
  have h4 : (arcLen e₁ - t₁) + vdist (dst e₁) (dst e₂) + (arcLen e₂ - t₂) =
      (arcLen e₂ - t₂) + vdist (dst e₂) (dst e₁) + (arcLen e₁ - t₁) := by
    rw [vdist_comm]; ring
  rw [h1, h2, h3, h4]
  generalize t₂ + vdist (src e₂) (src e₁) + t₁ = a
  generalize (arcLen e₂ - t₂) + vdist (dst e₂) (src e₁) + t₁ = b
  generalize t₂ + vdist (src e₂) (dst e₁) + (arcLen e₁ - t₁) = c
  generalize (arcLen e₂ - t₂) + vdist (dst e₂) (dst e₁) + (arcLen e₁ - t₁) = d
  simp [min_assoc, min_left_comm]

lemma routeDist_pos {e₁ : Arc} {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < arcLen e₁)
    {e₂ : Arc} {t₂ : ℝ} (ht₂0 : 0 < t₂) (ht₂1 : t₂ < arcLen e₂) :
    0 < routeDist e₁ t₁ e₂ t₂ := by
  unfold routeDist
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
  · linarith [vdist_nonneg (src e₁) (src e₂)]
  · linarith [vdist_nonneg (src e₁) (dst e₂)]
  · linarith [vdist_nonneg (dst e₁) (src e₂)]
  · linarith [vdist_nonneg (dst e₁) (dst e₂)]

lemma distToVert_pos_of_pt {e : Arc} {t : ℝ} (ht0 : 0 < t) (ht1 : t < arcLen e) (w : ℤ) :
    0 < distToVert (E.pt e t ht0 ht1) w := by
  simp only [distToVert]
  exact lt_min (by linarith [vdist_nonneg (src e) w]) (by linarith [vdist_nonneg (dst e) w])

lemma distE_self (x : E) : distE x x = 0 := by
  cases x with
  | vert v => exact vdist_self v
  | pt e t ht0 ht1 =>
    simp only [distE, ite_true, sub_self, abs_zero]
    exact min_eq_left (le_of_lt (routeDist_pos ht0 ht1 ht0 ht1))

lemma distE_comm (x y : E) : distE x y = distE y x := by
  cases x <;> cases y
  · exact vdist_comm _ _
  · rfl
  · rfl
  · rename_i e₁ t₁ _ _ e₂ t₂ _ _
    simp only [distE]
    by_cases h : e₁ = e₂
    · subst h; simp [abs_sub_comm, routeDist_comm]
    · have h' : e₂ ≠ e₁ := Ne.symm h
      simp [h, h', routeDist_comm]

lemma eq_of_distE_eq_zero {x y : E} (h : distE x y = 0) : x = y := by
  cases x <;> cases y
  · exact congrArg E.vert (vdist_eq_zero_iff.mp h)
  · rename_i v e t ht0 ht1
    exfalso; change distToVert (E.pt e t ht0 ht1) v = 0 at h
    linarith [distToVert_pos_of_pt ht0 ht1 v]
  · rename_i e t ht0 ht1 v
    exfalso; change distToVert (E.pt e t ht0 ht1) v = 0 at h
    linarith [distToVert_pos_of_pt ht0 ht1 v]
  · rename_i e₁ t₁ ht₁0 ht₁1 e₂ t₂ ht₂0 ht₂1
    simp only [distE] at h
    by_cases he : e₁ = e₂
    · subst he
      simp only [ite_true] at h
      rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
      · have ht : t₁ = t₂ := sub_eq_zero.mp (abs_eq_zero.mp h1)
        subst ht; rfl
      · exfalso; linarith [routeDist_pos ht₁0 ht₁1 ht₂0 ht₂1]
    · simp only [he, ite_false] at h
      exfalso; linarith [routeDist_pos ht₁0 ht₁1 ht₂0 ht₂1]

/-! #### Four clean lemmas for the metric-graph triangle inequality -/

lemma vdist_le_distToVert_add (y : E) (w₁ w₂ : ℤ) :
    vdist w₁ w₂ ≤ distToVert y w₁ + distToVert y w₂ := by
  cases y with
  | vert v =>
    calc vdist w₁ w₂ ≤ vdist w₁ v + vdist v w₂ := vdist_triangle w₁ v w₂
      _ = vdist v w₁ + vdist v w₂ := by rw [vdist_comm w₁ v]
  | pt e t ht0 ht1 =>
    simp only [distToVert]
    have hL : vdist (src e) (dst e) ≤ arcLen e := vdist_src_dst_le e
    rcases min_cases (t + vdist (src e) w₁) ((arcLen e - t) + vdist (dst e) w₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases (t + vdist (src e) w₂) ((arcLen e - t) + vdist (dst e) w₂) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h1, h2]
      have := vdist_triangle w₁ (src e) w₂
      rw [vdist_comm w₁ (src e)] at this; linarith
    · rw [h1, h2]
      have htri1 := vdist_triangle w₁ (src e) (dst e)
      have htri2 := vdist_triangle w₁ (dst e) w₂
      rw [vdist_comm w₁ (src e)] at htri1
      linarith
    · rw [h1, h2]
      have htri1 := vdist_triangle w₁ (dst e) (src e)
      have htri2 := vdist_triangle w₁ (src e) w₂
      rw [vdist_comm w₁ (dst e), vdist_comm (dst e) (src e)] at htri1
      linarith
    · rw [h1, h2]
      have := vdist_triangle w₁ (dst e) w₂
      rw [vdist_comm w₁ (dst e)] at this; linarith

lemma distToVert_le_vdist_add (x : E) (w₁ w₂ : ℤ) :
    distToVert x w₁ ≤ vdist w₁ w₂ + distToVert x w₂ := by
  cases x with
  | vert v =>
    calc vdist v w₁ ≤ vdist v w₂ + vdist w₂ w₁ := vdist_triangle v w₂ w₁
      _ = vdist w₁ w₂ + vdist v w₂ := by rw [vdist_comm w₂ w₁, add_comm]
  | pt e t ht0 ht1 =>
    simp only [distToVert]
    rcases min_cases (t + vdist (src e) w₂) ((arcLen e - t) + vdist (dst e) w₂) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      refine le_trans (min_le_left _ _) ?_
      have := vdist_triangle (src e) w₂ w₁
      rw [vdist_comm w₂ w₁] at this; linarith
    · rw [h]
      refine le_trans (min_le_right _ _) ?_
      have := vdist_triangle (dst e) w₂ w₁
      rw [vdist_comm w₂ w₁] at this; linarith

lemma distE_le_distToVert_add (x y : E) (w : ℤ) :
    distE x y ≤ distToVert x w + distToVert y w := by
  cases x with
  | vert v =>
    cases y with
    | vert u =>
      calc vdist v u ≤ vdist v w + vdist w u := vdist_triangle v w u
        _ = vdist v w + vdist u w := by rw [vdist_comm w u]
    | pt e t ht0 ht1 =>
      change distToVert (E.pt e t ht0 ht1) v ≤ vdist v w + distToVert (E.pt e t ht0 ht1) w
      exact distToVert_le_vdist_add _ v w
  | pt e₁ t₁ ht₁0 ht₁1 =>
    cases y with
    | vert u =>
      change distToVert (E.pt e₁ t₁ ht₁0 ht₁1) u ≤ distToVert (E.pt e₁ t₁ ht₁0 ht₁1) w + vdist u w
      rw [add_comm]
      exact distToVert_le_vdist_add _ u w
    | pt e₂ t₂ ht₂0 ht₂1 =>
      have hle : distE (E.pt e₁ t₁ ht₁0 ht₁1) (E.pt e₂ t₂ ht₂0 ht₂1) ≤ routeDist e₁ t₁ e₂ t₂ := by
        simp only [distE]
        split_ifs
        · exact min_le_right _ _
        · exact le_rfl
      refine le_trans hle ?_
      simp only [distToVert, routeDist]
      rcases min_cases (t₁ + vdist (src e₁) w) ((arcLen e₁ - t₁) + vdist (dst e₁) w) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases min_cases (t₂ + vdist (src e₂) w) ((arcLen e₂ - t₂) + vdist (dst e₂) w) with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h1, h2]
        refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
        have := vdist_triangle (src e₁) w (src e₂)
        rw [vdist_comm w (src e₂)] at this; linarith
      · rw [h1, h2]
        refine le_trans (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
        have := vdist_triangle (src e₁) w (dst e₂)
        rw [vdist_comm w (dst e₂)] at this; linarith
      · rw [h1, h2]
        refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
        have := vdist_triangle (dst e₁) w (src e₂)
        rw [vdist_comm w (src e₂)] at this; linarith
      · rw [h1, h2]
        refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
        have := vdist_triangle (dst e₁) w (dst e₂)
        rw [vdist_comm w (dst e₂)] at this; linarith

lemma distToVert_le_abs_add {e : Arc} {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ < arcLen e) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < arcLen e) (w : ℤ) :
    distToVert (E.pt e t₁ ht₁0 ht₁1) w ≤ |t₁ - t₂| + distToVert (E.pt e t₂ ht₂0 ht₂1) w := by
  simp only [distToVert]
  have habs1 : t₁ - t₂ ≤ |t₁ - t₂| := le_abs_self _
  have habs2 : t₂ - t₁ ≤ |t₁ - t₂| := by rw [abs_sub_comm]; exact le_abs_self _
  rcases min_cases (t₂ + vdist (src e) w) ((arcLen e - t₂) + vdist (dst e) w) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact le_trans (min_le_left _ _) (by linarith)
  · rw [h]; exact le_trans (min_le_right _ _) (by linarith)

lemma routeDist_eq_min_distToVert {e₁ : Arc} {t₁ : ℝ}
    {e₂ : Arc} {t₂ : ℝ} (ht₂0 : 0 < t₂) (ht₂1 : t₂ < arcLen e₂) :
    routeDist e₁ t₁ e₂ t₂ =
      min (t₁ + distToVert (E.pt e₂ t₂ ht₂0 ht₂1) (src e₁))
          ((arcLen e₁ - t₁) + distToVert (E.pt e₂ t₂ ht₂0 ht₂1) (dst e₁)) := by
  unfold routeDist distToVert
  rw [add_min, add_min]
  have h1 : t₁ + (t₂ + vdist (src e₂) (src e₁)) = t₁ + vdist (src e₁) (src e₂) + t₂ := by
    rw [vdist_comm]; ring
  have h2 : t₁ + ((arcLen e₂ - t₂) + vdist (dst e₂) (src e₁)) =
      t₁ + vdist (src e₁) (dst e₂) + (arcLen e₂ - t₂) := by
    rw [vdist_comm]; ring
  have h3 : (arcLen e₁ - t₁) + (t₂ + vdist (src e₂) (dst e₁)) =
      (arcLen e₁ - t₁) + vdist (dst e₁) (src e₂) + t₂ := by
    rw [vdist_comm]; ring
  have h4 : (arcLen e₁ - t₁) + ((arcLen e₂ - t₂) + vdist (dst e₂) (dst e₁)) =
      (arcLen e₁ - t₁) + vdist (dst e₁) (dst e₂) + (arcLen e₂ - t₂) := by
    rw [vdist_comm]; ring
  rw [h1, h2, h3, h4]

lemma exists_vert_of_routeDist {e₁ : Arc} {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < arcLen e₁)
    {e₂ : Arc} {t₂ : ℝ} (ht₂0 : 0 < t₂) (ht₂1 : t₂ < arcLen e₂) :
    ∃ w : ℤ, distToVert (E.pt e₁ t₁ ht₁0 ht₁1) w + distToVert (E.pt e₂ t₂ ht₂0 ht₂1) w ≤
      routeDist e₁ t₁ e₂ t₂ := by
  rw [routeDist_eq_min_distToVert ht₂0 ht₂1]
  rcases min_cases (t₁ + distToVert (E.pt e₂ t₂ ht₂0 ht₂1) (src e₁))
      ((arcLen e₁ - t₁) + distToVert (E.pt e₂ t₂ ht₂0 ht₂1) (dst e₁)) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    refine ⟨src e₁, ?_⟩
    have hsrc : distToVert (E.pt e₁ t₁ ht₁0 ht₁1) (src e₁) ≤ t₁ := by
      simp only [distToVert, vdist_self, add_zero]; exact min_le_left _ _
    linarith
  · rw [h]
    refine ⟨dst e₁, ?_⟩
    have hdst : distToVert (E.pt e₁ t₁ ht₁0 ht₁1) (dst e₁) ≤ arcLen e₁ - t₁ := by
      simp only [distToVert, vdist_self, add_zero]; exact min_le_right _ _
    linarith

lemma distE_decomp (x y : E) :
    (∃ w : ℤ, distToVert x w + distToVert y w ≤ distE x y) ∨
    (∃ (e : Arc) (t₁ t₂ : ℝ) (h10 : 0 < t₁) (h11 : t₁ < arcLen e)
       (h20 : 0 < t₂) (h21 : t₂ < arcLen e),
       x = E.pt e t₁ h10 h11 ∧ y = E.pt e t₂ h20 h21 ∧ distE x y = |t₁ - t₂|) := by
  cases x with
  | vert v =>
    left; refine ⟨v, ?_⟩
    cases y <;> simp [distToVert, distE, vdist_self, vdist_comm]
  | pt e₁ t₁ h10 h11 =>
    cases y with
    | vert v =>
      left; refine ⟨v, ?_⟩
      simp [distToVert, distE, vdist_self]
    | pt e₂ t₂ h20 h21 =>
      by_cases he : e₁ = e₂
      · subst he
        simp only [distE, ite_true]
        rcases min_cases |t₁ - t₂| (routeDist e₁ t₁ e₁ t₂) with ⟨h, _⟩ | ⟨h, _⟩
        · right; exact ⟨e₁, t₁, t₂, h10, h11, h20, h21, rfl, rfl, h⟩
        · left; rw [h]; exact exists_vert_of_routeDist h10 h11 h20 h21
      · left
        simp only [distE, he, ite_false]
        exact exists_vert_of_routeDist h10 h11 h20 h21

lemma distE_triangle (x y z : E) : distE x z ≤ distE x y + distE y z := by
  rcases distE_decomp x y with ⟨w, hw⟩ | ⟨e, tx, ty, hx0, hx1, hy0, hy1, rfl, rfl, hxy⟩
  · rcases distE_decomp y z with ⟨w', hw'⟩ | ⟨e, ty, tz, hy0, hy1, hz0, hz1, rfl, rfl, hyz⟩
    · have h1 := distE_le_distToVert_add x z w
      have h2 := distToVert_le_vdist_add z w w'
      have h3 := vdist_le_distToVert_add y w w'
      linarith
    · have h1 := distE_le_distToVert_add x (E.pt e tz hz0 hz1) w
      have h2 := distToVert_le_abs_add hz0 hz1 hy0 hy1 w
      rw [abs_sub_comm] at h2
      linarith
  · rcases distE_decomp (E.pt e ty hy0 hy1) z with
      ⟨w', hw'⟩ | ⟨e', ty', tz, hy0', hy1', hz0, hz1, heq, rfl, hyz⟩
    · have h1 := distE_le_distToVert_add (E.pt e tx hx0 hx1) z w'
      have h2 := distToVert_le_abs_add hx0 hx1 hy0 hy1 w'
      linarith
    · cases heq
      have hle : distE (E.pt e tx hx0 hx1) (E.pt e tz hz0 hz1) ≤ |tx - tz| := by
        simp only [distE, ite_true]; exact min_le_left _ _
      have habs := abs_sub_le tx ty tz
      linarith

noncomputable instance : MetricSpace E where
  dist := distE
  dist_self := distE_self
  dist_comm := distE_comm
  dist_triangle := distE_triangle
  eq_of_dist_eq_zero := eq_of_distE_eq_zero

lemma dist_E_vert_vert (v w : ℤ) : dist (E.vert v) (E.vert w) = vdist v w := rfl

lemma dist_E_vert_pt (v : ℤ) (e : Arc) (t : ℝ) (h0 : 0 < t) (h1 : t < arcLen e) :
    dist (E.vert v) (E.pt e t h0 h1) = distToVert (E.pt e t h0 h1) v := rfl

lemma dist_E_pt_vert (e : Arc) (t : ℝ) (h0 : 0 < t) (h1 : t < arcLen e) (v : ℤ) :
    dist (E.pt e t h0 h1) (E.vert v) = distToVert (E.pt e t h0 h1) v := rfl

lemma dist_E_pt_same (e : Arc) (t₁ t₂ : ℝ) (h10 : 0 < t₁) (h11 : t₁ < arcLen e)
    (h20 : 0 < t₂) (h21 : t₂ < arcLen e) :
    dist (E.pt e t₁ h10 h11) (E.pt e t₂ h20 h21) = min |t₁ - t₂| (routeDist e t₁ e t₂) := by
  change distE _ _ = _; simp [distE]

/-! #### Completeness of E -/

def nearVert : E → ℤ
  | E.vert v => v
  | E.pt e _ _ _ => src e

lemma distE_nearVert_le_one (x : E) : dist x (E.vert (nearVert x)) ≤ 1 := by
  cases x with
  | vert v => simp [nearVert]
  | pt e t ht0 ht1 =>
    change distToVert (E.pt e t ht0 ht1) (src e) ≤ 1
    simp only [distToVert, vdist_self, add_zero]
    exact le_trans (min_le_left _ _) (le_trans (le_of_lt ht1) (arcLen_le_one e))

instance : CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hbdd := hu.isBounded_range
  rw [Metric.isBounded_iff_subset_closedBall (E.vert 0)] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  let B : ℤ := (Nat.ceil (max R 0) + 2) * 2 + 2
  have hB_nonneg : 0 ≤ B := by positivity
  have hmem_Icc : ∀ k : ℕ, nearVert (u k) ∈ Finset.Icc (-B) B := by
    intro k
    rw [Finset.mem_Icc]
    have h1 : dist (u k) (E.vert 0) ≤ R := hR ⟨k, rfl⟩
    have h2 : vdist (nearVert (u k)) 0 ≤ R + 1 := by
      have htri : dist (E.vert (nearVert (u k))) (E.vert 0) ≤
          dist (E.vert (nearVert (u k))) (u k) + dist (u k) (E.vert 0) := dist_triangle _ _ _
      rw [dist_comm (E.vert (nearVert (u k))) (u k), dist_E_vert_vert] at htri
      have hnv := distE_nearVert_le_one (u k)
      linarith
    have h3 := vdist_growth (nearVert (u k))
    have hceil : R ≤ (Nat.ceil (max R 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hnat : (Int.natAbs (nearVert (u k)) / 2 : ℕ) ≤ Nat.ceil (max R 0) + 1 := by
      have hlt : ((Int.natAbs (nearVert (u k)) / 2 : ℕ) : ℝ) <
          ((Nat.ceil (max R 0) + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      have : Int.natAbs (nearVert (u k)) / 2 < Nat.ceil (max R 0) + 2 := by exact_mod_cast hlt
      omega
    have hnat2 : (Int.natAbs (nearVert (u k)) : ℤ) ≤ B - 2 := by omega
    constructor <;> omega
  let S : Finset ℤ := Finset.Icc (-B) B
  by_cases hclus : ∃ v ∈ S, ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, dist (u k) (E.vert v) < ε
  · obtain ⟨v, _, hv⟩ := hclus
    exact ⟨E.vert v, tendsto_of_cauchySeq_cluster hu hv⟩
  · push Not at hclus
    have hchoice : ∀ v ∈ S, ∃ p : ℝ × ℕ, 0 < p.1 ∧ ∀ k ≥ p.2, p.1 ≤ dist (u k) (E.vert v) := by
      intro v hv
      obtain ⟨ε, hε, N, hN⟩ := hclus v hv
      exact ⟨(ε, N), hε, hN⟩
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    classical
    choose pf hpf_pos hpf_ge using fun v (hv : v ∈ S) => hchoice v hv
    let ε := S.inf' hS_ne fun v => if hv : v ∈ S then (pf v hv).1 else 1
    let N₀ := S.sup' hS_ne fun v => if hv : v ∈ S then (pf v hv).2 else 0
    have hε : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro v hv
      simp only [dif_pos hv]
      exact hpf_pos v hv
    have hfar : ∀ v ∈ S, ∀ k ≥ N₀, ε ≤ dist (u k) (E.vert v) := by
      intro v hv k hk
      have hle1 : ε ≤ (pf v hv).1 := by
        have := Finset.inf'_le (f := fun v => if hv : v ∈ S then (pf v hv).1 else 1) hv
        simpa [dif_pos hv] using this
      have hle2 : (pf v hv).2 ≤ N₀ := by
        have := Finset.le_sup' (f := fun v => if hv : v ∈ S then (pf v hv).2 else 0) hv
        simpa [dif_pos hv] using this
      exact le_trans hle1 (hpf_ge v hv k (le_trans hle2 hk))
    have hu' := Metric.cauchySeq_iff.mp hu
    obtain ⟨N₁, hN₁⟩ := hu' ε hε
    let N := max N₀ N₁
    have hge_far : ∀ v ∈ S, ∀ k ≥ N, ε ≤ dist (u k) (E.vert v) :=
      fun v hv k hk => hfar v hv k (le_trans (le_max_left _ _) hk)
    have hcases : ∀ k ≥ N, ∃ e t ht0 ht1, u k = E.pt e t ht0 ht1 := by
      intro k hk
      cases h : u k with
      | vert v =>
        exfalso
        have hvS : v ∈ S := by
          have := hmem_Icc k
          rw [h] at this; exact this
        have := hge_far v hvS k hk
        rw [h, dist_self] at this
        linarith
      | pt e t ht0 ht1 => exact ⟨e, t, ht0, ht1, rfl⟩
    have hbounds_pt : ∀ k ≥ N, ∀ e t ht0 ht1, u k = E.pt e t ht0 ht1 →
        ε ≤ t ∧ ε ≤ arcLen e - t := by
      intro k hk e t ht0 ht1 heq
      have hsrcS : src e ∈ S := by
        have := hmem_Icc k; rw [heq] at this; exact this
      have hdstS : dst e ∈ S := by
        have h1 := hmem_Icc k; rw [heq] at h1
        have h1' : -B + 2 ≤ src e ∧ src e ≤ B - 2 := by
          have := hR ⟨k, rfl⟩
          have h2 : vdist (src e) 0 ≤ R + 1 := by
            have htri : dist (E.vert (src e)) (E.vert 0) ≤
                dist (E.vert (src e)) (u k) + dist (u k) (E.vert 0) := dist_triangle _ _ _
            rw [dist_comm (E.vert (src e)) (u k), dist_E_vert_vert] at htri
            have hnv : dist (u k) (E.vert (src e)) ≤ 1 := by
              have hnv0 := distE_nearVert_le_one (u k)
              rw [heq] at hnv0 ⊢
              exact hnv0
            have h1R : dist (u k) (E.vert 0) ≤ R := hR ⟨k, rfl⟩
            linarith
          have h3 := vdist_growth (src e)
          have hceil : R ≤ (Nat.ceil (max R 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
          have hnat : (Int.natAbs (src e) / 2 : ℕ) ≤ Nat.ceil (max R 0) + 1 := by
            have hlt : ((Int.natAbs (src e) / 2 : ℕ) : ℝ) <
                ((Nat.ceil (max R 0) + 2 : ℕ) : ℝ) := by push_cast; linarith
            have : Int.natAbs (src e) / 2 < Nat.ceil (max R 0) + 2 := by exact_mod_cast hlt
            omega
          constructor <;> omega
        have hdiff := abs_dst_sub_src_le_one e
        rw [Finset.mem_Icc]
        have hdiff1 : -1 ≤ dst e - src e ∧ dst e - src e ≤ 1 := abs_le.mp hdiff
        omega
      have h1 : ε ≤ dist (u k) (E.vert (src e)) := hge_far (src e) hsrcS k hk
      have h2 : ε ≤ dist (u k) (E.vert (dst e)) := hge_far (dst e) hdstS k hk
      rw [heq] at h1 h2
      have h1' : dist (E.pt e t ht0 ht1) (E.vert (src e)) ≤ t := by
        change distToVert (E.pt e t ht0 ht1) (src e) ≤ t
        simp only [distToVert, vdist_self, add_zero]; exact min_le_left _ _
      have h2' : dist (E.pt e t ht0 ht1) (E.vert (dst e)) ≤ arcLen e - t := by
        change distToVert (E.pt e t ht0 ht1) (dst e) ≤ arcLen e - t
        simp only [distToVert, vdist_self, add_zero]; exact min_le_right _ _
      exact ⟨le_trans h1 h1', le_trans h2 h2'⟩
    have hroute_ge : ∀ e₁ t₁ e₂ t₂,
        ε ≤ t₁ → ε ≤ arcLen e₁ - t₁ → ε ≤ t₂ → ε ≤ arcLen e₂ - t₂ →
        2 * ε ≤ routeDist e₁ t₁ e₂ t₂ := by
      intro e₁ t₁ e₂ t₂ h1a h1b h2a h2b
      unfold routeDist
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · linarith [vdist_nonneg (src e₁) (src e₂)]
      · linarith [vdist_nonneg (src e₁) (dst e₂)]
      · linarith [vdist_nonneg (dst e₁) (src e₂)]
      · linarith [vdist_nonneg (dst e₁) (dst e₂)]
    obtain ⟨e₀, t₀, ht₀0, ht₀1, hN_eq⟩ := hcases N le_rfl
    have hsame_arc : ∀ k ≥ N, ∃ t ht0 ht1, u k = E.pt e₀ t ht0 ht1 := by
      intro k hk
      obtain ⟨e, t, ht0, ht1, heq⟩ := hcases k hk
      have hlt : dist (u k) (u N) < ε :=
        hN₁ k (le_trans (le_max_right _ _) hk) N (le_max_right _ _)
      have he : e = e₀ := by
        by_contra hne
        have h1 : dist (u k) (u N) = routeDist e t e₀ t₀ := by
          change distE (u k) (u N) = _
          rw [heq, hN_eq]; simp [distE, hne]
        obtain ⟨ha, hb⟩ := hbounds_pt k hk e t ht0 ht1 heq
        obtain ⟨ha0, hb0⟩ := hbounds_pt N le_rfl e₀ t₀ ht₀0 ht₀1 hN_eq
        have h2 := hroute_ge e t e₀ t₀ ha hb ha0 hb0
        linarith
      subst he
      exact ⟨t, ht0, ht1, heq⟩
    let seq : ℕ → ℝ := fun k =>
      if hk : k ≥ N then (hsame_arc k hk).choose else t₀
    have hseq_mem : ∀ k ≥ N, ∃ ht0 ht1, u k = E.pt e₀ (seq k) ht0 ht1 := by
      intro k hk
      simp only [seq, dif_pos hk]
      exact (hsame_arc k hk).choose_spec
    have hseq_bounds : ∀ k ≥ N, ε ≤ seq k ∧ seq k ≤ arcLen e₀ - ε := by
      intro k hk
      obtain ⟨ht0, ht1, heq⟩ := hseq_mem k hk
      obtain ⟨ha, hb⟩ := hbounds_pt k hk e₀ (seq k) ht0 ht1 heq
      exact ⟨ha, by linarith⟩
    have hseq_dist : ∀ j ≥ N, ∀ k ≥ N, dist (u j) (u k) = |seq j - seq k| := by
      intro j hj k hk
      obtain ⟨htj0, htj1, heqj⟩ := hseq_mem j hj
      obtain ⟨htk0, htk1, heqk⟩ := hseq_mem k hk
      have hlt : dist (u j) (u k) < ε :=
        hN₁ j (le_trans (le_max_right _ _) hj) k (le_trans (le_max_right _ _) hk)
      obtain ⟨hjL, hjR⟩ := hseq_bounds j hj
      obtain ⟨hkL, hkR⟩ := hseq_bounds k hk
      have hr : 2 * ε ≤ routeDist e₀ (seq j) e₀ (seq k) :=
        hroute_ge e₀ (seq j) e₀ (seq k) hjL (by linarith) hkL (by linarith)
      have h1 : dist (u j) (u k) = min |seq j - seq k| (routeDist e₀ (seq j) e₀ (seq k)) := by
        change distE (u j) (u k) = _
        rw [heqj, heqk]; simp [distE]
      rw [h1] at hlt ⊢
      rcases min_cases |seq j - seq k| (routeDist e₀ (seq j) e₀ (seq k)) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exfalso; linarith
    have hseq_cauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨M₁, hM₁⟩ := hu' δ hδ
      refine ⟨max N M₁, fun j hj k hk => ?_⟩
      rw [Real.dist_eq, ← hseq_dist j (le_trans (le_max_left _ _) hj) k (le_trans (le_max_left _ _) hk)]
      exact hM₁ j (le_trans (le_max_right _ _) hj) k (le_trans (le_max_right _ _) hk)
    obtain ⟨t_lim, ht_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
    have ht_ge : ε ≤ t_lim :=
      ge_of_tendsto ht_lim (eventually_atTop.mpr ⟨N, fun k hk => (hseq_bounds k hk).1⟩)
    have ht_le : t_lim ≤ arcLen e₀ - ε :=
      le_of_tendsto ht_lim (eventually_atTop.mpr ⟨N, fun k hk => (hseq_bounds k hk).2⟩)
    have ht0 : 0 < t_lim := by linarith
    have ht1 : t_lim < arcLen e₀ := by linarith
    refine ⟨E.pt e₀ t_lim ht0 ht1, ?_⟩
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rw [Metric.tendsto_atTop] at ht_lim
    obtain ⟨M₂, hM₂⟩ := ht_lim δ hδ
    refine ⟨max N M₂, fun k hk => ?_⟩
    obtain ⟨htk0, htk1, heqk⟩ := hseq_mem k (le_trans (le_max_left _ _) hk)
    have hdist_le : dist (u k) (E.pt e₀ t_lim ht0 ht1) ≤ |seq k - t_lim| := by
      change distE (u k) (E.pt e₀ t_lim ht0 ht1) ≤ _
      rw [heqk]; simp only [distE, ite_true]
      exact min_le_left _ _
    exact lt_of_le_of_lt hdist_le (by simpa [Real.dist_eq] using hM₂ k (le_trans (le_max_right _ _) hk))

/-! #### Length space property of E -/

lemma hasPathOfLen_E_arc_full (e : Arc) :
    HasPathOfLen (E.vert (src e)) (E.vert (dst e)) (arcLen e) := by
  let L := arcLen e
  have hL : 0 < L := arcLen_pos e
  let f : unitInterval → E := fun s =>
    if hs0 : (s : ℝ) = 0 then E.vert (src e)
    else if hs1 : (s : ℝ) = 1 then E.vert (dst e)
    else E.pt e ((s : ℝ) * L)
      (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) hL)
      (by nlinarith [lt_of_le_of_ne s.2.2 hs1])
  refine hasPathOfLen_of_lipschitz (le_of_lt hL) f (by simp [f]) (by simp [f]) ?_
  intro s₁ s₂
  by_cases h10 : (s₁ : ℝ) = 0 <;> by_cases h11 : (s₁ : ℝ) = 1 <;>
  by_cases h20 : (s₂ : ℝ) = 0 <;> by_cases h21 : (s₂ : ℝ) = 1
  all_goals try (exfalso; linarith)
  · simp only [f, dif_pos h10, dif_pos h20, dist_self]
    exact mul_nonneg (abs_nonneg _) (le_of_lt hL)
  · simp only [f, dif_pos h10, dif_neg h20, dif_pos h21]
    change vdist (src e) (dst e) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * L
    rw [h10, h21]; simpa using vdist_src_dst_le e
  · simp only [f, dif_pos h10, dif_neg h20, dif_neg h21]
    rw [dist_E_vert_pt]
    simp only [distToVert, vdist_self, add_zero]
    rw [h10, zero_sub, abs_neg, abs_of_nonneg s₂.2.1]
    exact min_le_left _ _
  · simp only [f, dif_neg h10, dif_pos h11, dif_pos h20]
    change vdist (dst e) (src e) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * L
    rw [h11, h20, vdist_comm]; simpa using vdist_src_dst_le e
  · simp only [f, dif_neg h10, dif_pos h11, dif_neg h20, dif_pos h21, dist_self]
    exact mul_nonneg (abs_nonneg _) (le_of_lt hL)
  · simp only [f, dif_neg h10, dif_pos h11, dif_neg h20, dif_neg h21]
    rw [dist_E_vert_pt]
    simp only [distToVert, vdist_self, add_zero]
    rw [h11, abs_of_nonneg (sub_nonneg.mpr s₂.2.2)]
    refine le_trans (min_le_right _ _) ?_
    change L - (s₂ : ℝ) * L ≤ (1 - (s₂ : ℝ)) * L; nlinarith
  · simp only [f, dif_neg h10, dif_neg h11, dif_pos h20]
    rw [dist_E_pt_vert]
    simp only [distToVert, vdist_self, add_zero]
    rw [h20, sub_zero, abs_of_nonneg s₁.2.1]
    exact min_le_left _ _
  · simp only [f, dif_neg h10, dif_neg h11, dif_neg h20, dif_pos h21]
    rw [dist_E_pt_vert]
    simp only [distToVert, vdist_self, add_zero]
    rw [h21, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr s₁.2.2)]
    refine le_trans (min_le_right _ _) ?_
    change L - (s₁ : ℝ) * L ≤ (1 - (s₁ : ℝ)) * L; nlinarith
  · simp only [f, dif_neg h10, dif_neg h11, dif_neg h20, dif_neg h21]
    rw [dist_E_pt_same]
    refine le_trans (min_le_left _ _) ?_
    rw [← sub_mul, abs_mul, abs_of_pos hL]

lemma hasPathOfLen_E_vert_succ (v : ℤ) :
    HasPathOfLen (E.vert v) (E.vert (v + 1)) (stepLen v) := by
  by_cases h : 2 ≤ v ∧ v % 2 = 0
  · let n := v.toNat / 2
    have hn : 1 ≤ n := by omega
    have hv : v = 2 * (n : ℤ) := by omega
    have hstep : stepLen v = arcLen (Arc.bridge n hn false) := by
      rw [hv, stepLen_two_mul n hn]; rfl
    rw [hstep, hv]
    exact hasPathOfLen_E_arc_full (Arc.bridge n hn false)
  · have hstep : stepLen v = arcLen (Arc.spine v) := by
      rw [stepLen_odd_or_lt_two h]; simp [arcLen, petalIdx, circ]
    rw [hstep]
    exact hasPathOfLen_E_arc_full (Arc.spine v)

lemma hasPathOfLen_E_vert_add_nat (v : ℤ) (k : ℕ) :
    HasPathOfLen (E.vert v) (E.vert (v + (k : ℤ))) (vpos (v + (k : ℤ)) - vpos v) := by
  induction k with
  | zero => simpa using hasPathOfLen_refl (E.vert v)
  | succ k ih =>
    have hpos1 : 0 ≤ vpos (v + (k : ℤ)) - vpos v :=
      sub_nonneg.mpr (vpos_strictMono.monotone (by omega))
    have hpos2 : 0 ≤ stepLen (v + (k : ℤ)) := le_of_lt (stepLen_pos _)
    have hsum : vpos (v + ((k + 1 : ℕ) : ℤ)) - vpos v =
        (vpos (v + (k : ℤ)) - vpos v) + stepLen (v + (k : ℤ)) := by
      have : v + ((k + 1 : ℕ) : ℤ) = (v + (k : ℤ)) + 1 := by push_cast; ring
      rw [this, vpos_add_one]; ring
    rw [hsum]
    have hcast : v + ((k + 1 : ℕ) : ℤ) = (v + (k : ℤ)) + 1 := by push_cast; ring
    rw [hcast]
    exact hasPathOfLen_trans hpos1 hpos2 ih (hasPathOfLen_E_vert_succ (v + (k : ℤ)))

lemma hasPathOfLen_E_vert (v w : ℤ) :
    HasPathOfLen (E.vert v) (E.vert w) (vdist v w) := by
  rcases le_total v w with hvw | hwv
  · let k := (w - v).toNat
    have hk : v + (k : ℤ) = w := by omega
    have hvd : vdist v w = vpos w - vpos v := by
      unfold vdist; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (vpos_strictMono.monotone hvw))]
    rw [hvd, ← hk]
    exact hasPathOfLen_E_vert_add_nat v k
  · let k := (v - w).toNat
    have hk : w + (k : ℤ) = v := by omega
    have hvd : vdist v w = vpos v - vpos w := by
      unfold vdist; exact abs_of_nonneg (sub_nonneg.mpr (vpos_strictMono.monotone hwv))
    rw [hvd, ← hk]
    exact hasPathOfLen_symm (hasPathOfLen_E_vert_add_nat w k)

lemma hasPathOfLen_E_src_pt (e : Arc) (t : ℝ) (ht0 : 0 < t) (ht1 : t < arcLen e) :
    HasPathOfLen (E.vert (src e)) (E.pt e t ht0 ht1) t := by
  let f : unitInterval → E := fun s =>
    if hs : (s : ℝ) = 0 then E.vert (src e)
    else E.pt e ((s : ℝ) * t)
      (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) ht0)
      (by nlinarith [s.2.2])
  refine hasPathOfLen_of_lipschitz (le_of_lt ht0) f (by simp [f]) (by simp [f]) ?_
  intro s₁ s₂
  by_cases h1 : (s₁ : ℝ) = 0 <;> by_cases h2 : (s₂ : ℝ) = 0
  · simp only [f, dif_pos h1, dif_pos h2, dist_self]
    exact mul_nonneg (abs_nonneg _) (le_of_lt ht0)
  · simp only [f, dif_pos h1, dif_neg h2]
    rw [dist_E_vert_pt]
    simp only [distToVert, vdist_self, add_zero]
    rw [h1, zero_sub, abs_neg, abs_of_nonneg s₂.2.1]
    exact min_le_left _ _
  · simp only [f, dif_neg h1, dif_pos h2]
    rw [dist_E_pt_vert]
    simp only [distToVert, vdist_self, add_zero]
    rw [h2, sub_zero, abs_of_nonneg s₁.2.1]
    exact min_le_left _ _
  · simp only [f, dif_neg h1, dif_neg h2]
    rw [dist_E_pt_same]
    refine le_trans (min_le_left _ _) ?_
    rw [← sub_mul, abs_mul, abs_of_pos ht0]

lemma hasPathOfLen_E_pt_dst (e : Arc) (t : ℝ) (ht0 : 0 < t) (ht1 : t < arcLen e) :
    HasPathOfLen (E.pt e t ht0 ht1) (E.vert (dst e)) (arcLen e - t) := by
  let d := arcLen e - t
  have hd : 0 < d := sub_pos.mpr ht1
  let f : unitInterval → E := fun s =>
    if hs : (s : ℝ) = 1 then E.vert (dst e)
    else E.pt e (t + (s : ℝ) * d)
      (by nlinarith [s.2.1])
      (by nlinarith [lt_of_le_of_ne s.2.2 hs])
  refine hasPathOfLen_of_lipschitz (le_of_lt hd) f (by simp [f]) (by simp [f]) ?_
  intro s₁ s₂
  by_cases h1 : (s₁ : ℝ) = 1 <;> by_cases h2 : (s₂ : ℝ) = 1
  · simp only [f, dif_pos h1, dif_pos h2, dist_self]
    exact mul_nonneg (abs_nonneg _) (le_of_lt hd)
  · simp only [f, dif_pos h1, dif_neg h2]
    rw [dist_E_vert_pt]
    simp only [distToVert, vdist_self, add_zero]
    rw [h1, abs_of_nonneg (sub_nonneg.mpr s₂.2.2)]
    refine le_trans (min_le_right _ _) ?_
    change arcLen e - (t + (s₂ : ℝ) * d) ≤ (1 - (s₂ : ℝ)) * d; simp only [d]; ring_nf; exact le_rfl
  · simp only [f, dif_neg h1, dif_pos h2]
    rw [dist_E_pt_vert]
    simp only [distToVert, vdist_self, add_zero]
    rw [h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr s₁.2.2)]
    refine le_trans (min_le_right _ _) ?_
    change arcLen e - (t + (s₁ : ℝ) * d) ≤ (1 - (s₁ : ℝ)) * d; simp only [d]; ring_nf; exact le_rfl
  · simp only [f, dif_neg h1, dif_neg h2]
    rw [dist_E_pt_same]
    refine le_trans (min_le_left _ _) ?_
    have heq : (t + (s₁ : ℝ) * d) - (t + (s₂ : ℝ) * d) = ((s₁ : ℝ) - (s₂ : ℝ)) * d := by ring
    rw [heq, abs_mul, abs_of_pos hd]

lemma hasPathOfLen_E_same_arc (e : Arc) (t₁ t₂ : ℝ)
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ < arcLen e) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < arcLen e) :
    HasPathOfLen (E.pt e t₁ ht₁0 ht₁1) (E.pt e t₂ ht₂0 ht₂1) |t₁ - t₂| := by
  let f : unitInterval → E := fun s =>
    E.pt e ((1 - (s : ℝ)) * t₁ + (s : ℝ) * t₂)
      (by by_cases hs : (s : ℝ) = 0
          · simp [hs, ht₁0]
          · have := lt_of_le_of_ne s.2.1 (Ne.symm hs); nlinarith [s.2.2])
      (by by_cases hs : (s : ℝ) = 0
          · simp [hs, ht₁1]
          · have := lt_of_le_of_ne s.2.1 (Ne.symm hs); nlinarith [s.2.2])
  refine hasPathOfLen_of_lipschitz (abs_nonneg _) f (by simp [f]) (by simp [f]) ?_
  intro s₁ s₂
  dsimp only [f]
  rw [dist_E_pt_same]
  refine le_trans (min_le_left _ _) ?_
  have heq : ((1 - (s₁ : ℝ)) * t₁ + (s₁ : ℝ) * t₂) - ((1 - (s₂ : ℝ)) * t₁ + (s₂ : ℝ) * t₂) =
      -((s₁ : ℝ) - (s₂ : ℝ)) * (t₁ - t₂) := by ring
  rw [heq, abs_mul, abs_neg]

lemma hasPathOfLen_E_pt_vert (e : Arc) (t : ℝ) (ht0 : 0 < t) (ht1 : t < arcLen e) (w : ℤ) :
    HasPathOfLen (E.pt e t ht0 ht1) (E.vert w) (distToVert (E.pt e t ht0 ht1) w) := by
  simp only [distToVert]
  rcases min_cases (t + vdist (src e) w) ((arcLen e - t) + vdist (dst e) w) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact hasPathOfLen_trans (le_of_lt ht0) (vdist_nonneg _ _)
      (hasPathOfLen_symm (hasPathOfLen_E_src_pt e t ht0 ht1))
      (hasPathOfLen_E_vert (src e) w)
  · rw [h]
    exact hasPathOfLen_trans (le_of_lt (sub_pos.mpr ht1)) (vdist_nonneg _ _)
      (hasPathOfLen_E_pt_dst e t ht0 ht1)
      (hasPathOfLen_E_vert (dst e) w)

lemma hasPathOfLen_E_route (e₁ : Arc) (t₁ : ℝ) (ht₁0 : 0 < t₁) (ht₁1 : t₁ < arcLen e₁)
    (e₂ : Arc) (t₂ : ℝ) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < arcLen e₂) :
    HasPathOfLen (E.pt e₁ t₁ ht₁0 ht₁1) (E.pt e₂ t₂ ht₂0 ht₂1) (routeDist e₁ t₁ e₂ t₂) := by
  rw [routeDist_eq_min_distToVert ht₂0 ht₂1]
  rcases min_cases (t₁ + distToVert (E.pt e₂ t₂ ht₂0 ht₂1) (src e₁))
      ((arcLen e₁ - t₁) + distToVert (E.pt e₂ t₂ ht₂0 ht₂1) (dst e₁)) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact hasPathOfLen_trans (le_of_lt ht₁0) (le_of_lt (distToVert_pos_of_pt ht₂0 ht₂1 _))
      (hasPathOfLen_symm (hasPathOfLen_E_src_pt e₁ t₁ ht₁0 ht₁1))
      (hasPathOfLen_symm (hasPathOfLen_E_pt_vert e₂ t₂ ht₂0 ht₂1 (src e₁)))
  · rw [h]
    exact hasPathOfLen_trans (le_of_lt (sub_pos.mpr ht₁1)) (le_of_lt (distToVert_pos_of_pt ht₂0 ht₂1 _))
      (hasPathOfLen_E_pt_dst e₁ t₁ ht₁0 ht₁1)
      (hasPathOfLen_symm (hasPathOfLen_E_pt_vert e₂ t₂ ht₂0 ht₂1 (dst e₁)))

lemma isLengthSpace_E : OMA.S_mo_295900.IsLengthSpace E := by
  refine isLengthSpace_of_hasPathOfLen fun x y => ?_
  cases x with
  | vert v =>
    cases y with
    | vert w => exact hasPathOfLen_E_vert v w
    | pt e t ht0 ht1 => exact hasPathOfLen_symm (hasPathOfLen_E_pt_vert e t ht0 ht1 v)
  | pt e₁ t₁ ht₁0 ht₁1 =>
    cases y with
    | vert w => exact hasPathOfLen_E_pt_vert e₁ t₁ ht₁0 ht₁1 w
    | pt e₂ t₂ ht₂0 ht₂1 =>
      change HasPathOfLen _ _ (distE _ _)
      simp only [distE]
      by_cases he : e₁ = e₂
      · subst he; simp only [ite_true]
        rcases min_cases |t₁ - t₂| (routeDist e₁ t₁ e₁ t₂) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact hasPathOfLen_E_same_arc e₁ t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1
        · rw [h]; exact hasPathOfLen_E_route e₁ t₁ ht₁0 ht₁1 e₁ t₂ ht₂0 ht₂1
      · simp only [he, ite_false]
        exact hasPathOfLen_E_route e₁ t₁ ht₁0 ht₁1 e₂ t₂ ht₂0 ht₂1

/-! ### Projection π : E → M, surjectivity, local isometry, and non-covering -/

def pi : E → M
  | E.vert _ => M.base
  | E.pt e t ht0 ht1 => M.petal (petalIdx e) t ht0 ht1

lemma surjective_pi : Function.Surjective pi := by
  intro y
  cases y with
  | base => exact ⟨E.vert 0, rfl⟩
  | petal n t ht0 ht1 =>
    by_cases hn : n = 0
    · subst hn
      exact ⟨E.pt (Arc.spine 0) t ht0 ht1, rfl⟩
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      exact ⟨E.pt (Arc.loop 0 n hn1 (by omega) (by omega)) t ht0 ht1, rfl⟩

/-! #### Unique outgoing / incoming arcs at each vertex -/

def outArc (v : ℤ) (n : ℕ) : Arc :=
  if hn : n = 0 then Arc.spine v
  else if hv0 : v = 2 * (n : ℤ) then Arc.bridge n (Nat.one_le_iff_ne_zero.mpr hn) false
  else if hv1 : v = 2 * (n : ℤ) + 1 then Arc.bridge n (Nat.one_le_iff_ne_zero.mpr hn) true
  else Arc.loop v n (Nat.one_le_iff_ne_zero.mpr hn) hv0 hv1

def inArc (v : ℤ) (n : ℕ) : Arc :=
  if hn : n = 0 then Arc.spine (v - 1)
  else if hv0 : v = 2 * (n : ℤ) then Arc.bridge n (Nat.one_le_iff_ne_zero.mpr hn) true
  else if hv1 : v = 2 * (n : ℤ) + 1 then Arc.bridge n (Nat.one_le_iff_ne_zero.mpr hn) false
  else Arc.loop v n (Nat.one_le_iff_ne_zero.mpr hn) hv0 hv1

lemma src_outArc (v : ℤ) (n : ℕ) : src (outArc v n) = v := by
  unfold outArc
  split_ifs with h1 h2 h3
  · rfl
  · simp [src, h2]
  · simp [src, h3]
  · rfl

lemma petalIdx_outArc (v : ℤ) (n : ℕ) : petalIdx (outArc v n) = n := by
  unfold outArc
  split_ifs with h1 h2 h3
  · simp [petalIdx, h1]
  · rfl
  · rfl
  · rfl

lemma dst_inArc (v : ℤ) (n : ℕ) : dst (inArc v n) = v := by
  unfold inArc
  split_ifs with h1 h2 h3
  · simp [dst]
  · simp [dst, h2]
  · simp [dst, h3]
  · rfl

lemma petalIdx_inArc (v : ℤ) (n : ℕ) : petalIdx (inArc v n) = n := by
  unfold inArc
  split_ifs with h1 h2 h3
  · simp [petalIdx, h1]
  · rfl
  · rfl
  · rfl

lemma eq_outArc_of_src {e : Arc} {v : ℤ} (hs : src e = v) : e = outArc v (petalIdx e) := by
  cases e with
  | spine u =>
    simp only [src] at hs; subst hs
    simp [outArc, petalIdx]
  | bridge n hn rev =>
    cases rev
    · simp only [src] at hs; subst hs
      have h0 : n ≠ 0 := by omega
      simp [outArc, petalIdx, h0]
    · simp only [src] at hs; subst hs
      have h0 : n ≠ 0 := by omega
      have h1 : (2 * (n : ℤ) + 1) ≠ 2 * (n : ℤ) := by omega
      simp [outArc, petalIdx, h0, h1]
  | loop u n hn hv0 hv1 =>
    simp only [src] at hs; subst hs
    have h0 : n ≠ 0 := by omega
    simp [outArc, petalIdx, h0, hv0, hv1]

lemma eq_inArc_of_dst {e : Arc} {v : ℤ} (hd : dst e = v) : e = inArc v (petalIdx e) := by
  cases e with
  | spine u =>
    simp only [dst] at hd
    have hu : u = v - 1 := by omega
    subst hu
    simp [inArc, petalIdx]
  | bridge n hn rev =>
    cases rev
    · simp only [dst] at hd; subst hd
      have h0 : n ≠ 0 := by omega
      have h1 : (2 * (n : ℤ) + 1) ≠ 2 * (n : ℤ) := by omega
      simp [inArc, petalIdx, h0, h1]
    · simp only [dst] at hd; subst hd
      have h0 : n ≠ 0 := by omega
      simp [inArc, petalIdx, h0]
  | loop u n hn hv0 hv1 =>
    simp only [dst] at hd; subst hd
    have h0 : n ≠ 0 := by omega
    simp [inArc, petalIdx, h0, hv0, hv1]

/-! #### Local isometry at interior points and vertices -/

lemma isLocalIsometry_at_pt (e : Arc) (t : ℝ) (ht0 : 0 < t) (ht1 : t < arcLen e) :
    ∃ U : Set E, IsOpen U ∧ E.pt e t ht0 ht1 ∈ U ∧ IsOpen (pi '' U) ∧
      ∀ a ∈ U, ∀ b ∈ U, dist (pi a) (pi b) = dist a b := by
  let x := E.pt e t ht0 ht1
  let r := min (t / 2) ((arcLen e - t) / 2)
  have hr : 0 < r := lt_min (half_pos ht0) (half_pos (sub_pos.mpr ht1))
  have hr_t : 2 * r ≤ t := by linarith [min_le_left (t / 2) ((arcLen e - t) / 2)]
  have hr_Lt : 2 * r ≤ arcLen e - t := by linarith [min_le_right (t / 2) ((arcLen e - t) / 2)]
  have hr_L : 4 * r ≤ arcLen e := by linarith
  have hmem_ball_E : ∀ a ∈ Metric.ball x r,
      ∃ t' ht'0 ht'1, a = E.pt e t' ht'0 ht'1 ∧ |t' - t| < r := by
    intro a ha
    rw [Metric.mem_ball] at ha
    cases a with
    | vert v =>
      exfalso
      have h1 : 2 * r ≤ dist (E.vert v) x := by
        change 2 * r ≤ distToVert x v
        simp only [distToVert]
        exact le_min (by linarith [vdist_nonneg (src e) v]) (by linarith [vdist_nonneg (dst e) v])
      linarith
    | pt e' t' ht'0 ht'1 =>
      have hroute : 2 * r ≤ routeDist e' t' e t := by
        unfold routeDist
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
        · linarith [vdist_nonneg (src e') (src e)]
        · linarith [vdist_nonneg (src e') (dst e)]
        · linarith [vdist_nonneg (dst e') (src e)]
        · linarith [vdist_nonneg (dst e') (dst e)]
      by_cases he : e' = e
      · subst he
        dsimp only [x] at ha
        rw [dist_E_pt_same] at ha
        have hlt : |t' - t| < r := by
          rcases min_cases |t' - t| (routeDist e' t' e' t) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · exfalso; linarith
        exact ⟨t', ht'0, ht'1, rfl, hlt⟩
      · exfalso
        change distE (E.pt e' t' ht'0 ht'1) (E.pt e t ht0 ht1) < r at ha
        simp only [distE, he, ite_false] at ha
        linarith
  have himg : pi '' Metric.ball x r = Metric.ball (pi x) r := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨t', ht'0, ht'1, rfl, hlt⟩ := hmem_ball_E a ha
      rw [Metric.mem_ball]
      dsimp only [x, pi]
      rw [dist_M_petal_same]
      exact lt_of_le_of_lt (min_le_left _ _) hlt
    · intro hy
      rw [Metric.mem_ball] at hy
      cases y with
      | base =>
        exfalso
        change toBase (petalIdx e) t < r at hy
        have : 2 * r ≤ toBase (petalIdx e) t := le_min hr_t hr_Lt
        linarith
      | petal n' t' ht'0 ht'1 =>
        by_cases hn : n' = petalIdx e
        · subst hn
          dsimp only [x, pi] at hy
          rw [dist_M_petal_same] at hy
          have hlt : |t' - t| < r := by
            unfold circleDist at hy
            rcases min_cases |t' - t| (arcLen e - |t' - t|) with ⟨h, _⟩ | ⟨h, _⟩
            · linarith
            · exfalso
              have h3 : |t' - t| ≤ arcLen e - 2 * r :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              linarith
          refine ⟨E.pt e t' ht'0 ht'1, ?_, rfl⟩
          rw [Metric.mem_ball]
          dsimp only [x]
          rw [dist_E_pt_same]
          exact lt_of_le_of_lt (min_le_left _ _) hlt
        · exfalso
          change distM (M.petal n' t' ht'0 ht'1) (M.petal (petalIdx e) t ht0 ht1) < r at hy
          simp only [distM, hn, ite_false] at hy
          have h1 : 2 * r ≤ toBase (petalIdx e) t := le_min hr_t hr_Lt
          linarith [toBase_pos ht'0 ht'1]
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_, ?_⟩
  · rw [himg]; exact Metric.isOpen_ball
  · intro a ha b hb
    obtain ⟨t₁, ht₁0, ht₁1, rfl, h1⟩ := hmem_ball_E a ha
    obtain ⟨t₂, ht₂0, ht₂1, rfl, h2⟩ := hmem_ball_E b hb
    have h12 : |t₁ - t₂| < 2 * r := by
      have := abs_sub_le t₁ t t₂
      rw [abs_sub_comm t t₂] at this; linarith
    have ht₁_ge : r ≤ t₁ := by linarith [abs_le.mp (le_of_lt h1)]
    have ht₁_le : r ≤ arcLen e - t₁ := by linarith [abs_le.mp (le_of_lt h1)]
    have ht₂_ge : r ≤ t₂ := by linarith [abs_le.mp (le_of_lt h2)]
    have ht₂_le : r ≤ arcLen e - t₂ := by linarith [abs_le.mp (le_of_lt h2)]
    have hr_route : 2 * r ≤ routeDist e t₁ e t₂ := by
      unfold routeDist
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · linarith [vdist_nonneg (src e) (src e)]
      · linarith [vdist_nonneg (src e) (dst e)]
      · linarith [vdist_nonneg (dst e) (src e)]
      · linarith [vdist_nonneg (dst e) (dst e)]
    have hdE : dist (E.pt e t₁ ht₁0 ht₁1) (E.pt e t₂ ht₂0 ht₂1) = |t₁ - t₂| := by
      rw [dist_E_pt_same]
      exact min_eq_left (by linarith)
    have hdM : dist (pi (E.pt e t₁ ht₁0 ht₁1)) (pi (E.pt e t₂ ht₂0 ht₂1)) = |t₁ - t₂| := by
      dsimp only [pi]
      rw [dist_M_petal_same]
      unfold circleDist
      exact min_eq_left (by change |t₁ - t₂| ≤ arcLen e - |t₁ - t₂|; linarith)
    rw [hdM, hdE]

lemma isLocalIsometry_at_vert (v : ℤ) :
    ∃ U : Set E, IsOpen U ∧ E.vert v ∈ U ∧ IsOpen (pi '' U) ∧
      ∀ a ∈ U, ∀ b ∈ U, dist (pi a) (pi b) = dist a b := by
  let r := min (stepLen (v - 1)) (stepLen v) / 4
  have hr : 0 < r := by
    have : 0 < min (stepLen (v - 1)) (stepLen v) := lt_min (stepLen_pos _) (stepLen_pos _)
    dsimp only [r]; linarith
  have hvdist : ∀ w : ℤ, w ≠ v → 4 * r ≤ vdist v w := by
    intro w hw
    have := vdist_ge_of_ne hw
    dsimp only [r]; linarith
  have harc_nonloop : ∀ e : Arc, (src e = v ∨ dst e = v) → src e ≠ dst e → 4 * r ≤ arcLen e := by
    intro e hinc hne
    have hle := vdist_src_dst_le e
    rcases hinc with hs | hd
    · rw [hs] at hle
      exact le_trans (hvdist (dst e) (by rw [← hs]; exact Ne.symm hne)) hle
    · rw [hd, vdist_comm] at hle
      exact le_trans (hvdist (src e) (by rw [← hd]; exact hne)) hle
  have hball_pt : ∀ e t ht0 ht1, E.pt e t ht0 ht1 ∈ Metric.ball (E.vert v) r →
      (src e = v ∨ dst e = v) ∧
      dist (E.pt e t ht0 ht1) (E.vert v) = toBase (petalIdx e) t ∧
      (src e = v ∧ dst e ≠ v → t < r ∧ 3 * r < arcLen e - t) ∧
      (dst e = v ∧ src e ≠ v → arcLen e - t < r ∧ 3 * r < t) := by
    intro e t ht0 ht1 hmem
    rw [Metric.mem_ball] at hmem
    change distToVert (E.pt e t ht0 ht1) v < r at hmem
    by_cases hs : src e = v <;> by_cases hd : dst e = v
    · refine ⟨Or.inl hs, ?_, fun h => absurd hd h.2, fun h => absurd hs h.2⟩
      change distToVert (E.pt e t ht0 ht1) v = toBase (petalIdx e) t
      simp [distToVert, hs, hd, vdist_self, toBase, arcLen]
    · have hvd : 4 * r ≤ vdist (dst e) v := by rw [vdist_comm]; exact hvdist (dst e) hd
      have hL : 4 * r ≤ arcLen e := harc_nonloop e (Or.inl hs) (by rw [hs]; exact Ne.symm hd)
      simp only [distToVert, hs, vdist_self, add_zero] at hmem
      have hd_eq : distToVert (E.pt e t ht0 ht1) v = t := by
        simp only [distToVert, hs, vdist_self, add_zero]
        rcases min_cases t ((arcLen e - t) + vdist (dst e) v) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso; linarith
      have ht_lt : t < r := by
        rcases min_cases t ((arcLen e - t) + vdist (dst e) v) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · exfalso; linarith
      refine ⟨Or.inl hs, ?_, fun _ => ⟨ht_lt, by linarith⟩, fun h => absurd h.1 hd⟩
      change distToVert (E.pt e t ht0 ht1) v = toBase (petalIdx e) t
      rw [hd_eq]; unfold toBase
      have hle_t : t ≤ circ (petalIdx e) - t := by linarith
      exact (min_eq_left hle_t).symm
    · have hvs : 4 * r ≤ vdist (src e) v := by rw [vdist_comm]; exact hvdist (src e) hs
      have hL : 4 * r ≤ arcLen e := harc_nonloop e (Or.inr hd) (by rw [hd]; exact hs)
      simp only [distToVert, hd, vdist_self, add_zero] at hmem
      have hd_eq : distToVert (E.pt e t ht0 ht1) v = arcLen e - t := by
        simp only [distToVert, hd, vdist_self, add_zero]
        rcases min_cases (t + vdist (src e) v) (arcLen e - t) with ⟨h, _⟩ | ⟨h, _⟩
        · exfalso; linarith
        · exact h
      have hlt_sub : arcLen e - t < r := by
        rcases min_cases (t + vdist (src e) v) (arcLen e - t) with ⟨h, _⟩ | ⟨h, _⟩
        · exfalso; linarith
        · linarith
      refine ⟨Or.inr hd, ?_, fun h => absurd h.1 hs, fun _ => ⟨hlt_sub, by linarith⟩⟩
      change distToVert (E.pt e t ht0 ht1) v = toBase (petalIdx e) t
      rw [hd_eq]; unfold toBase
      have hle_t : circ (petalIdx e) - t ≤ t := by linarith
      exact (min_eq_right hle_t).symm
    · exfalso
      have hvs : 4 * r ≤ vdist (src e) v := by rw [vdist_comm]; exact hvdist (src e) hs
      have hvd : 4 * r ≤ vdist (dst e) v := by rw [vdist_comm]; exact hvdist (dst e) hd
      simp only [distToVert] at hmem
      rcases min_cases (t + vdist (src e) v) ((arcLen e - t) + vdist (dst e) v) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        linarith
  have hball_vert : ∀ w : ℤ, E.vert w ∈ Metric.ball (E.vert v) r → w = v := by
    intro w hw
    rw [Metric.mem_ball] at hw
    by_contra hne
    have := hvdist w hne
    rw [vdist_comm] at this
    change vdist w v < r at hw
    linarith
  have hdist_vert : ∀ a ∈ Metric.ball (E.vert v) r, dist (pi a) M.base = dist a (E.vert v) := by
    intro a ha
    cases a with
    | vert w =>
      have hw := hball_vert w ha
      subst hw; simp [pi]
    | pt e t ht0 ht1 =>
      exact ((hball_pt e t ht0 ht1 ha).2.1).symm
  have himg : pi '' Metric.ball (E.vert v) r = Metric.ball M.base r := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Metric.mem_ball, hdist_vert a ha]
      exact Metric.mem_ball.mp ha
    · intro hy
      rw [Metric.mem_ball] at hy
      cases y with
      | base => exact ⟨E.vert v, Metric.mem_ball_self hr, rfl⟩
      | petal n t ht0 ht1 =>
        change toBase n t < r at hy
        rcases min_cases t (circ n - t) with ⟨h, _⟩ | ⟨h, _⟩
        · have ht_lt : t < r := by dsimp only [toBase] at hy; linarith
          let e := outArc v n
          have hlen : arcLen e = circ n := by simp [arcLen, e, petalIdx_outArc]
          refine ⟨E.pt e t ht0 (hlen.symm ▸ ht1), ?_, ?_⟩
          · rw [Metric.mem_ball, dist_E_pt_vert]
            simp only [distToVert, e, src_outArc, vdist_self, add_zero]
            exact lt_of_le_of_lt (min_le_left _ _) ht_lt
          · simp [pi, e, petalIdx_outArc]
        · have hlt : circ n - t < r := by dsimp only [toBase] at hy; linarith
          let e := inArc v n
          have hlen : arcLen e = circ n := by simp [arcLen, e, petalIdx_inArc]
          refine ⟨E.pt e t ht0 (hlen.symm ▸ ht1), ?_, ?_⟩
          · rw [Metric.mem_ball, dist_E_pt_vert]
            simp only [distToVert, e, dst_inArc, vdist_self, add_zero]
            exact lt_of_le_of_lt (min_le_right _ _) (by rw [hlen]; exact hlt)
          · simp [pi, e, petalIdx_inArc]
  refine ⟨Metric.ball (E.vert v) r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_, ?_⟩
  · rw [himg]; exact Metric.isOpen_ball
  · intro a ha b hb
    cases a with
    | vert w =>
      have hw := hball_vert w ha
      rw [hw, dist_comm (pi (E.vert v)), dist_comm (E.vert v)]
      exact hdist_vert b hb
    | pt e₁ t₁ ht₁0 ht₁1 =>
      cases b with
      | vert w =>
        have hw := hball_vert w hb
        rw [hw]
        exact hdist_vert _ ha
      | pt e₂ t₂ ht₂0 ht₂1 =>
        obtain ⟨hinc₁, hdv₁, hs₁, hd₁⟩ := hball_pt e₁ t₁ ht₁0 ht₁1 ha
        obtain ⟨hinc₂, hdv₂, hs₂, hd₂⟩ := hball_pt e₂ t₂ ht₂0 ht₂1 hb
        have hlt₁ : dist (E.pt e₁ t₁ ht₁0 ht₁1) (E.vert v) < r := Metric.mem_ball.mp ha
        have hlt₂ : dist (E.pt e₂ t₂ ht₂0 ht₂1) (E.vert v) < r := Metric.mem_ball.mp hb
        have hroute_eq : ¬ (e₁ = e₂ ∧ src e₁ = v ∧ dst e₁ = v) →
            routeDist e₁ t₁ e₂ t₂ =
              toBase (petalIdx e₁) t₁ + toBase (petalIdx e₂) t₂ := by
          intro _
          apply le_antisymm
          · have h1 : distToVert (E.pt e₁ t₁ ht₁0 ht₁1) v = toBase (petalIdx e₁) t₁ := hdv₁
            have h2 : distToVert (E.pt e₂ t₂ ht₂0 ht₂1) v = toBase (petalIdx e₂) t₂ := hdv₂
            rw [← h1, ← h2]
            simp only [distToVert, routeDist]
            rcases min_cases (t₁ + vdist (src e₁) v) ((arcLen e₁ - t₁) + vdist (dst e₁) v) with
              ⟨hm₁, _⟩ | ⟨hm₁, _⟩ <;>
            rcases min_cases (t₂ + vdist (src e₂) v) ((arcLen e₂ - t₂) + vdist (dst e₂) v) with
              ⟨hm₂, _⟩ | ⟨hm₂, _⟩
            · rw [hm₁, hm₂]
              refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
              have := vdist_triangle (src e₁) v (src e₂)
              rw [vdist_comm v (src e₂)] at this; linarith
            · rw [hm₁, hm₂]
              refine le_trans (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
              have := vdist_triangle (src e₁) v (dst e₂)
              rw [vdist_comm v (dst e₂)] at this; linarith
            · rw [hm₁, hm₂]
              refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
              have := vdist_triangle (dst e₁) v (src e₂)
              rw [vdist_comm v (src e₂)] at this; linarith
            · rw [hm₁, hm₂]
              refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
              have := vdist_triangle (dst e₁) v (dst e₂)
              rw [vdist_comm v (dst e₂)] at this; linarith
          · have hsum_lt : toBase (petalIdx e₁) t₁ + toBase (petalIdx e₂) t₂ < 2 * r := by
              linarith
            have hterm : ∀ (c₁ : ℝ) (u₁ : ℤ) (c₂ : ℝ) (u₂ : ℤ),
                (u₁ = v → toBase (petalIdx e₁) t₁ ≤ c₁) →
                (u₁ ≠ v → 3 * r < c₁) →
                (u₂ = v → toBase (petalIdx e₂) t₂ ≤ c₂) →
                (u₂ ≠ v → 3 * r < c₂) →
                0 ≤ c₁ → 0 ≤ c₂ →
                toBase (petalIdx e₁) t₁ + toBase (petalIdx e₂) t₂ ≤ c₁ + vdist u₁ u₂ + c₂ := by
              intro c₁ u₁ c₂ u₂ hu1e hu1n hu2e hu2n hc1 hc2
              by_cases h1 : u₁ = v
              · by_cases h2 : u₂ = v
                · linarith [hu1e h1, hu2e h2, vdist_nonneg u₁ u₂]
                · have := hvdist u₂ h2; rw [h1]; linarith
              · linarith [hu1n h1, vdist_nonneg u₁ u₂]
            have hs1_ne : src e₁ ≠ v → 3 * r < t₁ := by
              intro hne
              have hde : dst e₁ = v := hinc₁.resolve_left hne
              exact (hd₁ ⟨hde, hne⟩).2
            have hd1_ne : dst e₁ ≠ v → 3 * r < arcLen e₁ - t₁ := by
              intro hne
              have hse : src e₁ = v := hinc₁.resolve_right hne
              exact (hs₁ ⟨hse, hne⟩).2
            have hs2_ne : src e₂ ≠ v → 3 * r < t₂ := by
              intro hne
              have hde : dst e₂ = v := hinc₂.resolve_left hne
              exact (hd₂ ⟨hde, hne⟩).2
            have hd2_ne : dst e₂ ≠ v → 3 * r < arcLen e₂ - t₂ := by
              intro hne
              have hse : src e₂ = v := hinc₂.resolve_right hne
              exact (hs₂ ⟨hse, hne⟩).2
            unfold routeDist
            refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
            · exact hterm t₁ (src e₁) t₂ (src e₂)
                (fun _ => min_le_left _ _) hs1_ne (fun _ => min_le_left _ _) hs2_ne
                (le_of_lt ht₁0) (le_of_lt ht₂0)
            · exact hterm t₁ (src e₁) (arcLen e₂ - t₂) (dst e₂)
                (fun _ => min_le_left _ _) hs1_ne (fun _ => min_le_right _ _) hd2_ne
                (le_of_lt ht₁0) (le_of_lt (sub_pos.mpr ht₂1))
            · exact hterm (arcLen e₁ - t₁) (dst e₁) t₂ (src e₂)
                (fun _ => min_le_right _ _) hd1_ne (fun _ => min_le_left _ _) hs2_ne
                (le_of_lt (sub_pos.mpr ht₁1)) (le_of_lt ht₂0)
            · exact hterm (arcLen e₁ - t₁) (dst e₁) (arcLen e₂ - t₂) (dst e₂)
                (fun _ => min_le_right _ _) hd1_ne (fun _ => min_le_right _ _) hd2_ne
                (le_of_lt (sub_pos.mpr ht₁1)) (le_of_lt (sub_pos.mpr ht₂1))
        by_cases he : e₁ = e₂
        · subst he
          dsimp only [pi]
          rw [dist_M_petal_same, dist_E_pt_same]
          by_cases hloop : src e₁ = v ∧ dst e₁ = v
          · rcases hloop with ⟨hs_eq, hd_eq⟩
            unfold circleDist routeDist
            simp only [hs_eq, hd_eq, vdist_self, add_zero]
            have h1 : |t₁ - t₂| ≤ t₁ + t₂ := abs_le.mpr ⟨by linarith, by linarith⟩
            have h2 : |t₁ - t₂| ≤ (arcLen e₁ - t₁) + (arcLen e₁ - t₂) :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            have h3 : min (t₁ + (arcLen e₁ - t₂)) ((arcLen e₁ - t₁) + t₂) =
                arcLen e₁ - |t₁ - t₂| := by
              rcases le_total t₁ t₂ with hle | hle
              · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
                rw [min_eq_left (by linarith)]; ring
              · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                rw [min_eq_right (by linarith)]; ring
            change min |t₁ - t₂| (arcLen e₁ - |t₁ - t₂|) = _
            rw [← h3]
            apply le_antisymm
            · refine le_min (min_le_left _ _) ?_
              refine le_min (le_min (le_trans (min_le_left _ _) h1)
                (le_trans (min_le_right _ _) (min_le_left _ _)))
                (le_min (le_trans (min_le_right _ _) (min_le_right _ _))
                (le_trans (min_le_left _ _) h2))
            · refine le_min (min_le_left _ _) ?_
              refine le_min
                (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
                (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          · have hreq := hroute_eq (fun h => hloop ⟨h.2.1, h.2.2⟩)
            rw [hreq]
            have hsd : src e₁ ≠ dst e₁ := by
              intro heq_sd
              rcases hinc₁ with hs | hd
              · exact hloop ⟨hs, heq_sd.symm.trans hs⟩
              · exact hloop ⟨heq_sd.trans hd, hd⟩
            have hL : 4 * r ≤ arcLen e₁ := harc_nonloop e₁ hinc₁ hsd
            rcases hinc₁ with hs | hd
            · have hd_ne : dst e₁ ≠ v := by rw [← hs]; exact Ne.symm hsd
              obtain ⟨h1a, _⟩ := hs₁ ⟨hs, hd_ne⟩
              obtain ⟨h2a, _⟩ := hs₂ ⟨hs, hd_ne⟩
              have htb1 : toBase (petalIdx e₁) t₁ = t₁ :=
                min_eq_left (by change t₁ ≤ arcLen e₁ - t₁; linarith)
              have htb2 : toBase (petalIdx e₁) t₂ = t₂ :=
                min_eq_left (by change t₂ ≤ arcLen e₁ - t₂; linarith)
              rw [htb1, htb2]
              have habs : |t₁ - t₂| ≤ t₁ + t₂ := abs_le.mpr ⟨by linarith, by linarith⟩
              have habs2 : |t₁ - t₂| ≤ arcLen e₁ - |t₁ - t₂| := by
                have : |t₁ - t₂| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
                linarith
              unfold circleDist
              change min |t₁ - t₂| (arcLen e₁ - |t₁ - t₂|) = _
              rw [min_eq_left habs2, min_eq_left habs]
            · have hs_ne : src e₁ ≠ v := by rw [← hd]; exact hsd
              obtain ⟨h1a, _⟩ := hd₁ ⟨hd, hs_ne⟩
              obtain ⟨h2a, _⟩ := hd₂ ⟨hd, hs_ne⟩
              have htb1 : toBase (petalIdx e₁) t₁ = arcLen e₁ - t₁ :=
                min_eq_right (by change arcLen e₁ - t₁ ≤ t₁; linarith)
              have htb2 : toBase (petalIdx e₁) t₂ = arcLen e₁ - t₂ :=
                min_eq_right (by change arcLen e₁ - t₂ ≤ t₂; linarith)
              rw [htb1, htb2]
              have habs : |t₁ - t₂| ≤ (arcLen e₁ - t₁) + (arcLen e₁ - t₂) :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              have habs2 : |t₁ - t₂| ≤ arcLen e₁ - |t₁ - t₂| := by
                have : |t₁ - t₂| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
                linarith
              unfold circleDist
              change min |t₁ - t₂| (arcLen e₁ - |t₁ - t₂|) = _
              rw [min_eq_left habs2, min_eq_left habs]
        · -- e₁ ≠ e₂
          have hreq : routeDist e₁ t₁ e₂ t₂ = toBase (petalIdx e₁) t₁ + toBase (petalIdx e₂) t₂ :=
            hroute_eq (fun h => he h.1)
          change distM (M.petal (petalIdx e₁) t₁ ht₁0 ht₁1) (M.petal (petalIdx e₂) t₂ ht₂0 ht₂1) =
            distE (E.pt e₁ t₁ ht₁0 ht₁1) (E.pt e₂ t₂ ht₂0 ht₂1)
          simp only [distE, he, ite_false, hreq, distM]
          by_cases hn : petalIdx e₁ = petalIdx e₂
          · simp only [hn, ite_true]
            have hL_eq : arcLen e₁ = arcLen e₂ := by simp [arcLen, hn]
            have hne1 : src e₁ ≠ dst e₁ := by
              intro hsd
              have hs1v : src e₁ = v := hinc₁.elim id (fun h => hsd.trans h)
              have hd1v : dst e₁ = v := hsd.symm.trans hs1v
              rcases hinc₂ with hs2v | hd2v
              · have h1 := eq_outArc_of_src hs1v
                have h2 := eq_outArc_of_src hs2v
                rw [hn] at h1
                exact he (h1.trans h2.symm)
              · have h1 := eq_inArc_of_dst hd1v
                have h2 := eq_inArc_of_dst hd2v
                rw [hn] at h1
                exact he (h1.trans h2.symm)
            have hne2 : src e₂ ≠ dst e₂ := by
              intro hsd
              have hs2v : src e₂ = v := hinc₂.elim id (fun h => hsd.trans h)
              have hd2v : dst e₂ = v := hsd.symm.trans hs2v
              rcases hinc₁ with hs1v | hd1v
              · have h1 := eq_outArc_of_src hs1v
                have h2 := eq_outArc_of_src hs2v
                rw [hn] at h1
                exact he (h1.trans h2.symm)
              · have h1 := eq_inArc_of_dst hd1v
                have h2 := eq_inArc_of_dst hd2v
                rw [hn] at h1
                exact he (h1.trans h2.symm)
            have hL : 4 * r ≤ arcLen e₁ := harc_nonloop e₁ hinc₁ hne1
            rcases hinc₁ with hs1v | hd1v <;> rcases hinc₂ with hs2v | hd2v
            · exfalso
              have h1 := eq_outArc_of_src hs1v
              have h2 := eq_outArc_of_src hs2v
              rw [hn] at h1
              exact he (h1.trans h2.symm)
            · have hd1_ne : dst e₁ ≠ v := by rw [← hs1v]; exact Ne.symm hne1
              have hs2_ne : src e₂ ≠ v := by rw [← hd2v]; exact hne2
              obtain ⟨h1a, _⟩ := hs₁ ⟨hs1v, hd1_ne⟩
              obtain ⟨h2a, _⟩ := hd₂ ⟨hd2v, hs2_ne⟩
              have htb1 : toBase (petalIdx e₂) t₁ = t₁ := by
                rw [← hn]; exact min_eq_left (by change t₁ ≤ arcLen e₁ - t₁; linarith)
              have htb2 : toBase (petalIdx e₂) t₂ = arcLen e₁ - t₂ := by
                rw [hL_eq]; exact min_eq_right (by change arcLen e₂ - t₂ ≤ t₂; linarith)
              rw [htb1, htb2]
              unfold circleDist
              have hlt12 : t₁ ≤ t₂ := by linarith
              have habs : |t₁ - t₂| = t₂ - t₁ := by
                rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hlt12)
              change min |t₁ - t₂| (arcLen e₂ - |t₁ - t₂|) = t₁ + (arcLen e₁ - t₂)
              rw [← hL_eq, habs, min_eq_right (by linarith)]; ring
            · have hs1_ne : src e₁ ≠ v := by rw [← hd1v]; exact hne1
              have hd2_ne : dst e₂ ≠ v := by rw [← hs2v]; exact Ne.symm hne2
              obtain ⟨h1a, _⟩ := hd₁ ⟨hd1v, hs1_ne⟩
              obtain ⟨h2a, _⟩ := hs₂ ⟨hs2v, hd2_ne⟩
              have htb1 : toBase (petalIdx e₂) t₁ = arcLen e₁ - t₁ := by
                rw [← hn]; exact min_eq_right (by change arcLen e₁ - t₁ ≤ t₁; linarith)
              have htb2 : toBase (petalIdx e₂) t₂ = t₂ :=
                min_eq_left (by change t₂ ≤ arcLen e₂ - t₂; linarith)
              rw [htb1, htb2]
              unfold circleDist
              have hlt21 : t₂ ≤ t₁ := by linarith
              have habs : |t₁ - t₂| = t₁ - t₂ := abs_of_nonneg (sub_nonneg.mpr hlt21)
              change min |t₁ - t₂| (arcLen e₂ - |t₁ - t₂|) = (arcLen e₁ - t₁) + t₂
              rw [← hL_eq, habs, min_eq_right (by linarith)]; ring
            · exfalso
              have h1 := eq_inArc_of_dst hd1v
              have h2 := eq_inArc_of_dst hd2v
              rw [hn] at h1
              exact he (h1.trans h2.symm)
          · simp [hn]

lemma isLocalIsometry_pi : OMA.S_mo_295900.IsLocalIsometry pi := by
  intro x
  cases x with
  | vert v => exact isLocalIsometry_at_vert v
  | pt e t ht0 ht1 => exact isLocalIsometry_at_pt e t ht0 ht1

/-! #### Failure to be a covering map at M.base -/

lemma not_isCoveringMap_pi : ¬ IsCoveringMap pi := by
  intro hcov
  rcases hcov M.base with ⟨hdisc, U, hbaseU, hUopen, _, H, hH⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen M.base hbaseU
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
  let n := m + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
  have hcirc_lt : circ n < r := by
    unfold circ
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm
    have h2 : (m : ℝ) * r < ((n : ℝ) + 1) * r := by
      have : (m : ℝ) < (n : ℝ) + 1 := by simp only [n]; push_cast; linarith
      exact mul_lt_mul_of_pos_right this hr
    linarith
  let e := Arc.bridge n hn false
  obtain ⟨γ, _⟩ := hasPathOfLen_E_arc_full e
  -- Build explicit continuous path along e from vert (2*n) to vert (2*n + 1) inside pi ⁻¹' U
  let L := arcLen e
  have hL : 0 < L := arcLen_pos e
  have hL_eq : L = circ n := rfl
  let f : unitInterval → E := fun s =>
    if hs0 : (s : ℝ) = 0 then E.vert (src e)
    else if hs1 : (s : ℝ) = 1 then E.vert (dst e)
    else E.pt e ((s : ℝ) * L)
      (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) hL)
      (by nlinarith [lt_of_le_of_ne s.2.2 hs1])
  have hf_lip : ∀ s₁ s₂ : unitInterval, dist (f s₁) (f s₂) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * L := by
    intro s₁ s₂
    by_cases h10 : (s₁ : ℝ) = 0 <;> by_cases h11 : (s₁ : ℝ) = 1 <;>
    by_cases h20 : (s₂ : ℝ) = 0 <;> by_cases h21 : (s₂ : ℝ) = 1
    all_goals try (exfalso; linarith)
    · simp only [f, dif_pos h10, dif_pos h20, dist_self]
      exact mul_nonneg (abs_nonneg _) (le_of_lt hL)
    · simp only [f, dif_pos h10, dif_neg h20, dif_pos h21]
      change vdist (src e) (dst e) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * L
      rw [h10, h21]; simpa using vdist_src_dst_le e
    · simp only [f, dif_pos h10, dif_neg h20, dif_neg h21]
      rw [dist_E_vert_pt]
      simp only [distToVert, vdist_self, add_zero]
      rw [h10, zero_sub, abs_neg, abs_of_nonneg s₂.2.1]
      exact min_le_left _ _
    · simp only [f, dif_neg h10, dif_pos h11, dif_pos h20]
      change vdist (dst e) (src e) ≤ |(s₁ : ℝ) - (s₂ : ℝ)| * L
      rw [h11, h20, vdist_comm]; simpa using vdist_src_dst_le e
    · simp only [f, dif_neg h10, dif_pos h11, dif_neg h20, dif_pos h21, dist_self]
      exact mul_nonneg (abs_nonneg _) (le_of_lt hL)
    · simp only [f, dif_neg h10, dif_pos h11, dif_neg h20, dif_neg h21]
      rw [dist_E_vert_pt]
      simp only [distToVert, vdist_self, add_zero]
      rw [h11, abs_of_nonneg (sub_nonneg.mpr s₂.2.2)]
      refine le_trans (min_le_right _ _) ?_
      change L - (s₂ : ℝ) * L ≤ (1 - (s₂ : ℝ)) * L; nlinarith
    · simp only [f, dif_neg h10, dif_neg h11, dif_pos h20]
      rw [dist_E_pt_vert]
      simp only [distToVert, vdist_self, add_zero]
      rw [h20, sub_zero, abs_of_nonneg s₁.2.1]
      exact min_le_left _ _
    · simp only [f, dif_neg h10, dif_neg h11, dif_neg h20, dif_pos h21]
      rw [dist_E_pt_vert]
      simp only [distToVert, vdist_self, add_zero]
      rw [h21, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr s₁.2.2)]
      refine le_trans (min_le_right _ _) ?_
      change L - (s₁ : ℝ) * L ≤ (1 - (s₁ : ℝ)) * L; nlinarith
    · simp only [f, dif_neg h10, dif_neg h11, dif_neg h20, dif_neg h21]
      rw [dist_E_pt_same]
      refine le_trans (min_le_left _ _) ?_
      rw [← sub_mul, abs_mul, abs_of_pos hL]
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro s ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun t ht => ?_⟩
    have hdist : |(t : ℝ) - (s : ℝ)| < ε / (L + 1) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using ht
    calc dist (f t) (f s) ≤ |(t : ℝ) - (s : ℝ)| * L := hf_lip t s
      _ ≤ |(t : ℝ) - (s : ℝ)| * (L + 1) := by nlinarith [abs_nonneg ((t : ℝ) - (s : ℝ))]
      _ < (ε / (L + 1)) * (L + 1) := mul_lt_mul_of_pos_right hdist (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hf_mem : ∀ s : unitInterval, f s ∈ pi ⁻¹' U := by
    intro s
    rw [Set.mem_preimage]
    apply hball
    rw [Metric.mem_ball]
    by_cases h0 : (s : ℝ) = 0
    · simp only [f, dif_pos h0, pi, dist_self]; exact hr
    · by_cases h1 : (s : ℝ) = 1
      · simp only [f, dif_neg h0, dif_pos h1, pi, dist_self]; exact hr
      · simp only [f, dif_neg h0, dif_neg h1, pi]
        change toBase n ((s : ℝ) * L) < r
        have := toBase_le_half (n := n) ((s : ℝ) * L)
        linarith
  let g : unitInterval → pi ⁻¹' {M.base} := fun s => (H ⟨f s, hf_mem s⟩).2
  have hg_cont : Continuous g :=
    continuous_snd.comp (H.continuous.comp (hf_cont.subtype_mk hf_mem))
  have hg_const : g 0 = g 1 := by
    have hpre : IsPreconnected (Set.range g) := by
      rw [← Set.image_univ]
      exact (isPreconnected_univ (α := unitInterval)).image g hg_cont.continuousOn
    have hsub : (Set.range g).Subsingleton := by
      intro a ha b hb
      by_contra hne
      have hopen : IsOpen ({a} : Set (pi ⁻¹' {M.base})) := isOpen_discrete {a}
      have hopen' : IsOpen ({a}ᶜ : Set (pi ⁻¹' {M.base})) := isOpen_discrete _
      have hcov_r : Set.range g ⊆ {a} ∪ {a}ᶜ := by intro x _; simp
      have hne1 : (Set.range g ∩ {a}).Nonempty := ⟨a, ha, rfl⟩
      have hne2 : (Set.range g ∩ {a}ᶜ).Nonempty := ⟨b, hb, Ne.symm hne⟩
      obtain ⟨c, _, hc1, hc2⟩ := hpre {a} {a}ᶜ hopen hopen' hcov_r hne1 hne2
      exact hc2 hc1
    exact hsub ⟨0, rfl⟩ ⟨1, rfl⟩
  have hfst : (H ⟨f 0, hf_mem 0⟩).1 = (H ⟨f 1, hf_mem 1⟩).1 := by
    apply Subtype.ext
    rw [hH, hH]
    simp [f, pi]
  have hHeq : H ⟨f 0, hf_mem 0⟩ = H ⟨f 1, hf_mem 1⟩ := Prod.ext hfst hg_const
  have hfeq : f 0 = f 1 := congrArg Subtype.val (H.injective hHeq)
  simp only [f, Set.Icc.coe_zero, dite_true, Set.Icc.coe_one, one_ne_zero, dite_false,
    src, dst, e] at hfeq
  have hzeq : (2 * (n : ℤ)) = 2 * (n : ℤ) + 1 := E.vert.inj hfeq
  omega

end MO295900

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295900.main) := by
  intro h
  exact MO295900.not_isCoveringMap_pi
    (h MO295900.E MO295900.M MO295900.pi
      MO295900.isLengthSpace_E MO295900.isLengthSpace_M
      MO295900.surjective_pi MO295900.isLocalIsometry_pi)
