import OMAStatements.S_mo_368187
import Mathlib

/-!
# Complex Katětov-Tong theorem (proof of MathOverflow #368187)

Source: https://mathoverflow.net/questions/368187
Credit: @Andyi955

We prove that for every normal topological space `X` and every bounded function `f : X → ℂ`,
there exists a continuous function `g : X → ℂ` with
`⨆ x, ‖f x - g x‖ = (1 / 2) * ⨆ x, OMA.S_mo_368187.oscillation f x`.

The key observation is that the set-valued map
`Φ x = {z ∈ ℂ | ‖z‖ ≤ M ∧ ∀ w ∈ limitPoints f x, ‖w - z‖ ≤ r}`
(where `‖f x‖ ≤ M` and `r = (1 / 2) * ⨆ x, OMA.S_mo_368187.oscillation f x`) is lower
semicontinuous with nonempty closed convex values contained in the fixed compact disk
`closedBall 0 M ⊆ ℂ`. Because `closedBall 0 M` is compact, Michael's selection argument only
requires finite open covers of `X`, for which normality (via finite shrinking and Urysohn's lemma)
suffices without paracompactness.
-/

open OMA.S_mo_368187 Filter Topology Metric

namespace OMA.S_mo_368187_Proof

private lemma isClosed_mem_of_clusterPt {Y : Type*} [TopologicalSpace Y] {F : Filter Y}
    {s : Set Y} {z : Y} (hs : IsClosed s) (hz : ClusterPt z F) (hmem : s ∈ F) : z ∈ s := by
  rw [← hs.closure_eq, mem_closure_iff_clusterPt]
  exact hz.mono (Filter.le_principal_iff.mpr hmem)

private lemma mem_limitPoints_self {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) :
    f x ∈ limitPoints f x := by
  show ClusterPt (f x) (Filter.map f (nhds x))
  rw [ClusterPt]
  refine Filter.neBot_of_le (f := pure (f x)) ?_
  rw [le_inf_iff]
  refine ⟨pure_le_nhds (f x), ?_⟩
  rw [← Filter.map_pure]
  exact Filter.map_mono (pure_le_nhds x)

private lemma limitPoints_subset_closedBall {X : Type*} [TopologicalSpace X] {f : X → ℂ} {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (x : X) :
    limitPoints f x ⊆ closedBall (0 : ℂ) M := by
  intro z hz
  have hmem : closedBall (0 : ℂ) M ∈ Filter.map f (nhds x) := by
    rw [Filter.mem_map]
    refine Filter.univ_mem' fun y => ?_
    simpa [mem_closedBall_zero_iff] using hM y
  exact isClosed_mem_of_clusterPt isClosed_closedBall hz hmem

private lemma exists_open_nhds_limitPoints_subset {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : X) (z₀ : ℂ) {ρ : ℝ}
    (hsub : limitPoints f x ⊆ ball z₀ ρ) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, limitPoints f y ⊆ closedBall z₀ ρ := by
  let K : Set ℂ := closedBall (0 : ℂ) M \ ball z₀ ρ
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) M).diff isOpen_ball
  have hcov : ∀ w ∈ K,
      ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Disjoint V (f '' U) := by
    intro w hw
    have hnot : ¬ ClusterPt w (Filter.map f (nhds x)) := fun h => hw.2 (hsub h)
    rw [ClusterPt, Filter.not_neBot, Filter.inf_eq_bot_iff] at hnot
    obtain ⟨V₀, hV₀, W₀, hW₀, hdisj⟩ := hnot
    obtain ⟨V, hVV₀, hVopen, hwV⟩ := _root_.mem_nhds_iff.mp hV₀
    rw [Filter.mem_map] at hW₀
    obtain ⟨U, hUW₀, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hW₀
    refine ⟨V, hVopen, hwV, U, hUopen, hxU, ?_⟩
    rw [Set.disjoint_left]
    intro z hzV ⟨y, hyU, hfy⟩
    subst hfy
    have : f y ∈ V₀ ∩ W₀ := ⟨hVV₀ hzV, hUW₀ hyU⟩
    rw [hdisj] at this
    exact this
  choose V hVopen hwV U hUopen hxU hdisj using hcov
  have hKsub : K ⊆ ⋃ w : K, V w.1 w.2 := fun w hw =>
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwV w hw⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun w : K => V w.1 w.2) (fun w => hVopen w.1 w.2) hKsub
  refine ⟨⋂ w ∈ s, U w.1 w.2, isOpen_biInter_finset fun w _ => hUopen w.1 w.2,
    Set.mem_iInter₂.mpr fun w _ => hxU w.1 w.2, ?_⟩
  intro y hyU w hw
  have hfU : ∀ y' ∈ ⋂ w ∈ s, U w.1 w.2, f y' ∈ closedBall z₀ ρ := by
    intro y' hy'
    by_contra hnot
    have hnotball : f y' ∉ ball z₀ ρ := fun hb => hnot (ball_subset_closedBall hb)
    have hmemK : f y' ∈ K :=
      ⟨by simpa [mem_closedBall_zero_iff] using hM y', hnotball⟩
    obtain ⟨w₀, hw₀s, hfyV⟩ := Set.mem_iUnion₂.mp (hs hmemK)
    have hy'w₀ : y' ∈ U w₀.1 w₀.2 := Set.mem_iInter₂.mp hy' w₀ hw₀s
    exact Set.disjoint_left.mp (hdisj w₀.1 w₀.2) hfyV ⟨y', hy'w₀, rfl⟩
  have hmem : closedBall z₀ ρ ∈ Filter.map f (nhds y) := by
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      ((isOpen_biInter_finset fun w _ => hUopen w.1 w.2).mem_nhds hyU) fun y' hy' => hfU y' hy'
  exact isClosed_mem_of_clusterPt isClosed_closedBall hw hmem

private lemma norm_sub_radial_proj_le {M : ℝ} (hM0 : 0 ≤ M) {z w : ℂ} (hw : ‖w‖ ≤ M)
    (hz : M < ‖z‖) :
    ‖w - ((M / ‖z‖ : ℝ) : ℂ) * z‖ ≤ ‖w - z‖ := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM0 hz
  set c : ℝ := M / ‖z‖
  have hc0 : 0 ≤ c := div_nonneg hM0 hzpos.le
  have hc1 : c < 1 := (div_lt_one hzpos).mpr hz
  have hsq : ‖w - (c : ℂ) * z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hexp :
        Complex.normSq (w - z) - Complex.normSq (w - (c : ℂ) * z) =
          (1 - c) * ((1 + c) * Complex.normSq z - 2 * (w * starRingEnd ℂ z).re) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have hre : (w * starRingEnd ℂ z).re ≤ ‖w‖ * ‖z‖ := by
      calc (w * starRingEnd ℂ z).re ≤ ‖w * starRingEnd ℂ z‖ := Complex.re_le_norm _
        _ = ‖w‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
    have hcz : c * Complex.normSq z = M * ‖z‖ := by
      rw [Complex.normSq_eq_norm_sq]
      dsimp only [c]
      field_simp [hzpos.ne']
    have hinner : 0 ≤ (1 + c) * Complex.normSq z - 2 * (w * starRingEnd ℂ z).re := by
      have h1 : (w * starRingEnd ℂ z).re ≤ c * Complex.normSq z := by
        rw [hcz]
        exact hre.trans (mul_le_mul_of_nonneg_right hw hzpos.le)
      have h2 : (1 - c) * Complex.normSq z ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr hc1.le) (Complex.normSq_nonneg z)
      linarith
    have hdiff : 0 ≤ Complex.normSq (w - z) - Complex.normSq (w - (c : ℂ) * z) := by
      rw [hexp]
      exact mul_nonneg (sub_nonneg.mpr hc1.le) hinner
    linarith
  nlinarith [norm_nonneg (w - (c : ℂ) * z), norm_nonneg (w - z)]

private lemma exists_chebyshev_center {X : Type*} [TopologicalSpace X] {f : X → ℂ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (x : X) :
    ∃ z ∈ closedBall (0 : ℂ) M,
      limitPoints f x ⊆ closedBall z ((1 / 2 : ℝ) * S_mo_368187.oscillation f x) := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ closedBall z r}
  have hS_nonempty : S.Nonempty := ⟨M, hM0, 0, limitPoints_subset_closedBall hM x⟩
  have hR_eq : (1 / 2 : ℝ) * S_mo_368187.oscillation f x = sInf S := by
    unfold S_mo_368187.oscillation
    ring
  rw [hR_eq]
  have hseq : ∀ n : ℕ, ∃ z ∈ closedBall (0 : ℂ) M,
      limitPoints f x ⊆ closedBall z (sInf S + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨hr0, z, hz⟩, hrl⟩ :=
      exists_lt_of_csInf_lt hS_nonempty (lt_add_of_pos_right (sInf S) hpos)
    by_cases hzm : ‖z‖ ≤ M
    · refine ⟨z, by simpa [mem_closedBall_zero_iff] using hzm, ?_⟩
      exact hz.trans (closedBall_subset_closedBall hrl.le)
    · push Not at hzm
      let p : ℂ := ((M / ‖z‖ : ℝ) : ℂ) * z
      have hpM : ‖p‖ ≤ M := by
        have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM0 hzm
        simp only [p, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM0 hzpos.le)]
        rw [div_mul_cancel₀ _ hzpos.ne']
      refine ⟨p, by simpa [mem_closedBall_zero_iff] using hpM, ?_⟩
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      have hwM : ‖w‖ ≤ M := by
        simpa [mem_closedBall_zero_iff] using limitPoints_subset_closedBall hM x hw
      have hwz : ‖w - z‖ ≤ r := by
        simpa [mem_closedBall, dist_eq_norm] using hz hw
      exact (norm_sub_radial_proj_le hM0 hwM hzm).trans (hwz.trans hrl.le)
  choose z hzM hzsub using hseq
  obtain ⟨zstar, hzstarM, φ, hφmono, hφtendsto⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hzM
  refine ⟨zstar, hzstarM, ?_⟩
  intro w hw
  rw [mem_closedBall, dist_eq_norm]
  have hdist : Filter.Tendsto (fun k => ‖w - z (φ k)‖) atTop (nhds ‖w - zstar‖) :=
    ((continuous_const.sub continuous_id).norm.tendsto zstar).comp hφtendsto
  have hbound : Filter.Tendsto (fun k => sInf S + 1 / ((φ k : ℝ) + 1)) atTop (nhds (sInf S)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφmono.tendsto_atTop
    simpa using tendsto_const_nhds.add h1
  exact le_of_tendsto_of_tendsto hdist hbound (Filter.Eventually.of_forall fun k => by
    simpa [mem_closedBall, dist_eq_norm] using hzsub (φ k) hw)

private lemma oscillation_nonneg {X : Type*} [TopologicalSpace X] (f : X → ℂ) (x : X) :
    0 ≤ S_mo_368187.oscillation f x := by
  unfold S_mo_368187.oscillation
  have h : 0 ≤ sInf {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ closedBall z r} :=
    Real.sInf_nonneg fun r hr => hr.1
  linarith

private lemma oscillation_le {X : Type*} [TopologicalSpace X] {f : X → ℂ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (x : X) :
    S_mo_368187.oscillation f x ≤ 2 * M := by
  unfold S_mo_368187.oscillation
  have hS_bdd : BddBelow {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ closedBall z r} :=
    ⟨0, fun r hr => hr.1⟩
  have hmem : M ∈ {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ closedBall z r} :=
    ⟨hM0, 0, limitPoints_subset_closedBall hM x⟩
  have hle : sInf {r : ℝ | 0 ≤ r ∧ ∃ z : ℂ, limitPoints f x ⊆ closedBall z r} ≤ M :=
    csInf_le hS_bdd hmem
  linarith

private lemma norm_convex_comb_sq (a b : ℂ) (t : ℝ) :
    ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma isOpen_preimage_phi {X : Type*} [TopologicalSpace X] {f : X → ℂ} {M r : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (hr0 : 0 ≤ r)
    (hnonempty : ∀ x, ({z : ℂ | ‖z‖ ≤ M ∧ ∀ w ∈ limitPoints f x, ‖w - z‖ ≤ r}).Nonempty)
    {W : Set ℂ} (hW : IsOpen W) :
    IsOpen {x : X | ({z : ℂ | ‖z‖ ≤ M ∧ ∀ w ∈ limitPoints f x, ‖w - z‖ ≤ r} ∩ W).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ ⟨z₀, ⟨hz₀M, hz₀r⟩, hz₀W⟩
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hW z₀ hz₀W
  let δ : ℝ := min (ε / 2) (ε ^ 2 / (4 * r + 4))
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε ^ 2 / (4 * r + 4) := min_le_right _ _
  have h2rδ : 2 * r * δ + δ ^ 2 < ε ^ 2 := by
    have h4r : 0 < 4 * r + 4 := by linarith
    have ha : 2 * r * δ ≤ 2 * r * (ε ^ 2 / (4 * r + 4)) :=
      mul_le_mul_of_nonneg_left hδ2 (by linarith)
    have hb : 2 * r * (ε ^ 2 / (4 * r + 4)) ≤ ε ^ 2 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ h4r (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hc : δ ^ 2 ≤ ε ^ 2 / 4 := by
      have : δ ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq' (by linarith) hδ1
      linarith
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hεpos
    linarith
  have hsub : limitPoints f x₀ ⊆ ball z₀ (r + δ) := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    linarith [hz₀r w hw]
  obtain ⟨U, hUopen, hx₀U, hUsub⟩ := exists_open_nhds_limitPoints_subset hM x₀ z₀ hsub
  refine Filter.mem_of_superset (hUopen.mem_nhds hx₀U) ?_
  intro y hyU
  obtain ⟨z_y, hzyM, hzyr⟩ := hnonempty y
  by_cases hd : ‖z_y - z₀‖ < ε
  · refine ⟨z_y, ⟨hzyM, hzyr⟩, hεsub ?_⟩
    simpa [mem_ball, dist_eq_norm] using hd
  · push Not at hd
    set d : ℝ := ‖z_y - z₀‖
    have hdpos : 0 < d := lt_of_lt_of_le hεpos hd
    have hnum_pos : 0 < 2 * r * δ + δ ^ 2 := by positivity
    have hnum_lt : 2 * r * δ + δ ^ 2 < d ^ 2 :=
      lt_of_lt_of_le h2rδ (sq_le_sq' (by linarith) hd)
    set t : ℝ := (2 * r * δ + δ ^ 2) / d ^ 2
    have ht0 : 0 < t := div_pos hnum_pos (sq_pos_of_pos hdpos)
    have ht1 : t < 1 := (div_lt_one (sq_pos_of_pos hdpos)).mpr hnum_lt
    let z' : ℂ := ((1 - t : ℝ) : ℂ) * z₀ + (t : ℂ) * z_y
    have hz'M : ‖z'‖ ≤ M := by
      calc ‖z'‖ ≤ ‖((1 - t : ℝ) : ℂ) * z₀‖ + ‖(t : ℂ) * z_y‖ := norm_add_le _ _
        _ = (1 - t) * ‖z₀‖ + t * ‖z_y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), Real.norm_of_nonneg ht0.le]
        _ ≤ (1 - t) * M + t * M := by nlinarith
        _ = M := by ring
    have hz'W : z' ∈ W := by
      apply hεsub
      rw [mem_ball, dist_eq_norm]
      have hdiff : z' - z₀ = (t : ℂ) * (z_y - z₀) := by
        dsimp only [z']
        push_cast
        ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      change t * d < ε
      have htd : t * d = (2 * r * δ + δ ^ 2) / d := by
        dsimp only [t]
        field_simp [hdpos.ne']
      rw [htd, div_lt_iff₀ hdpos]
      calc 2 * r * δ + δ ^ 2 < ε ^ 2 := h2rδ
        _ = ε * ε := sq ε
        _ ≤ ε * d := mul_le_mul_of_nonneg_left hd hεpos.le
    have hz'r : ∀ w ∈ limitPoints f y, ‖w - z'‖ ≤ r := by
      intro w hw
      have hw0 : ‖w - z₀‖ ≤ r + δ := by
        simpa [mem_closedBall, dist_eq_norm] using hUsub y hyU hw
      have hwy : ‖w - z_y‖ ≤ r := hzyr w hw
      have hdecomp : w - z' = ((1 - t : ℝ) : ℂ) * (w - z₀) + (t : ℂ) * (w - z_y) := by
        dsimp only [z']
        push_cast
        ring
      have hsq : ‖w - z'‖ ^ 2 ≤ r ^ 2 := by
        rw [hdecomp, norm_convex_comb_sq]
        have hsubeq : (w - z₀) - (w - z_y) = z_y - z₀ := by ring
        rw [hsubeq]
        have h1 : ‖w - z₀‖ ^ 2 ≤ (r + δ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (w - z₀)]) hw0
        have h2 : ‖w - z_y‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (w - z_y)]) hwy
        have htd2 : t * d ^ 2 = 2 * r * δ + δ ^ 2 := div_mul_cancel₀ _ (sq_pos_of_pos hdpos).ne'
        change (1 - t) * ‖w - z₀‖ ^ 2 + t * ‖w - z_y‖ ^ 2 - t * (1 - t) * d ^ 2 ≤ r ^ 2
        nlinarith [ht0, ht1, h1, h2, htd2]
      nlinarith [norm_nonneg (w - z'), hr0]
    exact ⟨z', ⟨hz'M, hz'r⟩, hz'W⟩

private lemma finite_shrinking_aux {X : Type*} [TopologicalSpace X] [NormalSpace X] :
    ∀ (n : ℕ) (W : Set X) (U : Fin n → Set X),
      IsOpen W → (∀ i, IsOpen (U i)) → W ∪ (⋃ i, U i) = Set.univ →
      ∃ V : Fin n → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, closure (V i) ⊆ U i) ∧
        W ∪ (⋃ i, V i) = Set.univ
  | 0, _, _, _, _, hcov =>
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simpa using hcov⟩
  | n + 1, W, U, hWopen, hUopen, hcov => by
    let tail : Set X := W ∪ ⋃ i : Fin n, U i.succ
    have htailOpen : IsOpen tail := hWopen.union (isOpen_iUnion fun i => hUopen i.succ)
    let A : Set X := tailᶜ
    have hAclosed : IsClosed A := htailOpen.isClosed_compl
    have hAsub : A ⊆ U 0 := by
      intro x hx
      have hmem : x ∈ W ∪ ⋃ i : Fin (n + 1), U i := by rw [hcov]; trivial
      rcases hmem with hxW | hxi
      · exact False.elim (hx (Or.inl hxW))
      · rw [Set.mem_iUnion] at hxi
        obtain ⟨i, hi⟩ := hxi
        refine Fin.cases ?_ ?_ i hi
        · exact fun h0 => h0
        · intro j hj
          exact False.elim (hx (Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)))
    obtain ⟨V₀, hV₀open, hAV₀, hclV₀⟩ := normal_exists_closure_subset hAclosed (hUopen 0) hAsub
    have hcov' : (W ∪ V₀) ∪ (⋃ i : Fin n, U i.succ) = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hx : x ∈ tail
      · rcases hx with hxW | hxU
        · exact Or.inl (Or.inl hxW)
        · exact Or.inr hxU
      · exact Or.inl (Or.inr (hAV₀ hx))
    obtain ⟨V', hV'open, hclV', hV'cov⟩ :=
      finite_shrinking_aux n (W ∪ V₀) (fun i => U i.succ) (hWopen.union hV₀open)
        (fun i => hUopen i.succ) hcov'
    refine ⟨Fin.cons V₀ V', ?_, ?_, ?_⟩
    · intro i
      exact Fin.cases hV₀open hV'open i
    · intro i
      exact Fin.cases hclV₀ hclV' i
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ (W ∪ V₀) ∪ (⋃ i : Fin n, V' i) := by rw [hV'cov]; trivial
      rcases hx with (hxW | hxV₀) | hxV'
      · exact Or.inl hxW
      · exact Or.inr ⟨0, hxV₀⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxV'
        exact Or.inr ⟨j.succ, hj⟩

private lemma exists_finite_partition_of_unity {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {ι : Type*} [Fintype ι] (U : ι → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hcov : (⋃ i, U i) = Set.univ) :
    ∃ ψ : ι → X → ℝ,
      (∀ i, Continuous (ψ i)) ∧
      (∀ i x, 0 ≤ ψ i x) ∧
      (∀ x, ∑ i, ψ i x = 1) ∧
      (∀ i x, 0 < ψ i x → x ∈ U i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hcovFin : (∅ : Set X) ∪ (⋃ k : Fin (Fintype.card ι), U (e k)) = Set.univ := by
    rw [Set.empty_union]
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have : x ∈ ⋃ i, U i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
    exact ⟨e.symm i, by simpa using hi⟩
  obtain ⟨Vfin, _, hVcl, hVcov⟩ :=
    finite_shrinking_aux (Fintype.card ι) ∅ (fun k => U (e k)) isOpen_empty
      (fun k => hUopen (e k)) hcovFin
  let V : ι → Set X := fun i => Vfin (e.symm i)
  have hUry : ∀ i : ι, ∃ η : X → ℝ, Continuous η ∧ (∀ x, 0 ≤ η x) ∧
      (∀ x ∈ closure (V i), η x = 1) ∧ (∀ x ∈ (U i)ᶜ, η x = 0) := by
    intro i
    have hdisj : Disjoint (U i)ᶜ (closure (V i)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx1 (by simpa [V] using hVcl (e.symm i) hx2)
    obtain ⟨η, hη0, hη1, hηIcc⟩ :=
      exists_continuous_zero_one_of_isClosed (hUopen i).isClosed_compl isClosed_closure hdisj
    refine ⟨η, η.continuous, fun x => (hηIcc x).1, fun x hx => hη1 hx, fun x hx => hη0 hx⟩
  choose η hηcont hη0 hη1 hηzero using hUry
  let S : X → ℝ := fun x => ∑ j : ι, η j x
  have hScont : Continuous S := continuous_finsetSum Finset.univ fun j _ => hηcont j
  have hSpos : ∀ x : X, 0 < S x := by
    intro x
    have hx : x ∈ (∅ : Set X) ∪ ⋃ k, Vfin k := by rw [hVcov]; trivial
    rcases hx with hxEmpty | hxV
    · exact False.elim hxEmpty
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxV
      have hxVek : x ∈ closure (V (e k)) := subset_closure (by simpa [V] using hk)
      have h1 : η (e k) x = 1 := hη1 (e k) x hxVek
      have hle : η (e k) x ≤ S x :=
        Finset.single_le_sum (fun j _ => hη0 j x) (Finset.mem_univ (e k))
      linarith
  refine ⟨fun i x => η i x / S x, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hηcont i).div hScont fun x => (hSpos x).ne'
  · intro i x
    exact div_nonneg (hη0 i x) (hSpos x).le
  · intro x
    rw [← Finset.sum_div]
    exact div_self (hSpos x).ne'
  · intro i x hpos
    dsimp only at hpos
    by_contra hnot
    have h0 : η i x = 0 := hηzero i x hnot
    rw [h0, zero_div] at hpos
    exact lt_irrefl 0 hpos

private lemma exists_approx_selection {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {M : ℝ} (Ψ : X → Set ℂ)
    (hnonempty : ∀ x, (Ψ x).Nonempty)
    (hbdd : ∀ x, Ψ x ⊆ closedBall (0 : ℂ) M)
    (hconv : ∀ x, Convex ℝ (Ψ x))
    (hlsc : ∀ W : Set ℂ, IsOpen W → IsOpen {x : X | (Ψ x ∩ W).Nonempty})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ x, ∃ z ∈ Ψ x, ‖g x - z‖ < ε := by
  have hK : IsCompact (closedBall (0 : ℂ) M) := isCompact_closedBall (0 : ℂ) M
  have hKcov : closedBall (0 : ℂ) M ⊆ ⋃ y : ℂ, ball y ε := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_ball_self hε⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y : ℂ => ball y ε) (fun _ => isOpen_ball) hKcov
  let U : s → Set X := fun y => {x : X | (Ψ x ∩ ball y.1 ε).Nonempty}
  have hUopen : ∀ y : s, IsOpen (U y) := fun y => hlsc (ball y.1 ε) isOpen_ball
  have hUcov : (⋃ y : s, U y) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨z, hz⟩ := hnonempty x
    obtain ⟨y, hys, hzy⟩ := Set.mem_iUnion₂.mp (hs (hbdd x hz))
    exact ⟨⟨y, hys⟩, z, hz, hzy⟩
  obtain ⟨ψ, hψcont, hψnonneg, hψsum, hψsupp⟩ :=
    exists_finite_partition_of_unity U hUopen hUcov
  refine ⟨fun x => ∑ y : s, (ψ y x : ℂ) * y.1, ?_, ?_⟩
  · exact continuous_finsetSum Finset.univ fun y _ =>
      (Complex.continuous_ofReal.comp (hψcont y)).mul continuous_const
  · intro x
    have hchoose : ∀ y : s, ∃ z ∈ Ψ x, 0 < ψ y x → ‖y.1 - z‖ < ε := by
      intro y
      by_cases hpos : 0 < ψ y x
      · obtain ⟨z, hzΨ, hzball⟩ := hψsupp y x hpos
        refine ⟨z, hzΨ, fun _ => ?_⟩
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzball
        exact hzball
      · obtain ⟨z, hzΨ⟩ := hnonempty x
        exact ⟨z, hzΨ, fun hp => False.elim (hpos hp)⟩
    choose z hzΨ hzdist using hchoose
    let zavg : ℂ := ∑ y : s, (ψ y x : ℂ) * z y
    have hzavg_mem : zavg ∈ Ψ x := by
      have hsmul : zavg = ∑ y : s, ψ y x • z y := by
        simp only [zavg, Complex.real_smul]
      rw [hsmul]
      exact (hconv x).sum_mem (fun y _ => hψnonneg y x) (hψsum x) (fun y _ => hzΨ y)
    refine ⟨zavg, hzavg_mem, ?_⟩
    have hdiff : (∑ y : s, (ψ y x : ℂ) * y.1) - zavg =
        ∑ y : s, (ψ y x : ℂ) * (y.1 - z y) := by
      simp only [zavg, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    have htri : ‖∑ y : s, (ψ y x : ℂ) * (y.1 - z y)‖ ≤ ∑ y : s, ψ y x * ‖y.1 - z y‖ := by
      calc ‖∑ y : s, (ψ y x : ℂ) * (y.1 - z y)‖
          ≤ ∑ y : s, ‖(ψ y x : ℂ) * (y.1 - z y)‖ := norm_sum_le _ _
        _ = ∑ y : s, ψ y x * ‖y.1 - z y‖ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψnonneg y x)]
    have hlt : ∑ y : s, ψ y x * ‖y.1 - z y‖ < ∑ y : s, ψ y x * ε := by
      have hne_pos : ∃ y₀ : s, 0 < ψ y₀ x := by
        by_contra hall
        push Not at hall
        have hzero : ∑ y : s, ψ y x = 0 :=
          Finset.sum_eq_zero fun y _ => le_antisymm (hall y) (hψnonneg y x)
        linarith [hψsum x]
      obtain ⟨y₀, hy₀⟩ := hne_pos
      refine Finset.sum_lt_sum ?_ ⟨y₀, Finset.mem_univ y₀,
        mul_lt_mul_of_pos_left (hzdist y₀ hy₀) hy₀⟩
      intro y _
      by_cases hp : 0 < ψ y x
      · exact (mul_lt_mul_of_pos_left (hzdist y hp) hp).le
      · have h0 : ψ y x = 0 := le_antisymm (not_lt.mp hp) (hψnonneg y x)
        simp [h0]
    have hrhs : ∑ y : s, ψ y x * ε = ε := by
      rw [← Finset.sum_mul, hψsum x, one_mul]
    linarith

private lemma isOpen_preimage_inter_ball {X : Type*} [TopologicalSpace X]
    (Φ : X → Set ℂ) (hlsc : ∀ W : Set ℂ, IsOpen W → IsOpen {x : X | (Φ x ∩ W).Nonempty})
    {g : X → ℂ} (hg : Continuous g) {ε : ℝ}
    {W : Set ℂ} (hW : IsOpen W) :
    IsOpen {x : X | ((Φ x ∩ ball (g x) ε) ∩ W).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ ⟨z₀, ⟨hz₀Φ, hz₀ball⟩, hz₀W⟩
  obtain ⟨δ₁, hδ₁pos, hδ₁sub⟩ := Metric.isOpen_iff.mp hW z₀ hz₀W
  rw [mem_ball, dist_eq_norm] at hz₀ball
  let η : ℝ := min δ₁ ((ε - ‖z₀ - g x₀‖) / 2)
  have hηpos : 0 < η := lt_min hδ₁pos (by linarith)
  have hU₁ : IsOpen {x : X | ‖g x - g x₀‖ < η} :=
    isOpen_lt ((hg.sub continuous_const).norm) continuous_const
  have hx₀U₁ : x₀ ∈ {x : X | ‖g x - g x₀‖ < η} := by
    simp [hηpos]
  have hU₂ : IsOpen {x : X | (Φ x ∩ ball z₀ η).Nonempty} := hlsc (ball z₀ η) isOpen_ball
  have hx₀U₂ : x₀ ∈ {x : X | (Φ x ∩ ball z₀ η).Nonempty} := ⟨z₀, hz₀Φ, mem_ball_self hηpos⟩
  refine Filter.mem_of_superset ((hU₁.inter hU₂).mem_nhds ⟨hx₀U₁, hx₀U₂⟩) ?_
  intro x ⟨hx₁, z, hzΦ, hzball⟩
  change ‖g x - g x₀‖ < η at hx₁
  rw [mem_ball, dist_eq_norm] at hzball
  refine ⟨z, ⟨hzΦ, ?_⟩, hδ₁sub ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have hη2 : η ≤ (ε - ‖z₀ - g x₀‖) / 2 := min_le_right _ _
    have h1 : ‖(z - z₀) + (z₀ - g x₀) + (g x₀ - g x)‖ ≤
        ‖(z - z₀) + (z₀ - g x₀)‖ + ‖g x₀ - g x‖ := norm_add_le _ _
    have h2 : ‖(z - z₀) + (z₀ - g x₀)‖ ≤ ‖z - z₀‖ + ‖z₀ - g x₀‖ := norm_add_le _ _
    have heq : z - g x = (z - z₀) + (z₀ - g x₀) + (g x₀ - g x) := by ring
    rw [heq]
    rw [norm_sub_rev (g x₀) (g x)] at h1
    linarith
  · rw [mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hzball (min_le_left _ _)

private lemma exists_continuous_selection_compact_convex {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {M : ℝ} (Φ : X → Set ℂ)
    (hnonempty : ∀ x, (Φ x).Nonempty)
    (hclosed : ∀ x, IsClosed (Φ x))
    (hbdd : ∀ x, Φ x ⊆ closedBall (0 : ℂ) M)
    (hconv : ∀ x, Convex ℝ (Φ x))
    (hlsc : ∀ W : Set ℂ, IsOpen W → IsOpen {x : X | (Φ x ∩ W).Nonempty}) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ x, g x ∈ Φ x := by
  have hbase : ∃ g : X → ℂ, Continuous g ∧ ∀ x, ∃ z ∈ Φ x, ‖g x - z‖ < (1 / 2 : ℝ) ^ (0 : ℕ) :=
    exists_approx_selection Φ hnonempty hbdd hconv hlsc (by norm_num)
  have hstep : ∀ (n : ℕ) (h : X → ℂ),
      Continuous h → (∀ x, ∃ z ∈ Φ x, ‖h x - z‖ < (1 / 2 : ℝ) ^ n) →
      ∃ h' : X → ℂ, Continuous h' ∧
        (∀ x, ∃ z ∈ Φ x, ‖h' x - z‖ < (1 / 2 : ℝ) ^ (n + 1)) ∧
        (∀ x, ‖h' x - h x‖ ≤ 3 * (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n h hhcont hhapprox
    let Ψ : X → Set ℂ := fun x => Φ x ∩ ball (h x) ((1 / 2 : ℝ) ^ n)
    have hΨnonempty : ∀ x, (Ψ x).Nonempty := fun x => by
      obtain ⟨z, hzΦ, hzlt⟩ := hhapprox x
      exact ⟨z, hzΦ, by rwa [mem_ball, dist_eq_norm, norm_sub_rev]⟩
    have hΨbdd : ∀ x, Ψ x ⊆ closedBall (0 : ℂ) M := fun x => Set.inter_subset_left.trans (hbdd x)
    have hΨconv : ∀ x, Convex ℝ (Ψ x) := fun x => (hconv x).inter (convex_ball (h x) _)
    have hΨlsc : ∀ W : Set ℂ, IsOpen W → IsOpen {x : X | (Ψ x ∩ W).Nonempty} := fun W hW =>
      isOpen_preimage_inter_ball Φ hlsc hhcont hW
    obtain ⟨h', hh'cont, hh'approx⟩ :=
      exists_approx_selection Ψ hΨnonempty hΨbdd hΨconv hΨlsc
        (show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) by positivity)
    refine ⟨h', hh'cont, ?_, ?_⟩
    · intro x
      obtain ⟨z, ⟨hzΦ, _⟩, hlt⟩ := hh'approx x
      exact ⟨z, hzΦ, hlt⟩
    · intro x
      obtain ⟨z, ⟨_, hzball⟩, hlt⟩ := hh'approx x
      rw [mem_ball, dist_eq_norm] at hzball
      have htri : ‖h' x - h x‖ ≤ ‖h' x - z‖ + ‖z - h x‖ := by
        calc ‖h' x - h x‖ = ‖(h' x - z) + (z - h x)‖ := by ring_nf
          _ ≤ ‖h' x - z‖ + ‖z - h x‖ := norm_add_le _ _
      have hpow : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        ring
      linarith
  let State (n : ℕ) :=
    { h : X → ℂ // Continuous h ∧ ∀ x, ∃ z ∈ Φ x, ‖h x - z‖ < (1 / 2 : ℝ) ^ n }
  let seq : (n : ℕ) → State n := fun n =>
    Nat.rec
      ⟨hbase.choose, hbase.choose_spec⟩
      (fun k prev =>
        let ex := hstep k prev.1 prev.2.1 prev.2.2
        ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.1⟩)
      n
  have hseq_cont : ∀ n, Continuous (seq n).1 := fun n => (seq n).2.1
  have hseq_approx : ∀ n x, ∃ z ∈ Φ x, ‖(seq n).1 x - z‖ < (1 / 2 : ℝ) ^ n :=
    fun n => (seq n).2.2
  have hseq_step : ∀ n x, ‖(seq (n + 1)).1 x - (seq n).1 x‖ ≤ 3 * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n x
    exact (hstep n (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.2 x
  have hseq_dist : ∀ n m x, n ≤ m →
      ‖(seq m).1 x - (seq n).1 x‖ ≤ 3 * (1 / 2 : ℝ) ^ n := by
    intro n m x hnm
    have hsum_le : ∀ k : ℕ,
        ‖(seq (n + k)).1 x - (seq n).1 x‖ ≤ 3 * (1 / 2 : ℝ) ^ n - 3 * (1 / 2 : ℝ) ^ (n + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc]
        have htri : ‖(seq (n + k + 1)).1 x - (seq n).1 x‖ ≤
            ‖(seq (n + k + 1)).1 x - (seq (n + k)).1 x‖ + ‖(seq (n + k)).1 x - (seq n).1 x‖ := by
          calc ‖(seq (n + k + 1)).1 x - (seq n).1 x‖
              = ‖((seq (n + k + 1)).1 x - (seq (n + k)).1 x) +
                  ((seq (n + k)).1 x - (seq n).1 x)‖ := by ring_nf
            _ ≤ ‖(seq (n + k + 1)).1 x - (seq (n + k)).1 x‖ +
                  ‖(seq (n + k)).1 x - (seq n).1 x‖ := norm_add_le _ _
        have hst := hseq_step (n + k) x
        have hpow : (1 / 2 : ℝ) ^ (n + k) = 2 * (1 / 2 : ℝ) ^ (n + k + 1) := by
          rw [pow_succ]
          ring
        linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hk := hsum_le k
    have hpos : (0 : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ (n + k) := by positivity
    linarith
  have hcauchy : ∀ x, CauchySeq (fun n => (seq n).1 x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 6 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hm' := hseq_dist N m x hm
    have hn' := hseq_dist N n x hn
    have htri : ‖(seq m).1 x - (seq n).1 x‖ ≤
        ‖(seq m).1 x - (seq N).1 x‖ + ‖(seq n).1 x - (seq N).1 x‖ := by
      calc ‖(seq m).1 x - (seq n).1 x‖
          = ‖((seq m).1 x - (seq N).1 x) - ((seq n).1 x - (seq N).1 x)‖ := by ring_nf
        _ ≤ ‖(seq m).1 x - (seq N).1 x‖ + ‖(seq n).1 x - (seq N).1 x‖ := norm_sub_le _ _
    linarith
  have hlim : ∀ x, ∃ l : ℂ, Filter.Tendsto (fun n => (seq n).1 x) atTop (nhds l) :=
    fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  choose g hg_tendsto using hlim
  have hg_unif : TendstoUniformly (fun n => (seq n).1) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    rw [dist_eq_norm]
    have hbound : ‖g x - (seq n).1 x‖ ≤ 3 * (1 / 2 : ℝ) ^ n := by
      have htend : Filter.Tendsto (fun m => ‖(seq m).1 x - (seq n).1 x‖) atTop
          (nhds ‖g x - (seq n).1 x‖) :=
        ((continuous_id.sub continuous_const).norm.tendsto (g x)).comp (hg_tendsto x)
      exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, fun m hm => hseq_dist n m x hm⟩)
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith
  have hg_cont : Continuous g :=
    hg_unif.continuous (Filter.Eventually.of_forall hseq_cont).frequently
  refine ⟨g, hg_cont, ?_⟩
  intro x
  choose z hzΦ hzdist using fun n => hseq_approx n x
  have hztend : Filter.Tendsto z atTop (nhds (g x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg_tendsto x) (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖(seq n).1 x - g x‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
    have h2 : ‖(seq n).1 x - z n‖ < (1 / 2 : ℝ) ^ n := hzdist n
    have h3 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hn)
    have htri : ‖z n - g x‖ ≤ ‖(seq n).1 x - z n‖ + ‖(seq n).1 x - g x‖ := by
      calc ‖z n - g x‖ = ‖-((seq n).1 x - z n) + ((seq n).1 x - g x)‖ := by ring_nf
        _ ≤ ‖-((seq n).1 x - z n)‖ + ‖(seq n).1 x - g x‖ := norm_add_le _ _
        _ = ‖(seq n).1 x - z n‖ + ‖(seq n).1 x - g x‖ := by rw [norm_neg]
    linarith
  exact (hclosed x).mem_of_tendsto hztend (Filter.Eventually.of_forall hzΦ)

end OMA.S_mo_368187_Proof

open OMA.S_mo_368187 OMA.S_mo_368187_Proof Filter Topology Metric

theorem OMA.solution : type_of% @OMA.S_mo_368187.main := by
  intro X _ _ f hbdd
  by_cases hne : Nonempty X
  · obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hbdd
    let M : ℝ := max M₀ 0
    have hM0 : 0 ≤ M := le_max_right M₀ 0
    have hM : ∀ x : X, ‖f x‖ ≤ M := fun x => by
      have hx : f x ∈ closedBall (0 : ℂ) M₀ := hM₀ (Set.mem_range_self x)
      rw [mem_closedBall_zero_iff] at hx
      exact hx.trans (le_max_left M₀ 0)
    have hosc_bdd : BddAbove (Set.range (S_mo_368187.oscillation f)) :=
      ⟨2 * M, fun y ⟨x, hx⟩ => hx ▸ oscillation_le hM0 hM x⟩
    let r : ℝ := (1 / 2 : ℝ) * ⨆ x : X, S_mo_368187.oscillation f x
    have hr0 : 0 ≤ r := by
      obtain ⟨x₀⟩ := hne
      have h1 : 0 ≤ ⨆ x : X, S_mo_368187.oscillation f x :=
        (oscillation_nonneg f x₀).trans (le_ciSup hosc_bdd x₀)
      dsimp only [r]
      linarith
    have hosc_le_r : ∀ x : X, (1 / 2 : ℝ) * S_mo_368187.oscillation f x ≤ r := fun x => by
      dsimp only [r]
      have hle : S_mo_368187.oscillation f x ≤ ⨆ y : X, S_mo_368187.oscillation f y :=
        le_ciSup hosc_bdd x
      linarith
    let Φ : X → Set ℂ := fun x => {z : ℂ | ‖z‖ ≤ M ∧ ∀ w ∈ limitPoints f x, ‖w - z‖ ≤ r}
    have hΦnonempty : ∀ x, (Φ x).Nonempty := fun x => by
      obtain ⟨z, hzM, hzsub⟩ := exists_chebyshev_center hM0 hM x
      refine ⟨z, by simpa [mem_closedBall_zero_iff] using hzM, fun w hw => ?_⟩
      have h1 : ‖w - z‖ ≤ (1 / 2 : ℝ) * S_mo_368187.oscillation f x := by
        simpa [mem_closedBall, dist_eq_norm] using hzsub hw
      exact h1.trans (hosc_le_r x)
    have hΦclosed : ∀ x, IsClosed (Φ x) := fun x => by
      have heq : Φ x = closedBall (0 : ℂ) M ∩ ⋂ w ∈ limitPoints f x, closedBall w r := by
        ext z
        simp only [Φ, Set.mem_inter_iff, Set.mem_iInter, mem_closedBall, dist_eq_norm, sub_zero,
          norm_sub_rev]
        rfl
      rw [heq]
      exact isClosed_closedBall.inter (isClosed_biInter fun _ _ => isClosed_closedBall)
    have hΦbdd : ∀ x, Φ x ⊆ closedBall (0 : ℂ) M := fun x z hz => by
      simpa [mem_closedBall_zero_iff] using hz.1
    have hΦconv : ∀ x, Convex ℝ (Φ x) := fun x => by
      have heq : Φ x = closedBall (0 : ℂ) M ∩ ⋂ w ∈ limitPoints f x, closedBall w r := by
        ext z
        simp only [Φ, Set.mem_inter_iff, Set.mem_iInter, mem_closedBall, dist_eq_norm, sub_zero,
          norm_sub_rev]
        rfl
      rw [heq]
      exact (convex_closedBall (0 : ℂ) M).inter (convex_iInter fun w => convex_iInter fun _ =>
        convex_closedBall w r)
    have hΦlsc : ∀ W : Set ℂ, IsOpen W → IsOpen {x : X | (Φ x ∩ W).Nonempty} :=
      fun _ hW => isOpen_preimage_phi hM hr0 hΦnonempty hW
    obtain ⟨g, hgcont, hgmem⟩ :=
      exists_continuous_selection_compact_convex Φ hΦnonempty hΦclosed hΦbdd hΦconv hΦlsc
    refine ⟨g, hgcont, ?_⟩
    have hfg_le : ∀ x : X, ‖f x - g x‖ ≤ r := fun x =>
      (hgmem x).2 (f x) (mem_limitPoints_self f x)
    have hfg_bdd : BddAbove (Set.range fun x : X => ‖f x - g x‖) :=
      ⟨r, fun y ⟨x, hx⟩ => hx ▸ hfg_le x⟩
    have hle : (⨆ x : X, ‖f x - g x‖) ≤ r := ciSup_le hfg_le
    let L : ℝ := ⨆ x : X, ‖f x - g x‖
    have hL0 : 0 ≤ L := by
      obtain ⟨x₀⟩ := hne
      exact (norm_nonneg (f x₀ - g x₀)).trans (le_ciSup hfg_bdd x₀)
    have hge : r ≤ L := by
      have hosc_le_2L : ∀ x : X, S_mo_368187.oscillation f x ≤ 2 * L := by
        intro x
        have hsub : limitPoints f x ⊆ closedBall (g x) L := by
          intro w hw
          rw [mem_closedBall, dist_eq_norm]
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have hU : {y : X | ‖g y - g x‖ < ε / 2} ∈ nhds x :=
            (isOpen_lt ((hgcont.sub continuous_const).norm) continuous_const).mem_nhds
              (by simp [hε])
          have hV : ball w (ε / 2) ∈ nhds w := ball_mem_nhds w (by positivity)
          have hne_inter : (ball w (ε / 2) ∩ f '' {y : X | ‖g y - g x‖ < ε / 2}).Nonempty := by
            have hmem1 : ball w (ε / 2) ∈ nhds w ⊓ Filter.map f (nhds x) :=
              Filter.mem_inf_of_left hV
            have hmem2 : f '' {y : X | ‖g y - g x‖ < ε / 2} ∈ nhds w ⊓ Filter.map f (nhds x) :=
              Filter.mem_inf_of_right (Filter.image_mem_map hU)
            exact @Filter.nonempty_of_mem _ _ hw _ (Filter.inter_mem hmem1 hmem2)
          obtain ⟨_, hfw, y, hyU, rfl⟩ := hne_inter
          change ‖g y - g x‖ < ε / 2 at hyU
          rw [mem_ball, dist_eq_norm] at hfw
          have hyL : ‖f y - g y‖ ≤ L := le_ciSup hfg_bdd y
          have h1 : ‖-(f y - w) + (f y - g y) + (g y - g x)‖ ≤
              ‖-(f y - w) + (f y - g y)‖ + ‖g y - g x‖ := norm_add_le _ _
          have h2 : ‖-(f y - w) + (f y - g y)‖ ≤ ‖-(f y - w)‖ + ‖f y - g y‖ := norm_add_le _ _
          have heq : w - g x = -(f y - w) + (f y - g y) + (g y - g x) := by ring
          rw [heq]
          rw [norm_neg] at h2
          linarith
        unfold S_mo_368187.oscillation
        have hS_bdd : BddBelow {t : ℝ | 0 ≤ t ∧ ∃ z : ℂ, limitPoints f x ⊆ closedBall z t} :=
          ⟨0, fun t ht => ht.1⟩
        have hinf_le : sInf {t : ℝ | 0 ≤ t ∧ ∃ z : ℂ, limitPoints f x ⊆ closedBall z t} ≤ L :=
          csInf_le hS_bdd ⟨hL0, g x, hsub⟩
        linarith
      have hsup_le : (⨆ x : X, S_mo_368187.oscillation f x) ≤ 2 * L := ciSup_le hosc_le_2L
      dsimp only [r]
      linarith
    exact le_antisymm hle hge
  · have : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨f, continuous_of_discreteTopology, ?_⟩
    simp
