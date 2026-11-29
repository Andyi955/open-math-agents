import OMAStatements.S_mo_157475
import Mathlib

namespace MO157475

open Polynomial

private lemma contDiff_deriv_of_smooth {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f) :
    ∀ m : ℕ, ContDiff ℝ m (deriv f) := by
  intro m
  exact (contDiff_succ_iff_deriv.mp (hf (m + 1))).2.2

private lemma contDiff_iteratedDeriv_of_smooth {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f) :
    ∀ k m : ℕ, ContDiff ℝ m (iteratedDeriv k f) := by
  intro k
  induction k with
  | zero =>
    intro m
    simpa using hf m
  | succ k ih =>
    intro m
    rw [iteratedDeriv_succ]
    exact contDiff_deriv_of_smooth ih m

private lemma iteratedDeriv_eq_zero_of_lt {f : ℝ → ℝ}
    (hf0 : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → f x = 0) :
    ∀ (k : ℕ) (x : ℝ), x < -1 → iteratedDeriv k f x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [iteratedDeriv_zero]
    exact hf0 x (fun h => by linarith [h.1])
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k f =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact ih y hy
    rw [hev.deriv_eq, deriv_const]

private lemma iteratedDeriv_eq_zero_of_gt {f : ℝ → ℝ}
    (hf0 : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → f x = 0) :
    ∀ (k : ℕ) (x : ℝ), 1 < x → iteratedDeriv k f x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [iteratedDeriv_zero]
    exact hf0 x (fun h => by linarith [h.2])
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k f =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih y hy
    rw [hev.deriv_eq, deriv_const]

private lemma iteratedDeriv_neg_one {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hf0 : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → f x = 0) (k : ℕ) :
    iteratedDeriv k f (-1) = 0 := by
  have hcont : Continuous (iteratedDeriv k f) := (contDiff_iteratedDeriv_of_smooth hf k 0).continuous
  have ht1 : Filter.Tendsto (fun n : ℕ => (-1 : ℝ) - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (-1)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  have ht2 : Filter.Tendsto (fun n : ℕ => iteratedDeriv k f ((-1 : ℝ) - 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (iteratedDeriv k f (-1))) :=
    (hcont.tendsto (-1)).comp ht1
  have ht3 : Filter.Tendsto (fun n : ℕ => iteratedDeriv k f ((-1 : ℝ) - 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => iteratedDeriv k f ((-1 : ℝ) - 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      funext n
      apply iteratedDeriv_eq_zero_of_lt hf0 k
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht2 ht3

private lemma iteratedDeriv_one {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hf0 : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → f x = 0) (k : ℕ) :
    iteratedDeriv k f 1 = 0 := by
  have hcont : Continuous (iteratedDeriv k f) := (contDiff_iteratedDeriv_of_smooth hf k 0).continuous
  have ht1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have ht2 : Filter.Tendsto (fun n : ℕ => iteratedDeriv k f ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (iteratedDeriv k f 1)) :=
    (hcont.tendsto 1).comp ht1
  have ht3 : Filter.Tendsto (fun n : ℕ => iteratedDeriv k f ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => iteratedDeriv k f ((1 : ℝ) + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      funext n
      apply iteratedDeriv_eq_zero_of_gt hf0 k
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht2 ht3

private lemma integral_iteratedDeriv_mul {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hf0 : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → f x = 0) :
    ∀ (n : ℕ) (h : ℝ → ℝ), (∀ m : ℕ, ContDiff ℝ m h) →
      ∫ x in (-1 : ℝ)..1, iteratedDeriv n f x * h x =
        (-1 : ℝ) ^ n * ∫ x in (-1 : ℝ)..1, f x * iteratedDeriv n h x := by
  intro n
  induction n with
  | zero =>
    intro h _
    simp
  | succ n ih =>
    intro h hh
    have hu_diff : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
      intro x _
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_of_smooth hf n 1).differentiable (by simp) x).hasDerivAt
    have hv_diff : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt h (deriv h x) x := by
      intro x _
      exact ((hh 1).differentiable (by simp) x).hasDerivAt
    have hu'_int : IntervalIntegrable (iteratedDeriv (n + 1) f) MeasureTheory.volume (-1) 1 :=
      (contDiff_iteratedDeriv_of_smooth hf (n + 1) 0).continuous.intervalIntegrable _ _
    have hv'_int : IntervalIntegrable (deriv h) MeasureTheory.volume (-1) 1 :=
      (contDiff_deriv_of_smooth hh 0).continuous.intervalIntegrable _ _
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_diff hv_diff hu'_int hv'_int
    have h1 : iteratedDeriv n f 1 = 0 := iteratedDeriv_one hf hf0 n
    have hm1 : iteratedDeriv n f (-1) = 0 := iteratedDeriv_neg_one hf hf0 n
    have hstep : ∫ x in (-1 : ℝ)..1, iteratedDeriv (n + 1) f x * h x =
        -(∫ x in (-1 : ℝ)..1, iteratedDeriv n f x * deriv h x) := by
      rw [h1, hm1] at hparts
      linarith [hparts]
    rw [hstep, ih (deriv h) (contDiff_deriv_of_smooth hh)]
    have hderiv_eq : (fun x => f x * iteratedDeriv n (deriv h) x) =
        fun x => f x * iteratedDeriv (n + 1) h x := by
      funext x
      rw [iteratedDeriv_succ']
    rw [hderiv_eq]
    ring

private lemma constant_sign_on_Ioo {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (_hab : a < b)
    (h0 : ∀ x ∈ Set.Ioo a b, g x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < g x) ∨ (∀ x ∈ Set.Ioo a b, g x < 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
  have hgx' : g x < 0 := lt_of_le_of_ne hgx (h0 x hx)
  have hgy' : 0 < g y := lt_of_le_of_ne hgy (Ne.symm (h0 y hy))
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hmem : (0 : ℝ) ∈ Set.Icc (g x) (g y) := ⟨le_of_lt hgx', le_of_lt hgy'⟩
    rcases intermediate_value_Icc (le_of_lt hxy) hg.continuousOn hmem with ⟨z, hz, hgz⟩
    exact h0 z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hgz
  · linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (g x) (g y) := ⟨le_of_lt hgx', le_of_lt hgy'⟩
    rcases intermediate_value_Icc' (le_of_lt hyx) hg.continuousOn hmem with ⟨z, hz, hgz⟩
    exact h0 z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hgz

private lemma exists_sign_poly {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ (L : List ℝ) (a b : ℝ), a < b →
      L.Pairwise (· < ·) →
      (∀ r ∈ L, r ∈ Set.Ioo a b) →
      (∀ r ∈ L, g r = 0) →
      (∀ x ∈ Set.Ioo a b, g x = 0 → x ∈ L) →
      ∃ (S : List ℝ) (ε : ℝ),
        (ε = 1 ∨ ε = -1) ∧
        S.length ≤ L.length ∧
        (∀ r ∈ S, r ∈ L) ∧
        (∀ x ∈ Set.Ioo a b, 0 ≤ ε * g x * (S.map (fun r => x - r)).prod) ∧
        (∀ x ∈ Set.Ioo a b, x ∉ L → 0 < ε * g x * (S.map (fun r => x - r)).prod) := by
  intro L
  induction L with
  | nil =>
    intro a b hab _ _ _ hzeros
    have hnz : ∀ x ∈ Set.Ioo a b, g x ≠ 0 := by
      intro x hx hgx
      exact List.not_mem_nil (hzeros x hx hgx)
    rcases constant_sign_on_Ioo hg hab hnz with hpos | hneg
    · refine ⟨[], 1, Or.inl rfl, le_rfl, ?_, ?_, ?_⟩
      · intro r hr; cases hr
      · intro x hx; simpa using le_of_lt (hpos x hx)
      · intro x hx _; simpa using hpos x hx
    · refine ⟨[], -1, Or.inr rfl, le_rfl, ?_, ?_, ?_⟩
      · intro r hr; cases hr
      · intro x hx; simpa using le_of_lt (neg_pos.mpr (hneg x hx))
      · intro x hx _; simpa using neg_pos.mpr (hneg x hx)
  | cons r L' ih =>
    intro a b hab hpair hmem hgr hzeros
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨hrlt, hpair'⟩
    have hr_mem : r ∈ Set.Ioo a b := hmem r List.mem_cons_self
    have hmem' : ∀ u ∈ L', u ∈ Set.Ioo r b := by
      intro u hu
      exact ⟨hrlt u hu, (hmem u (List.mem_cons_of_mem _ hu)).2⟩
    have hgr' : ∀ u ∈ L', g u = 0 := fun u hu => hgr u (List.mem_cons_of_mem _ hu)
    have hzeros' : ∀ x ∈ Set.Ioo r b, g x = 0 → x ∈ L' := by
      intro x hx hgx
      have hxab : x ∈ Set.Ioo a b := ⟨lt_trans hr_mem.1 hx.1, hx.2⟩
      rcases List.mem_cons.mp (hzeros x hxab hgx) with rfl | hmemL'
      · linarith [hx.1]
      · exact hmemL'
    rcases ih r b hr_mem.2 hpair' hmem' hgr' hzeros' with
      ⟨S', ε', hε', hlen', hsub', hnn', hpos'⟩
    have hnz_left : ∀ x ∈ Set.Ioo a r, g x ≠ 0 := by
      intro x hx hgx
      have hxab : x ∈ Set.Ioo a b := ⟨hx.1, lt_trans hx.2 hr_mem.2⟩
      rcases List.mem_cons.mp (hzeros x hxab hgx) with rfl | hmemL'
      · linarith [hx.2]
      · linarith [hx.2, hrlt x hmemL']
    have hprod_sign : ∀ x ∈ Set.Ioo a r,
        0 < (-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod := by
      intro x hx
      have hrewrite : (-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod =
          (S'.map (fun u => u - x)).prod := by
        clear hε' hlen' hnn' hpos' hnz_left
        induction S' with
        | nil => simp
        | cons u T ihT =>
          simp only [List.length_cons, List.map_cons, List.prod_cons]
          have h1 : (-1 : ℝ) ^ (T.length + 1) * ((x - u) * (T.map (fun v => x - v)).prod) =
              (u - x) * ((-1 : ℝ) ^ T.length * (T.map (fun v => x - v)).prod) := by ring
          rw [h1, ihT (fun v hv => hsub' v (List.mem_cons_of_mem _ hv))]
      rw [hrewrite]
      apply List.prod_pos
      intro y hy
      rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
      have hu' : r < u := hrlt u (hsub' u hu)
      linarith [hx.2]
    rcases constant_sign_on_Ioo hg hr_mem.1 hnz_left with hleft_pos | hleft_neg
    · -- On (a, r), g > 0. Compare sign of ε' * (-1)^S'.length
      by_cases hsame : 0 < ε' * (-1 : ℝ) ^ S'.length
      · refine ⟨S', ε', hε', Nat.le_succ_of_le hlen',
          fun u hu => List.mem_cons_of_mem _ (hsub' u hu), ?_, ?_⟩
        · intro x hx
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 := hleft_pos x ⟨hx.1, hxr⟩
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * (S'.map (fun u => x - u)).prod =
                (ε' * (-1 : ℝ) ^ S'.length) * g x *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * (S'.map (fun u => x - u)).prod
                  = ε' * g x * (1 * (S'.map (fun u => x - u)).prod) := by ring
                _ = ε' * g x * (((-1 : ℝ) ^ S'.length) ^ 2 * (S'.map (fun u => x - u)).prod) := by
                    rw [hsq]
                _ = (ε' * (-1 : ℝ) ^ S'.length) * g x *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact le_of_lt (mul_pos (mul_pos hsame h2) h1)
          · rw [hgr x List.mem_cons_self]; simp
          · exact hnn' x ⟨hrx, hx.2⟩
        · intro x hx hxnot
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 := hleft_pos x ⟨hx.1, hxr⟩
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * (S'.map (fun u => x - u)).prod =
                (ε' * (-1 : ℝ) ^ S'.length) * g x *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * (S'.map (fun u => x - u)).prod
                  = ε' * g x * (1 * (S'.map (fun u => x - u)).prod) := by ring
                _ = ε' * g x * (((-1 : ℝ) ^ S'.length) ^ 2 * (S'.map (fun u => x - u)).prod) := by
                    rw [hsq]
                _ = (ε' * (-1 : ℝ) ^ S'.length) * g x *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_pos (mul_pos hsame h2) h1
          · exact False.elim (hxnot List.mem_cons_self)
          · exact hpos' x ⟨hrx, hx.2⟩ (fun hm => hxnot (List.mem_cons_of_mem _ hm))
      · have hneg_prod : ε' * (-1 : ℝ) ^ S'.length < 0 := by
          have hne : ε' * (-1 : ℝ) ^ S'.length ≠ 0 := by
            rcases hε' with rfl | rfl <;> simp
          exact lt_of_le_of_ne (not_lt.mp hsame) hne
        refine ⟨r :: S', ε', hε', Nat.succ_le_succ hlen', ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub' u hu')
        · intro x hx
          simp only [List.map_cons, List.prod_cons]
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 := hleft_pos x ⟨hx.1, hxr⟩
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (-(ε' * (-1 : ℝ) ^ S'.length)) * (r - x) * g x *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod)
                  = ε' * g x * ((x - r) * (1 * (S'.map (fun u => x - u)).prod)) := by ring
                _ = ε' * g x * ((x - r) * (((-1 : ℝ) ^ S'.length) ^ 2 *
                      (S'.map (fun u => x - u)).prod)) := by rw [hsq]
                _ = (-(ε' * (-1 : ℝ) ^ S'.length)) * (r - x) * g x *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact le_of_lt (mul_pos (mul_pos (mul_pos (neg_pos.mpr hneg_prod) (sub_pos.mpr hxr)) h2) h1)
          · simp
          · have h1 := hnn' x ⟨hrx, hx.2⟩
            have h2 : 0 < x - r := sub_pos.mpr hrx
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (x - r) * (ε' * g x * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_nonneg (le_of_lt h2) h1
        · intro x hx hxnot
          simp only [List.map_cons, List.prod_cons]
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 := hleft_pos x ⟨hx.1, hxr⟩
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (-(ε' * (-1 : ℝ) ^ S'.length)) * (r - x) * g x *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod)
                  = ε' * g x * ((x - r) * (1 * (S'.map (fun u => x - u)).prod)) := by ring
                _ = ε' * g x * ((x - r) * (((-1 : ℝ) ^ S'.length) ^ 2 *
                      (S'.map (fun u => x - u)).prod)) := by rw [hsq]
                _ = (-(ε' * (-1 : ℝ) ^ S'.length)) * (r - x) * g x *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_pos (mul_pos (mul_pos (neg_pos.mpr hneg_prod) (sub_pos.mpr hxr)) h2) h1
          · exact False.elim (hxnot List.mem_cons_self)
          · have h1 := hpos' x ⟨hrx, hx.2⟩ (fun hm => hxnot (List.mem_cons_of_mem _ hm))
            have h2 : 0 < x - r := sub_pos.mpr hrx
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (x - r) * (ε' * g x * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_pos h2 h1
    · -- On (a, r), g < 0. Compare sign of -(ε' * (-1)^S'.length)
      by_cases hsame : ε' * (-1 : ℝ) ^ S'.length < 0
      · refine ⟨S', ε', hε', Nat.le_succ_of_le hlen',
          fun u hu => List.mem_cons_of_mem _ (hsub' u hu), ?_, ?_⟩
        · intro x hx
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 : 0 < -g x := neg_pos.mpr (hleft_neg x ⟨hx.1, hxr⟩)
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * (S'.map (fun u => x - u)).prod =
                (-(ε' * (-1 : ℝ) ^ S'.length)) * (-g x) *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * (S'.map (fun u => x - u)).prod
                  = ε' * g x * (1 * (S'.map (fun u => x - u)).prod) := by ring
                _ = ε' * g x * (((-1 : ℝ) ^ S'.length) ^ 2 * (S'.map (fun u => x - u)).prod) := by
                    rw [hsq]
                _ = (-(ε' * (-1 : ℝ) ^ S'.length)) * (-g x) *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact le_of_lt (mul_pos (mul_pos (neg_pos.mpr hsame) h2) h1)
          · rw [hgr x List.mem_cons_self]; simp
          · exact hnn' x ⟨hrx, hx.2⟩
        · intro x hx hxnot
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 : 0 < -g x := neg_pos.mpr (hleft_neg x ⟨hx.1, hxr⟩)
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * (S'.map (fun u => x - u)).prod =
                (-(ε' * (-1 : ℝ) ^ S'.length)) * (-g x) *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * (S'.map (fun u => x - u)).prod
                  = ε' * g x * (1 * (S'.map (fun u => x - u)).prod) := by ring
                _ = ε' * g x * (((-1 : ℝ) ^ S'.length) ^ 2 * (S'.map (fun u => x - u)).prod) := by
                    rw [hsq]
                _ = (-(ε' * (-1 : ℝ) ^ S'.length)) * (-g x) *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_pos (mul_pos (neg_pos.mpr hsame) h2) h1
          · exact False.elim (hxnot List.mem_cons_self)
          · exact hpos' x ⟨hrx, hx.2⟩ (fun hm => hxnot (List.mem_cons_of_mem _ hm))
      · have hpos_prod : 0 < ε' * (-1 : ℝ) ^ S'.length := by
          have hne : ε' * (-1 : ℝ) ^ S'.length ≠ 0 := by
            rcases hε' with rfl | rfl <;> simp
          exact lt_of_le_of_ne (not_lt.mp hsame) (Ne.symm hne)
        refine ⟨r :: S', ε', hε', Nat.succ_le_succ hlen', ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub' u hu')
        · intro x hx
          simp only [List.map_cons, List.prod_cons]
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 : 0 < -g x := neg_pos.mpr (hleft_neg x ⟨hx.1, hxr⟩)
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (ε' * (-1 : ℝ) ^ S'.length) * (r - x) * (-g x) *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod)
                  = ε' * g x * ((x - r) * (1 * (S'.map (fun u => x - u)).prod)) := by ring
                _ = ε' * g x * ((x - r) * (((-1 : ℝ) ^ S'.length) ^ 2 *
                      (S'.map (fun u => x - u)).prod)) := by rw [hsq]
                _ = (ε' * (-1 : ℝ) ^ S'.length) * (r - x) * (-g x) *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact le_of_lt (mul_pos (mul_pos (mul_pos hpos_prod (sub_pos.mpr hxr)) h2) h1)
          · simp
          · have h1 := hnn' x ⟨hrx, hx.2⟩
            have h2 : 0 < x - r := sub_pos.mpr hrx
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (x - r) * (ε' * g x * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_nonneg (le_of_lt h2) h1
        · intro x hx hxnot
          simp only [List.map_cons, List.prod_cons]
          rcases lt_trichotomy x r with hxr | rfl | hrx
          · have h1 := hprod_sign x ⟨hx.1, hxr⟩
            have h2 : 0 < -g x := neg_pos.mpr (hleft_neg x ⟨hx.1, hxr⟩)
            have hsq : ((-1 : ℝ) ^ S'.length) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; simp
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (ε' * (-1 : ℝ) ^ S'.length) * (r - x) * (-g x) *
                  ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by
              calc ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod)
                  = ε' * g x * ((x - r) * (1 * (S'.map (fun u => x - u)).prod)) := by ring
                _ = ε' * g x * ((x - r) * (((-1 : ℝ) ^ S'.length) ^ 2 *
                      (S'.map (fun u => x - u)).prod)) := by rw [hsq]
                _ = (ε' * (-1 : ℝ) ^ S'.length) * (r - x) * (-g x) *
                    ((-1 : ℝ) ^ S'.length * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_pos (mul_pos (mul_pos hpos_prod (sub_pos.mpr hxr)) h2) h1
          · exact False.elim (hxnot List.mem_cons_self)
          · have h1 := hpos' x ⟨hrx, hx.2⟩ (fun hm => hxnot (List.mem_cons_of_mem _ hm))
            have h2 : 0 < x - r := sub_pos.mpr hrx
            have hval : ε' * g x * ((x - r) * (S'.map (fun u => x - u)).prod) =
                (x - r) * (ε' * g x * (S'.map (fun u => x - u)).prod) := by ring
            rw [hval]
            exact mul_pos h2 h1

private noncomputable def prodPoly (S : List ℝ) : Polynomial ℝ :=
  (S.map (fun r => Polynomial.X - Polynomial.C r)).prod

private lemma prodPoly_eval (S : List ℝ) (x : ℝ) :
    (prodPoly S).eval x = (S.map (fun r => x - r)).prod := by
  induction S with
  | nil => simp [prodPoly]
  | cons r T ih =>
    simp only [prodPoly, List.map_cons, List.prod_cons, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← prodPoly, ih]

private lemma prodPoly_monic (S : List ℝ) : (prodPoly S).Monic := by
  induction S with
  | nil => simp [prodPoly]
  | cons r T ih =>
    simp only [prodPoly, List.map_cons, List.prod_cons]
    exact (Polynomial.monic_X_sub_C r).mul ih

private lemma prodPoly_natDegree (S : List ℝ) : (prodPoly S).natDegree = S.length := by
  induction S with
  | nil => simp [prodPoly]
  | cons r T ih =>
    have hmul : prodPoly (r :: T) = (Polynomial.X - Polynomial.C r) * prodPoly T := by
      simp [prodPoly]
    rw [hmul, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero (prodPoly_monic T).ne_zero,
      Polynomial.natDegree_X_sub_C, ih, List.length_cons]
    omega

private lemma prodPoly_coeff_length (S : List ℝ) : (prodPoly S).coeff S.length = 1 := by
  rw [← prodPoly_natDegree S]
  exact (prodPoly_monic S).leadingCoeff

private lemma prodPoly_coeff_pred (S : List ℝ) (h : 1 ≤ S.length) :
    (prodPoly S).coeff (S.length - 1) = -S.sum := by
  induction S with
  | nil => simp at h
  | cons r T ih =>
    have hmul : prodPoly (r :: T) = (Polynomial.X - Polynomial.C r) * prodPoly T := by
      simp [prodPoly]
    cases T with
    | nil =>
      simp [prodPoly]
    | cons r2 T2 =>
      let U := r2 :: T2
      have hlen : (r :: U).length - 1 = T2.length + 1 := by simp [U]
      have hUlen : U.length = T2.length + 1 := by simp [U]
      change (prodPoly (r :: U)).coeff ((r :: U).length - 1) = -(r :: U).sum
      rw [hlen, hmul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have h1 : (prodPoly U).coeff T2.length = -U.sum := by
        simpa [U] using ih (by simp)
      have h2 : (prodPoly U).coeff (T2.length + 1) = 1 := by
        rw [← hUlen]; exact prodPoly_coeff_length U
      rw [h1, h2]
      simp only [U, List.sum_cons]
      ring

private lemma prodPoly_coeff_sub_two (S : List ℝ) (h : 2 ≤ S.length) :
    2 * (prodPoly S).coeff (S.length - 2) = S.sum ^ 2 - (S.map (fun r => r ^ 2)).sum := by
  induction S with
  | nil => simp at h
  | cons r T ih =>
    cases T with
    | nil => simp at h
    | cons r2 T2 =>
      cases T2 with
      | nil =>
        simp only [prodPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
        have hcalc : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C r2)).coeff 0 =
            r * r2 := by
          simp [Polynomial.coeff_zero_eq_eval_zero]
        change 2 * ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C r2)).coeff 0 =
          (r + (r2 + 0)) ^ 2 - (r ^ 2 + (r2 ^ 2 + 0))
        rw [hcalc]
        ring
      | cons r3 T3 =>
        let U := r2 :: r3 :: T3
        have hU2 : 2 ≤ U.length := by simp [U]
        have hU1 : 1 ≤ U.length := by omega
        have hlen_eq : (r :: U).length - 2 = T3.length + 1 := by simp [U]
        have hUpred : U.length - 1 = T3.length + 1 := by simp [U]
        have hUsub2 : U.length - 2 = T3.length := by simp [U]
        change 2 * (prodPoly (r :: U)).coeff ((r :: U).length - 2) =
          (r :: U).sum ^ 2 - ((r :: U).map (fun x => x ^ 2)).sum
        have hmul : prodPoly (r :: U) = (Polynomial.X - Polynomial.C r) * prodPoly U := by
          simp [prodPoly]
        rw [hlen_eq, hmul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul]
        have hpred : (prodPoly U).coeff (T3.length + 1) = -U.sum := by
          rw [← hUpred]; exact prodPoly_coeff_pred U hU1
        have hsub2 : 2 * (prodPoly U).coeff T3.length =
            U.sum ^ 2 - (U.map (fun r => r ^ 2)).sum := by
          rw [← hUsub2]; exact ih hU2
        rw [hpred]
        simp only [List.sum_cons, List.map_cons]
        linarith

private lemma iteratedDeriv_poly_eval (P : Polynomial ℝ) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun t => P.eval t) x = (Polynomial.derivative^[n] P).eval x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t => P.eval t) =
        fun t => (Polynomial.derivative^[n] P).eval t := by
      funext t; exact ih t
    rw [hfun, Polynomial.deriv, Function.iterate_succ_apply']

private lemma contDiff_poly_eval (P : Polynomial ℝ) : ∀ m : ℕ, ContDiff ℝ m (fun t => P.eval t) := by
  intro m
  have heq : (fun t => P.eval t) = fun t => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k := by
    funext t
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp [Polynomial.eval_finsetSum]
  rw [heq]
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

private lemma iterate_derivative_C_mul_X_pow (a : ℝ) (k n : ℕ) :
    Polynomial.derivative^[n] (Polynomial.C a * Polynomial.X ^ k) =
      Polynomial.C (a * (k.descFactorial n : ℝ)) * Polynomial.X ^ (k - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow]
    by_cases hkn : k ≤ n
    · have hsub : k - n = 0 := Nat.sub_eq_zero_of_le hkn
      have hdesc : k.descFactorial (n + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hsub, hdesc]; simp
    · have hlt : n < k := Nat.lt_of_not_ge hkn
      have hsub : k - n - 1 = k - (n + 1) := by omega
      rw [hsub, Nat.descFactorial_succ]
      push_cast
      simp only [Polynomial.C_mul]
      ring

private lemma iterate_derivative_of_monic_degree (Q : Polynomial ℝ) (n : ℕ)
    (hmon : Q.Monic) (hdeg : Q.natDegree = n) :
    Polynomial.derivative^[n] Q = Polynomial.C (n.factorial : ℝ) := by
  have hsum : Q = ∑ k ∈ Finset.range (n + 1), Polynomial.C (Q.coeff k) * Polynomial.X ^ k := by
    rw [← hdeg]
    exact Q.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hsum]
  rw [Polynomial.iterate_derivative_sum, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range n,
      Polynomial.derivative^[n] (Polynomial.C (Q.coeff k) * Polynomial.X ^ k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [iterate_derivative_C_mul_X_pow]
    have hlt : k < n := Finset.mem_range.mp hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp
  rw [hlow, zero_add, iterate_derivative_C_mul_X_pow, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_self]
  have hcn : Q.coeff n = 1 := by
    rw [← hdeg]; exact hmon.leadingCoeff
  rw [hcn, one_mul]

private lemma iterate_derivative_mul_one_sub_sq (Q : Polynomial ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hmon : Q.Monic) (hdeg : Q.natDegree = n) (x : ℝ) :
    (Polynomial.derivative^[n] ((1 - Polynomial.X ^ 2) * Q)).eval x =
      (n.factorial : ℝ) *
        ((1 - Q.coeff (n - 2)) - (n + 1 : ℝ) * Q.coeff (n - 1) * x -
          ((n + 2 : ℝ) * (n + 1 : ℝ) / 2) * x ^ 2) := by
  let P := (1 - Polynomial.X ^ 2) * Q
  have hPdeg : P.natDegree < n + 3 := by
    have h1 : ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree ≤ 2 := by
      compute_degree!
    have h2 : P.natDegree ≤ ((1 : Polynomial ℝ) - Polynomial.X ^ 2).natDegree + Q.natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hsum : P = ∑ k ∈ Finset.range (n + 3), Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    P.as_sum_range_C_mul_X_pow' hPdeg
  have hderivP : Polynomial.derivative^[n] P =
      Polynomial.C (P.coeff n * (n.descFactorial n : ℝ)) * Polynomial.X ^ 0 +
      Polynomial.C (P.coeff (n + 1) * ((n + 1).descFactorial n : ℝ)) * Polynomial.X ^ 1 +
      Polynomial.C (P.coeff (n + 2) * ((n + 2).descFactorial n : ℝ)) * Polynomial.X ^ 2 := by
    conv_lhs => rw [hsum]
    rw [Polynomial.iterate_derivative_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hlow : ∑ k ∈ Finset.range n,
        Polynomial.derivative^[n] (Polynomial.C (P.coeff k) * Polynomial.X ^ k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [iterate_derivative_C_mul_X_pow]
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)]
      simp
    rw [hlow, zero_add, iterate_derivative_C_mul_X_pow, iterate_derivative_C_mul_X_pow,
      iterate_derivative_C_mul_X_pow]
    have h0 : n - n = 0 := by omega
    have h1 : n + 1 - n = 1 := by omega
    have h2 : n + 2 - n = 2 := by omega
    rw [h0, h1, h2]
  have hPcoeff : ∀ k, P.coeff k = Q.coeff k - (if 2 ≤ k then Q.coeff (k - 2) else 0) := by
    intro k
    change ((1 - Polynomial.X ^ 2) * Q).coeff k = _
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  have hcn : Q.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  have hcn1 : Q.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcn2 : Q.coeff (n + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hPn : P.coeff n = 1 - Q.coeff (n - 2) := by
    rw [hPcoeff n, if_pos (by omega), hcn]
  have hPn1 : P.coeff (n + 1) = -Q.coeff (n - 1) := by
    rw [hPcoeff (n + 1), if_pos (by omega), hcn1]
    have : n + 1 - 2 = n - 1 := by omega
    rw [this]; ring
  have hPn2 : P.coeff (n + 2) = -1 := by
    rw [hPcoeff (n + 2), if_pos (by omega), hcn2]
    have : n + 2 - 2 = n := by omega
    rw [this, hcn]; ring
  have hd0 : (n.descFactorial n : ℝ) = (n.factorial : ℝ) := by
    rw [Nat.descFactorial_self]
  have hd1 : ((n + 1).descFactorial n : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    have h1 : (n + 1).factorial = (n + 1).descFactorial n := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_succ]
      simp
    have h2 : (n + 1).descFactorial n = (n + 1) * n.factorial := by
      rw [← h1, Nat.factorial_succ]
    exact_mod_cast h2
  have hd2 : ((n + 2).descFactorial n : ℝ) = ((n + 2 : ℝ) * (n + 1 : ℝ) / 2) * (n.factorial : ℝ) := by
    have h1 : (n + 2).factorial = 2 * (n + 2).descFactorial n := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hs1 : n + 2 - (n + 1) = 1 := by omega
      have hs2 : n + 2 - n = 2 := by omega
      rw [hs1, hs2, one_mul]
    have h2 : ((n + 2).descFactorial n : ℝ) * 2 = ((n + 2 : ℝ) * (n + 1 : ℝ)) * (n.factorial : ℝ) := by
      have h3 : (n + 2).descFactorial n * 2 = (n + 2) * (n + 1) * n.factorial := by
        rw [mul_comm, ← h1, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
      exact_mod_cast h3
    linarith
  change (Polynomial.derivative^[n] P).eval x = _
  rw [hderivP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, pow_zero, mul_one, pow_one]
  rw [hPn, hPn1, hPn2, hd0, hd1, hd2]
  ring

private lemma sum_sq_le_length (S : List ℝ) (h : ∀ r ∈ S, r ∈ Set.Ioo (-1 : ℝ) 1) :
    (S.map (fun r => r ^ 2)).sum ≤ (S.length : ℝ) := by
  induction S with
  | nil => simp
  | cons r T ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hr := h r List.mem_cons_self
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hT := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    linarith

private lemma integral_pos_of_continuous_nonneg {h : ℝ → ℝ} (hcont : Continuous h)
    (hnn : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ h x)
    (x0 : ℝ) (hx0 : x0 ∈ Set.Ioo (-1 : ℝ) 1) (hpos : 0 < h x0) :
    0 < ∫ x in (-1 : ℝ)..1, h x := by
  have h0_seq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    exact h.congr (fun n => by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring)
  have hnn_Icc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · have ht1 : Filter.Tendsto (fun n : ℕ => (-1 : ℝ) + 1 / ((n : ℝ) + 2))
          Filter.atTop (nhds (-1)) := by
        simpa using tendsto_const_nhds.add h0_seq
      have ht2 := (hcont.tendsto (-1)).comp ht1
      exact ge_of_tendsto' ht2 (fun n => by
        apply hnn
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hn2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        exact ⟨by linarith, by linarith⟩)
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · have ht1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub h0_seq
        have ht2 := (hcont.tendsto 1).comp ht1
        exact ge_of_tendsto' ht2 (fun n => by
          apply hnn
          have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hn2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          exact ⟨by linarith, by linarith⟩)
      · exact hnn x ⟨h1, h2⟩
  exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    hcont.continuousOn (fun x hx => hnn_Icc x ⟨le_of_lt hx.1, hx.2⟩)
    ⟨x0, ⟨le_of_lt hx0.1, le_of_lt hx0.2⟩, hpos⟩

private lemma exists_n_zeros_of_pos {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hf0 : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → f x = 0)
    (hfpos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < f x) :
    ∃ (n : ℕ) (s : Finset ℝ), s.card = n + 1 ∧
      ∀ x ∈ s, x ∈ Set.Ioo (-1 : ℝ) 1 ∧ iteratedDeriv n f x = 0 := by
  by_contra hno
  -- Every derivative f^(n) has a finite set of zeros of cardinality <= n in (-1, 1)
  have hfin_zeros : ∀ n : ℕ, ∃ Z : Finset ℝ, Z.card ≤ n ∧
      (∀ x ∈ Z, x ∈ Set.Ioo (-1 : ℝ) 1 ∧ iteratedDeriv n f x = 0) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, iteratedDeriv n f x = 0 → x ∈ Z) := by
    intro n
    let A : Set ℝ := {x ∈ Set.Ioo (-1 : ℝ) 1 | iteratedDeriv n f x = 0}
    have hAfin : A.Finite := by
      by_contra hinf
      have hinf' : A.Infinite := hinf
      rcases hinf'.exists_subset_card_eq (n + 1) with ⟨s, hsA, hcard⟩
      exact hno ⟨n, s, hcard, fun x hx => hsA hx⟩
    refine ⟨hAfin.toFinset, ?_, ?_, ?_⟩
    · by_contra hgt
      have hge : n + 1 ≤ hAfin.toFinset.card := by omega
      rcases Finset.exists_subset_card_eq hge with ⟨s, hs, hcard⟩
      exact hno ⟨n, s, hcard, fun x hx => (Set.Finite.mem_toFinset hAfin).mp (hs hx)⟩
    · intro x hx
      exact (Set.Finite.mem_toFinset hAfin).mp hx
    · intro x hx hfx
      exact (Set.Finite.mem_toFinset hAfin).mpr ⟨hx, hfx⟩
  -- Moments of f on (-1, 1)
  have hf_cont : Continuous f := (hf 0).continuous
  let I0 : ℝ := ∫ x in (-1 : ℝ)..1, f x
  let I1 : ℝ := ∫ x in (-1 : ℝ)..1, x * f x
  let I2 : ℝ := ∫ x in (-1 : ℝ)..1, x ^ 2 * f x
  have hI0_pos : 0 < I0 :=
    integral_pos_of_continuous_nonneg hf_cont (fun x hx => le_of_lt (hfpos x hx))
      0 (by norm_num) (hfpos 0 (by norm_num))
  have hI2_nn : 0 ≤ I2 := by
    apply intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1)
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · rw [hf0 (-1) (by simp)]; simp
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · rw [hf0 1 (by simp)]; simp
      · exact mul_nonneg (sq_nonneg x) (le_of_lt (hfpos x ⟨h1, h2⟩))
  -- Strict variance: D = I0 * I2 - I1^2 > 0
  let μ : ℝ := I1 / I0
  have hvar_pos : 0 < ∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * f x := by
    have hcont_v : Continuous (fun x => (x - μ) ^ 2 * f x) :=
      ((continuous_id.sub continuous_const).pow 2).mul hf_cont
    by_cases hμ0 : μ = 0
    · exact integral_pos_of_continuous_nonneg hcont_v
        (fun x hx => mul_nonneg (sq_nonneg _) (le_of_lt (hfpos x hx)))
        (1 / 2) (by norm_num) (mul_pos (by rw [hμ0]; norm_num) (hfpos (1 / 2) (by norm_num)))
    · exact integral_pos_of_continuous_nonneg hcont_v
        (fun x hx => mul_nonneg (sq_nonneg _) (le_of_lt (hfpos x hx)))
        0 (by norm_num) (mul_pos (by positivity) (hfpos 0 (by norm_num)))
  have hvar_eq : ∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * f x = I2 - 2 * μ * I1 + μ ^ 2 * I0 := by
    have hexp : (fun x : ℝ => (x - μ) ^ 2 * f x) =
        fun x => (x ^ 2 * f x - (2 * μ) * (x * f x)) + μ ^ 2 * f x := by
      funext x; ring
    rw [hexp]
    have hi0 : IntervalIntegrable f MeasureTheory.volume (-1) 1 := hf_cont.intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun x => x * f x) MeasureTheory.volume (-1) 1 :=
      (continuous_id.mul hf_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => x ^ 2 * f x) MeasureTheory.volume (-1) 1 :=
      ((continuous_id.pow 2).mul hf_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * μ))) (hi0.const_mul (μ ^ 2)),
      intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let D : ℝ := I0 * I2 - I1 ^ 2
  have hD_pos : 0 < D := by
    have h1 : 0 < I0 * (I2 - 2 * μ * I1 + μ ^ 2 * I0) := mul_pos hI0_pos (hvar_eq ▸ hvar_pos)
    have h2 : I0 * (I2 - 2 * μ * I1 + μ ^ 2 * I0) = D := by
      dsimp only [μ, D]
      field_simp [ne_of_gt hI0_pos]
      ring
    linarith
  -- Choose n >= 2 large enough that (n + 2) * I0^2 < (n + 1)^2 * D
  let n : ℕ := Nat.ceil (2 * I0 ^ 2 / D) + 2
  have hn2 : 2 ≤ n := by omega
  have hn_bound : ((n : ℝ) + 2) * I0 ^ 2 < ((n : ℝ) + 1) ^ 2 * D := by
    have hceil : 2 * I0 ^ 2 / D ≤ (Nat.ceil (2 * I0 ^ 2 / D) : ℝ) := Nat.le_ceil _
    have hn1 : 2 * I0 ^ 2 / D < (n : ℝ) + 1 := by
      have : (n : ℝ) = (Nat.ceil (2 * I0 ^ 2 / D) : ℝ) + 2 := by
        dsimp only [n]; push_cast; rfl
      linarith
    have h1 : 2 * I0 ^ 2 < ((n : ℝ) + 1) * D := (div_lt_iff₀ hD_pos).mp hn1
    have h2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have h3 : ((n : ℝ) + 2) * I0 ^ 2 ≤ (2 * ((n : ℝ) + 1)) * I0 ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg I0)
    have h4 : (2 * ((n : ℝ) + 1)) * I0 ^ 2 = ((n : ℝ) + 1) * (2 * I0 ^ 2) := by ring
    have h5 : ((n : ℝ) + 1) * (2 * I0 ^ 2) < ((n : ℝ) + 1) * (((n : ℝ) + 1) * D) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    linarith [h3, h4, h5]
  -- Obtain the sign-change polynomial for f^(n)
  rcases hfin_zeros n with ⟨Z, hZcard, hZmem, hZall⟩
  let L : List ℝ := Z.sort (· ≤ ·)
  have hLnodup : L.Nodup := Z.sort_nodup (· ≤ ·)
  have hLsorted : L.Pairwise (· ≤ ·) := Z.pairwise_sort (· ≤ ·)
  have hLpair : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp hLsorted i j hi hj hij
    have hne : L[i] ≠ L[j] := by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      intro heq
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ := hinj heq
      have : i = j := congrArg Fin.val hfin
      omega
    exact lt_of_le_of_ne hle hne
  have hLlen : L.length = Z.card := Z.length_sort (· ≤ ·)
  have hLmem : ∀ r ∈ L, r ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun r hr => (hZmem r ((Z.mem_sort (· ≤ ·)).mp hr)).1
  have hLgr : ∀ r ∈ L, iteratedDeriv n f r = 0 :=
    fun r hr => (hZmem r ((Z.mem_sort (· ≤ ·)).mp hr)).2
  have hLzeros : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, iteratedDeriv n f x = 0 → x ∈ L :=
    fun x hx hfx => (Z.mem_sort (· ≤ ·)).mpr (hZall x hx hfx)
  have hg_cont : Continuous (iteratedDeriv n f) := (contDiff_iteratedDeriv_of_smooth hf n 0).continuous
  rcases exists_sign_poly hg_cont L (-1) 1 (by norm_num) hLpair hLmem hLgr hLzeros with
    ⟨S, ε, hε, hSlen, hSsub, hSnn, hSpos⟩
  let Q : Polynomial ℝ := prodPoly S
  have hQ_eval : ∀ x, Q.eval x = (S.map (fun r => x - r)).prod := prodPoly_eval S
  have hQ_cont : Continuous (fun x => Q.eval x) := (contDiff_poly_eval Q 0).continuous
  -- Pick a point x0 in (-1, 1) \ L so ε * f^(n)(x0) * Q(x0) > 0
  have hex_x0 : ∃ x0 ∈ Set.Ioo (-1 : ℝ) 1, x0 ∉ L := by
    have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    have hdiff : (Set.Ioo (-1 : ℝ) 1 \ ↑Z).Infinite := hinf.sdiff Z.finite_toSet
    rcases hdiff.nonempty with ⟨x0, hx0, hx0Z⟩
    exact ⟨x0, hx0, fun hmem => hx0Z ((Z.mem_sort (· ≤ ·)).mp hmem)⟩
  rcases hex_x0 with ⟨x0, hx0, hx0L⟩
  have hint_pos : 0 < ∫ x in (-1 : ℝ)..1, ε * iteratedDeriv n f x * Q.eval x := by
    apply integral_pos_of_continuous_nonneg
      (show Continuous (fun x => ε * iteratedDeriv n f x * Q.eval x) from
        (continuous_const.mul hg_cont).mul hQ_cont)
      (fun x hx => by rw [hQ_eval]; exact hSnn x hx)
      x0 hx0 (by rw [hQ_eval]; exact hSpos x0 hx0 hx0L)
  -- Integration by parts on ε * f^(n) * Q
  have hibp_Q : ∫ x in (-1 : ℝ)..1, ε * iteratedDeriv n f x * Q.eval x =
      ε * (-1 : ℝ) ^ n * ∫ x in (-1 : ℝ)..1, f x * (Polynomial.derivative^[n] Q).eval x := by
    have hrew : (fun x => ε * iteratedDeriv n f x * Q.eval x) =
        fun x => ε * (iteratedDeriv n f x * Q.eval x) := by funext x; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_iteratedDeriv_mul hf hf0 n (fun x => Q.eval x) (contDiff_poly_eval Q)]
    have hrew2 : (fun x => f x * iteratedDeriv n (fun t => Q.eval t) x) =
        fun x => f x * (Polynomial.derivative^[n] Q).eval x := by
      funext x; rw [iteratedDeriv_poly_eval]
    rw [hrew2]; ring
  -- Deduce S.length = n
  have hSlen_le : S.length ≤ n := le_trans hSlen (hLlen.symm ▸ hZcard)
  have hSlen_eq : S.length = n := by
    by_contra hne
    have hlt : Q.natDegree < n := by
      rw [prodPoly_natDegree S]; omega
    have hzero : Polynomial.derivative^[n] Q = 0 := Polynomial.iterate_derivative_eq_zero hlt
    rw [hzero] at hibp_Q
    simp at hibp_Q
    linarith
  -- Deduce ε * (-1)^n = 1
  have hε_sign : ε * (-1 : ℝ) ^ n = 1 := by
    have hderivQ := iterate_derivative_of_monic_degree Q n (prodPoly_monic S)
      (by rw [prodPoly_natDegree S, hSlen_eq])
    rw [hderivQ] at hibp_Q
    simp only [Polynomial.eval_C] at hibp_Q
    have hmul : ∫ x in (-1 : ℝ)..1, f x * (n.factorial : ℝ) = (n.factorial : ℝ) * I0 := by
      have : (fun x => f x * (n.factorial : ℝ)) = fun x => (n.factorial : ℝ) * f x := by
        funext x; ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [hmul] at hibp_Q
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) * I0 := mul_pos (by positivity) hI0_pos
    have hpos_sgn : 0 < ε * (-1 : ℝ) ^ n := by nlinarith
    have hpm : ε * (-1 : ℝ) ^ n = 1 ∨ ε * (-1 : ℝ) ^ n = -1 := by
      rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ n with h1 | h1 <;> rw [h1] <;> norm_num
    rcases hpm with h1 | h1
    · exact h1
    · linarith
  -- Nonnegativity of ∫ (1 - x^2) * ε * f^(n)(x) * Q(x) dx
  let P : Polynomial ℝ := (1 - Polynomial.X ^ 2) * Q
  have hP_int_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ε * iteratedDeriv n f x * P.eval x := by
    apply intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1)
    intro x hx
    have hPeval : P.eval x = (1 - x ^ 2) * Q.eval x := by
      simp [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
    rw [hPeval]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · rw [iteratedDeriv_neg_one hf hf0 n]; simp
    · rcases eq_or_lt_of_le hx.2 with rfl | h2
      · rw [iteratedDeriv_one hf hf0 n]; simp
      · have hnn := hSnn x ⟨h1, h2⟩
        rw [← hQ_eval x] at hnn
        have : ε * iteratedDeriv n f x * ((1 - x ^ 2) * Q.eval x) =
            (1 - x ^ 2) * (ε * iteratedDeriv n f x * Q.eval x) := by ring
        rw [this]
        exact mul_nonneg h1x hnn
  -- Integration by parts on P
  have hibp_P : ∫ x in (-1 : ℝ)..1, ε * iteratedDeriv n f x * P.eval x =
      ∫ x in (-1 : ℝ)..1, f x * (Polynomial.derivative^[n] P).eval x := by
    have hrew : (fun x => ε * iteratedDeriv n f x * P.eval x) =
        fun x => ε * (iteratedDeriv n f x * P.eval x) := by funext x; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_iteratedDeriv_mul hf hf0 n (fun x => P.eval x) (contDiff_poly_eval P)]
    have hrew2 : (fun x => f x * iteratedDeriv n (fun t => P.eval t) x) =
        fun x => f x * (Polynomial.derivative^[n] P).eval x := by
      funext x; rw [iteratedDeriv_poly_eval]
    rw [hrew2, ← mul_assoc, hε_sign, one_mul]
  -- Evaluate the integral explicitly using iterate_derivative_mul_one_sub_sq
  let s1 : ℝ := S.sum
  let s2 : ℝ := Q.coeff (n - 2)
  have hQ_c1 : Q.coeff (n - 1) = -s1 := by
    simpa [Q, s1, hSlen_eq] using prodPoly_coeff_pred S (by omega)
  have hQ_c2 : 2 * s2 = s1 ^ 2 - (S.map (fun r => r ^ 2)).sum := by
    simpa [Q, s1, s2, hSlen_eq] using prodPoly_coeff_sub_two S (by omega)
  have hS_sq : (S.map (fun r => r ^ 2)).sum ≤ (n : ℝ) := by
    rw [← hSlen_eq]
    exact sum_sq_le_length S (fun r hr => hLmem r (hSsub r hr))
  have hs2_lb : s1 ^ 2 - (n : ℝ) ≤ 2 * s2 := by linarith
  have hP_eval_deriv : ∀ x, f x * (Polynomial.derivative^[n] P).eval x =
      (n.factorial : ℝ) *
        ((1 - s2) * f x + ((n : ℝ) + 1) * s1 * (x * f x) -
          (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * (x ^ 2 * f x)) := by
    intro x
    rw [iterate_derivative_mul_one_sub_sq Q n hn2 (prodPoly_monic S)
      (by rw [prodPoly_natDegree S, hSlen_eq]) x, hQ_c1]
    change f x * ((n.factorial : ℝ) *
      ((1 - s2) - ((n : ℝ) + 1) * -s1 * x - (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * x ^ 2)) = _
    ring
  have hi0 : IntervalIntegrable f MeasureTheory.volume (-1) 1 := hf_cont.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun x => x * f x) MeasureTheory.volume (-1) 1 :=
    (continuous_id.mul hf_cont).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => x ^ 2 * f x) MeasureTheory.volume (-1) 1 :=
    ((continuous_id.pow 2).mul hf_cont).intervalIntegrable _ _
  have hint_P_eq : ∫ x in (-1 : ℝ)..1, f x * (Polynomial.derivative^[n] P).eval x =
      (n.factorial : ℝ) *
        ((1 - s2) * I0 + ((n : ℝ) + 1) * s1 * I1 -
          (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * I2) := by
    simp_rw [hP_eval_deriv]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((hi0.const_mul (1 - s2)).add (hi1.const_mul (((n : ℝ) + 1) * s1)))
        (hi2.const_mul (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2)),
      intervalIntegral.integral_add (hi0.const_mul (1 - s2)) (hi1.const_mul (((n : ℝ) + 1) * s1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hquad_nn : 0 ≤ (1 - s2) * I0 + ((n : ℝ) + 1) * s1 * I1 -
      (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * I2 := by
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    nlinarith [hP_int_nn, hibp_P, hint_P_eq]
  -- Complete the square to contradict hn_bound
  have hcs : 0 ≤ ((n : ℝ) + 2) * I0 ^ 2 - ((n : ℝ) + 1) ^ 2 * D := by
    have hmul2 : 0 ≤ 2 * I0 * ((1 - s2) * I0 + ((n : ℝ) + 1) * s1 * I1 -
        (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * I2) :=
      mul_nonneg (by positivity) hquad_nn
    have h1 : 2 * (1 - s2) ≤ 2 + (n : ℝ) - s1 ^ 2 := by linarith
    have h2 : 2 * I0 ^ 2 * (1 - s2) ≤ I0 ^ 2 * (2 + (n : ℝ) - s1 ^ 2) := by
      have : 2 * I0 ^ 2 * (1 - s2) = I0 ^ 2 * (2 * (1 - s2)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg I0)
    have hsq_nn : 0 ≤ (s1 * I0 - ((n : ℝ) + 1) * I1) ^ 2 := sq_nonneg _
    have hI0I2_nn : 0 ≤ ((n : ℝ) + 1) * I0 * I2 := by positivity
    dsimp only [D]
    nlinarith [hmul2, h2, hsq_nn, hI0I2_nn]
  linarith

end MO157475

theorem OMA.solution : type_of% @OMA.S_mo_157475.main := by
  intro f hf hf0
  by_cases h0 : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, f x = 0
  · rcases h0 with ⟨x, hx, hfx⟩
    exact ⟨0, {x}, by simp, fun y hy => by
      simp only [Finset.mem_singleton] at hy
      subst hy
      exact ⟨hx, by simpa using hfx⟩⟩
  · push Not at h0
    rcases MO157475.constant_sign_on_Ioo (hf 0).continuous (by norm_num) h0 with hpos | hneg
    · exact MO157475.exists_n_zeros_of_pos hf hf0 hpos
    · have hf_neg : ∀ m : ℕ, ContDiff ℝ m (fun x => -f x) := fun m => (hf m).neg
      have hf0_neg : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → -f x = 0 := fun x hx => by
        simp [hf0 x hx]
      have hpos_neg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < -f x := fun x hx => neg_pos.mpr (hneg x hx)
      rcases MO157475.exists_n_zeros_of_pos hf_neg hf0_neg hpos_neg with ⟨n, s, hcard, hs⟩
      refine ⟨n, s, hcard, fun x hx => ⟨(hs x hx).1, ?_⟩⟩
      have h1 := (hs x hx).2
      rw [show (fun x => -f x) = -f from rfl, iteratedDeriv_neg] at h1
      simpa using h1
