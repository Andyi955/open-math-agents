import OMAStatements.S_mo_366734
import Mathlib

/-!
Proof of MathOverflow #366734: for every `n ≥ 1`, there is no continuous map
`f : stdSimplex ℝ (Fin (n + 1)) → simplexBoundary n` mapping every face into itself.

Outline:
1. Elementary combinatorial proof of Sperner's lemma on the `(m + 1)`-subdivided Kuhn
   triangulation of the standard `n`-simplex via double counting of `(0, ..., n - 1)`-doors
   and a fixed-point-free involution on interior doors.
2. Standard compactness/limit argument deducing Brouwer's fixed-point theorem on
   `stdSimplex ℝ (Fin (n + 1))` from Sperner's lemma.
3. Composing a hypothetical face-preserving map `f : Δ_n → ∂Δ_n` with a cyclic coordinate
   shift yields a fixed-point-free continuous self-map of `Δ_n`, contradiction.
-/

namespace Mo366734Proof

/-! ### Part 1: Combinatorial Parity Helpers -/

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ a ∈ s, f a ∈ s)
    (hinv : ∀ a ∈ s, f (f a) = a)
    (hne : ∀ a ∈ s, f a ≠ a) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      have hfa : f a ∈ s := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let s' : Finset α := (s.erase a).erase (f a)
      have hfa_mem : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
      have hcard1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_mem
      have hcard2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
      have hcard : s.card = s'.card + 2 := by omega
      have hs'_lt : s'.card < k := by omega
      have hmem' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 : x ≠ f a ∧ x ∈ s.erase a := Finset.mem_erase.mp hx
        have hx2 : x ≠ a ∧ x ∈ s := Finset.mem_erase.mp hx1.2
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
        · intro hfx
          have := congrArg f hfx
          rw [hinv x hx2.2, hinv a ha] at this
          exact hx2.1 this
        · intro hfx
          have := congrArg f hfx
          rw [hinv x hx2.2] at this
          exact hx1.1 this
      have hinv' : ∀ x ∈ s', f (f x) = x := fun x hx =>
        hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hne' : ∀ x ∈ s', f x ≠ x := fun x hx =>
        hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      obtain ⟨r, hr⟩ := ih s'.card hs'_lt s' hmem' hinv' hne' rfl
      exact ⟨r + 1, by omega⟩
    · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨0, rfl⟩

private def isDoor {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (j : Fin (n + 1)) : Prop :=
  ∀ c : Fin n, ∃ k : Fin (n + 1), k ≠ j ∧ f k = c.castSucc

private instance {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) : DecidablePred (isDoor f) :=
  fun _ => inferInstanceAs (Decidable (∀ c : Fin n, ∃ k : Fin (n + 1), k ≠ _ ∧ f k = c.castSucc))

private lemma card_doors_mod_two {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    (Finset.univ.filter (isDoor f)).card % 2 = if Function.Surjective f then 1 else 0 := by
  by_cases hsurj : Function.Surjective f
  · rw [if_pos hsurj]
    have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
    obtain ⟨j₀, hj₀⟩ := hsurj (Fin.last n)
    have hfilt : Finset.univ.filter (isDoor f) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        have hfl : f j ≠ Fin.last n := by
          intro h
          exact hne (hinj (h.trans hj₀.symm))
        have hlt : (f j).1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (f j).2)
          (fun h => hfl (Fin.ext h))
        obtain ⟨k, hkj, hfk⟩ := hdoor ⟨(f j).1, hlt⟩
        have hfk' : f k = f j := by
          rw [hfk]
          exact Fin.ext rfl
        exact hkj (hinj hfk')
      · rintro rfl c
        obtain ⟨k, hfk⟩ := hsurj c.castSucc
        refine ⟨k, ?_, hfk⟩
        rintro rfl
        exact Fin.castSucc_ne_last c (hfk.symm.trans hj₀)
    rw [hfilt, Finset.card_singleton]
  · rw [if_neg hsurj]
    by_cases hcov : ∀ c : Fin n, ∃ k : Fin (n + 1), f k = c.castSucc
    · have hnolast : ∀ k : Fin (n + 1), f k ≠ Fin.last n := by
        intro k hk
        apply hsurj
        intro y
        refine Fin.lastCases ⟨k, hk⟩ (fun c => hcov c) y
      let g : Fin (n + 1) → Fin n := fun k =>
        ⟨(f k).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (f k).2)
          (fun h => hnolast k (Fin.ext h))⟩
      have hgf : ∀ k : Fin (n + 1), (g k).castSucc = f k := fun k => Fin.ext rfl
      have hgsurj : Function.Surjective g := by
        intro c
        obtain ⟨k, hk⟩ := hcov c
        refine ⟨k, Fin.ext ?_⟩
        simpa [g] using congrArg Fin.val hk
      have hgninj : ¬ Function.Injective g := by
        intro hinj
        have hle := Fintype.card_le_of_injective g hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hgninj
      push Not at hgninj
      obtain ⟨j₁, j₂, hgj, hjne⟩ := hgninj
      let fib : Fin n → Finset (Fin (n + 1)) := fun c => Finset.univ.filter (fun k => g k = c)
      have hfib_pos : ∀ c : Fin n, 1 ≤ (fib c).card := by
        intro c
        obtain ⟨k, hk⟩ := hgsurj c
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      have hfib_sum : ∑ c : Fin n, (fib c).card = n + 1 := by
        have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
          (fun k _ => Finset.mem_univ (g k))
        simpa [fib] using h.symm
      have hpair_sub : ({j₁, j₂} : Finset (Fin (n + 1))) ⊆ fib (g j₁) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj.symm⟩
      have hfib_ge2 : 2 ≤ (fib (g j₁)).card := by
        have := Finset.card_le_card hpair_sub
        rwa [Finset.card_pair hjne] at this
      have hsum_sub : ∑ c : Fin n, ((fib c).card - 1) = 1 := by
        have hadd : ∑ c : Fin n, ((fib c).card - 1) + ∑ _c : Fin n, 1 =
            ∑ c : Fin n, (fib c).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          have := hfib_pos c
          omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
        omega
      have hfib_other : ∀ c : Fin n, c ≠ g j₁ → (fib c).card = 1 := by
        intro c hc
        have hle : ((fib c).card - 1) + ((fib (g j₁)).card - 1) ≤
            ∑ x : Fin n, ((fib x).card - 1) := by
          have hsub : ({c, g j₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset (f := fun x => (fib x).card - 1) hsub
          rwa [Finset.sum_pair hc] at this
        have h1 := hfib_pos c
        omega
      have hfib_two : (fib (g j₁)).card = 2 := by
        have hle : (fib (g j₁)).card - 1 ≤ ∑ x : Fin n, ((fib x).card - 1) :=
          Finset.single_le_sum (f := fun x => (fib x).card - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (g j₁))
        omega
      have hfib_eq_pair : fib (g j₁) = {j₁, j₂} := by
        symm
        apply Finset.eq_of_subset_of_card_le hpair_sub
        rw [Finset.card_pair hjne, hfib_two]
      have hfilt : Finset.univ.filter (isDoor f) = {j₁, j₂} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          obtain ⟨k, hkj, hfk⟩ := hdoor (g j)
          have hgk : g k = g j := by
            apply Fin.ext
            have := congrArg Fin.val hfk
            simpa [g] using this
          by_contra hjnot
          push Not at hjnot
          have hgj_ne : g j ≠ g j₁ := by
            intro heq
            have hmem : j ∈ fib (g j₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
            rw [hfib_eq_pair] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact hjnot.1 rfl
            · exact hjnot.2 rfl
          have hcard1 := hfib_other (g j) hgj_ne
          have hsub2 : ({k, j} : Finset (Fin (n + 1))) ⊆ fib (g j) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hge2 := Finset.card_le_card hsub2
          rw [Finset.card_pair hkj, hcard1] at hge2
          omega
        · intro hj c
          rcases hj with rfl | rfl
          · by_cases hc : c = g j
            · exact ⟨j₂, hjne.symm, by rw [← hgf, ← hgj, hc]⟩
            · obtain ⟨k, hgk⟩ := hgsurj c
              refine ⟨k, ?_, by rw [← hgf, hgk]⟩
              rintro rfl
              exact hc hgk.symm
          · by_cases hc : c = g j₁
            · exact ⟨j₁, hjne, by rw [← hgf, hc]⟩
            · obtain ⟨k, hgk⟩ := hgsurj c
              refine ⟨k, ?_, by rw [← hgf, hgk]⟩
              rintro rfl
              exact hc (hgk.symm.trans hgj.symm)
      rw [hfilt, Finset.card_pair hjne]
    · push Not at hcov
      obtain ⟨c₀, hc₀⟩ := hcov
      have hfilt : Finset.univ.filter (isDoor f) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hdoor
        obtain ⟨k, _, hfk⟩ := hdoor c₀
        exact hc₀ k hfk
      rw [hfilt, Finset.card_empty]

/-! ### Part 2: Kuhn Triangulation of the Standard Simplex -/

private def IsValidKSimplex {n m : ℕ}
    (x : (Fin n → Fin (m + 1)) × Equiv.Perm (Fin n)) : Prop :=
  (∀ r₁ r₂ : Fin n, r₁ ≤ r₂ → x.1 r₁ ≤ x.1 r₂) ∧
  (∀ r₁ r₂ : Fin n, r₁ < r₂ → x.1 r₁ = x.1 r₂ → x.2.symm r₂ < x.2.symm r₁)

private instance {n m : ℕ} : DecidablePred (@IsValidKSimplex n m) :=
  fun x => inferInstanceAs (Decidable ((∀ r₁ r₂ : Fin n, r₁ ≤ r₂ → x.1 r₁ ≤ x.1 r₂) ∧
    (∀ r₁ r₂ : Fin n, r₁ < r₂ → x.1 r₁ = x.1 r₂ → x.2.symm r₂ < x.2.symm r₁)))

private abbrev KSimplex (n m : ℕ) :=
  {x : (Fin n → Fin (m + 1)) × Equiv.Perm (Fin n) // IsValidKSimplex x}

private def cumul {n m : ℕ} (S : KSimplex n m) (j : Fin (n + 1)) (r : Fin n) : ℕ :=
  (S.1.1 r).1 + if (S.1.2.symm r).1 < j.1 then 1 else 0

private lemma cumul_le {n m : ℕ} (S : KSimplex n m) (j : Fin (n + 1)) (r : Fin n) :
    cumul S j r ≤ m + 1 := by
  unfold cumul
  have hr : (S.1.1 r).1 ≤ m := Nat.lt_succ_iff.mp (S.1.1 r).2
  split_ifs <;> omega

private lemma cumul_mono {n m : ℕ} (S : KSimplex n m) (j : Fin (n + 1))
    {r₁ r₂ : Fin n} (h : r₁ ≤ r₂) : cumul S j r₁ ≤ cumul S j r₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have hp : (S.1.1 r₁).1 ≤ (S.1.1 r₂).1 := S.2.1 r₁ r₂ (le_of_lt hlt)
    unfold cumul
    rcases eq_or_lt_of_le hp with heq | hplt
    · have htie : (S.1.2.symm r₂).1 < (S.1.2.symm r₁).1 := S.2.2 r₁ r₂ hlt (Fin.ext heq)
      split_ifs <;> omega
    · split_ifs <;> omega

private def padCumul {n : ℕ} (m : ℕ) (u : Fin n → ℕ) (i : Fin (n + 2)) : ℕ :=
  if h0 : i.1 = 0 then 0
  else if h1 : i.1 ≤ n then u ⟨i.1 - 1, by omega⟩
  else m + 1

private lemma padCumul_mono {n : ℕ} (m : ℕ) (u : Fin n → ℕ)
    (hmono : ∀ r₁ r₂ : Fin n, r₁ ≤ r₂ → u r₁ ≤ u r₂)
    (hle : ∀ r : Fin n, u r ≤ m + 1)
    {i₁ i₂ : Fin (n + 2)} (h : i₁ ≤ i₂) : padCumul m u i₁ ≤ padCumul m u i₂ := by
  unfold padCumul
  split_ifs with h01 h11 h02 h12 h03 h13
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact hmono _ _ (by show i₁.1 - 1 ≤ i₂.1 - 1; exact Nat.sub_le_sub_right h 1)
  · exact hle _
  · omega
  · omega
  · exact le_rfl

private def bary {n : ℕ} (m : ℕ) (u : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  padCumul m u i.succ - padCumul m u i.castSucc

private lemma bary_zero {n : ℕ} (m : ℕ) (u : Fin (n + 1) → ℕ) :
    bary m u 0 = u 0 := by
  unfold bary padCumul
  have h1 : (0 : Fin (n + 2)).castSucc.1 = 0 := by simp
  have h2 : ¬ ((0 : Fin (n + 2)).succ.1 = 0) := by simp
  have h3 : (0 : Fin (n + 2)).succ.1 ≤ n + 1 := by simp
  simp only [h1, h2, h3, dite_false, dite_true, Nat.sub_zero]
  congr 1

private lemma sum_sub_telescope : ∀ {k : ℕ} (f : Fin (k + 1) → ℕ),
    (∀ i j : Fin (k + 1), i ≤ j → f i ≤ f j) →
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0
  | 0, f, _ => by simp
  | k + 1, f, hmono => by
    rw [Fin.sum_univ_castSucc]
    have hsub : ∀ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
        (f ∘ Fin.castSucc) i.succ - (f ∘ Fin.castSucc) i.castSucc := fun _ => rfl
    simp_rw [hsub]
    rw [sum_sub_telescope (f ∘ Fin.castSucc) (fun i j hij => hmono _ _ hij)]
    have hlast_eq : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    have hcast0 : (0 : Fin (k + 1)).castSucc = 0 := Fin.castSucc_zero
    have hcastL : (Fin.last (k + 1)).castSucc = (Fin.last k).castSucc.succ := by
      ext; simp
    have hsuccL : (Fin.last (k + 1)).succ = Fin.last (k + 2) := Fin.succ_last (k + 1)
    simp only [Function.comp_apply, hcast0]
    have hmid : (Fin.last k).castSucc = (Fin.last k).castSucc := rfl
    have heq1 : (Fin.last (k + 1)).castSucc = (Fin.last k).succ.castSucc := by ext; simp
    have h1 : f 0 ≤ f (Fin.last k).castSucc := hmono _ _ (Fin.zero_le _)
    have h2 : f (Fin.last k).castSucc ≤ f (Fin.last (k + 1)) := hmono _ _ (Fin.le_last _)
    have h3 : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := (Fin.succ_last k).symm
    have hterm : f (Fin.last k).succ - f (Fin.last k).castSucc =
        f (Fin.last (k + 1)) - f (Fin.last k).castSucc := by rw [hlast_eq]
    have hlast_term : f (Fin.last (k + 1)) - f (Fin.last k).castSucc +
        (f (Fin.last k).castSucc - f 0) = f (Fin.last (k + 1)) - f 0 := by omega
    have hterm2 : f (Fin.last k).castSucc - f 0 +
        (f (Fin.last k).succ - f (Fin.last k).castSucc) = f (Fin.last (k + 1)) - f 0 := by
      rw [hlast_eq]; omega
    exact hterm2

private lemma sum_bary {n m : ℕ} (u : Fin n → ℕ)
    (hmono : ∀ r₁ r₂ : Fin n, r₁ ≤ r₂ → u r₁ ≤ u r₂)
    (hle : ∀ r : Fin n, u r ≤ m + 1) :
    ∑ i : Fin (n + 1), bary m u i = m + 1 := by
  unfold bary
  rw [sum_sub_telescope (padCumul m u) (fun _ _ h => padCumul_mono m u hmono hle h)]
  have hlast : padCumul m u (Fin.last (n + 1)) = m + 1 := by
    unfold padCumul
    simp
  have hzero : padCumul m u 0 = 0 := by
    unfold padCumul
    simp
  rw [hlast, hzero, Nat.sub_zero]

private lemma sum_bary_cumul {n m : ℕ} (S : KSimplex n m) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), bary m (cumul S j) i = m + 1 :=
  sum_bary (cumul S j) (fun _ _ h => cumul_mono S j h) (cumul_le S j)

private lemma bary_diff_le_two {n m : ℕ} (S : KSimplex n m) (j₁ j₂ i : Fin (n + 1)) :
    |((bary m (cumul S j₁) i : ℝ) - (bary m (cumul S j₂) i : ℝ))| ≤ 2 := by
  have hle1 : padCumul m (cumul S j₁) i.castSucc ≤ padCumul m (cumul S j₁) i.succ :=
    padCumul_mono m (cumul S j₁) (fun _ _ h => cumul_mono S j₁ h) (cumul_le S j₁)
      (Fin.castSucc_le_succ i)
  have hle2 : padCumul m (cumul S j₂) i.castSucc ≤ padCumul m (cumul S j₂) i.succ :=
    padCumul_mono m (cumul S j₂) (fun _ _ h => cumul_mono S j₂ h) (cumul_le S j₂)
      (Fin.castSucc_le_succ i)
  have hpad : ∀ k : Fin (n + 2),
      |((padCumul m (cumul S j₁) k : ℝ) - (padCumul m (cumul S j₂) k : ℝ))| ≤ 1 := by
    intro k
    unfold padCumul
    split_ifs
    · simp
    · unfold cumul
      split_ifs <;> push_cast <;> norm_num
    · simp
  unfold bary
  rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
  have hs := hpad i.succ
  have hc := hpad i.castSucc
  rw [abs_le] at hs hc ⊢
  constructor <;> linarith

/-! ### Part 3: Cyclic Rotations and Involution Moves on Interior Doors -/

private def rotL (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun k := if h : k.1 + 1 < n + 1 then ⟨k.1 + 1, h⟩ else 0
  invFun k := if h : k.1 = 0 then Fin.last n else ⟨k.1 - 1, by omega⟩
  left_inv k := by
    dsimp only
    by_cases h : k.1 + 1 < n + 1
    · rw [dif_pos h]
      have hne : ¬ (k.1 + 1 = 0) := Nat.succ_ne_zero k.1
      rw [dif_neg hne]
      exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg h]
      have h0 : (0 : Fin (n + 1)).1 = 0 := rfl
      rw [dif_pos h0]
      exact Fin.ext (by simp only [Fin.val_last]; omega)
  right_inv k := by
    dsimp only
    by_cases h0 : k.1 = 0
    · rw [dif_pos h0]
      have hnot : ¬ (Fin.last n).1 + 1 < n + 1 := by simp
      rw [dif_neg hnot]
      exact Fin.ext h0.symm
    · rw [dif_neg h0]
      have hlt : k.1 - 1 + 1 < n + 1 := by omega
      rw [dif_pos hlt]
      exact Fin.ext (by dsimp only; omega)

private lemma rotL_val_lt {n : ℕ} {k : Fin (n + 1)} (h : k.1 < n) :
    (rotL n k).1 = k.1 + 1 := by
  have h' : k.1 + 1 < n + 1 := by omega
  change (if h1 : k.1 + 1 < n + 1 then (⟨k.1 + 1, h1⟩ : Fin (n + 1)) else 0).1 = k.1 + 1
  simp [h']

private lemma rotL_last (n : ℕ) : rotL n (Fin.last n) = 0 := by
  ext
  change (if h1 : (Fin.last n).1 + 1 < n + 1 then (⟨_, h1⟩ : Fin (n + 1)) else 0).1 = 0
  simp

private lemma rotL_symm_zero (n : ℕ) : (rotL n).symm 0 = Fin.last n := by
  ext
  change (if h1 : (0 : Fin (n + 1)).1 = 0 then Fin.last n
    else (⟨(0 : Fin (n + 1)).1 - 1, by omega⟩ : Fin (n + 1))).1 = n
  simp

private lemma rotL_symm_val_pos {n : ℕ} {k : Fin (n + 1)} (h : 0 < k.1) :
    ((rotL n).symm k).1 = k.1 - 1 := by
  have h0 : k.1 ≠ 0 := by omega
  change (if h1 : k.1 = 0 then Fin.last n else (⟨k.1 - 1, by omega⟩ : Fin (n + 1))).1 = k.1 - 1
  simp [h0]

private lemma swap_valid_of_door {n m : ℕ}
    (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : ∀ v : Fin (n + 2) → ℕ, (∑ i, v i = m + 1) → ∀ i, v i = 0 → c v ≠ i)
    (S : KSimplex (n + 1) m) (j : Fin (n + 2))
    (hj0 : 0 < j.1) (hjn : j.1 < n + 1)
    (hdoor : isDoor (fun k => c (bary m (cumul S k))) j) :
    IsValidKSimplex (S.1.1,
      (Equiv.swap (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) ⟨j.1, hjn⟩).trans S.1.2) := by
  set j₁ : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
  set j₂ : Fin (n + 1) := ⟨j.1, hjn⟩
  have hj1 : j₁.1 = j.1 - 1 := rfl
  have hj2 : j₂.1 = j.1 := rfl
  set π' := (Equiv.swap j₁ j₂).trans S.1.2
  refine ⟨S.2.1, ?_⟩
  intro r₁ r₂ hlt heq
  have htie : S.1.2.symm r₂ < S.1.2.symm r₁ := S.2.2 r₁ r₂ hlt heq
  have hsymm : ∀ r, π'.symm r = Equiv.swap j₁ j₂ (S.1.2.symm r) := fun _ => rfl
  rw [hsymm, hsymm]
  by_contra hnot
  have hcases : S.1.2.symm r₂ = j₁ ∧ S.1.2.symm r₁ = j₂ := by
    by_cases h21 : S.1.2.symm r₂ = j₁
    · by_cases h12 : S.1.2.symm r₁ = j₂
      · exact ⟨h21, h12⟩
      · exfalso
        have h11 : S.1.2.symm r₁ ≠ j₁ := by
          intro h; rw [h, h21] at htie; exact lt_irrefl _ htie
        rw [h21, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h11 h12] at hnot
        have ha : j₁.1 < (S.1.2.symm r₁).1 := by rw [← h21]; exact htie
        have hb : j₂.1 ≠ (S.1.2.symm r₁).1 := fun h => h12 (Fin.ext h.symm)
        have hc' : j₂ < S.1.2.symm r₁ := by show j₂.1 < (S.1.2.symm r₁).1; omega
        exact hnot hc'
    · by_cases h22 : S.1.2.symm r₂ = j₂
      · exfalso
        have h11 : S.1.2.symm r₁ ≠ j₁ := by
          intro h
          have ha : j₂.1 < j₁.1 := by rw [← h22, ← h]; exact htie
          omega
        have h12 : S.1.2.symm r₁ ≠ j₂ := by
          intro h; rw [h, h22] at htie; exact lt_irrefl _ htie
        rw [h22, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h11 h12] at hnot
        have ha : j₂.1 < (S.1.2.symm r₁).1 := by rw [← h22]; exact htie
        have hb : j₁ < S.1.2.symm r₁ := by show j₁.1 < (S.1.2.symm r₁).1; omega
        exact hnot hb
      · by_cases h11 : S.1.2.symm r₁ = j₁
        · exfalso
          rw [h11, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h21 h22] at hnot
          have ha : (S.1.2.symm r₂).1 < j₁.1 := by rw [← h11]; exact htie
          have hb : S.1.2.symm r₂ < j₂ := by show (S.1.2.symm r₂).1 < j₂.1; omega
          exact hnot hb
        · by_cases h12 : S.1.2.symm r₁ = j₂
          · exfalso
            rw [h12, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h21 h22] at hnot
            have ha : (S.1.2.symm r₂).1 < j₂.1 := by rw [← h12]; exact htie
            have hb : (S.1.2.symm r₂).1 ≠ j₁.1 := fun h => h21 (Fin.ext h)
            have hc' : S.1.2.symm r₂ < j₁ := by show (S.1.2.symm r₂).1 < j₁.1; omega
            exact hnot hc'
          · exfalso
            rw [Equiv.swap_apply_of_ne_of_ne h21 h22,
                Equiv.swap_apply_of_ne_of_ne h11 h12] at hnot
            exact hnot htie
  have hadj : r₂.1 = r₁.1 + 1 := by
    by_contra hne
    have hlt_val : r₁.1 < r₂.1 := hlt
    have hmid_lt : r₁.1 + 1 < r₂.1 := by omega
    let r₃ : Fin (n + 1) := ⟨r₁.1 + 1, by omega⟩
    have h13 : r₁ < r₃ := by show r₁.1 < r₁.1 + 1; omega
    have h32 : r₃ < r₂ := hmid_lt
    have hp13 : S.1.1 r₁ ≤ S.1.1 r₃ := S.2.1 r₁ r₃ (le_of_lt h13)
    have hp32 : S.1.1 r₃ ≤ S.1.1 r₂ := S.2.1 r₃ r₂ (le_of_lt h32)
    have hpeq1 : S.1.1 r₁ = S.1.1 r₃ := le_antisymm hp13 (heq ▸ hp32)
    have hpeq2 : S.1.1 r₃ = S.1.1 r₂ := le_antisymm hp32 (heq ▸ hp13)
    have ht1 : S.1.2.symm r₃ < S.1.2.symm r₁ := S.2.2 r₁ r₃ h13 hpeq1
    have ht2 : S.1.2.symm r₂ < S.1.2.symm r₃ := S.2.2 r₃ r₂ h32 hpeq2
    rw [hcases.1] at ht2
    rw [hcases.2] at ht1
    have h1 : j₁.1 < (S.1.2.symm r₃).1 := ht2
    have h2 : (S.1.2.symm r₃).1 < j₂.1 := ht1
    omega
  obtain ⟨k, hkj, hck⟩ := hdoor r₂
  have hzero : bary m (cumul S k) r₂.castSucc = 0 := by
    unfold bary padCumul
    have h1 : ¬ (r₂.castSucc.succ.1 = 0) := by simp
    have h2 : r₂.castSucc.succ.1 ≤ n + 1 := by
      show r₂.1 + 1 ≤ n + 1
      omega
    have h3 : ¬ (r₂.castSucc.castSucc.1 = 0) := by
      show ¬ (r₂.1 = 0)
      omega
    have h4 : r₂.castSucc.castSucc.1 ≤ n + 1 := by
      show r₂.1 ≤ n + 1
      omega
    simp only [h1, h2, h3, h4, dite_false, dite_true]
    have heq_idx1 : (⟨r₂.castSucc.succ.1 - 1, by omega⟩ : Fin (n + 1)) = r₂ := by
      ext; show r₂.1 + 1 - 1 = r₂.1; omega
    have heq_idx2 : (⟨r₂.castSucc.castSucc.1 - 1, by omega⟩ : Fin (n + 1)) = r₁ := by
      ext; show r₂.1 - 1 = r₁.1; omega
    rw [heq_idx1, heq_idx2]
    unfold cumul
    have hne_val : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
    have hval_eq : (S.1.1 r₂).1 = (S.1.1 r₁).1 := congrArg Fin.val heq.symm
    have hpi1 : (S.1.2.symm r₁).1 = j.1 := congrArg Fin.val hcases.2
    have hpi2 : (S.1.2.symm r₂).1 = j.1 - 1 := congrArg Fin.val hcases.1
    rw [hpi1, hpi2, hval_eq]
    split_ifs <;> omega
  exact hc (bary m (cumul S k)) (sum_bary_cumul S k) r₂.castSucc hzero hck

private lemma swap_cumul_eq {n m : ℕ} (S S' : KSimplex (n + 1) m)
    (j : Fin (n + 2)) (hj0 : 0 < j.1) (hjn : j.1 < n + 1)
    (hp : S'.1.1 = S.1.1)
    (hπ : S'.1.2 = (Equiv.swap (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) ⟨j.1, hjn⟩).trans S.1.2)
    (k : Fin (n + 2)) (hkj : k ≠ j) :
    cumul S' k = cumul S k := by
  funext r
  unfold cumul
  rw [hp, hπ]
  have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
  set j₁ : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
  set j₂ : Fin (n + 1) := ⟨j.1, hjn⟩
  have hj1 : j₁.1 = j.1 - 1 := rfl
  have hj2 : j₂.1 = j.1 := rfl
  change (S.1.1 r).1 + (if (Equiv.swap j₁ j₂ (S.1.2.symm r)).1 < k.1 then 1 else 0) =
    (S.1.1 r).1 + (if (S.1.2.symm r).1 < k.1 then 1 else 0)
  by_cases h1 : S.1.2.symm r = j₁
  · rw [h1, Equiv.swap_apply_left]
    have : j₂.1 < k.1 ↔ j₁.1 < k.1 := by omega
    simp [this]
  · by_cases h2 : S.1.2.symm r = j₂
    · rw [h2, Equiv.swap_apply_right]
      have : j₁.1 < k.1 ↔ j₂.1 < k.1 := by omega
      simp [this]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private def shiftUp {n m : ℕ} (S : KSimplex (n + 1) m)
    (hlt : (S.1.1 (S.1.2 0)).1 < m) : KSimplex (n + 1) m :=
  let a := S.1.2 0
  let p' : Fin (n + 1) → Fin (m + 1) :=
    fun r => if h : r = a then ⟨(S.1.1 r).1 + 1, by rw [h]; exact Nat.add_lt_add_right hlt 1⟩ else S.1.1 r
  let π' : Equiv.Perm (Fin (n + 1)) := (rotL n).trans S.1.2
  ⟨(p', π'), by
    have hp'_val : ∀ r, (p' r).1 = cumul S 1 r := by
      intro r
      dsimp only [p', cumul]
      have h1val : (1 : Fin (n + 2)).1 = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos n))
      by_cases h : r = a
      · subst h
        have h0 : (S.1.2.symm a).1 = 0 := by simp [a]
        rw [dif_pos rfl, h0, h1val]
        simp
      · have hne : (S.1.2.symm r).1 ≠ 0 := by
          intro h0
          apply h
          have : S.1.2.symm r = 0 := Fin.ext h0
          simpa [a] using congrArg S.1.2 this
        have hnot : ¬ (S.1.2.symm r).1 < (1 : Fin (n + 2)).1 := by rw [h1val]; omega
        rw [dif_neg h, if_neg hnot, add_zero]
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ hr
      show (p' r₁).1 ≤ (p' r₂).1
      rw [hp'_val, hp'_val]
      exact cumul_mono S 1 hr
    · intro r₁ r₂ hr heq
      have hsymm : ∀ r, π'.symm r = (rotL n).symm (S.1.2.symm r) := fun _ => rfl
      rw [hsymm, hsymm]
      by_cases h2 : r₂ = a
      · exfalso
        have hle : (S.1.1 r₁).1 ≤ (S.1.1 a).1 := S.2.1 r₁ r₂ (le_of_lt hr) |> fun x => h2 ▸ x
        have hne1 : r₁ ≠ a := by intro h; rw [h, h2] at hr; exact lt_irrefl _ hr
        have hval := congrArg Fin.val heq
        simp only [p', hne1, h2, dite_false, dite_true] at hval
        omega
      · have hpos2 : 0 < (S.1.2.symm r₂).1 := by
          by_contra h0
          have : S.1.2.symm r₂ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          exact h2 (by simpa [a] using congrArg S.1.2 this)
        by_cases h1 : r₁ = a
        · rw [h1]
          have h0 : S.1.2.symm a = 0 := by simp [a]
          rw [h0, rotL_symm_zero]
          show ((rotL n).symm (S.1.2.symm r₂)).1 < n
          rw [rotL_symm_val_pos hpos2]
          have := (S.1.2.symm r₂).2
          omega
        · have hpos1 : 0 < (S.1.2.symm r₁).1 := by
            by_contra h0
            have : S.1.2.symm r₁ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            exact h1 (by simpa [a] using congrArg S.1.2 this)
          have hpeq : S.1.1 r₁ = S.1.1 r₂ := by
            simpa [p', h1, h2] using heq
          have htie := S.2.2 r₁ r₂ hr hpeq
          show ((rotL n).symm (S.1.2.symm r₂)).1 < ((rotL n).symm (S.1.2.symm r₁)).1
          rw [rotL_symm_val_pos hpos2, rotL_symm_val_pos hpos1]
          have : (S.1.2.symm r₂).1 < (S.1.2.symm r₁).1 := htie
          omega⟩

private lemma shiftUp_cumul {n m : ℕ} (S : KSimplex (n + 1) m)
    (hlt : (S.1.1 (S.1.2 0)).1 < m) (k : Fin (n + 1)) :
    cumul (shiftUp S hlt) k.castSucc = cumul S k.succ := by
  funext r
  unfold cumul shiftUp
  dsimp only
  by_cases h : r = S.1.2 0
  · subst h
    have h0 : S.1.2.symm (S.1.2 0) = 0 := S.1.2.symm_apply_apply 0
    have hsymm : ((rotL n).trans S.1.2).symm (S.1.2 0) = Fin.last n := by
      change (rotL n).symm (S.1.2.symm (S.1.2 0)) = Fin.last n
      rw [h0, rotL_symm_zero]
    rw [dif_pos rfl, hsymm, h0]
    have hnot : ¬ (Fin.last n).1 < k.castSucc.1 := by
      simp only [Fin.val_last, Fin.val_castSucc]
      omega
    have hlt0 : (0 : Fin (n + 1)).1 < k.succ.1 := by simp
    simp only [hnot, hlt0, if_false, if_true, add_zero]
  · rw [dif_neg h]
    have hpos : 0 < (S.1.2.symm r).1 := by
      by_contra h0
      have : S.1.2.symm r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact h (by simpa using congrArg S.1.2 this)
    have hval : (((rotL n).trans S.1.2).symm r).1 = (S.1.2.symm r).1 - 1 :=
      rotL_symm_val_pos hpos
    rw [hval]
    have hiff : (S.1.2.symm r).1 - 1 < k.castSucc.1 ↔ (S.1.2.symm r).1 < k.succ.1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [hiff]

private lemma shiftDown_pos_of_door {n m : ℕ}
    (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : ∀ v : Fin (n + 2) → ℕ, (∑ i, v i = m + 1) → ∀ i, v i = 0 → c v ≠ i)
    (S : KSimplex (n + 1) m)
    (hdoor : isDoor (fun k => c (bary m (cumul S k))) (Fin.last (n + 1))) :
    0 < (S.1.1 (S.1.2 (Fin.last n))).1 := by
  by_contra h0
  have hb0 : (S.1.1 (S.1.2 (Fin.last n))).1 = 0 := by omega
  set b := S.1.2 (Fin.last n)
  have hb_eq_zero : b = 0 := by
    by_contra hne
    have hlt : (0 : Fin (n + 1)) < b := Fin.pos_of_ne_zero hne
    have hle : (S.1.1 0).1 ≤ (S.1.1 b).1 := S.2.1 0 b (Fin.zero_le b)
    have heq : S.1.1 0 = S.1.1 b := Fin.ext (by omega)
    have htie := S.2.2 0 b hlt heq
    have hlast : S.1.2.symm b = Fin.last n := S.1.2.symm_apply_apply (Fin.last n)
    rw [hlast] at htie
    exact absurd htie (not_lt.mpr (Fin.le_last _))
  have hp0 : (S.1.1 0).1 = 0 := by rwa [← hb_eq_zero]
  have hpi0 : S.1.2.symm 0 = Fin.last n := by
    rw [← hb_eq_zero]
    exact S.1.2.symm_apply_apply (Fin.last n)
  obtain ⟨k, hklast, hck⟩ := hdoor 0
  have hkle : k.1 ≤ n := by
    have hne : k.1 ≠ n + 1 := fun h => hklast (Fin.ext h)
    omega
  have hzero : bary m (cumul S k) (0 : Fin (n + 1)).castSucc = 0 := by
    rw [Fin.castSucc_zero, bary_zero]
    unfold cumul
    rw [hp0, hpi0]
    simp [hkle]
  exact hc (bary m (cumul S k)) (sum_bary_cumul S k) (0 : Fin (n + 1)).castSucc hzero hck

private def shiftDown {n m : ℕ} (S : KSimplex (n + 1) m)
    (hpos : 0 < (S.1.1 (S.1.2 (Fin.last n))).1) : KSimplex (n + 1) m :=
  let b := S.1.2 (Fin.last n)
  let p' : Fin (n + 1) → Fin (m + 1) :=
    fun r => if r = b then ⟨(S.1.1 r).1 - 1, by omega⟩ else S.1.1 r
  let π' : Equiv.Perm (Fin (n + 1)) := (rotL n).symm.trans S.1.2
  ⟨(p', π'), by
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ hr
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact le_rfl
      · by_cases h2 : r₂ = b
        · have hne1 : r₁ ≠ b := by intro h; rw [h, h2] at hlt; exact lt_irrefl _ hlt
          have hle : (S.1.1 r₁).1 ≤ (S.1.1 b).1 := S.2.1 r₁ r₂ (le_of_lt hlt) |> fun x => h2 ▸ x
          have hne_p : S.1.1 r₁ ≠ S.1.1 b := by
            intro heq
            have htie := S.2.2 r₁ r₂ hlt (h2 ▸ heq)
            rw [h2] at htie
            have hlast : S.1.2.symm b = Fin.last n := S.1.2.symm_apply_apply (Fin.last n)
            rw [hlast] at htie
            exact absurd htie (not_lt.mpr (Fin.le_last _))
          have hlt_p : (S.1.1 r₁).1 < (S.1.1 b).1 :=
            Nat.lt_of_le_of_ne hle (fun h => hne_p (Fin.ext h))
          show (p' r₁).1 ≤ (p' r₂).1
          simp only [p', hne1, h2, if_false, if_true]
          omega
        · show (p' r₁).1 ≤ (p' r₂).1
          have hle : (S.1.1 r₁).1 ≤ (S.1.1 r₂).1 := S.2.1 r₁ r₂ (le_of_lt hlt)
          simp only [p', h2, if_false]
          split_ifs
          · dsimp only; omega
          · omega
    · intro r₁ r₂ hr heq
      have hsymm : ∀ r, π'.symm r = rotL n (S.1.2.symm r) := fun _ => rfl
      rw [hsymm, hsymm]
      by_cases h1 : r₁ = b
      · exfalso
        have hne2 : r₂ ≠ b := by intro h; rw [h, h1] at hr; exact lt_irrefl _ hr
        have hle : (S.1.1 b).1 ≤ (S.1.1 r₂).1 := S.2.1 r₁ r₂ (le_of_lt hr) |> fun x => h1 ▸ x
        have hposb : 0 < (S.1.1 b).1 := hpos
        have hval := congrArg Fin.val heq
        simp only [p', h1, hne2, if_true, if_false] at hval
        omega
      · have hlt1 : (S.1.2.symm r₁).1 < n := by
          have hne : S.1.2.symm r₁ ≠ Fin.last n := by
            intro h
            exact h1 (by simpa [b] using congrArg S.1.2 h)
          have := (S.1.2.symm r₁).2
          have hne_val : (S.1.2.symm r₁).1 ≠ n := fun h => hne (Fin.ext (by simp [h]))
          omega
        by_cases h2 : r₂ = b
        · rw [h2]
          have hlast : S.1.2.symm b = Fin.last n := S.1.2.symm_apply_apply (Fin.last n)
          rw [hlast, rotL_last]
          show (0 : Fin (n + 1)).1 < (rotL n (S.1.2.symm r₁)).1
          rw [rotL_val_lt hlt1]
          simp
        · have hlt2 : (S.1.2.symm r₂).1 < n := by
            have hne : S.1.2.symm r₂ ≠ Fin.last n := by
              intro h
              exact h2 (by simpa [b] using congrArg S.1.2 h)
            have := (S.1.2.symm r₂).2
            have hne_val : (S.1.2.symm r₂).1 ≠ n := fun h => hne (Fin.ext (by simp [h]))
            omega
          have hpeq : S.1.1 r₁ = S.1.1 r₂ := by
            simpa [p', h1, h2] using heq
          have htie := S.2.2 r₁ r₂ hr hpeq
          show (rotL n (S.1.2.symm r₂)).1 < (rotL n (S.1.2.symm r₁)).1
          rw [rotL_val_lt hlt2, rotL_val_lt hlt1]
          have : (S.1.2.symm r₂).1 < (S.1.2.symm r₁).1 := htie
          omega⟩

private lemma shiftDown_shiftUp {n m : ℕ} (S : KSimplex (n + 1) m)
    (hlt : (S.1.1 (S.1.2 0)).1 < m) :
    ∃ hpos : 0 < ((shiftUp S hlt).1.1 ((shiftUp S hlt).1.2 (Fin.last n))).1,
      shiftDown (shiftUp S hlt) hpos = S := by
  have hpi : (shiftUp S hlt).1.2 (Fin.last n) = S.1.2 0 := by
    show S.1.2 (rotL n (Fin.last n)) = S.1.2 0
    rw [rotL_last]
  have hpos : 0 < ((shiftUp S hlt).1.1 ((shiftUp S hlt).1.2 (Fin.last n))).1 := by
    rw [hpi]
    change 0 < (if h : S.1.2 0 = S.1.2 0 then (⟨(S.1.1 (S.1.2 0)).1 + 1, _⟩ : Fin (m + 1)) else _).1
    simp
  refine ⟨hpos, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · funext r
    ext
    dsimp only [shiftDown, shiftUp]
    have hpi' : ((rotL n).trans S.1.2) (Fin.last n) = S.1.2 0 := hpi
    rw [hpi']
    by_cases h : r = S.1.2 0
    · simp [h]
    · simp [h]
  · exact Equiv.ext fun k => by
      change S.1.2 (rotL n ((rotL n).symm k)) = S.1.2 k
      simp

private lemma shiftUp_shiftDown {n m : ℕ} (S : KSimplex (n + 1) m)
    (hpos : 0 < (S.1.1 (S.1.2 (Fin.last n))).1) :
    ∃ hlt : ((shiftDown S hpos).1.1 ((shiftDown S hpos).1.2 0)).1 < m,
      shiftUp (shiftDown S hpos) hlt = S := by
  have hpi : (shiftDown S hpos).1.2 0 = S.1.2 (Fin.last n) := by
    show S.1.2 ((rotL n).symm 0) = S.1.2 (Fin.last n)
    rw [rotL_symm_zero]
  have hlt : ((shiftDown S hpos).1.1 ((shiftDown S hpos).1.2 0)).1 < m := by
    rw [hpi]
    change (if S.1.2 (Fin.last n) = S.1.2 (Fin.last n) then
      (⟨(S.1.1 (S.1.2 (Fin.last n))).1 - 1, _⟩ : Fin (m + 1)) else _).1 < m
    have := (S.1.1 (S.1.2 (Fin.last n))).2
    simp only [if_true]
    omega
  refine ⟨hlt, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · funext r
    ext
    dsimp only [shiftUp, shiftDown]
    have hpi' : ((rotL n).symm.trans S.1.2) 0 = S.1.2 (Fin.last n) := hpi
    by_cases h : r = S.1.2 (Fin.last n)
    · have h' : r = ((rotL n).symm.trans S.1.2) 0 := h.trans hpi'.symm
      rw [dif_pos h']
      dsimp only
      rw [if_pos h]
      dsimp only
      subst h
      omega
    · have h' : r ≠ ((rotL n).symm.trans S.1.2) 0 := fun he => h (he.trans hpi')
      rw [dif_neg h', if_neg h]
  · exact Equiv.ext fun k => by
      change S.1.2 ((rotL n).symm (rotL n k)) = S.1.2 k
      simp

/-! ### Part 4: Boundary Face Embedding (`KSimplex n m` ↔ Boundary Doors of `KSimplex (n + 1) m`) -/

private def embedPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun k := Fin.cases (Fin.last n) (fun j => (π j).castSucc) k
  invFun r := Fin.lastCases 0 (fun j => (π.symm j).succ) r
  left_inv k := by
    refine Fin.cases ?_ ?_ k
    · simp
    · intro j
      simp
  right_inv r := by
    refine Fin.lastCases ?_ ?_ r
    · simp
    · intro j
      simp

private def embedSimplex {n m : ℕ} (S : KSimplex n m) : KSimplex (n + 1) m :=
  ⟨(Fin.snoc S.1.1 (Fin.last m), embedPerm S.1.2), by
    refine ⟨?_, ?_⟩
    · intro r₁ r₂
      refine Fin.lastCases ?_ (fun j₂ => ?_) r₂
      · refine Fin.lastCases (fun _ => le_rfl) (fun j₁ _ => ?_) r₁
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Fin.le_last _
      · refine Fin.lastCases (fun hr => ?_) (fun j₁ hr => ?_) r₁
        · exfalso
          exact not_le_of_gt (Fin.castSucc_lt_last j₂) hr
        · simp only [Fin.snoc_castSucc]
          exact S.2.1 j₁ j₂ (Fin.castSucc_le_castSucc_iff.mp hr)
    · intro r₁ r₂
      refine Fin.lastCases ?_ (fun j₂ => ?_) r₂
      · refine Fin.lastCases (fun hr _ => absurd hr (lt_irrefl _)) (fun j₁ _ _ => ?_) r₁
        show (embedPerm S.1.2).symm (Fin.last n) < (embedPerm S.1.2).symm j₁.castSucc
        simp [embedPerm]
      · refine Fin.lastCases (fun hr _ => ?_) (fun j₁ hr heq => ?_) r₁
        · exfalso
          exact not_lt_of_ge (Fin.le_last j₂.castSucc) hr
        · simp only [Fin.snoc_castSucc] at heq
          show (embedPerm S.1.2).symm j₂.castSucc < (embedPerm S.1.2).symm j₁.castSucc
          simp only [embedPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc]
          exact Fin.succ_lt_succ_iff.mpr (S.2.2 j₁ j₂ (Fin.castSucc_lt_castSucc_iff.mp hr) heq)⟩

private lemma embedSimplex_bdry {n m : ℕ} (S : KSimplex n m) :
    ((embedSimplex S).1.1 ((embedSimplex S).1.2 0)).1 = m := by
  simp [embedSimplex, embedPerm]

private lemma embedSimplex_bary {n m : ℕ} (S : KSimplex n m) (k : Fin (n + 1)) :
    bary m (cumul (embedSimplex S) k.succ) = Fin.snoc (bary m (cumul S k)) 0 := by
  have hcum_cast : ∀ r : Fin n, cumul (embedSimplex S) k.succ r.castSucc = cumul S k r := by
    intro r
    unfold cumul embedSimplex embedPerm
    simp only [Fin.snoc_castSucc, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc]
    simp
  have hcum_last : cumul (embedSimplex S) k.succ (Fin.last n) = m + 1 := by
    unfold cumul embedSimplex embedPerm
    simp
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    unfold bary padCumul
    have h1 : ¬ ((Fin.last (n + 1)).succ.1 = 0) := by simp
    have h2 : ¬ ((Fin.last (n + 1)).succ.1 ≤ n + 1) := by simp
    have h3 : ¬ ((Fin.last (n + 1)).castSucc.1 = 0) := by simp
    have h4 : (Fin.last (n + 1)).castSucc.1 ≤ n + 1 := by simp
    simp only [h1, h2, h3, h4, dite_false, dite_true]
    have hidx : (⟨(Fin.last (n + 1)).castSucc.1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp
    rw [hidx, hcum_last, Nat.sub_self]
  · rw [Fin.snoc_castSucc]
    unfold bary
    congr 1
    · unfold padCumul
      have h1 : ¬ (j.castSucc.succ.1 = 0) := by simp
      have h2 : j.castSucc.succ.1 ≤ n + 1 := by
        show j.1 + 1 ≤ n + 1
        omega
      have h3 : ¬ (j.succ.1 = 0) := by simp
      simp only [h1, h2, h3, dite_false, dite_true]
      by_cases hj : j.1 + 1 ≤ n
      · have h4 : j.succ.1 ≤ n := hj
        rw [dif_pos h4]
        have hidx : (⟨j.castSucc.succ.1 - 1, by omega⟩ : Fin (n + 1)) =
            (⟨j.succ.1 - 1, by omega⟩ : Fin n).castSucc := by
          ext; show j.1 + 1 - 1 = j.1 + 1 - 1; rfl
        rw [hidx, hcum_cast]
      · have h4 : ¬ (j.succ.1 ≤ n) := hj
        rw [dif_neg h4]
        have hidx : (⟨j.castSucc.succ.1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
          ext; show j.1 + 1 - 1 = n; omega
        rw [hidx, hcum_last]
    · unfold padCumul
      by_cases h0 : j.1 = 0
      · have h0a : j.castSucc.castSucc.1 = 0 := by simp [h0]
        have h0b : j.castSucc.1 = 0 := by simp [h0]
        rw [dif_pos h0a, dif_pos h0b]
      · have h0a : ¬ (j.castSucc.castSucc.1 = 0) := by simp [h0]
        have h0b : ¬ (j.castSucc.1 = 0) := by simp [h0]
        have hle1 : j.castSucc.castSucc.1 ≤ n + 1 := by
          show j.1 ≤ n + 1
          omega
        have hle2 : j.castSucc.1 ≤ n := by
          show j.1 ≤ n
          omega
        simp only [h0a, h0b, hle1, hle2, dite_false, dite_true]
        have hidx : (⟨j.castSucc.castSucc.1 - 1, by omega⟩ : Fin (n + 1)) =
            (⟨j.castSucc.1 - 1, by omega⟩ : Fin n).castSucc := by
          ext; rfl
        rw [hidx, hcum_cast]

private lemma bdry_eq_embed {n m : ℕ} (S : KSimplex (n + 1) m)
    (hbdry : (S.1.1 (S.1.2 0)).1 = m) :
    ∃ T : KSimplex n m, embedSimplex T = S := by
  have hpi0 : S.1.2 0 = Fin.last n := by
    by_contra hne
    have hlt : S.1.2 0 < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hne
    have hle : (S.1.1 (S.1.2 0)).1 ≤ (S.1.1 (Fin.last n)).1 := S.2.1 _ _ (le_of_lt hlt)
    have hltm : (S.1.1 (Fin.last n)).1 ≤ m := Nat.lt_succ_iff.mp (S.1.1 (Fin.last n)).2
    have heq : S.1.1 (S.1.2 0) = S.1.1 (Fin.last n) := Fin.ext (by omega)
    have htie := S.2.2 _ _ hlt heq
    rw [S.1.2.symm_apply_apply 0] at htie
    exact absurd htie (not_lt_of_ge (Fin.zero_le _))
  have hplast : S.1.1 (Fin.last n) = Fin.last m := by
    ext
    rw [← hpi0]
    exact hbdry
  have hlt_succ : ∀ k : Fin n, (S.1.2 k.succ).1 < n := by
    intro k
    have hne : S.1.2 k.succ ≠ Fin.last n := by
      intro h
      rw [← hpi0] at h
      exact Fin.succ_ne_zero k (S.1.2.injective h)
    have := (S.1.2 k.succ).2
    have hne_val : (S.1.2 k.succ).1 ≠ n := fun h => hne (Fin.ext (by simp [h]))
    omega
  have hpos_cast : ∀ r : Fin n, 0 < (S.1.2.symm r.castSucc).1 := by
    intro r
    have hne : S.1.2.symm r.castSucc ≠ 0 := by
      intro h
      have := congrArg S.1.2 h
      rw [S.1.2.apply_symm_apply, hpi0] at this
      exact Fin.castSucc_ne_last r this
    exact Fin.pos_of_ne_zero hne
  let π₀ : Equiv.Perm (Fin n) :=
    { toFun := fun k => ⟨(S.1.2 k.succ).1, hlt_succ k⟩
      invFun := fun r => ⟨(S.1.2.symm r.castSucc).1 - 1, by
        have := (S.1.2.symm r.castSucc).2
        have := hpos_cast r
        omega⟩
      left_inv := fun k => by
        ext
        have hcast : (⟨(S.1.2 k.succ).1, hlt_succ k⟩ : Fin n).castSucc = S.1.2 k.succ :=
          Fin.ext rfl
        show (S.1.2.symm (⟨(S.1.2 k.succ).1, hlt_succ k⟩ : Fin n).castSucc).1 - 1 = k.1
        rw [hcast, S.1.2.symm_apply_apply]
        simp
      right_inv := fun r => by
        ext
        have hsucc : (⟨(S.1.2.symm r.castSucc).1 - 1, by
          have := (S.1.2.symm r.castSucc).2
          have := hpos_cast r
          omega⟩ : Fin n).succ = S.1.2.symm r.castSucc := by
          ext
          show (S.1.2.symm r.castSucc).1 - 1 + 1 = (S.1.2.symm r.castSucc).1
          have := hpos_cast r
          omega
        show (S.1.2 (⟨(S.1.2.symm r.castSucc).1 - 1, _⟩ : Fin n).succ).1 = r.1
        rw [hsucc, S.1.2.apply_symm_apply]
        rfl }
  let T : KSimplex n m :=
    ⟨(fun r => S.1.1 r.castSucc, π₀), by
      refine ⟨fun r₁ r₂ hr => S.2.1 r₁.castSucc r₂.castSucc hr, ?_⟩
      intro r₁ r₂ hr heq
      have htie := S.2.2 r₁.castSucc r₂.castSucc hr heq
      have h1 := hpos_cast r₁
      have h2 := hpos_cast r₂
      show (S.1.2.symm r₂.castSucc).1 - 1 < (S.1.2.symm r₁.castSucc).1 - 1
      have : (S.1.2.symm r₂.castSucc).1 < (S.1.2.symm r₁.castSucc).1 := htie
      omega⟩
  refine ⟨T, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · funext r
    refine Fin.lastCases ?_ (fun j => ?_) r
    · simp [embedSimplex, hplast]
    · simp [embedSimplex, T]
  · exact Equiv.ext fun k => by
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [embedSimplex, embedPerm, hpi0]
      · ext; simp [embedSimplex, embedPerm, T, π₀]

private lemma embedSimplex_injective {n m : ℕ} : Function.Injective (@embedSimplex n m) := by
  intro S₁ S₂ h
  apply Subtype.ext
  apply Prod.ext
  · funext r
    have := congrArg (fun S => S.1.1 r.castSucc) h
    simpa [embedSimplex] using this
  · exact Equiv.ext fun k => by
      ext
      have := congrArg (fun S => (S.1.2 k.succ).1) h
      simpa [embedSimplex, embedPerm] using this

/-! ### Part 5: Sperner's Lemma on the Kuhn Triangulation -/

private theorem sperner_odd_rainbow :
    ∀ (n m : ℕ) (c : (Fin (n + 1) → ℕ) → Fin (n + 1)),
      (∀ v : Fin (n + 1) → ℕ, (∑ i, v i = m + 1) → ∀ i, v i = 0 → c v ≠ i) →
      Odd (Finset.univ.filter (fun S : KSimplex n m =>
        Function.Surjective (fun j => c (bary m (cumul S j))))).card
  | 0, m, c, _ => by
    let p₀ : Fin 0 → Fin (m + 1) := Fin.elim0
    let S₀ : KSimplex 0 m :=
      ⟨(p₀, Equiv.refl _), ⟨fun r => r.elim0, fun r => r.elim0⟩⟩
    have hfilt : Finset.univ.filter (fun S : KSimplex 0 m =>
        Function.Surjective (fun j => c (bary m (cumul S j)))) = {S₀} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        apply Subtype.ext
        apply Prod.ext
        · funext r; exact r.elim0
        · exact Equiv.ext fun r => r.elim0
      · rintro rfl y
        exact ⟨0, Fin.ext (by omega)⟩
    rw [hfilt, Finset.card_singleton]
    exact ⟨0, rfl⟩
  | n + 1, m, c, hc => by
    let R := Finset.univ.filter (fun S : KSimplex (n + 1) m =>
      Function.Surjective (fun j => c (bary m (cumul S j))))
    let D := Finset.univ.filter (fun d : KSimplex (n + 1) m × Fin (n + 2) =>
      isDoor (fun k => c (bary m (cumul d.1 k))) d.2)
    have hD_sum : D.card = ∑ S : KSimplex (n + 1) m,
        (Finset.univ.filter (isDoor (fun k => c (bary m (cumul S k))))).card := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := D) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [hcard]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.card_bij (fun d _ => d.2) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hd ⊢
        rw [← hd.2]
        exact hd.1
      · intro d₁ hd₁ d₂ hd₂ h2
        simp only [Finset.mem_filter, D] at hd₁ hd₂
        exact Prod.ext (hd₁.2.trans hd₂.2.symm) h2
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨(S, j), by simp [D, hj], rfl⟩
    have hR_mod : R.card % 2 = D.card % 2 := by
      rw [hD_sum, Finset.sum_nat_mod]
      have hterm : ∀ S : KSimplex (n + 1) m,
          (Finset.univ.filter (isDoor (fun k => c (bary m (cumul S k))))).card % 2 =
            if Function.Surjective (fun j => c (bary m (cumul S j))) then 1 else 0 :=
        fun S => card_doors_mod_two _
      simp_rw [hterm]
      rw [← Finset.card_filter]
    let isBdry : KSimplex (n + 1) m × Fin (n + 2) → Prop :=
      fun d => d.2 = 0 ∧ (d.1.1.1 (d.1.1.2 0)).1 = m
    let D_bdry := D.filter isBdry
    let D_int := D.filter (fun d => ¬ isBdry d)
    have hD_split : D.card = D_bdry.card + D_int.card := by
      have hunion : D_bdry ∪ D_int = D := Finset.filter_union_filter_not_eq isBdry D
      have hdisj : Disjoint D_bdry D_int := Finset.disjoint_filter_filter_not D D isBdry
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    -- Step A: D_int has even cardinality via fixed-point-free involution
    have hD_int_even : Even D_int.card := by
      classical
      let inv : KSimplex (n + 1) m × Fin (n + 2) → KSimplex (n + 1) m × Fin (n + 2) := fun d =>
        if h : d ∈ D_int then
          have hdoor : isDoor (fun k => c (bary m (cumul d.1 k))) d.2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          have hnb : ¬ isBdry d := (Finset.mem_filter.mp h).2
          if h0 : d.2.1 = 0 then
            have hlt : (d.1.1.1 (d.1.1.2 0)).1 < m := by
              have hle : (d.1.1.1 (d.1.1.2 0)).1 ≤ m := Nat.lt_succ_iff.mp (d.1.1.1 (d.1.1.2 0)).2
              have hne : (d.1.1.1 (d.1.1.2 0)).1 ≠ m := fun hm => hnb ⟨Fin.ext h0, hm⟩
              omega
            (shiftUp d.1 hlt, Fin.last (n + 1))
          else if hn : d.2.1 = n + 1 then
            have hdoor' : isDoor (fun k => c (bary m (cumul d.1 k))) (Fin.last (n + 1)) := by
              convert hdoor using 1
              exact Fin.ext hn.symm
            (shiftDown d.1 (shiftDown_pos_of_door c hc d.1 hdoor'), 0)
          else
            have hj0 : 0 < d.2.1 := by omega
            have hjn : d.2.1 < n + 1 := by omega
            let π' := (Equiv.swap (⟨d.2.1 - 1, by omega⟩ : Fin (n + 1)) ⟨d.2.1, hjn⟩).trans d.1.1.2
            (⟨(d.1.1.1, π'), swap_valid_of_door c hc d.1 d.2 hj0 hjn hdoor⟩, d.2)
        else d
      have hmem_inv : ∀ d ∈ D_int, inv d ∈ D_int := by
        intro d hd
        have hdoor : isDoor (fun k => c (bary m (cumul d.1 k))) d.2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
        have hnb : ¬ isBdry d := (Finset.mem_filter.mp hd).2
        dsimp only [inv]
        rw [dif_pos hd]
        split_ifs with h0 hn
        · have hlt : (d.1.1.1 (d.1.1.2 0)).1 < m := by
            have hle : (d.1.1.1 (d.1.1.2 0)).1 ≤ m := Nat.lt_succ_iff.mp (d.1.1.1 (d.1.1.2 0)).2
            have hne : (d.1.1.1 (d.1.1.2 0)).1 ≠ m := fun hm => hnb ⟨Fin.ext h0, hm⟩
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro col
            have hd2 : d.2 = 0 := Fin.ext h0
            have hd0 : isDoor (fun k => c (bary m (cumul d.1 k))) 0 := by rwa [← hd2]
            obtain ⟨k, hk0, hck⟩ := hd0 col
            obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
            refine ⟨k'.castSucc, Fin.castSucc_ne_last k', ?_⟩
            dsimp only
            rw [shiftUp_cumul d.1 hlt k']
            exact hck
          · rintro ⟨hlast0, _⟩
            have := congrArg Fin.val hlast0
            simp only [Fin.val_last, Fin.val_zero] at this
            omega
        · have hdoor' : isDoor (fun k => c (bary m (cumul d.1 k))) (Fin.last (n + 1)) := by
            convert hdoor using 1; exact Fin.ext hn.symm
          have hpos := shiftDown_pos_of_door c hc d.1 hdoor'
          obtain ⟨hlt', hup⟩ := shiftUp_shiftDown d.1 hpos
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro col
            obtain ⟨k, hklast, hck⟩ := hdoor' col
            obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hklast
            refine ⟨k'.succ, Fin.succ_ne_zero k', ?_⟩
            dsimp only
            have hcum : cumul (shiftDown d.1 hpos) k'.succ = cumul d.1 k'.castSucc := by
              have h1 := shiftUp_cumul (shiftDown d.1 hpos) hlt' k'
              rw [hup] at h1
              exact h1.symm
            rw [hcum]
            exact hck
          · rintro ⟨_, hm⟩
            dsimp only at hm
            omega
        · have hj0 : 0 < d.2.1 := by omega
          have hjn : d.2.1 < n + 1 := by omega
          set S' : KSimplex (n + 1) m :=
            ⟨(d.1.1.1, (Equiv.swap (⟨d.2.1 - 1, by omega⟩ : Fin (n + 1)) ⟨d.2.1, hjn⟩).trans d.1.1.2),
              swap_valid_of_door c hc d.1 d.2 hj0 hjn hdoor⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro col
            obtain ⟨k, hkj, hck⟩ := hdoor col
            refine ⟨k, hkj, ?_⟩
            dsimp only
            rw [swap_cumul_eq d.1 S' d.2 hj0 hjn rfl rfl k hkj]
            exact hck
          · rintro ⟨hd0, _⟩
            exact h0 (congrArg Fin.val hd0)
      have hinv_inv : ∀ d ∈ D_int, inv (inv d) = d := by
        intro d hd
        have hd' : inv d ∈ D_int := hmem_inv d hd
        have hdoor : isDoor (fun k => c (bary m (cumul d.1 k))) d.2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
        have hnb : ¬ isBdry d := (Finset.mem_filter.mp hd).2
        by_cases h0 : d.2.1 = 0
        · have hlt : (d.1.1.1 (d.1.1.2 0)).1 < m := by
            have hle : (d.1.1.1 (d.1.1.2 0)).1 ≤ m := Nat.lt_succ_iff.mp (d.1.1.1 (d.1.1.2 0)).2
            have hne : (d.1.1.1 (d.1.1.2 0)).1 ≠ m := fun hm => hnb ⟨Fin.ext h0, hm⟩
            omega
          have h1 : inv d = (shiftUp d.1 hlt, Fin.last (n + 1)) := by
            dsimp only [inv]; rw [dif_pos hd, dif_pos h0]
          rw [h1] at hd' ⊢
          dsimp only [inv]
          rw [dif_pos hd']
          have hnot0 : ¬ ((Fin.last (n + 1)).1 = 0) := by simp
          have hisn : (Fin.last (n + 1)).1 = n + 1 := rfl
          rw [dif_neg hnot0, dif_pos hisn]
          obtain ⟨_, hback⟩ := shiftDown_shiftUp d.1 hlt
          exact Prod.ext hback (Fin.ext h0.symm)
        · by_cases hn : d.2.1 = n + 1
          · have hdoor' : isDoor (fun k => c (bary m (cumul d.1 k))) (Fin.last (n + 1)) := by
              convert hdoor using 1; exact Fin.ext hn.symm
            have hpos := shiftDown_pos_of_door c hc d.1 hdoor'
            have h1 : inv d = (shiftDown d.1 hpos, 0) := by
              dsimp only [inv]; rw [dif_pos hd, dif_neg h0, dif_pos hn]
            rw [h1] at hd' ⊢
            dsimp only [inv]
            rw [dif_pos hd']
            have his0 : (0 : Fin (n + 2)).1 = 0 := rfl
            rw [dif_pos his0]
            obtain ⟨_, hback⟩ := shiftUp_shiftDown d.1 hpos
            exact Prod.ext hback (Fin.ext hn.symm)
          · have hj0 : 0 < d.2.1 := by omega
            have hjn : d.2.1 < n + 1 := by omega
            set S' : KSimplex (n + 1) m :=
              ⟨(d.1.1.1, (Equiv.swap (⟨d.2.1 - 1, by omega⟩ : Fin (n + 1)) ⟨d.2.1, hjn⟩).trans d.1.1.2),
                swap_valid_of_door c hc d.1 d.2 hj0 hjn hdoor⟩
            have h1 : inv d = (S', d.2) := by
              dsimp only [inv]; rw [dif_pos hd, dif_neg h0, dif_neg hn]
            rw [h1] at hd' ⊢
            dsimp only [inv]
            rw [dif_pos hd', dif_neg h0, dif_neg hn]
            refine Prod.ext ?_ rfl
            apply Subtype.ext
            dsimp only
            refine Prod.ext rfl ?_
            exact Equiv.ext fun k => by
              change d.1.1.2 (Equiv.swap _ _ (Equiv.swap _ _ k)) = d.1.1.2 k
              rw [Equiv.swap_apply_self]
      have hne_inv : ∀ d ∈ D_int, inv d ≠ d := by
        intro d hd
        dsimp only [inv]
        rw [dif_pos hd]
        split_ifs with h0 hn
        · intro h
          have := congrArg (fun x => x.2.1) h
          simp only [Fin.val_last] at this
          omega
        · intro h
          have := congrArg (fun x => x.2.1) h
          simp only [Fin.val_zero] at this
          omega
        · intro h
          have hjn : d.2.1 < n + 1 := by omega
          set j₁ : Fin (n + 1) := ⟨d.2.1 - 1, by omega⟩
          set j₂ : Fin (n + 1) := ⟨d.2.1, hjn⟩
          have hj1 : j₁.1 = d.2.1 - 1 := rfl
          have hj2 : j₂.1 = d.2.1 := rfl
          have hπ := congrArg (fun x => x.1.1.2 j₁) h
          change d.1.1.2 (Equiv.swap j₁ j₂ j₁) = d.1.1.2 j₁ at hπ
          rw [Equiv.swap_apply_left] at hπ
          have hj12 := d.1.1.2.injective hπ
          have := congrArg Fin.val hj12
          omega
      exact even_card_of_fpf_involution D_int inv hmem_inv hinv_inv hne_inv
    -- Step B: D_bdry bijects with rainbow n-simplices for the induced coloring on the boundary
    let c' : (Fin (n + 1) → ℕ) → Fin (n + 1) := fun v =>
      if h : (c (Fin.snoc v 0)).1 < n + 1 then ⟨(c (Fin.snoc v 0)).1, h⟩ else 0
    have hc'_cast : ∀ v : Fin (n + 1) → ℕ, (∑ i, v i = m + 1) →
        (c' v).castSucc = c (Fin.snoc v 0) := by
      intro v hv
      have hsum : ∑ i : Fin (n + 2), Fin.snoc v 0 i = m + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp [hv]
      have hne : c (Fin.snoc v 0) ≠ Fin.last (n + 1) :=
        hc (Fin.snoc v 0) hsum (Fin.last (n + 1)) (by simp)
      have hlt : (c (Fin.snoc v 0)).1 < n + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (c (Fin.snoc v 0)).2) (fun h => hne (Fin.ext h))
      ext
      dsimp only [c', Fin.val_castSucc]
      rw [dif_pos hlt]
    have hc' : ∀ v : Fin (n + 1) → ℕ, (∑ i, v i = m + 1) → ∀ i, v i = 0 → c' v ≠ i := by
      intro v hv i hi heq
      have hsum : ∑ j : Fin (n + 2), Fin.snoc v 0 j = m + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp [hv]
      have hne := hc (Fin.snoc v 0) hsum i.castSucc (by simp [hi])
      apply hne
      rw [← hc'_cast v hv, heq]
    let R_prev := Finset.univ.filter (fun T : KSimplex n m =>
      Function.Surjective (fun k => c' (bary m (cumul T k))))
    have hD_bdry_eq : D_bdry.card = R_prev.card := by
      symm
      refine Finset.card_bij (fun T _ => (embedSimplex T, (0 : Fin (n + 2)))) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R_prev] at hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          ⟨rfl, embedSimplex_bdry T⟩⟩
        intro col
        obtain ⟨k, hk⟩ := hT col
        refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
        dsimp only at hk ⊢
        rw [embedSimplex_bary T k, ← hc'_cast _ (sum_bary_cumul T k), hk]
      · intro T₁ _ T₂ _ h
        exact embedSimplex_injective (congrArg Prod.fst h)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D_bdry, D, isBdry] at hd
        obtain ⟨hdoor, hd0, hbdry⟩ := hd
        obtain ⟨T, hT⟩ := bdry_eq_embed d.1 hbdry
        refine ⟨T, ?_, Prod.ext hT hd0.symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R_prev]
        intro col
        have hd0_door : isDoor (fun k => c (bary m (cumul (embedSimplex T) k))) 0 := by
          rwa [hT, ← hd0]
        obtain ⟨k, hk0, hck⟩ := hd0_door col
        obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
        refine ⟨k', ?_⟩
        dsimp only at hck ⊢
        rw [embedSimplex_bary T k', ← hc'_cast _ (sum_bary_cumul T k')] at hck
        exact Fin.castSucc_injective (n + 1) hck
    have hIH : Odd R_prev.card := sperner_odd_rainbow n m c' hc'
    change Odd R.card
    rw [Nat.odd_iff] at hIH ⊢
    obtain ⟨r, hr⟩ := hD_int_even
    omega

/-! ### Part 6: Brouwer's Fixed-Point Theorem on `stdSimplex ℝ (Fin (n + 1))` -/

private noncomputable def gridPoint {n : ℕ} (m : ℕ) (v : Fin (n + 1) → ℕ)
    (hv : ∑ i, v i = m + 1) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun i => (v i : ℝ) / ((m + 1 : ℕ) : ℝ), by
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, hv]
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact div_self hpos⟩

private theorem brouwer_stdSimplex {n : ℕ}
    (g : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)))
    (hg : Continuous g) :
    ∃ x : stdSimplex ℝ (Fin (n + 1)), g x = x := by
  have hex_color : ∀ x : stdSimplex ℝ (Fin (n + 1)),
      ∃ i : Fin (n + 1), 0 < x.1 i ∧ (g x).1 i ≤ x.1 i := by
    intro x
    by_contra hnot
    push Not at hnot
    have hle : ∀ i : Fin (n + 1), x.1 i ≤ (g x).1 i := by
      intro i
      rcases eq_or_lt_of_le (x.2.1 i) with h0 | hpos
      · rw [← h0]; exact (g x).2.1 i
      · exact le_of_lt (hnot i hpos)
    have hex_pos : ∃ i : Fin (n + 1), 0 < x.1 i := by
      by_contra hall
      push Not at hall
      have hzero : ∀ i, x.1 i = 0 := fun i => le_antisymm (hall i) (x.2.1 i)
      have hsum : ∑ i : Fin (n + 1), x.1 i = 0 := by simp [hzero]
      linarith [x.2.2]
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hlt := Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hnot i₀ hi₀⟩
    linarith [x.2.2, (g x).2.2]
  choose color hcolor_pos hcolor_le using hex_color
  -- For each subdivision level m, Sperner yields vertices y m i with color i within 2/(m+1)
  have hlevel : ∀ m : ℕ, ∃ y : Fin (n + 1) → stdSimplex ℝ (Fin (n + 1)),
      (∀ i, (g (y i)).1 i ≤ (y i).1 i) ∧
      (∀ i r, |(y i).1 r - (y 0).1 r| ≤ 2 / ((m + 1 : ℕ) : ℝ)) := by
    intro m
    classical
    let c : (Fin (n + 1) → ℕ) → Fin (n + 1) := fun v =>
      if h : ∑ i, v i = m + 1 then color (gridPoint m v h) else 0
    have hc : ∀ v : Fin (n + 1) → ℕ, (∑ i, v i = m + 1) → ∀ i, v i = 0 → c v ≠ i := by
      intro v hv i hi heq
      have hpos := hcolor_pos (gridPoint m v hv)
      have hcv : c v = color (gridPoint m v hv) := dif_pos hv
      rw [hcv] at heq
      rw [heq] at hpos
      simp [gridPoint, hi] at hpos
    have hodd := sperner_odd_rainbow n m c hc
    have hpos_card : 0 < (Finset.univ.filter (fun S : KSimplex n m =>
        Function.Surjective (fun j => c (bary m (cumul S j))))).card := by
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos_card
    have hsurj : Function.Surjective (fun j => c (bary m (cumul S j))) :=
      (Finset.mem_filter.mp hS).2
    choose idx hidx using hsurj
    refine ⟨fun i => gridPoint m (bary m (cumul S (idx i))) (sum_bary_cumul S (idx i)), ?_, ?_⟩
    · intro i
      have hci : color (gridPoint m (bary m (cumul S (idx i))) (sum_bary_cumul S (idx i))) = i := by
        have h1 := hidx i
        simpa [c, sum_bary_cumul S (idx i)] using h1
      have hle := hcolor_le (gridPoint m (bary m (cumul S (idx i))) (sum_bary_cumul S (idx i)))
      rwa [hci] at hle
    · intro i r
      dsimp only [gridPoint]
      rw [← sub_div, abs_div]
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      rw [abs_of_pos hmpos]
      exact div_le_div_of_nonneg_right (bary_diff_le_two S (idx i) (idx 0) r) (le_of_lt hmpos)
  choose y hy_le hy_close using hlevel
  have hmem : ∀ m : ℕ, (y m 0).1 ∈ stdSimplex ℝ (Fin (n + 1)) := fun m => (y m 0).2
  obtain ⟨x_val, hx_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_stdSimplex ℝ (Fin (n + 1))).tendsto_subseq hmem
  let x : stdSimplex ℝ (Fin (n + 1)) := ⟨x_val, hx_mem⟩
  have hy_lim : ∀ i : Fin (n + 1), Filter.Tendsto (fun k => y (φ k) i) Filter.atTop (nhds x) := by
    intro i
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro r
    have h0 : Filter.Tendsto (fun k => (y (φ k) 0).1 r) Filter.atTop (nhds (x.1 r)) :=
      (tendsto_pi_nhds.mp hφ_lim) r
    have hzero : Filter.Tendsto (fun k => (y (φ k) i).1 r - (y (φ k) 0).1 r)
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hle := hy_close (φ k) i r
      have hφ_ge : k ≤ φ k := hφ_mono.id_le k
      have hm_gt : (2 / ε : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) ≤ ((φ k : ℕ) : ℝ) := by exact_mod_cast le_trans hk hφ_ge
        have h2 : ((φ k : ℕ) : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (φ k)
        linarith
      have hpos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (φ k))
      have hdiv : 2 / ((φ k + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ hpos]
        rw [div_lt_iff₀ hε] at hm_gt
        linarith
      exact lt_of_le_of_lt hle hdiv
    have hadd := hzero.add h0
    simpa [sub_add_cancel] using hadd
  have hgx_le : ∀ i : Fin (n + 1), (g x).1 i ≤ x.1 i := by
    intro i
    have hlim_g : Filter.Tendsto (fun k => (g (y (φ k) i)).1 i) Filter.atTop (nhds ((g x).1 i)) :=
      ((continuous_apply i).comp (continuous_subtype_val.comp hg)).continuousAt.tendsto.comp
        (hy_lim i)
    have hlim_y : Filter.Tendsto (fun k => (y (φ k) i).1 i) Filter.atTop (nhds (x.1 i)) :=
      ((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp (hy_lim i)
    exact le_of_tendsto_of_tendsto hlim_g hlim_y (Filter.Eventually.of_forall fun k => hy_le (φ k) i)
  have hgx_eq : ∀ i : Fin (n + 1), (g x).1 i = x.1 i := by
    have hsum_eq : ∑ i : Fin (n + 1), (g x).1 i = ∑ i : Fin (n + 1), x.1 i := by
      rw [(g x).2.2, x.2.2]
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hgx_le j)).mp hsum_eq i (Finset.mem_univ i)
  exact ⟨x, Subtype.ext (funext hgx_eq)⟩

private lemma rotL_iterate_val {n : ℕ} (i₀ : Fin (n + 1)) :
    ∀ k : ℕ, ((rotL n)^[k] i₀).1 = (i₀.1 + k) % (n + 1)
  | 0 => by simp [Nat.mod_eq_of_lt i₀.2]
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := rotL_iterate_val i₀ k
    by_cases hlt : ((rotL n)^[k] i₀).1 < n
    · rw [rotL_val_lt hlt, ih]
      have hlt' : (i₀.1 + k) % (n + 1) + 1 < n + 1 := by omega
      have hmod : ((i₀.1 + k) % (n + 1) + 1) % (n + 1) = (i₀.1 + k) % (n + 1) + 1 :=
        Nat.mod_eq_of_lt hlt'
      rw [← hmod, Nat.mod_add_mod, add_assoc]
    · have heq_last : (rotL n)^[k] i₀ = Fin.last n := by
        apply Fin.ext
        have := ((rotL n)^[k] i₀).2
        simp only [Fin.val_last]
        omega
      rw [heq_last, rotL_last]
      have hval_n : (i₀.1 + k) % (n + 1) = n := by
        rw [← ih, heq_last]; rfl
      have hmod : ((i₀.1 + k) % (n + 1) + 1) % (n + 1) = 0 := by
        rw [hval_n, Nat.mod_self]
      rw [Nat.mod_add_mod, add_assoc] at hmod
      exact hmod.symm

end Mo366734Proof

/-! ### Part 7: Main Theorem (Cyclic Shift Reduction) -/

theorem OMA.solution : type_of% @OMA.S_mo_366734.main := by
  intro n _hn ⟨f, hf_cont, hf_face⟩
  -- Pointwise zero-preservation from face-preservation
  have hf_zero : ∀ (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)),
      x.1 i = 0 → (f x).1.1 i = 0 := by
    intro x i hxi
    have hx_mem : x ∈ OMA.S_mo_366734.simplexFace n {j | j ≠ i} := by
      intro j hj
      have hji : j = i := by simpa using hj
      rwa [hji]
    exact hf_face {j | j ≠ i} x hx_mem i (by simp)
  -- Cyclic coordinate shift g(x)_i = f(x)_{shift⁻¹(i)}
  let shift : Equiv.Perm (Fin (n + 1)) := Mo366734Proof.rotL n
  let g : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)) := fun x =>
    ⟨fun i => (f x).1.1 (shift.symm i), by
      refine ⟨fun i => (f x).1.2.1 (shift.symm i), ?_⟩
      rw [Equiv.sum_comp shift.symm (fun j => (f x).1.1 j)]
      exact (f x).1.2.2⟩
  have hg_cont : Continuous g := by
    apply Continuous.subtype_mk
    rw [continuous_pi_iff]
    intro i
    exact ((continuous_apply (shift.symm i)).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp hf_cont)))
  obtain ⟨x, hgx⟩ := Mo366734Proof.brouwer_stdSimplex g hg_cont
  -- If g x = x, then f(x)_i = 0 propagates around the entire (n + 1)-cycle
  have hstep : ∀ i : Fin (n + 1), (f x).1.1 i = 0 → (f x).1.1 (shift i) = 0 := by
    intro i hfi
    have hx_next : x.1 (shift i) = 0 := by
      have hgx_i : (g x).1 (shift i) = x.1 (shift i) :=
        congrArg (fun y : stdSimplex ℝ (Fin (n + 1)) => y.1 (shift i)) hgx
      rw [← hgx_i]
      simpa [g] using hfi
    exact hf_zero x (shift i) hx_next
  obtain ⟨i₀, hi₀⟩ := (f x).2
  have hiter : ∀ k : ℕ, (f x).1.1 (shift^[k] i₀) = 0 := by
    intro k
    induction k with
    | zero => exact hi₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  have hall_zero : ∀ j : Fin (n + 1), (f x).1.1 j = 0 := by
    intro j
    let k := j.1 + (n + 1) - i₀.1
    have hk : shift^[k] i₀ = j := by
      apply Fin.ext
      rw [Mo366734Proof.rotL_iterate_val i₀ k]
      have hsum : i₀.1 + k = j.1 + (n + 1) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    rw [← hk]
    exact hiter k
  have hsum0 : ∑ j : Fin (n + 1), (f x).1.1 j = 0 := by simp [hall_zero]
  linarith [(f x).1.2.2]
