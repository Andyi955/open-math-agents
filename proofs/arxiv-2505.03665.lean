import OMAStatements.S_arxiv_2505_03665
import Mathlib

namespace OMA.P_arxiv_2505_03665

open scoped BigOperators
open OMA.S_arxiv_2505_03665

/-!
### Section 1: Permutation Restrictions, Signs, Cycles, and Multinomial Fiber Counting
-/

private noncomputable def restrictPerm {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (B : Finset α) (hB : ∀ x ∈ B, τ x ∈ B) : Equiv.Perm B :=
  Equiv.ofBijective (fun x : B => ⟨τ x.1, hB x.1 x.2⟩) <| by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    exact Subtype.ext (τ.injective (congr_arg Subtype.val hxy))

@[simp]
private lemma restrictPerm_apply {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (B : Finset α) (hB : ∀ x ∈ B, τ x ∈ B) (x : B) :
    (restrictPerm τ B hB x).1 = τ x.1 := rfl

private lemma mem_of_mem_inv {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (B : Finset α) (hB : ∀ x ∈ B, τ x ∈ B) :
    ∀ x ∈ B, τ⁻¹ x ∈ B := by
  have himg : B.image τ = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hB x hx
    · rw [Finset.card_image_of_injective B τ.injective]
  intro y hy
  rw [← himg] at hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  simpa using hx

private lemma sign_permCongr' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (τ : Equiv.Perm α) :
    Equiv.Perm.sign (e.permCongr τ) = Equiv.Perm.sign τ :=
  Equiv.Perm.sign_permCongr e τ

private lemma sign_restrictPerm_union {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (B₁ B₂ : Finset α) (hdisj : Disjoint B₁ B₂)
    (h1 : ∀ x ∈ B₁, τ x ∈ B₁) (h2 : ∀ x ∈ B₂, τ x ∈ B₂) :
    Equiv.Perm.sign (restrictPerm τ (B₁ ∪ B₂) fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (h1 x h)
      · exact Finset.mem_union_right _ (h2 x h)) =
    Equiv.Perm.sign (restrictPerm τ B₁ h1) * Equiv.Perm.sign (restrictPerm τ B₂ h2) := by
  let e : (B₁ ⊕ B₂) ≃ ↥(B₁ ∪ B₂) :=
    { toFun := fun s => match s with
        | Sum.inl x => ⟨x.1, Finset.mem_union_left _ x.2⟩
        | Sum.inr y => ⟨y.1, Finset.mem_union_right _ y.2⟩
      invFun := fun z =>
        if h : z.1 ∈ B₁ then Sum.inl ⟨z.1, h⟩
        else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hnot : y.1 ∉ B₁ := Finset.disjoint_right.mp hdisj y.2
          simp [hnot]
      right_inv := fun z => by
        by_cases h : z.1 ∈ B₁ <;> simp [h] }
  have hconj : e.permCongr (Equiv.sumCongr (restrictPerm τ B₁ h1) (restrictPerm τ B₂ h2)) =
      restrictPerm τ (B₁ ∪ B₂) (fun x hx => by
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_union_left _ (h1 x h)
        · exact Finset.mem_union_right _ (h2 x h)) := by
    ext z
    by_cases h : z.1 ∈ B₁ <;> simp [e, h]
  rw [← hconj, sign_permCongr', Equiv.Perm.sign_sumCongr]

private lemma sum_sign_perm_fin (s : ℕ) :
    ∑ τ : Equiv.Perm (Fin s), ((Equiv.Perm.sign τ : ℤ) : ℚ) =
      if s ≤ 1 then 1 else 0 := by
  by_cases hs : s ≤ 1
  · simp only [hs, ↓reduceIte]
    have hsub : Subsingleton (Fin s) := ⟨fun a b => Fin.ext (by omega)⟩
    have hperm : Unique (Equiv.Perm (Fin s)) := inferInstance
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin s))]
    · simp
    · intro τ _ hne; exact absurd (Subsingleton.elim τ 1) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hs, ↓reduceIte]
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let sw : Equiv.Perm (Fin s) := Equiv.swap i0 i1
    have hsw_sign : ((Equiv.Perm.sign sw : ℤ) : ℚ) = -1 := by
      simp [sw, Equiv.Perm.sign_swap hne]
    set S : ℚ := ∑ τ : Equiv.Perm (Fin s), ((Equiv.Perm.sign τ : ℤ) : ℚ)
    have hneg : S = -S := by
      calc S = ∑ τ : Equiv.Perm (Fin s), ((Equiv.Perm.sign (sw * τ) : ℤ) : ℚ) := by
            symm
            exact Equiv.sum_comp (Equiv.mulLeft sw) (fun τ => ((Equiv.Perm.sign τ : ℤ) : ℚ))
        _ = ∑ τ : Equiv.Perm (Fin s), -((Equiv.Perm.sign τ : ℤ) : ℚ) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [map_mul, Units.val_mul, Int.cast_mul, hsw_sign, neg_one_mul]
        _ = -S := Finset.sum_neg_distrib _
    linarith

private lemma neg_one_pow_mul_sign_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (x0 : α) (B : Finset α)
    (hB_orb : ∀ y : α, y ∈ B ↔ ∃ k : ℕ, τ^[k] x0 = y) :
    (-1 : ℚ) ^ B.card * ((Equiv.Perm.sign (restrictPerm τ B (fun y hy => by
      rcases (hB_orb y).mp hy with ⟨k, rfl⟩
      exact (hB_orb _).mpr ⟨k + 1, Function.iterate_succ_apply' τ k x0⟩)) : ℤ) : ℚ) = -1 := by
  have hB_inv : ∀ y ∈ B, τ y ∈ B := fun y hy => by
    rcases (hB_orb y).mp hy with ⟨k, rfl⟩
    exact (hB_orb _).mpr ⟨k + 1, Function.iterate_succ_apply' τ k x0⟩
  set σ := restrictPerm τ B hB_inv
  have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩
  by_cases h1 : B.card = 1
  · have hsub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by simpa [Fintype.card_coe] using le_of_eq h1)
    have hσ1 : σ = 1 := Subsingleton.elim σ 1
    rw [h1, hσ1]; norm_num
  · have hcyc : σ.IsCycle := by
      refine ⟨⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩, ?_, ?_⟩
      · intro hfix
        have hsub : B = {x0} := by
          ext y
          rw [hB_orb, Finset.mem_singleton]
          constructor
          · rintro ⟨k, rfl⟩
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply', ih]
              exact congr_arg Subtype.val hfix
          · rintro rfl; exact ⟨0, rfl⟩
        rw [hsub, Finset.card_singleton] at h1
        exact h1 rfl
      · intro y hy
        rcases (hB_orb y.1).mp y.2 with ⟨k, hk⟩
        refine ⟨(k : ℤ), ?_⟩
        ext
        have hiter : ∀ m : ℕ, (σ ^ m) ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩ =
            ⟨τ^[m] x0, (hB_orb _).mpr ⟨m, rfl⟩⟩ := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihm]
            ext; simp [σ, Function.iterate_succ_apply']
        rw [zpow_natCast, hiter k]
        exact hk
    have hsupp : σ.support = Finset.univ := by
      ext y
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      intro hfix
      rcases (hB_orb y.1).mp y.2 with ⟨k, hk⟩
      have hfix0 : σ ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩ = ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩ := by
        have hiter : ∀ m : ℕ, (σ ^ m) ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩ =
            ⟨τ^[m] x0, (hB_orb _).mpr ⟨m, rfl⟩⟩ := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihm]
            ext; simp [σ, Function.iterate_succ_apply']
        have hy_eq : y = (σ ^ k) ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩ := Subtype.ext (by rw [hiter k]; exact hk.symm)
        rw [hy_eq] at hfix
        have h1' : (σ ^ k) (σ ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩) = (σ ^ k) ⟨x0, (hB_orb x0).mpr ⟨0, rfl⟩⟩ := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
          exact hfix
        exact (σ ^ k).injective h1'
      have hsub : B = {x0} := by
        ext z
        rw [hB_orb, Finset.mem_singleton]
        constructor
        · rintro ⟨m, rfl⟩
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih]
            exact congr_arg Subtype.val hfix0
        · rintro rfl; exact ⟨0, rfl⟩
      rw [hsub, Finset.card_singleton] at h1
      exact h1 rfl
    have hsign := hcyc.sign
    rw [hsupp, Finset.card_univ, Fintype.card_coe] at hsign
    have hsignQ : ((Equiv.Perm.sign σ : ℤ) : ℚ) = -(-1 : ℚ) ^ B.card := by
      rw [hsign, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      push_cast
      ring
    rw [hsignQ, mul_neg, ← mul_pow]
    norm_num

private noncomputable def signOn {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (B : Finset α) : ℚ := by
  classical
  exact if h : ∀ x ∈ B, τ x ∈ B then
    (-1 : ℚ) ^ B.card * ((Equiv.Perm.sign (restrictPerm τ B h) : ℤ) : ℚ)
  else 0

private lemma signOn_eq {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (B : Finset α) (hB : ∀ x ∈ B, τ x ∈ B) :
    signOn τ B = (-1 : ℚ) ^ B.card * ((Equiv.Perm.sign (restrictPerm τ B hB) : ℤ) : ℚ) := by
  unfold signOn
  rw [dif_pos hB]

private lemma signOn_empty {α : Type*} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) :
    signOn τ ∅ = 1 := by
  have h : ∀ x ∈ (∅ : Finset α), τ x ∈ (∅ : Finset α) := fun _ hx => absurd hx (Finset.notMem_empty _)
  rw [signOn_eq τ ∅ h, Finset.card_empty, pow_zero, one_mul]
  have h1 : restrictPerm τ ∅ h = 1 := Subsingleton.elim _ _
  rw [h1]; simp

private lemma signOn_union {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (B₁ B₂ : Finset α) (hdisj : Disjoint B₁ B₂)
    (h1 : ∀ x ∈ B₁, τ x ∈ B₁) (h2 : ∀ x ∈ B₂, τ x ∈ B₂) :
    signOn τ (B₁ ∪ B₂) = signOn τ B₁ * signOn τ B₂ := by
  have hu : ∀ x ∈ B₁ ∪ B₂, τ x ∈ B₁ ∪ B₂ := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (h1 x h)
    · exact Finset.mem_union_right _ (h2 x h)
  rw [signOn_eq τ (B₁ ∪ B₂) hu, signOn_eq τ B₁ h1, signOn_eq τ B₂ h2,
    Finset.card_union_of_disjoint hdisj, pow_add, sign_restrictPerm_union τ B₁ B₂ hdisj h1 h2,
    Units.val_mul, Int.cast_mul]
  ring

private lemma signOn_permCongr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (τ : Equiv.Perm α) (B : Finset α) :
    signOn (e.permCongr τ) (B.map e.toEmbedding) = signOn τ B := by
  by_cases hB : ∀ x ∈ B, τ x ∈ B
  · have hB' : ∀ y ∈ B.map e.toEmbedding, (e.permCongr τ) y ∈ B.map e.toEmbedding := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      refine Finset.mem_map.mpr ⟨τ x, hB x hx, ?_⟩
      simp [Equiv.permCongr_apply]
    rw [signOn_eq _ _ hB', signOn_eq _ _ hB, Finset.card_map]
    let eB : B ≃ ↥(B.map e.toEmbedding) :=
      { toFun := fun x => ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨e.symm y.1, by
          rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          have : e.symm y.1 = x := by rw [← hxy]; simp
          simpa [this] using hx⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    have hconj : eB.permCongr (restrictPerm τ B hB) = restrictPerm (e.permCongr τ) (B.map e.toEmbedding) hB' := by
      ext y
      simp [eB, Equiv.permCongr_apply]
    rw [← hconj, sign_permCongr']
  · have hB' : ¬ ∀ y ∈ B.map e.toEmbedding, (e.permCongr τ) y ∈ B.map e.toEmbedding := by
      intro h
      apply hB
      intro x hx
      have hy := h (e x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases Finset.mem_map.mp hy with ⟨z, hz, hze⟩
      have hzx : z = τ x := e.injective (by simpa [Equiv.permCongr_apply] using hze)
      exact hzx ▸ hz
    unfold signOn
    rw [dif_neg hB', dif_neg hB]

private lemma sum_signOn_inv_subsets {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (D : Finset α) (hD : ∀ x ∈ D, τ x ∈ D) :
    ∑ B ∈ D.powerset.filter (fun B => ∀ x ∈ B, τ x ∈ B), signOn τ B =
      if D = ∅ then 1 else 0 := by
  classical
  by_cases hDe : D = ∅
  · subst hDe
    have hfilt : (∅ : Finset α).powerset.filter (fun B => ∀ x ∈ B, τ x ∈ B) = {∅} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun x hx => by rw [h] at hx; exact absurd hx (Finset.notMem_empty _)⟩⟩
    rw [hfilt, Finset.sum_singleton, signOn_empty]
    simp
  · simp only [hDe, ↓reduceIte]
    obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
    let orb : Finset α := Finset.univ.filter (fun y => ∃ k : ℕ, τ^[k] x0 = y)
    have horb_sub : orb ⊆ D := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨k, rfl⟩
      clear hy
      induction k with
      | zero => exact hx0
      | succ k ih => rw [Function.iterate_succ_apply']; exact hD _ ih
    have horb_inv : ∀ y ∈ orb, τ y ∈ orb := fun y hy => by
      rcases (Finset.mem_filter.mp hy).2 with ⟨k, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, Function.iterate_succ_apply' τ k x0⟩
    have horb_all_or_none : ∀ (B : Finset α), (∀ x ∈ B, τ x ∈ B) →
        orb ⊆ B ∨ Disjoint orb B := by
      intro B hB
      by_cases hx : x0 ∈ B
      · left
        intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨k, rfl⟩
        clear hy
        induction k with
        | zero => exact hx
        | succ k ih => rw [Function.iterate_succ_apply']; exact hB _ ih
      · right
        rw [Finset.disjoint_left]
        intro y hy hyB
        rcases (Finset.mem_filter.mp hy).2 with ⟨k, rfl⟩
        have hback : ∀ m : ℕ, τ^[m] x0 ∈ B → x0 ∈ B := by
          intro m
          induction m with
          | zero => intro h; exact h
          | succ m ih =>
            intro hm
            rw [Function.iterate_succ_apply'] at hm
            have hprev : τ⁻¹ (τ (τ^[m] x0)) ∈ B := mem_of_mem_inv τ B hB _ hm
            simpa using ih (by simpa using hprev)
        exact hx (hback k hyB)
    have horb_sign : signOn τ orb = -1 := by
      rw [signOn_eq τ orb horb_inv]
      exact neg_one_pow_mul_sign_cycle τ x0 orb (fun y => by simp [orb])
    set dom := D.powerset.filter (fun B => ∀ x ∈ B, τ x ∈ B)
    let fB : Finset α → Finset α := fun B => if orb ⊆ B then B \ orb else B ∪ orb
    have hfB_mem : ∀ B ∈ dom, fB B ∈ dom := by
      intro B hB
      simp only [dom, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
      by_cases hsub : orb ⊆ B
      · simp only [fB, hsub, ↓reduceIte]
        refine ⟨Finset.Subset.trans Finset.sdiff_subset hB.1, fun x hx => ?_⟩
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hB.2 x hx.1, fun hτo => hx.2 ?_⟩
        have := mem_of_mem_inv τ orb horb_inv (τ x) hτo
        simpa using this
      · simp only [fB, hsub, ↓reduceIte]
        refine ⟨Finset.union_subset hB.1 horb_sub, fun x hx => ?_⟩
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (hB.2 x h1)
        · exact Finset.mem_union_right _ (horb_inv x h2)
    have hfB_invol : ∀ B ∈ dom, fB (fB B) = B := by
      intro B hB
      have hBinv : ∀ x ∈ B, τ x ∈ B := (Finset.mem_filter.mp hB).2
      rcases horb_all_or_none B hBinv with hsub | hdisj
      · have hnot : ¬ orb ⊆ B \ orb := by
          intro h
          have hx0o : x0 ∈ orb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
          exact (Finset.mem_sdiff.mp (h hx0o)).2 hx0o
        simp only [fB, hsub, ↓reduceIte, hnot]
        exact Finset.sdiff_union_of_subset hsub
      · have hnot : ¬ orb ⊆ B := by
          intro h
          have hx0o : x0 ∈ orb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
          exact Finset.disjoint_left.mp hdisj hx0o (h hx0o)
        have hsub2 : orb ⊆ B ∪ orb := Finset.subset_union_right
        simp only [fB, hnot, ↓reduceIte, hsub2]
        exact Finset.union_sdiff_cancel_right hdisj.symm
    have hfB_neg : ∀ B ∈ dom, signOn τ (fB B) = -signOn τ B := by
      intro B hB
      have hBinv : ∀ x ∈ B, τ x ∈ B := (Finset.mem_filter.mp hB).2
      rcases horb_all_or_none B hBinv with hsub | hdisj
      · simp only [fB, hsub, ↓reduceIte]
        have hsdiff_inv : ∀ x ∈ B \ orb, τ x ∈ B \ orb := fun x hx => by
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hBinv x hx.1, fun hτo => hx.2 ?_⟩
          have := mem_of_mem_inv τ orb horb_inv (τ x) hτo
          simpa using this
        have h1 : signOn τ B = signOn τ (B \ orb) * signOn τ orb := by
          conv_lhs => rw [← Finset.sdiff_union_of_subset hsub]
          exact signOn_union τ (B \ orb) orb Finset.sdiff_disjoint hsdiff_inv horb_inv
        rw [h1, horb_sign]; ring
      · have hnot : ¬ orb ⊆ B := by
          intro h
          have hx0o : x0 ∈ orb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
          exact Finset.disjoint_left.mp hdisj hx0o (h hx0o)
        simp only [fB, hnot, ↓reduceIte]
        rw [signOn_union τ B orb hdisj.symm hBinv horb_inv, horb_sign]; ring
    set S : ℚ := ∑ B ∈ dom, signOn τ B
    have hneg : S = -S := by
      have hbij : ∑ B ∈ dom, signOn τ (fB B) = ∑ B ∈ dom, signOn τ B := by
        refine Finset.sum_nbij fB hfB_mem ?_ ?_ (fun _ _ => rfl)
        · intro B1 h1 B2 h2 heq
          rw [← hfB_invol B1 h1, ← hfB_invol B2 h2, heq]
        · intro B hB
          exact ⟨fB B, hfB_mem B hB, hfB_invol B hB⟩
      calc S = ∑ B ∈ dom, signOn τ (fB B) := hbij.symm
        _ = ∑ B ∈ dom, -signOn τ B := Finset.sum_congr rfl hfB_neg
        _ = -S := Finset.sum_neg_distrib _
    linarith

/-!
### Section 1b: Cycle Representatives, Multinomial Fiber Counting, and Conjugation-Invariant Weights
-/

private noncomputable def cycleOrb {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun j => ρ.SameCycle i j)

private noncomputable def cycleLen {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) : ℕ :=
  (cycleOrb ρ i).card

private noncomputable def cycleReps {k : ℕ} (ρ : Equiv.Perm (Fin k)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j : Fin k, ρ.SameCycle i j → i ≤ j)

private lemma mem_cycleOrb_iff {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i j : Fin k) :
    j ∈ cycleOrb ρ i ↔ ρ.SameCycle i j := by
  classical
  simp [cycleOrb]

private lemma cycleOrb_nonempty {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) :
    (cycleOrb ρ i).Nonempty :=
  ⟨i, (mem_cycleOrb_iff ρ i i).mpr (Equiv.Perm.SameCycle.refl ρ i)⟩

private lemma cycleLen_pos {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) :
    0 < cycleLen ρ i :=
  Finset.card_pos.mpr (cycleOrb_nonempty ρ i)

private lemma cycleOrb_eq_of_sameCycle {k : ℕ} {ρ : Equiv.Perm (Fin k)} {i j : Fin k}
    (h : ρ.SameCycle i j) : cycleOrb ρ i = cycleOrb ρ j := by
  ext x
  simp only [mem_cycleOrb_iff]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma cycleOrb_apply {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) :
    cycleOrb ρ (ρ i) = cycleOrb ρ i :=
  (cycleOrb_eq_of_sameCycle ⟨1, by simp⟩).symm

private lemma cycleLen_eq_minimalPeriod {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) :
    cycleLen ρ i = Function.minimalPeriod ρ i := by
  have hper_ord : Function.IsPeriodicPt ρ (orderOf ρ) i := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hper_pos : 0 < Function.minimalPeriod ρ i :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf ρ, orderOf_pos ρ, hper_ord⟩
  have hmem_orb : ∀ t : ℕ, (ρ ^ t) i ∈ cycleOrb ρ i := fun t =>
    (mem_cycleOrb_iff ρ i _).mpr ⟨(t : ℤ), by simp⟩
  have hbij : (cycleOrb ρ i).card = (Finset.range (Function.minimalPeriod ρ i)).card := by
    symm
    refine Finset.card_bij (fun t _ => ρ^[t] i) ?_ ?_ ?_
    · intro t _
      rw [← Equiv.Perm.coe_pow]
      exact hmem_orb t
    · intro t1 h1 t2 h2 heq
      simp only [Finset.mem_range] at h1 h2
      by_contra hne
      have haux : ∀ a b, a < b → b < Function.minimalPeriod ρ i → ρ^[a] i = ρ^[b] i → False := by
        intro a b hab hbm hEq
        have hEq' : (ρ ^ a) i = (ρ ^ b) i := by simpa [Equiv.Perm.coe_pow] using hEq
        have hdiff : (ρ ^ (b - a)) i = i := by
          have h1' : (ρ ^ a) ((ρ ^ (b - a)) i) = (ρ ^ a) i := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
            exact hEq'.symm
          exact (ρ ^ a).injective h1'
        have hper_ba : Function.IsPeriodicPt (⇑ρ) (b - a) i := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
          exact hdiff
        have hle := hper_ba.minimalPeriod_le (by omega)
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux t1 t2 hlt h2 heq
      · exact haux t2 t1 hgt h1 heq.symm
    · intro j hj
      rw [mem_cycleOrb_iff] at hj
      obtain ⟨z, rfl⟩ := hj
      set d := Function.minimalPeriod ρ i
      have hz_nat : ∃ m : ℕ, (ρ ^ z) i = ρ^[m] i := by
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := ρ) ⟨z, rfl⟩
        exact ⟨m, by rw [← Equiv.Perm.coe_pow]; exact hm.symm⟩
      rcases hz_nat with ⟨m, hm⟩
      refine ⟨m % d, Finset.mem_range.mpr (Nat.mod_lt m hper_pos), ?_⟩
      rw [hm, Function.iterate_mod_minimalPeriod_eq]
  rw [cycleLen, hbij, Finset.card_range]

private lemma pow_cycleLen_apply {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) :
    (ρ ^ cycleLen ρ i) i = i := by
  rw [cycleLen_eq_minimalPeriod, Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod ρ i

private lemma mem_cycleReps_iff {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) :
    i ∈ cycleReps ρ ↔ ∀ j : Fin k, ρ.SameCycle i j → i ≤ j := by
  classical
  simp [cycleReps]

private lemma exists_unique_cycleRep {k : ℕ} (ρ : Equiv.Perm (Fin k)) (j : Fin k) :
    ∃! i, i ∈ cycleReps ρ ∧ ρ.SameCycle i j := by
  set r := (cycleOrb ρ j).min' (cycleOrb_nonempty ρ j)
  have hr_mem : r ∈ cycleOrb ρ j := Finset.min'_mem _ _
  have hr_sc : ρ.SameCycle r j := ((mem_cycleOrb_iff ρ j r).mp hr_mem).symm
  refine ⟨r, ⟨?_, hr_sc⟩, ?_⟩
  · rw [mem_cycleReps_iff]
    intro x hx
    exact Finset.min'_le _ x ((mem_cycleOrb_iff ρ j x).mpr (hr_sc.symm.trans hx))
  · rintro i ⟨hi_rep, hi_sc⟩
    have h1 : r ≤ i := Finset.min'_le _ i ((mem_cycleOrb_iff ρ j i).mpr hi_sc.symm)
    have h2 : i ≤ r := (mem_cycleReps_iff ρ i).mp hi_rep r (hi_sc.trans hr_sc.symm)
    exact le_antisymm h2 h1

private lemma sum_cycleLen_cycleReps {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    ∑ i ∈ cycleReps ρ, cycleLen ρ i = k := by
  have hunion : (cycleReps ρ).biUnion (cycleOrb ρ) = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨i, ⟨hi_rep, hi_sc⟩, _⟩ := exists_unique_cycleRep ρ j
    exact ⟨i, hi_rep, (mem_cycleOrb_iff ρ i j).mpr hi_sc⟩
  have hdisj : Set.PairwiseDisjoint (cycleReps ρ : Set (Fin k)) (cycleOrb ρ) := by
    intro i hi j hj hij
    change Disjoint (cycleOrb ρ i) (cycleOrb ρ j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [mem_cycleOrb_iff] at hxi hxj
    obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρ x
    exact hij ((huniq i ⟨hi, hxi⟩).trans (huniq j ⟨hj, hxj⟩).symm)
  have hcard := Finset.card_biUnion hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

private lemma card_fun_with_fiber_sizes :
    ∀ (k n : ℕ) (sz : Fin k → ℕ), ∑ j : Fin k, sz j = n →
      Fintype.card {f : Fin n → Fin k // ∀ j : Fin k, (Finset.univ.filter (fun x => f x = j)).card = sz j} *
        ∏ j : Fin k, (sz j).factorial = n.factorial := by
  intro k
  induction k with
  | zero =>
    intro n sz hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, mul_one] at hsum ⊢
    subst hsum
    have huniq : Unique {f : Fin 0 → Fin 0 // ∀ j : Fin 0, (Finset.univ.filter (fun x => f x = j)).card = sz j} :=
      { default := ⟨Fin.elim0, fun j => j.elim0⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun x => x.elim0) }
    simp [Fintype.card_unique]
  | succ k ih =>
    intro n sz hsum
    rw [Fin.sum_univ_succ] at hsum
    rw [Fin.prod_univ_succ]
    have hle : sz 0 ≤ n := by omega
    set S0 := (Finset.univ : Finset (Fin n)).powersetCard (sz 0)
    have hbij : Fintype.card {f : Fin n → Fin (k + 1) // ∀ j, (Finset.univ.filter (fun x => f x = j)).card = sz j} =
        ∑ A : S0,
          Fintype.card {g : {x : Fin n // x ∉ A.1} → Fin k //
            ∀ j : Fin k, (Finset.univ.filter (fun x => g x = j)).card = sz j.succ} := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨f, hf⟩ =>
            let A : Finset (Fin n) := Finset.univ.filter (fun x => f x = 0)
            have hA : A ∈ S0 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf 0⟩
            ⟨⟨A, hA⟩, ⟨fun x => (f x.1).pred (by
              intro h0
              exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)),
              fun j => by
                have h1 : (Finset.univ.filter (fun x : {x : Fin n // x ∉ A} =>
                    (f x.1).pred (fun h0 => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)) = j)).card =
                    (Finset.univ.filter (fun x : Fin n => f x = j.succ)).card := by
                  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                  · intro x hx
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                    rw [← hx, Fin.succ_pred]
                  · intro x1 _ x2 _ heq; exact Subtype.ext heq
                  · intro x hx
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                    have hxA : x ∉ A := by
                      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [hx]; exact Fin.succ_ne_zero j
                    refine ⟨⟨x, hxA⟩, ?_, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact Fin.succ_inj.mp (by rw [Fin.succ_pred]; exact hx)
                rw [h1, hf j.succ]⟩⟩
          invFun := fun ⟨⟨A, hA⟩, ⟨g, hg⟩⟩ =>
            ⟨fun x => if h : x ∈ A then 0 else (g ⟨x, h⟩).succ, fun j => by
              refine Fin.cases ?_ ?_ j
              · have h1 : Finset.univ.filter (fun x : Fin n => (if h : x ∈ A then (0 : Fin (k + 1)) else (g ⟨x, h⟩).succ) = 0) = A := by
                  ext x
                  by_cases hx : x ∈ A <;> simp [hx, Fin.succ_ne_zero]
                rw [h1]
                exact (Finset.mem_powersetCard.mp hA).2
              · intro j'
                have h1 : (Finset.univ.filter (fun x : Fin n =>
                    (if h : x ∈ A then (0 : Fin (k + 1)) else (g ⟨x, h⟩).succ) = j'.succ)).card =
                    (Finset.univ.filter (fun x : {x : Fin n // x ∉ A} => g x = j')).card := by
                  symm
                  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                  · intro x hx
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                    simp [x.2, hx]
                  · intro x1 _ x2 _ heq; exact Subtype.ext heq
                  · intro x hx
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                    have hxA : x ∉ A := by
                      intro hmem
                      simp only [hmem, ↓reduceDIte] at hx
                      exact Fin.succ_ne_zero j' hx.symm
                    simp only [hxA, ↓reduceDIte, Fin.succ_inj] at hx
                    exact ⟨⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
                rw [h1, hg j']⟩
          left_inv := fun ⟨f, hf⟩ => by
            ext x
            by_cases hx : f x = 0
            · simp [hx]
            · simp [hx]
          right_inv := fun ⟨⟨A, hA⟩, ⟨g, hg⟩⟩ => by
            have hA_eq : Finset.univ.filter (fun x : Fin n =>
                (if h : x ∈ A then (0 : Fin (k + 1)) else (g ⟨x, h⟩).succ) = 0) = A := by
              ext x
              by_cases hx : x ∈ A <;> simp [hx, Fin.succ_ne_zero]
            have hheq : ∀ (A' : Finset (Fin n)) (hA' : A' ∈ S0)
                (g' : {x : Fin n // x ∉ A'} → Fin k)
                (hg' : ∀ j : Fin k, (Finset.univ.filter (fun x => g' x = j)).card = sz j.succ),
                A' = A → (∀ x (hx' : x ∉ A') (hx : x ∉ A), g' ⟨x, hx'⟩ = g ⟨x, hx⟩) →
                (⟨⟨A', hA'⟩, ⟨g', hg'⟩⟩ : Σ A : S0, {g : {x : Fin n // x ∉ A.1} → Fin k //
                  ∀ j : Fin k, (Finset.univ.filter (fun x => g x = j)).card = sz j.succ}) =
                ⟨⟨A, hA⟩, ⟨g, hg⟩⟩ := by
              intro A' hA' g' hg' hEq hfg
              subst hEq
              congr 1
              exact Subtype.ext (funext fun ⟨x, hx⟩ => hfg x hx hx)
            exact hheq _ _ _ _ hA_eq (fun x hx' hx => by simp [hx]) }
    have hterm : ∀ A : S0,
        Fintype.card {g : {x : Fin n // x ∉ A.1} → Fin k //
          ∀ j : Fin k, (Finset.univ.filter (fun x => g x = j)).card = sz j.succ} *
          ∏ j : Fin k, (sz j.succ).factorial = (n - sz 0).factorial := by
      intro ⟨A, hA⟩
      have hcardA : A.card = sz 0 := (Finset.mem_powersetCard.mp hA).2
      have hcard_compl : Fintype.card {x : Fin n // x ∉ A} = n - sz 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcardA]
      let e : {x : Fin n // x ∉ A} ≃ Fin (n - sz 0) := Fintype.equivFinOfCardEq hcard_compl
      have heq_card : Fintype.card {g : {x : Fin n // x ∉ A} → Fin k //
          ∀ j : Fin k, (Finset.univ.filter (fun x => g x = j)).card = sz j.succ} =
          Fintype.card {g : Fin (n - sz 0) → Fin k //
            ∀ j : Fin k, (Finset.univ.filter (fun x => g x = j)).card = sz j.succ} := by
        refine Fintype.card_congr
          { toFun := fun ⟨g, hg⟩ => ⟨fun y => g (e.symm y), fun j => by
              have h1 : (Finset.univ.filter (fun y => g (e.symm y) = j)).card =
                  (Finset.univ.filter (fun x => g x = j)).card := by
                refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
                · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
                · intro y1 _ y2 _ h; exact e.symm.injective h
                · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  exact ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩
              rw [h1, hg j]⟩
            invFun := fun ⟨g, hg⟩ => ⟨fun x => g (e x), fun j => by
              have h1 : (Finset.univ.filter (fun x => g (e x) = j)).card =
                  (Finset.univ.filter (fun y => g y = j)).card := by
                refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
                · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
                · intro x1 _ x2 _ h; exact e.injective h
                · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                  exact ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩
              rw [h1, hg j]⟩
            left_inv := fun ⟨g, _⟩ => by ext x; simp
            right_inv := fun ⟨g, _⟩ => by ext y; simp }
      rw [heq_card]
      exact ih (n - sz 0) (fun j => sz j.succ) (by omega)
    rw [hbij, Finset.sum_mul]
    have h1 : ∑ A : S0,
        Fintype.card {g : {x : Fin n // x ∉ A.1} → Fin k //
          ∀ j : Fin k, (Finset.univ.filter (fun x => g x = j)).card = sz j.succ} *
          ((sz 0).factorial * ∏ j : Fin k, (sz j.succ).factorial) =
        ∑ _A : S0, (sz 0).factorial * (n - sz 0).factorial := by
      refine Finset.sum_congr rfl fun A _ => ?_
      calc _ = (sz 0).factorial * (Fintype.card {g : {x : Fin n // x ∉ A.1} → Fin k //
            ∀ j : Fin k, (Finset.univ.filter (fun x => g x = j)).card = sz j.succ} *
            ∏ j : Fin k, (sz j.succ).factorial) := by ring
        _ = (sz 0).factorial * (n - sz 0).factorial := by rw [hterm A]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc n.choose (sz 0) * ((sz 0).factorial * (n - sz 0).factorial)
        = n.choose (sz 0) * (sz 0).factorial * (n - sz 0).factorial := by ring
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hle

private def IsConjInv (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ) : Prop :=
  ∀ (m : ℕ) (τ π : Equiv.Perm (Fin m)), w m (π.permCongr τ) = w m τ

private noncomputable def evalW (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ)
    {α : Type*} [Fintype α] (τ : Equiv.Perm α) : ℚ :=
  w (Fintype.card α) ((Fintype.equivFin α).permCongr τ)

private lemma evalW_eq_of_equiv {w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ} (hw : IsConjInv w)
    {α : Type*} [Fintype α] (τ : Equiv.Perm α) {m : ℕ} (e : α ≃ Fin m) :
    evalW w τ = w m (e.permCongr τ) := by
  have hcard : Fintype.card α = m := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  subst hcard
  unfold evalW
  let π : Equiv.Perm (Fin (Fintype.card α)) := e.symm.trans (Fintype.equivFin α)
  have hcomp : π.permCongr (e.permCongr τ) = (Fintype.equivFin α).permCongr τ := by
    ext x
    simp [π, Equiv.permCongr_apply]
  rw [← hcomp, hw]

private lemma evalW_permCongr {w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ} (hw : IsConjInv w)
    {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (τ : Equiv.Perm α) :
    evalW w (e.permCongr τ) = evalW w τ := by
  rw [evalW_eq_of_equiv hw (e.permCongr τ) (e.symm.trans (Fintype.equivFin α))]
  unfold evalW
  congr 1
  ext x
  simp [Equiv.permCongr_apply]

private noncomputable def avgW (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ) (m : ℕ) : ℚ :=
  (1 / (m.factorial : ℚ)) * ∑ τ : Equiv.Perm (Fin m), w m τ

/-!
### Section 2: Leaf Weight `wL` and Its Exact Average `avg_wL`
-/

private noncomputable def wLRoot {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℕ) (τ : Equiv.Perm α) (v : α) : ℚ := by
  classical
  exact if τ v = v then
    ∑ R ∈ (Finset.univ.erase v).powerset.filter (fun R => (∀ x ∈ R, τ x ∈ R) ∧ R.card ≤ a),
      signOn τ ((Finset.univ.erase v) \ R)
  else 0

private noncomputable def wL (a m : ℕ) (τ : Equiv.Perm (Fin m)) : ℚ :=
  ∑ v : Fin m, wLRoot a τ v

private lemma wLRoot_permCongr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : ℕ) (e : α ≃ β) (τ : Equiv.Perm α) (v : α) :
    wLRoot a (e.permCongr τ) (e v) = wLRoot a τ v := by
  classical
  unfold wLRoot
  have hfix : (e.permCongr τ) (e v) = e v ↔ τ v = v := by
    simp [Equiv.permCongr_apply]
  by_cases hv : τ v = v
  · rw [if_pos (hfix.mpr hv), if_pos hv]
    symm
    refine Finset.sum_nbij (fun R => R.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
      refine ⟨?_, ?_, by rw [Finset.card_map]; exact hR.2.2⟩
      · intro y hy
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp (hR.1 hx)).1 (e.injective heq), Finset.mem_univ _⟩
      · intro y hy
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_map.mpr ⟨τ x, hR.2.1 x hx, by simp [Equiv.permCongr_apply]⟩
    · intro R1 _ R2 _ h
      exact Finset.map_injective e.toEmbedding h
    · intro R' hR'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hR'
      refine ⟨R'.map e.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, by rw [Finset.card_map]; exact hR'.2.2⟩
        · intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp (hR'.1 hy)).1 (e.symm.injective (by simpa using heq)), Finset.mem_univ _⟩
        · intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          refine Finset.mem_map.mpr ⟨(e.permCongr τ) y, hR'.2.1 y hy, ?_⟩
          simp [Equiv.permCongr_apply]
      · ext y
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
    · intro R _
      have hsdiff : (Finset.univ.erase (e v)) \ (R.map e.toEmbedding) =
          ((Finset.univ.erase v) \ R).map e.toEmbedding := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨hne, hnot⟩
          exact ⟨e.symm y, ⟨fun h => hne (by rw [← h]; simp), fun h => hnot ⟨e.symm y, h, by simp⟩⟩, by simp⟩
        · rintro ⟨x, ⟨hne, hnot⟩, rfl⟩
          exact ⟨fun h => hne (e.injective h), fun ⟨z, hz, hze⟩ => hnot (e.injective hze ▸ hz)⟩
      rw [hsdiff, signOn_permCongr]
  · rw [if_neg (mt hfix.mp hv), if_neg hv]

private lemma isConjInv_wL (a : ℕ) : IsConjInv (wL a) := by
  intro m τ π
  unfold wL
  calc ∑ v : Fin m, wLRoot a (π.permCongr τ) v
      = ∑ v : Fin m, wLRoot a (π.permCongr τ) (π v) := (Equiv.sum_comp π _).symm
    _ = ∑ v : Fin m, wLRoot a τ v := Finset.sum_congr rfl fun v _ => wLRoot_permCongr a π τ v

private lemma evalW_wL {α : Type*} [Fintype α] [DecidableEq α] (a : ℕ) (τ : Equiv.Perm α) :
    evalW (wL a) τ = ∑ v : α, wLRoot a τ v := by
  unfold evalW wL
  let e := Fintype.equivFin α
  calc ∑ v : Fin (Fintype.card α), wLRoot a (e.permCongr τ) v
      = ∑ v : α, wLRoot a (e.permCongr τ) (e v) := (Equiv.sum_comp e _).symm
    _ = ∑ v : α, wLRoot a τ v := Finset.sum_congr rfl fun v _ => wLRoot_permCongr a e τ v

private lemma wL_leaf_cancel {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℕ) (τ : Equiv.Perm α) (L : Finset α) (hL : ∀ x ∈ L, τ x ∈ L) :
    ∑ S ∈ L.powerset.filter (fun S => ∀ x ∈ S, τ x ∈ S),
      ∑ R ∈ S.powerset.filter (fun R => (∀ x ∈ R, τ x ∈ R) ∧ R.card ≤ a),
        signOn τ (S \ R) =
      if L.card ≤ a then 1 else 0 := by
  classical
  set P := L.powerset.filter (fun S => ∀ x ∈ S, τ x ∈ S)
  set Q := L.powerset.filter (fun R => (∀ x ∈ R, τ x ∈ R) ∧ R.card ≤ a)
  have hswap :
      ∑ S ∈ P, ∑ R ∈ S.powerset.filter (fun R => (∀ x ∈ R, τ x ∈ R) ∧ R.card ≤ a), signOn τ (S \ R) =
      ∑ R ∈ Q, ∑ B ∈ (L \ R).powerset.filter (fun B => ∀ x ∈ B, τ x ∈ B), signOn τ B := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨S, R⟩ hp
      simp only [P, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
      refine ⟨⟨Finset.Subset.trans hp.2.1 hp.1.1, hp.2.2⟩, Finset.sdiff_subset_sdiff hp.1.1 (Finset.Subset.refl _),
        fun x hx => ?_⟩
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hp.1.2 x hx.1, fun hτR => hx.2 ?_⟩
      have := mem_of_mem_inv τ R hp.2.2.1 (τ x) hτR
      simpa using this
    · intro ⟨S1, R1⟩ h1 ⟨S2, R2⟩ h2 heq
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨rfl, hheq⟩
      have hsdiff : S1 \ R1 = S2 \ R1 := eq_of_heq hheq
      simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at h1 h2
      have hS : S1 = S2 := by
        rw [← Finset.sdiff_union_of_subset h1.2.1, ← Finset.sdiff_union_of_subset h2.2.1, hsdiff]
      subst hS; rfl
    · intro ⟨R, B⟩ hRB
      simp only [Finset.mem_coe, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hRB
      refine ⟨⟨B ∪ R, R⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.union_subset (Finset.Subset.trans hRB.2.1 Finset.sdiff_subset) hRB.1.1, fun x hx => ?_⟩,
          Finset.subset_union_right, hRB.1.2⟩
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_union_left _ (hRB.2.2 x h)
        · exact Finset.mem_union_right _ (hRB.1.2.1 x h)
      · have hdisj : Disjoint B R := Finset.disjoint_of_subset_left hRB.2.1 Finset.sdiff_disjoint
        simp [Finset.union_sdiff_cancel_right hdisj]
  rw [hswap]
  have hinner : ∀ R ∈ Q,
      ∑ B ∈ (L \ R).powerset.filter (fun B => ∀ x ∈ B, τ x ∈ B), signOn τ B =
        if R = L then 1 else 0 := by
    intro R hR
    simp only [Q, Finset.mem_filter, Finset.mem_powerset] at hR
    have hLR_inv : ∀ x ∈ L \ R, τ x ∈ L \ R := fun x hx => by
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hL x hx.1, fun hτR => hx.2 ?_⟩
      have := mem_of_mem_inv τ R hR.2.1 (τ x) hτR
      simpa using this
    rw [sum_signOn_inv_subsets τ (L \ R) hLR_inv]
    have hiff : L \ R = ∅ ↔ R = L := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hR.1 h, fun h => h ▸ Finset.Subset.refl _⟩
    simp [hiff]
  rw [Finset.sum_congr rfl hinner]
  by_cases hLa : L.card ≤ a
  · simp only [hLa, ↓reduceIte]
    have hLQ : L ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hL, hLa⟩
    rw [Finset.sum_eq_single L]
    · simp
    · intro R _ hne; simp [hne]
    · intro h; exact absurd hLQ h
  · simp only [hLa, ↓reduceIte]
    refine Finset.sum_eq_zero fun R hR => ?_
    have hne : R ≠ L := by
      intro hEq
      subst hEq
      exact hLa (Finset.mem_filter.mp hR).2.2
    simp [hne]

private lemma sum_signOn_perm_univ {α : Type*} [Fintype α] [DecidableEq α] :
    ∑ τ : Equiv.Perm α, signOn τ Finset.univ =
      if Fintype.card α = 0 then 1 else if Fintype.card α = 1 then -1 else 0 := by
  let e := Fintype.equivFin α
  set s := Fintype.card α
  have hterm : ∀ τ : Equiv.Perm α,
      signOn τ Finset.univ = (-1 : ℚ) ^ s * ((Equiv.Perm.sign (e.permCongr τ) : ℤ) : ℚ) := by
    intro τ
    rw [signOn_eq τ Finset.univ (fun _ _ => Finset.mem_univ _), Finset.card_univ]
    have h1 : Equiv.Perm.sign (restrictPerm τ Finset.univ (fun _ _ => Finset.mem_univ _)) =
        Equiv.Perm.sign τ := by
      let eu : ↥(Finset.univ : Finset α) ≃ α :=
        ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
      have hconj : restrictPerm τ Finset.univ (fun _ _ => Finset.mem_univ _) = eu.symm.permCongr τ := by
        ext x; simp [eu, Equiv.permCongr_apply]
      rw [hconj, sign_permCongr']
    rw [h1, sign_permCongr']
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← Finset.mul_sum]
  have hsum : ∑ τ : Equiv.Perm α, ((Equiv.Perm.sign (e.permCongr τ) : ℤ) : ℚ) =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℚ) :=
    Equiv.sum_comp e.permCongr (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : ℚ))
  rw [hsum, sum_sign_perm_fin s]
  rcases s with _ | _ | s'
  · simp
  · simp
  · simp

private lemma avg_wL (a m : ℕ) (hm : 1 ≤ m) :
    avgW (wL a) m = (if m = 1 then 1 else 0) - (if m = a + 2 then 1 else 0) := by
  classical
  unfold avgW wL
  rw [Finset.sum_comm]
  have hv_eq : ∀ v : Fin m,
      ∑ τ : Equiv.Perm (Fin m), wLRoot a τ v =
      ∑ τ : Equiv.Perm (Fin m), wLRoot a τ ⟨0, by omega⟩ := by
    intro v
    let sw : Equiv.Perm (Fin m) := Equiv.swap v ⟨0, by omega⟩
    calc ∑ τ : Equiv.Perm (Fin m), wLRoot a τ v
        = ∑ τ : Equiv.Perm (Fin m), wLRoot a (sw.permCongr τ) (sw v) :=
            Finset.sum_congr rfl fun τ _ => (wLRoot_permCongr a sw τ v).symm
      _ = ∑ τ : Equiv.Perm (Fin m), wLRoot a (sw.permCongr τ) ⟨0, by omega⟩ := by
            simp [sw]
      _ = ∑ τ : Equiv.Perm (Fin m), wLRoot a τ ⟨0, by omega⟩ :=
            Equiv.sum_comp sw.permCongr (fun τ : Equiv.Perm (Fin m) => wLRoot a τ ⟨0, by omega⟩)
  rw [Finset.sum_congr rfl fun v _ => hv_eq v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  let v0 : Fin m := ⟨0, by omega⟩
  set U := Finset.univ.erase v0
  have hU_card : U.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_v0 : ∑ τ : Equiv.Perm (Fin m), wLRoot a τ v0 =
      ∑ R ∈ U.powerset.filter (fun R => R.card ≤ a),
        (R.card.factorial : ℚ) * (if (U \ R).card = 0 then 1 else if (U \ R).card = 1 then -1 else 0) := by
    have hsplit : ∑ τ : Equiv.Perm (Fin m), wLRoot a τ v0 =
        ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => τ v0 = v0),
          ∑ R ∈ U.powerset.filter (fun R => (∀ x ∈ R, τ x ∈ R) ∧ R.card ≤ a),
            signOn τ (U \ R) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun τ : Equiv.Perm (Fin m) => τ v0 = v0)]
      have hzero : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => ¬ τ v0 = v0), wLRoot a τ v0 = 0 := by
        refine Finset.sum_eq_zero fun τ hτ => ?_
        unfold wLRoot
        rw [if_neg (Finset.mem_filter.mp hτ).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      unfold wLRoot
      rw [if_pos (Finset.mem_filter.mp hτ).2]
      congr 1
      ext R
      simp [U]
    rw [hsplit]
    have hswap :
        ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => τ v0 = v0),
          ∑ R ∈ U.powerset.filter (fun R => (∀ x ∈ R, τ x ∈ R) ∧ R.card ≤ a), signOn τ (U \ R) =
        ∑ R ∈ U.powerset.filter (fun R => R.card ≤ a),
          ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => τ v0 = v0 ∧ ∀ x ∈ R, τ x ∈ R),
            signOn τ (U \ R) := by
      trans ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => τ v0 = v0),
          ∑ R ∈ U.powerset.filter (fun R => R.card ≤ a),
            if ∀ x ∈ R, τ x ∈ R then signOn τ (U \ R) else 0
      · refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext R
        simp only [Finset.mem_filter, Finset.mem_powerset]
        tauto
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hswap]
    refine Finset.sum_congr rfl fun R hR => ?_
    have hRU : R ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    set D := U \ R
    have hdisj_v0R : v0 ∉ R := fun h => (Finset.mem_erase.mp (hRU h)).1 rfl
    have hdisj_v0D : v0 ∉ D := fun h => (Finset.mem_erase.mp (Finset.sdiff_subset h)).1 rfl
    have hdisj_RD : Disjoint R D := Finset.disjoint_sdiff
    -- Bijection between {τ | τ v0 = v0 ∧ τ(R) ⊆ R} and Equiv.Perm R × Equiv.Perm D
    let mkPerm : Equiv.Perm R × Equiv.Perm D → Equiv.Perm (Fin m) := fun p =>
      Equiv.ofBijective (fun x : Fin m =>
        if h1 : x = v0 then v0
        else if h2 : x ∈ R then (p.1 ⟨x, h2⟩).1
        else (p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, h2⟩⟩).1) <| by
          rw [← Finite.injective_iff_bijective]
          intro x y hxy
          by_cases hx1 : x = v0 <;> by_cases hy1 : y = v0
          · exact hx1.trans hy1.symm
          · simp only [hx1, hy1, ↓reduceDIte] at hxy
            by_cases hy2 : y ∈ R
            · simp only [hy2, ↓reduceDIte] at hxy
              exact absurd (hxy ▸ (p.1 ⟨y, hy2⟩).2) hdisj_v0R
            · simp only [hy2, ↓reduceDIte] at hxy
              exact absurd (hxy ▸ (p.2 _).2) hdisj_v0D
          · simp only [hx1, hy1, ↓reduceDIte] at hxy
            by_cases hx2 : x ∈ R
            · simp only [hx2, ↓reduceDIte] at hxy
              exact absurd (hxy.symm ▸ (p.1 ⟨x, hx2⟩).2) hdisj_v0R
            · simp only [hx2, ↓reduceDIte] at hxy
              exact absurd (hxy.symm ▸ (p.2 _).2) hdisj_v0D
          · simp only [hx1, hy1, ↓reduceDIte] at hxy
            by_cases hx2 : x ∈ R <;> by_cases hy2 : y ∈ R
            · simp only [hx2, hy2, ↓reduceDIte] at hxy
              exact congr_arg Subtype.val (p.1.injective (Subtype.ext hxy))
            · simp only [hx2, hy2, ↓reduceDIte] at hxy
              have h1 := (p.1 ⟨x, hx2⟩).2
              rw [hxy] at h1
              exact absurd h1 (Finset.disjoint_right.mp hdisj_RD (p.2 _).2)
            · simp only [hx2, hy2, ↓reduceDIte] at hxy
              exact absurd (p.1 ⟨y, hy2⟩).2 (Finset.disjoint_right.mp hdisj_RD (hxy ▸ (p.2 _).2))
            · simp only [hx2, hy2, ↓reduceDIte] at hxy
              exact congr_arg Subtype.val (p.2.injective (Subtype.ext hxy))
    have hmk_v0 : ∀ p, mkPerm p v0 = v0 := fun p => by
      simp [mkPerm, Equiv.ofBijective_apply]
    have hmk_R : ∀ p (x : Fin m) (hx : x ∈ R), mkPerm p x = (p.1 ⟨x, hx⟩).1 := fun p x hx => by
      have hx0 : x ≠ v0 := fun h => hdisj_v0R (h ▸ hx)
      simp [mkPerm, Equiv.ofBijective_apply, hx0, hx]
    have hmk_D : ∀ p (x : Fin m) (hx : x ∈ D), mkPerm p x = (p.2 ⟨x, hx⟩).1 := fun p x hx => by
      have hx0 : x ≠ v0 := fun h => hdisj_v0D (h ▸ hx)
      have hxR : x ∉ R := Finset.disjoint_right.mp hdisj_RD hx
      simp [mkPerm, Equiv.ofBijective_apply, hx0, hxR]
    have hbij : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => τ v0 = v0 ∧ ∀ x ∈ R, τ x ∈ R),
          signOn τ D =
        ∑ p : Equiv.Perm R × Equiv.Perm D, signOn p.2 Finset.univ := by
      symm
      refine Finset.sum_nbij mkPerm ?_ ?_ ?_ ?_
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hmk_v0 p, fun x hx => by rw [hmk_R p x hx]; exact (p.1 ⟨x, hx⟩).2⟩
      · intro p1 _ p2 _ heq
        refine Prod.ext (Equiv.ext fun x => Subtype.ext ?_) (Equiv.ext fun x => Subtype.ext ?_)
        · have h := Equiv.congr_fun heq x.1
          rw [hmk_R p1 x.1 x.2, hmk_R p2 x.1 x.2] at h; exact h
        · have h := Equiv.congr_fun heq x.1
          rw [hmk_D p1 x.1 x.2, hmk_D p2 x.1 x.2] at h; exact h
      · intro τ hτ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        have hD_inv : ∀ x ∈ D, τ x ∈ D := fun x hx => by
          rw [Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
          refine ⟨⟨fun h => hx.1.1 (τ.injective (h.trans hτ.1.symm)), Finset.mem_univ _⟩, fun hτR => hx.2 ?_⟩
          have := mem_of_mem_inv τ R hτ.2 (τ x) hτR
          simpa using this
        refine ⟨(restrictPerm τ R hτ.2, restrictPerm τ D hD_inv), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        ext x
        by_cases hx0 : x = v0
        · rw [hx0, hmk_v0, hτ.1]
        · by_cases hxR : x ∈ R
          · rw [hmk_R _ x hxR]; rfl
          · have hxD : x ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hxR⟩
            rw [hmk_D _ x hxD]; rfl
      · intro p _
        have hD_inv : ∀ x ∈ D, mkPerm p x ∈ D := fun x hx => by
          rw [hmk_D p x hx]; exact (p.2 ⟨x, hx⟩).2
        rw [signOn_eq (mkPerm p) D hD_inv, signOn_eq p.2 Finset.univ (fun _ _ => Finset.mem_univ _),
          Finset.card_univ, Fintype.card_coe]
        congr 2
        let eu : ↥(Finset.univ : Finset D) ≃ D :=
          ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
        have hconj : eu.permCongr (restrictPerm p.2 Finset.univ (fun _ _ => Finset.mem_univ _)) =
            restrictPerm (mkPerm p) D hD_inv := by
          refine Equiv.ext fun x => Subtype.ext ?_
          simp only [Equiv.permCongr_apply, restrictPerm_apply, eu, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          exact (hmk_D p x.1 x.2).symm
        rw [← hconj, sign_permCongr']
    rw [hbij, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_coe, nsmul_eq_mul, sum_signOn_perm_univ, Fintype.card_coe]
  rw [hsum_v0]
  -- Group by r = R.card in 0 .. min a (m - 1)
  have hgroup :
      ∑ R ∈ U.powerset.filter (fun R => R.card ≤ a),
        (R.card.factorial : ℚ) * (if (U \ R).card = 0 then 1 else if (U \ R).card = 1 then -1 else 0) =
      ∑ r ∈ Finset.range (min a (m - 1) + 1),
        (((m - 1).choose r : ℕ) : ℚ) * (r.factorial : ℚ) *
          (if m - 1 - r = 0 then 1 else if m - 1 - r = 1 then -1 else 0) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := U.powerset.filter (fun R => R.card ≤ a))
      (t := Finset.range (min a (m - 1) + 1))
      (g := fun R : Finset (Fin m) => R.card)
      (f := fun R => (R.card.factorial : ℚ) * (if (U \ R).card = 0 then 1 else if (U \ R).card = 1 then -1 else 0))
      (fun R hR => by
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_range] at hR ⊢
        have hle := Finset.card_le_card hR.1
        omega)
    rw [← hfib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have hfilt : (U.powerset.filter (fun R => R.card ≤ a)).filter (fun R => R.card = r) =
        U.powersetCard r := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt]
    have hconst : ∀ R ∈ U.powersetCard r,
        (R.card.factorial : ℚ) * (if (U \ R).card = 0 then 1 else if (U \ R).card = 1 then -1 else 0) =
        (r.factorial : ℚ) * (if m - 1 - r = 0 then 1 else if m - 1 - r = 1 then -1 else 0) := by
      intro R hR
      rcases Finset.mem_powersetCard.mp hR with ⟨hRU, hRr⟩
      have hcardD : (U \ R).card = m - 1 - r := by
        rw [Finset.card_sdiff_of_subset hRU, hU_card, hRr]
      rw [hRr, hcardD]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hU_card,
      nsmul_eq_mul]
    ring
  rw [hgroup]
  have hmfac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
    have hnat : m = (m - 1) + 1 := by omega
    have hq : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast hnat.symm
    conv_lhs => rw [hnat]
    rw [Nat.factorial_succ]
    push_cast
    rw [hq]
  have hmpos : (m : ℚ) ≠ 0 := by positivity
  have hm1pos : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
  rw [hmfac]
  set Ssum : ℚ := ∑ r ∈ Finset.range (min a (m - 1) + 1),
    (((m - 1).choose r : ℕ) : ℚ) * (r.factorial : ℚ) *
      (if m - 1 - r = 0 then 1 else if m - 1 - r = 1 then -1 else 0)
  have hcancel : (1 / ((m : ℚ) * ((m - 1).factorial : ℚ))) * ((m : ℚ) * Ssum) =
      ∑ r ∈ Finset.range (min a (m - 1) + 1),
        (1 / (((m - 1 - r).factorial : ℕ) : ℚ)) *
          (if m - 1 - r = 0 then 1 else if m - 1 - r = 1 then -1 else 0) := by
    have h1 : (1 / ((m : ℚ) * ((m - 1).factorial : ℚ))) * ((m : ℚ) * Ssum) =
        (1 / ((m - 1).factorial : ℚ)) * Ssum := by field_simp
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have hch : (((m - 1).choose r : ℕ) : ℚ) * (r.factorial : ℚ) * ((m - 1 - r).factorial : ℚ) =
        ((m - 1).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m - 1)
    have hpos2 : ((m - 1 - r).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    rw [← hch]
    ring
  rw [hcancel]
  -- Evaluate the tiny sum over r where m - 1 - r ∈ {0, 1}
  by_cases hm1 : m = 1
  · subst hm1; simp
  · by_cases hma : m ≤ a + 1
    · have hmin : min a (m - 1) = m - 1 := min_eq_right (by omega)
      rw [hmin]
      have hne1 : m ≠ 1 := hm1
      have hne2 : m ≠ a + 2 := by omega
      simp only [hne1, hne2, ↓reduceIte, sub_self]
      have hsplit2 : Finset.range (m - 1 + 1) = insert (m - 1) (insert (m - 2) (Finset.range (m - 2))) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit2, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hrest : ∑ r ∈ Finset.range (m - 2),
          (1 / (((m - 1 - r).factorial : ℕ) : ℚ)) *
            (if m - 1 - r = 0 then 1 else if m - 1 - r = 1 then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_range] at hr
        have h1 : m - 1 - r ≠ 0 := by omega
        have h2 : m - 1 - r ≠ 1 := by omega
        simp [h1, h2]
      rw [hrest, add_zero, show m - 1 - (m - 1) = 0 by omega, show m - 1 - (m - 2) = 1 by omega]
      norm_num
    · by_cases hma2 : m = a + 2
      · subst hma2
        have hmin : min a (a + 2 - 1) = a := min_eq_left (by omega)
        rw [hmin]
        have hne1 : a + 2 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte, zero_sub]
        rw [Finset.sum_range_succ]
        have hrest : ∑ r ∈ Finset.range a,
            (1 / (((a + 2 - 1 - r).factorial : ℕ) : ℚ)) *
              (if a + 2 - 1 - r = 0 then 1 else if a + 2 - 1 - r = 1 then -1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          simp only [Finset.mem_range] at hr
          have h1 : a + 1 - r ≠ 0 := by omega
          have h2 : a + 1 - r ≠ 1 := by omega
          rw [show a + 2 - 1 = a + 1 by omega]
          simp [h1, h2]
        rw [hrest, zero_add, show a + 2 - 1 - a = 1 by omega]
        norm_num
      · have hmin : min a (m - 1) = a := min_eq_left (by omega)
        rw [hmin]
        simp only [hm1, hma2, ↓reduceIte, sub_self]
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_range] at hr
        have h1 : m - 1 - r ≠ 0 := by omega
        have h2 : m - 1 - r ≠ 1 := by omega
        simp [h1, h2]

/-!
### Section 3: Burnside Composition Formula, Twin Weight `wT`, and `avg_wT`
-/

private def graphFix {k : ℕ} (ρ : Equiv.Perm (Fin k)) (H : SimpleGraph (Fin k)) : Prop :=
  ∀ u v : Fin k, H.Adj (ρ u) (ρ v) ↔ H.Adj u v

private lemma apply_pow_comm {n k : ℕ} {f : Fin n → Fin k} {σ : Equiv.Perm (Fin n)}
    {ρ : Equiv.Perm (Fin k)} (hf : ∀ x, f (σ x) = ρ (f x)) (t : ℕ) (x : Fin n) :
    f ((σ ^ t) x) = (ρ ^ t) (f x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, ih]

private noncomputable def fiberSet {n k : ℕ} (f : Fin n → Fin k) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun x => f x = i)

private noncomputable def fiberPerm {n k : ℕ} (f : Fin n → Fin k) (σ : Equiv.Perm (Fin n))
    (ρ : Equiv.Perm (Fin k)) (hf : ∀ x, f (σ x) = ρ (f x)) (i : Fin k) :
    Equiv.Perm (fiberSet f i) :=
  restrictPerm (σ ^ cycleLen ρ i) (fiberSet f i) (fun x hx => by
    simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [apply_pow_comm hf, hx, pow_cycleLen_apply])

private noncomputable def fiberProd {n k : ℕ} (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ)
    (f : Fin n → Fin k) (σ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin k)) : ℚ := by
  classical
  exact if h : ∀ x, f (σ x) = ρ (f x) then
    ∏ i ∈ cycleReps ρ, evalW w (fiberPerm f σ ρ h i)
  else 0

private def cycleProd {G : Type*} [Monoid G] : ∀ (d : ℕ), (Fin d → G) → G
  | 0, _ => 1
  | d + 1, g => g (Fin.last d) * cycleProd d (fun t => g t.castSucc)

private lemma sum_cycleProd {G : Type*} [Group G] [Fintype G]
    (d : ℕ) (hd : 1 ≤ d) (F : G → ℚ) :
    ∑ g : Fin d → G, F (cycleProd d g) =
      ((Fintype.card G : ℚ) ^ (d - 1)) * ∑ τ : G, F τ := by
  rcases d with _ | d'
  · omega
  · simp only [Nat.add_sub_cancel]
    let e : (Fin (d' + 1) → G) ≃ G × (Fin d' → G) :=
      { toFun := fun g => (g (Fin.last d'), fun t => g t.castSucc)
        invFun := fun p => Fin.lastCases p.1 p.2
        left_inv := fun g => funext fun i => by
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨x, g'⟩ => Prod.ext (by simp) (funext fun t => by simp) }
    calc ∑ g : Fin (d' + 1) → G, F (cycleProd (d' + 1) g)
        = ∑ p : G × (Fin d' → G), F (p.1 * cycleProd d' p.2) := by
            rw [← Equiv.sum_comp e.symm (fun g => F (cycleProd (d' + 1) g))]
            refine Finset.sum_congr rfl fun ⟨x, g'⟩ _ => ?_
            change F ((Fin.lastCases x g' : Fin (d' + 1) → G) (Fin.last d') *
              cycleProd d' (fun t => (Fin.lastCases x g' : Fin (d' + 1) → G) t.castSucc)) =
              F (x * cycleProd d' g')
            simp
      _ = ∑ g' : Fin d' → G, ∑ x : G, F (x * cycleProd d' g') := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = ∑ _g' : Fin d' → G, ∑ τ : G, F τ := by
            refine Finset.sum_congr rfl fun g' _ => ?_
            exact Equiv.sum_comp (Equiv.mulRight (cycleProd d' g')) F
      _ = ((Fintype.card G : ℚ) ^ d') * ∑ τ : G, F τ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]

private noncomputable def cycleCoordEquiv {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    (Σ i : cycleReps ρ, Fin (cycleLen ρ i.1)) ≃ Fin k :=
  Equiv.ofBijective (fun p => (ρ ^ p.2.1) p.1.1) <| by
    have hcard : Fintype.card (Σ i : cycleReps ρ, Fin (cycleLen ρ i.1)) = Fintype.card (Fin k) := by
      rw [Fintype.card_sigma, Fintype.card_fin]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort (cycleReps ρ) (fun i => cycleLen ρ i)]
      exact sum_cycleLen_cycleReps ρ
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, hcard⟩
    intro ⟨i1, t1⟩ ⟨i2, t2⟩ heq
    dsimp only at heq
    have hsc1 : ρ.SameCycle i1.1 ((ρ ^ t1.1) i1.1) := ⟨(t1.1 : ℤ), by simp⟩
    have hsc2 : ρ.SameCycle ((ρ ^ t1.1) i1.1) i2.1 :=
      ⟨-(t2.1 : ℤ), by rw [zpow_neg, zpow_natCast, heq]; simp⟩
    have hsc : ρ.SameCycle i1.1 i2.1 := hsc1.trans hsc2
    have hi : i1 = i2 := by
      obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρ i2.1
      exact Subtype.ext ((huniq i1.1 ⟨i1.2, hsc⟩).trans (huniq i2.1 ⟨i2.2, Equiv.Perm.SameCycle.refl ρ i2.1⟩).symm)
    subst hi
    congr 1
    by_contra hne
    have hne_val : t1.1 ≠ t2.1 := fun h => hne (Fin.ext h)
    have haux : ∀ a b, a < b → b < cycleLen ρ i1.1 → (ρ ^ a) i1.1 = (ρ ^ b) i1.1 → False := by
      intro a b hab hbm hEq
      have hdiff : (ρ ^ (b - a)) i1.1 = i1.1 := by
        have h1 : (ρ ^ a) ((ρ ^ (b - a)) i1.1) = (ρ ^ a) i1.1 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
          exact hEq.symm
        exact (ρ ^ a).injective h1
      have hper : Function.IsPeriodicPt (⇑ρ) (b - a) i1.1 := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
        exact hdiff
      have hle := hper.minimalPeriod_le (by omega)
      rw [← cycleLen_eq_minimalPeriod] at hle
      omega
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact haux t1.1 t2.1 hlt t2.2 heq
    · exact haux t2.1 t1.1 hgt t1.2 heq.symm

private lemma pow_mod_cycleLen_apply {k : ℕ} (ρ : Equiv.Perm (Fin k)) (i : Fin k) (m : ℕ) :
    (ρ ^ (m % cycleLen ρ i)) i = (ρ ^ m) i := by
  rw [cycleLen_eq_minimalPeriod, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
  exact Function.iterate_mod_minimalPeriod_eq

private lemma sum_perm_over_fiber_prod {n k : ℕ} (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ)
    (hw : IsConjInv w) (ρ : Equiv.Perm (Fin k)) (f : Fin n → Fin k) :
    ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ =
      if ∀ j : Fin k, (fiberSet f (ρ j)).card = (fiberSet f j).card then
        (∏ j : Fin k, ((fiberSet f j).card.factorial : ℚ)) *
          ∏ i ∈ cycleReps ρ, avgW w (fiberSet f i).card
      else 0 := by
  classical
  by_cases hsz : ∀ j : Fin k, (fiberSet f (ρ j)).card = (fiberSet f j).card
  · rw [if_pos hsz]
    have hsz_pow : ∀ (i : Fin k) (t : ℕ), (fiberSet f ((ρ ^ t) i)).card = (fiberSet f i).card := by
      intro i t
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, hsz, ih]
    let eCoord := cycleCoordEquiv ρ
    let eFib : ∀ (i : cycleReps ρ) (t : Fin (cycleLen ρ i.1)),
        fiberSet f ((ρ ^ t.1) i.1) ≃ Fin (fiberSet f i.1).card :=
      fun i t => Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsz_pow i.1 t.1])
    let nextFin : ∀ (i : cycleReps ρ), Fin (cycleLen ρ i.1) → Fin (cycleLen ρ i.1) :=
      fun i t => ⟨(t.1 + 1) % cycleLen ρ i.1, Nat.mod_lt _ (cycleLen_pos ρ i.1)⟩
    have hnext_pow : ∀ (i : cycleReps ρ) (t : Fin (cycleLen ρ i.1)),
        (ρ ^ (nextFin i t).1) i.1 = ρ ((ρ ^ t.1) i.1) := by
      intro i t
      dsimp [nextFin]
      rw [pow_mod_cycleLen_apply, pow_succ', Equiv.Perm.mul_apply]
    let prevFin : ∀ (i : cycleReps ρ), Fin (cycleLen ρ i.1) → Fin (cycleLen ρ i.1) :=
      fun i t => ⟨(t.1 + cycleLen ρ i.1 - 1) % cycleLen ρ i.1, Nat.mod_lt _ (cycleLen_pos ρ i.1)⟩
    have hnext_left : ∀ (i : cycleReps ρ) (t : Fin (cycleLen ρ i.1)), prevFin i (nextFin i t) = t := by
      intro i t
      ext
      dsimp [prevFin, nextFin]
      have hd := cycleLen_pos ρ i.1
      have ht := t.2
      by_cases hlast : t.1 + 1 < cycleLen ρ i.1
      · rw [Nat.mod_eq_of_lt hlast, show t.1 + 1 + cycleLen ρ i.1 - 1 = t.1 + cycleLen ρ i.1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      · have hEq : t.1 + 1 = cycleLen ρ i.1 := by omega
        rw [hEq, Nat.mod_self, zero_add, show cycleLen ρ i.1 - 1 = t.1 by omega, Nat.mod_eq_of_lt ht]
    have hnext_right : ∀ (i : cycleReps ρ) (t : Fin (cycleLen ρ i.1)), nextFin i (prevFin i t) = t := by
      intro i t
      ext
      dsimp [prevFin, nextFin]
      have hd := cycleLen_pos ρ i.1
      have ht := t.2
      by_cases h0 : t.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : cycleLen ρ i.1 - 1 < cycleLen ρ i.1),
          show cycleLen ρ i.1 - 1 + 1 = cycleLen ρ i.1 by omega, Nat.mod_self]
      · rw [show t.1 + cycleLen ρ i.1 - 1 = (t.1 - 1) + cycleLen ρ i.1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.1 - 1 < cycleLen ρ i.1),
          show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt ht]
    -- Construct the bijection from families of permutations along cycles to {σ | f ∘ σ = ρ ∘ f}
    let mkSigma : (∀ i : cycleReps ρ, Fin (cycleLen ρ i.1) → Equiv.Perm (Fin (fiberSet f i.1).card)) →
        Equiv.Perm (Fin n) := fun g =>
      { toFun := fun x =>
          let p := eCoord.symm (f x)
          have hfx : f x = (ρ ^ p.2.1) p.1.1 := by
            have := eCoord.apply_symm_apply (f x)
            exact this.symm
          ((eFib p.1 (nextFin p.1 p.2)).symm (g p.1 p.2 (eFib p.1 p.2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩))).1
        invFun := fun y =>
          let p := eCoord.symm (f y)
          have hfy : f y = (ρ ^ p.2.1) p.1.1 := by
            have := eCoord.apply_symm_apply (f y)
            exact this.symm
          let t' := prevFin p.1 p.2
          have hnext_eq : nextFin p.1 t' = p.2 := hnext_right p.1 p.2
          ((eFib p.1 t').symm ((g p.1 t').symm (eFib p.1 p.2 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩⟩))).1
        left_inv := fun x => by
          dsimp only
          set p := eCoord.symm (f x)
          have hfx : f x = (ρ ^ p.2.1) p.1.1 := (eCoord.apply_symm_apply (f x)).symm
          set ySub := (eFib p.1 (nextFin p.1 p.2)).symm (g p.1 p.2 (eFib p.1 p.2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩))
          have hfy : f ySub.1 = (ρ ^ (nextFin p.1 p.2).1) p.1.1 := (Finset.mem_filter.mp ySub.2).2
          have hp2 : eCoord.symm (f ySub.1) = ⟨p.1, nextFin p.1 p.2⟩ := by
            apply eCoord.injective
            rw [eCoord.apply_symm_apply]
            exact hfy
          have haux : ∀ (q : Σ i : cycleReps ρ, Fin (cycleLen ρ i.1))
              (hq : f ySub.1 = (ρ ^ q.2.1) q.1.1),
              q = ⟨p.1, nextFin p.1 p.2⟩ →
              ((eFib q.1 (prevFin q.1 q.2)).symm
                ((g q.1 (prevFin q.1 q.2)).symm
                  (eFib q.1 q.2 ⟨ySub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩))).1 = x := by
            intro q hq hqeq
            subst hqeq
            have hprev : prevFin p.1 (nextFin p.1 p.2) = p.2 := hnext_left p.1 p.2
            have hsub_eq : (⟨ySub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩ : fiberSet f ((ρ ^ (nextFin p.1 p.2).1) p.1.1)) = ySub :=
              Subtype.ext rfl
            rw [hsub_eq, hprev]
            simp [ySub]
          exact haux _ (eCoord.apply_symm_apply (f ySub.1)).symm hp2
        right_inv := fun y => by
          dsimp only
          set p := eCoord.symm (f y)
          have hfy : f y = (ρ ^ p.2.1) p.1.1 := (eCoord.apply_symm_apply (f y)).symm
          set t' := prevFin p.1 p.2
          set xSub := (eFib p.1 t').symm ((g p.1 t').symm (eFib p.1 p.2 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩⟩))
          have hfx : f xSub.1 = (ρ ^ t'.1) p.1.1 := (Finset.mem_filter.mp xSub.2).2
          have hp2 : eCoord.symm (f xSub.1) = ⟨p.1, t'⟩ := by
            apply eCoord.injective
            rw [eCoord.apply_symm_apply]
            exact hfx
          have haux : ∀ (q : Σ i : cycleReps ρ, Fin (cycleLen ρ i.1))
              (hq : f xSub.1 = (ρ ^ q.2.1) q.1.1),
              q = ⟨p.1, t'⟩ →
              ((eFib q.1 (nextFin q.1 q.2)).symm
                (g q.1 q.2
                  (eFib q.1 q.2 ⟨xSub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩))).1 = y := by
            intro q hq hqeq
            subst hqeq
            have hnxt : nextFin p.1 t' = p.2 := hnext_right p.1 p.2
            have hsub_eq : (⟨xSub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩ : fiberSet f ((ρ ^ t'.1) p.1.1)) = xSub :=
              Subtype.ext rfl
            rw [hsub_eq, hnxt]
            simp [xSub]
          exact haux _ (eCoord.apply_symm_apply (f xSub.1)).symm hp2 }
    have hmk_comm : ∀ g x, f (mkSigma g x) = ρ (f x) := by
      intro g x
      set p := eCoord.symm (f x)
      have hfx : f x = (ρ ^ p.2.1) p.1.1 := (eCoord.apply_symm_apply (f x)).symm
      have hmem := ((eFib p.1 (nextFin p.1 p.2)).symm
        (g p.1 p.2 (eFib p.1 p.2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩))).2
      have h1 : f (mkSigma g x) = (ρ ^ (nextFin p.1 p.2).1) p.1.1 := (Finset.mem_filter.mp hmem).2
      rw [h1, hnext_pow, ← hfx]
    have hmk_apply_coord : ∀ g (i : cycleReps ρ) (t : Fin (cycleLen ρ i.1))
        (x : fiberSet f ((ρ ^ t.1) i.1)),
        eFib i (nextFin i t) ⟨mkSigma g x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hmk_comm, (Finset.mem_filter.mp x.2).2, ← hnext_pow]⟩⟩ = g i t (eFib i t x) := by
      intro g i t x
      have hfx : f x.1 = (ρ ^ t.1) i.1 := (Finset.mem_filter.mp x.2).2
      have hp : eCoord.symm (f x.1) = ⟨i, t⟩ := by
        apply eCoord.injective
        rw [eCoord.apply_symm_apply]
        exact hfx
      have haux : ∀ (q : Σ i : cycleReps ρ, Fin (cycleLen ρ i.1))
          (hq : f x.1 = (ρ ^ q.2.1) q.1.1),
          q = ⟨i, t⟩ →
          ((eFib q.1 (nextFin q.1 q.2)).symm
            (g q.1 q.2 (eFib q.1 q.2 ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩))).1 =
          ((eFib i (nextFin i t)).symm (g i t (eFib i t x))).1 := by
        intro q hq hqeq
        subst hqeq
        rfl
      have hval : mkSigma g x.1 = ((eFib i (nextFin i t)).symm (g i t (eFib i t x))).1 :=
        haux _ (eCoord.apply_symm_apply (f x.1)).symm hp
      have hsub : (⟨mkSigma g x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hmk_comm, (Finset.mem_filter.mp x.2).2, ← hnext_pow]⟩⟩ : fiberSet f ((ρ ^ (nextFin i t).1) i.1)) =
          (eFib i (nextFin i t)).symm (g i t (eFib i t x)) := Subtype.ext hval
      rw [hsub, Equiv.apply_symm_apply]
    have hmk_cycle : ∀ g (i : cycleReps ρ),
        (eFib i ⟨0, cycleLen_pos ρ i.1⟩).permCongr (fiberPerm f (mkSigma g) ρ (hmk_comm g) i.1) =
          cycleProd (cycleLen ρ i.1) (g i) := by
      intro g i
      set d := cycleLen ρ i.1
      have hstep : ∀ (s : ℕ) (hs : s ≤ d) (x : fiberSet f i.1),
          eFib i ⟨s % d, Nat.mod_lt s (cycleLen_pos ρ i.1)⟩
            ⟨((mkSigma g) ^ s) x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [apply_pow_comm (hmk_comm g), (Finset.mem_filter.mp x.2).2, pow_mod_cycleLen_apply]⟩⟩ =
            cycleProd s (fun t => g i ⟨t.1, by omega⟩) (eFib i ⟨0, cycleLen_pos ρ i.1⟩ x) := by
        intro s
        induction s with
        | zero =>
          intro _ x
          rfl
        | succ s ih =>
          intro hs x
          have hmod_s : s % d = s := Nat.mod_eq_of_lt (by omega)
          have hnxt : nextFin i ⟨s, by omega⟩ = ⟨(s + 1) % d, Nat.mod_lt _ (cycleLen_pos ρ i.1)⟩ := rfl
          have hx_s : f (((mkSigma g) ^ s) x.1) = (ρ ^ s) i.1 := by
            rw [apply_pow_comm (hmk_comm g), (Finset.mem_filter.mp x.2).2]
          let xs : fiberSet f ((ρ ^ s) i.1) := ⟨((mkSigma g) ^ s) x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_s⟩⟩
          have h1 := hmk_apply_coord g i ⟨s, by omega⟩ xs
          have hprev := ih (by omega) x
          have hsub_eq : (⟨s % d, Nat.mod_lt s (cycleLen_pos ρ i.1)⟩ : Fin d) = ⟨s, by omega⟩ := Fin.ext hmod_s
          have hprev' : eFib i ⟨s, by omega⟩ xs =
              cycleProd s (fun t => g i ⟨t.1, by omega⟩) (eFib i ⟨0, cycleLen_pos ρ i.1⟩ x) := by
            have hcast : ∀ (t1 t2 : Fin d) (ht : t1 = t2)
                (h1' : f xs.1 = (ρ ^ t1.1) i.1) (h2' : f xs.1 = (ρ ^ t2.1) i.1),
                eFib i t1 ⟨xs.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩ =
                eFib i t2 ⟨xs.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩⟩ := by
              intro t1 t2 ht _ _; subst ht; rfl
            have hxs_mod : f xs.1 = (ρ ^ (s % d)) i.1 := by rw [hmod_s]; exact hx_s
            rw [← hcast ⟨s % d, Nat.mod_lt s (cycleLen_pos ρ i.1)⟩ ⟨s, by omega⟩ hsub_eq hxs_mod hx_s]
            exact hprev
          have hpow_eq : ((mkSigma g) ^ (s + 1)) x.1 = mkSigma g xs.1 := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          have hlhs : eFib i ⟨(s + 1) % d, Nat.mod_lt (s + 1) (cycleLen_pos ρ i.1)⟩
              ⟨((mkSigma g) ^ (s + 1)) x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [apply_pow_comm (hmk_comm g), (Finset.mem_filter.mp x.2).2, pow_mod_cycleLen_apply]⟩⟩ =
              eFib i (nextFin i ⟨s, by omega⟩) ⟨mkSigma g xs.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hmk_comm, (Finset.mem_filter.mp xs.2).2, ← hnext_pow i ⟨s, by omega⟩]⟩⟩ := by
            congr 1; exact Subtype.ext hpow_eq
          rw [hlhs, h1, hprev']
          rfl
      refine Equiv.ext fun y => ?_
      have h0 : (⟨d % d, Nat.mod_lt d (cycleLen_pos ρ i.1)⟩ : Fin d) = ⟨0, cycleLen_pos ρ i.1⟩ :=
        Fin.ext (Nat.mod_self d)
      let x : fiberSet f i.1 := (eFib i ⟨0, cycleLen_pos ρ i.1⟩).symm y
      have hstep_d := hstep d le_rfl x
      have hcast : ∀ (t1 t2 : Fin d) (ht : t1 = t2) (z : Fin n)
          (h1' : f z = (ρ ^ t1.1) i.1) (h2' : f z = (ρ ^ t2.1) i.1),
          eFib i t1 ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩ =
          eFib i t2 ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩⟩ := by
        intro t1 t2 ht _ _ _; subst ht; rfl
      have hxd : f (((mkSigma g) ^ d) x.1) = (ρ ^ (d % d)) i.1 := by
        rw [apply_pow_comm (hmk_comm g), (Finset.mem_filter.mp x.2).2, pow_mod_cycleLen_apply]
      have hx0 : f (((mkSigma g) ^ d) x.1) = (ρ ^ 0) i.1 := by
        rw [apply_pow_comm (hmk_comm g), (Finset.mem_filter.mp x.2).2, pow_cycleLen_apply]; rfl
      rw [hcast ⟨d % d, Nat.mod_lt d (cycleLen_pos ρ i.1)⟩ ⟨0, cycleLen_pos ρ i.1⟩ h0 _ hxd hx0] at hstep_d
      simp only [fiberPerm, x, Equiv.apply_symm_apply] at hstep_d ⊢
      exact hstep_d
    have hsum_eq : ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ =
        ∑ g : (∀ i : cycleReps ρ, Fin (cycleLen ρ i.1) → Equiv.Perm (Fin (fiberSet f i.1).card)),
          ∏ i : cycleReps ρ, w (fiberSet f i.1).card (cycleProd (cycleLen ρ i.1) (g i)) := by
      have hfilt : ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, f (σ x) = ρ (f x)),
            fiberProd w f σ ρ := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun σ : Equiv.Perm (Fin n) => ∀ x, f (σ x) = ρ (f x))]
        have h0 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ ∀ x, f (σ x) = ρ (f x)),
            fiberProd w f σ ρ = 0 := by
          refine Finset.sum_eq_zero fun σ hσ => ?_
          unfold fiberProd
          rw [dif_neg (Finset.mem_filter.mp hσ).2]
        rw [h0, add_zero]
      rw [hfilt]
      symm
      refine Finset.sum_nbij mkSigma ?_ ?_ ?_ ?_
      · intro g _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_comm g⟩
      · intro g1 _ g2 _ heq
        funext i t
        refine Equiv.ext fun y => ?_
        let x := (eFib i t).symm y
        have h1 := hmk_apply_coord g1 i t x
        have h2 := hmk_apply_coord g2 i t x
        have hx : mkSigma g1 x.1 = mkSigma g2 x.1 := Equiv.congr_fun heq x.1
        have hsub : (⟨mkSigma g1 x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hmk_comm, (Finset.mem_filter.mp x.2).2, ← hnext_pow]⟩⟩ : fiberSet f ((ρ ^ (nextFin i t).1) i.1)) =
            ⟨mkSigma g2 x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hmk_comm, (Finset.mem_filter.mp x.2).2, ← hnext_pow]⟩⟩ := Subtype.ext hx
        have hy : eFib i t x = y := by simp [x]
        rw [hy] at h1 h2
        rw [← h1, hsub, h2]
      · intro σ hσ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        let g : ∀ i : cycleReps ρ, Fin (cycleLen ρ i.1) → Equiv.Perm (Fin (fiberSet f i.1).card) :=
          fun i t =>
            let eStep : fiberSet f ((ρ ^ t.1) i.1) ≃ fiberSet f ((ρ ^ (nextFin i t).1) i.1) :=
              Equiv.ofBijective (fun x => ⟨σ x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hσ, (Finset.mem_filter.mp x.2).2, ← hnext_pow]⟩⟩) <| by
                  have hc : Fintype.card (fiberSet f ((ρ ^ t.1) i.1)) =
                      Fintype.card (fiberSet f ((ρ ^ (nextFin i t).1) i.1)) := by
                    rw [Fintype.card_coe, Fintype.card_coe, hsz_pow, hsz_pow]
                  rw [Fintype.bijective_iff_injective_and_card]
                  exact ⟨fun x1 x2 h => Subtype.ext (σ.injective (congr_arg Subtype.val h)), hc⟩
            (eFib i t).symm.trans (eStep.trans (eFib i (nextFin i t)))
        refine ⟨g, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        refine Equiv.ext fun x => ?_
        set p := eCoord.symm (f x)
        have hfx : f x = (ρ ^ p.2.1) p.1.1 := (eCoord.apply_symm_apply (f x)).symm
        let xSub : fiberSet f ((ρ ^ p.2.1) p.1.1) := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩
        have h1 := hmk_apply_coord g p.1 p.2 xSub
        have h2 : g p.1 p.2 (eFib p.1 p.2 xSub) =
            eFib p.1 (nextFin p.1 p.2) ⟨σ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hσ, hfx, ← hnext_pow]⟩⟩ := by
          simp [g, Equiv.trans_apply, Equiv.ofBijective_apply, xSub]
        rw [h2] at h1
        exact congr_arg Subtype.val ((eFib p.1 (nextFin p.1 p.2)).injective h1)
      · intro g _
        unfold fiberProd
        rw [dif_pos (hmk_comm g)]
        rw [← Finset.prod_coe_sort (cycleReps ρ)]
        refine Finset.prod_congr rfl fun i _ => ?_
        symm
        let e0 : fiberSet f i.1 ≃ Fin (fiberSet f i.1).card := eFib i ⟨0, cycleLen_pos ρ i.1⟩
        rw [evalW_eq_of_equiv hw _ e0]
        congr 1
        exact hmk_cycle g i
    rw [hsum_eq, ← Fintype.prod_sum (fun (i : cycleReps ρ) (gi : Fin (cycleLen ρ i.1) → Equiv.Perm (Fin (fiberSet f i.1).card)) =>
        w (fiberSet f i.1).card (cycleProd (cycleLen ρ i.1) gi))]
    have hprod_eval :
        (∏ i : cycleReps ρ, ∑ gi : Fin (cycleLen ρ i.1) → Equiv.Perm (Fin (fiberSet f i.1).card),
          w (fiberSet f i.1).card (cycleProd (cycleLen ρ i.1) gi)) =
        (∏ i : cycleReps ρ, (((fiberSet f i.1).card.factorial : ℚ) ^ cycleLen ρ i.1)) *
          ∏ i : cycleReps ρ, avgW w (fiberSet f i.1).card := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [sum_cycleProd (cycleLen ρ i.1) (cycleLen_pos ρ i.1), Fintype.card_perm, Fintype.card_fin]
      unfold avgW
      have hpos : (((fiberSet f i.1).card.factorial : ℚ)) ≠ 0 := by positivity
      have hd : cycleLen ρ i.1 = (cycleLen ρ i.1 - 1) + 1 := by
        have := cycleLen_pos ρ i.1; omega
      conv_rhs => rw [hd, pow_succ]
      field_simp
    rw [hprod_eval]
    have hfac_eq :
        (∏ i : cycleReps ρ, (((fiberSet f i.1).card.factorial : ℚ) ^ cycleLen ρ i.1)) =
        ∏ j : Fin k, ((fiberSet f j).card.factorial : ℚ) := by
      rw [← Equiv.prod_comp eCoord (fun j : Fin k => ((fiberSet f j).card.factorial : ℚ)),
        Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hconst : ∀ t : Fin (cycleLen ρ i.1),
          ((fiberSet f (eCoord ⟨i, t⟩)).card.factorial : ℚ) = ((fiberSet f i.1).card.factorial : ℚ) := by
        intro t
        change ((fiberSet f ((ρ ^ t.1) i.1)).card.factorial : ℚ) = _
        rw [hsz_pow]
      rw [Finset.prod_congr rfl (fun t _ => hconst t), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hfac_eq, Finset.prod_coe_sort (cycleReps ρ) (fun i => avgW w (fiberSet f i).card)]
  · rw [if_neg hsz]
    refine Finset.sum_eq_zero fun σ _ => ?_
    unfold fiberProd
    rw [dif_neg]
    intro hf
    apply hsz
    intro j
    symm
    refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
    · intro x hx
      simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hf, hx]
    · intro x1 _ x2 _ h; exact σ.injective h
    · intro y hy
      simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨σ.symm y, ?_, by simp⟩
      simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
      apply ρ.injective
      rw [← hf, Equiv.apply_symm_apply, hy]

private noncomputable def compLHS (n : ℕ) (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ)
    (P : ∀ k : ℕ, SimpleGraph (Fin k) → Prop) : ℚ := by
  classical
  exact (1 / (n.factorial : ℚ)) *
    ∑ σ : Equiv.Perm (Fin n),
      ∑ k ∈ Finset.Icc 1 n, (1 / (k.factorial : ℚ)) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
          ∑ ρ : Equiv.Perm (Fin k),
            ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
              fiberProd w f σ ρ

private noncomputable def compRHS (n : ℕ) (u : ℕ → ℚ)
    (P : ∀ k : ℕ, SimpleGraph (Fin k) → Prop) : ℚ := by
  classical
  exact ∑ k ∈ Finset.Icc 1 n, (1 / (k.factorial : ℚ)) *
    ∑ ρ : Equiv.Perm (Fin k),
      ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
        ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
            (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = n),
          ∏ i ∈ cycleReps ρ, u (sz i)

private theorem burnside_composition (n : ℕ) (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ)
    (hw : IsConjInv w) (P : ∀ k : ℕ, SimpleGraph (Fin k) → Prop) :
    compLHS n w P = compRHS n (avgW w) P := by
  classical
  unfold compLHS compRHS
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : (1 / (n.factorial : ℚ)) *
      ∑ σ : Equiv.Perm (Fin n), (1 / (k.factorial : ℚ)) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
          ∑ ρ : Equiv.Perm (Fin k),
            ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
              fiberProd w f σ ρ =
      (1 / (k.factorial : ℚ)) *
        ∑ ρ : Equiv.Perm (Fin k),
          ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
            ((1 / (n.factorial : ℚ)) *
              ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
                ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ) := by
    set S1 : ℚ := ∑ σ : Equiv.Perm (Fin n),
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
          ∑ ρ : Equiv.Perm (Fin k),
            ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
              fiberProd w f σ ρ
    rw [← Finset.mul_sum, show (1 / (n.factorial : ℚ)) * ((1 / (k.factorial : ℚ)) * S1) =
      (1 / (k.factorial : ℚ)) * ((1 / (n.factorial : ℚ)) * S1) by ring]
    congr 1
    dsimp only [S1]
    rw [Finset.sum_comm]
    have hinner :
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
          ∑ σ : Equiv.Perm (Fin n),
            ∑ ρ : Equiv.Perm (Fin k),
              ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
                fiberProd w f σ ρ =
        ∑ ρ : Equiv.Perm (Fin k),
          ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
            ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
              ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ := by
      trans ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
          ∑ ρ : Equiv.Perm (Fin k),
            ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) *
              ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ
      · refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  -- Group surjective f by fiber-size profile sz : Fin k → ℕ
  set SZ := (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
      (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = n)
  set Fsurj := Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f)
  have hsum_f : ∑ f ∈ Fsurj, ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ =
      ∑ f ∈ Fsurj.filter (fun f => ∀ j, (fiberSet f (ρ j)).card = (fiberSet f j).card),
        (∏ j : Fin k, ((fiberSet f j).card.factorial : ℚ)) *
          ∏ i ∈ cycleReps ρ, avgW w (fiberSet f i).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Fsurj (fun f => ∀ j, (fiberSet f (ρ j)).card = (fiberSet f j).card)]
    have h0 : ∑ f ∈ Fsurj.filter (fun f => ¬ ∀ j, (fiberSet f (ρ j)).card = (fiberSet f j).card),
        ∑ σ : Equiv.Perm (Fin n), fiberProd w f σ ρ = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [sum_perm_over_fiber_prod w hw ρ f, if_neg (Finset.mem_filter.mp hf).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [sum_perm_over_fiber_prod w hw ρ f, if_pos (Finset.mem_filter.mp hf).2]
  rw [hsum_f]
  have hfib_sum := Finset.sum_fiberwise_of_maps_to
    (s := Fsurj.filter (fun f => ∀ j, (fiberSet f (ρ j)).card = (fiberSet f j).card))
    (t := SZ)
    (g := fun f j => (fiberSet f j).card)
    (f := fun f => (∏ j : Fin k, ((fiberSet f j).card.factorial : ℚ)) *
      ∏ i ∈ cycleReps ρ, avgW w (fiberSet f i).card)
    (fun f hf => by
      simp only [Fsurj, SZ, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_Icc] at hf ⊢
      refine ⟨fun j => ⟨?_, ?_⟩, hf.2, ?_⟩
      · obtain ⟨x, hx⟩ := hf.1 j
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      · exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      · have hpart : ∑ j : Fin k, (fiberSet f j).card = (Finset.univ : Finset (Fin n)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp [fiberSet]
          · intro j1 _ j2 _ hne
            change Disjoint (fiberSet f j1) (fiberSet f j2)
            rw [Finset.disjoint_left]
            intro x h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart, Finset.card_univ, Fintype.card_fin])
  rw [← hfib_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sz hsz => ?_
  simp only [SZ, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hsz
  have hconst : ∀ f ∈ (Fsurj.filter (fun f => ∀ j, (fiberSet f (ρ j)).card = (fiberSet f j).card)).filter
      (fun f => (fun j => (fiberSet f j).card) = sz),
      (∏ j : Fin k, ((fiberSet f j).card.factorial : ℚ)) *
        ∏ i ∈ cycleReps ρ, avgW w (fiberSet f i).card =
      (∏ j : Fin k, ((sz j).factorial : ℚ)) * ∏ i ∈ cycleReps ρ, avgW w (sz i) := by
    intro f hf
    have hEq := (Finset.mem_filter.mp hf).2
    have hpt : ∀ j, (fiberSet f j).card = sz j := fun j => congr_fun hEq j
    simp only [hpt]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : ((Fsurj.filter (fun f => ∀ j, (fiberSet f (ρ j)).card = (fiberSet f j).card)).filter
      (fun f => (fun j => (fiberSet f j).card) = sz)).card =
      Fintype.card {f : Fin n → Fin k // ∀ j : Fin k, (Finset.univ.filter (fun x => f x = j)).card = sz j} := by
    rw [Fintype.card_subtype]
    refine congr_arg Finset.card (Finset.ext fun f => ?_)
    dsimp only [Fsurj]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, fiberSet]
    constructor
    · rintro ⟨_, hEq⟩ j; exact congr_fun hEq j
    · intro hEq
      refine ⟨⟨fun j => ?_, fun j => by rw [hEq, hEq, hsz.2.1]⟩, funext hEq⟩
      have hpos : 0 < (Finset.univ.filter (fun x => f x = j)).card := by
        rw [hEq]; exact (hsz.1 j).1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  rw [hcard_eq]
  have hmult : (Fintype.card {f : Fin n → Fin k // ∀ j : Fin k, (Finset.univ.filter (fun x => f x = j)).card = sz j} : ℚ) *
      ∏ j : Fin k, ((sz j).factorial : ℚ) = (n.factorial : ℚ) := by
    have hnat := card_fun_with_fiber_sizes k n sz hsz.2.2
    exact_mod_cast hnat
  have hnfac : (n.factorial : ℚ) ≠ 0 := by positivity
  calc (1 / (n.factorial : ℚ)) *
        ((Fintype.card {f : Fin n → Fin k // ∀ j : Fin k, (Finset.univ.filter (fun x => f x = j)).card = sz j} : ℚ) *
          ((∏ j : Fin k, ((sz j).factorial : ℚ)) * ∏ i ∈ cycleReps ρ, avgW w (sz i)))
      = (1 / (n.factorial : ℚ)) *
        (((Fintype.card {f : Fin n → Fin k // ∀ j : Fin k, (Finset.univ.filter (fun x => f x = j)).card = sz j} : ℚ) *
          ∏ j : Fin k, ((sz j).factorial : ℚ)) * ∏ i ∈ cycleReps ρ, avgW w (sz i)) := by ring
    _ = (1 / (n.factorial : ℚ)) * ((n.factorial : ℚ) * ∏ i ∈ cycleReps ρ, avgW w (sz i)) := by rw [hmult]
    _ = ∏ i ∈ cycleReps ρ, avgW w (sz i) := by field_simp

/-!
### Section 3b: Recursive Twin Weight `wT` and Its Exact Average `avg_wT`
-/

private noncomputable def wT (b : ℕ) : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ :=
  Nat.lt_wfRel.wf.fix (fun m rec τ => by
    classical
    exact if m = 0 then 0 else
      (if m ≤ b + 1 then 1 else 0) -
        ∑ k ∈ Finset.Icc 2 m, (1 / (k.factorial : ℚ)) *
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
            ∑ ρ : Equiv.Perm (Fin k),
              fiberProd (fun r => if h : r < m then rec r h else fun _ => 0) f τ ρ)

private lemma wT_zero (b : ℕ) (τ : Equiv.Perm (Fin 0)) : wT b 0 τ = 0 := by
  unfold wT
  rw [WellFounded.fix_eq]
  simp

private lemma wT_eq (b m : ℕ) (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    wT b m τ =
      (if m ≤ b + 1 then 1 else 0) -
        ∑ k ∈ Finset.Icc 2 m, (1 / (k.factorial : ℚ)) *
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
            ∑ ρ : Equiv.Perm (Fin k),
              fiberProd (wT b) f τ ρ := by
  classical
  have hm0 : m ≠ 0 := by omega
  conv_lhs => unfold wT; rw [WellFounded.fix_eq]
  rw [if_neg hm0]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  congr 1
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfsurj : Function.Surjective f := (Finset.mem_filter.mp hf).2
  refine Finset.sum_congr rfl fun ρ _ => ?_
  unfold fiberProd
  by_cases hcomm : ∀ x, f (τ x) = ρ (f x)
  · rw [dif_pos hcomm, dif_pos hcomm]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold evalW
    have hlt : Fintype.card (fiberSet f i) < m := by
      rw [Fintype.card_coe]
      have hne_exists : ∃ j : Fin k, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
        · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
      obtain ⟨j, hji⟩ := hne_exists
      obtain ⟨x, hx⟩ := hfsurj j
      have hssub : fiberSet f i ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        refine ⟨x, Finset.mem_univ x, ?_⟩
        simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hx]; exact hji
      calc (fiberSet f i).card < (Finset.univ : Finset (Fin m)).card := Finset.card_lt_card hssub
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    dsimp only
    rw [dif_pos hlt]
    rfl
  · rw [dif_neg hcomm, dif_neg hcomm]

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (τ : Equiv.Perm α) (n : ℕ) :
    (e.permCongr τ) ^ n = e.permCongr (τ ^ n) := by
  induction n with
  | zero => ext x; simp [Equiv.permCongr_apply]
  | succ n ih =>
    rw [pow_succ', pow_succ', ih]
    ext x
    simp [Equiv.permCongr_apply]

private lemma evalW_permCongr_of_lt {w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ} {m : ℕ}
    (hw : ∀ r < m, ∀ (τ π : Equiv.Perm (Fin r)), w r (π.permCongr τ) = w r τ)
    {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (σ : Equiv.Perm α) (hlt : Fintype.card α < m) :
    evalW w (e.permCongr σ) = evalW w σ := by
  unfold evalW
  have hcard : Fintype.card β = Fintype.card α := (Fintype.card_congr e).symm
  have haux : ∀ (c1 c2 : ℕ) (hc : c1 = c2) (hc2 : c2 < m) (e1 : β ≃ Fin c1) (e2 : α ≃ Fin c2),
      w c1 (e1.permCongr (e.permCongr σ)) = w c2 (e2.permCongr σ) := by
    intro c1 c2 hc hc2 e1 e2
    subst hc
    let π : Equiv.Perm (Fin c1) := e2.symm.trans (e.trans e1)
    have hcomp : π.permCongr (e2.permCongr σ) = e1.permCongr (e.permCongr σ) := by
      ext z; simp [π, Equiv.permCongr_apply]
    rw [← hcomp, hw c1 hc2]
  exact haux _ _ hcard hlt (Fintype.equivFin β) (Fintype.equivFin α)

private lemma isConjInv_wT (b : ℕ) : IsConjInv (wT b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro τ π
    by_cases hm : m = 0
    · subst hm; rw [wT_zero, wT_zero]
    · have hm1 : 1 ≤ m := by omega
      rw [wT_eq b m hm1 (π.permCongr τ), wT_eq b m hm1 τ]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      congr 1
      classical
      refine Finset.sum_nbij (fun f => f ∘ π) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        exact hf.comp π.surjective
      · intro f1 _ f2 _ heq
        funext x
        have := congr_fun heq (π.symm x)
        simpa using this
      · intro f' hf'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
        refine ⟨f' ∘ π.symm, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'.comp π.symm.surjective⟩), ?_⟩
        funext x; simp
      · intro f hf
        have hfsurj : Function.Surjective f := (Finset.mem_filter.mp hf).2
        refine Finset.sum_congr rfl fun ρ _ => ?_
        unfold fiberProd
        have hcomm_iff : (∀ x, f ((π.permCongr τ) x) = ρ (f x)) ↔ (∀ x, (f ∘ π) (τ x) = ρ ((f ∘ π) x)) := by
          constructor
          · intro h x
            have := h (π x)
            simpa [Function.comp, Equiv.permCongr_apply] using this
          · intro h x
            have := h (π.symm x)
            simpa [Function.comp, Equiv.permCongr_apply] using this
        by_cases h1 : ∀ x, f ((π.permCongr τ) x) = ρ (f x)
        · have h2 := hcomm_iff.mp h1
          rw [dif_pos h1, dif_pos h2]
          refine Finset.prod_congr rfl fun i _ => ?_
          let eFib : fiberSet (f ∘ π) i ≃ fiberSet f i :=
            { toFun := fun x => ⟨π x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩
              invFun := fun y => ⟨π.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [Function.comp, Equiv.apply_symm_apply]
                exact (Finset.mem_filter.mp y.2).2⟩⟩
              left_inv := fun x => Subtype.ext (by simp)
              right_inv := fun y => Subtype.ext (by simp) }
          have hconj : eFib.permCongr (fiberPerm (f ∘ π) τ ρ h2 i) = fiberPerm f (π.permCongr τ) ρ h1 i := by
            ext y
            simp only [Equiv.permCongr_apply, fiberPerm, restrictPerm_apply, eFib, Equiv.coe_fn_mk,
              Equiv.coe_fn_symm_mk]
            rw [permCongr_pow, Equiv.permCongr_apply]
          have hlt : Fintype.card (fiberSet (f ∘ π) i) < m := by
            rw [Fintype.card_coe]
            have hi := i.2
            have hne_exists : ∃ j : Fin k, j ≠ i := by
              by_cases hi0 : i.1 = 0
              · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
              · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
            obtain ⟨j, hji⟩ := hne_exists
            obtain ⟨x, hx⟩ := (hfsurj.comp π.surjective) j
            have hssub : fiberSet (f ∘ π) i ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
              refine ⟨x, Finset.mem_univ x, ?_⟩
              simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hx]; exact hji
            calc (fiberSet (f ∘ π) i).card < (Finset.univ : Finset (Fin m)).card := Finset.card_lt_card hssub
              _ = m := by rw [Finset.card_univ, Fintype.card_fin]
          rw [← hconj]
          exact evalW_permCongr_of_lt ih eFib (fiberPerm (f ∘ π) τ ρ h2 i) hlt
        · have h2 : ¬ ∀ x, (f ∘ π) (τ x) = ρ ((f ∘ π) x) := mt hcomm_iff.mpr h1
          rw [dif_neg h1, dif_neg h2]

private lemma sum_fiberProd_wT (b m : ℕ) (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    ∑ k ∈ Finset.Icc 1 m, (1 / (k.factorial : ℚ)) *
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
        ∑ ρ : Equiv.Perm (Fin k), fiberProd (wT b) f τ ρ =
      if m ≤ b + 1 then 1 else 0 := by
  classical
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hk1 : (1 / ((1 : ℕ).factorial : ℚ)) *
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin 1 => Function.Surjective f),
        ∑ ρ : Equiv.Perm (Fin 1), fiberProd (wT b) f τ ρ = wT b m τ := by
    have huniq_f : Finset.univ.filter (fun f : Fin m → Fin 1 => Function.Surjective f) = {fun _ => 0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext x; exact Subsingleton.elim _ _
      · intro hf; subst hf; intro y; exact ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩
    have huniq_ρ : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext ρ; simp [Subsingleton.elim ρ 1]
    rw [huniq_f, Finset.sum_singleton, huniq_ρ, Finset.sum_singleton]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul]
    unfold fiberProd
    have hcomm : ∀ x : Fin m, (fun _ : Fin m => (0 : Fin 1)) (τ x) = (1 : Equiv.Perm (Fin 1)) (0 : Fin 1) :=
      fun _ => rfl
    rw [dif_pos hcomm]
    have hreps : cycleReps (1 : Equiv.Perm (Fin 1)) = {0} := by
      ext i
      simp only [mem_cycleReps_iff, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun hi j _ => by subst hi; exact Fin.zero_le j⟩
    rw [hreps, Finset.prod_singleton]
    let e0 : fiberSet (fun _ : Fin m => (0 : Fin 1)) 0 ≃ Fin m :=
      ⟨Subtype.val, fun x => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
       fun _ => rfl, fun _ => rfl⟩
    rw [evalW_eq_of_equiv (isConjInv_wT b) _ e0]
    congr 1
    ext x
    have hcl : cycleLen (1 : Equiv.Perm (Fin 1)) 0 = 1 := by
      rw [cycleLen_eq_minimalPeriod]
      exact Function.minimalPeriod_id
    simp [fiberPerm, hcl, e0, Equiv.permCongr_apply]
  rw [hk1, wT_eq b m hm τ]
  ring

private lemma signOn_eq_prod_cycleReps {k : ℕ} (ρ : Equiv.Perm (Fin k)) (B : Finset (Fin k))
    (hB : ∀ j ∈ B, ρ j ∈ B) :
    signOn ρ B = ∏ _i ∈ (cycleReps ρ).filter (fun i => i ∈ B), (-1 : ℚ) := by
  classical
  have hpart : ∀ (S : Finset (Fin k)), S ⊆ cycleReps ρ →
      signOn ρ (S.biUnion (cycleOrb ρ)) = ∏ _i ∈ S, (-1 : ℚ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [signOn_empty]
    | insert a S ha ih =>
      intro hsub
      have ha_rep : a ∈ cycleReps ρ := hsub (Finset.mem_insert_self a S)
      have hS_sub : S ⊆ cycleReps ρ := Finset.Subset.trans (Finset.subset_insert a S) hsub
      rw [Finset.biUnion_insert, Finset.prod_insert ha]
      have hdisj : Disjoint (cycleOrb ρ a) (S.biUnion (cycleOrb ρ)) := by
        rw [Finset.disjoint_left]
        intro x hxa hxS
        rcases Finset.mem_biUnion.mp hxS with ⟨b, hbS, hxb⟩
        rw [mem_cycleOrb_iff] at hxa hxb
        obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρ x
        have hab : a = b := (huniq a ⟨ha_rep, hxa⟩).trans (huniq b ⟨hS_sub hbS, hxb⟩).symm
        exact ha (hab ▸ hbS)
      have ha_inv : ∀ x ∈ cycleOrb ρ a, ρ x ∈ cycleOrb ρ a := fun x hx => by
        rw [mem_cycleOrb_iff] at hx ⊢
        exact hx.trans ⟨1, by simp⟩
      have hS_inv : ∀ x ∈ S.biUnion (cycleOrb ρ), ρ x ∈ S.biUnion (cycleOrb ρ) := fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨b, hbS, hxb⟩
        refine Finset.mem_biUnion.mpr ⟨b, hbS, ?_⟩
        rw [mem_cycleOrb_iff] at hxb ⊢
        exact hxb.trans ⟨1, by simp⟩
      rw [signOn_union ρ _ _ hdisj ha_inv hS_inv, ih hS_sub]
      congr 1
      rw [signOn_eq ρ (cycleOrb ρ a) ha_inv]
      refine neg_one_pow_mul_sign_cycle ρ a (cycleOrb ρ a) (fun y => ?_)
      rw [mem_cycleOrb_iff]
      constructor
      · intro hsc
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := ρ) hsc
        exact ⟨m, by rw [← Equiv.Perm.coe_pow]; exact hm⟩
      · rintro ⟨m, rfl⟩
        exact ⟨(m : ℤ), by simp [Equiv.Perm.coe_pow]⟩
  have hB_eq : ((cycleReps ρ).filter (fun i => i ∈ B)).biUnion (cycleOrb ρ) = B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiB⟩, hxi⟩
      rw [mem_cycleOrb_iff] at hxi
      obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := ρ) hxi
      rw [← hm]
      clear hm hxi
      induction m with
      | zero => exact hiB
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hB _ ih
    · intro hxB
      obtain ⟨i, ⟨hi_rep, hi_sc⟩, _⟩ := exists_unique_cycleRep ρ x
      refine ⟨i, ⟨hi_rep, ?_⟩, (mem_cycleOrb_iff ρ i x).mpr hi_sc⟩
      obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := ρ) hi_sc.symm
      rw [← hm]
      clear hm hi_sc
      induction m with
      | zero => exact hxB
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hB _ ih
  conv_lhs => rw [← hB_eq]
  exact hpart _ (Finset.filter_subset (fun i => i ∈ B) (cycleReps ρ))

private lemma compRHS_top_u (b n : ℕ) (hn : 1 ≤ n) :
    compRHS n (fun m => (if m = 1 then 1 else 0) - (if m = b + 2 then 1 else 0))
      (fun _ H => H = ⊤) =
    if n ≤ b + 1 then 1 else 0 := by
  classical
  unfold compRHS
  set u : ℕ → ℚ := fun m => (if m = 1 then 1 else 0) - (if m = b + 2 then 1 else 0)
  -- For every k and ρ, #{H | H = ⊤ ∧ graphFix ρ H} = 1
  have htop_card : ∀ (k : ℕ) (ρ : Equiv.Perm (Fin k)),
      ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H)).card : ℚ) = 1 := by
    intro k ρ
    have hfilt : Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H) = {⊤} := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => h.1, fun h => ⟨h, fun u v => ?_⟩⟩
      subst h; simp [SimpleGraph.top_adj]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  -- Evaluate the inner sum for each k ∈ Icc 1 n
  have hk_eval : ∀ k ∈ Finset.Icc 1 n,
      (1 / (k.factorial : ℚ)) *
        ∑ ρ : Equiv.Perm (Fin k),
          ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H)).card : ℚ) *
            ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
                (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = n),
              ∏ i ∈ cycleReps ρ, u (sz i) =
      (if k = n then 1 else 0) + (if k + (b + 1) = n then -1 else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : ∑ ρ : Equiv.Perm (Fin k),
          ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H)).card : ℚ) *
            ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
                (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = n),
              ∏ i ∈ cycleReps ρ, u (sz i) =
        ∑ ρ : Equiv.Perm (Fin k),
          ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset.filter
              (fun B => (∀ j ∈ B, ρ j ∈ B) ∧ k + (b + 1) * B.card = n),
            signOn ρ B := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [htop_card k ρ, one_mul]
      set SZ := (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
          (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = n)
      -- Keep only sz with ∀ j, sz j = 1 ∨ sz j = b + 2
      have hdrop : ∑ sz ∈ SZ, ∏ i ∈ cycleReps ρ, u (sz i) =
          ∑ sz ∈ SZ.filter (fun sz => ∀ j, sz j = 1 ∨ sz j = b + 2), ∏ i ∈ cycleReps ρ, u (sz i) := by
        rw [← Finset.sum_filter_add_sum_filter_not SZ (fun sz => ∀ j, sz j = 1 ∨ sz j = b + 2)]
        have hzero : ∑ sz ∈ SZ.filter (fun sz => ¬ ∀ j, sz j = 1 ∨ sz j = b + 2),
            ∏ i ∈ cycleReps ρ, u (sz i) = 0 := by
          refine Finset.sum_eq_zero fun sz hsz => ?_
          simp only [SZ, Finset.mem_filter, not_forall, not_or] at hsz
          rcases hsz.2 with ⟨j, hj1, hj2⟩
          obtain ⟨i, ⟨hi_rep, hi_sc⟩, _⟩ := exists_unique_cycleRep ρ j
          have hsz_eq : sz i = sz j := by
            obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := ρ) hi_sc
            rw [← hm]
            clear hm hi_sc
            induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hsz.1.2.1, ih]
          refine Finset.prod_eq_zero hi_rep ?_
          simp [u, hsz_eq, hj1, hj2]
        rw [hzero, add_zero]
      rw [hdrop]
      refine Finset.sum_nbij (fun sz => Finset.univ.filter (fun j : Fin k => sz j = b + 2)) ?_ ?_ ?_ ?_
      · intro sz hsz
        simp only [SZ, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_powerset,
          Finset.subset_univ, true_and] at hsz ⊢
        refine ⟨fun j hj => ?_, ?_⟩
        · simp only [Finset.mem_univ, true_and] at hj ⊢
          rw [hsz.1.2.1, hj]
        · set B := Finset.univ.filter (fun j : Fin k => sz j = b + 2)
          have hsum_sz : ∑ j : Fin k, sz j = k + (b + 1) * B.card := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => sz j = b + 2)]
            have hA : ∑ j ∈ B, sz j = B.card * (b + 2) := by
              have : ∀ j ∈ B, sz j = b + 2 := fun j hj => (Finset.mem_filter.mp hj).2
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
            have hC : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ sz j = b + 2), sz j = (k - B.card) := by
              have : ∀ j ∈ Finset.univ.filter (fun j : Fin k => ¬ sz j = b + 2), sz j = 1 := fun j hj =>
                (hsz.2 j).resolve_right (Finset.mem_filter.mp hj).2
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
              have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
                (p := fun j => sz j = b + 2)
              change B.card + (Finset.univ.filter (fun j : Fin k => ¬ sz j = b + 2)).card = _ at htot
              rw [Finset.card_univ, Fintype.card_fin] at htot
              omega
            rw [hA, hC]
            have hle : B.card ≤ k := (Finset.card_le_univ B).trans (by rw [Fintype.card_fin])
            have hmul : B.card * (b + 2) = (b + 1) * B.card + B.card := by ring
            omega
          rw [← hsum_sz, hsz.1.2.2]
      · intro sz1 h1 sz2 h2 heq
        simp only [Finset.mem_coe, SZ, Finset.mem_filter] at h1 h2
        funext j
        have hj : sz1 j = b + 2 ↔ sz2 j = b + 2 := by
          have := Finset.ext_iff.mp heq j
          simpa using this
        rcases h1.2 j with h1a | h1b <;> rcases h2.2 j with h2a | h2b
        · rw [h1a, h2a]
        · exact absurd (hj.mpr h2b) (by omega)
        · exact absurd (hj.mp h1b) (by omega)
        · rw [h1b, h2b]
      · intro B hB
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hB
        let sz : Fin k → ℕ := fun j => if j ∈ B then b + 2 else 1
        refine ⟨sz, ?_, ?_⟩
        · simp only [Finset.mem_coe, SZ, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          refine ⟨⟨fun j => ?_, fun j => ?_, ?_⟩, fun j => by by_cases hj : j ∈ B <;> simp [sz, hj]⟩
          · by_cases hj : j ∈ B
            · simp only [sz, hj, ↓reduceIte]
              have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨j, hj⟩
              have hmul : b + 1 ≤ (b + 1) * B.card := Nat.le_mul_of_pos_right (b + 1) hpos
              omega
            · simp only [sz, hj, ↓reduceIte]; omega
          · have hiff : ρ j ∈ B ↔ j ∈ B := ⟨fun h => by
              have := mem_of_mem_inv ρ B hB.1 (ρ j) h; simpa using this, fun h => hB.1 j h⟩
            by_cases hj : j ∈ B
            · simp [sz, hj, hiff.mpr hj]
            · simp [sz, hj, mt hiff.mp hj]
          · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j ∈ B)]
            have h1' : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ∈ B), sz j = B.card * (b + 2) := by
              have hfilt : Finset.univ.filter (fun j : Fin k => j ∈ B) = B := by ext j; simp
              have hc : ∀ j ∈ B, sz j = b + 2 := fun j hj => by simp [sz, hj]
              rw [hfilt, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
            have h2' : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j ∈ B), sz j = k - B.card := by
              have hc : ∀ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j ∈ B), sz j = 1 :=
                fun j hj => by simp [sz, (Finset.mem_filter.mp hj).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
              have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
                (p := fun j => j ∈ B)
              have hfilt : Finset.univ.filter (fun j : Fin k => j ∈ B) = B := by ext j; simp
              rw [hfilt, Finset.card_univ, Fintype.card_fin] at htot
              omega
            have hle : B.card ≤ k := (Finset.card_le_univ B).trans (by rw [Fintype.card_fin])
            have hmul : B.card * (b + 2) = (b + 1) * B.card + B.card := by ring
            rw [h1', h2']; omega
        · ext j
          simp only [sz, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj : j ∈ B
          · simp [hj]
          · simp only [hj, ↓reduceIte, iff_false]; omega
      · intro sz hsz
        simp only [SZ, Finset.mem_filter] at hsz
        set B := Finset.univ.filter (fun j : Fin k => sz j = b + 2)
        have hB_inv : ∀ j ∈ B, ρ j ∈ B := fun j hj => by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [hsz.1.2.1, hj]
        rw [signOn_eq_prod_cycleReps ρ B hB_inv]
        rw [← Finset.prod_filter_mul_prod_filter_not (cycleReps ρ) (fun i => i ∈ B)]
        have h1' : ∏ i ∈ (cycleReps ρ).filter (fun i => i ∈ B), u (sz i) =
            ∏ i ∈ (cycleReps ρ).filter (fun i => i ∈ B), (-1 : ℚ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hiB : sz i = b + 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
          have hne1 : b + 2 ≠ 1 := by omega
          simp [u, hiB, hne1]
        have h2' : ∏ i ∈ (cycleReps ρ).filter (fun i => ¬ i ∈ B), u (sz i) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hnotB : sz i ≠ b + 2 := by
            intro h; exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hi1 : sz i = 1 := (hsz.2 i).resolve_right hnotB
          simp [u, hi1]
        rw [h1', h2', mul_one]
    rw [h1]
    -- Swap sums over ρ and B
    have hswap :
        ∑ ρ : Equiv.Perm (Fin k),
          ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset.filter
              (fun B => (∀ j ∈ B, ρ j ∈ B) ∧ k + (b + 1) * B.card = n), signOn ρ B =
        ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun B => k + (b + 1) * B.card = n),
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin k) => ∀ j ∈ B, ρ j ∈ B), signOn ρ B := by
      trans ∑ ρ : Equiv.Perm (Fin k),
          ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun B => k + (b + 1) * B.card = n),
            if ∀ j ∈ B, ρ j ∈ B then signOn ρ B else 0
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext B; simp only [Finset.mem_filter, Finset.mem_powerset]; tauto
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Finset.sum_filter]
    rw [hswap]
    have hB_sum : ∀ B : Finset (Fin k),
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin k) => ∀ j ∈ B, ρ j ∈ B), signOn ρ B =
          ((k - B.card).factorial : ℚ) * (if B.card = 0 then 1 else if B.card = 1 then -1 else 0) := by
      intro B
      set C := Finset.univ \ B
      have hdisj : Disjoint B C := Finset.disjoint_sdiff
      let mkP : Equiv.Perm B × Equiv.Perm C → Equiv.Perm (Fin k) := fun p =>
        Equiv.ofBijective (fun x : Fin k =>
          if h : x ∈ B then (p.1 ⟨x, h⟩).1
          else (p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1) <| by
            rw [← Finite.injective_iff_bijective]
            intro x y hxy
            by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
            · simp only [hx, hy, ↓reduceDIte] at hxy
              exact congr_arg Subtype.val (p.1.injective (Subtype.ext hxy))
            · simp only [hx, hy, ↓reduceDIte] at hxy
              have h1' := (p.1 ⟨x, hx⟩).2
              rw [hxy] at h1'
              exact absurd h1' (Finset.disjoint_right.mp hdisj (p.2 _).2)
            · simp only [hx, hy, ↓reduceDIte] at hxy
              exact absurd (p.1 ⟨y, hy⟩).2 (Finset.disjoint_right.mp hdisj (hxy ▸ (p.2 _).2))
            · simp only [hx, hy, ↓reduceDIte] at hxy
              exact congr_arg Subtype.val (p.2.injective (Subtype.ext hxy))
      have hmkB : ∀ p (x : Fin k) (hx : x ∈ B), mkP p x = (p.1 ⟨x, hx⟩).1 := fun p x hx => by
        change (if h : x ∈ B then (p.1 ⟨x, h⟩).1 else _) = _; simp [hx]
      have hmkC : ∀ p (x : Fin k) (hx : x ∈ C), mkP p x = (p.2 ⟨x, hx⟩).1 := fun p x hx => by
        have hxB : x ∉ B := Finset.disjoint_right.mp hdisj hx
        change (if h : x ∈ B then _ else (p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1) = _
        simp [hxB]
      have hbij : ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin k) => ∀ j ∈ B, ρ j ∈ B), signOn ρ B =
          ∑ p : Equiv.Perm B × Equiv.Perm C, signOn p.1 Finset.univ := by
        symm
        refine Finset.sum_nbij mkP ?_ ?_ ?_ ?_
        · intro p _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun j hj => by rw [hmkB p j hj]; exact (p.1 ⟨j, hj⟩).2
        · intro p1 _ p2 _ heq
          refine Prod.ext (Equiv.ext fun x => Subtype.ext ?_) (Equiv.ext fun x => Subtype.ext ?_)
          · have h := Equiv.congr_fun heq x.1; rw [hmkB p1 x.1 x.2, hmkB p2 x.1 x.2] at h; exact h
          · have h := Equiv.congr_fun heq x.1; rw [hmkC p1 x.1 x.2, hmkC p2 x.1 x.2] at h; exact h
        · intro ρ hρ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
          have hC_inv : ∀ x ∈ C, ρ x ∈ C := fun x hx => by
            rw [Finset.mem_sdiff] at hx ⊢
            refine ⟨Finset.mem_univ _, fun hρB => hx.2 ?_⟩
            have := mem_of_mem_inv ρ B hρ (ρ x) hρB; simpa using this
          refine ⟨(restrictPerm ρ B hρ, restrictPerm ρ C hC_inv), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          ext x
          by_cases hx : x ∈ B
          · rw [hmkB _ x hx]; rfl
          · have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
            rw [hmkC _ x hxC]; rfl
        · intro p _
          have hB_inv : ∀ x ∈ B, mkP p x ∈ B := fun x hx => by
            rw [hmkB p x hx]; exact (p.1 ⟨x, hx⟩).2
          rw [signOn_eq (mkP p) B hB_inv, signOn_eq p.1 Finset.univ (fun _ _ => Finset.mem_univ _),
            Finset.card_univ, Fintype.card_coe]
          congr 2
          let eu : ↥(Finset.univ : Finset B) ≃ B :=
            ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
          have hconj : eu.permCongr (restrictPerm p.1 Finset.univ (fun _ _ => Finset.mem_univ _)) =
              restrictPerm (mkP p) B hB_inv := by
            refine Equiv.ext fun x => Subtype.ext ?_
            simp only [Equiv.permCongr_apply, restrictPerm_apply, eu, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
            exact (hmkB p x.1 x.2).symm
          rw [← hconj, sign_permCongr']
      rw [hbij, Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul,
        sum_signOn_perm_univ, Fintype.card_coe]
      have hC_card : C.card = k - B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
      rw [hC_card]
    rw [Finset.sum_congr rfl (fun B _ => hB_sum B)]
    -- Split by B.card = 0, B.card = 1, B.card ≥ 2
    have hsplitB :
        ∑ B ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun B => k + (b + 1) * B.card = n),
          ((k - B.card).factorial : ℚ) * (if B.card = 0 then 1 else if B.card = 1 then -1 else 0) =
        (if k = n then (k.factorial : ℚ) else 0) +
          (if k + (b + 1) = n then (k : ℚ) * ((k - 1).factorial : ℚ) * (-1) else 0) := by
      set S := (Finset.univ : Finset (Fin k)).powerset.filter (fun B => k + (b + 1) * B.card = n)
      rw [← Finset.sum_filter_add_sum_filter_not S (fun B => B.card = 0)]
      have h0_part : ∑ B ∈ S.filter (fun B => B.card = 0),
          ((k - B.card).factorial : ℚ) * (if B.card = 0 then 1 else if B.card = 1 then -1 else 0) =
          if k = n then (k.factorial : ℚ) else 0 := by
        by_cases hkn : k = n
        · have hfilt : S.filter (fun B => B.card = 0) = {∅} := by
            ext B
            simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
              Finset.card_eq_zero, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by simp [h, hkn], h⟩⟩
          rw [hfilt, Finset.sum_singleton, if_pos hkn]; simp
        · have hfilt : S.filter (fun B => B.card = 0) = ∅ := by
            ext B
            simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
              Finset.notMem_empty, iff_false]
            rintro ⟨h1', h2'⟩; rw [h2', mul_zero, add_zero] at h1'; exact hkn h1'
          rw [hfilt, Finset.sum_empty, if_neg hkn]
      rw [h0_part]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun B => ¬ B.card = 0)) (fun B => B.card = 1)]
      have hge2 : ∑ B ∈ (S.filter (fun B => ¬ B.card = 0)).filter (fun B => ¬ B.card = 1),
          ((k - B.card).factorial : ℚ) * (if B.card = 0 then 1 else if B.card = 1 then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        simp only [Finset.mem_filter] at hB
        simp [hB.1.2, hB.2]
      rw [hge2, add_zero]
      by_cases hkn1 : k + (b + 1) = n
      · have hfilt : (S.filter (fun B => ¬ B.card = 0)).filter (fun B => B.card = 1) =
            (Finset.univ : Finset (Fin k)).powersetCard 1 := by
          ext B
          simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨_, h1'⟩; exact h1'
          · intro h1'; exact ⟨⟨by rw [h1', mul_one]; exact hkn1, by omega⟩, h1'⟩
        rw [hfilt, if_pos hkn1]
        have hconst : ∀ B ∈ (Finset.univ : Finset (Fin k)).powersetCard 1,
            ((k - B.card).factorial : ℚ) * (if B.card = 0 then 1 else if B.card = 1 then -1 else 0) =
            ((k - 1).factorial : ℚ) * (-1) := by
          intro B hB
          rw [(Finset.mem_powersetCard.mp hB).2]; simp
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, Nat.choose_one_right, nsmul_eq_mul]
        ring
      · have hfilt : (S.filter (fun B => ¬ B.card = 0)).filter (fun B => B.card = 1) = ∅ := by
          ext B
          simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨h1', _⟩, h2'⟩; rw [h2', mul_one] at h1'; exact hkn1 h1'
        rw [hfilt, Finset.sum_empty, if_neg hkn1]
    rw [hsplitB]
    have hkfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      have hnat : k = (k - 1) + 1 := by omega
      have hq : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hnat.symm
      conv_lhs => rw [hnat]
      rw [Nat.factorial_succ]; push_cast; rw [hq]
    have hkfac_ne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
    by_cases hkn : k = n <;> by_cases hkn1 : k + (b + 1) = n
    · omega
    · rw [if_pos hkn, if_neg hkn1, if_pos hkn, if_neg hkn1]; field_simp; ring
    · rw [if_neg hkn, if_pos hkn1, if_neg hkn, if_pos hkn1, hkfac]; field_simp; ring
    · rw [if_neg hkn, if_neg hkn1, if_neg hkn, if_neg hkn1]; ring
  rw [Finset.sum_congr rfl hk_eval, Finset.sum_add_distrib]
  have hsum1 : ∑ k ∈ Finset.Icc 1 n, (if k = n then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
  have hsum2 : ∑ k ∈ Finset.Icc 1 n, (if k + (b + 1) = n then (-1 : ℚ) else 0) =
      if b + 2 ≤ n then -1 else 0 := by
    by_cases hle : b + 2 ≤ n
    · rw [if_pos hle]
      rw [Finset.sum_eq_single (n - (b + 1))]
      · rw [if_pos (by omega)]
      · intro k _ hne; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [if_neg (by omega)]
  rw [hsum1, hsum2]
  by_cases h : n ≤ b + 1
  · have hnot : ¬ b + 2 ≤ n := by omega
    simp [h, hnot]
  · have hge : b + 2 ≤ n := by omega
    simp [h, hge]

private lemma avg_wT (b m : ℕ) (hm : 1 ≤ m) :
    avgW (wT b) m = (if m = 1 then 1 else 0) - (if m = b + 2 then 1 else 0) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    set u : ℕ → ℚ := fun r => (if r = 1 then 1 else 0) - (if r = b + 2 then 1 else 0)
    -- Apply burnside_composition to P_top k H := (H = ⊤)
    have hcomp := burnside_composition m (wT b) (isConjInv_wT b) (fun _ H => H = ⊤)
    have hlhs : compLHS m (wT b) (fun _ H => H = ⊤) = if m ≤ b + 1 then 1 else 0 := by
      unfold compLHS
      have htop_card : ∀ (k : ℕ) (ρ : Equiv.Perm (Fin k)),
          ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H)).card : ℚ) = 1 := by
        intro k ρ
        have hfilt : Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H) = {⊤} := by
          ext H
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, fun u v => by subst h; simp [SimpleGraph.top_adj]⟩⟩
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
      have hinner : ∀ σ : Equiv.Perm (Fin m),
          ∑ k ∈ Finset.Icc 1 m, (1 / (k.factorial : ℚ)) *
            ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
              ∑ ρ : Equiv.Perm (Fin k),
                ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H)).card : ℚ) *
                  fiberProd (wT b) f σ ρ =
          if m ≤ b + 1 then 1 else 0 := by
        intro σ
        have h1 : ∀ k ∈ Finset.Icc 1 m,
            (1 / (k.factorial : ℚ)) *
              ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
                ∑ ρ : Equiv.Perm (Fin k),
                  ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H)).card : ℚ) *
                    fiberProd (wT b) f σ ρ =
            (1 / (k.factorial : ℚ)) *
              ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
                ∑ ρ : Equiv.Perm (Fin k), fiberProd (wT b) f σ ρ := by
          intro k _
          congr 1; refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun ρ _ => ?_
          rw [htop_card k ρ, one_mul]
        rw [Finset.sum_congr rfl h1]
        exact sum_fiberProd_wT b m hm σ
      rw [Finset.sum_congr rfl (fun σ _ => hinner σ), Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hmfac : (m.factorial : ℚ) ≠ 0 := by positivity
      field_simp
    have hrhs_u := compRHS_top_u b m hm
    have heq : compRHS m (avgW (wT b)) (fun _ H => H = ⊤) = compRHS m u (fun _ H => H = ⊤) := by
      rw [← hcomp, hlhs, hrhs_u]
    -- Split k = 1 from k ∈ Icc 2 m on both sides of heq
    have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcomp_split : ∀ (v : ℕ → ℚ),
        compRHS m v (fun _ H => H = ⊤) =
        v m + ∑ k ∈ Finset.Icc 2 m, (1 / (k.factorial : ℚ)) *
          ∑ ρ : Equiv.Perm (Fin k),
            ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 m)).filter
                (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = m),
              ∏ i ∈ cycleReps ρ, v (sz i) := by
      intro v
      unfold compRHS
      have htop_card : ∀ (k : ℕ) (ρ : Equiv.Perm (Fin k)),
          ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H)).card : ℚ) = 1 := by
        intro k ρ
        have hfilt : Finset.univ.filter (fun H : SimpleGraph (Fin k) => H = ⊤ ∧ graphFix ρ H) = {⊤} := by
          ext H
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, fun u v => by subst h; simp [SimpleGraph.top_adj]⟩⟩
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
      have hsimp : ∀ k ∈ Finset.Icc 1 m,
          (1 / (k.factorial : ℚ)) *
            ∑ ρ : Equiv.Perm (Fin k),
              ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => (fun _ H => H = ⊤) k H ∧ graphFix ρ H)).card : ℚ) *
                ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 m)).filter
                    (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = m),
                  ∏ i ∈ cycleReps ρ, v (sz i) =
          (1 / (k.factorial : ℚ)) *
            ∑ ρ : Equiv.Perm (Fin k),
              ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 m)).filter
                  (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = m),
                ∏ i ∈ cycleReps ρ, v (sz i) := by
        intro k _
        congr 1
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hc : ((Finset.univ.filter (fun H : SimpleGraph (Fin k) => (fun _ H => H = ⊤) k H ∧ graphFix ρ H)).card : ℚ) = 1 := by
          convert htop_card k ρ
        rw [hc, one_mul]
      rw [Finset.sum_congr rfl hsimp]
      have hsplit_sum : ∀ f : ℕ → ℚ, ∑ k ∈ Finset.Icc 1 m, f k = f 1 + ∑ k ∈ Finset.Icc 2 m, f k :=
        fun f => by rw [hsplit, Finset.sum_insert (by simp)]
      rw [hsplit_sum]
      congr 1
      have huniq_ρ : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext ρ; simp [Subsingleton.elim ρ 1]
      have huniq_sz : (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 m)).filter
          (fun sz : Fin 1 → ℕ => (∀ j, sz ((1 : Equiv.Perm (Fin 1)) j) = sz j) ∧ ∑ j, sz j = m) =
          {fun _ => m} := by
        ext sz
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton,
          Fin.sum_univ_one]
        constructor
        · rintro ⟨_, _, hsum⟩; funext j; rw [Subsingleton.elim j 0]; exact hsum
        · intro h; subst h; exact ⟨fun _ => ⟨hm, le_rfl⟩, fun _ => rfl, rfl⟩
      have hreps : cycleReps (1 : Equiv.Perm (Fin 1)) = {0} := by
        ext i; simp only [mem_cycleReps_iff, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun hi j _ => by subst hi; exact Fin.zero_le j⟩
      rw [huniq_ρ, Finset.sum_singleton, huniq_sz, Finset.sum_singleton, hreps, Finset.prod_singleton]
      simp
    have hge2_eq :
        ∑ k ∈ Finset.Icc 2 m, (1 / (k.factorial : ℚ)) *
          ∑ ρ : Equiv.Perm (Fin k),
            ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 m)).filter
                (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = m),
              ∏ i ∈ cycleReps ρ, avgW (wT b) (sz i) =
        ∑ k ∈ Finset.Icc 2 m, (1 / (k.factorial : ℚ)) *
          ∑ ρ : Equiv.Perm (Fin k),
            ∑ sz ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 m)).filter
                (fun sz : Fin k → ℕ => (∀ j, sz (ρ j) = sz j) ∧ ∑ j, sz j = m),
              ∏ i ∈ cycleReps ρ, u (sz i) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      refine Finset.sum_congr rfl fun sz hsz => ?_
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hsz
      refine Finset.prod_congr rfl fun i _ => ?_
      have hlt : sz i < m := by
        have hi := i.2
        have hne_exists : ∃ j : Fin k, j ≠ i := by
          by_cases hi0 : i.1 = 0
          · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
          · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
        obtain ⟨j, hji⟩ := hne_exists
        have hle : sz i + sz j ≤ ∑ r : Fin k, sz r := by
          have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset (f := sz) hsub
          rw [Finset.sum_pair hji.symm] at hsum
          exact hsum
        have hj1 := (hsz.1 j).1
        omega
      exact ih (sz i) hlt (hsz.1 i).1
    rw [hcomp_split (avgW (wT b)), hcomp_split u, hge2_eq] at heq
    linarith

private noncomputable def wComb (a b m : ℕ) (τ : Equiv.Perm (Fin m)) : ℚ :=
  wL a m τ + wT b m τ - (if m = 1 then 1 else 0)

private lemma isConjInv_wComb (a b : ℕ) : IsConjInv (wComb a b) := by
  intro m τ π
  unfold wComb
  rw [isConjInv_wL a m τ π, isConjInv_wT b m τ π]

private lemma avg_wComb (a b m : ℕ) (hm : 1 ≤ m) :
    avgW (wComb a b) m =
      (if m = 1 then 1 else 0) - (if m = a + 2 then 1 else 0) - (if m = b + 2 then 1 else 0) := by
  unfold avgW wComb
  have hsplit : ∑ τ : Equiv.Perm (Fin m), (wL a m τ + wT b m τ - (if m = 1 then 1 else 0)) =
      (∑ τ : Equiv.Perm (Fin m), wL a m τ) + (∑ τ : Equiv.Perm (Fin m), wT b m τ) -
      (m.factorial : ℚ) * (if m = 1 then 1 else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit]
  have hmfac : (m.factorial : ℚ) ≠ 0 := by positivity
  have h1 : (1 / (m.factorial : ℚ)) * ((∑ τ : Equiv.Perm (Fin m), wL a m τ) +
      (∑ τ : Equiv.Perm (Fin m), wT b m τ) - (m.factorial : ℚ) * (if m = 1 then 1 else 0)) =
      avgW (wL a) m + avgW (wT b) m - (if m = 1 then 1 else 0) := by
    unfold avgW
    field_simp
  rw [h1, avg_wL a m hm, avg_wT b m hm]
  ring

private lemma compRHS_wComb_symm (n a b : ℕ) (P : ∀ k : ℕ, SimpleGraph (Fin k) → Prop) :
    compRHS n (avgW (wComb a b)) P = compRHS n (avgW (wComb b a)) P := by
  classical
  unfold compRHS
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congr_arg ((1 / (k.factorial : ℚ)) * ·) ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  refine congr_arg (((Finset.univ.filter (fun H : SimpleGraph (Fin k) => P k H ∧ graphFix ρ H)).card : ℚ) * ·) ?_
  refine Finset.sum_congr rfl fun sz hsz => ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hsz
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [avg_wComb a b (sz i) (hsz.1 i).1, avg_wComb b a (sz i) (hsz.1 i).1]
  ring

/-!
### Section 4a: Unlabeled Invariant Partitions and `1 / k!` Cancellation
-/

private def graphFixGen {β : Type*} (ρ : Equiv.Perm β) (H : SimpleGraph β) : Prop :=
  ∀ u v : β, H.Adj (ρ u) (ρ v) ↔ H.Adj u v

private def IsPartition {α : Type*} [Fintype α] [DecidableEq α] (Pt : Finset (Finset α)) : Prop :=
  (∀ B ∈ Pt, B.Nonempty) ∧
  (Pt : Set (Finset α)).PairwiseDisjoint id ∧
  Pt.biUnion id = Finset.univ

private def IsInvPartition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) : Prop :=
  IsPartition Pt ∧ ∀ B ∈ Pt, B.image σ ∈ Pt

private lemma block_of_exists_unique {α : Type*} [Fintype α] [DecidableEq α]
    {Pt : Finset (Finset α)} (hPt : IsPartition Pt) (x : α) :
    ∃! B : Finset α, B ∈ Pt ∧ x ∈ B := by
  have hx : x ∈ Pt.biUnion id := by rw [hPt.2.2]; exact Finset.mem_univ x
  rcases Finset.mem_biUnion.mp hx with ⟨B, hB, hxB⟩
  refine ⟨B, ⟨hB, hxB⟩, ?_⟩
  rintro B' ⟨hB', hxB'⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hPt.2.1 hB' hB hne) hxB' hxB

private noncomputable def blockOf {α : Type*} [Fintype α] [DecidableEq α]
    (Pt : Finset (Finset α)) (hPt : IsPartition Pt) (x : α) : Pt :=
  ⟨(block_of_exists_unique hPt x).choose, (block_of_exists_unique hPt x).choose_spec.1.1⟩

private lemma mem_blockOf {α : Type*} [Fintype α] [DecidableEq α]
    (Pt : Finset (Finset α)) (hPt : IsPartition Pt) (x : α) :
    x ∈ (blockOf Pt hPt x).1 :=
  (block_of_exists_unique hPt x).choose_spec.1.2

private lemma blockOf_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    (Pt : Finset (Finset α)) (hPt : IsPartition Pt) {x : α} {B : Pt} (hx : x ∈ B.1) :
    blockOf Pt hPt x = B :=
  Subtype.ext ((block_of_exists_unique hPt x).choose_spec.2 B.1 ⟨B.2, hx⟩).symm

private noncomputable def partPerm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) : Equiv.Perm Pt :=
  Equiv.ofBijective (fun B : Pt => ⟨B.1.image σ, hPt.2 B.1 B.2⟩) <| by
    rw [← Finite.injective_iff_bijective]
    intro B1 B2 heq
    have himg : B1.1.image σ = B2.1.image σ := congr_arg Subtype.val heq
    refine Subtype.ext (Finset.ext fun x => ?_)
    have h := Finset.ext_iff.mp himg (σ x)
    simp only [Finset.mem_image, σ.injective.eq_iff, exists_eq_right] at h
    exact h

private lemma partPerm_apply_val {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) (B : Pt) :
    (partPerm σ Pt hPt B).1 = B.1.image σ := rfl

private lemma partPerm_pow_val {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) (t : ℕ) (B : Pt) :
    ((partPerm σ Pt hPt ^ t) B).1 = B.1.image (σ ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, partPerm_apply_val, ih, Finset.image_image]
    congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl

private lemma partPerm_blockOf {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) (x : α) :
    blockOf Pt hPt.1 (σ x) = partPerm σ Pt hPt (blockOf Pt hPt.1 x) := by
  refine blockOf_eq_of_mem Pt hPt.1 ?_
  rw [partPerm_apply_val]
  exact Finset.mem_image_of_mem σ (mem_blockOf Pt hPt.1 x)

private noncomputable def partCycleLen {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) (B : Pt) : ℕ :=
  Function.minimalPeriod (partPerm σ Pt hPt) B

private lemma partCycleLen_pos {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) (B : Pt) :
    0 < partCycleLen σ Pt hPt B := by
  refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf (partPerm σ Pt hPt), orderOf_pos _, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl

private lemma partCycleLen_eq_of_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt)
    {k : ℕ} (e : Pt ≃ Fin k) (B : Pt) :
    cycleLen (e.permCongr (partPerm σ Pt hPt)) (e B) = partCycleLen σ Pt hPt B := by
  rw [cycleLen_eq_minimalPeriod, partCycleLen]
  have hiter : ∀ m : ℕ, ((e.permCongr (partPerm σ Pt hPt))^[m]) (e B) = e (((partPerm σ Pt hPt)^[m]) B) := by
    intro m
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, permCongr_pow, Equiv.permCongr_apply]
    simp
  have hper_iff : ∀ m : ℕ, Function.IsPeriodicPt (⇑(e.permCongr (partPerm σ Pt hPt))) m (e B) ↔
      Function.IsPeriodicPt (⇑(partPerm σ Pt hPt)) m B := fun m => by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter, e.injective.eq_iff]
  have hp1 : 0 < Function.minimalPeriod (⇑(partPerm σ Pt hPt)) B := partCycleLen_pos σ Pt hPt B
  have hp2 : 0 < Function.minimalPeriod (⇑(e.permCongr (partPerm σ Pt hPt))) (e B) := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨partCycleLen σ Pt hPt B, hp1, ?_⟩
    exact (hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)
  exact le_antisymm
    (((hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le hp1)
    (((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le hp2)

private noncomputable def blockPerm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) (B : Pt) :
    Equiv.Perm B.1 :=
  restrictPerm (σ ^ partCycleLen σ Pt hPt B) B.1 (fun x hx => by
    have hper : (partPerm σ Pt hPt ^ partCycleLen σ Pt hPt B) B = B := by
      rw [Equiv.Perm.coe_pow]
      exact Function.isPeriodicPt_minimalPeriod (partPerm σ Pt hPt) B
    have himg : B.1.image (σ ^ partCycleLen σ Pt hPt B) = B.1 := by
      rw [← partPerm_pow_val σ Pt hPt, hper]
    rw [← himg]
    exact Finset.mem_image_of_mem _ hx)

private lemma evalW_blockPerm_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ} (hw : IsConjInv w)
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt)
    {B1 B2 : Pt} (hsc : (partPerm σ Pt hPt).SameCycle B1 B2) :
    evalW w (blockPerm σ Pt hPt B2) = evalW w (blockPerm σ Pt hPt B1) := by
  obtain ⟨t, ht⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := partPerm σ Pt hPt) hsc
  subst ht
  have hcl : partCycleLen σ Pt hPt ((partPerm σ Pt hPt ^ t) B1) = partCycleLen σ Pt hPt B1 := by
    unfold partCycleLen
    have hiter : ∀ m : ℕ, ((partPerm σ Pt hPt)^[m]) ((partPerm σ Pt hPt ^ t) B1) =
        (partPerm σ Pt hPt ^ t) (((partPerm σ Pt hPt)^[m]) B1) := by
      intro m
      rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← pow_add, ← pow_add, add_comm]
    have hiff : ∀ m : ℕ, Function.IsPeriodicPt (⇑(partPerm σ Pt hPt)) m ((partPerm σ Pt hPt ^ t) B1) ↔
        Function.IsPeriodicPt (⇑(partPerm σ Pt hPt)) m B1 := fun m => by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter, (partPerm σ Pt hPt ^ t).injective.eq_iff]
    exact le_antisymm
      (((hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le (partCycleLen_pos σ Pt hPt B1))
      (((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le (partCycleLen_pos σ Pt hPt _))
  have himg : ((partPerm σ Pt hPt ^ t) B1).1 = B1.1.image (σ ^ t) := partPerm_pow_val σ Pt hPt t B1
  let e : B1.1 ≃ ((partPerm σ Pt hPt ^ t) B1).1 :=
    Equiv.ofBijective (fun x => ⟨(σ ^ t) x.1, by rw [himg]; exact Finset.mem_image_of_mem _ x.2⟩) <| by
      have hcard : Fintype.card B1.1 = Fintype.card ((partPerm σ Pt hPt ^ t) B1).1 := by
        rw [Fintype.card_coe, Fintype.card_coe, himg, Finset.card_image_of_injective _ (σ ^ t).injective]
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun x1 x2 h => Subtype.ext ((σ ^ t).injective (congr_arg Subtype.val h)), hcard⟩
  have hconj : e.permCongr (blockPerm σ Pt hPt B1) = blockPerm σ Pt hPt ((partPerm σ Pt hPt ^ t) B1) := by
    refine Equiv.ext fun y => Subtype.ext ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, blockPerm, restrictPerm_apply, hcl]
    change (σ ^ t) ((σ ^ partCycleLen σ Pt hPt B1) x.1) = (σ ^ partCycleLen σ Pt hPt B1) ((σ ^ t) x.1)
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
  rw [← hconj, evalW_permCongr hw]

private noncomputable def partCycleProd {α : Type*} [Fintype α] [DecidableEq α]
    (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ) (σ : Equiv.Perm α)
    (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) : ℚ :=
  let e := Fintype.equivFin Pt
  let ρ := e.permCongr (partPerm σ Pt hPt)
  ∏ i ∈ cycleReps ρ, evalW w (blockPerm σ Pt hPt (e.symm i))

private lemma partCycleProd_eq_of_equiv {α : Type*} [Fintype α] [DecidableEq α]
    {w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ} (hw : IsConjInv w)
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt)
    {k : ℕ} (e : Pt ≃ Fin k) :
    partCycleProd w σ Pt hPt =
      ∏ i ∈ cycleReps (e.permCongr (partPerm σ Pt hPt)), evalW w (blockPerm σ Pt hPt (e.symm i)) := by
  unfold partCycleProd
  set e0 := Fintype.equivFin Pt
  set ρ0 := e0.permCongr (partPerm σ Pt hPt)
  set ρ := e.permCongr (partPerm σ Pt hPt)
  have hsc_e0 : ∀ B1 B2 : Pt, ρ0.SameCycle (e0 B1) (e0 B2) ↔ (partPerm σ Pt hPt).SameCycle B1 B2 := by
    have hzpow : ∀ (B1 : Pt) (z : ℤ), (ρ0 ^ z) (e0 B1) = e0 (((partPerm σ Pt hPt) ^ z) B1) := by
      intro B1 z
      cases z with
      | ofNat m => simp [ρ0, permCongr_pow, Equiv.permCongr_apply]
      | negSucc m =>
        have hinv : ρ0⁻¹ = e0.permCongr (partPerm σ Pt hPt)⁻¹ :=
          inv_eq_of_mul_eq_one_right (by refine Equiv.ext fun x => ?_; simp [ρ0, Equiv.permCongr_apply])
        simp [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, Equiv.permCongr_apply]
    intro B1 B2
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, e0.injective (by rw [← hzpow]; exact hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [hzpow, hz]⟩
  have hsc_e : ∀ B1 B2 : Pt, ρ.SameCycle (e B1) (e B2) ↔ (partPerm σ Pt hPt).SameCycle B1 B2 := by
    have hzpow : ∀ (B1 : Pt) (z : ℤ), (ρ ^ z) (e B1) = e (((partPerm σ Pt hPt) ^ z) B1) := by
      intro B1 z
      cases z with
      | ofNat m => simp [ρ, permCongr_pow, Equiv.permCongr_apply]
      | negSucc m =>
        have hinv : ρ⁻¹ = e.permCongr (partPerm σ Pt hPt)⁻¹ :=
          inv_eq_of_mul_eq_one_right (by refine Equiv.ext fun x => ?_; simp [ρ, Equiv.permCongr_apply])
        simp [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, Equiv.permCongr_apply]
    intro B1 B2
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, e.injective (by rw [← hzpow]; exact hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [hzpow, hz]⟩
  let φ : Fin (Fintype.card Pt) → Fin k := fun i =>
    (exists_unique_cycleRep ρ (e (e0.symm i))).choose
  refine Finset.prod_nbij φ ?_ ?_ ?_ ?_
  · intro i _
    exact (exists_unique_cycleRep ρ (e (e0.symm i))).choose_spec.1.1
  · intro i1 h1 i2 h2 heq
    have h1' := (exists_unique_cycleRep ρ (e (e0.symm i1))).choose_spec.1.2
    have h2' := (exists_unique_cycleRep ρ (e (e0.symm i2))).choose_spec.1.2
    rw [show (exists_unique_cycleRep ρ (e (e0.symm i1))).choose = φ i1 from rfl, heq] at h1'
    have hsc12 : ρ.SameCycle (e (e0.symm i1)) (e (e0.symm i2)) := h1'.symm.trans h2'
    have hsc_part : (partPerm σ Pt hPt).SameCycle (e0.symm i1) (e0.symm i2) := (hsc_e _ _).mp hsc12
    have hsc0 : ρ0.SameCycle i1 i2 := by
      have := (hsc_e0 (e0.symm i1) (e0.symm i2)).mpr hsc_part
      simpa using this
    obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρ0 i2
    exact (huniq i1 ⟨Finset.mem_coe.mp h1, hsc0⟩).trans
      (huniq i2 ⟨Finset.mem_coe.mp h2, Equiv.Perm.SameCycle.refl ρ0 i2⟩).symm
  · intro j hj
    obtain ⟨i, ⟨hi_rep, hi_sc⟩, _⟩ := exists_unique_cycleRep ρ0 (e0 (e.symm j))
    refine ⟨i, Finset.mem_coe.mpr hi_rep, ?_⟩
    have hsc_part : (partPerm σ Pt hPt).SameCycle (e0.symm i) (e.symm j) := by
      have := (hsc_e0 (e0.symm i) (e.symm j)).mp (by simpa using hi_sc)
      exact this
    have hsc_ρ : ρ.SameCycle (e (e0.symm i)) j := by
      have := (hsc_e (e0.symm i) (e.symm j)).mpr hsc_part
      simpa using this
    obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρ (e (e0.symm i))
    have hφ := (exists_unique_cycleRep ρ (e (e0.symm i))).choose_spec.1
    exact (huniq (φ i) hφ).trans (huniq j ⟨Finset.mem_coe.mp hj, hsc_ρ.symm⟩).symm
  · intro i _
    have hφ_sc : ρ.SameCycle (φ i) (e (e0.symm i)) :=
      (exists_unique_cycleRep ρ (e (e0.symm i))).choose_spec.1.2
    have hsc_part : (partPerm σ Pt hPt).SameCycle (e.symm (φ i)) (e0.symm i) :=
      (hsc_e _ _).mp (by simpa using hφ_sc)
    exact evalW_blockPerm_sameCycle hw σ Pt hPt hsc_part

private lemma partCycleProd_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ} (hw : IsConjInv w)
    (e : α ≃ β) (σ : Equiv.Perm α) (Pt : Finset (Finset α)) (hPt : IsInvPartition σ Pt) :
    let Pt' : Finset (Finset β) := Pt.image (fun B => B.image e)
    ∀ hPt' : IsInvPartition (e.permCongr σ) Pt',
      partCycleProd w (e.permCongr σ) Pt' hPt' = partCycleProd w σ Pt hPt := by
  intro Pt' hPt'
  let ePt : Pt ≃ Pt' :=
    Equiv.ofBijective (fun B => ⟨B.1.image e, Finset.mem_image_of_mem _ B.2⟩) <| by
      refine ⟨fun B1 B2 h => Subtype.ext (Finset.ext fun x => ?_), fun B' => ?_⟩
      · have hm := Finset.ext_iff.mp (congr_arg Subtype.val h) (e x)
        simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right] at hm
        exact hm
      · rcases Finset.mem_image.mp B'.2 with ⟨B, hB, hBeq⟩
        exact ⟨⟨B, hB⟩, Subtype.ext hBeq⟩
  let eFin := Fintype.equivFin Pt
  let eFin' : Pt' ≃ Fin (Fintype.card Pt) := ePt.symm.trans eFin
  rw [partCycleProd_eq_of_equiv hw (e.permCongr σ) Pt' hPt' eFin',
    partCycleProd_eq_of_equiv hw σ Pt hPt eFin]
  have hperm_eq : eFin'.permCongr (partPerm (e.permCongr σ) Pt' hPt') = eFin.permCongr (partPerm σ Pt hPt) := by
    refine Equiv.ext fun i => ?_
    simp only [eFin', Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
    have hstep : partPerm (e.permCongr σ) Pt' hPt' (ePt (eFin.symm i)) = ePt (partPerm σ Pt hPt (eFin.symm i)) := by
      refine Subtype.ext ?_
      change ((eFin.symm i).1.image e).image (e.permCongr σ) = ((eFin.symm i).1.image σ).image e
      rw [Finset.image_image, Finset.image_image]
      congr 1; funext x; simp [Equiv.permCongr_apply]
    rw [hstep, Equiv.symm_apply_apply]
  rw [hperm_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  set B := eFin.symm i
  have he' : eFin'.symm i = ePt B := by simp [eFin', B]
  rw [he']
  have hcl : partCycleLen (e.permCongr σ) Pt' hPt' (ePt B) = partCycleLen σ Pt hPt B := by
    have h1 := partCycleLen_eq_of_equiv (e.permCongr σ) Pt' hPt' eFin' (ePt B)
    have h2 := partCycleLen_eq_of_equiv σ Pt hPt eFin B
    rw [hperm_eq] at h1
    have hi : eFin' (ePt B) = eFin B := by simp [eFin', B]
    rw [hi] at h1
    exact h1.symm.trans h2
  let eB : B.1 ≃ (ePt B).1 :=
    Equiv.ofBijective (fun x => ⟨e x.1, Finset.mem_image_of_mem e x.2⟩) <| by
      refine ⟨fun x1 x2 h => Subtype.ext (e.injective (congr_arg Subtype.val h)), fun y => ?_⟩
      rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxe⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxe⟩
  have hconj : eB.permCongr (blockPerm σ Pt hPt B) = blockPerm (e.permCongr σ) Pt' hPt' (ePt B) := by
    refine Equiv.ext fun y => Subtype.ext ?_
    obtain ⟨x, rfl⟩ := eB.surjective y
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, blockPerm, restrictPerm_apply, hcl]
    change e ((σ ^ partCycleLen σ Pt hPt B) x.1) = ((e.permCongr σ) ^ partCycleLen σ Pt hPt B) (e x.1)
    rw [permCongr_pow, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [← hconj, evalW_permCongr hw]

private noncomputable def invPartFinset {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : Finset (Finset (Finset α)) := by
  classical
  exact Finset.univ.filter (IsInvPartition σ)

private lemma mem_invPartFinset {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Pt : Finset (Finset α)) :
    Pt ∈ invPartFinset σ ↔ IsInvPartition σ Pt := by
  classical
  simp [invPartFinset]

private noncomputable def fixedGraphCount {β : Type*} [Fintype β]
    (Q : SimpleGraph β → Prop) (ρ : Equiv.Perm β) : ℕ := by
  classical
  exact (Finset.univ.filter (fun H : SimpleGraph β => Q H ∧ graphFixGen ρ H)).card

private theorem sum_surj_eq_sum_invPart {n : ℕ} (hn : 1 ≤ n)
    (w : ∀ m : ℕ, Equiv.Perm (Fin m) → ℚ) (hw : IsConjInv w)
    (σ : Equiv.Perm (Fin n))
    (Q : ∀ {β : Type} [Fintype β], SimpleGraph β → Prop)
    (hQ : ∀ {β γ : Type} [Fintype β] [Fintype γ] (e : β ≃ γ) (H : SimpleGraph β),
      Q H ↔ Q (H.map e.toEmbedding)) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k.factorial : ℚ)) *
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
        ∑ ρ : Equiv.Perm (Fin k),
          (fixedGraphCount Q ρ : ℚ) * fiberProd w f σ ρ =
    ∑ Pt ∈ (invPartFinset σ).attach,
      (fixedGraphCount Q (partPerm σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2)) : ℚ) *
        partCycleProd w σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) := by
  classical
  -- Group partitions by cardinality k ∈ Icc 1 n on the RHS
  have hrhs_split :
      ∑ Pt ∈ (invPartFinset σ).attach,
        (fixedGraphCount Q (partPerm σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2)) : ℚ) *
          partCycleProd w σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ Pt ∈ (invPartFinset σ).attach.filter (fun Pt => Pt.1.card = k),
          (fixedGraphCount Q (partPerm σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2)) : ℚ) *
            partCycleProd w σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to
      (s := (invPartFinset σ).attach) (t := Finset.Icc 1 n) (g := fun Pt => Pt.1.card) ?_ _
    intro Pt _
    have hPt := (mem_invPartFinset σ Pt.1).mp Pt.2
    rw [Finset.mem_Icc]
    constructor
    · by_contra h0
      have he : Pt.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have huniv := hPt.1.2.2
      rw [he, Finset.biUnion_empty] at huniv
      have hmem : (⟨0, by omega⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := huniv ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ hmem
    · have hsum : ∑ B ∈ Pt.1, B.card = n := by
        change ∑ B ∈ Pt.1, (id B).card = n
        rw [← Finset.card_biUnion hPt.1.2.1, hPt.1.2.2, Finset.card_univ, Fintype.card_fin]
      have hge1 : Pt.1.card ≤ ∑ B ∈ Pt.1, B.card := by
        calc Pt.1.card = ∑ _B ∈ Pt.1, 1 := by simp
          _ ≤ ∑ B ∈ Pt.1, B.card := Finset.sum_le_sum fun B hB => Finset.card_pos.mpr (hPt.1.1 B hB)
      omega
  rw [hrhs_split]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  let partOf : (Fin n → Fin k) → Finset (Finset (Fin n)) := fun f =>
    Finset.univ.image (fiberSet f)
  have hpartOf_inv : ∀ (f : Fin n → Fin k) (hf : Function.Surjective f) (ρ : Equiv.Perm (Fin k)),
      (∀ x, f (σ x) = ρ (f x)) → IsInvPartition σ (partOf f) ∧ (partOf f).card = k := by
    intro f hf ρ hcomm
    have hdisj : (partOf f : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro B1 h1 B2 h2 hne
      rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j2, _, rfl⟩
      change Disjoint (fiberSet f j1) (fiberSet f j2)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hj : j1 = j2 := (Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2
      exact hne (congr_arg (fiberSet f) hj)
    have hnonempty : ∀ B ∈ partOf f, B.Nonempty := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      obtain ⟨x, hx⟩ := hf j
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hunion : (partOf f).biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨fiberSet f (f x), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hinv : ∀ B ∈ partOf f, B.image σ ∈ partOf f := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      have himg : (fiberSet f j).image σ = fiberSet f (ρ j) := by
        ext y
        simp only [Finset.mem_image, fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; rw [hcomm, hx]
        · intro hy
          refine ⟨σ.symm y, ?_, by simp⟩
          apply ρ.injective
          rw [← hcomm, Equiv.apply_symm_apply, hy]
      rw [himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hcard : (partOf f).card = k := by
      rw [Finset.card_image_of_injective _ (fun j1 j2 h => by
        obtain ⟨x, hx⟩ := hf j1
        have hx2 : x ∈ fiberSet f j2 := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        exact hx.symm.trans (Finset.mem_filter.mp hx2).2), Finset.card_univ, Fintype.card_fin]
    exact ⟨⟨⟨hnonempty, hdisj, hunion⟩, hinv⟩, hcard⟩
  set Fsurj := Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f)
  set PSet := (invPartFinset σ).attach.filter (fun Pt => Pt.1.card = k)
  have hdrop :
      ∑ f ∈ Fsurj, ∑ ρ : Equiv.Perm (Fin k),
        (fixedGraphCount Q ρ : ℚ) * fiberProd w f σ ρ =
      ∑ f ∈ Fsurj.filter (fun f => IsInvPartition σ (partOf f)),
        ∑ ρ : Equiv.Perm (Fin k),
          (fixedGraphCount Q ρ : ℚ) * fiberProd w f σ ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not Fsurj (fun f => IsInvPartition σ (partOf f))]
    have h0 : ∑ f ∈ Fsurj.filter (fun f => ¬ IsInvPartition σ (partOf f)),
        ∑ ρ : Equiv.Perm (Fin k), (fixedGraphCount Q ρ : ℚ) * fiberProd w f σ ρ = 0 := by
      refine Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun ρ _ => ?_
      simp only [Fsurj, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      unfold fiberProd
      rw [dif_neg]
      · ring
      · intro hcomm; exact hf.2 (hpartOf_inv f hf.1 ρ hcomm).1
    rw [h0, add_zero]
  rw [hdrop]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Fsurj.filter (fun f => IsInvPartition σ (partOf f)))
    (t := PSet.image Subtype.val)
    (g := partOf)
    (f := fun f => ∑ ρ : Equiv.Perm (Fin k), (fixedGraphCount Q ρ : ℚ) * fiberProd w f σ ρ)
    (fun f hf => by
      simp only [Fsurj, PSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach] at hf ⊢
      have hcard : (partOf f).card = k := by
        rw [Finset.card_image_of_injective _ (fun j1 j2 h => by
          obtain ⟨x, hx⟩ := hf.1 j1
          have hx2 : x ∈ fiberSet f j2 := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          exact hx.symm.trans (Finset.mem_filter.mp hx2).2), Finset.card_univ, Fintype.card_fin]
      exact ⟨⟨partOf f, (mem_invPartFinset σ _).mpr hf.2⟩, hcard, rfl⟩)
  rw [← hfib, Finset.mul_sum]
  symm
  refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
  · intro Pt hPt; exact Finset.mem_image_of_mem Subtype.val hPt
  · intro Pt1 _ Pt2 _ h; exact Subtype.ext h
  · intro Pt hPt
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hPt) with ⟨Pt', hPt', rfl⟩
    exact ⟨Pt', Finset.mem_coe.mpr hPt', rfl⟩
  · intro Pt hPt
    have hPt_inv : IsInvPartition σ Pt.1 := (mem_invPartFinset σ Pt.1).mp Pt.2
    have hPt_card : Pt.1.card = k := (Finset.mem_filter.mp hPt).2
    let mkF : (Pt.1 ≃ Fin k) → (Fin n → Fin k) := fun e x => e (blockOf Pt.1 hPt_inv.1 x)
    have hmkF_fib : ∀ (e : Pt.1 ≃ Fin k) (j : Fin k), fiberSet (mkF e) j = (e.symm j).1 := by
      intro e j
      ext x
      simp only [fiberSet, mkF, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hb : blockOf Pt.1 hPt_inv.1 x = e.symm j := by
          apply e.injective; rw [hx, Equiv.apply_symm_apply]
        rw [← hb]; exact mem_blockOf Pt.1 hPt_inv.1 x
      · intro hx
        rw [blockOf_eq_of_mem Pt.1 hPt_inv.1 hx, Equiv.apply_symm_apply]
    have hmkF_surj : ∀ e : Pt.1 ≃ Fin k, Function.Surjective (mkF e) := fun e j => by
      obtain ⟨x, hx⟩ := hPt_inv.1.1 (e.symm j).1 (e.symm j).2
      exact ⟨x, by dsimp only [mkF]; rw [blockOf_eq_of_mem Pt.1 hPt_inv.1 hx, Equiv.apply_symm_apply]⟩
    have hmkF_part : ∀ e : Pt.1 ≃ Fin k, partOf (mkF e) = Pt.1 := fun e => by
      ext B
      simp only [partOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; rw [hmkF_fib]; exact (e.symm j).2
      · intro hB; exact ⟨e ⟨B, hB⟩, by rw [hmkF_fib, Equiv.symm_apply_apply]⟩
    have hmkF_term : ∀ e : Pt.1 ≃ Fin k,
        ∑ ρ : Equiv.Perm (Fin k), (fixedGraphCount Q ρ : ℚ) * fiberProd w (mkF e) σ ρ =
        (fixedGraphCount Q (partPerm σ Pt.1 hPt_inv) : ℚ) * partCycleProd w σ Pt.1 hPt_inv := by
      intro e
      set ρe := e.permCongr (partPerm σ Pt.1 hPt_inv)
      have hcomm_e : ∀ x, mkF e (σ x) = ρe (mkF e x) := fun x => by
        change e (blockOf Pt.1 hPt_inv.1 (σ x)) = (e.permCongr (partPerm σ Pt.1 hPt_inv)) (e (blockOf Pt.1 hPt_inv.1 x))
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, partPerm_blockOf]
      rw [Finset.sum_eq_single ρe]
      · have hGcard : fixedGraphCount Q ρe = fixedGraphCount Q (partPerm σ Pt.1 hPt_inv) := by
          unfold fixedGraphCount
          symm
          refine Finset.card_bij (fun H _ => H.map e.toEmbedding) ?_ ?_ ?_
          · intro H hH
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
            refine ⟨(hQ e H).mp hH.1, fun u v => ?_⟩
            simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨a, b, hab, ha, hb⟩
              refine ⟨(partPerm σ Pt.1 hPt_inv).symm a, (partPerm σ Pt.1 hPt_inv).symm b, ?_, ?_, ?_⟩
              · have := hH.2 ((partPerm σ Pt.1 hPt_inv).symm a) ((partPerm σ Pt.1 hPt_inv).symm b)
                exact this.mp (by simpa using hab)
              · apply ρe.injective
                simp only [ρe, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
                exact ha
              · apply ρe.injective
                simp only [ρe, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
                exact hb
            · rintro ⟨a, b, hab, rfl, rfl⟩
              refine ⟨partPerm σ Pt.1 hPt_inv a, partPerm σ Pt.1 hPt_inv b, (hH.2 a b).mpr hab, ?_, ?_⟩
              · simp [ρe, Equiv.permCongr_apply]
              · simp [ρe, Equiv.permCongr_apply]
          · intro H1 _ H2 _ hEq
            ext a b
            have h := SimpleGraph.ext_iff.mp hEq
            have hab := congr_fun (congr_fun h (e a)) (e b)
            simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, e.injective.eq_iff,
              exists_eq_right_right, exists_eq_right] at hab
            exact eq_iff_iff.mp hab
          · intro H' hH'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH'
            let H : SimpleGraph Pt.1 := H'.map e.symm.toEmbedding
            have hmap : H.map e.toEmbedding = H' := by
              ext u v
              simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩; simpa using hab
              · intro huv; exact ⟨e.symm u, e.symm v, ⟨u, v, huv, rfl, rfl⟩, by simp, by simp⟩
            refine ⟨H, ?_, hmap⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨(hQ e H).mpr (hmap.symm ▸ hH'.1), fun a b => ?_⟩
            have hmap_adj : ∀ u v : Pt.1, H.Adj u v ↔ H'.Adj (e u) (e v) := fun u v => by
              simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨u', v', huv', hu', hv'⟩
                rw [← e.apply_symm_apply u', ← e.apply_symm_apply v', hu', hv'] at huv'
                exact huv'
              · intro h; exact ⟨e u, e v, h, by simp, by simp⟩
            rw [hmap_adj, hmap_adj]
            have h1 := hH'.2 (e a) (e b)
            have h2 : H'.Adj (e (partPerm σ Pt.1 hPt_inv a)) (e (partPerm σ Pt.1 hPt_inv b)) ↔
                H'.Adj (ρe (e a)) (ρe (e b)) := by
              simp [ρe, Equiv.permCongr_apply]
            exact h2.trans h1
        rw [hGcard]
        congr 1
        unfold fiberProd
        rw [dif_pos hcomm_e, partCycleProd_eq_of_equiv hw σ Pt.1 hPt_inv e]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hfib_eq : fiberSet (mkF e) i = (e.symm i).1 := hmkF_fib e i
        let eSub : fiberSet (mkF e) i ≃ (e.symm i).1 :=
          ⟨fun x => ⟨x.1, hfib_eq ▸ x.2⟩, fun y => ⟨y.1, hfib_eq.symm ▸ y.2⟩,
           fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
        have hcl : cycleLen ρe i = partCycleLen σ Pt.1 hPt_inv (e.symm i) := by
          have := partCycleLen_eq_of_equiv σ Pt.1 hPt_inv e (e.symm i)
          simpa [ρe] using this
        have hconj : eSub.permCongr (fiberPerm (mkF e) σ ρe hcomm_e i) =
            blockPerm σ Pt.1 hPt_inv (e.symm i) := by
          refine Equiv.ext fun y => Subtype.ext ?_
          simp only [Equiv.permCongr_apply, fiberPerm, blockPerm, restrictPerm_apply, eSub,
            Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hcl]
        rw [← hconj, evalW_permCongr hw]
      · intro ρ _ hne
        unfold fiberProd
        rw [dif_neg]
        · ring
        · intro hcomm
          apply hne
          refine Equiv.ext fun j => ?_
          obtain ⟨x, hx⟩ := hmkF_surj e j
          rw [← hx, ← hcomm, hcomm_e]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_f :
        ∑ f ∈ (Fsurj.filter (fun f => IsInvPartition σ (partOf f))).filter (fun f => partOf f = Pt.1),
          ∑ ρ : Equiv.Perm (Fin k), (fixedGraphCount Q ρ : ℚ) * fiberProd w f σ ρ =
        (k.factorial : ℚ) *
          ((fixedGraphCount Q (partPerm σ Pt.1 hPt_inv) : ℚ) * partCycleProd w σ Pt.1 hPt_inv) := by
      have hbij :
          ∑ f ∈ (Fsurj.filter (fun f => IsInvPartition σ (partOf f))).filter (fun f => partOf f = Pt.1),
            ∑ ρ : Equiv.Perm (Fin k), (fixedGraphCount Q ρ : ℚ) * fiberProd w f σ ρ =
          ∑ _e : Pt.1 ≃ Fin k,
            (fixedGraphCount Q (partPerm σ Pt.1 hPt_inv) : ℚ) * partCycleProd w σ Pt.1 hPt_inv := by
        symm
        refine Finset.sum_nbij mkF ?_ ?_ ?_ ?_
        · intro e _
          simp only [Fsurj, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hmkF_surj e, hmkF_part e ▸ hPt_inv⟩, hmkF_part e⟩
        · intro e1 _ e2 _ hEq
          refine Equiv.ext fun B => ?_
          obtain ⟨x, hx⟩ := hPt_inv.1.1 B.1 B.2
          have h := congr_fun hEq x
          simp only [mkF, blockOf_eq_of_mem Pt.1 hPt_inv.1 hx] at h
          exact h
        · intro f hf
          simp only [Finset.mem_coe, Fsurj, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          let eInv : Fin k → Pt.1 := fun j =>
            ⟨fiberSet f j, hf.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
          have heInv_bij : Function.Bijective eInv := by
            have hcard : Fintype.card (Fin k) = Fintype.card Pt.1 := by
              rw [Fintype.card_fin, Fintype.card_coe, hPt_card]
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨fun j1 j2 h => ?_, hcard⟩
            have hset : fiberSet f j1 = fiberSet f j2 := congr_arg Subtype.val h
            obtain ⟨x, hx⟩ := hf.1.1 j1
            have hx2 : x ∈ fiberSet f j2 := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            exact hx.symm.trans (Finset.mem_filter.mp hx2).2
          let e : Pt.1 ≃ Fin k := (Equiv.ofBijective eInv heInv_bij).symm
          refine ⟨e, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          funext x
          change e (blockOf Pt.1 hPt_inv.1 x) = f x
          apply (Equiv.ofBijective eInv heInv_bij).injective
          rw [Equiv.apply_symm_apply]
          refine blockOf_eq_of_mem Pt.1 hPt_inv.1 ?_
          change x ∈ fiberSet f (f x)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro e _
          exact (hmkF_term e).symm
      rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_equiv : Fintype.card (Pt.1 ≃ Fin k) = k.factorial := by
        have h1 : Fintype.card Pt.1 = k := by rw [Fintype.card_coe, hPt_card]
        let e0 : Pt.1 ≃ Fin k := Fintype.equivFinOfCardEq h1
        rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin k))), Fintype.card_perm, Fintype.card_fin]
      rw [hcard_equiv]
    rw [hsum_f]
    have hkfac : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp

private lemma sum_invPart_wT {α : Type*} [Fintype α] [DecidableEq α]
    (hpos : 1 ≤ Fintype.card α) (b : ℕ) (τ : Equiv.Perm α) :
    ∑ Pt ∈ (invPartFinset τ).attach,
      partCycleProd (wT b) τ Pt.1 ((mem_invPartFinset τ Pt.1).mp Pt.2) =
    if Fintype.card α ≤ b + 1 then 1 else 0 := by
  classical
  set m := Fintype.card α
  let e : α ≃ Fin m := Fintype.equivFin α
  have htrans :
      ∑ Pt ∈ (invPartFinset τ).attach,
        partCycleProd (wT b) τ Pt.1 ((mem_invPartFinset τ Pt.1).mp Pt.2) =
      ∑ Pt ∈ (invPartFinset (e.permCongr τ)).attach,
        partCycleProd (wT b) (e.permCongr τ) Pt.1 ((mem_invPartFinset (e.permCongr τ) Pt.1).mp Pt.2) := by
    have hmap_inv : ∀ (Pt : Finset (Finset α)), IsInvPartition τ Pt →
        IsInvPartition (e.permCongr τ) (Pt.image (fun B => B.image e)) := by
      intro Pt hPt
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro B' hB'
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        exact (hPt.1.1 B hB).image e
      · intro B1' h1 B2' h2 hne
        rcases Finset.mem_image.mp h1 with ⟨B1, hB1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨B2, hB2, rfl⟩
        change Disjoint (B1.image e) (B2.image e)
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, hx12⟩
        have hEq : x1 = x2 := e.injective hx12.symm
        subst hEq
        exact Finset.disjoint_left.mp (hPt.1.2.1 hB1 hB2 (fun h => hne (by rw [h]))) hx1 hx2
      · ext y
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
        have hx := mem_blockOf Pt hPt.1 (e.symm y)
        exact ⟨(blockOf Pt hPt.1 (e.symm y)).1.image e, ⟨_, (blockOf Pt hPt.1 (e.symm y)).2, rfl⟩,
          Finset.mem_image.mpr ⟨e.symm y, hx, by simp⟩⟩
      · intro B' hB'
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        refine Finset.mem_image.mpr ⟨B.image τ, hPt.2 B hB, ?_⟩
        rw [Finset.image_image, Finset.image_image]
        congr 1; funext x; simp [Equiv.permCongr_apply]
    refine Finset.sum_nbij (fun Pt =>
      ⟨Pt.1.image (fun B => B.image e), (mem_invPartFinset (e.permCongr τ) _).mpr
        (hmap_inv Pt.1 ((mem_invPartFinset τ Pt.1).mp Pt.2))⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro Pt1 _ Pt2 _ hEq
      have himg : Pt1.1.image (fun B => B.image e) = Pt2.1.image (fun B => B.image e) := congr_arg Subtype.val hEq
      refine Subtype.ext (Finset.ext fun B => ?_)
      have h := Finset.ext_iff.mp himg (B.image e)
      have hinj : Function.Injective (fun B : Finset α => B.image e) := fun B1 B2 h12 => by
        ext x
        have hm := Finset.ext_iff.mp h12 (e x)
        simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right] at hm
        exact hm
      simp only [Finset.mem_image, hinj.eq_iff, exists_eq_right] at h
      exact h
    · intro Pt' _
      have hPt' := (mem_invPartFinset (e.permCongr τ) Pt'.1).mp Pt'.2
      let Pt : Finset (Finset α) := Pt'.1.image (fun B => B.image e.symm)
      have hPt_inv : IsInvPartition τ Pt := by
        have h1 : ∀ B ∈ Pt'.1, B.image (e.permCongr τ) ∈ Pt'.1 := hPt'.2
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro B hB
          rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
          exact (hPt'.1.1 B' hB').image e.symm
        · intro B1 h1' B2 h2' hne
          rcases Finset.mem_image.mp h1' with ⟨B1', hB1', rfl⟩
          rcases Finset.mem_image.mp h2' with ⟨B2', hB2', rfl⟩
          change Disjoint (B1'.image e.symm) (B2'.image e.symm)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, hy12⟩
          have hEq : y1 = y2 := e.symm.injective hy12.symm
          subst hEq
          exact Finset.disjoint_left.mp (hPt'.1.2.1 hB1' hB2' (fun h => hne (by rw [h]))) hy1 hy2
        · ext x
          simp only [Pt, Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
          have hy := mem_blockOf Pt'.1 hPt'.1 (e x)
          exact ⟨(blockOf Pt'.1 hPt'.1 (e x)).1.image e.symm, ⟨_, (blockOf Pt'.1 hPt'.1 (e x)).2, rfl⟩,
            Finset.mem_image.mpr ⟨e x, hy, by simp⟩⟩
        · intro B hB
          rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
          refine Finset.mem_image.mpr ⟨B'.image (e.permCongr τ), h1 B' hB', ?_⟩
          rw [Finset.image_image, Finset.image_image]
          congr 1; funext y; simp [Equiv.permCongr_apply]
      refine ⟨⟨Pt, (mem_invPartFinset τ Pt).mpr hPt_inv⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _), ?_⟩
      refine Subtype.ext ?_
      ext B'
      simp only [Pt, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨B'', hB'', rfl⟩, rfl⟩
        have heq : (B''.image e.symm).image e = B'' := by
          rw [Finset.image_image]; simp
        rw [heq]; exact hB''
      · intro hB'
        refine ⟨B'.image e.symm, ⟨B', hB', rfl⟩, ?_⟩
        rw [Finset.image_image]; simp
    · intro Pt _
      exact (partCycleProd_map (isConjInv_wT b) e τ Pt.1 ((mem_invPartFinset τ Pt.1).mp Pt.2) _).symm
  rw [htrans]
  have hQtop : ∀ {β γ : Type} [Fintype β] [Fintype γ] (e' : β ≃ γ) (H : SimpleGraph β),
      H = ⊤ ↔ H.map e'.toEmbedding = ⊤ := by
    intro β γ _ _ e' H
    constructor
    · rintro rfl
      ext u v
      simp only [SimpleGraph.map_adj, SimpleGraph.top_adj, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩; exact fun h => hab (e'.injective h)
      · intro hne; exact ⟨e'.symm u, e'.symm v, fun h => hne (by rw [← e'.apply_symm_apply u, ← e'.apply_symm_apply v, h]), by simp, by simp⟩
    · intro htop
      ext a b
      have h := SimpleGraph.ext_iff.mp htop
      have hab := congr_fun (congr_fun h (e' a)) (e' b)
      simp only [SimpleGraph.map_adj, SimpleGraph.top_adj, Equiv.toEmbedding_apply,
        e'.injective.eq_iff, exists_eq_right_right, exists_eq_right] at hab
      simp only [SimpleGraph.top_adj]
      exact (eq_iff_iff.mp hab).trans e'.injective.ne_iff
  have hpart := sum_surj_eq_sum_invPart hpos (wT b) (isConjInv_wT b) (e.permCongr τ) (fun H => H = ⊤) hQtop
  have hcard1 : ∀ {β : Type} [Fintype β] (ρ : Equiv.Perm β),
      (fixedGraphCount (fun H : SimpleGraph β => H = ⊤) ρ : ℚ) = 1 := by
    intro β _ ρ
    unfold fixedGraphCount
    have hfilt : Finset.univ.filter (fun H : SimpleGraph β => H = ⊤ ∧ graphFixGen ρ H) = {⊤} := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun u v => by subst h; simp [SimpleGraph.top_adj]⟩⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hrhs_simp :
      ∑ Pt ∈ (invPartFinset (e.permCongr τ)).attach,
        (fixedGraphCount (fun H => H = ⊤) (partPerm (e.permCongr τ) Pt.1 ((mem_invPartFinset (e.permCongr τ) Pt.1).mp Pt.2)) : ℚ) *
          partCycleProd (wT b) (e.permCongr τ) Pt.1 ((mem_invPartFinset (e.permCongr τ) Pt.1).mp Pt.2) =
      ∑ Pt ∈ (invPartFinset (e.permCongr τ)).attach,
        partCycleProd (wT b) (e.permCongr τ) Pt.1 ((mem_invPartFinset (e.permCongr τ) Pt.1).mp Pt.2) := by
    refine Finset.sum_congr rfl fun Pt _ => ?_
    rw [hcard1, one_mul]
  have hlhs_simp :
      ∑ k ∈ Finset.Icc 1 m, (1 / (k.factorial : ℚ)) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
          ∑ ρ : Equiv.Perm (Fin k),
            (fixedGraphCount (fun H => H = ⊤) ρ : ℚ) * fiberProd (wT b) f (e.permCongr τ) ρ =
      ∑ k ∈ Finset.Icc 1 m, (1 / (k.factorial : ℚ)) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin k => Function.Surjective f),
          ∑ ρ : Equiv.Perm (Fin k), fiberProd (wT b) f (e.permCongr τ) ρ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hcard1, one_mul]
  rw [← hrhs_simp, ← hpart, hlhs_simp]
  exact sum_fiberProd_wT b m hpos (e.permCongr τ)

/-!
### Section 4b: Graph Structure for `n ≥ 3` (Leaves, Parents, Closed-Twin Classes)
-/

private def isLeaf {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n) : Prop :=
  (G.neighborSet w).ncard = 1

private noncomputable def leavesOf {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => G.Adj v w ∧ isLeaf G w)

private lemma leavesOf_card_eq_leafCount {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (leavesOf G v).card = leafCount G v := by
  classical
  unfold leavesOf leafCount isLeaf
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

private def isParent {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  (leavesOf G v).Nonempty

private noncomputable def parentSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (isParent G)

private def isClosedTwin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  insert u (G.neighborSet u) = insert v (G.neighborSet v)

private noncomputable def twinClass {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => isClosedTwin G w v)

private lemma twinClass_card_eq_twinCount {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (twinClass G v).card = twinCount G v := by
  classical
  unfold twinClass twinCount isClosedTwin
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

private noncomputable def bigTwinClasses {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.image (twinClass G)).filter (fun C => 2 ≤ C.card)

private lemma isLeaf_unique_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) {w v₁ v₂ : Fin n}
    (hw : isLeaf G w) (h1 : G.Adj v₁ w) (h2 : G.Adj v₂ w) : v₁ = v₂ := by
  have h1' : v₁ ∈ G.neighborSet w := h1.symm
  have h2' : v₂ ∈ G.neighborSet w := h2.symm
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (le_of_eq hw) h1' h2'

private lemma isLeaf_neighborSet_eq {n : ℕ} (G : SimpleGraph (Fin n)) {w v : Fin n}
    (hw : isLeaf G w) (h : G.Adj v w) : G.neighborSet w = {v} := by
  ext u
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hu => isLeaf_unique_neighbor G hw hu.symm h, fun hu => hu ▸ h.symm⟩

private lemma isClosedTwin_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hne : u ≠ v) (htw : isClosedTwin G u v) : G.Adj u v := by
  have hv : v ∈ insert v (G.neighborSet v) := Set.mem_insert v _
  rw [← htw] at hv
  rcases Set.mem_insert_iff.mp hv with h | h
  · exact absurd h.symm hne
  · exact h

private lemma not_leaf_and_parent {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) {v : Fin n} (hv : isLeaf G v) : ¬ isParent G v := by
  classical
  intro hp
  rcases hp with ⟨w, hw⟩
  simp only [leavesOf, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hNv : G.neighborSet v = {w} := isLeaf_neighborSet_eq G hv hw.1.symm
  have hNw : G.neighborSet w = {v} := isLeaf_neighborSet_eq G hw.2 hw.1
  have hwalk : ∀ {a u : Fin n} (p : G.Walk a u), (a = v ∨ a = w) → (u = v ∨ u = w) := by
    intro a u p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      rcases ha with rfl | rfl
      · right
        have : b ∈ G.neighborSet a := hab
        rw [hNv] at this
        exact Set.mem_singleton_iff.mp this
      · left
        have : b ∈ G.neighborSet a := hab
        rw [hNw] at this
        exact Set.mem_singleton_iff.mp this
  have hall : (Finset.univ : Finset (Fin n)) ⊆ {v, w} := by
    intro u _
    rcases hconn v u with ⟨p⟩
    rcases hwalk p (Or.inl rfl) with rfl | rfl <;> simp
  have hle : n ≤ 2 := by
    calc n = (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ ({v, w} : Finset (Fin n)).card := Finset.card_le_card hall
      _ ≤ 2 := Finset.card_le_two
  omega

private lemma leaf_twin_eq {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) {x y : Fin n} (hx : isLeaf G x) (htw : isClosedTwin G x y) : y = x := by
  classical
  by_contra hne
  have hadj : G.Adj x y := isClosedTwin_adj G (Ne.symm hne) htw
  have hNx : G.neighborSet x = {y} := isLeaf_neighborSet_eq G hx hadj.symm
  have hNy : G.neighborSet y = {x} := by
    ext u
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hu
      have h1 : u ∈ insert y (G.neighborSet y) := Set.mem_insert_of_mem y hu
      rw [← htw, hNx] at h1
      rcases Set.mem_insert_iff.mp h1 with rfl | h2
      · rfl
      · exact absurd (Set.mem_singleton_iff.mp h2) (G.ne_of_adj hu).symm
    · rintro rfl; exact hadj.symm
  have hy_leaf : isLeaf G y := by unfold isLeaf; rw [hNy, Set.ncard_singleton]
  have hx_parent : isParent G x :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hy_leaf⟩⟩
  exact not_leaf_and_parent hn G hconn hx hx_parent

private lemma parent_twin_eq {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) {v u : Fin n} (hv : isParent G v) (htw : isClosedTwin G v u) : u = v := by
  classical
  by_contra hne
  rcases hv with ⟨w, hw⟩
  simp only [leavesOf, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hwu : w ≠ u := by
    rintro rfl
    exact hne (leaf_twin_eq hn G hconn hw.2 htw.symm).symm
  have hw_mem : w ∈ insert u (G.neighborSet u) := by
    rw [← htw]; exact Set.mem_insert_of_mem v hw.1
  rcases Set.mem_insert_iff.mp hw_mem with h | hadj_uw
  · exact hwu h
  · exact hne (isLeaf_unique_neighbor G hw.2 hadj_uw hw.1)

private lemma twinClass_mem_self {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ twinClass G v := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

private lemma twinClass_eq_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (h : u ∈ twinClass G v) : twinClass G u = twinClass G v := by
  classical
  have huv : isClosedTwin G u v := (Finset.mem_filter.mp h).2
  refine Finset.ext fun w => ?_
  unfold twinClass
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 => h1.trans huv, fun h1 => h1.trans huv.symm⟩

private lemma bigTwinClasses_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) :
    (bigTwinClasses G : Set (Finset (Fin n))).PairwiseDisjoint id := by
  classical
  intro C1 h1 C2 h2 hne
  rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨v1, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨v2, _, rfl⟩
  change Disjoint (twinClass G v1) (twinClass G v2)
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact hne ((twinClass_eq_of_mem G hx1).symm.trans (twinClass_eq_of_mem G hx2))

private lemma bigTwinClass_disjoint_leaf_parent {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) {C : Finset (Fin n)} (hC : C ∈ bigTwinClasses G) {x : Fin n} (hx : x ∈ C) :
    ¬ isLeaf G x ∧ ¬ isParent G x := by
  classical
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, _, rfl⟩
  have hcard : 2 ≤ (twinClass G v).card := (Finset.mem_filter.mp hC).2
  have hCx : twinClass G x = twinClass G v := twinClass_eq_of_mem G hx
  rw [← hCx] at hcard
  have hex : ∃ y ∈ twinClass G x, y ≠ x := by
    by_contra h
    push Not at h
    have hsub : twinClass G x ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (h y hy)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  rcases hex with ⟨y, hy, hyx⟩
  have htw : isClosedTwin G x y := ((Finset.mem_filter.mp hy).2).symm
  exact ⟨fun hleaf => hyx (leaf_twin_eq hn G hconn hleaf htw),
    fun hpar => hyx (parent_twin_eq hn G hconn hpar htw)⟩

private lemma maxLeaves_le_iff {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) :
    maxLeaves G ≤ a ↔ ∀ v ∈ parentSet G, (leavesOf G v).card ≤ a := by
  classical
  unfold maxLeaves
  rw [Finset.sup_le_iff]
  constructor
  · intro h v _
    rw [leavesOf_card_eq_leafCount]
    exact h v (Finset.mem_univ v)
  · intro h v _
    rw [← leavesOf_card_eq_leafCount]
    by_cases hp : isParent G v
    · exact h v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · have he : leavesOf G v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      rw [he, Finset.card_empty]; omega

private lemma maxTwin_le_iff {n : ℕ} (G : SimpleGraph (Fin n)) (b : ℕ) :
    maxTwin G ≤ b ↔ ∀ C ∈ bigTwinClasses G, C.card ≤ b + 1 := by
  classical
  unfold maxTwin
  rw [Finset.sup_le_iff]
  constructor
  · intro h C hC
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, _, rfl⟩
    have hv := h v (Finset.mem_univ v)
    rw [← twinClass_card_eq_twinCount] at hv
    omega
  · intro h v _
    rw [← twinClass_card_eq_twinCount]
    by_cases h2 : 2 ≤ (twinClass G v).card
    · have hmem : twinClass G v ∈ bigTwinClasses G :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), h2⟩
      have hle := h (twinClass G v) hmem
      omega
    · omega

private lemma graphFix_neighborSet {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : graphFix σ G) (v : Fin n) :
    G.neighborSet (σ v) = σ '' G.neighborSet v := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro hy
    refine ⟨σ.symm y, ?_, by simp⟩
    have := (hσ v (σ.symm y)).mp (by simpa using hy)
    exact this
  · rintro ⟨x, hx, rfl⟩
    exact (hσ v x).mpr hx

private lemma graphFix_isLeaf {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : graphFix σ G) (w : Fin n) :
    isLeaf G (σ w) ↔ isLeaf G w := by
  unfold isLeaf
  rw [graphFix_neighborSet hσ w, Set.ncard_image_of_injective _ σ.injective]

private lemma graphFix_leavesOf {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : graphFix σ G) (v : Fin n) :
    (leavesOf G v).image σ = leavesOf G (σ v) := by
  classical
  ext y
  simp only [leavesOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hvw, hw⟩, rfl⟩
    exact ⟨(hσ v w).mpr hvw, (graphFix_isLeaf hσ w).mpr hw⟩
  · rintro ⟨hvy, hy⟩
    refine ⟨σ.symm y, ⟨(hσ v (σ.symm y)).mp (by simpa using hvy),
      (graphFix_isLeaf hσ (σ.symm y)).mp (by simpa using hy)⟩, by simp⟩

private lemma graphFix_parentSet {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : graphFix σ G) (v : Fin n) :
    σ v ∈ parentSet G ↔ v ∈ parentSet G := by
  classical
  simp only [parentSet, Finset.mem_filter, Finset.mem_univ, true_and, isParent, ← graphFix_leavesOf hσ]
  exact Finset.image_nonempty

private lemma graphFix_isClosedTwin {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : graphFix σ G) (u v : Fin n) :
    isClosedTwin G (σ u) (σ v) ↔ isClosedTwin G u v := by
  unfold isClosedTwin
  rw [graphFix_neighborSet hσ u, graphFix_neighborSet hσ v, ← Set.image_insert_eq, ← Set.image_insert_eq]
  exact Set.image_eq_image σ.injective

private lemma graphFix_twinClass {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : graphFix σ G) (v : Fin n) :
    (twinClass G v).image σ = twinClass G (σ v) := by
  classical
  ext y
  simp only [twinClass, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (graphFix_isClosedTwin hσ w v).mpr hw
  · intro hy
    refine ⟨σ.symm y, (graphFix_isClosedTwin hσ (σ.symm y) v).mp (by simpa using hy), by simp⟩

private lemma graphFix_bigTwinClasses {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : graphFix σ G) {C : Finset (Fin n)} (hC : C ∈ bigTwinClasses G) :
    C.image σ ∈ bigTwinClasses G := by
  classical
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, _, rfl⟩
  rw [graphFix_twinClass hσ v]
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  rw [← graphFix_twinClass hσ v, Finset.card_image_of_injective _ σ.injective]
  exact (Finset.mem_filter.mp hC).2

/-!
### Section 4c: Decoration Expansion of `wComb` and Graph Reconstruction `mkGraph`
-/

private lemma wL_one (a : ℕ) (τ : Equiv.Perm (Fin 1)) : wL a 1 τ = 1 := by
  classical
  unfold wL wLRoot
  rw [Fin.sum_univ_one]
  have hfix : τ 0 = 0 := Subsingleton.elim _ _
  rw [if_pos hfix]
  have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext x; simp [Subsingleton.elim x 0]
  rw [her]
  have hsum : ∀ (p : Finset (Fin 1) → Prop) [DecidablePred p],
      (p ∅) → ∑ R ∈ (∅ : Finset (Fin 1)).powerset.filter p, signOn τ (∅ \ R) = 1 := by
    intro p _ hp0
    have hfilt : (∅ : Finset (Fin 1)).powerset.filter p = {∅} := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp0⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.empty_sdiff, signOn_empty]
  convert hsum (fun R => (∀ x ∈ R, τ x ∈ R) ∧ R.card ≤ a)
    ⟨fun x hx => absurd hx (Finset.notMem_empty _), by simp⟩

private lemma wT_one (b : ℕ) (τ : Equiv.Perm (Fin 1)) : wT b 1 τ = 1 := by
  rw [wT_eq b 1 le_rfl τ]
  have hle : (1 : ℕ) ≤ b + 1 := by omega
  have hemp : Finset.Icc 2 1 = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [if_pos hle, hemp, Finset.sum_empty, sub_zero]

private lemma wComb_one (a b : ℕ) (τ : Equiv.Perm (Fin 1)) : wComb a b 1 τ = 1 := by
  unfold wComb
  rw [wL_one, wT_one]
  norm_num

private lemma evalW_wT_card_one {α : Type*} [Fintype α] (hcard : Fintype.card α = 1)
    (b : ℕ) (τ : Equiv.Perm α) : evalW (wT b) τ = 1 := by
  rw [evalW_eq_of_equiv (isConjInv_wT b) τ (Fintype.equivFinOfCardEq hcard)]
  exact wT_one b _

private lemma evalW_wComb_card_one {α : Type*} [Fintype α] (hcard : Fintype.card α = 1)
    (a b : ℕ) (τ : Equiv.Perm α) : evalW (wComb a b) τ = 1 := by
  rw [evalW_eq_of_equiv (isConjInv_wComb a b) τ (Fintype.equivFinOfCardEq hcard)]
  exact wComb_one a b _

private lemma evalW_wComb_ge_two {α : Type*} [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    (a b : ℕ) (τ : Equiv.Perm α) :
    evalW (wComb a b) τ = evalW (wL a) τ + evalW (wT b) τ := by
  unfold evalW wComb
  have hne : Fintype.card α ≠ 1 := by omega
  rw [if_neg hne, sub_zero]

private def IsValidDec {n : ℕ} (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) (M : Finset (Finset (Fin n))) (Roots : Finset (Fin n)) : Prop :=
  M ⊆ Pt ∧ (∀ B ∈ M, 2 ≤ B.card) ∧ (∀ B ∈ M, B.image σ ∈ M) ∧
  Roots ⊆ M.biUnion id ∧ (∀ B ∈ M, (B ∩ Roots).card = 1) ∧ (∀ x ∈ Roots, σ x ∈ Roots)

private noncomputable def validDecFinset {n : ℕ} (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n)) × Finset (Fin n)) := by
  classical
  exact (Pt.powerset ×ˢ Finset.univ.powerset).filter (fun p => IsValidDec σ Pt p.1 p.2)

private lemma mem_validDecFinset {n : ℕ} (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) (p : Finset (Finset (Fin n)) × Finset (Fin n)) :
    p ∈ validDecFinset σ Pt ↔ IsValidDec σ Pt p.1 p.2 := by
  classical
  simp only [validDecFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    Finset.subset_univ, and_true]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private noncomputable def rootOfBlock {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) {B : Finset (Fin n)} (hB : B ∈ M) : Fin n :=
  (Finset.card_eq_one.mp (hDec.2.2.2.2.1 B hB)).choose

private lemma inter_roots_eq_singleton {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) {B : Finset (Fin n)} (hB : B ∈ M) :
    B ∩ Roots = {rootOfBlock hDec hB} :=
  (Finset.card_eq_one.mp (hDec.2.2.2.2.1 B hB)).choose_spec

private lemma rootOfBlock_mem_block {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) {B : Finset (Fin n)} (hB : B ∈ M) :
    rootOfBlock hDec hB ∈ B := by
  have h : rootOfBlock hDec hB ∈ B ∩ Roots := by
    rw [inter_roots_eq_singleton hDec hB]; exact Finset.mem_singleton_self _
  exact (Finset.mem_inter.mp h).1

private lemma rootOfBlock_mem_roots {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) {B : Finset (Fin n)} (hB : B ∈ M) :
    rootOfBlock hDec hB ∈ Roots := by
  have h : rootOfBlock hDec hB ∈ B ∩ Roots := by
    rw [inter_roots_eq_singleton hDec hB]; exact Finset.mem_singleton_self _
  exact (Finset.mem_inter.mp h).2

private lemma rootOfBlock_eq_of_mem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) {B : Finset (Fin n)} (hB : B ∈ M)
    {x : Fin n} (hxB : x ∈ B) (hxR : x ∈ Roots) :
    x = rootOfBlock hDec hB := by
  have h : x ∈ B ∩ Roots := Finset.mem_inter.mpr ⟨hxB, hxR⟩
  rw [inter_roots_eq_singleton hDec hB] at h
  exact Finset.mem_singleton.mp h

private lemma rootOfBlock_image_pow {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) {B : Finset (Fin n)} (hB : B ∈ M) (t : ℕ)
    (hBt : B.image (σ ^ t) ∈ M) :
    (σ ^ t) (rootOfBlock hDec hB) = rootOfBlock hDec hBt := by
  refine rootOfBlock_eq_of_mem hDec hBt (Finset.mem_image_of_mem _ (rootOfBlock_mem_block hDec hB)) ?_
  have hRpow : ∀ (m : ℕ) (x : Fin n), x ∈ Roots → (σ ^ m) x ∈ Roots := by
    intro m x hx
    induction m with
    | zero => exact hx
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hDec.2.2.2.2.2 _ ih
  exact hRpow t _ (rootOfBlock_mem_roots hDec hB)

private noncomputable def coreOf {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt : Finset (Finset (Fin n))} (hPt : IsPartition Pt)
    {M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) (B : Pt) : Fin n := by
  classical
  exact if hB : B.1 ∈ M then rootOfBlock hDec hB else (hPt.1 B.1 B.2).choose

private lemma coreOf_mem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt : Finset (Finset (Fin n))} (hPt : IsPartition Pt)
    {M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) (B : Pt) : coreOf hPt hDec B ∈ B.1 := by
  classical
  unfold coreOf
  by_cases hB : B.1 ∈ M
  · rw [dif_pos hB]; exact rootOfBlock_mem_block hDec hB
  · rw [dif_neg hB]; exact (hPt.1 B.1 B.2).choose_spec

private lemma coreOf_not_nonRoot {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt : Finset (Finset (Fin n))} (hPt : IsPartition Pt)
    {M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)}
    (hDec : IsValidDec σ Pt M Roots) (B : Pt) :
    coreOf hPt hDec B ∉ M.biUnion id \ Roots := by
  classical
  intro hmem
  rcases Finset.mem_sdiff.mp hmem with ⟨hU, hnotR⟩
  rcases Finset.mem_biUnion.mp hU with ⟨B', hB'M, hcoreB'⟩
  have hBB' : B.1 = B' := by
    have h1 := blockOf_eq_of_mem Pt hPt (B := B) (coreOf_mem hPt hDec B)
    have h2 := blockOf_eq_of_mem Pt hPt (B := ⟨B', hDec.1 hB'M⟩) hcoreB'
    exact congr_arg Subtype.val (h1.symm.trans h2)
  have hBM : B.1 ∈ M := hBB' ▸ hB'M
  have hR : coreOf hPt hDec B ∈ Roots := by
    unfold coreOf; rw [dif_pos hBM]; exact rootOfBlock_mem_roots hDec hBM
  exact hnotR hR

private noncomputable def decFactor {n : ℕ} (a b : ℕ) (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) (hPt : IsInvPartition σ Pt)
    (M : Finset (Finset (Fin n))) (Roots : Finset (Fin n))
    (hDec : IsValidDec σ Pt M Roots) (B : Pt) : ℚ := by
  classical
  exact if hB : B.1 ∈ M then
    wLRoot a (blockPerm σ Pt hPt B) ⟨rootOfBlock hDec hB, rootOfBlock_mem_block hDec hB⟩
  else
    evalW (wT b) (blockPerm σ Pt hPt B)

private lemma decFactor_sameCycle {n : ℕ} (a b : ℕ) (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) (hPt : IsInvPartition σ Pt)
    (M : Finset (Finset (Fin n))) (Roots : Finset (Fin n))
    (hDec : IsValidDec σ Pt M Roots) {B1 B2 : Pt} (hsc : (partPerm σ Pt hPt).SameCycle B1 B2) :
    decFactor a b σ Pt hPt M Roots hDec B2 = decFactor a b σ Pt hPt M Roots hDec B1 := by
  classical
  obtain ⟨t, ht⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := partPerm σ Pt hPt) hsc
  subst ht
  have hMpow : ∀ (m : ℕ) (B : Finset (Fin n)), B ∈ M → B.image (σ ^ m) ∈ M := by
    intro m B hB
    induction m with
    | zero => simpa using hB
    | succ m ih =>
      have : B.image (σ ^ (m + 1)) = (B.image (σ ^ m)).image σ := by
        rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
      rw [this]; exact hDec.2.2.1 _ ih
  have hMiff : ((partPerm σ Pt hPt ^ t) B1).1 ∈ M ↔ B1.1 ∈ M := by
    rw [partPerm_pow_val]
    constructor
    · intro h
      have hback : (B1.1.image (σ ^ t)).image (σ ^ (orderOf σ * t - t)) ∈ M :=
        hMpow (orderOf σ * t - t) _ h
      have heq : (B1.1.image (σ ^ t)).image (σ ^ (orderOf σ * t - t)) = B1.1 := by
        rw [Finset.image_image]
        have hord : 1 ≤ orderOf σ := orderOf_pos σ
        have hadd : orderOf σ * t - t + t = orderOf σ * t := by
          have : t ≤ orderOf σ * t := Nat.le_mul_of_pos_left t hord
          omega
        have h1 : (σ ^ (orderOf σ * t - t)) ∘ (σ ^ t) = id := by
          funext x
          change (σ ^ (orderOf σ * t - t)) ((σ ^ t) x) = x
          rw [← Equiv.Perm.mul_apply, ← pow_add, hadd, pow_mul, pow_orderOf_eq_one, one_pow]
          rfl
        rw [h1, Finset.image_id]
      exact heq ▸ hback
    · exact hMpow t B1.1
  unfold decFactor
  by_cases hB1 : B1.1 ∈ M
  · have hB2 : ((partPerm σ Pt hPt ^ t) B1).1 ∈ M := hMiff.mpr hB1
    rw [dif_pos hB2, dif_pos hB1]
    have hcl : partCycleLen σ Pt hPt ((partPerm σ Pt hPt ^ t) B1) = partCycleLen σ Pt hPt B1 := by
      unfold partCycleLen
      have hiter : ∀ m : ℕ, ((partPerm σ Pt hPt)^[m]) ((partPerm σ Pt hPt ^ t) B1) =
          (partPerm σ Pt hPt ^ t) (((partPerm σ Pt hPt)^[m]) B1) := by
        intro m
        rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
          ← pow_add, ← pow_add, add_comm]
      have hiff : ∀ m : ℕ, Function.IsPeriodicPt (⇑(partPerm σ Pt hPt)) m ((partPerm σ Pt hPt ^ t) B1) ↔
          Function.IsPeriodicPt (⇑(partPerm σ Pt hPt)) m B1 := fun m => by
        simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter, (partPerm σ Pt hPt ^ t).injective.eq_iff]
      exact le_antisymm
        (((hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le (partCycleLen_pos σ Pt hPt B1))
        (((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le (partCycleLen_pos σ Pt hPt _))
    have himg : ((partPerm σ Pt hPt ^ t) B1).1 = B1.1.image (σ ^ t) := partPerm_pow_val σ Pt hPt t B1
    let e : B1.1 ≃ ((partPerm σ Pt hPt ^ t) B1).1 :=
      Equiv.ofBijective (fun x => ⟨(σ ^ t) x.1, by rw [himg]; exact Finset.mem_image_of_mem _ x.2⟩) <| by
        have hcard : Fintype.card B1.1 = Fintype.card ((partPerm σ Pt hPt ^ t) B1).1 := by
          rw [Fintype.card_coe, Fintype.card_coe, himg, Finset.card_image_of_injective _ (σ ^ t).injective]
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨fun x1 x2 h => Subtype.ext ((σ ^ t).injective (congr_arg Subtype.val h)), hcard⟩
    have hconj : e.permCongr (blockPerm σ Pt hPt B1) = blockPerm σ Pt hPt ((partPerm σ Pt hPt ^ t) B1) := by
      refine Equiv.ext fun y => Subtype.ext ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, blockPerm, restrictPerm_apply, hcl]
      change (σ ^ t) ((σ ^ partCycleLen σ Pt hPt B1) x.1) = (σ ^ partCycleLen σ Pt hPt B1) ((σ ^ t) x.1)
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    have hroot : e ⟨rootOfBlock hDec hB1, rootOfBlock_mem_block hDec hB1⟩ =
        ⟨rootOfBlock hDec hB2, rootOfBlock_mem_block hDec hB2⟩ := by
      refine Subtype.ext ?_
      change (σ ^ t) (rootOfBlock hDec hB1) = rootOfBlock hDec hB2
      have hB2' : B1.1.image (σ ^ t) ∈ M := himg ▸ hB2
      have h1 := rootOfBlock_image_pow hDec hB1 t hB2'
      rw [h1]
      refine rootOfBlock_eq_of_mem hDec hB2 (himg.symm ▸ rootOfBlock_mem_block hDec hB2')
        (rootOfBlock_mem_roots hDec hB2')
    rw [← hconj, ← hroot, wLRoot_permCongr]
  · have hB2 : ((partPerm σ Pt hPt ^ t) B1).1 ∉ M := mt hMiff.mp hB1
    rw [dif_neg hB2, dif_neg hB1]
    exact evalW_blockPerm_sameCycle (isConjInv_wT b) σ Pt hPt hsc

private noncomputable def decWeight {n : ℕ} (a b : ℕ) (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) (hPt : IsInvPartition σ Pt)
    (M : Finset (Finset (Fin n))) (Roots : Finset (Fin n))
    (hDec : IsValidDec σ Pt M Roots) : ℚ :=
  let e := Fintype.equivFin Pt
  let ρ := e.permCongr (partPerm σ Pt hPt)
  ∏ i ∈ cycleReps ρ, decFactor a b σ Pt hPt M Roots hDec (e.symm i)

private lemma decWeight_eq_of_equiv {n : ℕ} (a b : ℕ) (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) (hPt : IsInvPartition σ Pt)
    (M : Finset (Finset (Fin n))) (Roots : Finset (Fin n))
    (hDec : IsValidDec σ Pt M Roots) {k : ℕ} (e : Pt ≃ Fin k) :
    decWeight a b σ Pt hPt M Roots hDec =
      ∏ i ∈ cycleReps (e.permCongr (partPerm σ Pt hPt)), decFactor a b σ Pt hPt M Roots hDec (e.symm i) := by
  unfold decWeight
  set e0 := Fintype.equivFin Pt
  set ρ0 := e0.permCongr (partPerm σ Pt hPt)
  set ρ := e.permCongr (partPerm σ Pt hPt)
  have hsc_e0 : ∀ B1 B2 : Pt, ρ0.SameCycle (e0 B1) (e0 B2) ↔ (partPerm σ Pt hPt).SameCycle B1 B2 := by
    have hzpow : ∀ (B1 : Pt) (z : ℤ), (ρ0 ^ z) (e0 B1) = e0 (((partPerm σ Pt hPt) ^ z) B1) := by
      intro B1 z
      cases z with
      | ofNat m => simp [ρ0, permCongr_pow, Equiv.permCongr_apply]
      | negSucc m =>
        have hinv : ρ0⁻¹ = e0.permCongr (partPerm σ Pt hPt)⁻¹ :=
          inv_eq_of_mul_eq_one_right (by refine Equiv.ext fun x => ?_; simp [ρ0, Equiv.permCongr_apply])
        simp [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, Equiv.permCongr_apply]
    intro B1 B2
    exact ⟨fun ⟨z, hz⟩ => ⟨z, e0.injective (by rw [← hzpow]; exact hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, by rw [hzpow, hz]⟩⟩
  have hsc_e : ∀ B1 B2 : Pt, ρ.SameCycle (e B1) (e B2) ↔ (partPerm σ Pt hPt).SameCycle B1 B2 := by
    have hzpow : ∀ (B1 : Pt) (z : ℤ), (ρ ^ z) (e B1) = e (((partPerm σ Pt hPt) ^ z) B1) := by
      intro B1 z
      cases z with
      | ofNat m => simp [ρ, permCongr_pow, Equiv.permCongr_apply]
      | negSucc m =>
        have hinv : ρ⁻¹ = e.permCongr (partPerm σ Pt hPt)⁻¹ :=
          inv_eq_of_mul_eq_one_right (by refine Equiv.ext fun x => ?_; simp [ρ, Equiv.permCongr_apply])
        simp [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, Equiv.permCongr_apply]
    intro B1 B2
    exact ⟨fun ⟨z, hz⟩ => ⟨z, e.injective (by rw [← hzpow]; exact hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, by rw [hzpow, hz]⟩⟩
  let φ : Fin (Fintype.card Pt) → Fin k := fun i =>
    (exists_unique_cycleRep ρ (e (e0.symm i))).choose
  refine Finset.prod_nbij φ ?_ ?_ ?_ ?_
  · intro i _; exact (exists_unique_cycleRep ρ (e (e0.symm i))).choose_spec.1.1
  · intro i1 h1 i2 h2 heq
    have h1' := (exists_unique_cycleRep ρ (e (e0.symm i1))).choose_spec.1.2
    have h2' := (exists_unique_cycleRep ρ (e (e0.symm i2))).choose_spec.1.2
    rw [show (exists_unique_cycleRep ρ (e (e0.symm i1))).choose = φ i1 from rfl, heq] at h1'
    have hsc_part : (partPerm σ Pt hPt).SameCycle (e0.symm i1) (e0.symm i2) :=
      (hsc_e _ _).mp (h1'.symm.trans h2')
    have hsc0 : ρ0.SameCycle i1 i2 := by
      have := (hsc_e0 (e0.symm i1) (e0.symm i2)).mpr hsc_part; simpa using this
    obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρ0 i2
    exact (huniq i1 ⟨Finset.mem_coe.mp h1, hsc0⟩).trans
      (huniq i2 ⟨Finset.mem_coe.mp h2, Equiv.Perm.SameCycle.refl ρ0 i2⟩).symm
  · intro j hj
    obtain ⟨i, ⟨hi_rep, hi_sc⟩, _⟩ := exists_unique_cycleRep ρ0 (e0 (e.symm j))
    refine ⟨i, Finset.mem_coe.mpr hi_rep, ?_⟩
    have hsc_part : (partPerm σ Pt hPt).SameCycle (e0.symm i) (e.symm j) :=
      (hsc_e0 (e0.symm i) (e.symm j)).mp (by simpa using hi_sc)
    have hsc_ρ : ρ.SameCycle (e (e0.symm i)) j := by
      have := (hsc_e (e0.symm i) (e.symm j)).mpr hsc_part; simpa using this
    obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρ (e (e0.symm i))
    have hφ := (exists_unique_cycleRep ρ (e (e0.symm i))).choose_spec.1
    exact (huniq (φ i) hφ).trans (huniq j ⟨Finset.mem_coe.mp hj, hsc_ρ.symm⟩).symm
  · intro i _
    have hφ_sc : ρ.SameCycle (φ i) (e (e0.symm i)) :=
      (exists_unique_cycleRep ρ (e (e0.symm i))).choose_spec.1.2
    have hsc_part : (partPerm σ Pt hPt).SameCycle (e.symm (φ i)) (e0.symm i) :=
      (hsc_e _ _).mp (by simpa using hφ_sc)
    exact decFactor_sameCycle a b σ Pt hPt M Roots hDec hsc_part

private lemma partCycleProd_wComb_eq_sum_dec {n : ℕ} (a b : ℕ) (σ : Equiv.Perm (Fin n))
    (Pt : Finset (Finset (Fin n))) (hPt : IsInvPartition σ Pt) :
    partCycleProd (wComb a b) σ Pt hPt =
      ∑ p ∈ (validDecFinset σ Pt).attach,
        decWeight a b σ Pt hPt p.1.1 p.1.2 ((mem_validDecFinset σ Pt p.1).mp p.2) := by
  classical
  set e := Fintype.equivFin Pt
  set ρ := e.permCongr (partPerm σ Pt hPt)
  let Opt : cycleReps ρ → Type := fun i =>
    Option {v : (e.symm i.1).1 // 2 ≤ (e.symm i.1).1.card ∧ blockPerm σ Pt hPt (e.symm i.1) v = v}
  let optWt : ∀ i : cycleReps ρ, Opt i → ℚ := fun i c =>
    match c with
    | none => evalW (wT b) (blockPerm σ Pt hPt (e.symm i.1))
    | some v => wLRoot a (blockPerm σ Pt hPt (e.symm i.1)) v.1
  have hfactor : ∀ i : cycleReps ρ,
      evalW (wComb a b) (blockPerm σ Pt hPt (e.symm i.1)) = ∑ c : Opt i, optWt i c := by
    intro i
    set B := e.symm i.1
    have hBne : B.1.Nonempty := hPt.1.1 B.1 B.2
    have hcard_pos : 1 ≤ B.1.card := Finset.card_pos.mpr hBne
    rw [Fintype.sum_option]
    dsimp only [optWt]
    by_cases h1 : B.1.card = 1
    · have hc1 : Fintype.card B.1 = 1 := by rw [Fintype.card_coe, h1]
      have hemp : IsEmpty {v : B.1 // 2 ≤ B.1.card ∧ blockPerm σ Pt hPt B v = v} :=
        ⟨fun v => by omega⟩
      rw [evalW_wComb_card_one hc1, evalW_wT_card_one hc1, Finset.sum_eq_zero (fun v _ => hemp.elim v), add_zero]
    · have hge2 : 2 ≤ B.1.card := by omega
      have hc2 : 2 ≤ Fintype.card B.1 := by rw [Fintype.card_coe]; exact hge2
      rw [evalW_wComb_ge_two hc2, evalW_wL, add_comm]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : B.1 => blockPerm σ Pt hPt B v = v)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v : B.1 => ¬ blockPerm σ Pt hPt B v = v),
          wLRoot a (blockPerm σ Pt hPt B) v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        unfold wLRoot; rw [if_neg (Finset.mem_filter.mp hv).2]
      rw [h0, add_zero]
      symm
      refine Finset.sum_nbij (fun v => v.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2.2⟩
      · intro v1 _ v2 _ h; exact Subtype.ext h
      · intro v hv
        exact ⟨⟨v, hge2, (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  have hprod_sum : partCycleProd (wComb a b) σ Pt hPt =
      ∑ c : (∀ i : cycleReps ρ, Opt i), ∏ i : cycleReps ρ, optWt i (c i) := by
    unfold partCycleProd
    rw [← Finset.prod_coe_sort (cycleReps ρ)]
    calc ∏ i : cycleReps ρ, evalW (wComb a b) (blockPerm σ Pt hPt (e.symm i.1))
        = ∏ i : cycleReps ρ, ∑ c : Opt i, optWt i c := Finset.prod_congr rfl fun i _ => hfactor i
      _ = ∑ c : (∀ i : cycleReps ρ, Opt i), ∏ i : cycleReps ρ, optWt i (c i) := Fintype.prod_sum optWt
  rw [hprod_sum]
  -- Bijection between c : (∀ i : cycleReps ρ, Opt i) and (validDecFinset σ Pt).attach
  have hpow_block : ∀ (i : cycleReps ρ) (t : ℕ),
      (e.symm ((ρ ^ t) i.1)).1 = (e.symm i.1).1.image (σ ^ t) := by
    intro i t
    have h1 : (ρ ^ t) i.1 = e ((partPerm σ Pt hPt ^ t) (e.symm i.1)) := by
      simp [ρ, permCongr_pow, Equiv.permCongr_apply]
    rw [h1, Equiv.symm_apply_apply, partPerm_pow_val]
  let mkM : (∀ i : cycleReps ρ, Opt i) → Finset (Finset (Fin n)) := fun c =>
    (Finset.univ.filter (fun i : cycleReps ρ => (c i).isSome)).biUnion fun i =>
      (Finset.range (cycleLen ρ i.1)).image (fun t => (e.symm i.1).1.image (⇑(σ ^ t)))
  let mkR : (∀ i : cycleReps ρ, Opt i) → Finset (Fin n) := fun c =>
    (Finset.univ.filter (fun i : cycleReps ρ => (c i).isSome)).biUnion fun i =>
      match c i with
      | none => ∅
      | some v => (Finset.range (cycleLen ρ i.1)).image (fun t => (σ ^ t) v.1.1)
  have hmk_valid : ∀ c, IsValidDec σ Pt (mkM c) (mkR c) := by
    intro c
    have hMsub : mkM c ⊆ Pt := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨i, _, hBi⟩
      rcases Finset.mem_image.mp hBi with ⟨t, _, rfl⟩
      rw [← hpow_block i t]; exact (e.symm ((ρ ^ t) i.1)).2
    have hMcard : ∀ B ∈ mkM c, 2 ≤ B.card := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨i, hi, hBi⟩
      rcases Finset.mem_image.mp hBi with ⟨t, _, rfl⟩
      rw [Finset.card_image_of_injective _ (σ ^ t).injective]
      have hsome := (Finset.mem_filter.mp hi).2
      cases hc : c i with
      | none => simp [hc] at hsome
      | some v => exact v.2.1
    have hMinv : ∀ B ∈ mkM c, B.image σ ∈ mkM c := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨i, hi, hBi⟩
      rcases Finset.mem_image.mp hBi with ⟨t, ht, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨(t + 1) % cycleLen ρ i.1,
        Finset.mem_range.mpr (Nat.mod_lt _ (cycleLen_pos ρ i.1)), ?_⟩⟩
      rw [← hpow_block i ((t + 1) % cycleLen ρ i.1), pow_mod_cycleLen_apply, pow_succ', Equiv.Perm.mul_apply,
        show ρ ((ρ ^ t) i.1) = (ρ ^ (t + 1)) i.1 by rw [pow_succ', Equiv.Perm.mul_apply],
        hpow_block i (t + 1), Finset.image_image]
      congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
    have hRsub : mkR c ⊆ (mkM c).biUnion id := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      cases hc : c i with
      | none => rw [hc] at hxi; exact absurd hxi (Finset.notMem_empty _)
      | some v =>
        rw [hc] at hxi
        rcases Finset.mem_image.mp hxi with ⟨t, ht, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨(e.symm i.1).1.image (σ ^ t),
          Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩,
          Finset.mem_image_of_mem _ v.1.2⟩
    have hRinv : ∀ x ∈ mkR c, σ x ∈ mkR c := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      cases hc : c i with
      | none => rw [hc] at hxi; exact absurd hxi (Finset.notMem_empty _)
      | some v =>
        rw [hc] at hxi
        rcases Finset.mem_image.mp hxi with ⟨t, ht, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
        rw [hc]
        have hd : cycleLen ρ i.1 = partCycleLen σ Pt hPt (e.symm i.1) := by
          have := partCycleLen_eq_of_equiv σ Pt hPt e (e.symm i.1)
          simpa [ρ] using this
        have hfix_v : (σ ^ cycleLen ρ i.1) v.1.1 = v.1.1 := by
          rw [hd]
          exact congr_arg Subtype.val v.2.2
        have hmod : ∀ m : ℕ, (σ ^ (m % cycleLen ρ i.1)) v.1.1 = (σ ^ m) v.1.1 := by
          intro m
          have hdiv := Nat.div_add_mod m (cycleLen ρ i.1)
          conv_rhs => rw [← hdiv, pow_add, pow_mul, Equiv.Perm.mul_apply]
          have hpow_fix : ∀ q : ℕ, ((σ ^ cycleLen ρ i.1) ^ q) v.1.1 = v.1.1 := by
            intro q
            induction q with
            | zero => rfl
            | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_v]
          have hcomm : (σ ^ (m % cycleLen ρ i.1)) (((σ ^ cycleLen ρ i.1) ^ (m / cycleLen ρ i.1)) v.1.1) =
              ((σ ^ cycleLen ρ i.1) ^ (m / cycleLen ρ i.1)) ((σ ^ (m % cycleLen ρ i.1)) v.1.1) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_mul, ← pow_add, ← pow_add, add_comm]
          rw [← hcomm, hpow_fix]
        refine Finset.mem_image.mpr ⟨(t + 1) % cycleLen ρ i.1,
          Finset.mem_range.mpr (Nat.mod_lt _ (cycleLen_pos ρ i.1)), ?_⟩
        rw [hmod, pow_succ', Equiv.Perm.mul_apply]
    have hRcard1 : ∀ B ∈ mkM c, (B ∩ mkR c).card = 1 := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨i, hi, hBi⟩
      rcases Finset.mem_image.mp hBi with ⟨t, ht, rfl⟩
      have hsome := (Finset.mem_filter.mp hi).2
      cases hc : c i with
      | none => simp [hc] at hsome
      | some v =>
        refine Finset.card_eq_one.mpr ⟨(σ ^ t) v.1.1, ?_⟩
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxB, hxR⟩
          rcases Finset.mem_biUnion.mp hxR with ⟨i', hi', hxi'⟩
          cases hc' : c i' with
          | none => rw [hc'] at hxi'; exact absurd hxi' (Finset.notMem_empty _)
          | some v' =>
            rw [hc'] at hxi'
            rcases Finset.mem_image.mp hxi' with ⟨t', ht', rfl⟩
            have hB1 : (e.symm ((ρ ^ t) i.1)).1 = (e.symm i.1).1.image (σ ^ t) := hpow_block i t
            have hB2 : (e.symm ((ρ ^ t') i'.1)).1 = (e.symm i'.1).1.image (σ ^ t') := hpow_block i' t'
            have hmem1 : (σ ^ t') v'.1.1 ∈ (e.symm ((ρ ^ t) i.1)).1 := hB1.symm ▸ hxB
            have hmem2 : (σ ^ t') v'.1.1 ∈ (e.symm ((ρ ^ t') i'.1)).1 :=
              hB2.symm ▸ Finset.mem_image_of_mem _ v'.1.2
            have heq_idx : (ρ ^ t) i.1 = (ρ ^ t') i'.1 := by
              have hb1 := blockOf_eq_of_mem Pt hPt.1 (B := e.symm ((ρ ^ t) i.1)) hmem1
              have hb2 := blockOf_eq_of_mem Pt hPt.1 (B := e.symm ((ρ ^ t') i'.1)) hmem2
              exact e.symm.injective (hb1.symm.trans hb2)
            have hcoord : cycleCoordEquiv ρ ⟨i, ⟨t, Finset.mem_range.mp ht⟩⟩ =
                cycleCoordEquiv ρ ⟨i', ⟨t', Finset.mem_range.mp ht'⟩⟩ := heq_idx
            have hp_eq := (cycleCoordEquiv ρ).injective hcoord
            have hi_eq : i = i' := congr_arg Sigma.fst hp_eq
            subst hi_eq
            have ht_eq : t = t' := by
              have := congr_arg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hp_eq).2)
              exact this
            subst ht_eq
            rw [hc] at hc'
            cases Option.some.inj hc'
            rfl
        · rintro rfl
          refine ⟨Finset.mem_image_of_mem _ v.1.2, Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩⟩
          rw [hc]; exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    exact ⟨hMsub, hMcard, hMinv, hRsub, hRcard1, hRinv⟩
  refine Finset.sum_nbij (fun c => ⟨(mkM c, mkR c), (mem_validDecFinset σ Pt _).mpr (hmk_valid c)⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_attach _ _
  · intro c1 _ c2 _ hEq
    have hM_eq : mkM c1 = mkM c2 := congr_arg (fun p => p.1.1) hEq
    have hR_eq : mkR c1 = mkR c2 := congr_arg (fun p => p.1.2) hEq
    funext i
    have hmem_iff : ∀ c, (e.symm i.1).1 ∈ mkM c ↔ (c i).isSome := by
      intro c
      constructor
      · intro hB
        rcases Finset.mem_biUnion.mp hB with ⟨i', hi', hBi'⟩
        rcases Finset.mem_image.mp hBi' with ⟨t', ht', hBeq⟩
        have hidx : (ρ ^ 0) i.1 = (ρ ^ t') i'.1 := by
          apply e.symm.injective; apply Subtype.ext
          rw [hpow_block i 0, hpow_block i' t']; simpa using hBeq.symm
        have hp_eq := (cycleCoordEquiv ρ).injective (show cycleCoordEquiv ρ ⟨i, ⟨0, cycleLen_pos ρ i.1⟩⟩ =
            cycleCoordEquiv ρ ⟨i', ⟨t', Finset.mem_range.mp ht'⟩⟩ from hidx)
        have hi_eq : i = i' := congr_arg Sigma.fst hp_eq
        subst hi_eq
        exact (Finset.mem_filter.mp hi').2
      · intro hsome
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩,
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρ i.1), by simp⟩⟩
    cases hc1 : c1 i with
    | none =>
      cases hc2 : c2 i with
      | none => rfl
      | some v2 =>
        have h2 : (e.symm i.1).1 ∈ mkM c2 := (hmem_iff c2).mpr (by simp [hc2])
        rw [← hM_eq, hmem_iff c1, hc1] at h2; simp at h2
    | some v1 =>
      cases hc2 : c2 i with
      | none =>
        have h1 : (e.symm i.1).1 ∈ mkM c1 := (hmem_iff c1).mpr (by simp [hc1])
        rw [hM_eq, hmem_iff c2, hc2] at h1; simp at h1
      | some v2 =>
        congr 1
        refine Subtype.ext (Subtype.ext ?_)
        have hv1_M : (e.symm i.1).1 ∈ mkM c1 := (hmem_iff c1).mpr (by simp [hc1])
        have hv1_R : v1.1.1 ∈ mkR c1 := by
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc1]⟩, ?_⟩
          rw [hc1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρ i.1), by simp⟩
        have hv2_R : v2.1.1 ∈ mkR c1 := by
          rw [hR_eq]
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc2]⟩, ?_⟩
          rw [hc2]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρ i.1), by simp⟩
        have h1 := rootOfBlock_eq_of_mem (hmk_valid c1) hv1_M v1.1.2 hv1_R
        have h2 := rootOfBlock_eq_of_mem (hmk_valid c1) hv1_M v2.1.2 hv2_R
        exact h1.trans h2.symm
  · intro p _
    rcases p with ⟨⟨M, Roots⟩, hp⟩
    have hDec : IsValidDec σ Pt M Roots := (mem_validDecFinset σ Pt (M, Roots)).mp hp
    let c : ∀ i : cycleReps ρ, Opt i := fun i =>
      if hB : (e.symm i.1).1 ∈ M then
        some ⟨⟨rootOfBlock hDec hB, rootOfBlock_mem_block hDec hB⟩, hDec.2.1 _ hB, by
          refine Subtype.ext ?_
          change (σ ^ partCycleLen σ Pt hPt (e.symm i.1)) (rootOfBlock hDec hB) = rootOfBlock hDec hB
          have hper : (partPerm σ Pt hPt ^ partCycleLen σ Pt hPt (e.symm i.1)) (e.symm i.1) = e.symm i.1 := by
            rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod _ _
          have himg : (e.symm i.1).1.image (σ ^ partCycleLen σ Pt hPt (e.symm i.1)) = (e.symm i.1).1 := by
            rw [← partPerm_pow_val σ Pt hPt, hper]
          have hBt : (e.symm i.1).1.image (σ ^ partCycleLen σ Pt hPt (e.symm i.1)) ∈ M := himg.symm ▸ hB
          have h1 := rootOfBlock_image_pow hDec hB (partCycleLen σ Pt hPt (e.symm i.1)) hBt
          rw [h1]
          have hmemB : rootOfBlock hDec hBt ∈ (e.symm i.1).1 :=
            (Finset.ext_iff.mp himg (rootOfBlock hDec hBt)).mp (rootOfBlock_mem_block hDec hBt)
          exact rootOfBlock_eq_of_mem hDec hB hmemB (rootOfBlock_mem_roots hDec hBt)⟩
      else none
    refine ⟨c, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext B
      constructor
      · intro hB
        rcases Finset.mem_biUnion.mp hB with ⟨i, hi, hBi⟩
        rcases Finset.mem_image.mp hBi with ⟨t, _, rfl⟩
        have hBiM : (e.symm i.1).1 ∈ M := by
          have hsome := (Finset.mem_filter.mp hi).2
          by_contra hnot; simp [c, hnot] at hsome
        have hMpow : ∀ (m : ℕ) (B' : Finset (Fin n)), B' ∈ M → B'.image (σ ^ m) ∈ M := by
          intro m B' hB'
          induction m with
          | zero => simpa using hB'
          | succ m ih =>
            have : B'.image (σ ^ (m + 1)) = (B'.image (σ ^ m)).image σ := by
              rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
            rw [this]; exact hDec.2.2.1 _ ih
        exact hMpow t _ hBiM
      · intro hBM
        have hBPt : B ∈ Pt := hDec.1 hBM
        let j : Fin (Fintype.card Pt) := e ⟨B, hBPt⟩
        set pCoord := (cycleCoordEquiv ρ).symm j
        have hj : (ρ ^ pCoord.2.1) pCoord.1.1 = j := (cycleCoordEquiv ρ).apply_symm_apply j
        have hB_eq : B = (e.symm pCoord.1.1).1.image (σ ^ pCoord.2.1) := by
          rw [← hpow_block pCoord.1 pCoord.2.1, hj]; simp [j]
        have hiM : (e.symm pCoord.1.1).1 ∈ M := by
          have hMpow : ∀ (m : ℕ) (B' : Finset (Fin n)), B' ∈ M → B'.image (σ ^ m) ∈ M := by
            intro m B' hB'
            induction m with
            | zero => simpa using hB'
            | succ m ih =>
              have : B'.image (σ ^ (m + 1)) = (B'.image (σ ^ m)).image σ := by
                rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
              rw [this]; exact hDec.2.2.1 _ ih
          have hback := hMpow (orderOf σ * pCoord.2.1 - pCoord.2.1) B hBM
          rw [hB_eq, Finset.image_image] at hback
          have hord : 1 ≤ orderOf σ := orderOf_pos σ
          have hadd : orderOf σ * pCoord.2.1 - pCoord.2.1 + pCoord.2.1 = orderOf σ * pCoord.2.1 := by
            have : pCoord.2.1 ≤ orderOf σ * pCoord.2.1 := Nat.le_mul_of_pos_left _ hord; omega
          have h1 : (σ ^ (orderOf σ * pCoord.2.1 - pCoord.2.1)) ∘ (σ ^ pCoord.2.1) = id := by
            funext x
            change (σ ^ (orderOf σ * pCoord.2.1 - pCoord.2.1)) ((σ ^ pCoord.2.1) x) = x
            rw [← Equiv.Perm.mul_apply, ← pow_add, hadd, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
          simpa [h1] using hback
        refine Finset.mem_biUnion.mpr ⟨pCoord.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, hiM]⟩,
          Finset.mem_image.mpr ⟨pCoord.2.1, Finset.mem_range.mpr pCoord.2.2, hB_eq.symm⟩⟩
    · ext x
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        have hBiM : (e.symm i.1).1 ∈ M := by
          have hsome := (Finset.mem_filter.mp hi).2
          by_contra hnot; simp [c, hnot] at hsome
        simp only [c, dif_pos hBiM] at hxi
        rcases Finset.mem_image.mp hxi with ⟨t, _, rfl⟩
        have hRpow : ∀ (m : ℕ) (z : Fin n), z ∈ Roots → (σ ^ m) z ∈ Roots := by
          intro m z hz
          induction m with
          | zero => exact hz
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hDec.2.2.2.2.2 _ ih
        exact hRpow t _ (rootOfBlock_mem_roots hDec hBiM)
      · intro hxR
        have hxU := hDec.2.2.2.1 hxR
        rcases Finset.mem_biUnion.mp hxU with ⟨B, hBM, hxB⟩
        have hBPt : B ∈ Pt := hDec.1 hBM
        let j : Fin (Fintype.card Pt) := e ⟨B, hBPt⟩
        set pCoord := (cycleCoordEquiv ρ).symm j
        have hj : (ρ ^ pCoord.2.1) pCoord.1.1 = j := (cycleCoordEquiv ρ).apply_symm_apply j
        have hB_eq : B = (e.symm pCoord.1.1).1.image (σ ^ pCoord.2.1) := by
          rw [← hpow_block pCoord.1 pCoord.2.1, hj]; simp [j]
        have hiM : (e.symm pCoord.1.1).1 ∈ M := by
          have hMpow : ∀ (m : ℕ) (B' : Finset (Fin n)), B' ∈ M → B'.image (σ ^ m) ∈ M := by
            intro m B' hB'
            induction m with
            | zero => simpa using hB'
            | succ m ih =>
              have : B'.image (σ ^ (m + 1)) = (B'.image (σ ^ m)).image σ := by
                rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
              rw [this]; exact hDec.2.2.1 _ ih
          have hback := hMpow (orderOf σ * pCoord.2.1 - pCoord.2.1) B hBM
          rw [hB_eq, Finset.image_image] at hback
          have hord : 1 ≤ orderOf σ := orderOf_pos σ
          have hadd : orderOf σ * pCoord.2.1 - pCoord.2.1 + pCoord.2.1 = orderOf σ * pCoord.2.1 := by
            have : pCoord.2.1 ≤ orderOf σ * pCoord.2.1 := Nat.le_mul_of_pos_left _ hord; omega
          have h1 : (σ ^ (orderOf σ * pCoord.2.1 - pCoord.2.1)) ∘ (σ ^ pCoord.2.1) = id := by
            funext x
            change (σ ^ (orderOf σ * pCoord.2.1 - pCoord.2.1)) ((σ ^ pCoord.2.1) x) = x
            rw [← Equiv.Perm.mul_apply, ← pow_add, hadd, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
          simpa [h1] using hback
        have hx_eq : x = (σ ^ pCoord.2.1) (rootOfBlock hDec hiM) := by
          have h1 := rootOfBlock_eq_of_mem hDec hBM hxB hxR
          have h2 := rootOfBlock_image_pow hDec hiM pCoord.2.1 (hB_eq ▸ hBM)
          rw [h1, h2]
          exact rootOfBlock_eq_of_mem hDec (hB_eq ▸ hBM) (hB_eq ▸ rootOfBlock_mem_block hDec hBM)
            (rootOfBlock_mem_roots hDec hBM)
        refine Finset.mem_biUnion.mpr ⟨pCoord.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, hiM]⟩, ?_⟩
        simp only [c, dif_pos hiM]
        exact Finset.mem_image.mpr ⟨pCoord.2.1, Finset.mem_range.mpr pCoord.2.2, hx_eq.symm⟩
  · intro c _
    unfold decWeight
    rw [← Finset.prod_coe_sort (cycleReps ρ)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmem_iff : (e.symm i.1).1 ∈ mkM c ↔ (c i).isSome := by
      constructor
      · intro hB
        rcases Finset.mem_biUnion.mp hB with ⟨i', hi', hBi'⟩
        rcases Finset.mem_image.mp hBi' with ⟨t', ht', hBeq⟩
        have hidx : (ρ ^ 0) i.1 = (ρ ^ t') i'.1 := by
          apply e.symm.injective; apply Subtype.ext
          rw [hpow_block i 0, hpow_block i' t']; simpa using hBeq.symm
        have hp_eq := (cycleCoordEquiv ρ).injective (show cycleCoordEquiv ρ ⟨i, ⟨0, cycleLen_pos ρ i.1⟩⟩ =
            cycleCoordEquiv ρ ⟨i', ⟨t', Finset.mem_range.mp ht'⟩⟩ from hidx)
        have hi_eq : i = i' := congr_arg Sigma.fst hp_eq
        subst hi_eq
        exact (Finset.mem_filter.mp hi').2
      · intro hsome
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩,
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρ i.1), by simp⟩⟩
    unfold decFactor
    cases hc : c i with
    | none =>
      have hnot : (e.symm i.1).1 ∉ mkM c := by rw [hmem_iff, hc]; simp
      rw [dif_neg hnot]
    | some v =>
      have hmem : (e.symm i.1).1 ∈ mkM c := hmem_iff.mpr (by simp [hc])
      rw [dif_pos hmem]
      dsimp only [optWt]
      congr 1
      refine Subtype.ext ?_
      have hvR : v.1.1 ∈ mkR c := by
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc]⟩, ?_⟩
        rw [hc]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρ i.1), by simp⟩
      exact rootOfBlock_eq_of_mem (hmk_valid c) hmem v.1.2 hvR

private noncomputable def mkGraph {n : ℕ} {Pt : Finset (Finset (Fin n))} (hPt : IsPartition Pt)
    (H : SimpleGraph Pt) (M : Finset (Finset (Fin n))) (Roots : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧
    if blockOf Pt hPt x = blockOf Pt hPt y then
      if (blockOf Pt hPt x).1 ∈ M then x ∈ Roots ∨ y ∈ Roots else True
    else
      x ∉ (M.biUnion id \ Roots) ∧ y ∉ (M.biUnion id \ Roots) ∧
        H.Adj (blockOf Pt hPt x) (blockOf Pt hPt y)
  symm := ⟨fun x y ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    by_cases hb : blockOf Pt hPt x = blockOf Pt hPt y
    · rw [if_pos hb] at h
      rw [if_pos hb.symm, ← hb]
      by_cases hM : (blockOf Pt hPt x).1 ∈ M
      · rw [if_pos hM] at h ⊢; exact h.symm
      · rw [if_neg hM] at h ⊢; exact h
    · rw [if_neg hb] at h
      rw [if_neg (Ne.symm hb)]
      exact ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma mkGraph_graphFix {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt : Finset (Finset (Fin n))} (hPt : IsInvPartition σ Pt)
    {H : SimpleGraph Pt} (hH : graphFixGen (partPerm σ Pt hPt) H)
    {M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)} (hDec : IsValidDec σ Pt M Roots) :
    graphFix σ (mkGraph hPt.1 H M Roots) := by
  have hMiff : ∀ B : Pt, (partPerm σ Pt hPt B).1 ∈ M ↔ B.1 ∈ M := by
    intro B
    rw [partPerm_apply_val]
    constructor
    · intro h
      have hMpow : ∀ (m : ℕ) (B' : Finset (Fin n)), B' ∈ M → B'.image (σ ^ m) ∈ M := by
        intro m B' hB'
        induction m with
        | zero => simpa using hB'
        | succ m ih =>
          have : B'.image (σ ^ (m + 1)) = (B'.image (σ ^ m)).image σ := by
            rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
          rw [this]; exact hDec.2.2.1 _ ih
      have hback := hMpow (orderOf σ - 1) (B.1.image σ) h
      rw [Finset.image_image] at hback
      have hord : 1 ≤ orderOf σ := orderOf_pos σ
      have h1 : (σ ^ (orderOf σ - 1)) ∘ σ = id := by
        funext x
        change (σ ^ (orderOf σ - 1)) (σ x) = x
        rw [← Equiv.Perm.mul_apply, ← pow_succ, show orderOf σ - 1 + 1 = orderOf σ by omega,
          pow_orderOf_eq_one]; rfl
      simpa [h1] using hback
    · exact hDec.2.2.1 B.1
  have hRiff : ∀ x, σ x ∈ Roots ↔ x ∈ Roots := fun x =>
    ⟨fun h => by have := mem_of_mem_inv σ Roots hDec.2.2.2.2.2 (σ x) h; simpa using this,
     fun h => hDec.2.2.2.2.2 x h⟩
  have hUiff : ∀ x, σ x ∈ M.biUnion id ↔ x ∈ M.biUnion id := by
    intro x
    have hU : ∀ z, z ∈ M.biUnion id ↔ (blockOf Pt hPt.1 z).1 ∈ M := fun z => by
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨B, hBM, hzB⟩
        have hb := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hDec.1 hBM⟩) hzB
        rw [hb]; exact hBM
      · intro hBM; exact ⟨(blockOf Pt hPt.1 z).1, hBM, mem_blockOf Pt hPt.1 z⟩
    rw [hU, hU, partPerm_blockOf σ Pt hPt, hMiff]
  intro x y
  simp only [mkGraph, σ.injective.ne_iff, partPerm_blockOf σ Pt hPt, (partPerm σ Pt hPt).injective.eq_iff,
    hMiff, hRiff, Finset.mem_sdiff, hUiff]
  rw [hH]

private lemma mkGraph_connected {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    {Pt : Finset (Finset (Fin n))} (hPt : IsPartition Pt)
    {H : SimpleGraph Pt} (hH : H.Connected)
    {M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)} (hDec : IsValidDec σ Pt M Roots) :
    (mkGraph hPt H M Roots).Connected := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun x y => ?_⟩
  have hto_core : ∀ z : Fin n, (mkGraph hPt H M Roots).Reachable z (coreOf hPt hDec (blockOf Pt hPt z)) := by
    intro z
    by_cases hz : z = coreOf hPt hDec (blockOf Pt hPt z)
    · exact hz ▸ SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ?_
      refine ⟨hz, ?_⟩
      have hb : blockOf Pt hPt (coreOf hPt hDec (blockOf Pt hPt z)) = blockOf Pt hPt z :=
        blockOf_eq_of_mem Pt hPt (coreOf_mem hPt hDec (blockOf Pt hPt z))
      rw [if_pos hb.symm]
      by_cases hM : (blockOf Pt hPt z).1 ∈ M
      · rw [if_pos hM]; right
        unfold coreOf; rw [dif_pos hM]; exact rootOfBlock_mem_roots hDec hM
      · rw [if_neg hM]; trivial
  have hcore_walk : ∀ (B1 B2 : Pt), H.Reachable B1 B2 →
      (mkGraph hPt H M Roots).Reachable (coreOf hPt hDec B1) (coreOf hPt hDec B2) := by
    intro B1 B2 hr
    rcases hr with ⟨p⟩
    induction p with
    | nil => rfl
    | @cons B1 B2 B3 h12 _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      refine SimpleGraph.Adj.reachable ?_
      have hneB : B1 ≠ B2 := H.ne_of_adj h12
      have hb1 : blockOf Pt hPt (coreOf hPt hDec B1) = B1 := blockOf_eq_of_mem Pt hPt (coreOf_mem hPt hDec B1)
      have hb2 : blockOf Pt hPt (coreOf hPt hDec B2) = B2 := blockOf_eq_of_mem Pt hPt (coreOf_mem hPt hDec B2)
      have hnec : coreOf hPt hDec B1 ≠ coreOf hPt hDec B2 := fun h => hneB (hb1.symm.trans ((congr_arg _ h).trans hb2))
      refine ⟨hnec, ?_⟩
      rw [hb1, hb2, if_neg hneB]
      exact ⟨coreOf_not_nonRoot hPt hDec B1, coreOf_not_nonRoot hPt hDec B2, h12⟩
  exact (hto_core x).trans ((hcore_walk _ _ (hH _ _)).trans (hto_core y).symm)

private def IsCompatibleDec {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (Pt M : Finset (Finset (Fin n))) (Roots : Finset (Fin n)) : Prop :=
  IsInvPartition σ Pt ∧ IsValidDec σ Pt M Roots ∧
  (∀ B ∈ M, ∀ v ∈ B ∩ Roots, v ∈ parentSet G ∧ B.erase v ⊆ leavesOf G v) ∧
  (∀ B ∈ Pt, B ∉ M → 2 ≤ B.card → ∃ C ∈ bigTwinClasses G, B ⊆ C)

private lemma exists_unique_H_of_compatible {n : ℕ} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) (hGconn : G.Connected) (hGfix : graphFix σ G)
    (Pt : Finset (Finset (Fin n))) (hPt : IsInvPartition σ Pt)
    (M : Finset (Finset (Fin n))) (Roots : Finset (Fin n)) (hDec : IsValidDec σ Pt M Roots) :
    (∃ H : SimpleGraph Pt, H.Connected ∧ graphFixGen (partPerm σ Pt hPt) H ∧ mkGraph hPt.1 H M Roots = G) ↔
      IsCompatibleDec G σ Pt M Roots := by
  classical
  constructor
  · rintro ⟨H, _, _, rfl⟩
    refine ⟨hPt, hDec, ?_, ?_⟩
    · intro B hBM v hv
      have hv_eq : v = rootOfBlock hDec hBM :=
        rootOfBlock_eq_of_mem hDec hBM (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
      have hvR : v ∈ Roots := (Finset.mem_inter.mp hv).2
      have hvB : v ∈ B := (Finset.mem_inter.mp hv).1
      have hBPt : B ∈ Pt := hDec.1 hBM
      have hsub : B.erase v ⊆ leavesOf (mkGraph hPt.1 H M Roots) v := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwB⟩
        have hw_notR : w ∉ Roots := fun h => hwv ((rootOfBlock_eq_of_mem hDec hBM hwB h).trans hv_eq.symm)
        have hbw : blockOf Pt hPt.1 w = ⟨B, hBPt⟩ := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hBPt⟩) hwB
        have hbv : blockOf Pt hPt.1 v = ⟨B, hBPt⟩ := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hBPt⟩) hvB
        have hadj : (mkGraph hPt.1 H M Roots).Adj v w := by
          refine ⟨hwv.symm, ?_⟩
          rw [hbv, hbw, if_pos rfl, if_pos hBM]; left; exact hvR
        have hNw : (mkGraph hPt.1 H M Roots).neighborSet w = {v} := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hwu, h⟩
            by_cases hbu : blockOf Pt hPt.1 w = blockOf Pt hPt.1 u
            · rw [if_pos hbu, hbw, if_pos hBM] at h
              rcases h with hwR | huR
              · exact absurd hwR hw_notR
              · have huB : u ∈ B := by
                  have := mem_blockOf Pt hPt.1 u; rw [← hbu, hbw] at this; exact this
                exact (rootOfBlock_eq_of_mem hDec hBM huB huR).trans hv_eq.symm
            · rw [if_neg hbu] at h
              have hw_nr : w ∈ M.biUnion id \ Roots :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hBM, hwB⟩, hw_notR⟩
              exact absurd hw_nr h.1
          · rintro rfl; exact hadj.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, by unfold isLeaf; rw [hNw, Set.ncard_singleton]⟩
      have hne : (B.erase v).Nonempty := by
        have hcard : 2 ≤ B.card := hDec.2.1 B hBM
        have : 1 ≤ (B.erase v).card := by rw [Finset.card_erase_of_mem hvB]; omega
        exact Finset.card_pos.mp this
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.mono hsub⟩, hsub⟩
    · intro B hBPt hBnotM hBcard
      obtain ⟨x0, hx0⟩ := hPt.1.1 B hBPt
      have hBsub : B ⊆ twinClass (mkGraph hPt.1 H M Roots) x0 := by
        intro x hxB
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hbx : blockOf Pt hPt.1 x = ⟨B, hBPt⟩ := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hBPt⟩) hxB
        have hbx0 : blockOf Pt hPt.1 x0 = ⟨B, hBPt⟩ := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hBPt⟩) hx0
        have hnotU : ∀ z ∈ B, z ∉ M.biUnion id \ Roots := fun z hzB hmem => by
          rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hmem).1 with ⟨B', hB'M, hzB'⟩
          have hb1 := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hBPt⟩) hzB
          have hb2 := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B', hDec.1 hB'M⟩) hzB'
          have hEq : B = B' := congr_arg Subtype.val (hb1.symm.trans hb2)
          exact hBnotM (hEq ▸ hB'M)
        ext z
        simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, mkGraph]
        by_cases hzB : z ∈ B
        · have hbz : blockOf Pt hPt.1 z = ⟨B, hBPt⟩ := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hBPt⟩) hzB
          constructor <;> intro _
          · by_cases hzx0 : z = x0
            · left; exact hzx0
            · right; refine ⟨Ne.symm hzx0, ?_⟩; rw [hbx0, hbz, if_pos rfl, if_neg hBnotM]; trivial
          · by_cases hzx : z = x
            · left; exact hzx
            · right; refine ⟨Ne.symm hzx, ?_⟩; rw [hbx, hbz, if_pos rfl, if_neg hBnotM]; trivial
        · have hbz : blockOf Pt hPt.1 z ≠ ⟨B, hBPt⟩ := fun h => hzB (by
            have hmem := mem_blockOf Pt hPt.1 z; rw [h] at hmem; exact hmem)
          have hzx : z ≠ x := fun h => hzB (h ▸ hxB)
          have hzx0 : z ≠ x0 := fun h => hzB (h ▸ hx0)
          simp only [hzx, hzx0, hzx.symm, hzx0.symm, ne_eq, not_false_eq_true, false_or, true_and,
            hbx, hbx0, if_neg (Ne.symm hbz), hnotU x hxB, hnotU x0 hx0]
      refine ⟨twinClass (mkGraph hPt.1 H M Roots) x0, ?_, hBsub⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hBcard.trans (Finset.card_le_card hBsub)⟩
  · intro hCompat
    let H : SimpleGraph Pt :=
      { Adj := fun B1 B2 => B1 ≠ B2 ∧ G.Adj (coreOf hPt.1 hDec B1) (coreOf hPt.1 hDec B2)
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    have hcore_twin : ∀ (B : Pt) (x : Fin n), x ∈ B.1 → x ∉ M.biUnion id \ Roots →
        isClosedTwin G x (coreOf hPt.1 hDec B) := by
      intro B x hxB hxNR
      by_cases hBM : B.1 ∈ M
      · have hxR : x ∈ Roots := by
          by_contra hnot
          exact hxNR (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨B.1, hBM, hxB⟩, hnot⟩)
        have hxeq : x = coreOf hPt.1 hDec B := by
          unfold coreOf; rw [dif_pos hBM]; exact rootOfBlock_eq_of_mem hDec hBM hxB hxR
        rw [hxeq]; rfl
      · by_cases hB2 : 2 ≤ B.1.card
        · obtain ⟨C, hC, hBC⟩ := hCompat.2.2.2 B.1 B.2 hBM hB2
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, _, rfl⟩
          have hxC : isClosedTwin G x v := (Finset.mem_filter.mp (hBC hxB)).2
          have hcC : isClosedTwin G (coreOf hPt.1 hDec B) v :=
            (Finset.mem_filter.mp (hBC (coreOf_mem hPt.1 hDec B))).2
          exact hxC.trans hcC.symm
        · have hB1 : B.1.card = 1 := by
            have := Finset.card_pos.mpr (hPt.1.1 B.1 B.2); omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hB1
          have h1 : x = u := Finset.mem_singleton.mp (hu ▸ hxB)
          have h2 : coreOf hPt.1 hDec B = u := Finset.mem_singleton.mp (hu ▸ coreOf_mem hPt.1 hDec B)
          rw [h1, h2]; rfl
    have hmk_eq : mkGraph hPt.1 H M Roots = G := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [mkGraph]
      · simp only [mkGraph, hxy, ne_eq, not_false_eq_true, true_and]
        set B1 := blockOf Pt hPt.1 x
        set B2 := blockOf Pt hPt.1 y
        by_cases hB : B1 = B2
        · rw [if_pos hB]
          have hyB1 : y ∈ B1.1 := hB ▸ mem_blockOf Pt hPt.1 y
          have hxB1 : x ∈ B1.1 := mem_blockOf Pt hPt.1 x
          by_cases hM : B1.1 ∈ M
          · rw [if_pos hM]
            set v := rootOfBlock hDec hM
            have hv_inter : v ∈ B1.1 ∩ Roots :=
              Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hM, rootOfBlock_mem_roots hDec hM⟩
            have hleaves := (hCompat.2.2.1 B1.1 hM v hv_inter).2
            constructor
            · rintro (hxR | hyR)
              · have hxv : x = v := rootOfBlock_eq_of_mem hDec hM hxB1 hxR
                have hy_er : y ∈ B1.1.erase v := Finset.mem_erase.mpr ⟨hxv ▸ Ne.symm hxy, hyB1⟩
                rw [hxv]; exact (Finset.mem_filter.mp (hleaves hy_er)).2.1
              · have hyv : y = v := rootOfBlock_eq_of_mem hDec hM hyB1 hyR
                have hx_er : x ∈ B1.1.erase v := Finset.mem_erase.mpr ⟨hyv ▸ hxy, hxB1⟩
                rw [hyv]; exact (Finset.mem_filter.mp (hleaves hx_er)).2.1.symm
            · intro hadj
              by_contra hnot
              push Not at hnot
              have hxv : x ≠ v := fun h => hnot.1 (h ▸ rootOfBlock_mem_roots hDec hM)
              have hyv : y ≠ v := fun h => hnot.2 (h ▸ rootOfBlock_mem_roots hDec hM)
              have hx_leaf := (Finset.mem_filter.mp (hleaves (Finset.mem_erase.mpr ⟨hxv, hxB1⟩))).2
              exact hyv (isLeaf_unique_neighbor G hx_leaf.2 hadj.symm hx_leaf.1)
          · rw [if_neg hM, true_iff]
            have hBcard : 2 ≤ B1.1.card := by
              have hsub : ({x, y} : Finset (Fin n)) ⊆ B1.1 := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hxB1
                · rw [Finset.mem_singleton.mp hz']; exact hyB1
              calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hxy).symm
                _ ≤ B1.1.card := Finset.card_le_card hsub
            obtain ⟨C, hC, hBC⟩ := hCompat.2.2.2 B1.1 B1.2 hM hBcard
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, _, rfl⟩
            have htw : isClosedTwin G x y :=
              ((Finset.mem_filter.mp (hBC hxB1)).2).trans ((Finset.mem_filter.mp (hBC hyB1)).2).symm
            exact isClosedTwin_adj G hxy htw
        · rw [if_neg hB]
          have hnr_leaf : ∀ (z : Fin n), z ∈ M.biUnion id \ Roots →
              isLeaf G z ∧ G.Adj (coreOf hPt.1 hDec (blockOf Pt hPt.1 z)) z := by
            intro z hzNR
            rcases Finset.mem_sdiff.mp hzNR with ⟨hzU, hznotR⟩
            rcases Finset.mem_biUnion.mp hzU with ⟨B, hBM, hzB⟩
            have hbz : blockOf Pt hPt.1 z = ⟨B, hDec.1 hBM⟩ := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hDec.1 hBM⟩) hzB
            set v := rootOfBlock hDec hBM
            have hv_inter : v ∈ B ∩ Roots :=
              Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hBM, rootOfBlock_mem_roots hDec hBM⟩
            have hzv : z ≠ v := fun h => hznotR (h ▸ rootOfBlock_mem_roots hDec hBM)
            have hmem_l := (hCompat.2.2.1 B hBM v hv_inter).2 (Finset.mem_erase.mpr ⟨hzv, hzB⟩)
            have hcore_eq : coreOf hPt.1 hDec (blockOf Pt hPt.1 z) = v := by
              rw [hbz]; unfold coreOf; rw [dif_pos hBM]
            rw [hcore_eq]
            exact ⟨(Finset.mem_filter.mp hmem_l).2.2, (Finset.mem_filter.mp hmem_l).2.1⟩
          constructor
          · rintro ⟨hxNR, hyNR, hHadj⟩
            have htw1 := hcore_twin B1 x (mem_blockOf Pt hPt.1 x) hxNR
            have htw2 := hcore_twin B2 y (mem_blockOf Pt hPt.1 y) hyNR
            have h1 : G.Adj (coreOf hPt.1 hDec B1) y := by
              have hmem : coreOf hPt.1 hDec B1 ∈ insert (coreOf hPt.1 hDec B2) (G.neighborSet (coreOf hPt.1 hDec B2)) :=
                Set.mem_insert_of_mem _ hHadj.2.symm
              rw [← htw2] at hmem
              rcases Set.mem_insert_iff.mp hmem with hEq | hadj
              · have hc1 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)
                exact absurd (hc1.symm.trans (congr_arg _ hEq)) hB
              · exact hadj.symm
            have hmem2 : y ∈ insert (coreOf hPt.1 hDec B1) (G.neighborSet (coreOf hPt.1 hDec B1)) :=
              Set.mem_insert_of_mem _ h1
            rw [← htw1] at hmem2
            rcases Set.mem_insert_iff.mp hmem2 with hEq | hadj
            · exact absurd hEq.symm hxy
            · exact hadj
          · intro hadj
            have hxNR : x ∉ M.biUnion id \ Roots := fun h => by
              obtain ⟨hleaf, hadj_c⟩ := hnr_leaf x h
              have hyc : y = coreOf hPt.1 hDec B1 := isLeaf_unique_neighbor G hleaf hadj.symm hadj_c
              have hc1 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)
              exact hB (hc1.symm.trans (congr_arg _ hyc.symm))
            have hyNR : y ∉ M.biUnion id \ Roots := fun h => by
              obtain ⟨hleaf, hadj_c⟩ := hnr_leaf y h
              have hxc : x = coreOf hPt.1 hDec B2 := isLeaf_unique_neighbor G hleaf hadj hadj_c
              have hc2 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B2)
              exact hB ((congr_arg _ hxc).trans hc2)
            refine ⟨hxNR, hyNR, hB, ?_⟩
            have htw1 := hcore_twin B1 x (mem_blockOf Pt hPt.1 x) hxNR
            have htw2 := hcore_twin B2 y (mem_blockOf Pt hPt.1 y) hyNR
            have h1 : G.Adj (coreOf hPt.1 hDec B1) y := by
              have hmem : y ∈ insert x (G.neighborSet x) := Set.mem_insert_of_mem x hadj
              rw [htw1] at hmem
              rcases Set.mem_insert_iff.mp hmem with hEq | h1'
              · have hc1 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)
                exact absurd (hc1.symm.trans (congr_arg _ hEq.symm)) hB
              · exact h1'
            have hmem2 : coreOf hPt.1 hDec B1 ∈ insert y (G.neighborSet y) := Set.mem_insert_of_mem y h1.symm
            rw [htw2] at hmem2
            rcases Set.mem_insert_iff.mp hmem2 with hEq | h2'
            · have hc1 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)
              have hc2 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B2)
              exact absurd (hc1.symm.trans ((congr_arg _ hEq).trans hc2)) hB
            · exact h2'.symm
    have hHconn : H.Connected := by
      have hne : Nonempty Pt := ⟨blockOf Pt hPt.1 ⟨0, by omega⟩⟩
      refine ⟨fun B1 B2 => ?_⟩
      rcases hGconn (coreOf hPt.1 hDec B1) (coreOf hPt.1 hDec B2) with ⟨p⟩
      have hproj : ∀ {u v : Fin n} (q : G.Walk u v), H.Reachable (blockOf Pt hPt.1 u) (blockOf Pt hPt.1 v) := by
        intro u v q
        induction q with
        | nil => rfl
        | @cons u w z huw _ ih =>
          by_cases hb : blockOf Pt hPt.1 u = blockOf Pt hPt.1 w
          · rw [hb]; exact ih
          · rw [← hmk_eq] at huw
            have hHuw : H.Adj (blockOf Pt hPt.1 u) (blockOf Pt hPt.1 w) := by
              have h := huw.2; rw [if_neg hb] at h; exact h.2.2
            exact hHuw.reachable.trans ih
      have hb1 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)
      have hb2 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B2)
      rw [← hb1, ← hb2]
      exact hproj p
    have hHfix : graphFixGen (partPerm σ Pt hPt) H := by
      intro B1 B2
      have hσ_nr : ∀ B : Pt, σ (coreOf hPt.1 hDec B) ∉ M.biUnion id \ Roots := by
        intro B hmem
        have hMiff : ∀ B' : Pt, (partPerm σ Pt hPt B').1 ∈ M ↔ B'.1 ∈ M := by
          intro B'
          rw [partPerm_apply_val]
          constructor
          · intro h
            have hMpow : ∀ (m : ℕ) (B'' : Finset (Fin n)), B'' ∈ M → B''.image (σ ^ m) ∈ M := by
              intro m B'' hB''
              induction m with
              | zero => simpa using hB''
              | succ m ih =>
                have : B''.image (σ ^ (m + 1)) = (B''.image (σ ^ m)).image σ := by
                  rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
                rw [this]; exact hDec.2.2.1 _ ih
            have hback := hMpow (orderOf σ - 1) (B'.1.image σ) h
            rw [Finset.image_image] at hback
            have hord : 1 ≤ orderOf σ := orderOf_pos σ
            have h1 : (σ ^ (orderOf σ - 1)) ∘ σ = id := by
              funext x
              change (σ ^ (orderOf σ - 1)) (σ x) = x
              rw [← Equiv.Perm.mul_apply, ← pow_succ, show orderOf σ - 1 + 1 = orderOf σ by omega,
                pow_orderOf_eq_one]; rfl
            simpa [h1] using hback
          · exact hDec.2.2.1 B'.1
        rcases Finset.mem_sdiff.mp hmem with ⟨hU, hnotR⟩
        rcases Finset.mem_biUnion.mp hU with ⟨B', hB'M, hmemB'⟩
        have hb1 : blockOf Pt hPt.1 (σ (coreOf hPt.1 hDec B)) = partPerm σ Pt hPt B := by
          rw [partPerm_blockOf, blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B)]
        have hb2 : blockOf Pt hPt.1 (σ (coreOf hPt.1 hDec B)) = ⟨B', hDec.1 hB'M⟩ :=
          blockOf_eq_of_mem Pt hPt.1 (B := ⟨B', hDec.1 hB'M⟩) hmemB'
        have hB'eq : (partPerm σ Pt hPt B).1 = B' := congr_arg Subtype.val (hb1.symm.trans hb2)
        have hBM : B.1 ∈ M := (hMiff B).mp (hB'eq.symm ▸ hB'M)
        have hcR : coreOf hPt.1 hDec B ∈ Roots := by
          unfold coreOf; rw [dif_pos hBM]; exact rootOfBlock_mem_roots hDec hBM
        exact hnotR (hDec.2.2.2.2.2 _ hcR)
      have htw1 : isClosedTwin G (σ (coreOf hPt.1 hDec B1)) (coreOf hPt.1 hDec (partPerm σ Pt hPt B1)) :=
        hcore_twin (partPerm σ Pt hPt B1) _ (by rw [partPerm_apply_val]; exact Finset.mem_image_of_mem _ (coreOf_mem hPt.1 hDec B1)) (hσ_nr B1)
      have htw2 : isClosedTwin G (σ (coreOf hPt.1 hDec B2)) (coreOf hPt.1 hDec (partPerm σ Pt hPt B2)) :=
        hcore_twin (partPerm σ Pt hPt B2) _ (by rw [partPerm_apply_val]; exact Finset.mem_image_of_mem _ (coreOf_mem hPt.1 hDec B2)) (hσ_nr B2)
      simp only [H, (partPerm σ Pt hPt).injective.ne_iff]
      by_cases hB : B1 = B2
      · subst hB; simp
      · simp only [hB, ne_eq, not_false_eq_true, true_and]
        rw [← hGfix (coreOf hPt.1 hDec B1) (coreOf hPt.1 hDec B2)]
        have hne12 : partPerm σ Pt hPt B1 ≠ partPerm σ Pt hPt B2 := fun h => hB ((partPerm σ Pt hPt).injective h)
        have hstep1 : G.Adj (coreOf hPt.1 hDec (partPerm σ Pt hPt B1)) (coreOf hPt.1 hDec (partPerm σ Pt hPt B2)) ↔
            G.Adj (σ (coreOf hPt.1 hDec B1)) (coreOf hPt.1 hDec (partPerm σ Pt hPt B2)) := by
          have hc2_ne1 : coreOf hPt.1 hDec (partPerm σ Pt hPt B2) ≠ coreOf hPt.1 hDec (partPerm σ Pt hPt B1) := by
            intro h
            have hb1 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec (partPerm σ Pt hPt B1))
            have hb2 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec (partPerm σ Pt hPt B2))
            exact hne12 (hb1.symm.trans ((congr_arg _ h.symm).trans hb2))
          have hc2_ne1' : coreOf hPt.1 hDec (partPerm σ Pt hPt B2) ≠ σ (coreOf hPt.1 hDec B1) := by
            intro h
            have hb1 : blockOf Pt hPt.1 (σ (coreOf hPt.1 hDec B1)) = partPerm σ Pt hPt B1 := by
              rw [partPerm_blockOf, blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)]
            have hb2 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec (partPerm σ Pt hPt B2))
            exact hne12 (hb1.symm.trans ((congr_arg _ h.symm).trans hb2))
          have hset := Set.ext_iff.mp htw1 (coreOf hPt.1 hDec (partPerm σ Pt hPt B2))
          simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, hc2_ne1, hc2_ne1', false_or] at hset
          exact hset.symm
        have hstep2 : G.Adj (σ (coreOf hPt.1 hDec B1)) (coreOf hPt.1 hDec (partPerm σ Pt hPt B2)) ↔
            G.Adj (σ (coreOf hPt.1 hDec B1)) (σ (coreOf hPt.1 hDec B2)) := by
          have hs1_ne2 : σ (coreOf hPt.1 hDec B1) ≠ coreOf hPt.1 hDec (partPerm σ Pt hPt B2) := by
            intro h
            have hb1 : blockOf Pt hPt.1 (σ (coreOf hPt.1 hDec B1)) = partPerm σ Pt hPt B1 := by
              rw [partPerm_blockOf, blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)]
            have hb2 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec (partPerm σ Pt hPt B2))
            exact hne12 (hb1.symm.trans ((congr_arg _ h).trans hb2))
          have hs1_ne2' : σ (coreOf hPt.1 hDec B1) ≠ σ (coreOf hPt.1 hDec B2) := by
            intro h
            have hb1 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B1)
            have hb2 := blockOf_eq_of_mem Pt hPt.1 (coreOf_mem hPt.1 hDec B2)
            exact hB (hb1.symm.trans ((congr_arg _ (σ.injective h)).trans hb2))
          have hset := Set.ext_iff.mp htw2 (σ (coreOf hPt.1 hDec B1))
          simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, hs1_ne2, hs1_ne2', false_or] at hset
          exact ⟨fun h => (hset.mpr h.symm).symm, fun h => (hset.mp h.symm).symm⟩
        exact hstep1.trans hstep2
    exact ⟨H, hHconn, hHfix, hmk_eq⟩

private lemma mkGraph_inj_H {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {Pt : Finset (Finset (Fin n))} (hPt : IsPartition Pt)
    {M : Finset (Finset (Fin n))} {Roots : Finset (Fin n)} (hDec : IsValidDec σ Pt M Roots)
    {H1 H2 : SimpleGraph Pt} (hEq : mkGraph hPt H1 M Roots = mkGraph hPt H2 M Roots) :
    H1 = H2 := by
  ext B1 B2
  by_cases hB : B1 = B2
  · subst hB; simp
  · have h := SimpleGraph.ext_iff.mp hEq
    have hab := congr_fun (congr_fun h (coreOf hPt hDec B1)) (coreOf hPt hDec B2)
    have hb1 := blockOf_eq_of_mem Pt hPt (coreOf_mem hPt hDec B1)
    have hb2 := blockOf_eq_of_mem Pt hPt (coreOf_mem hPt hDec B2)
    have hnec : coreOf hPt hDec B1 ≠ coreOf hPt hDec B2 :=
      fun he => hB (hb1.symm.trans ((congr_arg _ he).trans hb2))
    simp only [mkGraph, hnec, ne_eq, not_false_eq_true, true_and, hb1, hb2, if_neg hB,
      coreOf_not_nonRoot hPt hDec B1, coreOf_not_nonRoot hPt hDec B2] at hab
    exact eq_iff_iff.mp hab

/-!
### Section 4d: Pointwise `(G, σ)` Orbit Factorization
-/

private noncomputable def compatDecFinset {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)) × Finset (Fin n)) := by
  classical
  exact ((invPartFinset σ).biUnion fun Pt =>
    (validDecFinset σ Pt).image (fun p => (Pt, p.1, p.2))).filter
      (fun t => IsCompatibleDec G σ t.1 t.2.1 t.2.2)

private lemma mem_compatDecFinset {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (t : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) × Finset (Fin n)) :
    t ∈ compatDecFinset G σ ↔ IsCompatibleDec G σ t.1 t.2.1 t.2.2 := by
  classical
  simp only [compatDecFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    mem_invPartFinset, mem_validDecFinset]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨t.1, h.1, (t.2.1, t.2.2), h.2.1, rfl⟩, h⟩

private noncomputable def connFixedGraphs {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.Connected ∧ graphFix σ G)

private lemma mem_connFixedGraphs {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    G ∈ connFixedGraphs σ ↔ G.Connected ∧ graphFix σ G := by
  classical
  simp [connFixedGraphs]

private noncomputable def goodFixedGraphs {n : ℕ} (a b : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
    G.Connected ∧ graphFix σ G ∧ maxLeaves G ≤ a ∧ maxTwin G ≤ b)

private lemma mem_goodFixedGraphs {n : ℕ} (a b : ℕ) (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    G ∈ goodFixedGraphs a b σ ↔ G.Connected ∧ graphFix σ G ∧ maxLeaves G ≤ a ∧ maxTwin G ≤ b := by
  classical
  simp [goodFixedGraphs]

set_option maxHeartbeats 800000 in
private lemma sum_invPart_wComb_eq_sum_compat {n : ℕ} (hn : 3 ≤ n) (a b : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ Pt ∈ (invPartFinset σ).attach,
      (fixedGraphCount (fun H => H.Connected) (partPerm σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2)) : ℚ) *
        partCycleProd (wComb a b) σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) =
    ∑ G ∈ connFixedGraphs σ,
      ∑ t ∈ (compatDecFinset G σ).attach,
        decWeight a b σ t.1.1 ((mem_compatDecFinset G σ t.1).mp t.2).1 t.1.2.1 t.1.2.2
          ((mem_compatDecFinset G σ t.1).mp t.2).2.1 := by
  classical
  set GoodG := connFixedGraphs σ
  have h1 :
      ∑ Pt ∈ (invPartFinset σ).attach,
        (fixedGraphCount (fun H => H.Connected) (partPerm σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2)) : ℚ) *
          partCycleProd (wComb a b) σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) =
      ∑ Pt ∈ (invPartFinset σ).attach,
        ∑ p ∈ (validDecFinset σ Pt.1).attach,
          ∑ G ∈ GoodG,
            if IsCompatibleDec G σ Pt.1 p.1.1 p.1.2 then
              decWeight a b σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) p.1.1 p.1.2
                ((mem_validDecFinset σ Pt.1 p.1).mp p.2)
            else 0 := by
    refine Finset.sum_congr rfl fun Pt _ => ?_
    have hPt := (mem_invPartFinset σ Pt.1).mp Pt.2
    rw [partCycleProd_wComb_eq_sum_dec a b σ Pt.1 hPt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hDec := (mem_validDecFinset σ Pt.1 p.1).mp p.2
    set Hset := Finset.univ.filter (fun H : SimpleGraph Pt.1 => H.Connected ∧ graphFixGen (partPerm σ Pt.1 hPt) H)
    have hcard : (fixedGraphCount (fun H => H.Connected) (partPerm σ Pt.1 hPt) : ℚ) *
        decWeight a b σ Pt.1 hPt p.1.1 p.1.2 hDec =
        ∑ _H ∈ Hset, decWeight a b σ Pt.1 hPt p.1.1 p.1.2 hDec := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardN : fixedGraphCount (fun H => H.Connected) (partPerm σ Pt.1 hPt) = Hset.card := by
        unfold fixedGraphCount
        exact congr_arg Finset.card (Finset.ext fun H => by simp [Hset])
      rw [hcardN]
    rw [hcard]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Hset) (t := GoodG)
      (g := fun H => mkGraph hPt.1 H p.1.1 p.1.2)
      (f := fun _ => decWeight a b σ Pt.1 hPt p.1.1 p.1.2 hDec)
      (fun H hH => by
        simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hH
        rw [show GoodG = connFixedGraphs σ from rfl, mem_connFixedGraphs]
        exact ⟨mkGraph_connected (by omega) hPt.1 hH.1 hDec, mkGraph_graphFix hPt hH.2 hDec⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun G hG => ?_
    have hG' : G.Connected ∧ graphFix σ G := (mem_connFixedGraphs σ G).mp hG
    by_cases hC : IsCompatibleDec G σ Pt.1 p.1.1 p.1.2
    · rw [if_pos hC]
      obtain ⟨H0, hH0c, hH0f, hH0eq⟩ := (exists_unique_H_of_compatible hn σ G hG'.1 hG'.2 Pt.1 hPt p.1.1 p.1.2 hDec).mpr hC
      have hsing : Hset.filter (fun H => mkGraph hPt.1 H p.1.1 p.1.2 = G) = {H0} := by
        ext H
        simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hEq⟩; exact mkGraph_inj_H hPt.1 hDec (hEq.trans hH0eq.symm)
        · rintro rfl; exact ⟨⟨hH0c, hH0f⟩, hH0eq⟩
      rw [hsing, Finset.sum_singleton]
    · rw [if_neg hC]
      have hemp : Hset.filter (fun H => mkGraph hPt.1 H p.1.1 p.1.2 = G) = ∅ := by
        ext H
        simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hHc, hHf⟩, hEq⟩
        exact hC ((exists_unique_H_of_compatible hn σ G hG'.1 hG'.2 Pt.1 hPt p.1.1 p.1.2 hDec).mp ⟨H, hHc, hHf, hEq⟩)
      rw [hemp, Finset.sum_empty]
  rw [h1]
  -- Swap GoodG outside and collapse (Pt, p) into compatDecFinset G σ
  have hswap :
      ∑ Pt ∈ (invPartFinset σ).attach,
        ∑ p ∈ (validDecFinset σ Pt.1).attach,
          ∑ G ∈ GoodG,
            (if IsCompatibleDec G σ Pt.1 p.1.1 p.1.2 then
              decWeight a b σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) p.1.1 p.1.2
                ((mem_validDecFinset σ Pt.1 p.1).mp p.2)
            else 0) =
      ∑ G ∈ GoodG,
        ∑ Pt ∈ (invPartFinset σ).attach,
          ∑ p ∈ (validDecFinset σ Pt.1).attach,
            if IsCompatibleDec G σ Pt.1 p.1.1 p.1.2 then
              decWeight a b σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) p.1.1 p.1.2
                ((mem_validDecFinset σ Pt.1 p.1).mp p.2)
            else 0 := by
    trans ∑ Pt ∈ (invPartFinset σ).attach,
        ∑ G ∈ GoodG,
          ∑ p ∈ (validDecFinset σ Pt.1).attach,
            if IsCompatibleDec G σ Pt.1 p.1.1 p.1.2 then
              decWeight a b σ Pt.1 ((mem_invPartFinset σ Pt.1).mp Pt.2) p.1.1 p.1.2
                ((mem_validDecFinset σ Pt.1 p.1).mp p.2)
            else 0
    · refine Finset.sum_congr rfl fun Pt _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [Finset.sum_sigma']
  have hdrop :
      ∑ x ∈ ((invPartFinset σ).attach.sigma fun Pt => (validDecFinset σ Pt.1).attach),
        (if IsCompatibleDec G σ x.1.1 x.2.1.1 x.2.1.2 then
          decWeight a b σ x.1.1 ((mem_invPartFinset σ x.1.1).mp x.1.2) x.2.1.1 x.2.1.2
            ((mem_validDecFinset σ x.1.1 x.2.1).mp x.2.2)
        else 0) =
      ∑ x ∈ ((invPartFinset σ).attach.sigma fun Pt => (validDecFinset σ Pt.1).attach).filter
          (fun x => IsCompatibleDec G σ x.1.1 x.2.1.1 x.2.1.2),
        decWeight a b σ x.1.1 ((mem_invPartFinset σ x.1.1).mp x.1.2) x.2.1.1 x.2.1.2
          ((mem_validDecFinset σ x.1.1 x.2.1).mp x.2.2) := by
    rw [Finset.sum_filter]
  rw [hdrop]
  symm
  refine Finset.sum_nbij (fun t =>
    ⟨⟨t.1.1, (mem_invPartFinset σ t.1.1).mpr ((mem_compatDecFinset G σ t.1).mp t.2).1⟩,
     ⟨(t.1.2.1, t.1.2.2), (mem_validDecFinset σ t.1.1 (t.1.2.1, t.1.2.2)).mpr
       ((mem_compatDecFinset G σ t.1).mp t.2).2.1⟩⟩) ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_attach, true_and]
    exact (mem_compatDecFinset G σ t.1).mp t.2
  · intro t1 _ t2 _ hEq
    have h1 : t1.1.1 = t2.1.1 := congr_arg (fun z => z.1.1) hEq
    have h2 : (t1.1.2.1, t1.1.2.2) = (t2.1.2.1, t2.1.2.2) := by
      have hfst : (⟨t1.1.1, (mem_invPartFinset σ t1.1.1).mpr ((mem_compatDecFinset G σ t1.1).mp t1.2).1⟩ :
          invPartFinset σ) =
          ⟨t2.1.1, (mem_invPartFinset σ t2.1.1).mpr ((mem_compatDecFinset G σ t2.1).mp t2.2).1⟩ :=
        congr_arg Sigma.fst hEq
      have hsnd := (Sigma.mk.inj_iff.mp hEq).2
      have hcast : ∀ (a b : invPartFinset σ) (p : validDecFinset σ a.1) (q : validDecFinset σ b.1),
          a = b → HEq p q → p.1 = q.1 := by
        intro a b p q hab hpq; subst hab; exact congr_arg Subtype.val (eq_of_heq hpq)
      exact hcast _ _ _ _ hfst hsnd
    exact Subtype.ext (Prod.ext h1 h2)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_attach, true_and] at hx
    refine ⟨⟨(x.1.1, x.2.1.1, x.2.1.2), (mem_compatDecFinset G σ _).mpr hx⟩,
      Finset.mem_coe.mpr (Finset.mem_attach _ _), ?_⟩
    rcases x with ⟨⟨Pt, hPt⟩, ⟨⟨M, Roots⟩, hp⟩⟩
    rfl
  · intro t _
    rfl

private lemma wLRoot_insert_eq {n : ℕ} (a : ℕ) (σd : Equiv.Perm (Fin n)) (v : Fin n)
    (hv : σd v = v) (S : Finset (Fin n)) (hvS : v ∉ S) (hS : ∀ x ∈ S, σd x ∈ S) :
    have hB : ∀ x ∈ insert v S, σd x ∈ insert v S := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rw [hv]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hS x hxS)
    wLRoot a (restrictPerm σd (insert v S) hB) ⟨v, Finset.mem_insert_self v S⟩ =
      ∑ R ∈ S.powerset.filter (fun R => (∀ x ∈ R, σd x ∈ R) ∧ R.card ≤ a), signOn σd (S \ R) := by
  classical
  intro hB
  set B := insert v S
  set τB := restrictPerm σd B hB
  unfold wLRoot
  have hfix : τB ⟨v, Finset.mem_insert_self v S⟩ = ⟨v, Finset.mem_insert_self v S⟩ := Subtype.ext hv
  rw [if_pos hfix]
  let valEmb : B ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_nbij (fun R => R.map valEmb) ?_ ?_ ?_ ?_
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
    refine ⟨?_, ?_, by rw [Finset.card_map]; exact hR.2.2⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hyR, rfl⟩
      have hy := Finset.mem_erase.mp (hR.1 hyR)
      rcases Finset.mem_insert.mp y.2 with hEq | hyS
      · exact absurd (Subtype.ext hEq) hy.1
      · exact hyS
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hyR, rfl⟩
      exact Finset.mem_map.mpr ⟨τB y, hR.2.1 y hyR, rfl⟩
  · intro R1 _ R2 _ hEq; exact Finset.map_injective valEmb hEq
  · intro R hR
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hR
    let R' : Finset B := Finset.univ.filter (fun y : B => y.1 ∈ R)
    have hmap : R'.map valEmb = R := by
      ext x
      simp only [R', valEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hye⟩ => hye ▸ hy, fun hx => ⟨⟨x, Finset.mem_insert_of_mem (hR.1 hx)⟩, hx, rfl⟩⟩
    refine ⟨R', ?_, hmap⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hyR : y.1 ∈ R := (Finset.mem_filter.mp hy).2
      refine Finset.mem_erase.mpr ⟨fun hEq => by
        have hEq' : y.1 = v := congr_arg Subtype.val hEq
        exact hvS (hR.1 (hEq' ▸ hyR)), Finset.mem_univ _⟩
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.2.1 y.1 (Finset.mem_filter.mp hy).2⟩
    · rw [← Finset.card_map valEmb, hmap]; exact hR.2.2
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_powerset] at hR
    set D' := (Finset.univ : Finset B).erase ⟨v, Finset.mem_insert_self v S⟩ \ R
    set D := S \ R.map valEmb
    have hD_eq : D'.map valEmb = D := by
      ext x
      simp only [D', D, valEmb, Finset.mem_map, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
        and_true, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨hyv, hyR⟩, rfl⟩
        refine ⟨?_, fun ⟨z, hzR, hzy⟩ => hyR (Subtype.ext hzy ▸ hzR)⟩
        rcases Finset.mem_insert.mp y.2 with hEq | hyS
        · exact absurd (Subtype.ext hEq) hyv
        · exact hyS
      · rintro ⟨hxS, hxR⟩
        refine ⟨⟨x, Finset.mem_insert_of_mem hxS⟩, ⟨fun h => by
          have h' : x = v := congr_arg Subtype.val h
          exact hvS (h' ▸ hxS),
          fun h => hxR ⟨⟨x, Finset.mem_insert_of_mem hxS⟩, h, rfl⟩⟩, rfl⟩
    have hD'_inv : ∀ y ∈ D', τB y ∈ D' := fun y hy => by
      rw [Finset.mem_sdiff, Finset.mem_erase] at hy ⊢
      refine ⟨⟨fun h => hy.1.1 (τB.injective (h.trans hfix.symm)), Finset.mem_univ _⟩, fun hτR => hy.2 ?_⟩
      have := mem_of_mem_inv τB R hR.2.1 (τB y) hτR; simpa using this
    have hD_inv : ∀ x ∈ D, σd x ∈ D := fun x hx => by
      rw [← hD_eq] at hx ⊢
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact Finset.mem_map.mpr ⟨τB y, hD'_inv y hy, rfl⟩
    rw [signOn_eq τB D' hD'_inv, signOn_eq σd D hD_inv]
    have hcard_eq : D'.card = D.card := by rw [← hD_eq, Finset.card_map]
    rw [hcard_eq]
    congr 2
    let eD : D' ≃ ↥(D'.map valEmb) :=
      Equiv.ofBijective (fun y => ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩) <| by
        refine ⟨fun y1 y2 h => Subtype.ext (Subtype.ext (congr_arg (fun z : ↥(D'.map valEmb) => z.1) h)), fun z => ?_⟩
        rcases Finset.mem_map.mp z.2 with ⟨y, hy, hye⟩
        exact ⟨⟨y, hy⟩, Subtype.ext hye⟩
    have hconj : eD.permCongr (restrictPerm τB D' hD'_inv) =
        restrictPerm σd (D'.map valEmb) (hD_eq.symm ▸ hD_inv) := by
      refine Equiv.ext fun z => Subtype.ext ?_
      obtain ⟨y, rfl⟩ := eD.surjective z
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, restrictPerm_apply]
      rfl
    have hcast : ∀ (X Y : Finset (Fin n)) (hXY : X = Y) (hX : ∀ x ∈ X, σd x ∈ X) (hY : ∀ x ∈ Y, σd x ∈ Y),
        Equiv.Perm.sign (restrictPerm σd X hX) = Equiv.Perm.sign (restrictPerm σd Y hY) := by
      intro X Y hXY hX hY; subst hXY; rfl
    rw [← sign_permCongr' eD (restrictPerm τB D' hD'_inv), hconj]
    exact congr_arg (fun u : ℤˣ => (u : ℤ)) (hcast _ _ hD_eq _ _)

set_option maxHeartbeats 3200000 in
private lemma sum_compatDec_eq_indicator {n : ℕ} (hn : 3 ≤ n) (a b : ℕ)
    (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (hGconn : G.Connected) (hGfix : graphFix σ G) :
    ∑ t ∈ (compatDecFinset G σ).attach,
      decWeight a b σ t.1.1 ((mem_compatDecFinset G σ t.1).mp t.2).1 t.1.2.1 t.1.2.2
        ((mem_compatDecFinset G σ t.1).mp t.2).2.1 =
      if maxLeaves G ≤ a ∧ maxTwin G ≤ b then 1 else 0 := by
  classical
  -- Permutation of parentSet G induced by σ
  let pPerm : Equiv.Perm (parentSet G) :=
    restrictPerm σ (parentSet G) (fun v hv => (graphFix_parentSet hGfix v).mpr hv)
  let eP := Fintype.equivFin (parentSet G)
  let ρP := eP.permCongr pPerm
  let vP : cycleReps ρP → Fin n := fun ip => (eP.symm ip.1).1
  let dP : cycleReps ρP → ℕ := fun ip => cycleLen ρP ip.1
  have hvP_mem : ∀ ip, vP ip ∈ parentSet G := fun ip => (eP.symm ip.1).2
  have hvP_pow : ∀ (ip : cycleReps ρP) (t : ℕ),
      (eP.symm ((ρP ^ t) ip.1)).1 = (σ ^ t) (vP ip) := by
    intro ip t
    have h1 : (ρP ^ t) ip.1 = eP ((pPerm ^ t) (eP.symm ip.1)) := by
      simp [ρP, permCongr_pow, Equiv.permCongr_apply]
    rw [h1, Equiv.symm_apply_apply]
    clear h1
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact congr_arg σ ih
  have hvP_fix : ∀ ip : cycleReps ρP, (σ ^ dP ip) (vP ip) = vP ip := by
    intro ip
    rw [← hvP_pow ip (dP ip), pow_cycleLen_apply]
  have hleaves_pow : ∀ (v : Fin n) (t : ℕ), (leavesOf G v).image (⇑(σ ^ t)) = leavesOf G ((σ ^ t) v) := by
    intro v t
    induction t with
    | zero => simp
    | succ t ih =>
      have : (leavesOf G v).image (⇑(σ ^ (t + 1))) = ((leavesOf G v).image (⇑(σ ^ t))).image σ := by
        rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
      rw [this, ih, graphFix_leavesOf hGfix, pow_succ', Equiv.Perm.mul_apply]
  have hvP_leaves_inv : ∀ ip : cycleReps ρP, ∀ w ∈ leavesOf G (vP ip), (σ ^ dP ip) w ∈ leavesOf G (vP ip) := by
    intro ip w hw
    rw [← hvP_fix ip, ← hleaves_pow]
    exact Finset.mem_image_of_mem _ hw
  -- Permutation of bigTwinClasses G induced by σ
  let tPerm : Equiv.Perm (bigTwinClasses G) :=
    Equiv.ofBijective (fun C => ⟨C.1.image σ, graphFix_bigTwinClasses hGfix C.2⟩) <| by
      rw [← Finite.injective_iff_bijective]
      intro C1 C2 hEq
      have himg : C1.1.image σ = C2.1.image σ := congr_arg Subtype.val hEq
      refine Subtype.ext (Finset.ext fun x => ?_)
      have h := Finset.ext_iff.mp himg (σ x)
      simp only [Finset.mem_image, σ.injective.eq_iff, exists_eq_right] at h
      exact h
  let eT := Fintype.equivFin (bigTwinClasses G)
  let ρT := eT.permCongr tPerm
  let CT : cycleReps ρT → Finset (Fin n) := fun it => (eT.symm it.1).1
  let dT : cycleReps ρT → ℕ := fun it => cycleLen ρT it.1
  have hCT_mem : ∀ it, CT it ∈ bigTwinClasses G := fun it => (eT.symm it.1).2
  have hCT_pow : ∀ (it : cycleReps ρT) (t : ℕ),
      (eT.symm ((ρT ^ t) it.1)).1 = (CT it).image (⇑(σ ^ t)) := by
    intro it t
    have h1 : (ρT ^ t) it.1 = eT ((tPerm ^ t) (eT.symm it.1)) := by
      simp [ρT, permCongr_pow, Equiv.permCongr_apply]
    rw [h1, Equiv.symm_apply_apply]
    clear h1
    induction t with
    | zero => simp [CT]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ((tPerm ^ t) (eT.symm it.1)).1.image σ = (CT it).image (⇑(σ ^ (t + 1)))
      rw [ih, Finset.image_image]
      congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
  have hCT_inv : ∀ it : cycleReps ρT, ∀ x ∈ CT it, (σ ^ dT it) x ∈ CT it := by
    intro it x hx
    have hfix : (CT it).image (⇑(σ ^ dT it)) = CT it := by
      rw [← hCT_pow it (dT it), pow_cycleLen_apply]
    rw [← hfix]
    exact Finset.mem_image_of_mem _ hx
  let τT : ∀ it : cycleReps ρT, Equiv.Perm (CT it) :=
    fun it => restrictPerm (σ ^ dT it) (CT it) (hCT_inv it)
  -- Local choice types and weights
  let ChoiceP : cycleReps ρP → Type := fun ip =>
    {S : Finset (Fin n) // S ⊆ leavesOf G (vP ip) ∧ ∀ x ∈ S, (σ ^ dP ip) x ∈ S}
  let wtP : ∀ ip : cycleReps ρP, ChoiceP ip → ℚ := fun ip S =>
    ∑ R ∈ S.1.powerset.filter (fun R => (∀ x ∈ R, (σ ^ dP ip) x ∈ R) ∧ R.card ≤ a),
      signOn (σ ^ dP ip) (S.1 \ R)
  let ChoiceT : cycleReps ρT → Type := fun it =>
    {Q : Finset (Finset (CT it)) // IsInvPartition (τT it) Q}
  let wtT : ∀ it : cycleReps ρT, ChoiceT it → ℚ := fun it Q =>
    partCycleProd (wT b) (τT it) Q.1 Q.2
  -- Step 1: Evaluate the product of local sums via wL_leaf_cancel and sum_invPart_wT
  have hprod_eval :
      (∑ fP : (∀ ip : cycleReps ρP, ChoiceP ip), ∏ ip : cycleReps ρP, wtP ip (fP ip)) *
      (∑ fT : (∀ it : cycleReps ρT, ChoiceT it), ∏ it : cycleReps ρT, wtT it (fT it)) =
      if maxLeaves G ≤ a ∧ maxTwin G ≤ b then 1 else 0 := by
    rw [← Fintype.prod_sum wtP, ← Fintype.prod_sum wtT]
    have hP_eval : ∀ ip : cycleReps ρP, ∑ S : ChoiceP ip, wtP ip S =
        if (leavesOf G (vP ip)).card ≤ a then 1 else 0 := by
      intro ip
      rw [← wL_leaf_cancel a (σ ^ dP ip) (leavesOf G (vP ip)) (hvP_leaves_inv ip)]
      refine Finset.sum_nbij (fun S : ChoiceP ip => S.1) ?_ ?_ ?_ (fun S _ => Finset.sum_congr (by ext R; simp) fun _ _ => rfl)
      · intro S _; simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨S.2.1, S.2.2⟩
      · intro S1 _ S2 _ h; exact Subtype.ext h
      · intro S hS
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
        exact ⟨⟨S, hS.1, hS.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    have hT_eval : ∀ it : cycleReps ρT, ∑ Q : ChoiceT it, wtT it Q =
        if (CT it).card ≤ b + 1 then 1 else 0 := by
      intro it
      have hpos : 1 ≤ Fintype.card (CT it) := by
        rw [Fintype.card_coe]
        have h2 : 2 ≤ (CT it).card := (Finset.mem_filter.mp (hCT_mem it)).2
        omega
      have hsum := sum_invPart_wT hpos b (τT it)
      rw [Fintype.card_coe] at hsum
      rw [← hsum]
      refine Finset.sum_nbij (fun Q : ChoiceT it => ⟨Q.1, (mem_invPartFinset (τT it) Q.1).mpr Q.2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_attach _ _
      · intro Q1 _ Q2 _ h; exact Subtype.ext (congr_arg (fun x : {S // S ∈ invPartFinset (τT it)} => x.1) h)
      · intro Q _
        exact ⟨⟨Q.1, (mem_invPartFinset (τT it) Q.1).mp Q.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro _ _; rfl
    rw [Finset.prod_congr rfl (fun ip _ => hP_eval ip), Finset.prod_congr rfl (fun it _ => hT_eval it)]
    have hP_iff : (∀ ip : cycleReps ρP, (leavesOf G (vP ip)).card ≤ a) ↔ maxLeaves G ≤ a := by
      rw [maxLeaves_le_iff]
      constructor
      · intro h v hv
        let p := (cycleCoordEquiv ρP).symm (eP ⟨v, hv⟩)
        have hv_eq : (σ ^ p.2.1) (vP p.1) = v := by
          rw [← hvP_pow p.1 p.2.1]
          have happly : (ρP ^ p.2.1) p.1.1 = eP ⟨v, hv⟩ := (cycleCoordEquiv ρP).apply_symm_apply _
          rw [happly, Equiv.symm_apply_apply]
        rw [← hv_eq, ← hleaves_pow, Finset.card_image_of_injective _ (σ ^ p.2.1).injective]
        exact h p.1
      · intro h ip; exact h (vP ip) (hvP_mem ip)
    have hT_iff : (∀ it : cycleReps ρT, (CT it).card ≤ b + 1) ↔ maxTwin G ≤ b := by
      rw [maxTwin_le_iff]
      constructor
      · intro h C hC
        let p := (cycleCoordEquiv ρT).symm (eT ⟨C, hC⟩)
        have hC_eq : (CT p.1).image (⇑(σ ^ p.2.1)) = C := by
          rw [← hCT_pow p.1 p.2.1]
          have happly : (ρT ^ p.2.1) p.1.1 = eT ⟨C, hC⟩ := (cycleCoordEquiv ρT).apply_symm_apply _
          rw [happly, Equiv.symm_apply_apply]
        rw [← hC_eq, Finset.card_image_of_injective _ (σ ^ p.2.1).injective]
        exact h p.1
      · intro h it; exact h (CT it) (hCT_mem it)
    have hprod_ite : ∀ {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P],
        (∏ i : ι, if P i then (1 : ℚ) else 0) = if ∀ i, P i then 1 else 0 := by
      intro ι _ P _
      by_cases h : ∀ i, P i
      · rw [if_pos h]; refine Finset.prod_eq_one fun i _ => if_pos (h i)
      · rw [if_neg h]
        push Not at h
        rcases h with ⟨i0, hi0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)
    rw [hprod_ite (fun ip : cycleReps ρP => (leavesOf G (vP ip)).card ≤ a),
        hprod_ite (fun it : cycleReps ρT => (CT it).card ≤ b + 1)]
    simp only [hP_iff, hT_iff]
    by_cases ha : maxLeaves G ≤ a <;> by_cases hb : maxTwin G ≤ b <;> simp [ha, hb]
  -- Step 2: Explicit bijection between (fP, fT) and compatDecFinset G σ preserving weights
  let liftB : ∀ {it : cycleReps ρT}, Finset (CT it) → Finset (Fin n) :=
    fun B => B.map ⟨Subtype.val, Subtype.val_injective⟩
  let RestV : Finset (Fin n) :=
    Finset.univ.filter (fun x : Fin n => ¬ isParent G x ∧ ¬ isLeaf G x ∧ ∀ C ∈ bigTwinClasses G, x ∉ C)
  let mkPtP : (∀ ip : cycleReps ρP, ChoiceP ip) → Finset (Finset (Fin n)) := fun fP =>
    Finset.univ.biUnion fun ip : cycleReps ρP =>
      (Finset.range (dP ip)).biUnion fun t =>
        insert ((insert (vP ip) (fP ip).1).image (⇑(σ ^ t)))
          ((leavesOf G (vP ip) \ (fP ip).1).image (fun w => {(σ ^ t) w}))
  let mkPtT : (∀ it : cycleReps ρT, ChoiceT it) → Finset (Finset (Fin n)) := fun fT =>
    Finset.univ.biUnion fun it : cycleReps ρT =>
      (Finset.range (dT it)).biUnion fun t =>
        (fT it).1.image (fun B => (liftB B).image (⇑(σ ^ t)))
  let mkPtR : Finset (Finset (Fin n)) := RestV.image (fun x => {x})
  let mkPt : (∀ ip : cycleReps ρP, ChoiceP ip) → (∀ it : cycleReps ρT, ChoiceT it) →
      Finset (Finset (Fin n)) := fun fP fT => mkPtP fP ∪ mkPtT fT ∪ mkPtR
  let mkM : (∀ ip : cycleReps ρP, ChoiceP ip) → Finset (Finset (Fin n)) := fun fP =>
    (Finset.univ.filter (fun ip : cycleReps ρP => (fP ip).1.Nonempty)).biUnion fun ip =>
      (Finset.range (dP ip)).image (fun t => (insert (vP ip) (fP ip).1).image (⇑(σ ^ t)))
  let mkR : (∀ ip : cycleReps ρP, ChoiceP ip) → Finset (Fin n) := fun fP =>
    (Finset.univ.filter (fun ip : cycleReps ρP => (fP ip).1.Nonempty)).biUnion fun ip =>
      (Finset.range (dP ip)).image (fun t => (σ ^ t) (vP ip))
  -- Disjointness facts for the 3 roles on Fin n
  have hleaf_has_parent : ∀ w : Fin n, isLeaf G w → ∃! v : Fin n, v ∈ parentSet G ∧ w ∈ leavesOf G v := by
    intro w hw
    have hne : (G.neighborSet w).Nonempty := Set.nonempty_of_ncard_ne_zero (by unfold isLeaf at hw; omega)
    rcases hne with ⟨v, hv⟩
    have hvw : G.Adj v w := hv.symm
    have hwL : w ∈ leavesOf G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, hw⟩
    have hvP : v ∈ parentSet G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hwL⟩⟩
    refine ⟨v, ⟨hvP, hwL⟩, ?_⟩
    rintro v' ⟨_, hwL'⟩
    exact isLeaf_unique_neighbor G hw (Finset.mem_filter.mp hwL').2.1 hvw
  have hvP_not_leaf : ∀ (ip : cycleReps ρP) (t : ℕ), ¬ isLeaf G ((σ ^ t) (vP ip)) := by
    intro ip t hleaf
    have hp : (σ ^ t) (vP ip) ∈ parentSet G := by rw [← hvP_pow ip t]; exact (eP.symm _).2
    exact not_leaf_and_parent hn G hGconn hleaf (Finset.mem_filter.mp hp).2
  have hvP_not_mem_leaves : ∀ ip : cycleReps ρP, vP ip ∉ leavesOf G (vP ip) := fun ip h =>
    G.loopless.irrefl (vP ip) (Finset.mem_filter.mp h).2.1
  have hDomP_disj : ∀ (ip1 ip2 : cycleReps ρP) (t1 t2 : ℕ),
      t1 < dP ip1 → t2 < dP ip2 → (ip1 ≠ ip2 ∨ t1 ≠ t2) →
      (σ ^ t1) (vP ip1) ≠ (σ ^ t2) (vP ip2) := by
    intro ip1 ip2 t1 t2 ht1 ht2 hne hEq
    have h1 : eP.symm ((ρP ^ t1) ip1.1) = eP.symm ((ρP ^ t2) ip2.1) := by
      refine Subtype.ext ?_; rw [hvP_pow, hvP_pow]; exact hEq
    have hcoord := (cycleCoordEquiv ρP).injective (eP.symm.injective h1 :
      cycleCoordEquiv ρP ⟨ip1, ⟨t1, ht1⟩⟩ = cycleCoordEquiv ρP ⟨ip2, ⟨t2, ht2⟩⟩)
    rcases hne with hne_i | hne_t
    · exact hne_i (congr_arg Sigma.fst hcoord)
    · have hi : ip1 = ip2 := congr_arg Sigma.fst hcoord
      subst hi
      exact hne_t (congr_arg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hcoord).2))
  have hDomT_disj : ∀ (it1 it2 : cycleReps ρT) (t1 t2 : ℕ),
      t1 < dT it1 → t2 < dT it2 → (it1 ≠ it2 ∨ t1 ≠ t2) →
      Disjoint ((CT it1).image (⇑(σ ^ t1))) ((CT it2).image (⇑(σ ^ t2))) := by
    intro it1 it2 t1 t2 ht1 ht2 hne
    have hneC : (CT it1).image (⇑(σ ^ t1)) ≠ (CT it2).image (⇑(σ ^ t2)) := by
      intro hEq
      have h1 : eT.symm ((ρT ^ t1) it1.1) = eT.symm ((ρT ^ t2) it2.1) := by
        refine Subtype.ext ?_; rw [hCT_pow, hCT_pow]; exact hEq
      have hcoord := (cycleCoordEquiv ρT).injective (eT.symm.injective h1 :
        cycleCoordEquiv ρT ⟨it1, ⟨t1, ht1⟩⟩ = cycleCoordEquiv ρT ⟨it2, ⟨t2, ht2⟩⟩)
      rcases hne with hne_i | hne_t
      · exact hne_i (congr_arg Sigma.fst hcoord)
      · have hi : it1 = it2 := congr_arg Sigma.fst hcoord
        subst hi
        exact hne_t (congr_arg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hcoord).2))
    have hC1 : (CT it1).image (⇑(σ ^ t1)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
    have hC2 : (CT it2).image (⇑(σ ^ t2)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
    exact bigTwinClasses_disjoint G hC1 hC2 hneC
  -- Every block of mkPt fP fT belongs to its role cleanly
  have hmkCompat : ∀ fP fT, IsCompatibleDec G σ (mkPt fP fT) (mkM fP) (mkR fP) := by
    intro fP fT
    -- Prove partition, σ-invariance, valid dec, and compatibility
    have hB_nonempty : ∀ B ∈ mkPt fP fT, B.Nonempty := by
      intro B hB
      simp only [mkPt, Finset.mem_union] at hB
      rcases hB with (hBP | hBT) | hBR
      · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact ⟨(σ ^ t) (vP ip), Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
        · rcases Finset.mem_image.mp h3 with ⟨w, _, rfl⟩; exact Finset.singleton_nonempty _
      · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
        rcases Finset.mem_image.mp h2 with ⟨B0, hB0, rfl⟩
        exact ((fT it).2.1.1 B0 hB0).map.image _
      · rcases Finset.mem_image.mp hBR with ⟨x, _, rfl⟩; exact Finset.singleton_nonempty _
    -- Role classification of every vertex in Fin n -> uniqueness of containing block in mkPt fP fT
    have hblock_unique : ∀ x : Fin n, ∃! B : Finset (Fin n), B ∈ mkPt fP fT ∧ x ∈ B := by
      intro x
      by_cases hxP : isParent G x
      · have hxP' : x ∈ parentSet G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP⟩
        let p := (cycleCoordEquiv ρP).symm (eP ⟨x, hxP'⟩)
        have hx_eq : (σ ^ p.2.1) (vP p.1) = x := by
          rw [← hvP_pow p.1 p.2.1]
          have ha : (ρP ^ p.2.1) p.1.1 = eP ⟨x, hxP'⟩ := (cycleCoordEquiv ρP).apply_symm_apply _
          rw [ha, Equiv.symm_apply_apply]
        let B0 := (insert (vP p.1) (fP p.1).1).image (⇑(σ ^ p.2.1))
        refine ⟨B0, ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p.1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p.2.1, Finset.mem_range.mpr p.2.2,
            Finset.mem_insert_self _ _⟩⟩)),
          Finset.mem_image.mpr ⟨vP p.1, Finset.mem_insert_self _ _, hx_eq⟩⟩, ?_⟩
        rintro B ⟨hB, hxB⟩
        simp only [mkPt, Finset.mem_union] at hB
        rcases hB with (hBP | hBT) | hBR
        · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
          rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · by_contra hne
              have hne_pair : ip ≠ p.1 ∨ t ≠ p.2.1 := by
                by_contra hboth; push Not at hboth; rcases hboth with ⟨rfl, rfl⟩; exact hne rfl
              exact hDomP_disj ip p.1 t p.2.1 (Finset.mem_range.mp ht) p.2.2 hne_pair (hyx.trans hx_eq.symm)
            · have hyL : isLeaf G x := by
                have hmem : x ∈ leavesOf G ((σ ^ t) (vP ip)) := by
                  rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨y, (fP ip).2.1 hyS, hyx⟩
                exact (Finset.mem_filter.mp hmem).2.2
              exact absurd hxP (not_leaf_and_parent hn G hGconn hyL)
          · rcases Finset.mem_image.mp h3 with ⟨w, hw, rfl⟩
            have hx_eq' : x = (σ ^ t) w := Finset.mem_singleton.mp hxB
            have hmem : x ∈ leavesOf G ((σ ^ t) (vP ip)) := by
              rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨w, (Finset.mem_sdiff.mp hw).1, hx_eq'.symm⟩
            exact absurd hxP (not_leaf_and_parent hn G hGconn (Finset.mem_filter.mp hmem).2.2)
        · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
          rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
          rcases Finset.mem_image.mp h2 with ⟨B', _, rfl⟩
          rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
          rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
          have hxC : x ∈ (CT it).image (⇑(σ ^ t)) := Finset.mem_image.mpr ⟨z.1, z.2, hyx⟩
          have hCm : (CT it).image (⇑(σ ^ t)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
          exact absurd hxP (bigTwinClass_disjoint_leaf_parent hn G hGconn hCm hxC).2
        · rcases Finset.mem_image.mp hBR with ⟨z, hz, rfl⟩
          rw [Finset.mem_singleton.mp hxB] at hxP
          exact absurd hxP (Finset.mem_filter.mp hz).2.1
      · by_cases hxL : isLeaf G x
        · obtain ⟨v, ⟨hvP, hxvL⟩, hv_uniq⟩ := hleaf_has_parent x hxL
          let p := (cycleCoordEquiv ρP).symm (eP ⟨v, hvP⟩)
          have hv_eq : (σ ^ p.2.1) (vP p.1) = v := by
            rw [← hvP_pow p.1 p.2.1]
            have ha : (ρP ^ p.2.1) p.1.1 = eP ⟨v, hvP⟩ := (cycleCoordEquiv ρP).apply_symm_apply _
            rw [ha, Equiv.symm_apply_apply]
          have hx_in_img : x ∈ (leavesOf G (vP p.1)).image (⇑(σ ^ p.2.1)) := by
            rw [hleaves_pow, hv_eq]; exact hxvL
          rcases Finset.mem_image.mp hx_in_img with ⟨w0, hw0L, hw0x⟩
          have huniq_in_P : ∀ (ip : cycleReps ρP) (t : ℕ) (ht : t < dP ip) (y : Fin n),
              y ∈ leavesOf G (vP ip) → (σ ^ t) y = x → ip = p.1 ∧ t = p.2.1 ∧ y = w0 := by
            intro ip t ht y hyL hyx
            have hx_in : x ∈ leavesOf G ((σ ^ t) (vP ip)) := by
              rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨y, hyL, hyx⟩
            have hvp : (σ ^ t) (vP ip) ∈ parentSet G := by rw [← hvP_pow]; exact (eP.symm _).2
            have hv_eq2 : (σ ^ t) (vP ip) = v := hv_uniq _ ⟨hvp, hx_in⟩
            have hboth : ip = p.1 ∧ t = p.2.1 := by
              by_contra hne
              have hne' : ip ≠ p.1 ∨ t ≠ p.2.1 := by
                by_contra h1; push Not at h1; exact hne h1
              exact hDomP_disj ip p.1 t p.2.1 ht p.2.2 hne' (hv_eq2.trans hv_eq.symm)
            rcases hboth with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, (σ ^ p.2.1).injective (hyx.trans hw0x.symm)⟩
          by_cases hw0S : w0 ∈ (fP p.1).1
          · let B0 := (insert (vP p.1) (fP p.1).1).image (⇑(σ ^ p.2.1))
            refine ⟨B0, ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨p.1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p.2.1, Finset.mem_range.mpr p.2.2,
                Finset.mem_insert_self _ _⟩⟩)),
              Finset.mem_image.mpr ⟨w0, Finset.mem_insert_of_mem hw0S, hw0x⟩⟩, ?_⟩
            rintro B ⟨hB, hxB⟩
            simp only [mkPt, Finset.mem_union] at hB
            rcases hB with (hBP | hBT) | hBR
            · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
              rcases Finset.mem_insert.mp h2 with rfl | h3
              · rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
                rcases Finset.mem_insert.mp hy with rfl | hyS
                · exact absurd (hyx ▸ hxL) (hvP_not_leaf ip t)
                · rcases huniq_in_P ip t (Finset.mem_range.mp ht) y ((fP ip).2.1 hyS) hyx with ⟨rfl, rfl, _⟩
                  rfl
              · rcases Finset.mem_image.mp h3 with ⟨w, hw, rfl⟩
                have hwx : (σ ^ t) w = x := (Finset.mem_singleton.mp hxB).symm
                rcases huniq_in_P ip t (Finset.mem_range.mp ht) w (Finset.mem_sdiff.mp hw).1 hwx with ⟨rfl, rfl, rfl⟩
                exact absurd hw0S (Finset.mem_sdiff.mp hw).2
            · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
              rcases Finset.mem_image.mp h2 with ⟨B', _, rfl⟩
              rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
              rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
              have hxC : x ∈ (CT it).image (⇑(σ ^ t)) := Finset.mem_image.mpr ⟨z.1, z.2, hyx⟩
              have hCm : (CT it).image (⇑(σ ^ t)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
              exact absurd hxL (bigTwinClass_disjoint_leaf_parent hn G hGconn hCm hxC).1
            · rcases Finset.mem_image.mp hBR with ⟨z, hz, rfl⟩
              rw [Finset.mem_singleton.mp hxB] at hxL
              exact absurd hxL (Finset.mem_filter.mp hz).2.2.1
          · refine ⟨{x}, ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨p.1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p.2.1, Finset.mem_range.mpr p.2.2,
                Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w0, Finset.mem_sdiff.mpr ⟨hw0L, hw0S⟩,
                  by rw [hw0x]⟩)⟩⟩)), Finset.mem_singleton_self x⟩, ?_⟩
            rintro B ⟨hB, hxB⟩
            simp only [mkPt, Finset.mem_union] at hB
            rcases hB with (hBP | hBT) | hBR
            · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
              rcases Finset.mem_insert.mp h2 with rfl | h3
              · rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
                rcases Finset.mem_insert.mp hy with rfl | hyS
                · exact absurd (hyx ▸ hxL) (hvP_not_leaf ip t)
                · rcases huniq_in_P ip t (Finset.mem_range.mp ht) y ((fP ip).2.1 hyS) hyx with ⟨rfl, rfl, rfl⟩
                  exact absurd hyS hw0S
              · rcases Finset.mem_image.mp h3 with ⟨w, _, rfl⟩
                rw [Finset.mem_singleton.mp hxB]
            · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
              rcases Finset.mem_image.mp h2 with ⟨B', _, rfl⟩
              rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
              rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
              have hxC : x ∈ (CT it).image (⇑(σ ^ t)) := Finset.mem_image.mpr ⟨z.1, z.2, hyx⟩
              have hCm : (CT it).image (⇑(σ ^ t)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
              exact absurd hxL (bigTwinClass_disjoint_leaf_parent hn G hGconn hCm hxC).1
            · rcases Finset.mem_image.mp hBR with ⟨z, hz, rfl⟩
              rw [Finset.mem_singleton.mp hxB] at hxL
              exact absurd hxL (Finset.mem_filter.mp hz).2.2.1
        · by_cases hxT : ∃ C ∈ bigTwinClasses G, x ∈ C
          · rcases hxT with ⟨C, hCm, hxC⟩
            let p := (cycleCoordEquiv ρT).symm (eT ⟨C, hCm⟩)
            have hC_eq : (CT p.1).image (⇑(σ ^ p.2.1)) = C := by
              rw [← hCT_pow p.1 p.2.1]
              have ha : (ρT ^ p.2.1) p.1.1 = eT ⟨C, hCm⟩ := (cycleCoordEquiv ρT).apply_symm_apply _
              rw [ha, Equiv.symm_apply_apply]
            rcases Finset.mem_image.mp (hC_eq.symm ▸ hxC) with ⟨x0, hx0C, hx0_eq⟩
            let B0_loc := blockOf (fT p.1).1 (fT p.1).2.1 ⟨x0, hx0C⟩
            let B0 := (liftB B0_loc.1).image (⇑(σ ^ p.2.1))
            refine ⟨B0, ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨p.1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p.2.1, Finset.mem_range.mpr p.2.2,
                Finset.mem_image.mpr ⟨B0_loc.1, B0_loc.2, rfl⟩⟩⟩)),
              Finset.mem_image.mpr ⟨x0, Finset.mem_map.mpr ⟨⟨x0, hx0C⟩, mem_blockOf _ _ _, rfl⟩, hx0_eq⟩⟩, ?_⟩
            rintro B ⟨hB, hxB⟩
            simp only [mkPt, Finset.mem_union] at hB
            rcases hB with (hBP | hBT) | hBR
            · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
              rcases Finset.mem_insert.mp h2 with rfl | h3
              · rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
                rcases Finset.mem_insert.mp hy with rfl | hyS
                · have hp : x ∈ parentSet G := by rw [← hyx, ← hvP_pow]; exact (eP.symm _).2
                  exact absurd (Finset.mem_filter.mp hp).2 hxP
                · have hmem : x ∈ leavesOf G ((σ ^ t) (vP ip)) := by
                    rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨y, (fP ip).2.1 hyS, hyx⟩
                  exact absurd (Finset.mem_filter.mp hmem).2.2 hxL
              · rcases Finset.mem_image.mp h3 with ⟨w, hw, rfl⟩
                have hmem : x ∈ leavesOf G ((σ ^ t) (vP ip)) := by
                  rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_singleton.mp hxB).symm⟩
                exact absurd (Finset.mem_filter.mp hmem).2.2 hxL
            · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
              rcases Finset.mem_image.mp h2 with ⟨B', hB', rfl⟩
              rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
              rcases Finset.mem_map.mp hy with ⟨z, hzB', rfl⟩
              have hboth : it = p.1 ∧ t = p.2.1 := by
                by_contra hne
                have hne' : it ≠ p.1 ∨ t ≠ p.2.1 := by
                  by_contra h1; push Not at h1; exact hne h1
                have hdisj := hDomT_disj it p.1 t p.2.1 (Finset.mem_range.mp ht) p.2.2 hne'
                exact Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨z.1, z.2, hyx⟩) (hC_eq.symm ▸ hxC)
              rcases hboth with ⟨rfl, rfl⟩
              have hz_eq : z = ⟨x0, hx0C⟩ := Subtype.ext ((σ ^ p.2.1).injective (hyx.trans hx0_eq.symm))
              have hB'_eq : B' = B0_loc.1 := by
                have := blockOf_eq_of_mem (fT p.1).1 (fT p.1).2.1 (B := ⟨B', hB'⟩) (hz_eq ▸ hzB')
                exact (congr_arg Subtype.val this).symm
              rw [hB'_eq]
            · rcases Finset.mem_image.mp hBR with ⟨z, hz, rfl⟩
              rw [Finset.mem_singleton.mp hxB] at hxC
              exact absurd hxC ((Finset.mem_filter.mp hz).2.2.2 C hCm)
          · push Not at hxT
            have hxR : x ∈ RestV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP, hxL, hxT⟩
            refine ⟨{x}, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxR), Finset.mem_singleton_self x⟩, ?_⟩
            rintro B ⟨hB, hxB⟩
            simp only [mkPt, Finset.mem_union] at hB
            rcases hB with (hBP | hBT) | hBR
            · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
              rcases Finset.mem_insert.mp h2 with rfl | h3
              · rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
                rcases Finset.mem_insert.mp hy with rfl | hyS
                · have hp : x ∈ parentSet G := by rw [← hyx, ← hvP_pow]; exact (eP.symm _).2
                  exact absurd (Finset.mem_filter.mp hp).2 hxP
                · have hmem : x ∈ leavesOf G ((σ ^ t) (vP ip)) := by
                    rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨y, (fP ip).2.1 hyS, hyx⟩
                  exact absurd (Finset.mem_filter.mp hmem).2.2 hxL
              · rcases Finset.mem_image.mp h3 with ⟨w, hw, rfl⟩
                have hmem : x ∈ leavesOf G ((σ ^ t) (vP ip)) := by
                  rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_singleton.mp hxB).symm⟩
                exact absurd (Finset.mem_filter.mp hmem).2.2 hxL
            · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
              rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
              rcases Finset.mem_image.mp h2 with ⟨B', _, rfl⟩
              rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
              rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
              have hCm : (CT it).image (⇑(σ ^ t)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
              exact absurd (Finset.mem_image.mpr ⟨z.1, z.2, hyx⟩) (hxT _ hCm)
            · rcases Finset.mem_image.mp hBR with ⟨z, _, rfl⟩
              rw [Finset.mem_singleton.mp hxB]
    have hPart : IsPartition (mkPt fP fT) := by
      refine ⟨hB_nonempty, ?_, ?_⟩
      · intro B1 h1 B2 h2 hne
        change Disjoint B1 B2
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨B0, _, huniq⟩ := hblock_unique x
        exact hne ((huniq B1 ⟨h1, hx1⟩).trans (huniq B2 ⟨h2, hx2⟩).symm)
      · ext x
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        obtain ⟨B, hB, _⟩ := hblock_unique x
        exact ⟨B, hB⟩
    have hInv : ∀ B ∈ mkPt fP fT, B.image σ ∈ mkPt fP fT := by
      intro B hB
      simp only [mkPt, Finset.mem_union] at hB
      rcases hB with (hBP | hBT) | hBR
      · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
        have hS_img_d : (fP ip).1.image (⇑(σ ^ dP ip)) = (fP ip).1 := by
          refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ (σ ^ dP ip).injective])
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (fP ip).2.2 x hx
        have hL_img_d : (leavesOf G (vP ip) \ (fP ip).1).image (⇑(σ ^ dP ip)) = leavesOf G (vP ip) \ (fP ip).1 := by
          refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ (σ ^ dP ip).injective])
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hvP_leaves_inv ip x hx.1, fun hmem => hx.2 ?_⟩
          rw [← hS_img_d] at hmem
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hze⟩
          exact ((σ ^ dP ip).injective hze) ▸ hz
        have ht_lt : t < dP ip := Finset.mem_range.mp ht
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ip, Finset.mem_univ _, ?_⟩))
          by_cases hlast : t + 1 < dP ip
          · refine Finset.mem_biUnion.mpr ⟨t + 1, Finset.mem_range.mpr hlast, Finset.mem_insert.mpr (Or.inl ?_)⟩
            rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
          · have hEq : t + 1 = dP ip := by omega
            refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), Finset.mem_insert.mpr (Or.inl ?_)⟩
            rw [Finset.image_image]
            have hcomp : (⇑σ ∘ ⇑(σ ^ t)) = ⇑(σ ^ dP ip) := by
              funext x; change σ ((σ ^ t) x) = (σ ^ dP ip) x; rw [← hEq, pow_succ', Equiv.Perm.mul_apply]
            rw [hcomp, Finset.image_insert, hvP_fix, hS_img_d]; simp
        · rcases Finset.mem_image.mp h3 with ⟨w, hw, rfl⟩
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ip, Finset.mem_univ _, ?_⟩))
          by_cases hlast : t + 1 < dP ip
          · refine Finset.mem_biUnion.mpr ⟨t + 1, Finset.mem_range.mpr hlast, Finset.mem_insert_of_mem ?_⟩
            refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
            rw [Finset.image_singleton, pow_succ', Equiv.Perm.mul_apply]
          · have hEq : t + 1 = dP ip := by omega
            refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), Finset.mem_insert_of_mem ?_⟩
            have hw' : (σ ^ dP ip) w ∈ leavesOf G (vP ip) \ (fP ip).1 := by
              rw [← hL_img_d]; exact Finset.mem_image_of_mem _ hw
            refine Finset.mem_image.mpr ⟨(σ ^ dP ip) w, hw', ?_⟩
            rw [Finset.image_singleton, ← hEq, pow_succ', Equiv.Perm.mul_apply]; simp
      · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
        rcases Finset.mem_image.mp h2 with ⟨B0, hB0, rfl⟩
        have ht_lt : t < dT it := Finset.mem_range.mp ht
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨it, Finset.mem_univ _, ?_⟩))
        by_cases hlast : t + 1 < dT it
        · refine Finset.mem_biUnion.mpr ⟨t + 1, Finset.mem_range.mpr hlast, Finset.mem_image.mpr ⟨B0, hB0, ?_⟩⟩
          rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        · have hEq : t + 1 = dT it := by omega
          refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρT it.1),
            Finset.mem_image.mpr ⟨B0.image (τT it), (fT it).2.2 B0 hB0, ?_⟩⟩
          rw [Finset.image_image]
          ext y
          simp only [liftB, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk, pow_zero,
            Equiv.Perm.coe_one, id_eq, exists_eq_right]
          constructor
          · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
            refine ⟨a.1, ⟨a, ha, rfl⟩, ?_⟩
            change σ ((σ ^ t) a.1) = (σ ^ dT it) a.1
            rw [← hEq, pow_succ', Equiv.Perm.mul_apply]
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            refine ⟨τT it a, ⟨a, ha, rfl⟩, ?_⟩
            change (σ ^ dT it) a.1 = σ ((σ ^ t) a.1)
            rw [← hEq, pow_succ', Equiv.Perm.mul_apply]
      · rcases Finset.mem_image.mp hBR with ⟨x, hx, rfl⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ x, ?_, by rw [Finset.image_singleton]⟩)
        simp only [RestV, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨fun h => hx.1 (Finset.mem_filter.mp ((graphFix_parentSet hGfix x).mp
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2,
          fun h => hx.2.1 ((graphFix_isLeaf hGfix x).mp h), fun C hC hmem => ?_⟩
        have hC_inv : C.image (⇑(σ⁻¹)) ∈ bigTwinClasses G := by
          have h1 : C.image (⇑(σ ^ (orderOf σ - 1))) ∈ bigTwinClasses G := by
            have hpow : ∀ m, ∀ C' ∈ bigTwinClasses G, C'.image (⇑(σ ^ m)) ∈ bigTwinClasses G := by
              intro m C' hC'
              induction m with
              | zero => simpa using hC'
              | succ m ih =>
                have : C'.image (⇑(σ ^ (m + 1))) = (C'.image (⇑(σ ^ m))).image σ := by
                  rw [Finset.image_image]; congr 1; funext z; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
                rw [this]; exact graphFix_bigTwinClasses hGfix ih
            exact hpow _ C hC
          have hord : 1 ≤ orderOf σ := orderOf_pos σ
          have hinv_eq : σ ^ (orderOf σ - 1) = σ⁻¹ := by
            refine eq_inv_of_mul_eq_one_left ?_
            rw [← pow_succ, show orderOf σ - 1 + 1 = orderOf σ by omega, pow_orderOf_eq_one]
          exact hinv_eq ▸ h1
        exact hx.2.2 _ hC_inv (Finset.mem_image.mpr ⟨σ x, hmem, by simp⟩)
    -- Valid decoration + compatibility
    have hMsub : mkM fP ⊆ mkPt fP fT := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨ip, _, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨ip, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_insert_self _ _⟩⟩))
    have hMcard : ∀ B ∈ mkM fP, 2 ≤ B.card := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨ip, hip, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
      rw [Finset.card_image_of_injective _ (σ ^ t).injective,
        Finset.card_insert_of_notMem (fun h => hvP_not_mem_leaves ip ((fP ip).2.1 h))]
      have hne := (Finset.mem_filter.mp hip).2
      have := Finset.card_pos.mpr hne; omega
    have hMinv : ∀ B ∈ mkM fP, B.image σ ∈ mkM fP := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨ip, hip, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      have ht_lt : t < dP ip := Finset.mem_range.mp ht
      have hS_img_d : (fP ip).1.image (⇑(σ ^ dP ip)) = (fP ip).1 := by
        refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ (σ ^ dP ip).injective])
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (fP ip).2.2 x hx
      refine Finset.mem_biUnion.mpr ⟨ip, hip, ?_⟩
      by_cases hlast : t + 1 < dP ip
      · refine Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hlast, ?_⟩
        rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
      · have hEq : t + 1 = dP ip := by omega
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), ?_⟩
        rw [Finset.image_image]
        have hcomp : (⇑σ ∘ ⇑(σ ^ t)) = ⇑(σ ^ dP ip) := by
          funext x; change σ ((σ ^ t) x) = (σ ^ dP ip) x; rw [← hEq, pow_succ', Equiv.Perm.mul_apply]
        rw [hcomp]
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Finset.image_id, Finset.image_insert, hvP_fix, hS_img_d]
    have hRsub : mkR fP ⊆ (mkM fP).biUnion id := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨ip, hip, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨(insert (vP ip) (fP ip).1).image (⇑(σ ^ t)),
        Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩,
        Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
    have hRinv : ∀ x ∈ mkR fP, σ x ∈ mkR fP := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨ip, hip, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      have ht_lt : t < dP ip := Finset.mem_range.mp ht
      refine Finset.mem_biUnion.mpr ⟨ip, hip, ?_⟩
      by_cases hlast : t + 1 < dP ip
      · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hlast, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      · have hEq : t + 1 = dP ip := by omega
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), by
          rw [pow_zero, Equiv.Perm.coe_one, id_eq, ← Equiv.Perm.mul_apply, ← pow_succ', hEq, hvP_fix]⟩
    have hRcard1 : ∀ B ∈ mkM fP, (B ∩ mkR fP).card = 1 := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨ip, hip, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      refine Finset.card_eq_one.mpr ⟨(σ ^ t) (vP ip), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxB, hxR⟩
        rcases Finset.mem_biUnion.mp hxR with ⟨ip', _, h1'⟩
        rcases Finset.mem_image.mp h1' with ⟨t', ht', rfl⟩
        rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hyx.symm
        · have hmem : (σ ^ t') (vP ip') ∈ leavesOf G ((σ ^ t) (vP ip)) := by
            rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨y, (fP ip).2.1 hyS, hyx⟩
          exact absurd (Finset.mem_filter.mp hmem).2.2 (hvP_not_leaf ip' t')
      · rintro rfl
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
          Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩⟩
    have hCompatP : ∀ B ∈ mkM fP, ∀ v ∈ B ∩ mkR fP, v ∈ parentSet G ∧ B.erase v ⊆ leavesOf G v := by
      intro B hB v hv
      rcases Finset.mem_biUnion.mp hB with ⟨ip, hip, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      have hsing : ((insert (vP ip) (fP ip).1).image (⇑(σ ^ t))) ∩ mkR fP = {(σ ^ t) (vP ip)} := by
        have h1' := hRcard1 _ (Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩)
        have hmem : (σ ^ t) (vP ip) ∈ ((insert (vP ip) (fP ip).1).image (⇑(σ ^ t))) ∩ mkR fP :=
          Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
            Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩⟩
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1'
        have : (σ ^ t) (vP ip) = u := Finset.mem_singleton.mp (hu ▸ hmem)
        rw [hu, this]
      have hv_eq : v = (σ ^ t) (vP ip) := Finset.mem_singleton.mp (hsing ▸ hv)
      rw [hv_eq]
      refine ⟨by rw [← hvP_pow]; exact (eP.symm _).2, ?_⟩
      intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hwv, hwB⟩
      rcases Finset.mem_image.mp hwB with ⟨y, hy, rfl⟩
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact absurd rfl hwv
      · rw [← hleaves_pow]; exact Finset.mem_image_of_mem _ ((fP ip).2.1 hyS)
    have hCompatT : ∀ B ∈ mkPt fP fT, B ∉ mkM fP → 2 ≤ B.card → ∃ C ∈ bigTwinClasses G, B ⊆ C := by
      intro B hB hnotM hB2
      simp only [mkPt, Finset.mem_union] at hB
      rcases hB with (hBP | hBT) | hBR
      · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · by_cases hne : (fP ip).1.Nonempty
          · exact absurd (Finset.mem_biUnion.mpr ⟨ip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
              Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩) hnotM
          · have hem : (fP ip).1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            rw [hem] at hB2
            simp only [Finset.image_insert, Finset.image_empty] at hB2
            rw [Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty] at hB2
            omega
        · rcases Finset.mem_image.mp h3 with ⟨w, _, rfl⟩
          rw [Finset.card_singleton] at hB2; omega
      · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
        rcases Finset.mem_image.mp h2 with ⟨B0, _, rfl⟩
        refine ⟨(CT it).image (⇑(σ ^ t)), by rw [← hCT_pow]; exact (eT.symm _).2, ?_⟩
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_map.mp hx with ⟨z, _, rfl⟩
        exact Finset.mem_image_of_mem _ z.2
      · rcases Finset.mem_image.mp hBR with ⟨x, _, rfl⟩
        rw [Finset.card_singleton] at hB2; omega
    exact ⟨⟨hPart, hInv⟩, ⟨hMsub, hMcard, hMinv, hRsub, hRcard1, hRinv⟩, hCompatP, hCompatT⟩
  -- Bijection and weight factorization
  have hprod_sum :
      (∑ fP : (∀ ip : cycleReps ρP, ChoiceP ip), ∏ ip : cycleReps ρP, wtP ip (fP ip)) *
      (∑ fT : (∀ it : cycleReps ρT, ChoiceT it), ∏ it : cycleReps ρT, wtT it (fT it)) =
      ∑ q : (∀ ip : cycleReps ρP, ChoiceP ip) × (∀ it : cycleReps ρT, ChoiceT it),
        (∏ ip : cycleReps ρP, wtP ip (q.1 ip)) * (∏ it : cycleReps ρT, wtT it (q.2 it)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [← hprod_eval, hprod_sum]
  symm
  refine Finset.sum_nbij (fun q =>
    ⟨(mkPt q.1 q.2, mkM q.1, mkR q.1), (mem_compatDecFinset G σ _).mpr (hmkCompat q.1 q.2)⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_attach _ _
  · intro ⟨fP1, fT1⟩ _ ⟨fP2, fT2⟩ _ hEq
    have hPt_eq : mkPt fP1 fT1 = mkPt fP2 fT2 := congr_arg (fun t => t.1.1) hEq
    refine Prod.ext (funext fun ip => Subtype.ext ?_) (funext fun it => Subtype.ext ?_)
    · have hB1 : insert (vP ip) (fP1 ip).1 ∈ mkPt fP1 fT1 := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ip, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), Finset.mem_insert.mpr (Or.inl ?_)⟩⟩))
        simp
      have hB2 : insert (vP ip) (fP2 ip).1 ∈ mkPt fP2 fT2 := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ip, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), Finset.mem_insert.mpr (Or.inl ?_)⟩⟩))
        simp
      have hPart2 := (hmkCompat fP2 fT2).1.1
      have hB_eq : insert (vP ip) (fP1 ip).1 = insert (vP ip) (fP2 ip).1 := by
        have hb1 := blockOf_eq_of_mem _ hPart2 (B := ⟨insert (vP ip) (fP1 ip).1, hPt_eq ▸ hB1⟩) (Finset.mem_insert_self _ _)
        have hb2 := blockOf_eq_of_mem _ hPart2 (B := ⟨insert (vP ip) (fP2 ip).1, hB2⟩) (Finset.mem_insert_self _ _)
        exact congr_arg Subtype.val (hb1.symm.trans hb2)
      have h1 : (insert (vP ip) (fP1 ip).1).erase (vP ip) = (fP1 ip).1 :=
        Finset.erase_insert (fun h => hvP_not_mem_leaves ip ((fP1 ip).2.1 h))
      have h2 : (insert (vP ip) (fP2 ip).1).erase (vP ip) = (fP2 ip).1 :=
        Finset.erase_insert (fun h => hvP_not_mem_leaves ip ((fP2 ip).2.1 h))
      rw [← h1, ← h2, hB_eq]
    · ext B
      have hiff : ∀ (fP : ∀ ip : cycleReps ρP, ChoiceP ip) (fT : ∀ it : cycleReps ρT, ChoiceT it),
          B ∈ (fT it).1 ↔ liftB B ∈ mkPt fP fT := by
        intro fP fT
        constructor
        · intro hB
          refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨it, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρT it.1),
              Finset.mem_image.mpr ⟨B, hB, by simp⟩⟩⟩))
        · intro hmem
          simp only [mkPt, Finset.mem_union] at hmem
          rcases hmem with (hBP | hBT) | hBR
          · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
            rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
            have hne_B : (liftB B).Nonempty := by
              rcases Finset.mem_insert.mp h2 with hEq | h3
              · rw [hEq]; exact ⟨(σ ^ t) (vP ip), Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
              · rcases Finset.mem_image.mp h3 with ⟨w, _, hEq⟩; rw [← hEq]; exact Finset.singleton_nonempty _
            rcases hne_B with ⟨x, hx⟩
            rcases Finset.mem_map.mp hx with ⟨z, _, rfl⟩
            have hdisj := bigTwinClass_disjoint_leaf_parent hn G hGconn (hCT_mem it) z.2
            rcases Finset.mem_insert.mp h2 with hEq | h3
            · rw [hEq] at hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, hyz⟩
              change (σ ^ t) y = z.1 at hyz
              rcases Finset.mem_insert.mp hy with rfl | hyS
              · have hp : z.1 ∈ parentSet G := by rw [← hyz, ← hvP_pow]; exact (eP.symm _).2
                exact absurd (Finset.mem_filter.mp hp).2 hdisj.2
              · have hmemL : z.1 ∈ leavesOf G ((σ ^ t) (vP ip)) := by
                  rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨y, (fP ip).2.1 hyS, hyz⟩
                exact absurd (Finset.mem_filter.mp hmemL).2.2 hdisj.1
            · rcases Finset.mem_image.mp h3 with ⟨w, hw, hEq⟩
              rw [← hEq] at hx
              have hmemL : z.1 ∈ leavesOf G ((σ ^ t) (vP ip)) := by
                rw [← hleaves_pow]; exact Finset.mem_image.mpr ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_singleton.mp hx).symm⟩
              exact absurd (Finset.mem_filter.mp hmemL).2.2 hdisj.1
          · rcases Finset.mem_biUnion.mp hBT with ⟨it', _, h1⟩
            rcases Finset.mem_biUnion.mp h1 with ⟨t', ht', h2⟩
            rcases Finset.mem_image.mp h2 with ⟨B', hB', hBeq⟩
            obtain ⟨z', hz'⟩ := (fT it').2.1.1 B' hB'
            have hz'_mem : (σ ^ t') z'.1 ∈ liftB B := hBeq ▸ Finset.mem_image_of_mem _ (Finset.mem_map.mpr ⟨z', hz', rfl⟩)
            rcases Finset.mem_map.mp hz'_mem with ⟨z, _, hze⟩
            have hboth : it' = it ∧ t' = 0 := by
              by_contra hne
              have hne' : it' ≠ it ∨ t' ≠ 0 := by
                by_contra h1; push Not at h1; exact hne h1
              have hdisj := hDomT_disj it' it t' 0 (Finset.mem_range.mp ht') (cycleLen_pos ρT it.1) hne'
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_image.mpr ⟨z'.1, z'.2, hze.symm⟩)
                (Finset.mem_image.mpr ⟨z.1, z.2, by simp⟩)
            rcases hboth with ⟨rfl, rfl⟩
            simp only [pow_zero, Equiv.Perm.coe_one, Finset.image_id] at hBeq
            have hBB' : B' = B := Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hBeq
            exact hBB' ▸ hB'
          · rcases Finset.mem_image.mp hBR with ⟨x, hx, hEq⟩
            have hx_in : x ∈ liftB B := hEq ▸ Finset.mem_singleton_self x
            rcases Finset.mem_map.mp hx_in with ⟨z, _, rfl⟩
            exact absurd z.2 ((Finset.mem_filter.mp hx).2.2.2 (CT it) (hCT_mem it))
      rw [hiff fP1 fT1, hPt_eq, ← hiff fP2 fT2]
  · intro t _
    rcases t with ⟨⟨Pt, M, Roots⟩, ht⟩
    have hCompat : IsCompatibleDec G σ Pt M Roots := (mem_compatDecFinset G σ (Pt, M, Roots)).mp ht
    have hPt : IsInvPartition σ Pt := hCompat.1
    have hDec : IsValidDec σ Pt M Roots := hCompat.2.1
    -- Extract fP and fT from (Pt, M, Roots)
    let fP : ∀ ip : cycleReps ρP, ChoiceP ip := fun ip =>
      let B := blockOf Pt hPt.1 (vP ip)
      ⟨B.1.erase (vP ip), by
        have hvB : vP ip ∈ B.1 := mem_blockOf Pt hPt.1 (vP ip)
        by_cases hBM : B.1 ∈ M
        · have hvR : vP ip ∈ Roots := by
            set r := rootOfBlock hDec hBM
            have hr_inter : r ∈ B.1 ∩ Roots := Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hBM, rootOfBlock_mem_roots hDec hBM⟩
            have hsub := (hCompat.2.2.1 B.1 hBM r hr_inter).2
            by_contra hnotR
            have hvr : vP ip ≠ r := fun h => hnotR (h ▸ rootOfBlock_mem_roots hDec hBM)
            have hvL : isLeaf G (vP ip) := (Finset.mem_filter.mp (hsub (Finset.mem_erase.mpr ⟨hvr, hvB⟩))).2.2
            exact not_leaf_and_parent hn G hGconn hvL (Finset.mem_filter.mp (hvP_mem ip)).2
          have hv_inter : vP ip ∈ B.1 ∩ Roots := Finset.mem_inter.mpr ⟨hvB, hvR⟩
          refine ⟨(hCompat.2.2.1 B.1 hBM (vP ip) hv_inter).2, fun x hx => ?_⟩
          have hBfix : B.1.image (⇑(σ ^ dP ip)) = B.1 := by
            have h1 : (partPerm σ Pt hPt ^ dP ip) B = B := by
              have hb1 := blockOf_eq_of_mem Pt hPt.1 (B := (partPerm σ Pt hPt ^ dP ip) B)
                (by rw [partPerm_pow_val]; exact Finset.mem_image.mpr ⟨vP ip, hvB, hvP_fix ip⟩)
              have hb2 := blockOf_eq_of_mem Pt hPt.1 (B := B) hvB
              exact hb1.symm.trans hb2
            rw [← partPerm_pow_val σ Pt hPt, h1]
          rcases Finset.mem_erase.mp hx with ⟨hxv, hxB⟩
          exact Finset.mem_erase.mpr ⟨fun h => hxv ((σ ^ dP ip).injective (h.trans (hvP_fix ip).symm)),
            hBfix ▸ Finset.mem_image_of_mem _ hxB⟩
        · have hBcard1 : B.1.card = 1 := by
            by_contra hne1
            have hpos := Finset.card_pos.mpr (hPt.1.1 B.1 B.2)
            obtain ⟨C, hCm, hBC⟩ := hCompat.2.2.2 B.1 B.2 hBM (by omega)
            exact (bigTwinClass_disjoint_leaf_parent hn G hGconn hCm (hBC hvB)).2 (Finset.mem_filter.mp (hvP_mem ip)).2
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hBcard1
          have huv : vP ip = u := Finset.mem_singleton.mp (hu ▸ hvB)
          have her : B.1.erase (vP ip) = ∅ := by rw [hu, ← huv, Finset.erase_singleton]
          rw [her]
          exact ⟨Finset.empty_subset _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩⟩
    let pullB : ∀ (it : cycleReps ρT), Finset (Fin n) → Finset (CT it) :=
      fun it B => Finset.univ.filter (fun z : CT it => z.1 ∈ B)
    let fT : ∀ it : cycleReps ρT, ChoiceT it := fun it =>
      ⟨(Pt.filter (fun B => B ⊆ CT it)).image (pullB it), by
        have hB_in_C : ∀ x ∈ CT it, (blockOf Pt hPt.1 x).1 ⊆ CT it := by
          intro x hxC
          set B := blockOf Pt hPt.1 x
          have hxB : x ∈ B.1 := mem_blockOf Pt hPt.1 x
          have hnotM : B.1 ∉ M := by
            intro hBM
            set r := rootOfBlock hDec hBM
            have hr_inter : r ∈ B.1 ∩ Roots := Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hBM, rootOfBlock_mem_roots hDec hBM⟩
            have hdisj := bigTwinClass_disjoint_leaf_parent hn G hGconn (hCT_mem it) hxC
            by_cases hxr : x = r
            · exact hdisj.2 (Finset.mem_filter.mp (hxr ▸ (hCompat.2.2.1 B.1 hBM r hr_inter).1)).2
            · exact hdisj.1 (Finset.mem_filter.mp ((hCompat.2.2.1 B.1 hBM r hr_inter).2 (Finset.mem_erase.mpr ⟨hxr, hxB⟩))).2.2
          by_cases hB2 : 2 ≤ B.1.card
          · obtain ⟨C', hC'm, hBC'⟩ := hCompat.2.2.2 B.1 B.2 hnotM hB2
            have hEq : C' = CT it := by
              by_contra hne
              exact Finset.disjoint_left.mp (bigTwinClasses_disjoint G hC'm (hCT_mem it) hne) (hBC' hxB) hxC
            exact hEq ▸ hBC'
          · have hB1 : B.1.card = 1 := by have := Finset.card_pos.mpr (hPt.1.1 B.1 B.2); omega
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hB1
            have hxu : x = u := Finset.mem_singleton.mp (hu ▸ hxB)
            intro y hy; rw [hu] at hy; rw [Finset.mem_singleton.mp hy, ← hxu]; exact hxC
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro B0 hB0
          rcases Finset.mem_image.mp hB0 with ⟨B, hB, rfl⟩
          rcases Finset.mem_filter.mp hB with ⟨hBPt, hBC⟩
          obtain ⟨x, hxB⟩ := hPt.1.1 B hBPt
          exact ⟨⟨x, hBC hxB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩⟩
        · intro B1 h1 B2 h2 hne
          rcases Finset.mem_image.mp h1 with ⟨A1, hA1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨A2, hA2, rfl⟩
          change Disjoint (pullB it A1) (pullB it A2)
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have h1' := (Finset.mem_filter.mp hz1).2
          have h2' := (Finset.mem_filter.mp hz2).2
          have hAeq : A1 = A2 := by
            by_contra hAne
            exact Finset.disjoint_left.mp (hPt.1.2.1 (Finset.mem_filter.mp hA1).1 (Finset.mem_filter.mp hA2).1 hAne) h1' h2'
          exact hne (congr_arg (pullB it) hAeq)
        · ext z
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, id_eq, Finset.mem_univ, iff_true]
          exact ⟨pullB it (blockOf Pt hPt.1 z.1).1, ⟨(blockOf Pt hPt.1 z.1).1, ⟨(blockOf Pt hPt.1 z.1).2, hB_in_C z.1 z.2⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_blockOf Pt hPt.1 z.1⟩⟩
        · intro B0 hB0
          rcases Finset.mem_image.mp hB0 with ⟨B, hB, rfl⟩
          rcases Finset.mem_filter.mp hB with ⟨hBPt, hBC⟩
          have hBimgPt : B.image (⇑(σ ^ dT it)) ∈ Pt := by
            have := ((partPerm σ Pt hPt ^ dT it) ⟨B, hBPt⟩).2
            rw [partPerm_pow_val] at this; exact this
          have hBimgC : B.image (⇑(σ ^ dT it)) ⊆ CT it := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hCT_inv it x (hBC hx)
          refine Finset.mem_image.mpr ⟨B.image (⇑(σ ^ dT it)), Finset.mem_filter.mpr ⟨hBimgPt, hBimgC⟩, ?_⟩
          ext z
          simp only [pullB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hxB, hxz⟩
            exact ⟨⟨x, hBC hxB⟩, hxB, Subtype.ext hxz⟩
          · rintro ⟨w, hwB, hwz⟩
            exact ⟨w.1, hwB, congr_arg Subtype.val hwz⟩⟩
    refine ⟨(fP, fT), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    -- Prove mkPt fP fT = Pt, mkM fP = M, mkR fP = Roots
    have hPt_eq : mkPt fP fT = Pt := by
      have hsub : mkPt fP fT ⊆ Pt := by
        intro B hB
        simp only [mkPt, Finset.mem_union] at hB
        rcases hB with (hBP | hBT) | hBR
        · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
          rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
          rcases Finset.mem_insert.mp h2 with rfl | h3
          · have hins : insert (vP ip) (fP ip).1 = (blockOf Pt hPt.1 (vP ip)).1 :=
              Finset.insert_erase (mem_blockOf Pt hPt.1 (vP ip))
            rw [hins, ← partPerm_pow_val σ Pt hPt t]
            exact ((partPerm σ Pt hPt ^ t) (blockOf Pt hPt.1 (vP ip))).2
          · rcases Finset.mem_image.mp h3 with ⟨w, hw, rfl⟩
            have hwL : (σ ^ t) w ∈ leavesOf G ((σ ^ t) (vP ip)) := by
              rw [← hleaves_pow]; exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hw).1
            have hw_leaf : isLeaf G ((σ ^ t) w) := (Finset.mem_filter.mp hwL).2.2
            set Bw := blockOf Pt hPt.1 ((σ ^ t) w)
            have hBw_sing : Bw.1 = {(σ ^ t) w} := by
              by_cases hM : Bw.1 ∈ M
              · set r := rootOfBlock hDec hM
                have hr_inter : r ∈ Bw.1 ∩ Roots := Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hM, rootOfBlock_mem_roots hDec hM⟩
                have hr_par : r ∈ parentSet G := (hCompat.2.2.1 Bw.1 hM r hr_inter).1
                have hne_r : (σ ^ t) w ≠ r := fun h => not_leaf_and_parent hn G hGconn hw_leaf (Finset.mem_filter.mp (h ▸ hr_par)).2
                have hadj_r : G.Adj r ((σ ^ t) w) := (Finset.mem_filter.mp ((hCompat.2.2.1 Bw.1 hM r hr_inter).2 (Finset.mem_erase.mpr ⟨hne_r, mem_blockOf Pt hPt.1 _⟩))).2.1
                have hr_eq : r = (σ ^ t) (vP ip) := isLeaf_unique_neighbor G hw_leaf hadj_r (Finset.mem_filter.mp hwL).2.1
                have hBw_eq : Bw = (partPerm σ Pt hPt ^ t) (blockOf Pt hPt.1 (vP ip)) := by
                  have hr_mem : r ∈ Bw.1 := rootOfBlock_mem_block hDec hM
                  have h1' := blockOf_eq_of_mem Pt hPt.1 (B := Bw) (hr_eq ▸ hr_mem)
                  have h2' := blockOf_eq_of_mem Pt hPt.1 (B := (partPerm σ Pt hPt ^ t) (blockOf Pt hPt.1 (vP ip)))
                    (by rw [partPerm_pow_val]; exact Finset.mem_image_of_mem _ (mem_blockOf Pt hPt.1 (vP ip)))
                  exact h1'.symm.trans h2'
                have hw_in : (σ ^ t) w ∈ (blockOf Pt hPt.1 (vP ip)).1.image (⇑(σ ^ t)) := by
                  rw [← partPerm_pow_val σ Pt hPt t, ← hBw_eq]; exact mem_blockOf Pt hPt.1 _
                rcases Finset.mem_image.mp hw_in with ⟨z, hz, hzw⟩
                have hzw' : z = w := (σ ^ t).injective hzw
                have hwn : w ≠ vP ip := fun h => hvP_not_mem_leaves ip (h ▸ (Finset.mem_sdiff.mp hw).1)
                exact absurd (Finset.mem_erase.mpr ⟨hwn, hzw' ▸ hz⟩) (Finset.mem_sdiff.mp hw).2
              · by_cases hBw2 : 2 ≤ Bw.1.card
                · obtain ⟨C, hCm, hBC⟩ := hCompat.2.2.2 Bw.1 Bw.2 hM hBw2
                  exact absurd hw_leaf (bigTwinClass_disjoint_leaf_parent hn G hGconn hCm (hBC (mem_blockOf Pt hPt.1 _))).1
                · have hBw1 : Bw.1.card = 1 := by have := Finset.card_pos.mpr (hPt.1.1 Bw.1 Bw.2); omega
                  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hBw1
                  have : (σ ^ t) w = u := Finset.mem_singleton.mp (hu ▸ mem_blockOf Pt hPt.1 _)
                  rw [hu, this]
            exact hBw_sing ▸ Bw.2
        · rcases Finset.mem_biUnion.mp hBT with ⟨it, _, h1⟩
          rcases Finset.mem_biUnion.mp h1 with ⟨t, _, h2⟩
          rcases Finset.mem_image.mp h2 with ⟨B0, hB0, rfl⟩
          rcases Finset.mem_image.mp hB0 with ⟨B', hB', rfl⟩
          rcases Finset.mem_filter.mp hB' with ⟨hB'Pt, hB'C⟩
          have hlift_eq : liftB (pullB it B') = B' := by
            ext x
            simp only [liftB, pullB, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨⟨x, hB'C hx⟩, hx, rfl⟩⟩
          rw [hlift_eq]
          have := ((partPerm σ Pt hPt ^ t) ⟨B', hB'Pt⟩).2
          rw [partPerm_pow_val] at this
          exact this
        · rcases Finset.mem_image.mp hBR with ⟨x, hx, rfl⟩
          simp only [RestV, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          set Bx := blockOf Pt hPt.1 x
          have hBx_sing : Bx.1 = {x} := by
            have hnotM : Bx.1 ∉ M := by
              intro hBM
              set r := rootOfBlock hDec hBM
              have hr_inter : r ∈ Bx.1 ∩ Roots := Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hBM, rootOfBlock_mem_roots hDec hBM⟩
              by_cases hxr : x = r
              · exact hx.1 (Finset.mem_filter.mp (hxr ▸ (hCompat.2.2.1 Bx.1 hBM r hr_inter).1)).2
              · exact hx.2.1 (Finset.mem_filter.mp ((hCompat.2.2.1 Bx.1 hBM r hr_inter).2 (Finset.mem_erase.mpr ⟨hxr, mem_blockOf Pt hPt.1 x⟩))).2.2
            by_cases h2 : 2 ≤ Bx.1.card
            · obtain ⟨C, hCm, hBC⟩ := hCompat.2.2.2 Bx.1 Bx.2 hnotM h2
              exact absurd (hBC (mem_blockOf Pt hPt.1 x)) (hx.2.2 C hCm)
            · have h1 : Bx.1.card = 1 := by have := Finset.card_pos.mpr (hPt.1.1 Bx.1 Bx.2); omega
              obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
              have : x = u := Finset.mem_singleton.mp (hu ▸ mem_blockOf Pt hPt.1 x)
              rw [hu, this]
          exact hBx_sing ▸ Bx.2
      refine Finset.Subset.antisymm hsub (fun B hBPt => ?_)
      obtain ⟨x, hxB⟩ := hPt.1.1 B hBPt
      have hPart1 := (hmkCompat fP fT).1.1
      set B1 := blockOf (mkPt fP fT) hPart1 x
      have hB1Pt : B1.1 ∈ Pt := hsub B1.2
      have hEq : B1.1 = B := by
        have hb1 := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B1.1, hB1Pt⟩) (mem_blockOf (mkPt fP fT) hPart1 x)
        have hb2 := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hBPt⟩) hxB
        exact congr_arg Subtype.val (hb1.symm.trans hb2)
      exact hEq ▸ B1.2
    have hM_eq : mkM fP = M := by
      ext B
      constructor
      · intro hB
        rcases Finset.mem_biUnion.mp hB with ⟨ip, hip, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        have hins : insert (vP ip) (fP ip).1 = (blockOf Pt hPt.1 (vP ip)).1 :=
          Finset.insert_erase (mem_blockOf Pt hPt.1 (vP ip))
        have h2 : 2 ≤ (blockOf Pt hPt.1 (vP ip)).1.card := by
          rw [← hins, Finset.card_insert_of_notMem (fun h => hvP_not_mem_leaves ip ((fP ip).2.1 h))]
          have := Finset.card_pos.mpr (Finset.mem_filter.mp hip).2; omega
        have hBM0 : (blockOf Pt hPt.1 (vP ip)).1 ∈ M := by
          by_contra hnotM
          obtain ⟨C, hCm, hBC⟩ := hCompat.2.2.2 _ (blockOf Pt hPt.1 (vP ip)).2 hnotM h2
          exact (bigTwinClass_disjoint_leaf_parent hn G hGconn hCm (hBC (mem_blockOf Pt hPt.1 (vP ip)))).2
            (Finset.mem_filter.mp (hvP_mem ip)).2
        rw [hins]
        have hMpow : ∀ (m : ℕ) (B' : Finset (Fin n)), B' ∈ M → B'.image (⇑(σ ^ m)) ∈ M := by
          intro m B' hB'
          induction m with
          | zero => simpa using hB'
          | succ m ih =>
            have : B'.image (⇑(σ ^ (m + 1))) = (B'.image (⇑(σ ^ m))).image σ := by
              rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
            rw [this]; exact hDec.2.2.1 _ ih
        exact hMpow t _ hBM0
      · intro hBM
        set r := rootOfBlock hDec hBM
        have hr_inter : r ∈ B ∩ Roots := Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hBM, rootOfBlock_mem_roots hDec hBM⟩
        have hrP : r ∈ parentSet G := (hCompat.2.2.1 B hBM r hr_inter).1
        let p := (cycleCoordEquiv ρP).symm (eP ⟨r, hrP⟩)
        have hr_eq : (σ ^ p.2.1) (vP p.1) = r := by
          rw [← hvP_pow p.1 p.2.1]
          have ha : (ρP ^ p.2.1) p.1.1 = eP ⟨r, hrP⟩ := (cycleCoordEquiv ρP).apply_symm_apply _
          rw [ha, Equiv.symm_apply_apply]
        have hB_eq : (insert (vP p.1) (fP p.1).1).image (⇑(σ ^ p.2.1)) = B := by
          have hins : insert (vP p.1) (fP p.1).1 = (blockOf Pt hPt.1 (vP p.1)).1 :=
            Finset.insert_erase (mem_blockOf Pt hPt.1 (vP p.1))
          rw [hins, ← partPerm_pow_val σ Pt hPt p.2.1]
          have h1 := blockOf_eq_of_mem Pt hPt.1 (B := (partPerm σ Pt hPt ^ p.2.1) (blockOf Pt hPt.1 (vP p.1)))
            (by rw [partPerm_pow_val]; exact Finset.mem_image.mpr ⟨vP p.1, mem_blockOf Pt hPt.1 _, hr_eq⟩)
          have h2 := blockOf_eq_of_mem Pt hPt.1 (B := ⟨B, hDec.1 hBM⟩) (rootOfBlock_mem_block hDec hBM)
          exact congr_arg Subtype.val (h1.symm.trans h2)
        have hne : (fP p.1).1.Nonempty := by
          have h2 : 2 ≤ B.card := hDec.2.1 B hBM
          rw [← hB_eq, Finset.card_image_of_injective _ (σ ^ p.2.1).injective,
            Finset.card_insert_of_notMem (fun h => hvP_not_mem_leaves p.1 ((fP p.1).2.1 h))] at h2
          exact Finset.card_pos.mp (by omega)
        exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
          Finset.mem_image.mpr ⟨p.2.1, Finset.mem_range.mpr p.2.2, hB_eq⟩⟩
    have hR_eq : mkR fP = Roots := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp hx with ⟨ip, hip, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
        have hBM : (insert (vP ip) (fP ip).1).image (⇑(σ ^ t)) ∈ M := by
          rw [← hM_eq]; exact Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
        set r := rootOfBlock hDec hBM
        have hr_inter : r ∈ ((insert (vP ip) (fP ip).1).image (⇑(σ ^ t))) ∩ Roots :=
          Finset.mem_inter.mpr ⟨rootOfBlock_mem_block hDec hBM, rootOfBlock_mem_roots hDec hBM⟩
        by_cases heq : (σ ^ t) (vP ip) = r
        · exact heq ▸ rootOfBlock_mem_roots hDec hBM
        · have hmem : (σ ^ t) (vP ip) ∈ (((insert (vP ip) (fP ip).1).image (⇑(σ ^ t))).erase r) :=
            Finset.mem_erase.mpr ⟨heq, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
          exact absurd (Finset.mem_filter.mp ((hCompat.2.2.1 _ hBM r hr_inter).2 hmem)).2.2 (hvP_not_leaf ip t)
      · intro hxR
        rcases Finset.mem_biUnion.mp (hDec.2.2.2.1 hxR) with ⟨B, hBM, hxB⟩
        have hBM' : B ∈ mkM fP := hM_eq.symm ▸ hBM
        rcases Finset.mem_biUnion.mp hBM' with ⟨ip, hip, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨t, ht, hBeq⟩
        have hr_par : x ∈ parentSet G := (hCompat.2.2.1 B hBM x (Finset.mem_inter.mpr ⟨hxB, hxR⟩)).1
        rw [← hBeq] at hxB
        rcases Finset.mem_image.mp hxB with ⟨y, hy, rfl⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
        · have hmemL : (σ ^ t) y ∈ leavesOf G ((σ ^ t) (vP ip)) := by
            rw [← hleaves_pow]; exact Finset.mem_image_of_mem _ ((fP ip).2.1 hyS)
          exact absurd (Finset.mem_filter.mp hr_par).2 (not_leaf_and_parent hn G hGconn (Finset.mem_filter.mp hmemL).2.2)
    exact Subtype.ext (Prod.ext hPt_eq (Prod.ext hM_eq hR_eq))
  · -- Weight factorization: (∏ ip, wtP ip (fP ip)) * (∏ it, wtT it (fT it)) = decWeight ...
    intro ⟨fP, fT⟩ _
    set Pt := mkPt fP fT
    set M := mkM fP
    set Roots := mkR fP
    have hCompat := hmkCompat fP fT
    have hPt := hCompat.1
    have hDec := hCompat.2.1
    unfold decWeight
    set ePt := Fintype.equivFin Pt
    set ρPt := ePt.permCongr (partPerm σ Pt hPt)
    -- Split cycleReps ρPt into M-cycles, PtT-cycles, and remaining singleton cycles (all weight 1)
    let isMRep : Fin (Fintype.card Pt) → Prop := fun i => (ePt.symm i).1 ∈ M
    let isTRep : Fin (Fintype.card Pt) → Prop := fun i => (ePt.symm i).1 ∈ mkPtT fT
    have hdisj_MT : Disjoint ((cycleReps ρPt).filter isMRep) ((cycleReps ρPt).filter isTRep) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hM := (Finset.mem_filter.mp h1).2
      have hT := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_biUnion.mp hM with ⟨ip, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨t, _, hBeq⟩
      rcases Finset.mem_biUnion.mp hT with ⟨it, _, h2'⟩
      rcases Finset.mem_biUnion.mp h2' with ⟨t', _, h3'⟩
      rcases Finset.mem_image.mp h3' with ⟨B0, _, hBeq'⟩
      have hv_in : (σ ^ t) (vP ip) ∈ (liftB B0).image (⇑(σ ^ t')) :=
        hBeq'.symm ▸ hBeq ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
      rcases Finset.mem_image.mp hv_in with ⟨x, hx, hxv⟩
      rcases Finset.mem_map.mp hx with ⟨z, _, rfl⟩
      have hCm : (CT it).image (⇑(σ ^ t')) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
      have hp : (σ ^ t) (vP ip) ∈ parentSet G := by rw [← hvP_pow]; exact (eP.symm _).2
      exact (bigTwinClass_disjoint_leaf_parent hn G hGconn hCm (Finset.mem_image.mpr ⟨z.1, z.2, hxv⟩)).2
        (Finset.mem_filter.mp hp).2
    have hrest_one : ∀ i ∈ (cycleReps ρPt).filter (fun i => ¬ isMRep i ∧ ¬ isTRep i),
        decFactor a b σ Pt hPt M Roots hDec (ePt.symm i) = 1 := by
      intro i hi
      have hnotM : (ePt.symm i).1 ∉ M := (Finset.mem_filter.mp hi).2.1
      have hnotT : (ePt.symm i).1 ∉ mkPtT fT := (Finset.mem_filter.mp hi).2.2
      unfold decFactor
      rw [dif_neg hnotM]
      have hcard1 : Fintype.card (ePt.symm i).1 = 1 := by
        rw [Fintype.card_coe]
        have hmem := (ePt.symm i).2
        simp only [Pt, mkPt, Finset.mem_union] at hmem
        rcases hmem with (hBP | hBT) | hBR
        · rcases Finset.mem_biUnion.mp hBP with ⟨ip, _, h1⟩
          rcases Finset.mem_biUnion.mp h1 with ⟨t, ht, h2⟩
          rcases Finset.mem_insert.mp h2 with hEq | h3
          · by_cases hne : (fP ip).1.Nonempty
            · exact absurd (hEq ▸ Finset.mem_biUnion.mpr ⟨ip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
                Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩) hnotM
            · rw [hEq, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_insert, Finset.image_empty,
                Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
          · rcases Finset.mem_image.mp h3 with ⟨w, _, hEq⟩
            rw [← hEq, Finset.card_singleton]
        · exact absurd hBT hnotT
        · rcases Finset.mem_image.mp hBR with ⟨x, _, hEq⟩
          rw [← hEq, Finset.card_singleton]
      exact evalW_wT_card_one hcard1 b _
    have hsplit_prod :
        ∏ i ∈ cycleReps ρPt, decFactor a b σ Pt hPt M Roots hDec (ePt.symm i) =
        (∏ i ∈ (cycleReps ρPt).filter isMRep, decFactor a b σ Pt hPt M Roots hDec (ePt.symm i)) *
        (∏ i ∈ (cycleReps ρPt).filter isTRep, decFactor a b σ Pt hPt M Roots hDec (ePt.symm i)) := by
      have hunion : (cycleReps ρPt) =
          ((cycleReps ρPt).filter isMRep ∪ (cycleReps ρPt).filter isTRep) ∪
          (cycleReps ρPt).filter (fun i => ¬ isMRep i ∧ ¬ isTRep i) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hi
          by_cases hM : isMRep i
          · exact Or.inl (Or.inl ⟨hi, hM⟩)
          · by_cases hT : isTRep i
            · exact Or.inl (Or.inr ⟨hi, hT⟩)
            · exact Or.inr ⟨hi, hM, hT⟩
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      have hdisj2 : Disjoint ((cycleReps ρPt).filter isMRep ∪ (cycleReps ρPt).filter isTRep)
          ((cycleReps ρPt).filter (fun i => ¬ isMRep i ∧ ¬ isTRep i)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1' | h1'
        · exact h2.2.1 h1'.2
        · exact h2.2.2 h1'.2
      conv_lhs => rw [hunion]
      rw [Finset.prod_union hdisj2, Finset.prod_union hdisj_MT, Finset.prod_eq_one hrest_one, mul_one]
    rw [hsplit_prod]
    refine congr_arg₂ (· * ·) ?_ ?_
    · -- Part A: ∏ ip, wtP ip (fP ip) = ∏ i ∈ (cycleReps ρPt).filter isMRep, decFactor ...
      have hwt_empty : ∀ ip : cycleReps ρP, ¬ (fP ip).1.Nonempty → wtP ip (fP ip) = 1 := by
        intro ip hnot
        have hemp : (fP ip).1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
        unfold wtP
        rw [hemp]
        have hfilt : (∅ : Finset (Fin n)).powerset.filter
            (fun R => (∀ x ∈ R, (σ ^ dP ip) x ∈ R) ∧ R.card ≤ a) = {∅} := by
          ext R
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, fun x hx => by rw [h] at hx; exact absurd hx (Finset.notMem_empty _),
            by rw [h, Finset.card_empty]; omega⟩⟩
        rw [hfilt, Finset.sum_singleton, Finset.empty_sdiff, signOn_empty]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ip : cycleReps ρP => (fP ip).1.Nonempty),
        Finset.prod_eq_one (fun ip hip => hwt_empty ip (Finset.mem_filter.mp hip).2), mul_one]
      have hB0_mem : ∀ ip : cycleReps ρP, insert (vP ip) (fP ip).1 ∈ Pt := fun ip =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ip, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1),
            Finset.mem_insert.mpr (Or.inl (by simp))⟩⟩))
      let φP : cycleReps ρP → Fin (Fintype.card Pt) := fun ip =>
        (exists_unique_cycleRep ρPt (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩)).choose
      have hsc_ePt : ∀ B1 B2 : Pt, ρPt.SameCycle (ePt B1) (ePt B2) ↔ (partPerm σ Pt hPt).SameCycle B1 B2 := by
        have hzpow : ∀ (B1 : Pt) (z : ℤ), (ρPt ^ z) (ePt B1) = ePt (((partPerm σ Pt hPt) ^ z) B1) := by
          intro B1 z
          cases z with
          | ofNat m => simp [ρPt, permCongr_pow, Equiv.permCongr_apply]
          | negSucc m =>
            have hinv : ρPt⁻¹ = ePt.permCongr (partPerm σ Pt hPt)⁻¹ :=
              inv_eq_of_mul_eq_one_right (by refine Equiv.ext fun x => ?_; simp [ρPt, Equiv.permCongr_apply])
            simp [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, Equiv.permCongr_apply]
        intro B1 B2
        constructor
        · rintro ⟨z, hz⟩; exact ⟨z, ePt.injective (by rw [← hzpow]; exact hz)⟩
        · rintro ⟨z, hz⟩; exact ⟨z, by rw [hzpow, hz]⟩
      refine Finset.prod_nbij φP ?_ ?_ ?_ ?_
      · intro ip hip
        have hspec := (exists_unique_cycleRep ρPt (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩)).choose_spec.1
        refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
        have hsc_ρ : ρPt.SameCycle (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩) (φP ip) := hspec.2.symm
        rw [← Equiv.apply_symm_apply ePt (φP ip)] at hsc_ρ
        have hsc_p : (partPerm σ Pt hPt).SameCycle ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩ (ePt.symm (φP ip)) :=
          (hsc_ePt _ _).mp hsc_ρ
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := partPerm σ Pt hPt) hsc_p
        have hBM0 : insert (vP ip) (fP ip).1 ∈ M :=
          Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), by simp⟩⟩
        have hMpow : ∀ (r : ℕ) (B' : Finset (Fin n)), B' ∈ M → B'.image (⇑(σ ^ r)) ∈ M := by
          intro r B' hB'
          induction r with
          | zero => simpa using hB'
          | succ r ih =>
            have : B'.image (⇑(σ ^ (r + 1))) = (B'.image (⇑(σ ^ r))).image σ := by
              rw [Finset.image_image]; congr 1; funext x; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
            rw [this]; exact hDec.2.2.1 _ ih
        change (ePt.symm (φP ip)).1 ∈ M
        rw [← hm, partPerm_pow_val]
        exact hMpow m _ hBM0
      · intro ip1 h1 ip2 h2 hEq
        have h1' := (exists_unique_cycleRep ρPt (ePt ⟨insert (vP ip1) (fP ip1).1, hB0_mem ip1⟩)).choose_spec.1.2
        have h2' := (exists_unique_cycleRep ρPt (ePt ⟨insert (vP ip2) (fP ip2).1, hB0_mem ip2⟩)).choose_spec.1.2
        rw [show (exists_unique_cycleRep ρPt _).choose = φP ip1 from rfl, hEq] at h1'
        have hsc_p := (hsc_ePt _ _).mp (h1'.symm.trans h2')
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := partPerm σ Pt hPt) hsc_p
        have himg : (insert (vP ip1) (fP ip1).1).image (⇑(σ ^ m)) = insert (vP ip2) (fP ip2).1 := by
          rw [← partPerm_pow_val σ Pt hPt m ⟨insert (vP ip1) (fP ip1).1, hB0_mem ip1⟩, hm]
        have hv1_in : (σ ^ m) (vP ip1) ∈ insert (vP ip2) (fP ip2).1 :=
          himg ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp hv1_in with hveq | hvS
        · have hsc_P : ρP.SameCycle ip1.1 ip2.1 := ⟨(m : ℤ), by
            rw [zpow_natCast]
            apply eP.symm.injective; apply Subtype.ext; rw [hvP_pow]; exact hveq⟩
          obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρP ip2.1
          exact Subtype.ext ((huniq ip1.1 ⟨ip1.2, hsc_P⟩).trans
            (huniq ip2.1 ⟨ip2.2, Equiv.Perm.SameCycle.refl ρP ip2.1⟩).symm)
        · exact absurd (Finset.mem_filter.mp ((fP ip2).2.1 hvS)).2.2 (hvP_not_leaf ip1 m)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter] at hj
        rcases Finset.mem_biUnion.mp hj.2 with ⟨ip, hip, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨t, _, hBeq⟩
        refine ⟨ip, Finset.mem_coe.mpr hip, ?_⟩
        have hsc_p : (partPerm σ Pt hPt).SameCycle ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩ (ePt.symm j) :=
          ⟨(t : ℤ), by rw [zpow_natCast]; apply Subtype.ext; rw [partPerm_pow_val]; exact hBeq⟩
        have hsc_ρ : ρPt.SameCycle (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩) j := by
          have := (hsc_ePt _ _).mpr hsc_p; simpa using this
        obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρPt (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩)
        have hφ := (exists_unique_cycleRep ρPt (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩)).choose_spec.1
        exact (huniq (φP ip) hφ).trans (huniq j ⟨hj.1, hsc_ρ.symm⟩).symm
      · intro ip hip
        have hspec := (exists_unique_cycleRep ρPt (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩)).choose_spec.1
        have hsc_ρ : ρPt.SameCycle (ePt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩) (φP ip) := hspec.2.symm
        rw [← Equiv.apply_symm_apply ePt (φP ip)] at hsc_ρ
        have hsc_p : (partPerm σ Pt hPt).SameCycle ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩ (ePt.symm (φP ip)) :=
          (hsc_ePt _ _).mp hsc_ρ
        rw [decFactor_sameCycle a b σ Pt hPt M Roots hDec hsc_p]
        have hBM0 : insert (vP ip) (fP ip).1 ∈ M :=
          Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), by simp⟩⟩
        unfold decFactor
        rw [dif_pos hBM0]
        -- Cycle length of insert (vP ip) (fP ip).1 equals dP ip
        have hcl_eq : partCycleLen σ Pt hPt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩ = dP ip := by
          have hper_iff : ∀ m : ℕ, Function.IsPeriodicPt (⇑(partPerm σ Pt hPt)) m ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩ ↔
              Function.IsPeriodicPt (⇑ρP) m ip.1 := by
            intro m
            simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
            constructor
            · intro h
              have himg : (insert (vP ip) (fP ip).1).image (⇑(σ ^ m)) = insert (vP ip) (fP ip).1 := by
                rw [← partPerm_pow_val σ Pt hPt m ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩, h]
              have hv_in : (σ ^ m) (vP ip) ∈ insert (vP ip) (fP ip).1 :=
                himg ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
              rcases Finset.mem_insert.mp hv_in with hveq | hvS
              · apply eP.symm.injective; apply Subtype.ext; rw [hvP_pow]; exact hveq
              · exact absurd (Finset.mem_filter.mp ((fP ip).2.1 hvS)).2.2 (hvP_not_leaf ip m)
            · intro h
              have hdvd : dP ip ∣ m := by
                dsimp only [dP]
                rw [cycleLen_eq_minimalPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
                rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact h
              rcases hdvd with ⟨q, rfl⟩
              clear h
              have hS_img_d : (fP ip).1.image (⇑(σ ^ dP ip)) = (fP ip).1 := by
                refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ (σ ^ dP ip).injective])
                rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (fP ip).2.2 x hx
              apply Subtype.ext
              rw [partPerm_pow_val]
              induction q with
              | zero => simp
              | succ q ih =>
                rw [Nat.mul_succ, pow_add]
                have : (insert (vP ip) (fP ip).1).image (⇑(σ ^ (dP ip * q) * σ ^ dP ip)) =
                    ((insert (vP ip) (fP ip).1).image (⇑(σ ^ dP ip))).image (⇑(σ ^ (dP ip * q))) := by
                  rw [Finset.image_image]; rfl
                rw [this, Finset.image_insert, hvP_fix, hS_img_d, ih]
          trans (Function.minimalPeriod (⇑ρP) ip.1)
          · rw [partCycleLen]
            have hpos1 := partCycleLen_pos σ Pt hPt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩
            have hpos2 : 0 < Function.minimalPeriod (⇑ρP) ip.1 := by
              rw [← cycleLen_eq_minimalPeriod]; exact cycleLen_pos ρP ip.1
            exact le_antisymm
              (((hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le hpos2)
              (((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le hpos1)
          · exact (cycleLen_eq_minimalPeriod ρP ip.1).symm
        have hroot_eq : rootOfBlock hDec hBM0 = vP ip := by
          have hvR : vP ip ∈ Roots :=
            Finset.mem_biUnion.mpr ⟨ip, hip, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρP ip.1), by simp⟩⟩
          exact (rootOfBlock_eq_of_mem hDec hBM0 (Finset.mem_insert_self _ _) hvR).symm
        have hperm_eq : blockPerm σ Pt hPt ⟨insert (vP ip) (fP ip).1, hB0_mem ip⟩ =
            restrictPerm (σ ^ dP ip) (insert (vP ip) (fP ip).1) (fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · rw [hvP_fix]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem ((fP ip).2.2 x hxS)) := by
          refine Equiv.ext fun x => Subtype.ext ?_
          simp only [blockPerm, restrictPerm_apply, hcl_eq]
        rw [hperm_eq]
        have hv_sub : (⟨rootOfBlock hDec hBM0, rootOfBlock_mem_block hDec hBM0⟩ :
            ↥(insert (vP ip) (fP ip).1)) = ⟨vP ip, Finset.mem_insert_self _ _⟩ := Subtype.ext hroot_eq
        rw [hv_sub]
        exact (wLRoot_insert_eq a (σ ^ dP ip) (vP ip) (hvP_fix ip) (fP ip).1
          (fun h => hvP_not_mem_leaves ip ((fP ip).2.1 h)) (fP ip).2.2).symm
    · -- Part B: ∏ it, wtT it (fT it) = ∏ i ∈ (cycleReps ρPt).filter isTRep, decFactor ...
      have hsc_ePt : ∀ B1 B2 : Pt, ρPt.SameCycle (ePt B1) (ePt B2) ↔ (partPerm σ Pt hPt).SameCycle B1 B2 := by
        have hzpow : ∀ (B1 : Pt) (z : ℤ), (ρPt ^ z) (ePt B1) = ePt (((partPerm σ Pt hPt) ^ z) B1) := by
          intro B1 z
          cases z with
          | ofNat m => simp [ρPt, permCongr_pow, Equiv.permCongr_apply]
          | negSucc m =>
            have hinv : ρPt⁻¹ = ePt.permCongr (partPerm σ Pt hPt)⁻¹ :=
              inv_eq_of_mul_eq_one_right (by refine Equiv.ext fun x => ?_; simp [ρPt, Equiv.permCongr_apply])
            simp [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, Equiv.permCongr_apply]
        intro B1 B2
        constructor
        · rintro ⟨z, hz⟩; exact ⟨z, ePt.injective (by rw [← hzpow]; exact hz)⟩
        · rintro ⟨z, hz⟩; exact ⟨z, by rw [hzpow, hz]⟩
      -- Partition (cycleReps ρPt).filter isTRep by it : cycleReps ρT
      let DomT : cycleReps ρT → Finset (Finset (Fin n)) := fun it =>
        (Finset.range (dT it)).biUnion fun t => (fT it).1.image (fun B => (liftB B).image (⇑(σ ^ t)))
      have hpart_T :
          ∏ i ∈ (cycleReps ρPt).filter isTRep, decFactor a b σ Pt hPt M Roots hDec (ePt.symm i) =
          ∏ it : cycleReps ρT,
            ∏ i ∈ (cycleReps ρPt).filter (fun i => (ePt.symm i).1 ∈ DomT it),
              decFactor a b σ Pt hPt M Roots hDec (ePt.symm i) := by
        rw [← Finset.prod_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, isTRep, mkPtT, DomT]
          constructor
          · rintro ⟨hi, ⟨it, hit⟩⟩; exact ⟨it, hi, hit⟩
          · rintro ⟨it, hi, hit⟩; exact ⟨hi, it, hit⟩
        · intro it1 _ it2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h1).2 with ⟨t1, ht1, h1'⟩
          rcases Finset.mem_image.mp h1' with ⟨B1, hB1, hEq1⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).2 with ⟨t2, ht2, h2'⟩
          rcases Finset.mem_image.mp h2' with ⟨B2, _, hEq2⟩
          obtain ⟨z1, hz1⟩ := (fT it1).2.1.1 B1 hB1
          have hmem : (σ ^ t1) z1.1 ∈ (liftB B2).image (⇑(σ ^ t2)) :=
            hEq2.symm ▸ hEq1 ▸ Finset.mem_image_of_mem _ (Finset.mem_map.mpr ⟨z1, hz1, rfl⟩)
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxz⟩
          rcases Finset.mem_map.mp hx with ⟨z2, _, rfl⟩
          exact Finset.disjoint_left.mp (hDomT_disj it1 it2 t1 t2 (Finset.mem_range.mp ht1) (Finset.mem_range.mp ht2) (Or.inl hne))
            (Finset.mem_image_of_mem _ z1.2) (Finset.mem_image.mpr ⟨z2.1, z2.2, hxz⟩)
      rw [hpart_T]
      refine Finset.prod_congr rfl fun it _ => ?_
      -- For fixed it, bijection between cycleReps ρLoc and (cycleReps ρPt).filter (· ∈ DomT it)
      set eLoc := Fintype.equivFin (fT it).1
      set ρLoc := eLoc.permCongr (partPerm (τT it) (fT it).1 (fT it).2)
      have hsc_eLoc : ∀ B1 B2 : (fT it).1,
          ρLoc.SameCycle (eLoc B1) (eLoc B2) ↔ (partPerm (τT it) (fT it).1 (fT it).2).SameCycle B1 B2 := by
        have hzpow : ∀ (B1 : (fT it).1) (z : ℤ),
            (ρLoc ^ z) (eLoc B1) = eLoc (((partPerm (τT it) (fT it).1 (fT it).2) ^ z) B1) := by
          intro B1 z
          cases z with
          | ofNat m => simp [ρLoc, permCongr_pow, Equiv.permCongr_apply]
          | negSucc m =>
            have hinv : ρLoc⁻¹ = eLoc.permCongr (partPerm (τT it) (fT it).1 (fT it).2)⁻¹ :=
              inv_eq_of_mul_eq_one_right (by refine Equiv.ext fun x => ?_; simp [ρLoc, Equiv.permCongr_apply])
            simp [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, Equiv.permCongr_apply]
        intro B1 B2
        constructor
        · rintro ⟨z, hz⟩; exact ⟨z, eLoc.injective (by rw [← hzpow]; exact hz)⟩
        · rintro ⟨z, hz⟩; exact ⟨z, by rw [hzpow, hz]⟩
      have hlift_mem : ∀ B : (fT it).1, liftB B.1 ∈ Pt := fun B =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨it, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (cycleLen_pos ρT it.1),
            Finset.mem_image.mpr ⟨B.1, B.2, by simp⟩⟩⟩))
      have hlift_pow : ∀ (B : (fT it).1) (q : ℕ),
          liftB ((partPerm (τT it) (fT it).1 (fT it).2 ^ q) B).1 =
            (liftB B.1).image (⇑(σ ^ (dT it * q))) := by
        intro B q
        rw [partPerm_pow_val]
        ext y
        simp only [liftB, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
        have hτpow : ∀ (z : CT it) (r : ℕ), ((τT it ^ r) z).1 = (σ ^ (dT it * r)) z.1 := by
          intro z r
          induction r with
          | zero => simp
          | succ r ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, Nat.mul_succ, pow_add, Equiv.Perm.mul_apply]
            change (σ ^ dT it) ((τT it ^ r) z).1 = (σ ^ (dT it * r)) ((σ ^ dT it) z.1)
            rw [ih, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨z.1, ⟨z, hz, rfl⟩, (hτpow z q).symm⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨(τT it ^ q) z, ⟨z, hz, rfl⟩, hτpow z q⟩
      let φT : Fin (Fintype.card (fT it).1) → Fin (Fintype.card Pt) := fun j =>
        (exists_unique_cycleRep ρPt (ePt ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩)).choose
      unfold wtT partCycleProd
      refine Finset.prod_nbij φT ?_ ?_ ?_ ?_
      · intro j _
        have hspec := (exists_unique_cycleRep ρPt (ePt ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩)).choose_spec.1
        refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
        have hsc_ρ : ρPt.SameCycle (ePt ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩) (φT j) := hspec.2.symm
        rw [← Equiv.apply_symm_apply ePt (φT j)] at hsc_ρ
        have hsc_p : (partPerm σ Pt hPt).SameCycle ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩ (ePt.symm (φT j)) :=
          (hsc_ePt _ _).mp hsc_ρ
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := partPerm σ Pt hPt) hsc_p
        have hdiv := Nat.div_add_mod m (dT it)
        have hpow_m : (liftB (eLoc.symm j).1).image (⇑(σ ^ m)) =
            (liftB ((partPerm (τT it) (fT it).1 (fT it).2 ^ (m / dT it)) (eLoc.symm j)).1).image (⇑(σ ^ (m % dT it))) := by
          rw [hlift_pow, Finset.image_image]
          refine Finset.image_congr fun x _ => ?_
          change (σ ^ m) x = (σ ^ (m % dT it)) ((σ ^ (dT it * (m / dT it))) x)
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, hdiv]
        change (ePt.symm (φT j)).1 ∈ DomT it
        rw [← hm, partPerm_pow_val, hpow_m]
        exact Finset.mem_biUnion.mpr ⟨m % dT it, Finset.mem_range.mpr (Nat.mod_lt m (cycleLen_pos ρT it.1)),
          Finset.mem_image.mpr ⟨_, ((partPerm (τT it) (fT it).1 (fT it).2 ^ (m / dT it)) (eLoc.symm j)).2, rfl⟩⟩
      · intro j1 h1 j2 h2 hEq
        have h1' := (exists_unique_cycleRep ρPt (ePt ⟨liftB (eLoc.symm j1).1, hlift_mem (eLoc.symm j1)⟩)).choose_spec.1.2
        have h2' := (exists_unique_cycleRep ρPt (ePt ⟨liftB (eLoc.symm j2).1, hlift_mem (eLoc.symm j2)⟩)).choose_spec.1.2
        rw [show (exists_unique_cycleRep ρPt _).choose = φT j1 from rfl, hEq] at h1'
        have hsc_p := (hsc_ePt _ _).mp (h1'.symm.trans h2')
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := partPerm σ Pt hPt) hsc_p
        have himg : (liftB (eLoc.symm j1).1).image (⇑(σ ^ m)) = liftB (eLoc.symm j2).1 := by
          rw [← partPerm_pow_val σ Pt hPt m ⟨liftB (eLoc.symm j1).1, hlift_mem (eLoc.symm j1)⟩, hm]
        have hdvd : dT it ∣ m := by
          dsimp only [dT]
          rw [cycleLen_eq_minimalPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
            Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
          apply eT.symm.injective; apply Subtype.ext; rw [hCT_pow]
          obtain ⟨z1, hz1⟩ := (fT it).2.1.1 (eLoc.symm j1).1 (eLoc.symm j1).2
          have hmem : (σ ^ m) z1.1 ∈ liftB (eLoc.symm j2).1 :=
            himg ▸ Finset.mem_image_of_mem _ (Finset.mem_map.mpr ⟨z1, hz1, rfl⟩)
          rcases Finset.mem_map.mp hmem with ⟨z2, _, hze⟩
          change z2.1 = (σ ^ m) z1.1 at hze
          have hCm : (CT it).image (⇑(σ ^ m)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
          by_contra hne
          exact Finset.disjoint_left.mp (bigTwinClasses_disjoint G hCm (hCT_mem it) hne)
            (Finset.mem_image_of_mem _ z1.2) (hze ▸ z2.2)
        rcases hdvd with ⟨q, rfl⟩
        rw [← hlift_pow] at himg
        have hBeq : (partPerm (τT it) (fT it).1 (fT it).2 ^ q) (eLoc.symm j1) = eLoc.symm j2 :=
          Subtype.ext (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ himg)
        have hsc_L : ρLoc.SameCycle j1 j2 := by
          have := (hsc_eLoc (eLoc.symm j1) (eLoc.symm j2)).mpr ⟨(q : ℤ), by simpa using hBeq⟩
          simpa using this
        obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρLoc j2
        exact (huniq j1 ⟨Finset.mem_coe.mp h1, hsc_L⟩).trans
          (huniq j2 ⟨Finset.mem_coe.mp h2, Equiv.Perm.SameCycle.refl ρLoc j2⟩).symm
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter] at hi
        rcases Finset.mem_biUnion.mp hi.2 with ⟨t, _, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨B, hB, hBeq⟩
        obtain ⟨j, ⟨hj_rep, hj_sc⟩, _⟩ := exists_unique_cycleRep ρLoc (eLoc ⟨B, hB⟩)
        refine ⟨j, Finset.mem_coe.mpr hj_rep, ?_⟩
        have hsc_B : (partPerm (τT it) (fT it).1 (fT it).2).SameCycle (eLoc.symm j) ⟨B, hB⟩ :=
          (hsc_eLoc _ _).mp (by simpa using hj_sc)
        obtain ⟨q, hq⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := partPerm (τT it) (fT it).1 (fT it).2) hsc_B
        have hsc_p : (partPerm σ Pt hPt).SameCycle ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩ (ePt.symm i) :=
          ⟨((t + dT it * q : ℕ) : ℤ), by
            rw [zpow_natCast]; apply Subtype.ext; rw [partPerm_pow_val, pow_add]
            have : (liftB (eLoc.symm j).1).image (⇑(σ ^ t * σ ^ (dT it * q))) =
                ((liftB (eLoc.symm j).1).image (⇑(σ ^ (dT it * q)))).image (⇑(σ ^ t)) := by
              rw [Finset.image_image]; rfl
            rw [this, ← hlift_pow, hq]; exact hBeq⟩
        have hsc_ρ : ρPt.SameCycle (ePt ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩) i := by
          have := (hsc_ePt _ _).mpr hsc_p; simpa using this
        obtain ⟨r, _, huniq⟩ := exists_unique_cycleRep ρPt (ePt ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩)
        have hφ := (exists_unique_cycleRep ρPt (ePt ⟨liftB (eLoc.symm j).1, hlift_mem (eLoc.symm j)⟩)).choose_spec.1
        exact (huniq (φT j) hφ).trans (huniq i ⟨hi.1, hsc_ρ.symm⟩).symm
      · intro j _
        set B := eLoc.symm j
        have hspec := (exists_unique_cycleRep ρPt (ePt ⟨liftB B.1, hlift_mem B⟩)).choose_spec.1
        have hsc_ρ : ρPt.SameCycle (ePt ⟨liftB B.1, hlift_mem B⟩) (φT j) := hspec.2.symm
        rw [← Equiv.apply_symm_apply ePt (φT j)] at hsc_ρ
        have hsc_p : (partPerm σ Pt hPt).SameCycle ⟨liftB B.1, hlift_mem B⟩ (ePt.symm (φT j)) :=
          (hsc_ePt _ _).mp hsc_ρ
        rw [decFactor_sameCycle a b σ Pt hPt M Roots hDec hsc_p]
        have hnotM : liftB B.1 ∉ M := by
          intro hBM
          rcases Finset.mem_biUnion.mp hBM with ⟨ip, _, h1⟩
          rcases Finset.mem_image.mp h1 with ⟨t, _, hBeq⟩
          have hv_in : (σ ^ t) (vP ip) ∈ liftB B.1 := hBeq ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
          rcases Finset.mem_map.mp hv_in with ⟨z, _, hzv⟩
          change z.1 = (σ ^ t) (vP ip) at hzv
          have hp : (σ ^ t) (vP ip) ∈ parentSet G := by rw [← hvP_pow]; exact (eP.symm _).2
          exact (bigTwinClass_disjoint_leaf_parent hn G hGconn (hCT_mem it) (hzv ▸ z.2)).2 (Finset.mem_filter.mp hp).2
        unfold decFactor
        rw [dif_neg hnotM]
        -- Cycle length of liftB B.1 under partPerm σ Pt is dT it * partCycleLen (τT it) (fT it).1 B
        set L := partCycleLen (τT it) (fT it).1 (fT it).2 B
        have hcl_eq : partCycleLen σ Pt hPt ⟨liftB B.1, hlift_mem B⟩ = dT it * L := by
          have hper_iff : ∀ m : ℕ, Function.IsPeriodicPt (⇑(partPerm σ Pt hPt)) m ⟨liftB B.1, hlift_mem B⟩ ↔
              dT it * L ∣ m := by
            intro m
            simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
            constructor
            · intro h
              have himg : (liftB B.1).image (⇑(σ ^ m)) = liftB B.1 := by
                rw [← partPerm_pow_val σ Pt hPt m ⟨liftB B.1, hlift_mem B⟩, h]
              have hdvd_d : dT it ∣ m := by
                dsimp only [dT]
                rw [cycleLen_eq_minimalPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd,
                  Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
                apply eT.symm.injective; apply Subtype.ext; rw [hCT_pow]
                obtain ⟨z1, hz1⟩ := (fT it).2.1.1 B.1 B.2
                have hmem : (σ ^ m) z1.1 ∈ liftB B.1 :=
                  himg ▸ Finset.mem_image_of_mem _ (Finset.mem_map.mpr ⟨z1, hz1, rfl⟩)
                rcases Finset.mem_map.mp hmem with ⟨z2, _, hze⟩
                change z2.1 = (σ ^ m) z1.1 at hze
                have hCm : (CT it).image (⇑(σ ^ m)) ∈ bigTwinClasses G := by rw [← hCT_pow]; exact (eT.symm _).2
                by_contra hne
                exact Finset.disjoint_left.mp (bigTwinClasses_disjoint G hCm (hCT_mem it) hne)
                  (Finset.mem_image_of_mem _ z1.2) (hze ▸ z2.2)
              rcases hdvd_d with ⟨q, rfl⟩
              rw [← hlift_pow] at himg
              have hBq : (partPerm (τT it) (fT it).1 (fT it).2 ^ q) B = B :=
                Subtype.ext (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ himg)
              have hdvd_L : L ∣ q := by
                dsimp only [L, partCycleLen]
                rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
                  ← Equiv.Perm.coe_pow]; exact hBq
              exact mul_dvd_mul_left (dT it) hdvd_L
            · rintro ⟨r, rfl⟩
              apply Subtype.ext
              rw [partPerm_pow_val, mul_assoc, ← hlift_pow]
              have hperL : (partPerm (τT it) (fT it).1 (fT it).2 ^ (L * r)) B = B := by
                have hdvd : L ∣ L * r := dvd_mul_right L r
                dsimp only [L, partCycleLen] at hdvd
                rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
                  ← Equiv.Perm.coe_pow] at hdvd
                exact hdvd
              rw [hperL]
          have h1 : partCycleLen σ Pt hPt ⟨liftB B.1, hlift_mem B⟩ ∣ dT it * L := by
            rw [partCycleLen, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
            exact (hper_iff _).mpr dvd_rfl
          have h2 : dT it * L ∣ partCycleLen σ Pt hPt ⟨liftB B.1, hlift_mem B⟩ :=
            (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod _ _)
          exact Nat.dvd_antisymm h1 h2
        let eB : B.1 ≃ (liftB B.1) :=
          Equiv.ofBijective (fun z => ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩) <| by
            refine ⟨fun z1 z2 h => Subtype.ext (Subtype.ext (congr_arg (fun u : ↥(liftB B.1) => u.1) h)), fun y => ?_⟩
            rcases Finset.mem_map.mp y.2 with ⟨z, hz, hzy⟩
            exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
        have hconj : eB.permCongr (blockPerm (τT it) (fT it).1 (fT it).2 B) =
            blockPerm σ Pt hPt ⟨liftB B.1, hlift_mem B⟩ := by
          refine Equiv.ext fun y => Subtype.ext ?_
          obtain ⟨z, rfl⟩ := eB.surjective y
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, blockPerm, restrictPerm_apply, hcl_eq]
          change ((τT it ^ L) z.1).1 = (σ ^ (dT it * L)) z.1.1
          have hτpow : ∀ r : ℕ, ((τT it ^ r) z.1).1 = (σ ^ (dT it * r)) z.1.1 := by
            intro r
            induction r with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, Nat.mul_succ, pow_add, Equiv.Perm.mul_apply]
              change (σ ^ dT it) ((τT it ^ k) z.1).1 = (σ ^ (dT it * k)) ((σ ^ dT it) z.1.1)
              rw [ih, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
          exact hτpow L
        rw [← hconj, evalW_permCongr (isConjInv_wT b)]

private lemma map_equiv_adj {β γ : Type*} (e : β ≃ γ) (H : SimpleGraph β) (x y : γ) :
    (H.map e.toEmbedding).Adj x y ↔ H.Adj (e.symm x) (e.symm y) := by
  change (x ≠ y ∧ ∃ u v, H.Adj u v ∧ e u = x ∧ e v = y) ↔ H.Adj (e.symm x) (e.symm y)
  constructor
  · rintro ⟨_, u, v, huv, rfl, rfl⟩
    simpa using huv
  · intro h
    refine ⟨fun hxy => H.ne_of_adj h (congr_arg e.symm hxy), e.symm x, e.symm y, h,
      e.apply_symm_apply x, e.apply_symm_apply y⟩

private lemma card_filter_eq_fixedGraphCount {k : ℕ} (P : SimpleGraph (Fin k) → Prop)
    (ρ : Equiv.Perm (Fin k))
    (iF : Fintype (SimpleGraph (Fin k)))
    (iD : DecidablePred (fun H : SimpleGraph (Fin k) => P H ∧ graphFix ρ H)) :
    (@Finset.filter (SimpleGraph (Fin k)) (fun H => P H ∧ graphFix ρ H) iD (@Finset.univ _ iF)).card =
      fixedGraphCount P ρ := by
  classical
  unfold fixedGraphCount
  refine Finset.card_bij (fun H _ => H) ?_ (fun _ _ _ _ h => h) ?_
  · intro H hH
    exact Finset.mem_filter.mpr ⟨by simp, ((@Finset.mem_filter _ _ iD _ H).mp hH).2⟩
  · intro H hH
    exact ⟨H, (@Finset.mem_filter _ _ iD _ H).mpr ⟨@Finset.mem_univ _ iF H, (Finset.mem_filter.mp hH).2⟩, rfl⟩

set_option maxHeartbeats 800000 in
private theorem compLHS_wComb_eq_avg_good {n : ℕ} (hn : 3 ≤ n) (a b : ℕ) :
    compLHS n (wComb a b) (fun _ H => H.Connected) =
      (1 / (n.factorial : ℚ)) *
        ∑ σ : Equiv.Perm (Fin n), ((goodFixedGraphs a b σ).card : ℚ) := by
  classical
  unfold compLHS
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hQconn : ∀ {β γ : Type} [Fintype β] [Fintype γ] (e : β ≃ γ) (H : SimpleGraph β),
      H.Connected ↔ (H.map e.toEmbedding).Connected := by
    intro β γ _ _ e H
    constructor
    · intro hH
      have : Nonempty β := hH.nonempty
      have hne : Nonempty γ := ⟨e (Classical.arbitrary β)⟩
      refine ⟨fun x y => ?_⟩
      rcases hH (e.symm x) (e.symm y) with ⟨p⟩
      have hlift : ∀ {u v : β} (q : H.Walk u v), (H.map e.toEmbedding).Reachable (e u) (e v) := by
        intro u v q
        induction q with
        | nil => rfl
        | @cons u w z huw _ ih =>
          exact SimpleGraph.Adj.reachable ((map_equiv_adj e H (e u) (e w)).mpr (by simpa using huw)) |>.trans ih
      simpa using hlift p
    · intro hH
      have : Nonempty γ := hH.nonempty
      have hne : Nonempty β := ⟨e.symm (Classical.arbitrary γ)⟩
      refine ⟨fun u v => ?_⟩
      rcases hH (e u) (e v) with ⟨p⟩
      have hpull : ∀ {x y : γ} (q : (H.map e.toEmbedding).Walk x y), H.Reachable (e.symm x) (e.symm y) := by
        intro x y q
        induction q with
        | nil => rfl
        | @cons x z w hxz _ ih =>
          exact ((map_equiv_adj e H x z).mp hxz).reachable.trans ih
      simpa using hpull p
  have hstep1 := sum_surj_eq_sum_invPart (by omega : 1 ≤ n) (wComb a b) (isConjInv_wComb a b) σ
    (fun H => H.Connected) hQconn
  trans (∑ k ∈ Finset.Icc 1 n, (1 / (k.factorial : ℚ)) *
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Function.Surjective f),
        ∑ ρ : Equiv.Perm (Fin k),
          (fixedGraphCount (fun H => H.Connected) ρ : ℚ) * fiberProd (wComb a b) f σ ρ)
  · refine Finset.sum_congr rfl fun k _ => congr_arg _ (Finset.sum_congr (by ext f; simp) fun f _ =>
      Finset.sum_congr rfl fun ρ _ => ?_)
    exact congr_arg (· * _) (congr_arg Nat.cast (card_filter_eq_fixedGraphCount (fun H => H.Connected) ρ _ _))
  rw [hstep1, sum_invPart_wComb_eq_sum_compat hn a b σ]
  have hinner :
      ∑ G ∈ connFixedGraphs σ,
        ∑ t ∈ (compatDecFinset G σ).attach,
          decWeight a b σ t.1.1 ((mem_compatDecFinset G σ t.1).mp t.2).1 t.1.2.1 t.1.2.2
            ((mem_compatDecFinset G σ t.1).mp t.2).2.1 =
      ∑ G ∈ connFixedGraphs σ,
        if maxLeaves G ≤ a ∧ maxTwin G ≤ b then (1 : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun G hG => ?_
    have hG' := (mem_connFixedGraphs σ G).mp hG
    exact sum_compatDec_eq_indicator hn a b σ G hG'.1 hG'.2
  rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hEq : (connFixedGraphs σ).filter (fun G => maxLeaves G ≤ a ∧ maxTwin G ≤ b) = goodFixedGraphs a b σ := by
    ext G
    simp only [Finset.mem_filter, mem_connFixedGraphs, mem_goodFixedGraphs]
    tauto
  rw [hEq]

/-!
### Section 5: Burnside's Lemma, 2D Cumulative Symmetry, Base Cases `n = 0, 1, 2`, and `OMA.solution`
-/

private noncomputable def cumCount (n a b : ℕ) : ℕ := by
  classical
  exact Set.ncard {c : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ maxLeaves G ≤ a ∧ maxTwin G ≤ b ∧ c = {H | Nonempty (H ≃g G)}}

private lemma maxLeaves_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    maxLeaves G = maxLeaves H := by
  unfold maxLeaves
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro v _
    have hlc : leafCount G v = leafCount H (e v) := by
      unfold leafCount
      have hset : {w : Fin n | H.Adj (e v) w ∧ (H.neighborSet w).ncard = 1} =
          e '' {w : Fin n | G.Adj v w ∧ (G.neighborSet w).ncard = 1} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hadj, hcard⟩
          refine ⟨e.symm u, ⟨(e.map_rel_iff).mp (by simpa using hadj), ?_⟩, by simp⟩
          have hns : H.neighborSet u = e '' G.neighborSet (e.symm u) := by
            ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
            exact ⟨fun hz => ⟨e.symm z, (e.map_rel_iff).mp (by simpa using hz), by simp⟩,
              fun ⟨w, hw, hwz⟩ => by rw [← hwz, ← e.apply_symm_apply u]; exact (e.map_rel_iff).mpr hw⟩
          rw [hns, Set.ncard_image_of_injective _ e.injective] at hcard; exact hcard
        · rintro ⟨w, ⟨hadj, hcard⟩, rfl⟩
          refine ⟨(e.map_rel_iff).mpr hadj, ?_⟩
          have hns : H.neighborSet (e w) = e '' G.neighborSet w := by
            ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
            exact ⟨fun hz => ⟨e.symm z, (e.map_rel_iff).mp (by simpa using hz), by simp⟩,
              fun ⟨w', hw', hw'z⟩ => by rw [← hw'z]; exact (e.map_rel_iff).mpr hw'⟩
          rw [hns, Set.ncard_image_of_injective _ e.injective]; exact hcard
      rw [hset, Set.ncard_image_of_injective _ e.injective]
    rw [hlc]
    exact Finset.le_sup (f := leafCount H) (Finset.mem_univ (e v))
  · rw [Finset.sup_le_iff]
    intro v _
    have hlc : leafCount H v = leafCount G (e.symm v) := by
      unfold leafCount
      have hset : {w : Fin n | G.Adj (e.symm v) w ∧ (G.neighborSet w).ncard = 1} =
          e.symm '' {w : Fin n | H.Adj v w ∧ (H.neighborSet w).ncard = 1} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hadj, hcard⟩
          refine ⟨e u, ⟨?_, ?_⟩, by simp⟩
          · rw [← e.apply_symm_apply v]; exact (e.map_rel_iff).mpr hadj
          · have hns : G.neighborSet u = e.symm '' H.neighborSet (e u) := by
              ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
              exact ⟨fun hz => ⟨e z, (e.map_rel_iff).mpr hz, by simp⟩,
                fun ⟨w, hw, hwz⟩ => by rw [← hwz, ← e.symm_apply_apply u]; exact (e.symm.map_rel_iff).mpr hw⟩
            rw [hns, Set.ncard_image_of_injective _ e.symm.injective] at hcard; exact hcard
        · rintro ⟨w, ⟨hadj, hcard⟩, rfl⟩
          refine ⟨(e.symm.map_rel_iff).mpr hadj, ?_⟩
          have hns : G.neighborSet (e.symm w) = e.symm '' H.neighborSet w := by
            ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
            exact ⟨fun hz => ⟨e z, (e.symm.map_rel_iff).mp (by simpa using hz), by simp⟩,
              fun ⟨w', hw', hw'z⟩ => by rw [← hw'z]; exact (e.symm.map_rel_iff).mpr hw'⟩
          rw [hns, Set.ncard_image_of_injective _ e.symm.injective]; exact hcard
      rw [hset, Set.ncard_image_of_injective _ e.symm.injective]
    rw [hlc]
    exact Finset.le_sup (f := leafCount G) (Finset.mem_univ (e.symm v))

private lemma maxTwin_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    maxTwin G = maxTwin H := by
  have htc : ∀ v : Fin n, twinCount G v = twinCount H (e v) := by
    intro v
    unfold twinCount
    have hset : {w : Fin n | insert w (H.neighborSet w) = insert (e v) (H.neighborSet (e v))} =
        e '' {w : Fin n | insert w (G.neighborSet w) = insert v (G.neighborSet v)} := by
      have hns : ∀ x : Fin n, insert (e x) (H.neighborSet (e x)) = e '' insert x (G.neighborSet x) := by
        intro x
        rw [Set.image_insert_eq]
        congr 1
        ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
        exact ⟨fun hz => ⟨e.symm z, (e.map_rel_iff).mp (by simpa using hz), by simp⟩,
          fun ⟨w, hw, hwz⟩ => by rw [← hwz]; exact (e.map_rel_iff).mpr hw⟩
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hu
        refine ⟨e.symm u, ?_, by simp⟩
        have h1 : e '' insert (e.symm u) (G.neighborSet (e.symm u)) = e '' insert v (G.neighborSet v) := by
          rw [← hns (e.symm u), ← hns v, e.apply_symm_apply]; exact hu
        exact (Set.image_eq_image e.injective).mp h1
      · rintro ⟨w, hw, rfl⟩
        rw [hns w, hns v, hw]
    rw [hset, Set.ncard_image_of_injective _ e.injective]
  unfold maxTwin
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]; intro v _; rw [htc v]
    exact Finset.le_sup (f := fun x => twinCount H x - 1) (Finset.mem_univ (e v))
  · rw [Finset.sup_le_iff]; intro v _
    have h := htc (e.symm v); rw [e.apply_symm_apply] at h; rw [← h]
    exact Finset.le_sup (f := fun x => twinCount G x - 1) (Finset.mem_univ (e.symm v))

private lemma burnside_cumCount (n a b : ℕ) :
    (cumCount n a b : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ σ : Equiv.Perm (Fin n), ((goodFixedGraphs a b σ).card : ℚ) := by
  classical
  let GoodType := {G : SimpleGraph (Fin n) // G.Connected ∧ maxLeaves G ≤ a ∧ maxTwin G ≤ b}
  have hmap_good : ∀ (σ : Equiv.Perm (Fin n)) (G : GoodType),
      (G.1.map σ.toEmbedding).Connected ∧ maxLeaves (G.1.map σ.toEmbedding) ≤ a ∧
        maxTwin (G.1.map σ.toEmbedding) ≤ b := by
    intro σ G
    let eIso : G.1 ≃g G.1.map σ.toEmbedding :=
      { toEquiv := σ
        map_rel_iff' := fun {u v} => by
          rw [map_equiv_adj]; simp }
    have hconn : (G.1.map σ.toEmbedding).Connected := by
      have hne : Nonempty (Fin n) := G.2.1.nonempty
      refine ⟨fun x y => ?_⟩
      rcases G.2.1 (σ.symm x) (σ.symm y) with ⟨p⟩
      have hlift : ∀ {u v : Fin n} (q : G.1.Walk u v), (G.1.map σ.toEmbedding).Reachable (σ u) (σ v) := by
        intro u v q
        induction q with
        | nil => rfl
        | @cons u w z huw _ ih =>
          exact SimpleGraph.Adj.reachable ((eIso.map_rel_iff).mpr huw) |>.trans ih
      simpa using hlift p
    rw [← maxLeaves_iso eIso, ← maxTwin_iso eIso]
    exact ⟨hconn, G.2.2.1, G.2.2.2⟩
  let act : MulAction (Equiv.Perm (Fin n)) GoodType :=
    { smul := fun σ G => ⟨G.1.map σ.toEmbedding, hmap_good σ G⟩
      one_smul := fun G => Subtype.ext (by
        ext x y
        change (G.1.map (1 : Equiv.Perm (Fin n)).toEmbedding).Adj x y ↔ G.1.Adj x y
        rw [map_equiv_adj]; rfl)
      mul_smul := fun σ₁ σ₂ G => Subtype.ext (by
        ext x y
        change (G.1.map (σ₁ * σ₂).toEmbedding).Adj x y ↔ ((G.1.map σ₂.toEmbedding).map σ₁.toEmbedding).Adj x y
        rw [map_equiv_adj, map_equiv_adj, map_equiv_adj]; rfl) }
  let _ : MulAction (Equiv.Perm (Fin n)) GoodType := act
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) GoodType
  have hfix_card : ∀ σ : Equiv.Perm (Fin n),
      Fintype.card (MulAction.fixedBy GoodType σ) = (goodFixedGraphs a b σ).card := by
    intro σ
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun G _ => G.1.1) ?_ ?_ ?_
    · intro G _
      have hsmul : σ • G.1 = G.1 := G.2
      have hfix : graphFix σ G.1.1 := by
        intro u v
        have hEq : G.1.1.map σ.toEmbedding = G.1.1 := congr_arg Subtype.val hsmul
        have h := SimpleGraph.ext_iff.mp hEq
        have hab := eq_iff_iff.mp (congr_fun (congr_fun h (σ u)) (σ v))
        rw [map_equiv_adj] at hab
        simpa using hab.symm
      exact (mem_goodFixedGraphs a b σ G.1.1).mpr ⟨G.1.2.1, hfix, G.1.2.2.1, G.1.2.2.2⟩
    · intro G1 _ G2 _ h; exact Subtype.ext (Subtype.ext h)
    · intro G hG
      have hG' := (mem_goodFixedGraphs a b σ G).mp hG
      have hsmul : σ • (⟨G, hG'.1, hG'.2.2.1, hG'.2.2.2⟩ : GoodType) = ⟨G, hG'.1, hG'.2.2.1, hG'.2.2.2⟩ := by
        refine Subtype.ext ?_
        ext x y
        change (G.map σ.toEmbedding).Adj x y ↔ G.Adj x y
        rw [map_equiv_adj]
        have h := hG'.2.1 (σ.symm x) (σ.symm y)
        simpa using h.symm
      exact ⟨⟨⟨G, hG'.1, hG'.2.2.1, hG'.2.2.2⟩, hsmul⟩, Finset.mem_univ _, rfl⟩
  have horb_card : Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) GoodType) = cumCount n a b := by
    unfold cumCount
    set S := {c : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ maxLeaves G ≤ a ∧ maxTwin G ≤ b ∧ c = {H | Nonempty (H ≃g G)}}
    have hfin : S.Finite := Set.toFinite S
    rw [Set.ncard_eq_toFinset_card S hfin]
    have hbij : Nonempty (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) GoodType ≃ hfin.toFinset) := by
      refine ⟨Equiv.ofBijective (fun q =>
        Quotient.liftOn q (fun G : GoodType =>
          ⟨{H : SimpleGraph (Fin n) | Nonempty (H ≃g G.1)},
            (Set.Finite.mem_toFinset hfin).mpr ⟨G.1, G.2.1, G.2.2.1, G.2.2.2, rfl⟩⟩)
          (fun G1 G2 hrel => by
            rcases hrel with ⟨σ, hσ⟩
            refine Subtype.ext ?_
            ext H
            simp only [Set.mem_ofPred_eq]
            have hEq : G2.1.map σ.toEmbedding = G1.1 := congr_arg Subtype.val hσ
            let e21 : G2.1 ≃g G1.1 :=
              { toEquiv := σ
                map_rel_iff' := fun {u v} => by
                  rw [← hEq, map_equiv_adj]; simp }
            exact ⟨fun ⟨e⟩ => ⟨e.trans e21.symm⟩, fun ⟨e⟩ => ⟨e.trans e21⟩⟩)) ?_⟩
      refine ⟨?_, ?_⟩
      · intro q1 q2 hEq
        refine Quotient.inductionOn₂ q1 q2 (fun G1 G2 hEq => ?_) hEq
        have hset : {H : SimpleGraph (Fin n) | Nonempty (H ≃g G1.1)} =
            {H : SimpleGraph (Fin n) | Nonempty (H ≃g G2.1)} := congr_arg Subtype.val hEq
        have hmem : G1.1 ∈ {H : SimpleGraph (Fin n) | Nonempty (H ≃g G2.1)} :=
          hset ▸ ⟨SimpleGraph.Iso.refl⟩
        rcases hmem with ⟨e12⟩
        apply Quotient.sound
        refine ⟨e12.toEquiv.symm, Subtype.ext ?_⟩
        ext x y
        change (G2.1.map e12.toEquiv.symm.toEmbedding).Adj x y ↔ G1.1.Adj x y
        rw [map_equiv_adj]
        simpa using e12.map_rel_iff
      · intro c
        rcases (Set.Finite.mem_toFinset hfin).mp c.2 with ⟨G, hGc, hGl, hGt, hc⟩
        refine ⟨Quotient.mk _ ⟨G, hGc, hGl, hGt⟩, Subtype.ext hc.symm⟩
    have hcard := Fintype.card_congr hbij.some
    rw [Fintype.card_coe] at hcard
    exact hcard
  rw [Finset.sum_congr rfl (fun σ _ => hfix_card σ), horb_card, Fintype.card_perm, Fintype.card_fin] at hburn
  have hburnQ : (∑ σ : Equiv.Perm (Fin n), ((goodFixedGraphs a b σ).card : ℚ)) =
      (cumCount n a b : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast hburn
  rw [hburnQ]
  have hnfac : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma cumCount_symm {n : ℕ} (hn : 3 ≤ n) (a b : ℕ) :
    cumCount n a b = cumCount n b a := by
  have hQ : (cumCount n a b : ℚ) = (cumCount n b a : ℚ) := by
    calc (cumCount n a b : ℚ)
        = compLHS n (wComb a b) (fun _ H => H.Connected) := by
            rw [burnside_cumCount, compLHS_wComb_eq_avg_good hn a b]
      _ = compRHS n (avgW (wComb a b)) (fun _ H => H.Connected) :=
            burnside_composition n (wComb a b) (isConjInv_wComb a b) _
      _ = compRHS n (avgW (wComb b a)) (fun _ H => H.Connected) :=
            compRHS_wComb_symm n a b _
      _ = compLHS n (wComb b a) (fun _ H => H.Connected) :=
            (burnside_composition n (wComb b a) (isConjInv_wComb b a) _).symm
      _ = (cumCount n b a : ℚ) := by
            rw [burnside_cumCount, compLHS_wComb_eq_avg_good hn b a]
  exact Nat.cast_injective hQ

private lemma cumCount_eq_sum_classCount (n a b : ℕ) :
    cumCount n a b = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), classCount n i j := by
  classical
  set SC := {c : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ maxLeaves G ≤ a ∧ maxTwin G ≤ b ∧ c = {H | Nonempty (H ≃g G)}}
  let Sij : ℕ → ℕ → Set (Set (SimpleGraph (Fin n))) := fun i j =>
    {c : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ maxLeaves G = i ∧ maxTwin G = j ∧ c = {H | Nonempty (H ≃g G)}}
  have hfinC : SC.Finite := Set.toFinite SC
  have hfin_ij : ∀ i j, (Sij i j).Finite := fun i j => Set.toFinite _
  unfold cumCount classCount
  rw [Set.ncard_eq_toFinset_card SC hfinC]
  have hrhs : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), (Sij i j).ncard =
      ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1), (hfin_ij p.1 p.2).toFinset.card := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Set.ncard_eq_toFinset_card (Sij i j) (hfin_ij i j)
  rw [hrhs, ← Finset.card_biUnion]
  · congr 1
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
      SC, Sij, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨G, hGc, hGl, hGt, rfl⟩
      exact ⟨(maxLeaves G, maxTwin G), ⟨by omega, by omega⟩, G, hGc, rfl, rfl, rfl⟩
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, G, hGc, hGl, hGt, rfl⟩
      exact ⟨G, hGc, by omega, by omega, rfl⟩
  · intro p1 _ p2 _ hne
    change Disjoint (hfin_ij p1.1 p1.2).toFinset (hfin_ij p2.1 p2.2).toFinset
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases (Set.Finite.mem_toFinset (hfin_ij p1.1 p1.2)).mp hc1 with ⟨G1, _, hl1, ht1, rfl⟩
    rcases (Set.Finite.mem_toFinset (hfin_ij p2.1 p2.2)).mp hc2 with ⟨G2, _, hl2, ht2, hEq⟩
    have hmem : G1 ∈ {H : SimpleGraph (Fin n) | Nonempty (H ≃g G2)} := hEq ▸ ⟨SimpleGraph.Iso.refl⟩
    rcases hmem with ⟨e12⟩
    have h1 : p1.1 = p2.1 := hl1.symm.trans ((maxLeaves_iso e12).trans hl2)
    have h2 : p1.2 = p2.2 := ht1.symm.trans ((maxTwin_iso e12).trans ht2)
    exact hne (Prod.ext h1 h2)

private lemma classCount_symm_of_ge_three {n : ℕ} (hn : 3 ≤ n) (i j : ℕ) :
    classCount n i j = classCount n j i := by
  have hstrong : ∀ s i j : ℕ, i + j = s → classCount n i j = classCount n j i := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j hij
      have hcum := cumCount_symm hn i j
      rw [cumCount_eq_sum_classCount, cumCount_eq_sum_classCount,
        ← Finset.sum_product', ← Finset.sum_product'] at hcum
      have hmem1 : (i, j) ∈ Finset.range (i + 1) ×ˢ Finset.range (j + 1) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hmem2 : (j, i) ∈ Finset.range (j + 1) ×ˢ Finset.range (i + 1) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2] at hcum
      have her_eq :
          ∑ p ∈ (Finset.range (i + 1) ×ˢ Finset.range (j + 1)).erase (i, j), classCount n p.1 p.2 =
          ∑ p ∈ (Finset.range (j + 1) ×ˢ Finset.range (i + 1)).erase (j, i), classCount n p.1 p.2 := by
        refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Prod.swap] at hp ⊢
          exact ⟨fun h => hp.1 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)), hp.2.2, hp.2.1⟩
        · intro p1 _ p2 _ h; exact Prod.swap_injective h
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨p.swap, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun h => hp.1 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)),
             Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.2.2, Finset.mem_range.mpr hp.2.1⟩⟩),
            Prod.swap_swap p⟩
        · intro p hp
          simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range] at hp
          have hlt : p.1 + p.2 < s := by
            by_cases h1 : p.1 = i
            · have h2 : p.2 ≠ j := fun h => hp.1 (Prod.ext h1 h)
              omega
            · omega
          exact ih (p.1 + p.2) hlt p.1 p.2 rfl
      dsimp only at hcum
      omega
  exact hstrong (i + j) i j rfl

private lemma classCount_zero (i j : ℕ) : classCount 0 i j = classCount 0 j i := by
  have h0 : ∀ a b, classCount 0 a b = 0 := by
    intro a b
    unfold classCount
    have hemp : {c : Set (SimpleGraph (Fin 0)) | ∃ G : SimpleGraph (Fin 0),
        G.Connected ∧ maxLeaves G = a ∧ maxTwin G = b ∧ c = {H | Nonempty (H ≃g G)}} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨G, hGc, _⟩; exact IsEmpty.false (hGc.nonempty.some)
    rw [hemp, Set.ncard_empty]
  rw [h0, h0]

private lemma classCount_one (i j : ℕ) : classCount 1 i j = classCount 1 j i := by
  have hval : ∀ G : SimpleGraph (Fin 1), maxLeaves G = 0 ∧ maxTwin G = 0 := by
    intro G
    constructor
    · unfold maxLeaves
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ => ?_)
      unfold leafCount
      have hemp : {w : Fin 1 | G.Adj v w ∧ (G.neighborSet w).ncard = 1} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hadj, _⟩; exact G.ne_of_adj hadj (Subsingleton.elim v w)
      rw [hemp, Set.ncard_empty]
    · unfold maxTwin
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ => ?_)
      unfold twinCount
      have hsing : {w : Fin 1 | insert w (G.neighborSet w) = insert v (G.neighborSet v)} = {v} := by
        ext w; simp [Subsingleton.elim w v]
      rw [hsing, Set.ncard_singleton]
  by_cases hij : i = j
  · rw [hij]
  · have h0 : ∀ a b, (a ≠ 0 ∨ b ≠ 0) → classCount 1 a b = 0 := by
      intro a b hab
      unfold classCount
      have hemp : {c : Set (SimpleGraph (Fin 1)) | ∃ G : SimpleGraph (Fin 1),
          G.Connected ∧ maxLeaves G = a ∧ maxTwin G = b ∧ c = {H | Nonempty (H ≃g G)}} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨G, _, hl, ht, _⟩
        rcases hval G with ⟨h1, h2⟩
        rcases hab with ha | hb <;> omega
      rw [hemp, Set.ncard_empty]
    have h1 : i ≠ 0 ∨ j ≠ 0 := by omega
    have h2 : j ≠ 0 ∨ i ≠ 0 := by omega
    rw [h0 i j h1, h0 j i h2]

private lemma classCount_two (i j : ℕ) : classCount 2 i j = classCount 2 j i := by
  have hval : ∀ G : SimpleGraph (Fin 2), G.Connected → maxLeaves G = 1 ∧ maxTwin G = 1 := by
    intro G hGc
    have hGtop : G = ⊤ := by
      have hadj01 : G.Adj 0 1 := by
        rcases hGc 0 1 with ⟨p⟩
        cases p with
        | @cons _ b _ h0b _ =>
          have hb : b = 1 := by fin_cases b; exact absurd rfl (G.ne_of_adj h0b); rfl
          exact hb ▸ h0b
      ext u v
      simp only [SimpleGraph.top_adj]
      constructor
      · exact G.ne_of_adj
      · intro hne; fin_cases u <;> fin_cases v
        · exact absurd rfl hne
        · exact hadj01
        · exact hadj01.symm
        · exact absurd rfl hne
    subst hGtop
    have hns0 : (⊤ : SimpleGraph (Fin 2)).neighborSet 0 = {1} := by
      ext w; fin_cases w <;> simp
    have hns1 : (⊤ : SimpleGraph (Fin 2)).neighborSet 1 = {0} := by
      ext w; fin_cases w <;> simp
    have hns0c : ((⊤ : SimpleGraph (Fin 2)).neighborSet 0).ncard = 1 := by rw [hns0, Set.ncard_singleton]
    have hns1c : ((⊤ : SimpleGraph (Fin 2)).neighborSet 1).ncard = 1 := by rw [hns1, Set.ncard_singleton]
    have hlc : ∀ v : Fin 2, leafCount (⊤ : SimpleGraph (Fin 2)) v = 1 := by
      intro v
      fin_cases v
      · change leafCount (⊤ : SimpleGraph (Fin 2)) 0 = 1
        unfold leafCount
        have hset : {w : Fin 2 | (⊤ : SimpleGraph (Fin 2)).Adj 0 w ∧
            ((⊤ : SimpleGraph (Fin 2)).neighborSet w).ncard = 1} = {1} := by
          ext w; fin_cases w
          · simp
          · constructor
            · intro _; rfl
            · intro _; exact ⟨by decide, hns1c⟩
        rw [hset, Set.ncard_singleton]
      · change leafCount (⊤ : SimpleGraph (Fin 2)) 1 = 1
        unfold leafCount
        have hset : {w : Fin 2 | (⊤ : SimpleGraph (Fin 2)).Adj 1 w ∧
            ((⊤ : SimpleGraph (Fin 2)).neighborSet w).ncard = 1} = {0} := by
          ext w; fin_cases w
          · constructor
            · intro _; rfl
            · intro _; exact ⟨by decide, hns0c⟩
          · simp
        rw [hset, Set.ncard_singleton]
    have htc : ∀ v : Fin 2, twinCount (⊤ : SimpleGraph (Fin 2)) v = 2 := by
      intro v; unfold twinCount
      have hins : ∀ u : Fin 2, insert u ((⊤ : SimpleGraph (Fin 2)).neighborSet u) = Set.univ := by
        intro u; ext w; fin_cases u <;> fin_cases w <;> simp [hns0, hns1]
      have hset : {w : Fin 2 | insert w ((⊤ : SimpleGraph (Fin 2)).neighborSet w) =
          insert v ((⊤ : SimpleGraph (Fin 2)).neighborSet v)} = Set.univ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rw [hins w, hins v]
      rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    constructor
    · unfold maxLeaves
      refine le_antisymm (Finset.sup_le fun v _ => by rw [hlc v])
        (by rw [← hlc 0]; exact Finset.le_sup (f := leafCount (⊤ : SimpleGraph (Fin 2))) (Finset.mem_univ 0))
    · unfold maxTwin
      refine le_antisymm (Finset.sup_le fun v _ => by rw [htc v]) ?_
      have h1 : 1 ≤ twinCount (⊤ : SimpleGraph (Fin 2)) 0 - 1 := by rw [htc 0]
      exact le_trans h1 (Finset.le_sup (f := fun v => twinCount (⊤ : SimpleGraph (Fin 2)) v - 1) (Finset.mem_univ 0))
  by_cases hij : i = j
  · rw [hij]
  · have h0 : ∀ a b, (a ≠ 1 ∨ b ≠ 1) → classCount 2 a b = 0 := by
      intro a b hab
      unfold classCount
      have hemp : {c : Set (SimpleGraph (Fin 2)) | ∃ G : SimpleGraph (Fin 2),
          G.Connected ∧ maxLeaves G = a ∧ maxTwin G = b ∧ c = {H | Nonempty (H ≃g G)}} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨G, hGc, hl, ht, _⟩
        rcases hval G hGc with ⟨h1, h2⟩
        rcases hab with ha | hb <;> omega
      rw [hemp, Set.ncard_empty]
    have h1 : i ≠ 1 ∨ j ≠ 1 := by omega
    have h2 : j ≠ 1 ∨ i ≠ 1 := by omega
    rw [h0 i j h1, h0 j i h2]

theorem main_proof : ∀ n i j : ℕ, classCount n i j = classCount n j i := by
  intro n i j
  rcases n with _ | _ | _ | n'
  · exact classCount_zero i j
  · exact classCount_one i j
  · exact classCount_two i j
  · exact classCount_symm_of_ge_three (by omega) i j

end OMA.P_arxiv_2505_03665

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_03665.main :=
  OMA.P_arxiv_2505_03665.main_proof
