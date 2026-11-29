import OMAStatements.S_arxiv_2604_25214
import Mathlib

namespace OMA.P_arxiv_2604_25214

open scoped BigOperators
open OMA.S_arxiv_2604_25214

/-!
### Section 1: Orbit-Period Divisibility Lemma
-/

private lemma dvd_card_of_period {α : Type*} [DecidableEq α] (m : ℕ) (hm : 0 < m)
    (B : Finset α) (φ : α → α)
    (hmap : ∀ x ∈ B, φ x ∈ B)
    (hper : ∀ x ∈ B, φ^[m] x = x)
    (hfree : ∀ x ∈ B, ∀ d, 0 < d → d < m → φ^[d] x ≠ x) :
    m ∣ B.card := by
  generalize hn : B.card = n
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hn; simp
    · have hiter_mem : ∀ k : ℕ, φ^[k] x ∈ B := by
        intro k
        induction k with
        | zero => exact hx
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact hmap _ ihk
      set O : Finset α := (Finset.range m).image (fun k => φ^[k] x)
      have hO_sub : O ⊆ B := by
        intro y hy
        simp only [O, Finset.mem_image, Finset.mem_range] at hy
        rcases hy with ⟨k, _, rfl⟩
        exact hiter_mem k
      have hO_card : O.card = m := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        by_contra hne
        have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
        have haux : ∀ a b, a < b → b < m → φ^[a] x = φ^[b] x → False := by
          intro a b hab hbm heq
          have h1 := congr_arg (fun y => φ^[m - a] y) heq
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            show m - a + a = m by omega, hper x hx,
            show m - a + b = (b - a) + m by omega, Function.iterate_add_apply, hper x hx] at h1
          exact hfree x hx (b - a) (by omega) (by omega) h1.symm
        rcases hlt_or with hlt | hgt
        · exact haux i j hlt hj hij
        · exact haux j i hgt hi hij.symm
      have hmap' : ∀ y ∈ B \ O, φ y ∈ B \ O := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hmap y hy.1, fun hφO => hy.2 ?_⟩
        simp only [O, Finset.mem_image, Finset.mem_range] at hφO ⊢
        rcases hφO with ⟨k, hk, hkx⟩
        cases k with
        | zero =>
          refine ⟨m - 1, by omega, ?_⟩
          have h1 : x = φ y := hkx
          calc φ^[m - 1] x = φ^[m - 1] (φ y) := by rw [h1]
            _ = φ^[m - 1 + 1] y := (Function.iterate_succ_apply φ (m - 1) y).symm
            _ = φ^[m] y := by rw [show m - 1 + 1 = m by omega]
            _ = y := hper y hy.1
        | succ k' =>
          refine ⟨k', by omega, ?_⟩
          have h1 : φ (φ^[k'] x) = φ y := by rwa [← Function.iterate_succ_apply' φ k' x]
          have h2 := congr_arg (fun z => φ^[m - 1] z) h1
          have hm1 : (m - 1).succ = m := by omega
          rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
            hm1, hper _ (hiter_mem k'), hper y hy.1] at h2
          exact h2
      have hcard_eq : (B \ O).card + m = B.card := by
        rw [← hO_card, Finset.card_sdiff_add_card_eq_card hO_sub]
      have hdvd' : m ∣ (B \ O).card := by
        refine ih (B \ O).card (by omega) (B \ O) hmap'
          (fun y hy => hper y (Finset.mem_sdiff.mp hy).1)
          (fun y hy => hfree y (Finset.mem_sdiff.mp hy).1) rfl
      rw [← hn, ← hcard_eq]
      exact dvd_add hdvd' (dvd_refl m)

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1

private lemma card_modEq_fixed_of_prime_period {α : Type*} [DecidableEq α]
    (p : ℕ) (hp : p.Prime) (A : Finset α) (φ : α → α)
    (hmap : ∀ x ∈ A, φ x ∈ A)
    (hper : ∀ x ∈ A, φ^[p] x = x) :
    A.card ≡ (A.filter (fun x => φ x = x)).card [MOD p] := by
  set F := A.filter (fun x => φ x = x)
  set B := A.filter (fun x => φ x ≠ x)
  have hsplit : F.card + B.card = A.card := by
    simpa [F, B] using card_filter_add_card_filter_not' A (fun x => φ x = x)
  have hmapB : ∀ x ∈ B, φ x ∈ B := by
    intro x hx
    simp only [B, Finset.mem_filter] at hx ⊢
    refine ⟨hmap x hx.1, fun hfix => hx.2 ?_⟩
    set q := p - 1
    have hp1 : q.succ = p := by have := hp.pos; omega
    calc φ x = φ^[p] (φ x) := (hper _ (hmap x hx.1)).symm
      _ = φ^[q] (φ (φ x)) := by rw [← hp1, Function.iterate_succ_apply]
      _ = φ^[q] (φ x) := by rw [hfix]
      _ = φ^[p] x := by rw [← Function.iterate_succ_apply, hp1]
      _ = x := hper x hx.1
  have hperB : ∀ x ∈ B, φ^[p] x = x := fun x hx => hper x (Finset.mem_filter.mp hx).1
  have hfreeB : ∀ x ∈ B, ∀ d, 0 < d → d < p → φ^[d] x ≠ x := by
    intro x hx d hd0 hdp hdx
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    have hxne : φ x ≠ x := (Finset.mem_filter.mp hx).2
    have hmul_d : ∀ r : ℕ, φ^[r * d] x = x := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hdx, ihr]
    have hmul_p : ∀ q : ℕ, φ^[q * p] x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hper x hxA, ihq]
    have hcop : Nat.Coprime d p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
        Nat.not_lt.mpr (Nat.le_of_dvd hd0 hdvd) hdp
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d p).mpr hcop
    set k : ℕ := (u⁻¹ : (ZMod p)ˣ).val.val
    have hkd : (k * d : ZMod p) = 1 := by
      have hkcast : (k : ZMod p) = (u⁻¹ : (ZMod p)ˣ).val := ZMod.natCast_zmod_val _
      rw [hkcast, ← hu]
      exact Units.inv_mul u
    have hmod : (k * d) % p = 1 := by
      have h1 : ((k * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hkd
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp.one_lt] at h2
      exact h2
    have hdiv : k * d = 1 + (k * d / p) * p := by
      have h := Nat.div_add_mod (k * d) p
      rw [hmod] at h
      linarith
    have hfx : φ x = x := by
      calc φ x = φ (φ^[(k * d / p) * p] x) := by rw [hmul_p]
        _ = φ^[1 + (k * d / p) * p] x := by rw [Function.iterate_add_apply, Function.iterate_one]
        _ = φ^[k * d] x := by rw [← hdiv]
        _ = x := hmul_d k
    exact hxne hfx
  have hdvd : p ∣ B.card := dvd_card_of_period p hp.pos B φ hmapB hperB hfreeB
  rcases hdvd with ⟨q, hq⟩
  rw [Nat.ModEq, ← hsplit, hq, Nat.add_mul_mod_self_left]

/-!
### Section 2: Perfect Difference Sets in `ZMod v` and Hall's Multiplier Theorem
-/

private structure FinPDS (v : ℕ) (S : Finset (ZMod v)) : Prop where
  inj : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → c ≠ d → a - b = c - d → a = c ∧ b = d
  surj : ∀ x : ZMod v, x ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b = x

private lemma finPDS_of_isPerfectDifferenceSet {D : Set ℕ} {v : ℕ} [NeZero v]
    (hD : IsPerfectDifferenceSet D v) :
    ∃ S : Finset (ZMod v),
      FinPDS v S ∧
      S.card * (S.card - 1) + 1 = v ∧
      (∀ a ∈ D, (a : ZMod v) ∈ S) ∧
      (∀ A : Finset ℕ, (A : Set ℕ) ⊆ D → A.card ≤ S.card) := by
  have hinjD : Set.InjOn (Nat.cast : ℕ → ZMod v) D := by
    intro a ha b hb hab
    by_contra hne
    have hmem : (a, b) ∈ D.offDiag := ⟨ha, hb, hne⟩
    have hnz : (a : ZMod v) - (b : ZMod v) ≠ 0 := hD.1 hmem
    exact hnz (sub_eq_zero.mpr hab)
  have hfinD : D.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinjD
  set Df : Finset ℕ := hfinD.toFinset
  set S : Finset (ZMod v) := Df.image (Nat.cast : ℕ → ZMod v)
  have hmemD : ∀ a : ℕ, a ∈ Df ↔ a ∈ D := fun a => hfinD.mem_toFinset
  have hcardS : S.card = Df.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    exact hinjD ((hmemD a).mp ha) ((hmemD b).mp hb) hab
  have hPDS : FinPDS v S := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc d hd hab hcd heq
      simp only [S, Finset.mem_image] at ha hb hc hd
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      rcases hc with ⟨c', hc', rfl⟩
      rcases hd with ⟨d', hd', rfl⟩
      have hab' : a' ≠ b' := fun h => hab (by rw [h])
      have hcd' : c' ≠ d' := fun h => hcd (by rw [h])
      have hpair := hD.2.1 (x₁ := (a', b')) (x₂ := (c', d'))
        ⟨(hmemD a').mp ha', (hmemD b').mp hb', hab'⟩
        ⟨(hmemD c').mp hc', (hmemD d').mp hd', hcd'⟩ heq
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · intro x hx
      obtain ⟨⟨a', b'⟩, ⟨ha', hb', hab'⟩, heq⟩ := hD.2.2 hx
      dsimp only at heq
      refine ⟨(a' : ZMod v), Finset.mem_image_of_mem _ ((hmemD a').mpr ha'),
        (b' : ZMod v), Finset.mem_image_of_mem _ ((hmemD b').mpr hb'), ?_, heq⟩
      intro h
      exact hx (by rw [← heq, h, sub_self])
  have hcard_eq : S.card * (S.card - 1) + 1 = v := by
    have hbij : Finset.card S.offDiag = Finset.card (Finset.univ.erase (0 : ZMod v)) := by
      refine Finset.card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at hp ⊢
        exact sub_ne_zero.mpr hp.2.2
      · intro ⟨a, b⟩ h1 ⟨c, d⟩ h2 heq
        simp only [Finset.mem_offDiag] at h1 h2
        rcases hPDS.inj a h1.1 b h1.2.1 c h2.1 d h2.2.1 h1.2.2 h2.2.2 heq with ⟨rfl, rfl⟩
        rfl
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        obtain ⟨a, ha, b, hb, hab, heq⟩ := hPDS.surj x hx
        exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, heq⟩
    rw [Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card] at hbij
    have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hvpos : 0 < v := NeZero.pos v
    omega
  refine ⟨S, hPDS, hcard_eq, ?_, ?_⟩
  · intro a ha
    exact Finset.mem_image_of_mem _ ((hmemD a).mpr ha)
  · intro A hAD
    rw [hcardS]
    refine Finset.card_le_card fun a ha => (hmemD a).mpr (hAD ha)

private lemma hall_multiplier {v n p : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hn : 0 < n) (hcard : S.card = n + 1) (hv : v = n ^ 2 + n + 1)
    (hPDS : FinPDS v S) (hp : p.Prime) (hpdvd : p ∣ n) :
    ∃ s : ZMod v, ∀ a ∈ S, (p : ZMod v) * a - s ∈ S := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set c : ZMod v → ℕ := fun g =>
    ((S ×ˢ S).filter (fun ab => (p : ZMod v) * ab.1 - ab.2 = g)).card
  have hc_sum : ∑ g : ZMod v, c g = (n + 1) ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := S ×ˢ S) (t := (Finset.univ : Finset (ZMod v)))
      (f := fun ab : ZMod v × ZMod v => (p : ZMod v) * ab.1 - ab.2)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_product, hcard, ← sq] at h
    exact h.symm
  have hcop : Nat.Coprime p v := by
    refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have h1 : p ∣ n ^ 2 + n := dvd_add (dvd_pow hpdvd (by omega)) hpdvd
    have h2 : p ∣ 1 := by
      have := (Nat.dvd_add_right h1).mp (hv ▸ hdvd)
      exact this
    exact hp.not_dvd_one h2
  have hp_unit : IsUnit (p : ZMod v) := (ZMod.isUnit_iff_coprime p v).mpr hcop
  have hc_sq : ∑ g : ZMod v, c g ^ 2 = n ^ 2 + 2 * n + v := by
    set Q : Finset ((ZMod v × ZMod v) × (ZMod v × ZMod v)) :=
      ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => (p : ZMod v) * q.1.1 - q.1.2 = (p : ZMod v) * q.2.1 - q.2.2)
    have hQ_sum : Q.card = ∑ g : ZMod v, c g ^ 2 := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := Q) (t := (Finset.univ : Finset (ZMod v)))
        (f := fun q => (p : ZMod v) * q.1.1 - q.1.2)
        (fun _ _ => Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨ab1, ab2⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hg⟩
        exact ⟨⟨h1, hg⟩, ⟨h2, heq.symm.trans hg⟩⟩
      · rintro ⟨⟨h1, hg1⟩, ⟨h2, hg2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hg1.trans hg2.symm⟩, hg1⟩
    set Qeq := Q.filter (fun q => q.1.1 = q.2.1)
    set Qne := Q.filter (fun q => q.1.1 ≠ q.2.1)
    have hQ_split : Qeq.card + Qne.card = Q.card :=
      card_filter_add_card_filter_not' Q (fun q => q.1.1 = q.2.1)
    have hQeq : Qeq.card = (n + 1) ^ 2 := by
      have hbij : Qeq.card = (S ×ˢ S).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          simp only [Qeq, Q, Finset.mem_filter, Finset.mem_product] at hq
          exact Finset.mem_product.mpr hq.1.1.1
        · intro q1 hq1 q2 hq2 heq
          simp only [Qeq, Q, Finset.mem_filter, Finset.mem_product] at hq1 hq2
          have hb1 : q1.1.2 = q1.2.2 := by
            have h := hq1.1.2
            rw [hq1.2] at h
            exact sub_right_inj.mp h
          have hb2 : q2.1.2 = q2.2.2 := by
            have h := hq2.1.2
            rw [hq2.2] at h
            exact sub_right_inj.mp h
          have h2eq : q1.2 = q2.2 := Prod.ext (by rw [← hq1.2, ← hq2.2, heq]) (by rw [← hb1, ← hb2, heq])
          exact Prod.ext heq h2eq
        · intro ab hab
          refine ⟨(ab, ab), ?_, rfl⟩
          simp only [Qeq, Q, Finset.mem_filter, Finset.mem_product] at hab ⊢
          exact ⟨⟨⟨hab, hab⟩, trivial⟩, trivial⟩
      rw [hbij, Finset.card_product, hcard, ← sq]
    have hQne : Qne.card = v - 1 := by
      have hbij : Qne.card = S.offDiag.card := by
        refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
        · intro q hq
          simp only [Qne, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag] at hq ⊢
          exact ⟨hq.1.1.1.1, hq.1.1.2.1, hq.2⟩
        · intro q1 hq1 q2 hq2 heq
          simp only [Qne, Q, Finset.mem_filter, Finset.mem_product] at hq1 hq2
          rcases Prod.mk.inj heq with ⟨ha1, ha2⟩
          have hdiff1 : q1.1.2 - q1.2.2 = (p : ZMod v) * (q1.1.1 - q1.2.1) := by
            have := hq1.1.2; linear_combination -this
          have hdiff2 : q2.1.2 - q2.2.2 = (p : ZMod v) * (q2.1.1 - q2.2.1) := by
            have := hq2.1.2; linear_combination -this
          have hnz : (p : ZMod v) * (q1.1.1 - q1.2.1) ≠ 0 := by
            intro hz
            exact hq1.2 (sub_eq_zero.mp (hp_unit.mul_right_eq_zero.mp hz))
          have hb1ne : q1.1.2 ≠ q1.2.2 := fun h => hnz (by rw [← hdiff1, h, sub_self])
          have hb2ne : q2.1.2 ≠ q2.2.2 := fun h => hnz (by rw [ha1, ha2, ← hdiff2, h, sub_self])
          have hbeq := hPDS.inj q1.1.2 hq1.1.1.1.2 q1.2.2 hq1.1.1.2.2
            q2.1.2 hq2.1.1.1.2 q2.2.2 hq2.1.1.2.2 hb1ne hb2ne
            (by rw [hdiff1, hdiff2, ha1, ha2])
          exact Prod.ext (Prod.ext ha1 hbeq.1) (Prod.ext ha2 hbeq.2)
        · intro ⟨a1, a2⟩ ha
          simp only [Finset.mem_offDiag] at ha
          have hnz : (p : ZMod v) * (a1 - a2) ≠ 0 := by
            intro hz
            exact ha.2.2 (sub_eq_zero.mp (hp_unit.mul_right_eq_zero.mp hz))
          obtain ⟨b1, hb1, b2, hb2, _, hdiff⟩ := hPDS.surj _ hnz
          refine ⟨((a1, b1), (a2, b2)), ?_, rfl⟩
          simp only [Qne, Q, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨⟨⟨ha.1, hb1⟩, ⟨ha.2.1, hb2⟩⟩, ?_⟩, ha.2.2⟩
          linear_combination -hdiff
      rw [hbij, Finset.offDiag_card, hcard]
      have : (n + 1) * (n + 1) - (n + 1) = n ^ 2 + n := by
        have h1 : (n + 1) * (n + 1) = n ^ 2 + n + (n + 1) := by ring
        omega
      omega
    rw [← hQ_sum, ← hQ_split, hQeq, hQne]
    have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have hvpos : 1 ≤ v := by omega
    omega
  have hc_mod : ∀ g : ZMod v, c g ≡ 1 [MOD p] := by
    intro g
    set T : Finset ((ZMod p → ZMod v) × ZMod v) :=
      (Fintype.piFinset (fun _ : ZMod p => S) ×ˢ S).filter
        (fun xb => (∑ i : ZMod p, xb.1 i) - xb.2 = g)
    set rot : ((ZMod p → ZMod v) × ZMod v) → ((ZMod p → ZMod v) × ZMod v) :=
      fun xb => (fun i => xb.1 (i + 1), xb.2)
    have hrot_iter : ∀ (k : ℕ) (xb : (ZMod p → ZMod v) × ZMod v),
        rot^[k] xb = (fun i => xb.1 (i + (k : ZMod p)), xb.2) := by
      intro k
      induction k with
      | zero => intro xb; ext <;> simp
      | succ k ihk =>
        intro xb
        rw [Function.iterate_succ_apply', ihk]
        simp only [rot, Nat.cast_succ]
        refine Prod.ext (funext fun i => ?_) rfl
        exact congr_arg xb.1 (by ring)
    have hrot_map : ∀ xb ∈ T, rot xb ∈ T := by
      intro xb hxb
      simp only [T, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hxb ⊢
      refine ⟨⟨fun i => hxb.1.1 (i + 1), hxb.1.2⟩, ?_⟩
      have hsum : ∑ i : ZMod p, xb.1 (i + 1) = ∑ i : ZMod p, xb.1 i :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) xb.1
      rw [hsum]
      exact hxb.2
    have hrot_per : ∀ xb ∈ T, rot^[p] xb = xb := by
      intro xb _
      rw [hrot_iter p xb]
      simp only [ZMod.natCast_self, add_zero]
    have hmod1 : T.card ≡ (T.filter (fun xb => rot xb = xb)).card [MOD p] :=
      card_modEq_fixed_of_prime_period p hp T rot hrot_map hrot_per
    have hfix_card : (T.filter (fun xb => rot xb = xb)).card = c g := by
      refine Finset.card_bij (fun xb _ => (xb.1 0, xb.2)) ?_ ?_ ?_
      · intro xb hxb
        simp only [T, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hxb ⊢
        have hconst : ∀ i : ZMod p, xb.1 i = xb.1 0 := by
          have hstep : ∀ i : ZMod p, xb.1 (i + 1) = xb.1 i := fun i =>
            congr_fun (Prod.mk.inj hxb.2).1 i
          have hnat : ∀ k : ℕ, xb.1 (k : ZMod p) = xb.1 0 := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk => rw [Nat.cast_succ, hstep, ihk]
          intro i
          rw [← ZMod.natCast_zmod_val i, hnat]
        refine ⟨⟨hxb.1.1.1 0, hxb.1.1.2⟩, ?_⟩
        have hsum : ∑ i : ZMod p, xb.1 i = (p : ZMod v) * xb.1 0 := by
          rw [Finset.sum_congr rfl fun i _ => hconst i, Finset.sum_const, Finset.card_univ,
            ZMod.card, nsmul_eq_mul]
        rw [← hsum]
        exact hxb.1.2
      · intro xb1 h1 xb2 h2 heq
        simp only [Finset.mem_filter] at h1 h2
        rcases Prod.mk.inj heq with ⟨h0, hb⟩
        have hc1 : ∀ i : ZMod p, xb1.1 i = xb1.1 0 := by
          have hstep : ∀ i : ZMod p, xb1.1 (i + 1) = xb1.1 i := fun i =>
            congr_fun (Prod.mk.inj h1.2).1 i
          have hnat : ∀ k : ℕ, xb1.1 (k : ZMod p) = xb1.1 0 := by
            intro k; induction k with
            | zero => simp
            | succ k ihk => rw [Nat.cast_succ, hstep, ihk]
          intro i; rw [← ZMod.natCast_zmod_val i, hnat]
        have hc2 : ∀ i : ZMod p, xb2.1 i = xb2.1 0 := by
          have hstep : ∀ i : ZMod p, xb2.1 (i + 1) = xb2.1 i := fun i =>
            congr_fun (Prod.mk.inj h2.2).1 i
          have hnat : ∀ k : ℕ, xb2.1 (k : ZMod p) = xb2.1 0 := by
            intro k; induction k with
            | zero => simp
            | succ k ihk => rw [Nat.cast_succ, hstep, ihk]
          intro i; rw [← ZMod.natCast_zmod_val i, hnat]
        exact Prod.ext (funext fun i => by rw [hc1 i, hc2 i, h0]) hb
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product] at hab
        refine ⟨(fun _ => a, b), ?_, rfl⟩
        simp only [T, rot, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
        refine ⟨⟨⟨fun _ => hab.1.1, hab.1.2⟩, ?_⟩, trivial⟩
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        exact hab.2
    have hmod2 : T.card ≡ 1 [MOD p] := by
      set Rest := {i : ZMod p // i ≠ 0}
      set Y : Finset (Rest → ZMod v) := Fintype.piFinset (fun _ : Rest => S)
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := T) (t := Y)
        (f := fun xb => fun i : Rest => xb.1 i.1)
        (fun xb hxb => by
          simp only [T, Y, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Fintype.mem_piFinset] at hxb ⊢
          intro i; exact hxb.1.1 i.1)
      have hterm : ∀ y ∈ Y,
          (T.filter (fun xb => (fun i : Rest => xb.1 i.1) = y)).card ≡ 1 [MOD p] := by
        intro y hy
        set r : ZMod v := g - ∑ i : Rest, y i
        have hfbij : (T.filter (fun xb => (fun i : Rest => xb.1 i.1) = y)).card =
            ((S ×ˢ S).filter (fun ab => ab.1 - ab.2 = r)).card := by
          refine Finset.card_bij (fun xb _ => (xb.1 0, xb.2)) ?_ ?_ ?_
          · intro xb hxb
            simp only [T, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hxb ⊢
            refine ⟨⟨hxb.1.1.1 0, hxb.1.1.2⟩, ?_⟩
            have hsum_split : ∑ i : ZMod p, xb.1 i = xb.1 0 + ∑ i : Rest, y i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
              congr 1
              have hsub : ∑ i ∈ Finset.univ.erase (0 : ZMod p), xb.1 i = ∑ i : Rest, xb.1 i.1 := by
                rw [← Finset.sum_subtype (Finset.univ.erase (0 : ZMod p))
                  (p := fun i : ZMod p => i ≠ 0) (fun i => by simp)]
              rw [hsub]
              exact Finset.sum_congr rfl fun i _ => congr_fun hxb.2 i
            have := hxb.1.2
            rw [hsum_split] at this
            simp only [r]
            linear_combination this
          · intro xb1 h1 xb2 h2 heq
            simp only [Finset.mem_filter] at h1 h2
            rcases Prod.mk.inj heq with ⟨h0, hb⟩
            refine Prod.ext (funext fun i => ?_) hb
            by_cases hi : i = 0
            · subst hi; exact h0
            · have h1i := congr_fun h1.2 ⟨i, hi⟩
              have h2i := congr_fun h2.2 ⟨i, hi⟩
              exact h1i.trans h2i.symm
          · intro ⟨a, b⟩ hab
            simp only [Finset.mem_filter, Finset.mem_product] at hab
            set x : ZMod p → ZMod v := fun i => if h : i = 0 then a else y ⟨i, h⟩
            refine ⟨(x, b), ?_, by simp [x]⟩
            simp only [T, Y, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hy ⊢
            refine ⟨⟨⟨?_, hab.1.2⟩, ?_⟩, ?_⟩
            · intro i
              by_cases hi : i = 0
              · simp [x, hi, hab.1.1]
              · simp [x, hi, hy ⟨i, hi⟩]
            · have hsum_split : ∑ i : ZMod p, x i = a + ∑ i : Rest, y i := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
                simp only [x, ↓reduceDIte]
                congr 1
                have hsub : ∑ i ∈ Finset.univ.erase (0 : ZMod p), x i = ∑ i : Rest, x i.1 := by
                  rw [← Finset.sum_subtype (Finset.univ.erase (0 : ZMod p))
                    (p := fun i : ZMod p => i ≠ 0) (fun i => by simp)]
                rw [hsub]
                exact Finset.sum_congr rfl fun i _ => by simp [x, i.2]
              rw [hsum_split]
              have := hab.2
              simp only [r] at this
              linear_combination this
            · funext i; simp [x, i.2]
        rw [hfbij]
        by_cases hr0 : r = 0
        · rw [hr0]
          have heq : ((S ×ˢ S).filter (fun ab => ab.1 - ab.2 = 0)).card = S.card := by
            refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
            · intro ab hab; exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
            · intro ab1 h1 ab2 h2 heq
              have e1 : ab1.1 = ab1.2 := sub_eq_zero.mp (Finset.mem_filter.mp h1).2
              have e2 : ab2.1 = ab2.2 := sub_eq_zero.mp (Finset.mem_filter.mp h2).2
              exact Prod.ext heq (by rw [← e1, ← e2, heq])
            · intro a ha
              exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, sub_self a⟩, rfl⟩
          rw [heq, hcard]
          rcases hpdvd with ⟨q, rfl⟩
          rw [Nat.ModEq, Nat.mul_add_mod_self_left]
        · obtain ⟨a, ha, b, hb, hab, hdiff⟩ := hPDS.surj r hr0
          have heq : (S ×ˢ S).filter (fun ab => ab.1 - ab.2 = r) = {(a, b)} := by
            ext ⟨c, d⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hc, hd⟩, hcd⟩
              have hne : c ≠ d := fun h => hr0 (by rw [← hcd, h, sub_self])
              exact hPDS.inj c hc d hd a ha b hb hne hab (hcd.trans hdiff.symm)
            · rintro ⟨rfl, rfl⟩
              exact ⟨⟨ha, hb⟩, hdiff⟩
          rw [heq, Finset.card_singleton]
      have hsum_mod : (∑ y ∈ Y, (T.filter (fun xb => (fun i : Rest => xb.1 i.1) = y)).card) ≡
          ∑ _y ∈ Y, 1 [MOD p] := by
        have h1 : ∀ s : Finset (Rest → ZMod v), s ⊆ Y →
            (∑ y ∈ s, (T.filter (fun xb => (fun i : Rest => xb.1 i.1) = y)).card) ≡
              ∑ _y ∈ s, 1 [MOD p] := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [Nat.ModEq]
          | insert a s ha ih =>
            intro hsub
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (hterm a (hsub (Finset.mem_insert_self a s))).add
              (ih (Finset.Subset.trans (Finset.subset_insert a s) hsub))
        exact h1 Y (Finset.Subset.refl Y)
      rw [hfib]
      refine hsum_mod.trans ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hYcard : Y.card = (n + 1) ^ Fintype.card Rest := by
        simp [Y, Fintype.card_piFinset, hcard]
      rw [hYcard]
      have h1mod : n + 1 ≡ 1 [MOD p] := by
        rcases hpdvd with ⟨q, rfl⟩
        rw [Nat.ModEq, Nat.mul_add_mod_self_left]
      simpa using h1mod.pow (Fintype.card Rest)
    rw [hfix_card] at hmod1
    exact hmod1.symm.trans hmod2
  have hc_ge : ∀ g : ZMod v, 1 ≤ c g := by
    intro g
    have hm := hc_mod g
    by_contra hlt
    have h0 : c g = 0 := by omega
    rw [h0] at hm
    have h1 : 0 % p = 1 % p := hm
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h1
    omega
  set d : ZMod v → ℕ := fun g => c g - 1
  have hd_sum : ∑ g : ZMod v, d g = n := by
    have hadd : (∑ g : ZMod v, d g) + v = ∑ g : ZMod v, c g := by
      have h1 : (∑ g : ZMod v, d g) + ∑ _g : ZMod v, 1 = ∑ g : ZMod v, c g := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        have := hc_ge g; simp only [d]; omega
      simpa [ZMod.card] using h1
    rw [hc_sum] at hadd
    have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  have hd_sq : ∑ g : ZMod v, d g ^ 2 = n ^ 2 := by
    have hZ : ∑ g : ZMod v, ((d g : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
      have hterm : ∀ g : ZMod v, (d g : ℤ) ^ 2 = (c g : ℤ) ^ 2 - 2 * (c g : ℤ) + 1 := by
        intro g
        have h1 : (d g : ℤ) = (c g : ℤ) - 1 := by
          have := hc_ge g
          simp only [d]; omega
        rw [h1]; ring
      rw [Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have hsumZ : (∑ g : ZMod v, (c g : ℤ)) = ((n : ℤ) + 1) ^ 2 := by exact_mod_cast hc_sum
      have hsqZ : (∑ g : ZMod v, (c g : ℤ) ^ 2) = (n : ℤ) ^ 2 + 2 * (n : ℤ) + (v : ℤ) := by
        exact_mod_cast hc_sq
      have hvZ : (v : ℤ) = (n : ℤ) ^ 2 + (n : ℤ) + 1 := by exact_mod_cast hv
      rw [hsumZ, hsqZ, hvZ]; ring
    exact_mod_cast hZ
  have hprod_zero : ∀ g h : ZMod v, g ≠ h → d g * d h = 0 := by
    have hexp : (∑ g : ZMod v, d g) ^ 2 =
        (∑ g : ZMod v, d g ^ 2) + ∑ g : ZMod v, ∑ h ∈ Finset.univ.erase g, d g * d h := by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ g), sq]
    rw [hd_sum, hd_sq] at hexp
    have hrest : ∑ g : ZMod v, ∑ h ∈ Finset.univ.erase g, d g * d h = 0 := by omega
    intro g h hne
    have h1 := (Finset.sum_eq_zero_iff.mp hrest) g (Finset.mem_univ g)
    exact (Finset.sum_eq_zero_iff.mp h1) h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ h⟩)
  have hex_s : ∃ s : ZMod v, d s ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ g : ZMod v, d g = 0 := Finset.sum_eq_zero fun g _ => hall g
    omega
  obtain ⟨s, hs⟩ := hex_s
  have hother : ∀ g : ZMod v, g ≠ s → d g = 0 := by
    intro g hgs
    rcases mul_eq_zero.mp (hprod_zero s g hgs.symm) with h1 | h2
    · exact absurd h1 hs
    · exact h2
  have hds : d s = n := by
    rw [← hd_sum]
    symm
    refine Finset.sum_eq_single s (fun g _ hgs => hother g hgs) (fun h => absurd (Finset.mem_univ s) h)
  have hcs : c s = S.card := by
    have := hc_ge s
    simp only [d] at hds
    omega
  refine ⟨s, ?_⟩
  set S' : Finset (ZMod v) := S.filter (fun a => (p : ZMod v) * a - s ∈ S)
  have hS'_card : S'.card = c s := by
    refine Finset.card_bij (fun a _ => (a, (p : ZMod v) * a - s)) ?_ ?_ ?_
    · intro a ha
      simp only [S', Finset.mem_filter, Finset.mem_product] at ha ⊢
      exact ⟨⟨ha.1, ha.2⟩, by ring⟩
    · intro a1 _ a2 _ heq; exact (Prod.mk.inj heq).1
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      have hb : b = (p : ZMod v) * a - s := by linear_combination -hab.2
      refine ⟨a, ?_, Prod.ext rfl hb.symm⟩
      simp only [S', Finset.mem_filter]
      exact ⟨hab.1.1, hb ▸ hab.1.2⟩
  have hS'_eq : S' = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  intro a ha
  rw [← hS'_eq] at ha
  exact (Finset.mem_filter.mp ha).2

/-!
### Section 3: Orbit-Size Obstructions and Table Checker
-/

private lemma pow2_ne_one_43 : ∀ d : Fin 14, 0 < d.val → (2 : ZMod 43) ^ d.val ≠ 1 := by decide
private lemma pow2_ne_one_37 : ∀ d : Fin 36, 0 < d.val → (2 : ZMod 37) ^ d.val ≠ 1 := by decide

private lemma no_pds_v43 (S : Finset (ZMod 43)) (hcard : S.card = 7) (hPDS : FinPDS 43 S) : False := by
  obtain ⟨s, hs⟩ := hall_multiplier (v := 43) (n := 6) (p := 2) (by omega) hcard (by norm_num)
    hPDS Nat.prime_two (by norm_num)
  set φ : ZMod 43 → ZMod 43 := fun x => 2 * x - s
  have hfix : φ s = s := by simp only [φ]; ring
  set B : Finset (ZMod 43) := S.erase s
  have hmapB : ∀ x ∈ B, φ x ∈ B := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    refine ⟨?_, hs x hx.2⟩
    intro heq
    have h2x : (2 : ZMod 43) * (x - s) = 0 := by
      simp only [φ] at heq; linear_combination heq
    have hunit : IsUnit (2 : ZMod 43) := by decide
    exact hx.1 (sub_eq_zero.mp (hunit.mul_right_eq_zero.mp h2x))
  have hiter_formula : ∀ (k : ℕ) (x : ZMod 43), φ^[k] x - s = (2 : ZMod 43) ^ k * (x - s) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ihk =>
      intro x
      rw [Function.iterate_succ_apply', pow_succ']
      calc φ (φ^[k] x) - s = 2 * (φ^[k] x - s) := by simp only [φ]; ring
        _ = 2 * (2 ^ k * (x - s)) := by rw [ihk]
        _ = 2 * 2 ^ k * (x - s) := by ring
  have hperB : ∀ x ∈ B, φ^[14] x = x := by
    intro x _
    have h1 := hiter_formula 14 x
    have h2 : (2 : ZMod 43) ^ 14 = 1 := by decide
    rw [h2, one_mul] at h1
    linear_combination h1
  have hfreeB : ∀ x ∈ B, ∀ d, 0 < d → d < 14 → φ^[d] x ≠ x := by
    intro x hx d hd0 hd14 hdx
    have hxne : x ≠ s := (Finset.mem_erase.mp hx).1
    have h1 := hiter_formula d x
    rw [hdx] at h1
    have h2 : ((2 : ZMod 43) ^ d - 1) * (x - s) = 0 := by linear_combination -h1
    have : Fact (Nat.Prime 43) := ⟨by decide⟩
    rcases mul_eq_zero.mp h2 with hpow | hxs
    · exact pow2_ne_one_43 ⟨d, hd14⟩ hd0 (sub_eq_zero.mp hpow)
    · exact hxne (sub_eq_zero.mp hxs)
  have hdvd : 14 ∣ B.card := dvd_card_of_period 14 (by omega) B φ hmapB hperB hfreeB
  have hBcard : B.card = 6 ∨ B.card = 7 := by
    by_cases hmem : s ∈ S
    · left; simp only [B]; rw [Finset.card_erase_of_mem hmem, hcard]
    · right; simp only [B]; rw [Finset.erase_eq_of_notMem hmem, hcard]
  rcases hBcard with hB | hB <;> rw [hB] at hdvd <;> omega

private lemma no_pds_v111 (S : Finset (ZMod 111)) (hcard : S.card = 11) (hPDS : FinPDS 111 S) : False := by
  obtain ⟨s, hs⟩ := hall_multiplier (v := 111) (n := 10) (p := 2) (by omega) hcard (by norm_num)
    hPDS Nat.prime_two (by norm_num)
  set φ : ZMod 111 → ZMod 111 := fun x => 2 * x - s
  set E : Finset (ZMod 111) := {s, s + 37, s + 74}
  set B : Finset (ZMod 111) := S \ E
  have hiter_formula : ∀ (k : ℕ) (x : ZMod 111), φ^[k] x - s = (2 : ZMod 111) ^ k * (x - s) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ihk =>
      intro x
      rw [Function.iterate_succ_apply', pow_succ']
      calc φ (φ^[k] x) - s = 2 * (φ^[k] x - s) := by simp only [φ]; ring
        _ = 2 * (2 ^ k * (x - s)) := by rw [ihk]
        _ = 2 * 2 ^ k * (x - s) := by ring
  have hmapB : ∀ x ∈ B, φ x ∈ B := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨hs x hx.1, fun hφE => hx.2 ?_⟩
    have h56 : (56 : ZMod 111) * 2 = 1 := by decide
    have hstep : ∀ y : ZMod 111, (2 : ZMod 111) * y ∈ ({0, 37, 74} : Finset (ZMod 111)) →
        y ∈ ({0, 37, 74} : Finset (ZMod 111)) := by
      intro y hy
      have hy' : y = (56 : ZMod 111) * ((2 : ZMod 111) * y) := by
        rw [← mul_assoc, h56, one_mul]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with h | h | h
      · left; rw [hy', h]; decide
      · right; right; rw [hy', h]; decide
      · right; left; rw [hy', h]; decide
    have hmemE : x - s ∈ ({0, 37, 74} : Finset (ZMod 111)) := by
      apply hstep
      have h1 : (2 : ZMod 111) * (x - s) = φ x - s := by simp only [φ]; ring
      rw [h1]
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at hφE ⊢
      rcases hφE with h | h | h <;> rw [h] <;> simp
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hmemE ⊢
    rcases hmemE with h | h | h
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; linear_combination h
  have hperB : ∀ x ∈ B, φ^[36] x = x := by
    intro x _
    have h1 := hiter_formula 36 x
    have h2 : (2 : ZMod 111) ^ 36 = 1 := by decide
    rw [h2, one_mul] at h1
    linear_combination h1
  have hfreeB : ∀ x ∈ B, ∀ d, 0 < d → d < 36 → φ^[d] x ≠ x := by
    intro x hx d hd0 hd36 hdx
    have hxnotE : x ∉ E := (Finset.mem_sdiff.mp hx).2
    have h1 := hiter_formula d x
    rw [hdx] at h1
    have h2 : ((2 : ZMod 111) ^ d - 1) * (x - s) = 0 := by linear_combination -h1
    let f : ZMod 111 →+* ZMod 37 := ZMod.castHom (show 37 ∣ 111 by norm_num) (ZMod 37)
    have hf : ((2 : ZMod 37) ^ d - 1) * f (x - s) = 0 := by
      have h0 := congr_arg f h2
      simpa [map_mul, map_sub, map_pow, map_one, map_ofNat] using h0
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    have hfx0 : f (x - s) = 0 := by
      rcases mul_eq_zero.mp hf with hpow | hzero
      · exact absurd (sub_eq_zero.mp hpow) (pow2_ne_one_37 ⟨d, hd36⟩ hd0)
      · exact hzero
    have hcast_eq : (((x - s).val : ℕ) : ZMod 37) = 0 := by
      have := congr_arg f (ZMod.natCast_zmod_val (x - s))
      rw [map_natCast] at this
      exact this.trans hfx0
    have hdvd37 : 37 ∣ (x - s).val := (ZMod.natCast_eq_zero_iff _ _).mp hcast_eq
    have hlt111 : (x - s).val < 111 := ZMod.val_lt (x - s)
    rcases hdvd37 with ⟨q, hq⟩
    have hq_lt : q < 3 := by omega
    have hmem : x - s ∈ ({0, 37, 74} : Finset (ZMod 111)) := by
      have hval_cast : x - s = (((x - s).val : ℕ) : ZMod 111) := (ZMod.natCast_zmod_val _).symm
      rw [hval_cast, hq]
      interval_cases q <;> decide
    apply hxnotE
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; linear_combination h
  have hdvd : 36 ∣ B.card := dvd_card_of_period 36 (by omega) B φ hmapB hperB hfreeB
  have hEcard : E.card ≤ 3 := Finset.card_le_three
  have hBge : 8 ≤ B.card := by
    have := Finset.card_sdiff_add_card_inter S E
    have hinter : (S ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    simp only [B]
    omega
  have hBle : B.card ≤ 11 := by
    have := Finset.card_le_card (Finset.sdiff_subset (s := S) (t := E))
    simp only [B]
    omega
  rcases hdvd with ⟨q, hq⟩
  omega

private lemma no_pds_v57_mod3 (s : ℕ) (hno_fix : ∀ x : ZMod 57, (7 : ZMod 57) * x - (s : ZMod 57) ≠ x)
    (S : Finset (ZMod 57)) (hcard : S.card = 8)
    (hs : ∀ x ∈ S, (7 : ZMod 57) * x - (s : ZMod 57) ∈ S) : False := by
  set φ : ZMod 57 → ZMod 57 := fun x => 7 * x - (s : ZMod 57)
  have hper : ∀ x : ZMod 57, φ^[3] x = x := by
    intro x
    have h3 : (7 : ZMod 57) ^ 3 = 1 := by decide
    have hsum : (1 + 7 + 7 ^ 2 : ZMod 57) = 0 := by decide
    have hexp : φ^[3] x = (7 : ZMod 57) ^ 3 * x - (1 + 7 + 7 ^ 2) * (s : ZMod 57) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, φ]; ring
    rw [hexp, h3, hsum]; ring
  have hfree : ∀ x ∈ S, ∀ d, 0 < d → d < 3 → φ^[d] x ≠ x := by
    intro x _ d hd0 hd3 hdx
    interval_cases d
    · exact hno_fix x hdx
    · have h1 := congr_arg φ hdx
      have h2 : φ (φ^[2] x) = φ^[3] x := rfl
      rw [h2, hper x] at h1
      exact hno_fix x h1.symm
  have hdvd : 3 ∣ S.card := dvd_card_of_period 3 (by omega) S φ hs (fun x _ => hper x) hfree
  omega

private lemma no_pds_v133_zero (S : Finset (ZMod 133)) (hcard : S.card = 12) (h0 : (0 : ZMod 133) ∈ S)
    (hs : ∀ x ∈ S, (11 : ZMod 133) * x - 0 ∈ S) : False := by
  set φ : ZMod 133 → ZMod 133 := fun x => 11 * x
  have hs' : ∀ x ∈ S, φ x ∈ S := fun x hx => by simpa [φ] using hs x hx
  set B : Finset (ZMod 133) := S.erase 0
  have hmapB : ∀ x ∈ B, φ x ∈ B := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    refine ⟨?_, hs' x hx.2⟩
    intro h0x
    have h121 : (121 : ZMod 133) * 11 = 1 := by decide
    have h1 := congr_arg (121 * ·) h0x
    rw [← mul_assoc, h121, one_mul, mul_zero] at h1
    exact hx.1 h1
  have hperB : ∀ x ∈ B, φ^[3] x = x := by
    intro x _
    have h3 : (11 : ZMod 133) ^ 3 = 1 := by decide
    have hexp : φ^[3] x = (11 : ZMod 133) ^ 3 * x := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, φ]; ring
    rw [hexp, h3, one_mul]
  have hfreeB : ∀ x ∈ B, ∀ d, 0 < d → d < 3 → φ^[d] x ≠ x := by
    intro x hx d hd0 hd3 hdx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hne : ∀ y : ZMod 133, y ≠ 0 → (11 : ZMod 133) * y ≠ y := by
      intro y hy heq
      have h10 : (10 : ZMod 133) * y = 0 := by linear_combination heq
      have h40 : (40 : ZMod 133) * 10 = 1 := by decide
      have h1 := congr_arg (40 * ·) h10
      rw [← mul_assoc, h40, one_mul, mul_zero] at h1
      exact hy h1
    interval_cases d
    · exact hne x hx0 hdx
    · have h1 := congr_arg φ hdx
      have h2 : φ (φ^[2] x) = φ^[3] x := rfl
      rw [h2, hperB x hx] at h1
      exact hne x hx0 h1.symm
  have hdvd : 3 ∣ B.card := dvd_card_of_period 3 (by omega) B φ hmapB hperB hfreeB
  rw [Finset.card_erase_of_mem h0, hcard] at hdvd
  omega

private def orbIter (v p s : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a % v
  | m + 1, a => (p * orbIter v p s m a + (v - s % v)) % v

private lemma orbIter_lt {v p s m a : ℕ} (hv : 0 < v) : orbIter v p s m a < v := by
  cases m with
  | zero => exact Nat.mod_lt a hv
  | succ m => exact Nat.mod_lt _ hv

private lemma orbIter_cast (v p s m a : ℕ) [NeZero v] :
    ((orbIter v p s m a : ℕ) : ZMod v) =
      (fun x : ZMod v => (p : ZMod v) * x - (s : ZMod v))^[m] (a : ZMod v) := by
  induction m with
  | zero =>
    simp [orbIter, ZMod.natCast_mod]
  | succ m ihm =>
    rw [orbIter, Function.iterate_succ_apply', ← ihm, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    have hv : 0 < v := NeZero.pos v
    have hle : s % v ≤ v := le_of_lt (Nat.mod_lt s hv)
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod, sub_eq_add_neg]

private def pick4 (a0 a1 a2 a3 i : ℕ) : ℕ :=
  match i with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

private lemma pick4_mem {v : ℕ} {S : Finset (ZMod v)} {a0 a1 a2 a3 : ℕ}
    (h0 : (a0 : ZMod v) ∈ S) (h1 : (a1 : ZMod v) ∈ S)
    (h2 : (a2 : ZMod v) ∈ S) (h3 : (a3 : ZMod v) ∈ S) (i : ℕ) :
    ((pick4 a0 a1 a2 a3 i : ℕ) : ZMod v) ∈ S := by
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => exact h3

private def checkWitness (v p a0 a1 a2 a3 s : ℕ)
    (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (i1, m1, i2, m2, i3, m3, i4, m4) := w
  let x1 := orbIter v p s m1 (pick4 a0 a1 a2 a3 i1)
  let x2 := orbIter v p s m2 (pick4 a0 a1 a2 a3 i2)
  let x3 := orbIter v p s m3 (pick4 a0 a1 a2 a3 i3)
  let x4 := orbIter v p s m4 (pick4 a0 a1 a2 a3 i4)
  (x1 != x2) && (x3 != x4) && ((x1 != x3) || (x2 != x4)) &&
    ((x1 + v - x2) % v == (x3 + v - x4) % v)

private def checkTableAux (v p a0 a1 a2 a3 : ℕ) (skip : Option ℕ) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | s, [w0] => skip == some s || checkWitness v p a0 a1 a2 a3 s w0
  | s, [w0, w1] =>
    (skip == some s || checkWitness v p a0 a1 a2 a3 s w0) &&
    (skip == some (s + 1) || checkWitness v p a0 a1 a2 a3 (s + 1) w1)
  | s, [w0, w1, w2] =>
    (skip == some s || checkWitness v p a0 a1 a2 a3 s w0) &&
    (skip == some (s + 1) || checkWitness v p a0 a1 a2 a3 (s + 1) w1) &&
    (skip == some (s + 2) || checkWitness v p a0 a1 a2 a3 (s + 2) w2)
  | s, w0 :: w1 :: w2 :: w3 :: ws =>
    (skip == some s || checkWitness v p a0 a1 a2 a3 s w0) &&
    (skip == some (s + 1) || checkWitness v p a0 a1 a2 a3 (s + 1) w1) &&
    (skip == some (s + 2) || checkWitness v p a0 a1 a2 a3 (s + 2) w2) &&
    (skip == some (s + 3) || checkWitness v p a0 a1 a2 a3 (s + 3) w3) &&
    checkTableAux v p a0 a1 a2 a3 skip (s + 4) ws

private def checkTable (v p a0 a1 a2 a3 : ℕ) (skip : Option ℕ)
    (tbl : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (tbl.length == v) && checkTableAux v p a0 a1 a2 a3 skip 0 tbl

private lemma checkTableAux_spec (v p a0 a1 a2 a3 : ℕ) (skip : Option ℕ) :
    ∀ (n : ℕ) (base : ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      tbl.length = n →
      checkTableAux v p a0 a1 a2 a3 skip base tbl = true →
      ∀ s : ℕ, base ≤ s → s < base + tbl.length →
        skip = some s ∨ ∃ w, checkWitness v p a0 a1 a2 a3 s w = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro base tbl hlen h s h1 h2
    match tbl with
    | [] => simp at h2; omega
    | [w0] =>
      simp only [checkTableAux, Bool.or_eq_true, beq_iff_eq] at h
      simp only [List.length_cons, List.length_nil] at h2
      have hsb : s = base := by omega
      subst hsb
      rcases h with hsk | hw
      · left; exact hsk
      · right; exact ⟨w0, hw⟩
    | [w0, w1] =>
      simp only [checkTableAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      simp only [List.length_cons, List.length_nil] at h2
      have hcases : s = base ∨ s = base + 1 := by omega
      rcases hcases with rfl | rfl
      · rcases h.1 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w0, hw⟩
      · rcases h.2 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w1, hw⟩
    | [w0, w1, w2] =>
      simp only [checkTableAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      simp only [List.length_cons, List.length_nil] at h2
      have hcases : s = base ∨ s = base + 1 ∨ s = base + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rcases h.1.1 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w0, hw⟩
      · rcases h.1.2 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w1, hw⟩
      · rcases h.2 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w2, hw⟩
    | w0 :: w1 :: w2 :: w3 :: ws =>
      simp only [checkTableAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      simp only [List.length_cons] at hlen h2
      have hcases : s = base ∨ s = base + 1 ∨ s = base + 2 ∨ s = base + 3 ∨ base + 4 ≤ s := by omega
      rcases hcases with rfl | rfl | rfl | rfl | hge
      · rcases h.1.1.1.1 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w0, hw⟩
      · rcases h.1.1.1.2 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w1, hw⟩
      · rcases h.1.1.2 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w2, hw⟩
      · rcases h.1.2 with hsk | hw
        · left; exact hsk
        · right; exact ⟨w3, hw⟩
      · exact ih ws.length (by omega) (base + 4) ws rfl h.2 s hge (by omega)

private lemma no_pds_of_witness (v p : ℕ) [NeZero v]
    (a0 a1 a2 a3 s : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (hw : checkWitness v p a0 a1 a2 a3 s w = true)
    (S : Finset (ZMod v)) (hPDS : FinPDS v S)
    (h0 : (a0 : ZMod v) ∈ S) (h1 : (a1 : ZMod v) ∈ S)
    (h2 : (a2 : ZMod v) ∈ S) (h3 : (a3 : ZMod v) ∈ S)
    (hs : ∀ x ∈ S, (p : ZMod v) * x - (s : ZMod v) ∈ S) : False := by
  rcases w with ⟨i1, m1, i2, m2, i3, m3, i4, m4⟩
  have hiter_mem : ∀ m (a : ℕ), (a : ZMod v) ∈ S → ((orbIter v p s m a : ℕ) : ZMod v) ∈ S := by
    intro m a ha
    rw [orbIter_cast]
    induction m with
    | zero => simpa using ha
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact hs _ ihm
  simp only [checkWitness, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨h12, h34⟩, hneq⟩, hdiff⟩
  set x1 := orbIter v p s m1 (pick4 a0 a1 a2 a3 i1)
  set x2 := orbIter v p s m2 (pick4 a0 a1 a2 a3 i2)
  set x3 := orbIter v p s m3 (pick4 a0 a1 a2 a3 i3)
  set x4 := orbIter v p s m4 (pick4 a0 a1 a2 a3 i4)
  have hvpos : 0 < v := NeZero.pos v
  have hx1 : x1 < v := orbIter_lt hvpos
  have hx2 : x2 < v := orbIter_lt hvpos
  have hx3 : x3 < v := orbIter_lt hvpos
  have hx4 : x4 < v := orbIter_lt hvpos
  have hmem1 : (x1 : ZMod v) ∈ S := hiter_mem m1 _ (pick4_mem h0 h1 h2 h3 i1)
  have hmem2 : (x2 : ZMod v) ∈ S := hiter_mem m2 _ (pick4_mem h0 h1 h2 h3 i2)
  have hmem3 : (x3 : ZMod v) ∈ S := hiter_mem m3 _ (pick4_mem h0 h1 h2 h3 i3)
  have hmem4 : (x4 : ZMod v) ∈ S := hiter_mem m4 _ (pick4_mem h0 h1 h2 h3 i4)
  have hneZ : ∀ a b : ℕ, a < v → b < v → a ≠ b → (a : ZMod v) ≠ (b : ZMod v) := by
    intro a b ha hb hab hcast
    have hval := congr_arg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact hab hval
  have hsubZ : ∀ a b : ℕ, b < v → (((a + v - b) % v : ℕ) : ZMod v) = (a : ZMod v) - (b : ZMod v) := by
    intro a b hb
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  have hdiffZ : (x1 : ZMod v) - (x2 : ZMod v) = (x3 : ZMod v) - (x4 : ZMod v) := by
    rw [← hsubZ x1 x2 hx2, ← hsubZ x3 x4 hx4, hdiff]
  have heq := hPDS.inj (x1 : ZMod v) hmem1 (x2 : ZMod v) hmem2 (x3 : ZMod v) hmem3 (x4 : ZMod v) hmem4
    (hneZ x1 x2 hx1 hx2 h12) (hneZ x3 x4 hx3 hx4 h34) hdiffZ
  rcases hneq with h13 | h24
  · exact hneZ x1 x3 hx1 hx3 h13 heq.1
  · exact hneZ x2 x4 hx2 hx4 h24 heq.2

private lemma no_pds_by_table (v p n : ℕ) [NeZero v] (hn : 0 < n)
    (hv : v = n ^ 2 + n + 1) (hp : p.Prime) (hpdvd : p ∣ n)
    (a0 a1 a2 a3 : ℕ) (skip : Option ℕ)
    (tbl : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (htbl : checkTable v p a0 a1 a2 a3 skip tbl = true)
    (S : Finset (ZMod v)) (hcard : S.card = n + 1) (hPDS : FinPDS v S)
    (h0 : (a0 : ZMod v) ∈ S) (h1 : (a1 : ZMod v) ∈ S)
    (h2 : (a2 : ZMod v) ∈ S) (h3 : (a3 : ZMod v) ∈ S)
    (hskip : ∀ s : ℕ, skip = some s →
      (∀ x ∈ S, (p : ZMod v) * x - (s : ZMod v) ∈ S) → False) : False := by
  obtain ⟨sZ, hsZ⟩ := hall_multiplier hn hcard hv hPDS hp hpdvd
  set s : ℕ := sZ.val
  have hs_lt : s < v := ZMod.val_lt sZ
  have hs_cast : (s : ZMod v) = sZ := ZMod.natCast_zmod_val sZ
  have hs : ∀ x ∈ S, (p : ZMod v) * x - (s : ZMod v) ∈ S := by
    rw [hs_cast]; exact hsZ
  simp only [checkTable, Bool.and_eq_true, beq_iff_eq] at htbl
  have hspec := checkTableAux_spec v p a0 a1 a2 a3 skip tbl.length 0 tbl rfl htbl.2 s (Nat.zero_le s)
    (by omega)
  rcases hspec with hsk | ⟨w, hw⟩
  · exact hskip s hsk hs
  · exact no_pds_of_witness v p a0 a1 a2 a3 s w hw S hPDS h0 h1 h2 h3 hs

private lemma no_pds_by_table2 (v p n : ℕ) [NeZero v] (hn : 0 < n)
    (hv : v = n ^ 2 + n + 1) (hp : p.Prime) (hpdvd : p ∣ n)
    (a0 a1 a2 a3 : ℕ) (skip : Option ℕ)
    (len1 len2 : ℕ) (hlen : len1 + len2 = v)
    (tbl1 tbl2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hlen1 : tbl1.length = len1) (hlen2 : tbl2.length = len2)
    (htbl1 : checkTableAux v p a0 a1 a2 a3 skip 0 tbl1 = true)
    (htbl2 : checkTableAux v p a0 a1 a2 a3 skip len1 tbl2 = true)
    (S : Finset (ZMod v)) (hcard : S.card = n + 1) (hPDS : FinPDS v S)
    (h0 : (a0 : ZMod v) ∈ S) (h1 : (a1 : ZMod v) ∈ S)
    (h2 : (a2 : ZMod v) ∈ S) (h3 : (a3 : ZMod v) ∈ S)
    (hskip : ∀ s : ℕ, skip = some s →
      (∀ x ∈ S, (p : ZMod v) * x - (s : ZMod v) ∈ S) → False) : False := by
  obtain ⟨sZ, hsZ⟩ := hall_multiplier hn hcard hv hPDS hp hpdvd
  set s : ℕ := sZ.val
  have hs_lt : s < v := ZMod.val_lt sZ
  have hs_cast : (s : ZMod v) = sZ := ZMod.natCast_zmod_val sZ
  have hs : ∀ x ∈ S, (p : ZMod v) * x - (s : ZMod v) ∈ S := by
    rw [hs_cast]; exact hsZ
  have hspec : skip = some s ∨ ∃ w, checkWitness v p a0 a1 a2 a3 s w = true := by
    by_cases hlt : s < len1
    · exact checkTableAux_spec v p a0 a1 a2 a3 skip tbl1.length 0 tbl1 rfl htbl1 s (Nat.zero_le s) (by omega)
    · exact checkTableAux_spec v p a0 a1 a2 a3 skip tbl2.length len1 tbl2 rfl htbl2 s (by omega) (by omega)
  rcases hspec with hsk | ⟨w, hw⟩
  · exact hskip s hsk hs
  · exact no_pds_of_witness v p a0 a1 a2 a3 s w hw S hPDS h0 h1 h2 h3 hs

/-!
### Section 4: Precomputed Collision Witness Tables
-/

private def tbl_A_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 1, 2, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 0, 1), (2, 0, 0, 0, 1, 0, 0, 1), (1, 0, 2, 0, 0, 0, 1, 1), (3, 0, 0, 0, 0, 0, 3, 1), (1, 0, 3, 0, 0, 0, 2, 1),
    (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 2, 0, 0, 0, 2, 2), (1, 0, 3, 0, 0, 0, 3, 2), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 2, 0, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 2, 0),
    (1, 0, 3, 1, 0, 0, 3, 0), (1, 0, 2, 0, 0, 0, 2, 1), (1, 0, 3, 0, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 1, 1, 0, 0, 3, 2),
    (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 3, 0, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 2, 0), (1, 0, 3, 0, 0, 0, 0, 1), (1, 0, 2, 0, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 2, 2),
    (1, 0, 1, 1, 0, 0, 3, 0), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 0, 2), (1, 0, 0, 1, 0, 0, 2, 0), (1, 0, 1, 2, 0, 0, 3, 0), (1, 0, 2, 0, 0, 0, 0, 1),
    (1, 0, 2, 0, 0, 0, 3, 2)
  ]

private def tbl_A_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 3, 0, 0, 0, 3, 2), (1, 0, 2, 0, 0, 0, 3, 2), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 0, 0, 0, 1, 1),
    (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 2, 1, 0, 0, 3, 0), (1, 0, 3, 0, 0, 0, 3, 1), (1, 0, 2, 0, 0, 0, 2, 2),
    (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 2, 0, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 2, 0),
    (1, 0, 2, 0, 0, 0, 3, 1), (1, 0, 2, 0, 0, 0, 2, 1), (0, 0, 0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 2, 1, 0, 0, 3, 1),
    (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1),
    (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1),
    (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1),
    (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 0, 1, 0, 0, 3, 0), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 2, 2),
    (1, 0, 1, 1, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 3, 1), (1, 0, 1, 1, 0, 0, 3, 0), (1, 0, 0, 1, 0, 0, 2, 0),
    (1, 0, 3, 0, 0, 0, 1, 1), (1, 0, 2, 0, 0, 0, 0, 1), (1, 0, 2, 1, 0, 0, 3, 1)
  ]

private def tbl_A_73 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 2, 0, 0, 0, 1, 1), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 3, 0, 0, 0, 2, 3), (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 2, 0, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 3, 4),
    (1, 0, 0, 0, 0, 0, 1, 4), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 3, 3, 0, 0, 3, 5), (1, 0, 3, 0, 0, 0, 0, 3), (1, 0, 3, 1, 0, 0, 3, 0), (1, 0, 3, 0, 0, 0, 2, 6),
    (1, 0, 3, 0, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 2, 4), (1, 0, 0, 0, 0, 0, 2, 3), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 2, 0, 0, 0, 3, 5), (1, 0, 3, 0, 0, 0, 2, 8),
    (1, 0, 3, 1, 0, 0, 2, 0), (1, 0, 3, 0, 0, 0, 1, 8), (1, 0, 2, 0, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 0, 3), (1, 0, 0, 0, 0, 0, 2, 7), (1, 0, 0, 0, 0, 0, 3, 1),
    (1, 0, 2, 0, 0, 0, 2, 3), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 2, 0, 0, 0, 0, 7), (1, 0, 3, 1, 0, 0, 1, 2), (1, 0, 1, 1, 0, 0, 3, 6),
    (1, 0, 0, 0, 0, 0, 1, 6), (1, 0, 2, 0, 0, 0, 0, 3), (1, 0, 2, 0, 0, 0, 3, 6), (1, 0, 0, 0, 0, 0, 0, 5), (1, 0, 3, 0, 0, 0, 3, 7), (1, 0, 2, 0, 0, 0, 1, 4),
    (1, 0, 2, 0, 0, 0, 2, 5), (1, 0, 0, 1, 0, 0, 0, 2), (1, 0, 0, 1, 0, 0, 1, 3), (1, 0, 0, 0, 0, 0, 0, 4), (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 0, 0, 0, 0, 3, 4),
    (1, 0, 0, 0, 0, 0, 3, 5), (1, 0, 0, 0, 0, 0, 1, 3), (1, 0, 0, 0, 0, 0, 3, 3), (1, 0, 3, 4, 0, 0, 3, 0), (1, 0, 1, 2, 0, 0, 3, 0), (1, 0, 0, 0, 0, 0, 1, 7),
    (1, 0, 2, 0, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 0, 2), (1, 0, 3, 0, 0, 0, 3, 4), (1, 0, 0, 0, 0, 0, 0, 6), (1, 0, 2, 0, 0, 0, 2, 2), (1, 0, 0, 0, 0, 0, 2, 2),
    (1, 0, 2, 0, 0, 0, 3, 3), (1, 0, 2, 1, 0, 0, 0, 7), (1, 0, 0, 1, 0, 0, 0, 5), (1, 0, 1, 1, 0, 0, 1, 5), (1, 0, 0, 1, 0, 0, 3, 5), (1, 0, 0, 1, 0, 0, 3, 2),
    (1, 0, 0, 0, 0, 0, 3, 8), (1, 0, 0, 0, 0, 0, 2, 6), (1, 0, 0, 0, 0, 0, 2, 5), (1, 0, 3, 0, 0, 0, 0, 1), (1, 0, 3, 0, 0, 0, 2, 5), (1, 0, 3, 0, 0, 0, 1, 1),
    (1, 0, 2, 0, 0, 0, 3, 8), (1, 0, 0, 0, 0, 0, 1, 5), (1, 0, 0, 0, 0, 0, 3, 7), (1, 0, 3, 0, 0, 0, 2, 1), (1, 0, 0, 0, 0, 0, 1, 8), (1, 0, 0, 0, 0, 0, 0, 8),
    (1, 0, 2, 0, 0, 0, 3, 7)
  ]

private def tbl_A_91 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 2, 1, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 2, 5, 0, 0, 3, 1), (1, 0, 2, 0, 0, 0, 2, 5), (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 2, 0, 0, 0, 1, 5),
    (1, 0, 2, 0, 0, 0, 0, 5), (1, 0, 0, 0, 0, 0, 2, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 1, 0, 0, 0, 3), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 1, 0, 0, 3, 3),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 3, 5), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 3, 1, 0, 0, 3, 0), (1, 0, 0, 1, 0, 0, 2, 3), (1, 0, 0, 0, 0, 0, 0, 2),
    (1, 0, 1, 1, 0, 0, 1, 5), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 2, 1, 0, 0, 3, 5), (1, 0, 2, 0, 0, 0, 1, 4), (1, 0, 2, 1, 0, 0, 2, 5), (1, 0, 2, 0, 0, 0, 2, 2),
    (1, 0, 3, 0, 0, 0, 0, 5), (1, 0, 2, 0, 0, 0, 3, 1), (1, 0, 1, 2, 0, 0, 1, 1), (1, 0, 1, 2, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 1, 0, 0, 0, 3), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 1, 0, 0, 3, 3), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 0, 1, 0, 0, 3, 5), (1, 0, 0, 0, 0, 0, 1, 4), (1, 0, 0, 1, 0, 0, 2, 5), (1, 0, 2, 0, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 2, 5), (1, 0, 2, 0, 0, 0, 3, 2),
    (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 2, 0, 0, 0, 0, 4), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 3, 1, 0, 0, 1, 2),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 2, 1, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 2, 2),
    (1, 0, 1, 1, 0, 0, 0, 2), (1, 0, 0, 1, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 3, 3), (1, 0, 0, 1, 0, 0, 1, 3), (1, 0, 0, 1, 0, 0, 1, 2), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 0, 0, 0, 0, 0, 4), (1, 0, 1, 1, 0, 0, 3, 5), (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 1, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 2, 0, 0, 0, 2, 4), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 2, 1, 0, 0, 1, 5), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 3, 5),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 1, 0, 0, 3, 0), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 0, 1), (1, 0, 1, 1, 0, 0, 3, 0), (1, 0, 3, 1, 0, 0, 3, 2),
    (1, 0, 3, 0, 0, 0, 1, 1), (1, 0, 0, 0, 0, 0, 2, 5), (1, 0, 0, 0, 0, 0, 3, 4), (1, 0, 0, 0, 0, 0, 1, 5), (1, 0, 0, 0, 0, 0, 2, 4), (1, 0, 2, 0, 0, 0, 0, 1),
    (1, 0, 3, 0, 0, 0, 2, 1)
  ]

private def tbl_A_133_lo : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (0, 0, 0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 1, 1, 0, 0, 2, 0), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 0, 0, 0, 1, 1), (1, 0, 3, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 3, 2),
    (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 2, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 2, 2), (1, 0, 1, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 2, 0, 0, 0, 0, 2), (1, 0, 3, 0, 0, 0, 2, 1),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 2, 0),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 0, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 2, 0), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 2, 0, 0, 2, 0),
    (1, 0, 2, 2, 0, 0, 2, 1), (1, 0, 1, 2, 0, 0, 2, 0), (1, 0, 0, 2, 0, 0, 2, 0), (1, 0, 2, 2, 0, 0, 0, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2)
  ]

private def tbl_A_133_hi : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 3, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 2, 2),
    (1, 0, 1, 1, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 3, 0, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 2, 0), (1, 0, 2, 1, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 2, 2),
    (1, 0, 1, 1, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 3, 0, 0, 0, 0, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 0, 1, 0, 0, 2, 0), (1, 0, 3, 2, 0, 0, 2, 1), (1, 0, 2, 0, 0, 0, 0, 1),
    (1, 0, 1, 1, 0, 0, 3, 0)
  ]

private def tbl_B_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 1, 1, 0, 0, 2, 0), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 2, 0, 0, 0, 1, 1), (1, 0, 1, 1, 0, 0, 1, 0), (1, 0, 2, 0, 0, 0, 3, 2), (2, 0, 0, 0, 1, 0, 3, 2),
    (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 3, 1, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 1, 0), (1, 0, 3, 0, 0, 0, 2, 1), (1, 0, 2, 0, 0, 0, 2, 2),
    (1, 0, 3, 1, 0, 0, 3, 0), (1, 0, 1, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 3, 2), (2, 0, 0, 0, 1, 0, 0, 2), (1, 0, 2, 0, 0, 0, 2, 1),
    (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 3, 0, 0, 0, 0, 2), (2, 0, 1, 0, 1, 0, 1, 2), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 0, 0, 0, 0, 2, 2), (2, 0, 0, 0, 1, 0, 2, 1),
    (1, 0, 1, 1, 0, 0, 3, 0), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 0, 0, 0, 0, 0, 2), (2, 0, 0, 0, 1, 0, 3, 1), (1, 0, 2, 0, 0, 0, 0, 1), (1, 0, 0, 1, 0, 0, 1, 0),
    (1, 0, 3, 2, 0, 0, 1, 0)
  ]

private def tbl_B_57 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 3, 0, 0, 0, 3, 2), (1, 0, 3, 2, 0, 0, 1, 0), (1, 0, 2, 0, 0, 0, 1, 1), (1, 0, 1, 1, 0, 0, 1, 0),
    (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 3, 0, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 3, 2), (1, 0, 1, 1, 0, 0, 3, 2),
    (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 3, 0, 0, 0, 0, 2), (1, 0, 0, 2, 0, 0, 1, 0), (1, 0, 3, 1, 0, 0, 2, 0), (1, 0, 2, 1, 0, 0, 3, 0), (1, 0, 2, 0, 0, 0, 3, 1),
    (1, 0, 3, 0, 0, 0, 2, 1), (1, 0, 1, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 2, 1, 0, 0, 2, 0),
    (1, 0, 3, 2, 0, 0, 2, 0), (1, 0, 2, 0, 0, 0, 2, 1), (1, 0, 2, 1, 0, 0, 1, 0), (1, 0, 0, 2, 0, 0, 3, 0), (1, 0, 3, 2, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0, 2, 1),
    (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 2, 2, 0, 0, 2, 0), (1, 0, 2, 2, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 1, 2, 0, 0, 2, 0), (1, 0, 0, 2, 0, 0, 2, 0),
    (1, 0, 2, 2, 0, 0, 0, 1), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 3, 1, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 3, 2, 0, 0, 2, 2),
    (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 0, 1, 0, 0, 3, 0), (1, 0, 0, 0, 0, 0, 2, 2), (1, 0, 3, 0, 0, 0, 0, 1),
    (1, 0, 1, 1, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 2, 2), (1, 0, 0, 1, 0, 0, 2, 0), (0, 0, 0, 0, 0, 0, 0, 0),
    (1, 0, 2, 0, 0, 0, 0, 1), (1, 0, 0, 1, 0, 0, 1, 0), (1, 0, 3, 2, 0, 0, 2, 2)
  ]

private def tbl_B_73 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 1, 1, 0, 0, 1, 0), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 2, 0, 0, 0, 2, 8), (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 2, 0, 0, 0, 0, 7), (1, 0, 2, 0, 0, 0, 2, 1),
    (1, 0, 0, 0, 0, 0, 1, 4), (1, 0, 0, 3, 0, 0, 3, 2), (1, 0, 2, 0, 0, 0, 1, 5), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 2, 0, 0, 0, 0, 3), (1, 0, 1, 1, 0, 0, 0, 7),
    (1, 0, 3, 0, 0, 0, 3, 1), (1, 0, 3, 0, 0, 0, 1, 7), (1, 0, 0, 1, 0, 0, 1, 6), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 2, 8), (1, 0, 1, 1, 0, 0, 0, 5),
    (1, 0, 1, 2, 0, 0, 0, 4), (1, 0, 2, 0, 0, 0, 3, 1), (1, 0, 3, 0, 0, 0, 0, 8), (1, 0, 0, 0, 0, 0, 0, 3), (1, 0, 2, 3, 0, 0, 2, 2), (1, 0, 0, 0, 0, 0, 3, 1),
    (1, 0, 3, 0, 0, 0, 2, 3), (1, 0, 2, 0, 0, 0, 2, 3), (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 2, 0, 0, 0, 2, 7), (1, 0, 2, 0, 0, 0, 1, 7), (1, 0, 2, 0, 0, 0, 0, 4),
    (1, 0, 0, 0, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 3, 4), (1, 0, 2, 0, 0, 0, 1, 3), (1, 0, 0, 0, 0, 0, 0, 5), (1, 0, 3, 0, 0, 0, 3, 7), (1, 0, 3, 0, 0, 0, 0, 5),
    (1, 0, 0, 0, 0, 0, 2, 3), (1, 0, 2, 0, 0, 0, 2, 5), (1, 0, 2, 0, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 0, 4), (1, 0, 0, 0, 0, 0, 2, 6), (1, 0, 0, 0, 0, 0, 3, 4),
    (1, 0, 0, 0, 0, 0, 3, 5), (1, 0, 0, 0, 0, 0, 1, 3), (1, 0, 0, 0, 0, 0, 3, 3), (1, 0, 2, 0, 0, 0, 1, 6), (1, 0, 0, 0, 0, 0, 2, 7), (1, 0, 0, 0, 0, 0, 1, 7),
    (1, 0, 3, 0, 0, 0, 0, 4), (1, 0, 0, 0, 0, 0, 0, 2), (1, 0, 3, 0, 0, 0, 3, 4), (1, 0, 0, 0, 0, 0, 0, 6), (1, 0, 2, 1, 0, 0, 2, 8), (1, 0, 0, 0, 0, 0, 2, 4),
    (1, 0, 2, 0, 0, 0, 3, 6), (1, 0, 2, 0, 0, 0, 2, 6), (1, 0, 2, 0, 0, 0, 3, 5), (1, 0, 1, 1, 0, 0, 1, 5), (1, 0, 0, 1, 0, 0, 3, 5), (1, 0, 0, 1, 0, 0, 3, 2),
    (1, 0, 0, 0, 0, 0, 3, 8), (1, 0, 0, 1, 0, 0, 3, 0), (1, 0, 3, 0, 0, 0, 2, 4), (1, 0, 3, 0, 0, 0, 0, 1), (1, 0, 3, 1, 0, 0, 3, 6), (1, 0, 3, 0, 0, 0, 1, 1),
    (1, 0, 2, 0, 0, 0, 0, 6), (1, 0, 0, 0, 0, 0, 1, 5), (1, 0, 0, 0, 0, 0, 3, 7), (1, 0, 2, 0, 0, 0, 1, 4), (1, 0, 0, 0, 0, 0, 1, 8), (1, 0, 0, 0, 0, 0, 0, 8),
    (1, 0, 2, 0, 0, 0, 1, 1)
  ]

private def tbl_B_91 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 2, 0, 0, 0, 1, 1), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 3, 0, 0, 0, 2, 1), (1, 0, 0, 1, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 2, 0, 0, 0, 2, 5),
    (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 2, 1, 0, 0, 2, 0), (1, 0, 2, 0, 0, 0, 1, 5), (1, 0, 2, 0, 0, 0, 2, 1), (1, 0, 2, 1, 0, 0, 1, 0), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 1, 0, 0, 0, 3), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 1, 1, 0, 0, 3, 3),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 3, 5), (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 0, 1, 0, 0, 2, 5), (1, 0, 2, 0, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 0, 2),
    (1, 0, 2, 0, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 2, 5), (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 3, 1, 0, 0, 2, 0), (1, 0, 3, 0, 0, 0, 1, 5),
    (1, 0, 2, 0, 0, 0, 3, 1), (1, 0, 2, 0, 0, 0, 2, 2), (1, 0, 0, 0, 0, 0, 2, 2), (1, 0, 1, 2, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 2, 1, 0, 0, 0, 3), (1, 0, 0, 1, 0, 0, 0, 3), (1, 0, 2, 1, 0, 0, 3, 3), (1, 0, 0, 1, 0, 0, 3, 3), (1, 0, 0, 1, 0, 0, 2, 4),
    (1, 0, 0, 1, 0, 0, 3, 5), (1, 0, 0, 0, 0, 0, 1, 4), (1, 0, 3, 1, 0, 0, 3, 5), (1, 0, 3, 0, 0, 0, 3, 2), (1, 0, 1, 1, 0, 0, 2, 5), (1, 0, 2, 0, 0, 0, 1, 2),
    (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 3, 1, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 3, 5), (1, 0, 2, 0, 0, 0, 1, 4), (1, 0, 3, 1, 0, 0, 1, 2),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 2, 1, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 0, 3), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 1, 1, 0, 0, 0, 2), (1, 0, 0, 1, 0, 0, 0, 2), (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 0, 1, 0, 0, 1, 3), (1, 0, 0, 1, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 2, 4),
    (1, 0, 0, 0, 0, 0, 0, 4), (1, 0, 3, 0, 0, 0, 2, 4), (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 1, 2, 0, 0, 1, 0), (1, 0, 1, 2, 0, 0, 3, 2),
    (1, 0, 1, 1, 0, 0, 2, 2), (1, 0, 0, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 2, 4), (1, 0, 2, 0, 0, 0, 0, 4), (1, 0, 0, 1, 0, 0, 2, 4), (1, 0, 0, 0, 0, 0, 3, 5),
    (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 1, 0, 0, 3, 0), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 0, 1), (1, 0, 1, 1, 0, 0, 3, 0), (1, 0, 0, 1, 0, 0, 2, 4),
    (1, 0, 0, 0, 0, 0, 2, 5), (1, 0, 1, 2, 0, 0, 3, 2), (1, 0, 0, 0, 0, 0, 3, 4), (1, 0, 0, 0, 0, 0, 1, 5), (1, 0, 0, 0, 0, 0, 0, 5), (1, 0, 2, 0, 0, 0, 3, 5),
    (1, 0, 2, 1, 0, 0, 3, 2)
  ]

private def tbl_B_133_lo : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (0, 0, 0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0, 0, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 1, 1, 0, 0, 2, 0), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 0, 0, 0, 1, 1), (1, 0, 1, 1, 0, 0, 1, 0), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 1, 0),
    (1, 0, 0, 0, 0, 0, 1, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 2, 2, 0, 0, 1, 0), (1, 0, 1, 2, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 3, 2), (1, 0, 1, 2, 0, 0, 0, 1),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 2, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 1, 1, 0, 0, 2, 2), (1, 0, 2, 0, 0, 0, 1, 2), (1, 0, 2, 0, 0, 0, 0, 2), (1, 0, 3, 0, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 2, 0), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 0, 0, 0, 2, 1),
    (1, 0, 2, 1, 0, 0, 1, 0), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 2, 0), (1, 0, 0, 0, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 2, 0, 0, 2, 0), (1, 0, 2, 2, 0, 0, 2, 1), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 1, 2, 0, 0, 2, 0), (1, 0, 0, 2, 0, 0, 2, 0), (1, 0, 2, 2, 0, 0, 0, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2)
  ]

private def tbl_B_133_hi : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 3, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 2, 1, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 2, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 1, 1, 0, 0, 3, 2), (1, 0, 3, 0, 0, 0, 1, 2), (1, 0, 3, 0, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 3, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 1, 0, 0, 2, 0), (1, 0, 2, 1, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 2, 2), (1, 0, 3, 1, 0, 0, 1, 0),
    (1, 0, 1, 1, 0, 0, 0, 2), (1, 0, 0, 0, 0, 0, 1, 2), (1, 0, 0, 0, 0, 0, 3, 1), (1, 0, 3, 0, 0, 0, 0, 1), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2),
    (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 3, 2, 0, 0, 0, 2), (1, 0, 0, 1, 0, 0, 2, 0), (1, 0, 3, 2, 0, 0, 2, 1), (1, 0, 2, 0, 0, 0, 0, 1), (1, 0, 0, 1, 0, 0, 1, 0),
    (1, 0, 1, 1, 0, 0, 3, 0)
  ]

/-!
### Section 5: Verification of All Moduli `v ≤ 133` and Main Theorem
-/

private lemma check_tbl_A_31 : checkTable 31 5 0 1 3 11 none tbl_A_31 = true := by decide
private lemma check_tbl_A_57 : checkTable 57 7 0 1 3 11 (some 20) tbl_A_57 = true := by decide
private lemma check_tbl_A_73 : checkTable 73 2 0 1 3 11 none tbl_A_73 = true := by decide
private lemma check_tbl_A_91 : checkTable 91 3 0 1 3 11 none tbl_A_91 = true := by decide
private lemma len_tbl_A_133_lo : tbl_A_133_lo.length = 66 := by decide
private lemma len_tbl_A_133_hi : tbl_A_133_hi.length = 67 := by decide
private lemma check_tbl_A_133_lo : checkTableAux 133 11 0 1 3 11 (some 0) 0 tbl_A_133_lo = true := by decide
private lemma check_tbl_A_133_hi : checkTableAux 133 11 0 1 3 11 (some 0) 66 tbl_A_133_hi = true := by decide

private lemma check_tbl_B_31 : checkTable 31 5 0 1 4 11 none tbl_B_31 = true := by decide
private lemma check_tbl_B_57 : checkTable 57 7 0 1 4 11 (some 53) tbl_B_57 = true := by decide
private lemma check_tbl_B_73 : checkTable 73 2 0 1 4 11 none tbl_B_73 = true := by decide
private lemma check_tbl_B_91 : checkTable 91 3 0 1 4 11 none tbl_B_91 = true := by decide
private lemma len_tbl_B_133_lo : tbl_B_133_lo.length = 66 := by decide
private lemma len_tbl_B_133_hi : tbl_B_133_hi.length = 67 := by decide
private lemma check_tbl_B_133_lo : checkTableAux 133 11 0 1 4 11 (some 0) 0 tbl_B_133_lo = true := by decide
private lemma check_tbl_B_133_hi : checkTableAux 133 11 0 1 4 11 (some 0) 66 tbl_B_133_hi = true := by decide

private lemma no_fix_57_20 : ∀ x : ZMod 57, (7 : ZMod 57) * x - (20 : ZMod 57) ≠ x := by
  intro x hx
  have h1 : (19 : ZMod 57) * ((7 : ZMod 57) * x - 20) = (19 : ZMod 57) * x := congr_arg (19 * ·) hx
  have h2 : (19 : ZMod 57) * 6 = 0 := by decide
  have h3 : (19 : ZMod 57) * 20 = 0 := by linear_combination -h1 + h2 * x
  exact absurd h3 (by decide)

private lemma no_fix_57_53 : ∀ x : ZMod 57, (7 : ZMod 57) * x - (53 : ZMod 57) ≠ x := by
  intro x hx
  have h1 : (19 : ZMod 57) * ((7 : ZMod 57) * x - 53) = (19 : ZMod 57) * x := congr_arg (19 * ·) hx
  have h2 : (19 : ZMod 57) * 6 = 0 := by decide
  have h3 : (19 : ZMod 57) * 53 = 0 := by linear_combination -h1 + h2 * x
  exact absurd h3 (by decide)

private lemma no_pds_for_A (D : Set ℕ) (v : ℕ) (hv0 : 0 < v) (hv133 : v ≤ 133)
    (hA : ({0, 1, 3, 11} : Set ℕ) ⊆ D) (hD : IsPerfectDifferenceSet D v) : False := by
  have : NeZero v := ⟨by omega⟩
  obtain ⟨S, hPDS, hcard_v, hmem, hle⟩ := finPDS_of_isPerfectDifferenceSet hD
  have h4 : 4 ≤ S.card := by
    have hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D := by
      simpa using hA
    have := hle {0, 1, 3, 11} hsub
    simpa using this
  have h0 : ((0 : ℕ) : ZMod v) ∈ S := hmem 0 (hA (by simp))
  have h1 : ((1 : ℕ) : ZMod v) ∈ S := hmem 1 (hA (by simp))
  have h3 : ((3 : ℕ) : ZMod v) ∈ S := hmem 3 (hA (by simp))
  have h11 : ((11 : ℕ) : ZMod v) ∈ S := hmem 11 (hA (by simp))
  set k := S.card
  have hk_le : k ≤ 12 := by
    by_contra hgt
    have h13 : 13 ≤ k := by omega
    have h12 : 12 ≤ k - 1 := by omega
    have hmul : 13 * 12 ≤ k * (k - 1) := Nat.mul_le_mul h13 h12
    omega
  interval_cases hk : k
  · have hv : v = 13 := by omega
    subst hv
    have heq := hPDS.inj 1 (by simpa using h1) 3 (by simpa using h3)
      11 (by simpa using h11) 0 (by simpa using h0) (by decide) (by decide) (by decide)
    exact absurd heq.1 (by decide)
  · have hv : v = 21 := by omega
    subst hv
    have heq := hPDS.inj 11 (by simpa using h11) 1 (by simpa using h1)
      0 (by simpa using h0) 11 (by simpa using h11) (by decide) (by decide) (by decide)
    exact absurd heq.1 (by decide)
  · have hv : v = 31 := by omega
    subst hv
    exact no_pds_by_table 31 5 5 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 3 11 none tbl_A_31 check_tbl_A_31 S hk hPDS h0 h1 h3 h11 (by simp)
  · have hv : v = 43 := by omega
    subst hv
    exact no_pds_v43 S hk hPDS
  · have hv : v = 57 := by omega
    subst hv
    exact no_pds_by_table 57 7 7 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 3 11 (some 20) tbl_A_57 check_tbl_A_57 S hk hPDS h0 h1 h3 h11
      (fun s hs hinv => by
        cases hs
        exact no_pds_v57_mod3 20 no_fix_57_20 S hk hinv)
  · have hv : v = 73 := by omega
    subst hv
    exact no_pds_by_table 73 2 8 (by omega) (by norm_num) Nat.prime_two (by norm_num)
      0 1 3 11 none tbl_A_73 check_tbl_A_73 S hk hPDS h0 h1 h3 h11 (by simp)
  · have hv : v = 91 := by omega
    subst hv
    exact no_pds_by_table 91 3 9 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 3 11 none tbl_A_91 check_tbl_A_91 S hk hPDS h0 h1 h3 h11 (by simp)
  · have hv : v = 111 := by omega
    subst hv
    exact no_pds_v111 S hk hPDS
  · have hv : v = 133 := by omega
    subst hv
    exact no_pds_by_table2 133 11 11 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 3 11 (some 0) 66 67 (by norm_num) tbl_A_133_lo tbl_A_133_hi
      len_tbl_A_133_lo len_tbl_A_133_hi check_tbl_A_133_lo check_tbl_A_133_hi
      S hk hPDS h0 h1 h3 h11
      (fun s hs hinv => by
        cases hs
        exact no_pds_v133_zero S hk (by simpa using h0) hinv)

private lemma no_pds_for_B (D : Set ℕ) (v : ℕ) (hv0 : 0 < v) (hv133 : v ≤ 133)
    (hB : ({0, 1, 4, 11} : Set ℕ) ⊆ D) (hD : IsPerfectDifferenceSet D v) : False := by
  have : NeZero v := ⟨by omega⟩
  obtain ⟨S, hPDS, hcard_v, hmem, hle⟩ := finPDS_of_isPerfectDifferenceSet hD
  have h4 : 4 ≤ S.card := by
    have hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D := by
      simpa using hB
    have := hle {0, 1, 4, 11} hsub
    simpa using this
  have h0 : ((0 : ℕ) : ZMod v) ∈ S := hmem 0 (hB (by simp))
  have h1 : ((1 : ℕ) : ZMod v) ∈ S := hmem 1 (hB (by simp))
  have h4m : ((4 : ℕ) : ZMod v) ∈ S := hmem 4 (hB (by simp))
  have h11 : ((11 : ℕ) : ZMod v) ∈ S := hmem 11 (hB (by simp))
  set k := S.card
  have hk_le : k ≤ 12 := by
    by_contra hgt
    have h13 : 13 ≤ k := by omega
    have h12 : 12 ≤ k - 1 := by omega
    have hmul : 13 * 12 ≤ k * (k - 1) := Nat.mul_le_mul h13 h12
    omega
  interval_cases hk : k
  · have hv : v = 13 := by omega
    subst hv
    have heq := hPDS.inj 4 (by simpa using h4m) 1 (by simpa using h1)
      1 (by simpa using h1) 11 (by simpa using h11) (by decide) (by decide) (by decide)
    exact absurd heq.1 (by decide)
  · have hv : v = 21 := by omega
    subst hv
    have heq := hPDS.inj 11 (by simpa using h11) 1 (by simpa using h1)
      0 (by simpa using h0) 11 (by simpa using h11) (by decide) (by decide) (by decide)
    exact absurd heq.1 (by decide)
  · have hv : v = 31 := by omega
    subst hv
    exact no_pds_by_table 31 5 5 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 4 11 none tbl_B_31 check_tbl_B_31 S hk hPDS h0 h1 h4m h11 (by simp)
  · have hv : v = 43 := by omega
    subst hv
    exact no_pds_v43 S hk hPDS
  · have hv : v = 57 := by omega
    subst hv
    exact no_pds_by_table 57 7 7 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 4 11 (some 53) tbl_B_57 check_tbl_B_57 S hk hPDS h0 h1 h4m h11
      (fun s hs hinv => by
        cases hs
        exact no_pds_v57_mod3 53 no_fix_57_53 S hk hinv)
  · have hv : v = 73 := by omega
    subst hv
    exact no_pds_by_table 73 2 8 (by omega) (by norm_num) Nat.prime_two (by norm_num)
      0 1 4 11 none tbl_B_73 check_tbl_B_73 S hk hPDS h0 h1 h4m h11 (by simp)
  · have hv : v = 91 := by omega
    subst hv
    exact no_pds_by_table 91 3 9 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 4 11 none tbl_B_91 check_tbl_B_91 S hk hPDS h0 h1 h4m h11 (by simp)
  · have hv : v = 111 := by omega
    subst hv
    exact no_pds_v111 S hk hPDS
  · have hv : v = 133 := by omega
    subst hv
    exact no_pds_by_table2 133 11 11 (by omega) (by norm_num) (by decide) (by norm_num)
      0 1 4 11 (some 0) 66 67 (by norm_num) tbl_B_133_lo tbl_B_133_hi
      len_tbl_B_133_lo len_tbl_B_133_hi check_tbl_B_133_lo check_tbl_B_133_hi
      S hk hPDS h0 h1 h4m h11
      (fun s hs hinv => by
        cases hs
        exact no_pds_v133_zero S hk (by simpa using h0) hinv)

end OMA.P_arxiv_2604_25214

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_25214.main := by
  intro A hA D v hv0 hv133 hAD hD
  rcases hA with rfl | rfl
  · exact OMA.P_arxiv_2604_25214.no_pds_for_A D v hv0 hv133 hAD hD
  · exact OMA.P_arxiv_2604_25214.no_pds_for_B D v hv0 hv133 hAD hD
