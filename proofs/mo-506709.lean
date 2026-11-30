import OMAStatements.S_mo_506709

/-!
# Proof of MathOverflow 506709 — All Rajah loops are elementary

Source: https://mathoverflow.net/questions/506709
Credit: @Andyi955

We prove that every Rajah loop `Rajah(p, q, μ, φ)` of order `p * q ^ 3` is elementary:
- The identity `(0, 0, 0, 0)` lies in the cyclic subgroup `i ↦ (i, 0, 0, 0)` of prime order `p`.
- Every non-identity element `(0, β, γ, δ)` lies in the cyclic subgroup of prime order `q` given by
  `i ↦ (0, i * β, i * γ, i * δ + φ * (i * (i - 1) / 2) * β * γ)`.
- Every element `(α, β, γ, δ)` with `α ≠ 0` lies in the cyclic subgroup of prime order `p` given by
  `i ↦ (i * α, B i * β, B i * γ, D i * δ + (φ / 2) * (B i ^ 2 - D i) * β * γ)`,
  where `ω = μ ^ α`, `B i = (1 - ω ^ (-i)) / (1 - ω ^ (-1))`, and `D i = (ω ^ i - 1) / (ω - 1)`.
-/

namespace OMA.S_mo_506709.Proof

private lemma pow_mod_eq {R : Type*} [Monoid R] {p : ℕ} {x : R} (hx : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hx, one_pow, one_mul]

private lemma pow_val_add {p : ℕ} [Fact p.Prime] {R : Type*} [Monoid R] {x : R}
    (hx : x ^ p = 1) (a b : ZMod p) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq hx, pow_add]

private lemma pow_pm1_mul {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {m : ZMod q}
    (hmp : m ^ p = 1) (a : ZMod p) :
    m ^ ((p - 1) * a.val) = (m ^ a.val)⁻¹ := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  have h : (p - 1) * a.val + a.val = p * a.val := by
    calc
      (p - 1) * a.val + a.val = (p - 1 + 1) * a.val := by ring
      _ = p * a.val := by rw [Nat.sub_add_cancel hp1]
  rw [h, pow_mul, hmp, one_pow]

private lemma pow_pm2_mul {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {m : ZMod q}
    (hp2 : 2 ≤ p) (hmp : m ^ p = 1) (a : ZMod p) :
    m ^ ((p - 2) * a.val) = ((m ^ a.val) ^ 2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_mul, ← pow_add]
  have h : (p - 2) * a.val + a.val * 2 = p * a.val := by
    calc
      (p - 2) * a.val + a.val * 2 = (p - 2 + 2) * a.val := by ring
      _ = p * a.val := by rw [Nat.sub_add_cancel hp2]
  rw [h, pow_mul, hmp, one_pow]

private lemma two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at hcast
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hcast
  have hge : 2 ≤ q := hq.two_le
  exact hq2 (le_antisymm hle hge)

private lemma case_alpha_zero_id {p q : ℕ} (hp : p.Prime) (μ φ : ℤ) :
    ∃ r : ℕ, r.Prime ∧
      ∃ emb : ZMod r → RajahElem p q,
        Function.Injective emb ∧
        emb 0 = rajahOne p q ∧
        (∀ i j : ZMod r, rajahMul p q μ φ (emb i) (emb j) = emb (i + j)) ∧
        ∃ i : ZMod r, emb i = rajahOne p q := by
  refine ⟨p, hp, fun i => (i, 0, 0, 0), ?_, rfl, ?_, ⟨0, rfl⟩⟩
  · intro i j h
    exact congrArg Prod.fst h
  · intro i j
    simp [rajahMul]

private lemma case_alpha_zero_nonzero {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (μ φ : ℤ)
    (β γ δ : ZMod q) (hne : (0, β, γ, δ) ≠ rajahOne p q) :
    ∃ r : ℕ, r.Prime ∧
      ∃ emb : ZMod r → RajahElem p q,
        Function.Injective emb ∧
        emb 0 = rajahOne p q ∧
        (∀ i j : ZMod r, rajahMul p q μ φ (emb i) (emb j) = emb (i + j)) ∧
        ∃ i : ZMod r, emb i = (0, β, γ, δ) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2q : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq2
  let f : ZMod q := (φ : ZMod q)
  let emb : ZMod q → RajahElem p q :=
    fun i => (0, i * β, i * γ, i * δ + f * (i * (i - 1) * (2 : ZMod q)⁻¹) * β * γ)
  refine ⟨q, hq, emb, ?_, ?_, ?_, ⟨1, ?_⟩⟩
  · intro i j h
    have hβ : i * β = j * β := congrArg (fun e => e.2.1) h
    have hγ : i * γ = j * γ := congrArg (fun e => e.2.2.1) h
    have hδ : i * δ + f * (i * (i - 1) * (2 : ZMod q)⁻¹) * β * γ =
        j * δ + f * (j * (j - 1) * (2 : ZMod q)⁻¹) * β * γ :=
      congrArg (fun e => e.2.2.2) h
    by_cases hb : β = 0
    · by_cases hg : γ = 0
      · have hd : δ ≠ 0 := by
          intro hd0
          apply hne
          simp [rajahOne, hb, hg, hd0]
        rw [hb, hg] at hδ
        simp only [mul_zero, add_zero] at hδ
        exact mul_right_cancel₀ hd hδ
      · exact mul_right_cancel₀ hg hγ
    · exact mul_right_cancel₀ hb hβ
  · simp [emb, rajahOne]
  · intro i j
    simp only [emb, rajahMul, ZMod.val_zero, mul_zero, add_zero, pow_zero, mul_one, sub_self,
      zero_mul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ring
    · ring
    · field_simp [h2q]
      ring
  · simp [emb]

private lemma case_alpha_nonzero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (μ φ : ℤ)
    (hμp : (μ : ZMod q) ^ p = 1) (hμ1 : (μ : ZMod q) ≠ 1)
    (hφ : p = 3 ∨ (φ : ZMod q) * ((μ : ZMod q) - 1) = -2)
    (α : ZMod p) (β γ δ : ZMod q) (hα : α ≠ 0) :
    ∃ r : ℕ, r.Prime ∧
      ∃ emb : ZMod r → RajahElem p q,
        Function.Injective emb ∧
        emb 0 = rajahOne p q ∧
        (∀ i j : ZMod r, rajahMul p q μ φ (emb i) (emb j) = emb (i + j)) ∧
        ∃ i : ZMod r, emb i = (α, β, γ, δ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_ge2 : 2 ≤ p := hp.two_le
  have h2q : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq2
  let m : ZMod q := (μ : ZMod q)
  let f : ZMod q := (φ : ZMod q)
  have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  let ω : ZMod q := m ^ α.val
  have hωp : ω ^ p = 1 := by
    dsimp [ω]
    rw [← pow_mul, mul_comm, pow_mul, hμp, one_pow]
  have hm0 : m ≠ 0 := by
    intro h0
    have h1 : (0 : ZMod q) ^ p = 1 := by simpa [m, h0] using hμp
    rw [zero_pow hp.ne_zero] at h1
    exact zero_ne_one h1
  have hω0 : ω ≠ 0 := pow_ne_zero _ hm0
  have hω1 : ω ≠ 1 := by
    intro h1
    have hmul : α⁻¹ * α = 1 := inv_mul_cancel₀ hα
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    have hmod : ((α⁻¹).val * α.val) % p = 1 := by
      rw [← ZMod.val_mul, hmul, hval1]
    have hm_eq : m = 1 := by
      calc
        m = m ^ 1 := (pow_one m).symm
        _ = m ^ (((α⁻¹).val * α.val) % p) := by rw [hmod]
        _ = m ^ ((α⁻¹).val * α.val) := pow_mod_eq hμp _
        _ = (m ^ α.val) ^ (α⁻¹).val := by rw [mul_comm, pow_mul]
        _ = ω ^ (α⁻¹).val := rfl
        _ = 1 ^ (α⁻¹).val := by rw [h1]
        _ = 1 := one_pow _
    exact hμ1 hm_eq
  have hω_sub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
  have h1_sub_ωinv : 1 - ω⁻¹ ≠ 0 := by
    intro h
    have hinv : ω⁻¹ = 1 := (sub_eq_zero.mp h).symm
    have : ω = 1 := by
      calc
        ω = (ω⁻¹)⁻¹ := (inv_inv ω).symm
        _ = 1⁻¹ := by rw [hinv]
        _ = 1 := inv_one
    exact hω1 this
  have hpow_mul : ∀ i : ZMod p, m ^ (i * α).val = ω ^ i.val := by
    intro i
    rw [ZMod.val_mul, pow_mod_eq hμp, mul_comm, pow_mul]
  let B : ZMod p → ZMod q := fun i => (1 - (ω ^ i.val)⁻¹) * (1 - ω⁻¹)⁻¹
  let D : ZMod p → ZMod q := fun i => (ω ^ i.val - 1) * (ω - 1)⁻¹
  let E : ZMod p → ZMod q := fun i => f * (2 : ZMod q)⁻¹ * (B i ^ 2 - D i)
  let emb : ZMod p → RajahElem p q := fun i => (i * α, B i * β, B i * γ, D i * δ + E i * β * γ)
  have hB0 : B 0 = 0 := by simp [B]
  have hD0 : D 0 = 0 := by simp [D]
  have hE0 : E 0 = 0 := by simp [E, hB0, hD0]
  have hB1 : B 1 = 1 := by
    simp [B, ZMod.val_one p, mul_inv_cancel₀ h1_sub_ωinv]
  have hD1 : D 1 = 1 := by
    simp [D, ZMod.val_one p, mul_inv_cancel₀ hω_sub]
  have hE1 : E 1 = 0 := by
    simp [E, hB1, hD1]
  refine ⟨p, hp, emb, ?_, ?_, ?_, ⟨1, ?_⟩⟩
  · intro i j h
    have hfst : i * α = j * α := congrArg Prod.fst h
    exact mul_right_cancel₀ hα hfst
  · simp [emb, rajahOne, hB0, hD0, hE0]
  · intro i j
    set t : ZMod q := ω ^ i.val
    set s : ZMod q := ω ^ j.val
    have ht0 : t ≠ 0 := pow_ne_zero _ hω0
    have hs0 : s ≠ 0 := pow_ne_zero _ hω0
    have hts : ω ^ (i + j).val = t * s := pow_val_add hωp i j
    have hB_add : B i * s⁻¹ + B j = B (i + j) := by
      dsimp only [B]
      rw [hts]
      field_simp [ht0, hs0, h1_sub_ωinv]
      ring
    have hD_add : D i * s + D j = D (i + j) := by
      dsimp only [D]
      rw [hts]
      field_simp [hω_sub]
      ring
    have hE_add : E i * s + E j + f * B j * B i * s⁻¹ +
        B i * B i * (s - (s ^ 2)⁻¹) * (m - 1)⁻¹ = E (i + j) := by
      have hterm : B i * B i * (s - (s ^ 2)⁻¹) * (m - 1)⁻¹ =
          -(f * (2 : ZMod q)⁻¹) * (B i * B i * (s - (s ^ 2)⁻¹)) := by
        rcases hφ with hp3 | hφ_eq
        · have hs3 : s ^ 3 = 1 := by
            dsimp [s]
            rw [← pow_mul, mul_comm, pow_mul, ← hp3, hωp, one_pow]
          have hs_eq : s - (s ^ 2)⁻¹ = 0 := by
            apply sub_eq_zero.mpr
            apply eq_inv_of_mul_eq_one_right
            have : s ^ 2 * s = s ^ 3 := by ring
            rw [this, hs3]
          simp [hs_eq]
        · have hcoeff : (m - 1)⁻¹ = -(f * (2 : ZMod q)⁻¹) := by
            field_simp [h2q, hm1]
            linear_combination hφ_eq
          rw [hcoeff]
          ring
      rw [hterm]
      dsimp only [E]
      rw [← hB_add, ← hD_add]
      field_simp [h2q, hs0]
      ring
    have hm_j : m ^ (j * α).val = s := hpow_mul j
    have hm_pm1 : m ^ ((p - 1) * (j * α).val) = s⁻¹ := by
      rw [pow_pm1_mul hμp, hm_j]
    have hm_pm2 : m ^ ((p - 2) * (j * α).val) = (s ^ 2)⁻¹ := by
      rw [pow_pm2_mul hp_ge2 hμp, hm_j]
    have hm_sum : m ^ ((i * α).val + (j * α).val) = t * s := by
      rw [pow_add, hpow_mul i, hpow_mul j]
    simp only [emb, rajahMul]
    change (i * α + j * α,
        B i * β * m ^ ((p - 1) * (j * α).val) + B j * β,
        B i * γ * m ^ ((p - 1) * (j * α).val) + B j * γ,
        (D i * δ + E i * β * γ) * m ^ (j * α).val + (D j * δ + E j * β * γ) +
          f * (B j * β) * (B i * γ) * m ^ ((p - 1) * (j * α).val) +
          (B i * β * (B i * γ) * (m ^ (j * α).val - m ^ ((p - 2) * (j * α).val)) +
            (B i * β * (B j * γ) - B j * β * (B i * γ)) *
              (m ^ ((i * α).val + (j * α).val) - m ^ ((p - 1) * (j * α).val))) *
            (m - 1)⁻¹) =
      ((i + j) * α, B (i + j) * β, B (i + j) * γ, D (i + j) * δ + E (i + j) * β * γ)
    rw [hm_j, hm_pm1, hm_pm2, hm_sum]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ring
    · rw [← hB_add]
      ring
    · rw [← hB_add]
      ring
    · rw [← hD_add, ← hE_add]
      ring
  · simp [emb, hB1, hD1, hE1]

end OMA.S_mo_506709.Proof

theorem OMA.solution : type_of% @OMA.S_mo_506709.main := by
  intro p q μ φ hp hq _hp2 hq2 _hdvd hμp hμ1 hφ x
  rcases x with ⟨α, β, γ, δ⟩
  by_cases hα : α = 0
  · subst hα
    by_cases h0 : (0, β, γ, δ) = OMA.S_mo_506709.rajahOne p q
    · rw [h0]
      exact OMA.S_mo_506709.Proof.case_alpha_zero_id hp μ φ
    · exact OMA.S_mo_506709.Proof.case_alpha_zero_nonzero hq hq2 μ φ β γ δ h0
  · exact OMA.S_mo_506709.Proof.case_alpha_nonzero hp hq hq2 μ φ hμp hμ1 hφ α β γ δ hα
