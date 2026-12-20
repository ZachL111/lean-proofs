import LeanProofs.E142.RepeatedSmoothing.Section6Basic

/-!
# repeated-smoothing, Section 6, node T1a: the two scales (lines 871-877)

"Both `β_B(μ_A*μ_{B_end})` and `β_B(μ_A*μ_{B_mid})` are supported on `B_{1+c_loc/d}` and have mean at least
`1-σ` on that set. Each is the density on a translate of the corresponding host divided by `α`. If one takes a
value at least `1+2σ`, we have a density gain with unchanged rank. Otherwise at a point where their sum is at
least `2-2σ`, each is at least `1-4σ`."

The statement is written with the relative densities `|(A + t) ∩ S|/|S|` directly; the identity
`β_B(μ_A*μ_S)(x) = |A ∩ (x - S)|/(α|S|)` that the paper uses to pass between the two forms is
`beta_mul_conv_mu_mu` below. The two hosts only need radii at most `c_loc r/d` (the paper's
`B_end ≺_{c_loc/d} B` and `B_mid ≺_{c_loc/(2d)} B_end` both satisfy this).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `Σ_t |{a ∈ A : a + t ∈ S}| = |A| |S|`. -/
theorem sum_card_filter_add_mem [DecidableEq G] (A S : Finset G) :
    ∑ t, ((A.filter fun a => a + t ∈ S).card : ℝ) = (A.card : ℝ) * S.card := by
  classical
  have h1 : ∀ t, ((A.filter fun a => a + t ∈ S).card : ℝ) = ∑ a ∈ A, if a + t ∈ S then (1 : ℝ) else 0 := by
    intro t; rw [Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a : G, (∑ t : G, if a + t ∈ S then (1 : ℝ) else 0) = S.card := by
    intro a
    rw [Finset.sum_boole]
    have : (univ.filter fun t => a + t ∈ S) = S.image (fun s => s - a) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨a + t, h, by abel⟩
      · rintro ⟨s, hs, rfl⟩; simpa using hs
    rw [this, card_image_of_injective _ (sub_left_injective)]
  simp_rw [h2]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The paper's form of the relative density (line 874): `β_B (μ_A * μ_S)(x) = |A ∩ (x - S)|/(α |S|)`
with `α = |A|/|B|`. -/
theorem beta_mul_conv_mu_mu [DecidableEq G] (A B S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (x : G) :
    beta B * conv (mu A) (mu S) x =
      ((A.filter fun a => x - a ∈ S).card : ℝ) / (((A.card : ℝ) / B.card) * S.card) := by
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold conv
  rw [Fintype.expect_eq_sum_div_card]
  have h1 : ∀ y, mu A y * mu S (x - y) =
      (beta A)⁻¹ * (beta S)⁻¹ * (if y ∈ A.filter (fun a => x - a ∈ S) then 1 else 0) := by
    intro y
    rw [mu_apply A, mu_apply S]
    by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ S <;> simp [hy, hxy]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_boole]
  unfold beta
  rcases Nat.eq_zero_or_pos B.card with hB | hB
  · simp [hB]
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB
  have e : (univ.filter fun y => y ∈ A.filter (fun a => x - a ∈ S)) = A.filter (fun a => x - a ∈ S) := by
    ext y; simp
  rw [e]
  field_simp

/-- **Node T1a** (lines 871-877). `B` regular of rank `d ≥ 1` and radius `r`, `A ⊆ B` nonempty, `α = |A|/|B|`,
and two hosts `S₁ = V(Γ, r₁)`, `S₂ = V(Γ, r₂)` of radii at most `c_loc r/d`. Either one host has a translate
of `A` of relative density at least `(1+2σ)α`, or one translate `A + t` has relative density at least
`(1-4σ)α` on both. -/
theorem two_scales [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r : ℝ} (hB : IsBohrPresentation Γ r)
    (hreg : IsRegular Γ r) {A : Finset G} (hA : A ⊆ bohr Γ r) (hAne : A.Nonempty) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁' : r₁ ≤ cloc / Γ.card * r) (hr₂ : 0 ≤ r₂) (hr₂' : r₂ ≤ cloc / Γ.card * r) :
    (∃ t : G, (1 + 2 * sig) * ((A.card : ℝ) / (bohr Γ r).card) * (bohr Γ r₁).card ≤
        ((A.image (· + t)) ∩ bohr Γ r₁).card) ∨
    (∃ t : G, (1 + 2 * sig) * ((A.card : ℝ) / (bohr Γ r).card) * (bohr Γ r₂).card ≤
        ((A.image (· + t)) ∩ bohr Γ r₂).card) ∨
    (∃ t : G, (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) * (bohr Γ r₁).card ≤
        ((A.image (· + t)) ∩ bohr Γ r₁).card ∧
      (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) * (bohr Γ r₂).card ≤
        ((A.image (· + t)) ∩ bohr Γ r₂).card) := by
  obtain ⟨hΓ, hr0, -⟩ := hB
  set d : ℝ := (Γ.card : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast hΓ.card_pos
  set B := bohr Γ r with hBdef
  set S₁ := bohr Γ r₁
  set S₂ := bohr Γ r₂
  set Bp := bohr Γ ((1 + cloc / d) * r) with hBp
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast card_bohr_pos' Γ hr0.le
  have hS₁c : (0 : ℝ) < S₁.card := by exact_mod_cast card_bohr_pos' Γ hr₁
  have hS₂c : (0 : ℝ) < S₂.card := by exact_mod_cast card_bohr_pos' Γ hr₂
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  set α : ℝ := (A.card : ℝ) / B.card with hα
  have hα0 : 0 < α := div_pos hAc hBc
  -- the size of `B^+` (regularity with `u = c_loc/d`)
  have hu : |cloc / d| ≤ 1 / (100 * d) := by
    rw [abs_of_pos (div_pos cloc_pos hd0), div_le_div_iff₀ hd0 (by positivity)]
    have := cloc_le; nlinarith
  have hBp_le : (Bp.card : ℝ) ≤ (1 + sig) * B.card := by
    have h := (card_bohr_one_add_mem_Icc hr0.le hreg hu).2
    rw [abs_of_pos (div_pos cloc_pos hd0)] at h
    have e : 100 * d * (cloc / d) = sig := by rw [sig_eq]; field_simp
    rw [e] at h; exact h
  have hBpc : (0 : ℝ) < Bp.card := by
    exact_mod_cast card_bohr_pos' Γ (mul_nonneg (add_pos one_pos (div_pos cloc_pos hd0)).le hr0.le)
  -- support: a translate meeting `S_i` has its parameter in `B^+`
  have hsupp : ∀ (ρ' : ℝ), ρ' ≤ cloc / d * r → ∀ t, t ∉ Bp → (A.filter fun a => a + t ∈ bohr Γ ρ').card = 0 := by
    intro ρ' hρ' t ht
    rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hat
    apply ht
    have h1 := sub_mem_bohr hat (hA ha)
    rw [add_sub_cancel_left] at h1
    refine bohr_mono Γ ?_ h1
    rw [add_mul, one_mul]; linarith
  -- the sum of the two relative densities over `B^+`
  set u : G → ℝ := fun t => ((A.filter fun a => a + t ∈ S₁).card : ℝ) / S₁.card
  set v : G → ℝ := fun t => ((A.filter fun a => a + t ∈ S₂).card : ℝ) / S₂.card
  have hsum : ∑ t ∈ Bp, (u t + v t) = 2 * A.card := by
    have hu' : ∑ t ∈ Bp, u t = ∑ t, u t := by
      refine Finset.sum_subset (subset_univ _) fun t _ ht => ?_
      simp only [u]; rw [hsupp r₁ hr₁' t ht]; simp
    have hv' : ∑ t ∈ Bp, v t = ∑ t, v t := by
      refine Finset.sum_subset (subset_univ _) fun t _ ht => ?_
      simp only [v]; rw [hsupp r₂ hr₂' t ht]; simp
    rw [Finset.sum_add_distrib, hu', hv']
    simp only [u, v]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_card_filter_add_mem, sum_card_filter_add_mem]
    field_simp; ring
  have hBpne : Bp.Nonempty :=
    bohr_nonempty Γ (mul_nonneg (add_pos one_pos (div_pos cloc_pos hd0)).le hr0.le)
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hBpne
    (f := fun _ => 2 * (A.card : ℝ) / Bp.card) (g := fun t => u t + v t) (by
      rw [hsum, Finset.sum_const, nsmul_eq_mul]; field_simp; rfl)
  have hlow : (2 - 2 * sig) * α ≤ u t + v t := by
    refine le_trans ?_ ht
    show (2 - 2 * sig) * α ≤ 2 * (A.card : ℝ) / Bp.card
    rw [le_div_iff₀ hBpc]
    calc (2 - 2 * sig) * α * Bp.card ≤ (2 - 2 * sig) * α * ((1 + sig) * B.card) := by
          have : 0 ≤ (2 - 2 * sig) * α := mul_nonneg (by have := sig_le; linarith) hα0.le
          exact mul_le_mul_of_nonneg_left hBp_le this
      _ = (1 - sig ^ 2) * (2 * (α * B.card)) := by ring
      _ ≤ 1 * (2 * (α * B.card)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg sig]
      _ = 2 * A.card := by rw [hα, div_mul_cancel₀ _ hBc.ne']; ring
  have e1 : ((A.image (· + t)) ∩ S₁).card = (A.filter fun a => a + t ∈ S₁).card :=
    card_image_add_inter A S₁ t
  have e2 : ((A.image (· + t)) ∩ S₂).card = (A.filter fun a => a + t ∈ S₂).card :=
    card_image_add_inter A S₂ t
  have hut : u t * S₁.card = (A.filter fun a => a + t ∈ S₁).card := by
    simp only [u]; field_simp
  have hvt : v t * S₂.card = (A.filter fun a => a + t ∈ S₂).card := by
    simp only [v]; field_simp
  by_cases h1 : (1 + 2 * sig) * α ≤ u t
  · left; refine ⟨t, ?_⟩
    rw [e1, ← hut]; exact mul_le_mul_of_nonneg_right h1 hS₁c.le
  by_cases h2 : (1 + 2 * sig) * α ≤ v t
  · right; left; refine ⟨t, ?_⟩
    rw [e2, ← hvt]; exact mul_le_mul_of_nonneg_right h2 hS₂c.le
  push Not at h1 h2
  right; right; refine ⟨t, ?_, ?_⟩
  · rw [e1, ← hut]
    refine mul_le_mul_of_nonneg_right ?_ hS₁c.le
    nlinarith
  · rw [e2, ← hvt]
    refine mul_le_mul_of_nonneg_right ?_ hS₂c.le
    nlinarith

end LeanProofs.E142.RepeatedSmoothing
