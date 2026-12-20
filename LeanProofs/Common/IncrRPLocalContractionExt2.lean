import LeanProofs.Common.IncrRPLocalContractionExt


/-!
# The local contraction claim, Step 4: the one-step extensions at a history (RP lines 619-626)

`ext_f` (the `f`-chain) and `ext_h` (the `h`-chain): at a history `T'` of positive weight, with the reflected
product-tilted density `q̌` and its convolution `g`, (1) for every budget `M ≥ max(1, X_i)` the state with that
density is a step from `e`; (2) `r_i > 0` implies `g > 0`; (3) the per-history quantity of `path_step` equals the
left side of (sec2-shift-avg) at the extension; (4) both terms of that left side are `≥ 0`.
-/

open scoped BigOperators

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.LC LeanProofs.FinAnalysis.WSift

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable {U : ℝ} {e : LCState G} {T : Finset G} {ℓ σ' : ℝ} {N i : ℕ} {T' : Fin i → G}

open scoped Classical in
/-- The `f`-chain extension (line 619). -/
theorem ext_f (he : e.Valid U) (hU : 1 ≤ U) (hj : (e.j : ℝ) ≤ U) (hlev : IsLevel e T ℓ)
    (hσ1 : omega e.Γ.card U / 2 ≤ σ') (hσ2 : σ' ≤ omega e.Γ.card U) (hσreg : IsRegular e.Γ (σ' * e.ρ))
    (hi : i < N) (hW : 0 < (lcTilt e T σ' U N).W i T') :
    let τ := lcTilt e T σ' U N
    let q := refl (τ.qf i T')
    (∀ M : ℝ, τ.X i T' ≤ M → 1 ≤ M → LCStep U e ⟨e.Γ, σ' * e.ρ, 0, e.f, q, e.β, e.a, M⟩) ∧
    (∀ y, 0 < τ.r i T' y → 0 < conv e.f q y) ∧
    (∀ θ : ℝ, 𝔼 y, τ.r i T' y * (θ * (-Real.log (τ.lamf i T' y)) +
        Real.log (τ.r i T' y / (Real.exp e.a / e.β * τ.lamf i T' y))) =
      θ * 𝔼 y, τ.r i T' y * (e.a - Real.log (e.β * conv e.f q y)) +
        𝔼 y, τ.r i T' y * Real.log (τ.r i T' y / conv e.f q y)) ∧
    0 ≤ 𝔼 y, τ.r i T' y * (e.a - Real.log (e.β * conv e.f q y)) ∧
    0 ≤ 𝔼 y, τ.r i T' y * Real.log (τ.r i T' y / conv e.f q y) := by
  intro τ q
  have hgood : τ.Good := lcTilt_good he hU hj hlev hσ1 hσ2
  have hβ : 0 < e.β := he.2.2.2.2.2.1
  have hf := he.2.2.2.2.2.2.2.1
  have hfa := he.2.2.2.2.2.2.2.2
  have hF := Tilt.Ff_pos_of_W_pos hgood hW
  have hqd : IsDensity (τ.qf i T') := Tilt.isDensity_qf hgood i T' hF
  have hq : IsDensity q := isDensity_refl hqd
  -- `lamf = βe^{-a} g`
  have hlam : ∀ y, τ.lamf i T' y = e.β * Real.exp (-e.a) * conv e.f q y := by
    intro y
    rw [Tilt.lamf_eq hgood i T' hF, conv_refl, Finset.mul_expect]
    refine Finset.expect_congr rfl fun v _ => ?_
    show τ.qf i T' v * (e.β * e.f (v + y) * Real.exp (-e.a)) = _
    ring
  have hg : ∀ y, 0 < τ.r i T' y → 0 < conv e.f q y := by
    intro y hy
    have h1 := Tilt.Ff_pos_of_W_pos hgood (Tilt.W_succ_pos_of_r_pos hgood hy)
    have h2 : 0 < τ.lamf i T' y := div_pos h1 hF
    rw [hlam] at h2
    exact pos_of_mul_pos_right h2 (by positivity)
  have hr0 := Tilt.r_nonneg hgood i T'
  have hr1 := Tilt.expect_r hgood hi hW
  refine ⟨fun M hM hM1 => ?_, hg, fun θ => ?_, ?_, ?_⟩
  · refine ⟨T, ℓ, hlev.1, hlev.2, Or.inl ⟨rfl, rfl, rfl⟩, hq, hM1, rfl, Or.inl ⟨σ', hσ1, hσ2, hσreg, rfl,
      rfl, ?_, ?_⟩⟩
    · intro x hx
      have hmem := Tilt.qf_support (τ := τ) hx
      have : -(-x) ∈ bohr e.Γ (σ' * e.ρ) := neg_mem_bohr hmem
      rw [neg_neg] at this
      simpa using this
    · intro x
      have h1 := Tilt.qf_le hgood i T' hF (-x)
      calc q x / (Fintype.card G : ℝ) = τ.qf i T' (-x) / (Fintype.card G : ℝ) := rfl
        _ ≤ Real.exp (τ.X i T') / (τ.A.card : ℝ) := h1
        _ ≤ Real.exp M / ((bohr e.Γ (σ' * e.ρ)).card : ℝ) :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.2 hM) (Nat.cast_nonneg _)
  · have := per_history_eq (r := τ.r i T') (lam := τ.lamf i T') (g := conv e.f q) (θ := θ)
      (c := e.β * Real.exp (-e.a)) (κ := Real.exp e.a / e.β) (by positivity)
      (by rw [Real.exp_neg]; field_simp) (fun y _ => hlam y) hg hr0
    rw [this]
    congr 2
    refine Finset.expect_congr rfl fun y _ => ?_
    rcases (hr0 y).lt_or_eq with h | h
    · rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul hβ.ne' (hg y h).ne']; ring
    · rw [← h]; ring
  · exact cap_term_nonneg hβ hr0 hg (conv_cap hβ hfa hq)
  · exact kl_nonneg hr0 hr1 hg (conv_nonneg hf.1 hq.1) (by rw [expect_conv, hq.2, mul_one]; exact hf.2)

open scoped Classical in
/-- The `h`-chain extension (line 626). -/
theorem ext_h (he : e.Valid U) (hU : 1 ≤ U) (hj : (e.j : ℝ) ≤ U) (hlev : IsLevel e T ℓ)
    (hσ1 : omega e.Γ.card U / 2 ≤ σ') (hσ2 : σ' ≤ omega e.Γ.card U)
    (hi : i < N) (hW : 0 < (lcTilt e T σ' U N).swap.W i T') :
    let τ := (lcTilt e T σ' U N).swap
    let q := refl (τ.qf i T')
    let β'' := e.β * Real.exp (-2 * (Real.log (e.β / beta T) - ℓ))
    let a'' := e.a - (e.a - ℓ) - (Real.log (e.β / beta T) - ℓ)
    (∀ M : ℝ, τ.X i T' ≤ M → 1 ≤ M → LCStep U e ⟨e.Γ, e.ρ, e.j + 1, mu T, q, β'', a'', M⟩) ∧
    (∀ y, 0 < τ.r i T' y → 0 < conv (mu T) q y) ∧
    (∀ θ : ℝ, 𝔼 y, τ.r i T' y * (θ * (-Real.log (τ.lamf i T' y)) +
        Real.log (τ.r i T' y / ((beta T)⁻¹ * τ.lamf i T' y))) =
      θ * 𝔼 y, τ.r i T' y * (a'' - Real.log (β'' * conv (mu T) q y)) +
        𝔼 y, τ.r i T' y * Real.log (τ.r i T' y / conv (mu T) q y)) ∧
    0 ≤ 𝔼 y, τ.r i T' y * (a'' - Real.log (β'' * conv (mu T) q y)) ∧
    0 ≤ 𝔼 y, τ.r i T' y * Real.log (τ.r i T' y / conv (mu T) q y) := by
  intro τ q β'' a''
  have hgood : τ.Good := (lcTilt_good he hU hj hlev hσ1 hσ2).swap
  have hβ : 0 < e.β := he.2.2.2.2.2.1
  have hbT := beta_pos hlev.1
  have hF := Tilt.Ff_pos_of_W_pos hgood hW
  have hqd : IsDensity (τ.qf i T') := Tilt.isDensity_qf hgood i T' hF
  have hq : IsDensity q := isDensity_refl hqd
  have hμ := isDensity_mu hlev.1
  -- `lamh = b_T g`
  have hlam : ∀ y, τ.lamf i T' y = beta T * conv (mu T) q y := by
    intro y
    rw [Tilt.lamf_eq hgood i T' hF, conv_refl, Finset.mul_expect]
    refine Finset.expect_congr rfl fun v _ => ?_
    show τ.qf i T' v * (if v + y ∈ T then (1:ℝ) else 0) = _
    rw [mu_apply]
    split_ifs with hT1
    · field_simp
    · simp
  have hg : ∀ y, 0 < τ.r i T' y → 0 < conv (mu T) q y := by
    intro y hy
    have h1 := Tilt.Ff_pos_of_W_pos hgood (Tilt.W_succ_pos_of_r_pos hgood hy)
    have h2 : 0 < τ.lamf i T' y := div_pos h1 hF
    rw [hlam] at h2
    exact pos_of_mul_pos_right h2 hbT.le
  have hr0 := Tilt.r_nonneg hgood i T'
  have hr1 := Tilt.expect_r hgood hi hW
  have hβ'' : 0 < β'' := by positivity
  have hcapeq : β'' * (beta T)⁻¹ = Real.exp a'' := by
    simp only [β'', a'']
    rw [show e.a - (e.a - ℓ) - (Real.log (e.β / beta T) - ℓ) = 2 * ℓ - Real.log (e.β / beta T) by ring,
      show -2 * (Real.log (e.β / beta T) - ℓ) = 2 * ℓ - 2 * Real.log (e.β / beta T) by ring,
      Real.exp_sub, Real.exp_sub, show 2 * Real.log (e.β / beta T) = ((2:ℕ):ℝ) * Real.log (e.β / beta T) by
        norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    field_simp
  refine ⟨fun M hM hM1 => ?_, hg, fun θ => ?_, ?_, ?_⟩
  · refine ⟨T, ℓ, hlev.1, hlev.2, Or.inr ⟨rfl, rfl, rfl⟩, hq, hM1, rfl, Or.inr ⟨rfl, rfl, ?_, ?_⟩⟩
    · intro x hx
      have hmem := Tilt.qf_support (τ := τ) hx
      have : -(-x) ∈ hostPlus e.Γ e.ρ U e.j := neg_mem_bohr hmem
      rw [neg_neg] at this
      unfold hostPlus at this
      push_cast
      exact this
    · intro x
      have h1 := Tilt.qf_le hgood i T' hF (-x)
      have hsub : ((bohr e.Γ e.ρ).card : ℝ) ≤ (hostPlus e.Γ e.ρ U e.j).card := by
        exact_mod_cast Finset.card_le_card (bohr_subset_hostPlus e.Γ he.1.2.1.le)
      have hpos : (0:ℝ) < (bohr e.Γ e.ρ).card := by
        exact_mod_cast (bohr_nonempty e.Γ he.1.2.1.le).card_pos
      calc q x / (Fintype.card G : ℝ) = τ.qf i T' (-x) / (Fintype.card G : ℝ) := rfl
        _ ≤ Real.exp (τ.X i T') / (τ.A.card : ℝ) := h1
        _ ≤ Real.exp M / ((bohr e.Γ e.ρ).card : ℝ) := by
            apply div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 hM) hpos hsub
  · have := per_history_eq (r := τ.r i T') (lam := τ.lamf i T') (g := conv (mu T) q) (θ := θ)
      (c := beta T) (κ := (beta T)⁻¹) hbT (by field_simp) (fun y _ => hlam y) hg hr0
    rw [this]
    congr 2
    refine Finset.expect_congr rfl fun y _ => ?_
    rcases (hr0 y).lt_or_eq with h | h
    · rw [Real.log_mul hβ''.ne' (hg y h).ne']
      have : a'' - Real.log β'' = -Real.log (beta T) := by
        have := congrArg Real.log hcapeq
        rw [Real.log_mul hβ''.ne' (inv_pos.2 hbT).ne', Real.log_inv, Real.log_exp] at this
        linarith
      rw [show a'' - (Real.log β'' + Real.log (conv (mu T) q y)) =
        (a'' - Real.log β'') - Real.log (conv (mu T) q y) by ring, this]
    · rw [← h]; ring
  · refine cap_term_nonneg hβ'' hr0 hg (fun y => ?_)
    have := conv_cap (β := β'') (a := a'') (f := mu T) hβ'' (fun x => by
      rw [← hcapeq]; exact mul_le_mul_of_nonneg_left (mu_le T x) hβ''.le) hq y
    exact this
  · exact kl_nonneg hr0 hr1 hg (conv_nonneg (mu_nonneg T) hq.1) (by rw [expect_conv, hq.2, hμ.2, mul_one])

end LeanProofs.IncrRP
