import LeanProofs.Common.IncrRPLocalContractionLimits
import LeanProofs.Common.LCTiltZ
import LeanProofs.Common.LCShiftAvg
import LeanProofs.Common.WeightedSift


/-!
# The local contraction claim, Step 4: the tilted experiment at a state, and its one-step extensions

For a valid state `e`, a level `(T, ℓ)` of it, a regular dilate `V_* = V(Γ, σ'ρ)` (`σ' ∈ [ω/2, ω]`) and
`V_+ = V_{1+(j+1)ω}`, `lcTilt e T σ' U N` is the tilted experiment of lines 592-596 (`φ = βf e^{-a}`, `ψ = 1_T`).

* `lcTilt_good`: its standing hypotheses (`Z > 0` from (sec2-moment-bounds));
* `lcTilt_hZf`, `lcTilt_hZh`: the two forms of `A_N ≤ m + log 2` used for (sec2-crossed-end);
* `ext_f`, `ext_h`: at a history with positive weight, the convolution `g_{fi} = f * q̌_{fi}` (resp.
  `g_{hi} = h * q̌_{hi}`) is the state of a one-step extension of `e` ("with valid budget `X_i + 1 + εmw/2`",
  line 619; template `(f, β, a')` on `V_*`, resp. the rescaled `h`-template on `V_+`, line 626), the conditional
  density `r_i` lives on `{g > 0}`, and the per-history quantity of `path_step` is the left side of
  (sec2-shift-avg) at that extension.
-/

open scoped BigOperators

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.LC LeanProofs.FinAnalysis.WSift

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped Classical in
/-- The tilted experiment of Step 4 at a state `e` and a level set `T`. -/
noncomputable def lcTilt (e : LCState G) (T : Finset G) (σ' U : ℝ) (N : ℕ) : Tilt G :=
  ⟨fun x => e.β * e.f x * Real.exp (-e.a), fun x => if x ∈ T then 1 else 0,
    bohr e.Γ (σ' * e.ρ), hostPlus e.Γ e.ρ U e.j, N⟩

section

variable {U : ℝ} {e : LCState G} {T : Finset G} {ℓ σ' : ℝ} {N : ℕ}

theorem level_expect (he : e.Valid U) (hlev : IsLevel e T ℓ) :
    Real.exp ℓ ≤ e.β * 𝔼 x, conv e.f e.q x * mu T x := by
  have hβ : 0 < e.β := he.2.2.2.2.2.1
  rw [Finset.expect_congr rfl (fun x _ => mul_comm (conv e.f e.q x) (mu T x)), expect_mu_mul hlev.1]
  rw [Finset.mul_expect]
  calc Real.exp ℓ = 𝔼 x ∈ T, Real.exp ℓ := (Finset.expect_const hlev.1 _).symm
    _ ≤ _ := Finset.expect_le_expect fun x hx => hlev.2 x hx

/-- The moment data of (sec2-moment-bounds) at `e` with target `ℓ`. -/
theorem lc_eq6 (he : e.Valid U) (hU : 1 ≤ U) (hj : (e.j : ℝ) ≤ U) (hlev : IsLevel e T ℓ)
    (hσ1 : omega e.Γ.card U / 2 ≤ σ') (hσ2 : σ' ≤ omega e.Γ.card U) :
    (∀ p : ℕ, 0 < siftMoment (siftWeight e.Γ e.ρ U e.j σ') (siftJ e.β e.f (mu T)) p) ∧
    (∀ p : ℕ, siftA (siftWeight e.Γ e.ρ U e.j σ') (siftJ e.β e.f (mu T)) ℓ p ≤ e.m + Real.log 2) := by
  have he' := he
  obtain ⟨hpres, hreg, hq, hpc, hm, hβ, -, hf, -⟩ := he
  have hσ0 : 0 ≤ σ' := le_trans (by have := omega_nonneg e.Γ.card U; linarith) hσ1
  have hJ := siftJ_nonneg (β := e.β) hβ.le hf.1 (mu_nonneg T)
  have hqw := le_two_exp_mul_siftWeight hpres hreg hpc hU hj hσ1 hσ2
  have hw0 : ∀ z, 0 ≤ siftWeight e.Γ e.ρ U e.j σ' z := fun z => corr_nonneg (mu_nonneg _) (mu_nonneg _) z
  have hw1 : 𝔼 z, siftWeight e.Γ e.ρ U e.j σ' z = 1 := by
    rw [siftWeight, expect_corr, expect_mu (bohr_nonempty _ (mul_nonneg hσ0 hpres.2.1.le)),
      expect_mu (hostPlus_nonempty hpres.2.1.le), one_mul]
  have hb : Real.exp ℓ ≤ 𝔼 z, e.q z * siftJ e.β e.f (mu T) z := by
    rw [expect_mul_siftJ]
    exact level_expect he' hlev
  obtain ⟨-, hpos, -, -, hA, -⟩ := eq6_core hw0 hw1 hJ hq hqw hb hm
  exact ⟨hpos, hA⟩

theorem lcTilt_Z (he : e.Valid U) (hlev : IsLevel e T ℓ) (hσ0 : 0 ≤ σ') :
    (lcTilt e T σ' U N).Z =
      (beta T * Real.exp (-e.a)) ^ N * siftMoment (siftWeight e.Γ e.ρ U e.j σ') (siftJ e.β e.f (mu T)) N :=
  Z_eq hlev.1 (bohr_nonempty _ (mul_nonneg hσ0 he.1.2.1.le)) (hostPlus_nonempty he.1.2.1.le) N

theorem lcTilt_good (he : e.Valid U) (hU : 1 ≤ U) (hj : (e.j : ℝ) ≤ U) (hlev : IsLevel e T ℓ)
    (hσ1 : omega e.Γ.card U / 2 ≤ σ') (hσ2 : σ' ≤ omega e.Γ.card U) : (lcTilt e T σ' U N).Good := by
  classical
  have hσ0 : 0 ≤ σ' := le_trans (by have := omega_nonneg e.Γ.card U; linarith) hσ1
  obtain ⟨hpos, -⟩ := lc_eq6 he hU hj hlev hσ1 hσ2
  have hβ : 0 < e.β := he.2.2.2.2.2.1
  have hf := he.2.2.2.2.2.2.2.1
  have hfa := he.2.2.2.2.2.2.2.2
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, bohr_nonempty _ (mul_nonneg hσ0 he.1.2.1.le),
    hostPlus_nonempty he.1.2.1.le, ?_⟩
  · show 0 ≤ e.β * e.f x * Real.exp (-e.a)
    exact mul_nonneg (mul_nonneg hβ.le (hf.1 x)) (Real.exp_pos _).le
  · show 0 ≤ (if x ∈ T then (1:ℝ) else 0)
    split_ifs <;> norm_num
  · show e.β * e.f x * Real.exp (-e.a) ≤ 1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hfa x
  · show (if x ∈ T then (1:ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  · rw [lcTilt_Z he hlev hσ0]
    exact mul_pos (pow_pos (mul_pos (beta_pos hlev.1) (Real.exp_pos _)) _) (hpos N)

/-- `-log Z - N log(e^a/β) ≤ N d_2 + m + log 2` (the `f`-chain form of `A_N ≤ m + log 2`). -/
theorem lcTilt_hZf (he : e.Valid U) (hU : 1 ≤ U) (hj : (e.j : ℝ) ≤ U) (hlev : IsLevel e T ℓ)
    (hσ1 : omega e.Γ.card U / 2 ≤ σ') (hσ2 : σ' ≤ omega e.Γ.card U) :
    -Real.log (lcTilt e T σ' U N).Z - N * Real.log (Real.exp e.a / e.β) ≤
      N * (Real.log (e.β / beta T) - ℓ) + e.m + Real.log 2 := by
  have hσ0 : 0 ≤ σ' := le_trans (by have := omega_nonneg e.Γ.card U; linarith) hσ1
  obtain ⟨hpos, hA⟩ := lc_eq6 he hU hj hlev hσ1 hσ2
  have hβ : 0 < e.β := he.2.2.2.2.2.1
  have hbT := beta_pos hlev.1
  rw [lcTilt_Z he hlev hσ0, Real.log_mul (pow_pos (by positivity) _).ne' (hpos N).ne', Real.log_pow,
    Real.log_mul hbT.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div (Real.exp_pos _).ne' hβ.ne',
    Real.log_exp, Real.log_div hβ.ne' hbT.ne']
  have := hA N
  unfold siftA at this
  linarith

/-- `-log Z - N log(1/b_T) ≤ N d_1 + m + log 2` (the `h`-chain form). -/
theorem lcTilt_hZh (he : e.Valid U) (hU : 1 ≤ U) (hj : (e.j : ℝ) ≤ U) (hlev : IsLevel e T ℓ)
    (hσ1 : omega e.Γ.card U / 2 ≤ σ') (hσ2 : σ' ≤ omega e.Γ.card U) :
    -Real.log (lcTilt e T σ' U N).Z - N * Real.log (beta T)⁻¹ ≤ N * (e.a - ℓ) + e.m + Real.log 2 := by
  have hσ0 : 0 ≤ σ' := le_trans (by have := omega_nonneg e.Γ.card U; linarith) hσ1
  obtain ⟨hpos, hA⟩ := lc_eq6 he hU hj hlev hσ1 hσ2
  have hbT := beta_pos hlev.1
  rw [lcTilt_Z he hlev hσ0, Real.log_mul (pow_pos (by positivity) _).ne' (hpos N).ne', Real.log_pow,
    Real.log_mul hbT.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv]
  have := hA N
  unfold siftA at this
  linarith

end

theorem conv_cap {β a : ℝ} {f q : G → ℝ} (hβ : 0 < β) (hfa : ∀ x, β * f x ≤ Real.exp a) (hq : IsDensity q)
    (x : G) : β * conv f q x ≤ Real.exp a := by
  have h1 : conv f q x ≤ conv (fun _ => Real.exp a / β) q x :=
    conv_le_conv (fun y => by rw [le_div_iff₀ hβ, mul_comm]; exact hfa y) hq.1 x
  have h2 : conv (fun _ : G => Real.exp a / β) q x = Real.exp a / β := by
    unfold conv
    rw [← Finset.mul_expect]
    have : 𝔼 y, q (x - y) = 𝔼 y, q y := Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y => rfl
    rw [this, hq.2, mul_one]
  rw [h2, le_div_iff₀ hβ] at h1; linarith

/-- The per-history identity: if `lam = c g` with `c > 0` wherever `r > 0`, and `κ c = 1`, then
`𝔼 r (θ(-log lam) + log(r/(κ lam))) = θ 𝔼 r (-log c - log g) + 𝔼 r log(r/g)`. -/
theorem per_history_eq {r lam g : G → ℝ} {c κ θ : ℝ} (hc : 0 < c) (hκ : κ * c = 1)
    (hlam : ∀ y, 0 < r y → lam y = c * g y) (hg : ∀ y, 0 < r y → 0 < g y) (hr : ∀ y, 0 ≤ r y) :
    𝔼 y, r y * (θ * (-Real.log (lam y)) + Real.log (r y / (κ * lam y))) =
      θ * 𝔼 y, r y * (-Real.log c - Real.log (g y)) + 𝔼 y, r y * Real.log (r y / g y) := by
  rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun y _ => ?_
  rcases (hr y).lt_or_eq with h | h
  · rw [hlam y h, Real.log_mul hc.ne' (hg y h).ne', show κ * (c * g y) = g y by rw [← mul_assoc, hκ, one_mul]]
    ring
  · rw [← h]; ring

theorem kl_nonneg {r g : G → ℝ} (hr0 : ∀ y, 0 ≤ r y) (hr1 : 𝔼 y, r y = 1) (hrg : ∀ y, 0 < r y → 0 < g y)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : 𝔼 y, g y ≤ 1) : 0 ≤ 𝔼 y, r y * Real.log (r y / g y) := by
  have := gibbs_step (w := fun _ => 1) hr0 hr1 hrg (fun _ _ => one_pos) hg0 (fun _ => zero_le_one)
    (by simp only [mul_one]; exact hg1)
  simpa using this

theorem cap_term_nonneg {r g : G → ℝ} {β a : ℝ} (hβ : 0 < β) (hr0 : ∀ y, 0 ≤ r y)
    (hrg : ∀ y, 0 < r y → 0 < g y) (hcap : ∀ y, β * g y ≤ Real.exp a) :
    0 ≤ 𝔼 y, r y * (a - Real.log (β * g y)) := by
  refine Finset.expect_nonneg fun y _ => ?_
  rcases (hr0 y).lt_or_eq with h | h
  · have := Real.log_le_log (mul_pos hβ (hrg y h)) (hcap y)
    rw [Real.log_exp] at this
    exact mul_nonneg h.le (by linarith)
  · rw [← h, zero_mul]

end LeanProofs.IncrRP
