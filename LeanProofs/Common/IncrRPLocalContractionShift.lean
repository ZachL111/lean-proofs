import LeanProofs.Common.IncrRPLocalContractionBest
import LeanProofs.Common.LCShiftAvg
import LeanProofs.Common.LCIntegral


/-!
# The local contraction claim: (sec2-shift-avg), uniformly in `θ ∈ [0, R_0]` (RP lines 581-590)

`shift_avg_uniform`: for fixed reachability bounds, `R_0 > 0` and `ε > 0`, `𝒰`-eventually, at every reachable
state at index `n`, for every density `r` on `{g > 0}` and every `θ ∈ [0, R_0]`,
`θ 𝔼_r[a - log βg] + 𝔼_r log(r/g) ≥ K(θ) τ_n(x) - ε t_n`, `K(θ) = Cθ/(1+θ)`.

Proof: (sec2-best-level) on a finite grid `θ_i = i R_0/J` (`best_level`), `shift_avg_state` at a grid point
`θ_i ∈ [θ - 2h, θ - h]` (`h = R_0/J`), monotonicity in `θ` (both expectations are `≥ 0`), and the Lipschitz bound
`K(θ) - K(θ_i) ≤ C(θ - θ_i)`. The entropy error `log(2 + 𝔼_r[a - log βg])` of `shift_avg_state` is absorbed by the
extra `h 𝔼_r[a - log βg]` that the step from `θ_i` to `θ` provides (the text instead assumes
`𝔼_r[...] ≤ (2/θ)τ` "since otherwise the left side exceeds `2τ`"); the remaining error is a constant, `o(t)`.
-/

open scoped BigOperators
open Filter Topology

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.LC

theorem log_two_add_le {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < h) :
    Real.log (2 + μ) ≤ Real.log 2 + Real.log (1 + 1 / h) + h * μ := by
  have h1 : Real.log (2 + μ) ≤ Real.log 2 + Real.log (1 + μ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (1 + μ) ≤ Real.log (1 + 1 / h) + h * μ := by
    rcases le_total μ (1 / h) with hle | hle
    · have := Real.log_le_log (by linarith) (by linarith : 1 + μ ≤ 1 + 1 / h)
      nlinarith
    · have hpos : 0 < 1 + 1 / h := by positivity
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < 1 + μ) hpos)
      rw [Real.log_div (by linarith) hpos.ne'] at this
      have e : (1 + μ) / (1 + 1 / h) - 1 = (μ - 1 / h) / (1 + 1 / h) := by field_simp; ring
      rw [e] at this
      have : (μ - 1 / h) / (1 + 1 / h) ≤ h * μ := by
        rw [div_le_iff₀ hpos]
        have : h * (1 / h) = 1 := by field_simp
        nlinarith
      linarith
  linarith

theorem Kfun_lip {C θ θ' : ℝ} (hC : 0 ≤ C) (hθ' : 0 ≤ θ') (hle : θ' ≤ θ) :
    Kfun C θ - Kfun C θ' ≤ C * (θ - θ') := by
  have h1 : (0:ℝ) < 1 + θ := by linarith
  have h2 : (0:ℝ) < 1 + θ' := by linarith
  have e1 : Kfun C θ = C - C / (1 + θ) := by unfold Kfun; field_simp; ring
  have e2 : Kfun C θ' = C - C / (1 + θ') := by unfold Kfun; field_simp; ring
  rw [e1, e2]
  have e3 : C - C / (1 + θ) - (C - C / (1 + θ')) = C * (θ - θ') / ((1 + θ) * (1 + θ')) := by
    field_simp; ring
  rw [e3, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ C * (θ - θ') := mul_nonneg hC (by linarith)
  have h4 : 1 ≤ (1 + θ) * (1 + θ') := by nlinarith
  nlinarith

theorem Kfun_le {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) : Kfun C θ ≤ C * θ := by
  have := Kfun_lip hC le_rfl hθ
  simp [Kfun] at this ⊢; linarith

namespace CxSeq

variable {B : ℝ} (S : CxSeq B)

theorem τ_le (hB : 0 < B) {n : ℕ} {X x : ℝ} (hX : 1 ≤ X) (hx : 1 / X ≤ x) :
    S.τ n x ≤ X ^ (1 / B) * S.t n := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hw := S.w_ge hB n hx0
  have hwX : 1 / X ≤ S.w n x := by
    refine le_trans ?_ hw
    exact le_min (by rw [div_le_one (by linarith)]; exact hX) hx
  have hw0 : 0 < S.w n x := S.w_pos hB n hx0
  unfold τ
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hw0 _)]
  have : (1 / X) ^ (1 / B) ≤ S.w n x ^ (1 / B) := Real.rpow_le_rpow (by positivity) hwX (by positivity)
  rw [Real.div_rpow zero_le_one (by linarith), Real.one_rpow] at this
  have hXp : 0 < X ^ (1 / B) := Real.rpow_pos_of_pos (by linarith) _
  rw [div_le_iff₀ hXp] at this
  have ht := S.t_pos n
  nlinarith

/-- (sec2-shift-avg), uniformly in `θ ∈ [0, R_0]` (lines 581-590). -/
theorem shift_avg_uniform (hB : 0 < B) (hB1 : B ≤ 1) {k : ℕ} {X κ : ℝ} (hX : 1 ≤ X) (hκ : 0 ≤ κ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ e, S.Reach n k X κ e → ∀ r : S.G n → ℝ, (∀ y, 0 ≤ r y) → 𝔼 y, r y = 1 →
      (∀ y, 0 < r y → 0 < conv e.f e.q y) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ R₀ →
      Kfun S.Cval θ * S.τ n (e.m / S.m n) - ε * S.t n ≤
        θ * 𝔼 y, r y * (e.a - Real.log (e.β * conv e.f e.q y)) +
          𝔼 y, r y * Real.log (r y / conv e.f e.q y) := by
  set C := S.Cval with hCdef
  have hC1 : 1 ≤ C := S.one_le_Cval hB hB1
  obtain ⟨Xp, hXp⟩ : ∃ Xp : ℝ, Xp = X ^ (1 / B) := ⟨_, rfl⟩
  have hXp1 : 1 ≤ Xp := by rw [hXp]; exact Real.one_le_rpow hX (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (4 * Xp) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * C * R₀ / δ)
  have hJ0 : (0:ℝ) < J := lt_trans (by positivity) hJ
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = R₀ / J := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hCh : 2 * C * h ≤ δ := by
    rw [hh, show 2 * C * (R₀ / J) = 2 * C * R₀ / J by ring, div_le_iff₀ hJ0]
    rw [div_lt_iff₀ hδ0] at hJ; linarith
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = R₀ + 2 + Real.log 2 + Real.log (1 + 1 / h) := ⟨_, rfl⟩
  -- the grid events
  have hgrid : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ i : Fin J, ∀ z ∈ S.P n k X κ,
      C * (((i : ℕ) + 1 : ℝ) * h) / (1 + ((i : ℕ) + 1 : ℝ) * h) - δ ≤
        (((i : ℕ) + 1 : ℝ) * h) * z.1 + z.2 :=
    Filter.eventually_all.2 fun i => S.best_level hB hB1 hX hκ (by positivity) hδ0
  -- `t_n` large
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Kc / ε)
  filter_upwards [hgrid, eventually_ge N] with n hgn hnN e he r hr0 hr1 hrg θ hθ0 hθR
  have hv := (Reach.valid S he).1
  set g := conv e.f e.q with hg
  have hβ : 0 < e.β := hv.2.2.2.2.2.1
  have hg0 : ∀ y, 0 ≤ g y := hv.conv_nonneg'
  have hcap : ∀ y, e.β * g y ≤ Real.exp e.a := hv.conv_le_exp
  set μ := 𝔼 y, r y * (e.a - Real.log (e.β * g y)) with hμ
  set KL := 𝔼 y, r y * Real.log (r y / g y) with hKL
  have hμ0 : 0 ≤ μ := Finset.expect_nonneg fun y _ => by
    rcases (hr0 y).lt_or_eq with hy | hy
    · have := Real.log_le_log (mul_pos hβ (hrg y hy)) (hcap y)
      rw [Real.log_exp] at this
      exact mul_nonneg hy.le (by linarith)
    · rw [← hy, zero_mul]
  have hKL0 : 0 ≤ KL := by
    have := gibbs_step (w := fun _ => 1) hr0 hr1 hrg (fun _ _ => one_pos) hg0 (fun _ => zero_le_one)
      (by simp only [mul_one]; exact hv.expect_conv_le)
    simpa using this
  set x := e.m / S.m n with hx
  have hx1 : 1 / X ≤ x := by
    obtain ⟨-, -, -, hmX, -⟩ := he
    rw [hx, le_div_iff₀ (S.m_pos n), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  have hτ0 : 0 < S.τ n x := S.τ_pos hB n (le_trans (by positivity) hx1)
  have hτle := S.τ_le (n := n) hB hX hx1
  have ht := S.t_pos n
  -- the constant error is at most `(ε/2) t`
  have hKct : Kc ≤ ε / 2 * S.t n := by
    have htg := S.t_gt n
    have : (N : ℝ) ≤ n := by exact_mod_cast hnN
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  have hδτ : δ * S.τ n x ≤ ε / 4 * S.t n := by
    calc δ * S.τ n x ≤ δ * (Xp * S.t n) := by rw [hXp]; exact mul_le_mul_of_nonneg_left hτle hδ0.le
      _ = ε / 4 * S.t n := by rw [hδ]; field_simp
  rcases lt_or_ge θ (2 * h) with hsmall | hbig
  · -- small `θ`: the left side is `≥ 0` and `K(θ) ≤ Cθ ≤ 2Ch ≤ δ`
    have hK : Kfun C θ * S.τ n x ≤ δ * S.τ n x := by
      apply mul_le_mul_of_nonneg_right _ hτ0.le
      calc Kfun C θ ≤ C * θ := Kfun_le (by linarith) hθ0
        _ ≤ C * (2 * h) := mul_le_mul_of_nonneg_left hsmall.le (by linarith)
        _ ≤ δ := by linarith
    have : 0 ≤ θ * μ + KL := add_nonneg (mul_nonneg hθ0 hμ0) hKL0
    nlinarith
  · -- the grid point `θ_i = (⌊θ/h⌋ - 1) h ∈ (θ - 2h, θ - h]`
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌊θ / h⌋₊ := ⟨_, rfl⟩
    have hq2 : 2 ≤ q := by
      rw [hq]; apply Nat.le_floor; rw [le_div_iff₀ hh0]; push_cast; linarith
    have hqle : (q : ℝ) ≤ θ / h := by rw [hq]; exact Nat.floor_le (by positivity)
    have hqgt : θ / h < q + 1 := by rw [hq]; exact Nat.lt_floor_add_one _
    have hqJ : q ≤ J := by
      have hJh : (J : ℝ) * h = R₀ := by rw [hh]; field_simp
      have : θ / h ≤ J := by rw [div_le_iff₀ hh0, hJh]; exact hθR
      exact_mod_cast le_trans hqle this
    set i : Fin J := ⟨q - 2, by omega⟩ with hi
    set θi := (((i : ℕ) : ℝ) + 1) * h with hθi
    have hθi_eq : θi = ((q : ℝ) - 1) * h := by
      simp only [hθi, hi]; rw [Nat.cast_sub hq2]; push_cast; ring
    have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
    have hθi0 : 0 < θi := by rw [hθi_eq]; exact mul_pos (by linarith) hh0
    -- (sec2-best-level) at `θ_i`, at every level of `e`
    have hbest : ∀ (T : Finset (S.G n)) (ℓ : ℝ), T.Nonempty → (∀ x ∈ T, Real.exp ℓ ≤ e.β * g x) →
        (Kfun C θi - δ) * S.τ n x ≤ θi * (e.a - ℓ) + (Real.log (e.β / beta T) - ℓ) := by
      intro T ℓ hT hℓ
      have hz := hgn i (S.pair n e T ℓ) ⟨e, he, T, ℓ, ⟨hT, hℓ⟩, rfl⟩
      change C * θi / (1 + θi) - δ ≤ θi * ((e.a - ℓ) / S.τ n x) +
        (Real.log (e.β / beta T) - ℓ) / S.τ n x at hz
      have e1 : θi * ((e.a - ℓ) / S.τ n x) + (Real.log (e.β / beta T) - ℓ) / S.τ n x =
          (θi * (e.a - ℓ) + (Real.log (e.β / beta T) - ℓ)) / S.τ n x := by field_simp
      rw [e1, le_div_iff₀ hτ0] at hz
      unfold Kfun; exact hz
    have hsa := shift_avg_state (g := g) (r := r) (β := e.β) (a := e.a) (θ := θi)
      (κθ := (Kfun C θi - δ) * S.τ n x) hβ hg0 hcap hr0 hr1 hrg hθi0.le hbest
    rw [← hμ, ← hKL] at hsa
    clear_value θi μ KL x g C
    have hqle' : (q : ℝ) * h ≤ θ := by rw [le_div_iff₀ hh0] at hqle; exact hqle
    have hqgt' : θ < ((q : ℝ) + 1) * h := by rw [div_lt_iff₀ hh0] at hqgt; exact hqgt
    have hθi_le : θi + h ≤ θ := by
      rw [hθi_eq]; linarith only [hqle']
    have hθi_ge : θ - 2 * h ≤ θi := by
      rw [hθi_eq]; linarith only [hqgt']
    have hθiR : θi ≤ R₀ := by linarith only [hθi_le, hθR, hh0]
    have hlog := log_two_add_le hμ0 hh0
    have hlip := Kfun_lip (C := C) (θ := θ) (by linarith only [hC1]) hθi0.le (by linarith only [hθi_le, hh0])
    have hgap : θi * μ + h * μ ≤ θ * μ := by nlinarith only [hθi_le, hμ0]
    have hKθ : Kfun C θ * S.τ n x ≤ (Kfun C θi - δ) * S.τ n x + 2 * δ * S.τ n x := by
      have h1 : Kfun C θ ≤ Kfun C θi + C * (θ - θi) := by linarith only [hlip]
      have h2 : C * (θ - θi) ≤ δ := by
        have : C * (θ - θi) ≤ C * (2 * h) :=
          mul_le_mul_of_nonneg_left (by linarith only [hθi_ge]) (by linarith only [hC1])
        linarith only [this, hCh]
      have h3 : Kfun C θ ≤ Kfun C θi - δ + 2 * δ := by linarith only [h1, h2]
      have := mul_le_mul_of_nonneg_right h3 hτ0.le
      linarith only [this]
    have hKc' : θi + 2 + Real.log (2 + μ) ≤ Kc + h * μ := by rw [hKc]; linarith only [hlog, hθiR]
    show Kfun C θ * S.τ n x - ε * S.t n ≤ θ * μ + KL
    linarith only [hsa, hKc', hgap, hKθ, hδτ, hKct]

end CxSeq

end LeanProofs.IncrRP
