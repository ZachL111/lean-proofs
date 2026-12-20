import LeanProofs.Common.IncrRPLocalContractionSigma
import LeanProofs.Common.IncrRPLocalContractionShift
import LeanProofs.Common.IncrRPLocalContractionExt2
import LeanProofs.Common.LCStep4


/-!
# The local contraction claim: Step 4 along the counterexample sequence, and the contradiction

* `step4_at`: at index `n`, for a reachable state `e` with a level `(T, ℓ)`, if (sec2-shift-avg) holds at index
  `n` for the one-step extensions (bounds `(k₀+1, X₁, κ₁)`), then the finite form of Step 4 holds
  (`step4_core`): `A_p (NΔ)^{ν_*} W ≤ (1+λ)(1 + σ log 2/(mw) + ε + NΔ ε w^p) + NΔ(λD' + E')` with `(D', E')` the
  normalised pair of the level. Histories with `X_i > M₀ m` (unbounded budgets) are handled as in the text:
  the right side `K(θ)τ - εt` is `≤ 0` there because `σ_n ≥ σ₀ > 0` (`lim σ > 0`).
* `forall_s`: for `(D, E) ∈ ℛ`, `λ, s > 0`: `A_p s^{ν_*} W ≤ 1 + λ + s(λD + E)` (the limit `n → ∞`, then
  `ε ↓ 0`, line 646).
* `rbound`: (sec2-dual-ineq) and (sec2-R-bound) on `ℛ × (0,1)`.
* `false_of_cxSeq`, `localContractionClaim`.
-/

open scoped BigOperators
open Filter Topology

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.LC LeanProofs.FinAnalysis.WSift

namespace CxSeq

variable {B : ℝ} (S : CxSeq B)

/-- The base of the right side of the per-history inequality is the `w` of the extension's budget ratio. -/
theorem base_eq {n : ℕ} {X ε ww : ℝ} :
    S.b n + S.σ n * (X + 1) / S.m n + S.σ n * ε * ww / 2 =
      S.w n ((X + 1 + ε * S.m n * ww / 2) / S.m n) := by
  unfold CxSeq.w
  have := S.m_pos n
  field_simp
  ring

/-- Unbounded histories: the right side of (sec2-path-step) is `≤ 0` there (line 621). -/
theorem phi_nonpos (hB : 0 < B) {n : ℕ} {C θ X ε w σ₀ M₀ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hw : 0 < w)
    (hε : 0 < ε) (hσ₀ : 0 < σ₀) (hσn : σ₀ ≤ S.σ n) (hM₀ : 0 < M₀)
    (hCM : C * (σ₀ * M₀) ^ (-(1 / B)) ≤ ε) (hX : M₀ * S.m n < X) :
    Kfun C θ * S.t n * (S.b n + S.σ n * (X + 1) / S.m n + S.σ n * ε * w / 2) ^ (-(1 / B)) -
      ε * S.t n ≤ 0 := by
  have hm := S.m_pos n
  have ht := S.t_pos n
  have hb := S.b_pos n
  have hσ := S.σ_pos hB n
  have hbase : σ₀ * M₀ ≤ S.b n + S.σ n * (X + 1) / S.m n + S.σ n * ε * w / 2 := by
    have h1 : M₀ < X / S.m n := by rw [lt_div_iff₀ hm]; linarith
    have h2 : σ₀ * M₀ ≤ S.σ n * (X / S.m n) := mul_le_mul hσn h1.le hM₀.le hσ.le
    have h3 : S.σ n * (X / S.m n) ≤ S.σ n * (X + 1) / S.m n := by
      rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ hσ.le
      exact div_le_div_of_nonneg_right (by linarith) hm.le
    have : 0 ≤ S.σ n * ε * w / 2 := by positivity
    linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hσ₀ hM₀) hbase (by
    have : 0 < 1 / B := by positivity
    linarith : -(1 / B) ≤ 0)
  have hK : Kfun C θ ≤ C := by
    unfold Kfun
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK0 := Kfun_nonneg hC hθ
  have hpos : 0 ≤ (S.b n + S.σ n * (X + 1) / S.m n + S.σ n * ε * w / 2) ^ (-(1 / B)) :=
    Real.rpow_nonneg (le_trans (mul_pos hσ₀ hM₀).le hbase) _
  calc Kfun C θ * S.t n * (S.b n + S.σ n * (X + 1) / S.m n + S.σ n * ε * w / 2) ^ (-(1 / B)) - ε * S.t n
      ≤ C * S.t n * (σ₀ * M₀) ^ (-(1 / B)) - ε * S.t n := by
        have := mul_le_mul (mul_le_mul_of_nonneg_right hK ht.le) hpow hpos
          (mul_nonneg (by linarith) ht.le)
        linarith
    _ ≤ 0 := by nlinarith

omit S in
@[simp] theorem lcTilt_N {G : Type*} [AddCommGroup G] [Fintype G] (e : LCState G) (T : Finset G)
    (σ' U : ℝ) (N : ℕ) : (lcTilt e T σ' U N).N = N := rfl

omit S in
@[simp] theorem lcTilt_swap_N {G : Type*} [AddCommGroup G] [Fintype G] (e : LCState G) (T : Finset G)
    (σ' U : ℝ) (N : ℕ) : (lcTilt e T σ' U N).swap.N = N := rfl

theorem Reach.m_le {n k : ℕ} {X κ : ℝ} (hX : 1 ≤ X) {e : LCState (S.G n)} (he : S.Reach n k X κ e) :
    e.m ≤ X * S.m n := by
  obtain ⟨j, -, ⟨σ, h0, hch, hlast⟩, -, -⟩ := he
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have : e = S.s n := by rw [← hlast, ← h0]; rfl
    subst this
    have := S.m_pos n
    show S.m n ≤ X * S.m n
    nlinarith
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := (hch (Fin.last j')).2
    rwa [show (Fin.last j').succ = Fin.last (j' + 1) from rfl, hlast] at this

/-- Step 4 at index `n` for one reachable state and level. -/
theorem step4_at (hB : 0 < B) (hB1 : B < 1) {n k₀ : ℕ} {X₀ κ₀ X₁ κ₁ R₀ ε σ₀ M₀ lam : ℝ}
    (hX₀ : 1 ≤ X₀) (hlam : 0 < lam) (hR : lam ≤ R₀) (hR' : 1 / lam ≤ R₀) (hε : 0 < ε)
    (hσ₀ : 0 < σ₀) (hσn : σ₀ ≤ S.σ n) (hM₀ : 0 < M₀) (hCM : S.Cval * (σ₀ * M₀) ^ (-(1 / B)) ≤ ε)
    (hnk : k₀ ≤ n) (hm : 2 * X₀ / ε ≤ S.m n)
    (hX₁ : M₀ + 2 + ε * X₀ ≤ X₁) (hX₁' : 2 * X₀ / ε ≤ X₁) (hX₀₁ : X₀ ≤ X₁) (hκ₀₁ : κ₀ ≤ κ₁)
    {e : LCState (S.G n)} (he : S.Reach n k₀ X₀ κ₀ e) {T : Finset (S.G n)} {ℓ : ℝ} (hlev : IsLevel e T ℓ)
    (hκ₁ : κ₀ * S.t n + ((e.a - ℓ) + (Real.log (e.β / beta T) - ℓ)) ≤ κ₁ * S.t n)
    (hshift : ∀ e', S.Reach n (k₀ + 1) X₁ κ₁ e' → ∀ r : S.G n → ℝ, (∀ y, 0 ≤ r y) → 𝔼 y, r y = 1 →
      (∀ y, 0 < r y → 0 < conv e'.f e'.q y) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ R₀ →
      Kfun S.Cval θ * S.τ n (e'.m / S.m n) - ε * S.t n ≤
        θ * 𝔼 y, r y * (e'.a - Real.log (e'.β * conv e'.f e'.q y)) +
          𝔼 y, r y * Real.log (r y / conv e'.f e'.q y))
    {N : ℕ} (hN : 1 ≤ N) :
    (1 / B + 1) * (1 / B) ^ (-(1 / B / (1 / B + 1))) *
        ((N : ℝ) * (S.σ n * S.t n / (S.m n * S.w n (e.m / S.m n) ^ (1 / B + 1)))) ^ (1 / (1 / B + 1)) *
        (Aint S.Cval (1 / (1 / B)) lam ^ (1 / B / (1 / B + 1)) +
          lam * Aint S.Cval (1 / (1 / B)) (1 / lam) ^ (1 / B / (1 / B + 1))) ≤
      (1 + lam) * (1 + S.σ n * Real.log 2 / (S.m n * S.w n (e.m / S.m n)) + ε +
          N * (S.σ n * S.t n / (S.m n * S.w n (e.m / S.m n) ^ (1 / B + 1))) *
            (ε * S.w n (e.m / S.m n) ^ (1 / B))) +
        N * (S.σ n * S.t n / (S.m n * S.w n (e.m / S.m n) ^ (1 / B + 1))) * S.w n (e.m / S.m n) ^ (1 / B) *
          (lam * (e.a - ℓ) + (Real.log (e.β / beta T) - ℓ)) / S.t n := by
  classical
  have he0 := he
  obtain ⟨j, hjk, hreach, hmX, hcap⟩ := he
  obtain ⟨hev, hej, hem⟩ := hreach.valid (S.U_ge_one n) (S.valid n)
  have hU1 := S.U_ge_one n
  have hmpos := S.m_pos n
  have ht := S.t_pos n
  have hjU : (e.j : ℝ) ≤ S.U n := by
    have h1 := S.j_add n
    have h2 : (e.j : ℝ) ≤ (S.s n).j + j := by exact_mod_cast hej
    have h3 : (j : ℝ) ≤ n := by exact_mod_cast le_trans hjk hnk
    push_cast at h1; linarith
  have hd : 1 ≤ e.Γ.card := Finset.card_pos.2 hev.1.1
  have hω0 := omega_pos' hd hU1
  obtain ⟨σ', hσ1, hσ2, hσreg⟩ := exists_isRegular_dilate (Γ := e.Γ) hev.1.2.1 hω0
  have hgood := lcTilt_good (N := N) hev hU1 hjU hlev hσ1 hσ2
  set x := e.m / S.m n with hx
  have hx1 : 1 / X₀ ≤ x := by
    rw [hx, le_div_iff₀ hmpos, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  have hxX : x ≤ X₀ := by rw [hx, div_le_iff₀ hmpos]; exact Reach.m_le S hX₀ he0
  set w := S.w n x with hw
  have hw0 : 0 < w := S.w_pos hB n (le_trans (by positivity) hx1)
  have hwlo : 1 / X₀ ≤ w := le_trans (le_min (by rw [div_le_one (by linarith)]; exact hX₀) hx1)
    (S.w_ge hB n (le_trans (by positivity) hx1))
  have hwhi : w ≤ X₀ := le_trans (S.w_le hB n (le_trans (by positivity) hx1)) (max_le hX₀ hxX)
  have hmε : 2 / (ε * w) ≤ S.m n := by
    refine le_trans ?_ hm
    rw [div_le_div_iff₀ (by positivity) hε, show 2 * X₀ * (ε * w) = 2 * ε * (X₀ * w) by ring]
    have : 1 ≤ X₀ * w := by rw [div_le_iff₀ (by linarith)] at hwlo; linarith
    nlinarith
  have hp : 1 ≤ 1 / B := by rw [le_div_iff₀ hB]; linarith
  have hC : 0 < S.Cval := lt_of_lt_of_le one_pos (S.one_le_Cval hB hB1.le)
  -- the extension bounds
  have hm1' : 1 ≤ S.m n := S.m_ge_one n
  have hMbound : ∀ X : ℝ, 0 ≤ X → X ≤ M₀ * S.m n →
      X + 1 + ε * S.m n * w / 2 ≤ X₁ * S.m n ∧ S.m n ≤ X₁ * (X + 1 + ε * S.m n * w / 2) ∧
      1 ≤ X + 1 + ε * S.m n * w / 2 := by
    intro X hX0 hXM
    have hεm : 0 ≤ ε * S.m n := by positivity
    have hεw0 : 0 ≤ ε * S.m n * w / 2 := by positivity
    have hεw : ε * S.m n * w / 2 ≤ ε * X₀ * S.m n := by
      have h1 := mul_le_mul_of_nonneg_left hwhi hεm
      have h2 : 0 ≤ ε * S.m n * X₀ := by positivity
      linarith only [h1, h2]
    refine ⟨?_, ?_, by linarith only [hX0, hεw0]⟩
    · have h1 : X + 1 + ε * S.m n * w / 2 ≤ (M₀ + 2 + ε * X₀) * S.m n := by
        linarith only [hXM, hm1', hεw]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hX₁ hmpos.le)
    · have h1 : ε * S.m n * (1 / X₀) / 2 ≤ ε * S.m n * w / 2 := by
        have := mul_le_mul_of_nonneg_left hwlo hεm
        linarith only [this]
      have h2 : S.m n = 2 * X₀ / ε * (ε * S.m n * (1 / X₀) / 2) := by field_simp
      have h3 : 2 * X₀ / ε * (ε * S.m n * (1 / X₀) / 2) ≤ X₁ * (ε * S.m n * (1 / X₀) / 2) :=
        mul_le_mul_of_nonneg_right hX₁' (div_nonneg (mul_nonneg (mul_nonneg hε.le hmpos.le)
          (div_nonneg zero_le_one (by linarith))) (by norm_num))
      have h4 : X₁ * (ε * S.m n * (1 / X₀) / 2) ≤ X₁ * (X + 1 + ε * S.m n * w / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1, hX0]) (le_trans (div_nonneg (by linarith) hε.le) hX₁')
      linarith only [h2, h3, h4]
  have hcap1 : S.a n - κ₁ * S.t n ≤ e.a := by
    have := mul_le_mul_of_nonneg_right hκ₀₁ ht.le
    linarith only [this, hcap]
  refine Tilt.step4_core hgood hp hC (S.b_pos n) (S.σ_pos hB n) (S.σ_le_one n) hmpos hw0 hε ht hlam hR hR'
    hmε hN (div_pos (Real.exp_pos _) hev.2.2.2.2.2.1) (inv_pos.2 (beta_pos hlev.1)) (by linarith) rfl ?_ ?_
    (lcTilt_hZf hev hU1 hjU hlev hσ1 hσ2) (lcTilt_hZh hev hU1 hjU hlev hσ1 hσ2)
  · -- the `f`-chain
    intro i hi T' hW θ hθ0 hθR
    simp only [lcTilt_N] at hi hW ⊢
    obtain ⟨hstepf, hgf, heqf, hnn1, hnn2⟩ := ext_f hev hU1 hjU hlev hσ1 hσ2 hσreg hi hW
    rw [heqf θ]
    have hX0 : 0 ≤ (lcTilt e T σ' (S.U n) N).X i T' := Tilt.X_nonneg hgood
    by_cases hXM : (lcTilt e T σ' (S.U n) N).X i T' ≤ M₀ * S.m n
    · obtain ⟨hb1, hb2, hb3⟩ := hMbound _ hX0 hXM
      have hst := hstepf _ (by have := mul_pos (mul_pos hε hmpos) hw0; linarith only [this]) hb3
      have hR1 : S.Reach n (k₀ + 1) X₁ κ₁ _ := ⟨j + 1, by omega,
        (hreach.mono (mul_le_mul_of_nonneg_right hX₀₁ hmpos.le)).snoc hst hb1, hb2, hcap1⟩
      have hsh := hshift _ hR1 _ (Tilt.r_nonneg hgood i T') (Tilt.expect_r hgood hi hW) hgf θ hθ0 hθR
      refine le_trans (le_of_eq ?_) hsh
      congr 1
      rw [S.base_eq, mul_assoc, Real.rpow_neg (S.w_pos hB n (by positivity)).le]
      unfold τ
      ring
    · rw [not_le] at hXM
      have := S.phi_nonpos hB (C := S.Cval) (θ := θ) (w := w) hC.le hθ0 hw0 hε hσ₀ hσn hM₀ hCM hXM
      exact le_trans this (add_nonneg (mul_nonneg hθ0 hnn1) hnn2)
  · -- the `h`-chain
    intro i hi T' hW θ hθ0 hθR
    simp only [lcTilt_N, lcTilt_swap_N] at hi hW ⊢
    obtain ⟨hsteph, hgh, heqh, hnn1, hnn2⟩ := ext_h hev hU1 hjU hlev hσ1 hσ2 hi hW
    rw [heqh θ]
    have hgood' := hgood.swap
    have hX0 : 0 ≤ (lcTilt e T σ' (S.U n) N).swap.X i T' := Tilt.X_nonneg hgood'
    by_cases hXM : (lcTilt e T σ' (S.U n) N).swap.X i T' ≤ M₀ * S.m n
    · obtain ⟨hb1, hb2, hb3⟩ := hMbound _ hX0 hXM
      have hst := hsteph _ (by have := mul_pos (mul_pos hε hmpos) hw0; linarith only [this]) hb3
      have hcap2 : S.a n - κ₁ * S.t n ≤ e.a - (e.a - ℓ) - (Real.log (e.β / beta T) - ℓ) := by
        have : S.a n - κ₀ * S.t n ≤ e.a := hcap
        linarith
      have hR1 : S.Reach n (k₀ + 1) X₁ κ₁ _ := ⟨j + 1, by omega,
        (hreach.mono (mul_le_mul_of_nonneg_right hX₀₁ hmpos.le)).snoc hst hb1, hb2, hcap2⟩
      have hsh := hshift _ hR1 _ (Tilt.r_nonneg hgood' i T') (Tilt.expect_r hgood' hi hW) hgh θ hθ0 hθR
      refine le_trans (le_of_eq ?_) hsh
      congr 1
      rw [S.base_eq, mul_assoc, Real.rpow_neg (S.w_pos hB n (by positivity)).le]
      unfold τ
      ring
    · rw [not_le] at hXM
      have := S.phi_nonpos hB (C := S.Cval) (θ := θ) (w := w) hC.le hθ0 hw0 hε hσ₀ hσn hM₀ hCM hXM
      exact le_trans this (add_nonneg (mul_nonneg hθ0 hnn1) hnn2)

/-- Subadditivity of `x ↦ x^ν` for `0 ≤ ν ≤ 1`: `s^ν ≤ (s - Δ)^ν + Δ^ν`. -/
theorem rpow_sub_add {s Δ ν : ℝ} (hΔ : 0 ≤ Δ) (hsΔ : Δ ≤ s) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    s ^ ν ≤ (s - Δ) ^ ν + Δ ^ ν := by
  have := Real.rpow_add_le_add_rpow (by linarith : 0 ≤ s - Δ) hΔ hν0 hν1
  rwa [sub_add_cancel] at this

set_option maxHeartbeats 1600000 in
/-- The limit `n → ∞` then `ε ↓ 0` of Step 4 (line 646): for `(D, E) ∈ ℛ`, `λ, s > 0`,
`A_p s^{ν_*} W ≤ 1 + λ + s(λD + E)`. -/
theorem forall_s (hB : 0 < B) (hB1 : B < 1) {z : ℝ × ℝ} (hz : z ∈ S.Rset) {lam s : ℝ} (hlam : 0 < lam)
    (hs : 0 < s) :
    (1 / B + 1) * (1 / B) ^ (-(1 / B / (1 / B + 1))) * s ^ (1 / (1 / B + 1)) *
        (Aint S.Cval (1 / (1 / B)) lam ^ (1 / B / (1 / B + 1)) +
          lam * Aint S.Cval (1 / (1 / B)) (1 / lam) ^ (1 / B / (1 / B + 1))) ≤
      1 + lam + s * (lam * z.1 + z.2) := by
  have hz0 := S.Rset_props hB hB1.le hz
  obtain ⟨k₀, X₀, κ₀, hX₀, hκ₀, hzR⟩ := hz
  obtain ⟨σ₀, hσ₀, hσev⟩ := S.sigma_pos hB hB1.le
  set p := 1 / B with hpdef
  have hp0 : 0 < p := by positivity
  have hp1 : 1 ≤ p := by rw [hpdef, le_div_iff₀ hB]; linarith
  set ν := 1 / (p + 1) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν ≤ 1 := by rw [hν, div_le_one (by linarith)]; linarith
  set C := S.Cval with hCdef
  have hC1 : 1 ≤ C := S.one_le_Cval hB hB1.le
  set Ap := (p + 1) * p ^ (-(p / (p + 1))) with hAp
  have hAp0 : 0 < Ap := by positivity
  set W := Aint C (1 / p) lam ^ (p / (p + 1)) + lam * Aint C (1 / p) (1 / lam) ^ (p / (p + 1)) with hW
  have hA1 : 0 < Aint C (1 / p) lam := by
    have := Aint_strictMono (by linarith : 0 < C) (B := 1 / p) (by positivity) le_rfl hlam
    rwa [Aint_zero] at this
  have hA2 : 0 < Aint C (1 / p) (1 / lam) := by
    have := Aint_strictMono (by linarith : 0 < C) (B := 1 / p) (by positivity) le_rfl (by positivity : 0 < 1 / lam)
    rwa [Aint_zero] at this
  have hW0 : 0 < W := by positivity
  apply le_of_forall_pos_lt_add
  intro η hη
  have hC0 : 0 < C := by linarith
  set Λ := 1 + lam with hΛ
  have hΛ0 : 0 < Λ := by rw [hΛ]; linarith
  set X₀p := X₀ ^ p with hX₀p
  have hX₀p1 : 1 ≤ X₀p := Real.one_le_rpow hX₀ hp0.le
  have hX₀0 : 0 < X₀ := by linarith
  -- the constants
  set ε := η / (8 * Λ * (1 + s * X₀p)) with hεdef
  have hden : 0 < 8 * Λ * (1 + s * X₀p) := mul_pos (mul_pos (by norm_num) hΛ0) (by nlinarith)
  have hε : 0 < ε := div_pos hη hden
  set δ := min 1 (η / (8 * s * Λ)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos hη (mul_pos (mul_pos (by norm_num) hs) hΛ0))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδs : s * Λ * δ ≤ η / 8 := by
    have : δ ≤ η / (8 * s * Λ) := min_le_right _ _
    calc s * Λ * δ ≤ s * Λ * (η / (8 * s * Λ)) := mul_le_mul_of_nonneg_left this (mul_pos hs hΛ0).le
      _ = η / 8 := by field_simp
  set M₀ := (C / ε) ^ B / σ₀ + 1 with hM₀def
  have hCε : 0 < C / ε := div_pos hC0 hε
  have hM₀ : 0 < M₀ := by
    have : 0 ≤ (C / ε) ^ B / σ₀ := div_nonneg (Real.rpow_nonneg hCε.le _) hσ₀.le
    rw [hM₀def]; linarith
  have hCM : C * (σ₀ * M₀) ^ (-(1 / B)) ≤ ε := by
    have h1 : (C / ε) ^ B ≤ σ₀ * M₀ := by
      have : σ₀ * M₀ = (C / ε) ^ B + σ₀ := by rw [hM₀def]; field_simp
      rw [this]; linarith
    have hneg : -(1 / B) ≤ 0 := by have : 0 < 1 / B := by positivity
                                   linarith
    have h2 : (σ₀ * M₀) ^ (-(1 / B)) ≤ ((C / ε) ^ B) ^ (-(1 / B)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hCε B) h1 hneg
    rw [← Real.rpow_mul hCε.le, show B * -(1 / B) = -1 by field_simp, Real.rpow_neg_one, inv_div] at h2
    calc C * (σ₀ * M₀) ^ (-(1 / B)) ≤ C * (ε / C) := mul_le_mul_of_nonneg_left h2 hC0.le
      _ = ε := by field_simp
  set R₀ := lam + 1 / lam with hR₀
  have hR₀0 : 0 < R₀ := by rw [hR₀]; have : 0 < 1 / lam := by positivity
                           linarith
  set X₁ := X₀ + M₀ + 2 + ε * X₀ + 2 * X₀ / ε with hX₁
  have hX₁1 : 1 ≤ X₁ := by
    have h1 : 0 ≤ 2 * X₀ / ε := div_nonneg (by linarith) hε.le
    have h2 : 0 ≤ ε * X₀ := mul_nonneg hε.le hX₀0.le
    rw [hX₁]; linarith
  set κ₁ := κ₀ + (z.1 + z.2 + 2) * X₀p with hκ₁
  have hκ₁0 : 0 ≤ κ₁ := by
    have : 0 ≤ (z.1 + z.2 + 2) * X₀p := mul_nonneg (by linarith [hz0.1, hz0.2.1]) (by linarith)
    rw [hκ₁]; linarith
  -- the threshold for `Δ`
  have hηAW : 0 < η / (8 * Ap * W) := div_pos hη (mul_pos (mul_pos (by norm_num) hAp0) hW0)
  set Δs := min s ((η / (8 * Ap * W)) ^ (1 / ν)) with hΔs
  have hΔs0 : 0 < Δs := lt_min hs (Real.rpow_pos_of_pos hηAW _)
  have hΔsν : Ap * W * Δs ^ ν ≤ η / 8 := by
    have h1 : Δs ^ ν ≤ ((η / (8 * Ap * W)) ^ (1 / ν)) ^ ν :=
      Real.rpow_le_rpow hΔs0.le (min_le_right _ _) hν0.le
    rw [← Real.rpow_mul hηAW.le, show 1 / ν * ν = 1 by field_simp, Real.rpow_one] at h1
    calc Ap * W * Δs ^ ν ≤ Ap * W * (η / (8 * Ap * W)) :=
          mul_le_mul_of_nonneg_left h1 (mul_pos hAp0 hW0).le
      _ = η / 8 := by field_simp
  -- the events
  obtain ⟨Mt, hMt⟩ := exists_nat_gt (X₀ ^ (p + 1) / Δs)
  obtain ⟨Nm, hNm⟩ := exists_nat_gt (2 * X₀ / ε + 8 * Λ * X₀ * Real.log 2 / η)
  have hall := (hzR δ hδ).and (hσev.and ((S.shift_avg_uniform hB hB1.le (k := k₀ + 1) hX₁1 hκ₁0 hR₀0 hε).and
    ((S.m_div_t_large (Mt : ℝ)).and ((eventually_ge (max k₀ Nm)).and (S.pair_props (k := k₀) hB hB1.le hX₀ hκ₀)))))
  obtain ⟨n, ⟨z', hz'P, hz1, hz2⟩, hσn, hshift, hmt, hn, hpp⟩ := hall.exists
  obtain ⟨hz'1, hz'2, -⟩ := hpp z' hz'P
  obtain ⟨e, he, T, ℓ, hlev, rfl⟩ := hz'P
  have hnk : k₀ ≤ n := le_of_max_le_left hn
  have hmpos := S.m_pos n
  have ht := S.t_pos n
  have hmge : 2 * X₀ / ε + 8 * Λ * X₀ * Real.log 2 / η ≤ S.m n := by
    have : (Nm : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    linarith [S.m_ge n]
  have hm1 : 2 * X₀ / ε ≤ S.m n := by
    have : 0 ≤ 8 * Λ * X₀ * Real.log 2 / η := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
    linarith
  set x := e.m / S.m n with hx
  have hx1 : 1 / X₀ ≤ x := by
    obtain ⟨-, -, -, hmX, -⟩ := he
    rw [hx, le_div_iff₀ hmpos, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  have hxX : x ≤ X₀ := by rw [hx, div_le_iff₀ hmpos]; exact Reach.m_le S hX₀ he
  set w := S.w n x with hw
  have hx0 : 0 ≤ x := le_trans (by positivity) hx1
  have hw0 : 0 < w := S.w_pos hB n hx0
  have hwlo : 1 / X₀ ≤ w := le_trans (le_min (by rw [div_le_one (by linarith)]; exact hX₀) hx1)
    (S.w_ge hB n hx0)
  have hwhi : w ≤ X₀ := le_trans (S.w_le hB n hx0) (max_le hX₀ hxX)
  set τx := S.τ n x with hτx
  have hτx0 : 0 < τx := S.τ_pos hB n hx0
  have hτle : τx ≤ X₀p * S.t n := S.τ_le hB hX₀ hx1
  -- the deficits `d_i = z'_i τ`
  set d₁ := e.a - ℓ with hd₁
  set d₂ := Real.log (e.β / beta T) - ℓ with hd₂
  have hz'1e : (S.pair n e T ℓ).1 = d₁ / τx := rfl
  have hz'2e : (S.pair n e T ℓ).2 = d₂ / τx := rfl
  rw [abs_lt] at hz1 hz2
  have hdsum : d₁ + d₂ ≤ (z.1 + z.2 + 2) * X₀p * S.t n := by
    have h1 : d₁ + d₂ = ((S.pair n e T ℓ).1 + (S.pair n e T ℓ).2) * τx := by
      have := hτx0.ne'
      rw [hz'1e, hz'2e]; field_simp
    rw [h1]
    have h2 : (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2 ≤ z.1 + z.2 + 2 := by linarith
    have h3 : 0 ≤ (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2 := by linarith
    calc ((S.pair n e T ℓ).1 + (S.pair n e T ℓ).2) * τx ≤ (z.1 + z.2 + 2) * (X₀p * S.t n) :=
          mul_le_mul h2 hτle hτx0.le (by linarith)
      _ = _ := by ring
  have hκ₁c : κ₀ * S.t n + (d₁ + d₂) ≤ κ₁ * S.t n := by rw [hκ₁]; linarith only [hdsum]
  -- `Δ`
  set Δ := S.σ n * S.t n / (S.m n * w ^ (p + 1)) with hΔ
  have hΔ0 : 0 < Δ := div_pos (mul_pos (S.σ_pos hB n) ht) (mul_pos hmpos (Real.rpow_pos_of_pos hw0 _))
  have hΔle : Δ ≤ Δs := by
    have hwP : 0 < w ^ (p + 1) := Real.rpow_pos_of_pos hw0 _
    have hX0P : 0 < X₀ ^ (p + 1) := Real.rpow_pos_of_pos hX₀0 _
    have hwp' : (1 / X₀) ^ (p + 1) ≤ w ^ (p + 1) :=
      Real.rpow_le_rpow (div_pos one_pos hX₀0).le hwlo (by linarith)
    rw [Real.div_rpow zero_le_one hX₀0.le, Real.one_rpow] at hwp'
    have hinv : 1 / w ^ (p + 1) ≤ X₀ ^ (p + 1) := by
      have := one_div_le_one_div_of_le (div_pos one_pos hX0P) hwp'
      rwa [one_div_one_div] at this
    have htm : 0 ≤ S.t n / S.m n := div_nonneg ht.le hmpos.le
    have e : Δ = S.σ n * (S.t n / S.m n) * (1 / w ^ (p + 1)) := by
      rw [hΔ]; have := hmpos.ne'; have := hwP.ne'; field_simp
    have h1 : Δ ≤ 1 * (S.t n / S.m n) * X₀ ^ (p + 1) := by
      rw [e]
      exact mul_le_mul (mul_le_mul (S.σ_le_one n) le_rfl htm zero_le_one) hinv
        (div_nonneg zero_le_one hwP.le) (mul_nonneg zero_le_one htm)
    have hmt2 : X₀ ^ (p + 1) / Δs < S.m n / S.t n := lt_of_lt_of_le hMt hmt
    rw [div_lt_iff₀ hΔs0] at hmt2
    have h2 : S.t n / S.m n * X₀ ^ (p + 1) ≤ Δs := by
      calc S.t n / S.m n * X₀ ^ (p + 1) ≤ S.t n / S.m n * (S.m n / S.t n * Δs) :=
            mul_le_mul_of_nonneg_left hmt2.le htm
        _ = Δs := by have := hmpos.ne'; have := ht.ne'; field_simp
    linarith only [h1, h2]
  have hΔs : Δ ≤ s := le_trans hΔle (min_le_left _ _)
  -- `N = ⌊s/Δ⌋`
  set N := ⌊s / Δ⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hΔ0]; linarith)
  have hNΔle : (N : ℝ) * Δ ≤ s := by
    have := Nat.floor_le (div_pos hs hΔ0).le
    rw [← hN] at this
    calc (N : ℝ) * Δ ≤ s / Δ * Δ := mul_le_mul_of_nonneg_right this hΔ0.le
      _ = s := by field_simp
  have hNΔge : s - Δ ≤ (N : ℝ) * Δ := by
    have := Nat.lt_floor_add_one (s / Δ)
    rw [← hN] at this
    have : s / Δ * Δ < ((N : ℝ) + 1) * Δ := mul_lt_mul_of_pos_right this hΔ0
    rw [div_mul_cancel₀ _ hΔ0.ne'] at this
    linarith
  -- Step 4 at `n`
  have hX₁a : M₀ + 2 + ε * X₀ ≤ X₁ := by
    have := div_nonneg (by linarith : (0:ℝ) ≤ 2 * X₀) hε.le
    rw [hX₁]; linarith
  have hX₁b : 2 * X₀ / ε ≤ X₁ := by
    have := mul_nonneg hε.le hX₀0.le
    rw [hX₁]; linarith
  have hX₁c : X₀ ≤ X₁ := by
    have := mul_nonneg hε.le hX₀0.le
    have := div_nonneg (by linarith : (0:ℝ) ≤ 2 * X₀) hε.le
    rw [hX₁]; linarith
  have hκ₀₁ : κ₀ ≤ κ₁ := by
    have : 0 ≤ (z.1 + z.2 + 2) * X₀p := mul_nonneg (by linarith [hz0.1, hz0.2.1]) (by linarith)
    rw [hκ₁]; linarith
  have hlamR : lam ≤ R₀ := by
    rw [hR₀]; have : 0 < 1 / lam := by positivity
    linarith
  have hlamR' : 1 / lam ≤ R₀ := by rw [hR₀]; linarith
  have h4 := S.step4_at hB hB1 (n := n) (k₀ := k₀) (X₀ := X₀) (κ₀ := κ₀) (X₁ := X₁) (κ₁ := κ₁) (R₀ := R₀)
    (ε := ε) (σ₀ := σ₀) (M₀ := M₀) (lam := lam) hX₀ hlam hlamR hlamR' hε hσ₀ hσn hM₀ hCM hnk hm1
    hX₁a hX₁b hX₁c hκ₀₁ he hlev hκ₁c hshift hN1
  -- simplify `h4`
  have hwp : w ^ p ≤ X₀p := Real.rpow_le_rpow hw0.le hwhi hp0.le
  have hwp0 : 0 < w ^ p := Real.rpow_pos_of_pos hw0 p
  have hlast : (N : ℝ) * Δ * w ^ p * (lam * d₁ + d₂) / S.t n =
      (N : ℝ) * Δ * (lam * (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2) := by
    rw [hz'1e, hz'2e, hτx]; unfold τ; rw [← hw, ← hpdef]
    have := ht.ne'; have := hwp0.ne'
    field_simp
  rw [show (1:ℝ) / (1 / B) = 1 / p by rw [hpdef]] at h4
  change Ap * ((N : ℝ) * Δ) ^ ν * W ≤ Λ * (1 + S.σ n * Real.log 2 / (S.m n * w) + ε +
      N * Δ * (ε * w ^ p)) + N * Δ * w ^ p * (lam * d₁ + d₂) / S.t n at h4
  rw [hlast] at h4
  -- error bounds
  have hξ : Λ * (S.σ n * Real.log 2 / (S.m n * w)) ≤ η / 8 := by
    have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hXw : 1 ≤ X₀ * w := by rw [div_le_iff₀ hX₀0] at hwlo; linarith
    have h1 : S.σ n * Real.log 2 / (S.m n * w) ≤ X₀ * Real.log 2 / S.m n := by
      rw [div_le_div_iff₀ (mul_pos hmpos hw0) hmpos]
      have hA : S.σ n * Real.log 2 * S.m n ≤ Real.log 2 * S.m n * 1 := by
        have := mul_le_mul_of_nonneg_right (S.σ_le_one n) (mul_nonneg hl2.le hmpos.le)
        linarith only [this]
      have hB' : Real.log 2 * S.m n * 1 ≤ Real.log 2 * S.m n * (X₀ * w) :=
        mul_le_mul_of_nonneg_left hXw (mul_nonneg hl2.le hmpos.le)
      have e : Real.log 2 * S.m n * (X₀ * w) = X₀ * Real.log 2 * (S.m n * w) := by ring
      linarith only [hA, hB', e]
    have h2 : 8 * Λ * X₀ * Real.log 2 / η ≤ S.m n := by
      have : 0 ≤ 2 * X₀ / ε := div_nonneg (by linarith) hε.le
      linarith only [this, hmge]
    have h3 : Λ * (X₀ * Real.log 2 / S.m n) ≤ η / 8 := by
      rw [div_le_iff₀ hη] at h2
      have e : Λ * (X₀ * Real.log 2 / S.m n) = (8 * Λ * X₀ * Real.log 2) / (8 * S.m n) := by
        have := hmpos.ne'; field_simp
      rw [e, div_le_iff₀ (by linarith)]
      linarith only [h2]
    calc Λ * (S.σ n * Real.log 2 / (S.m n * w)) ≤ Λ * (X₀ * Real.log 2 / S.m n) :=
          mul_le_mul_of_nonneg_left h1 hΛ0.le
      _ ≤ η / 8 := h3
  have hεterm : Λ * (ε + N * Δ * (ε * w ^ p)) ≤ η / 8 := by
    have h1 : (N : ℝ) * Δ * (ε * w ^ p) ≤ s * (ε * X₀p) :=
      mul_le_mul hNΔle (mul_le_mul_of_nonneg_left hwp hε.le) (mul_nonneg hε.le hwp0.le) hs.le
    calc Λ * (ε + N * Δ * (ε * w ^ p)) ≤ Λ * (ε + s * (ε * X₀p)) := by
          apply mul_le_mul_of_nonneg_left _ hΛ0.le; linarith
      _ = Λ * ε * (1 + s * X₀p) := by ring
      _ = η / 8 := by have := hden.ne'; have := hΛ0.ne'; rw [hεdef]; field_simp
  have hpair : (N : ℝ) * Δ * (lam * (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2) ≤
      s * (lam * z.1 + z.2) + s * Λ * δ := by
    have h1 : lam * (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2 ≤ lam * z.1 + z.2 + Λ * δ := by
      have := mul_le_mul_of_nonneg_left (le_of_lt (by linarith : (S.pair n e T ℓ).1 < z.1 + δ)) hlam.le
      rw [hΛ]; linarith
    have h0 : 0 ≤ lam * (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2 := add_nonneg (mul_nonneg hlam.le hz'1) hz'2
    calc (N : ℝ) * Δ * (lam * (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2)
        ≤ s * (lam * (S.pair n e T ℓ).1 + (S.pair n e T ℓ).2) := mul_le_mul_of_nonneg_right hNΔle h0
      _ ≤ s * (lam * z.1 + z.2 + Λ * δ) := mul_le_mul_of_nonneg_left h1 hs.le
      _ = s * (lam * z.1 + z.2) + s * Λ * δ := by ring
  -- `(NΔ)^ν ≥ s^ν - Δ^ν`
  have hsub := rpow_sub_add hΔ0.le hΔs hν0.le hν1
  have hmono : (s - Δ) ^ ν ≤ ((N : ℝ) * Δ) ^ ν := Real.rpow_le_rpow (by linarith) hNΔge hν0.le
  have hΔν : Δ ^ ν ≤ Δs ^ ν := Real.rpow_le_rpow hΔ0.le hΔle hν0.le
  have hlow : Ap * s ^ ν * W ≤ Ap * ((N : ℝ) * Δ) ^ ν * W + Ap * W * Δs ^ ν := by
    have : s ^ ν ≤ ((N : ℝ) * Δ) ^ ν + Δs ^ ν := by linarith
    have := mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hAp0 hW0))
    linarith
  show Ap * s ^ ν * W < 1 + lam + s * (lam * z.1 + z.2) + η
  have hexpand : Λ * (1 + S.σ n * Real.log 2 / (S.m n * w) + ε + N * Δ * (ε * w ^ p)) =
      Λ + Λ * (S.σ n * Real.log 2 / (S.m n * w)) + Λ * (ε + N * Δ * (ε * w ^ p)) := by ring
  rw [hexpand] at h4
  linarith only [hlow, h4, hξ, hεterm, hpair, hδs, hΔsν, hΛ, hη]

/-- (sec2-dual-ineq) and (sec2-R-bound) on `ℛ × (0,1)` (lines 650-660). -/
theorem rbound (hB : 0 < B) (hB1 : B < 1) {z : ℝ × ℝ} (hz : z ∈ S.Rset) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    S.Cval * Rfun (1 / B) r ≤ z.1 / (1 - r) + z.2 / r := by
  set p := 1 / B with hpdef
  have hp0 : 0 < p := by positivity
  set C := S.Cval with hCdef
  have hC : 0 < C := lt_of_lt_of_le one_pos (S.one_le_Cval hB hB1.le)
  have h1r : 0 < 1 - r := by linarith
  set lam := r / (1 - r) with hlam
  have hlam0 : 0 < lam := div_pos hr0 h1r
  have hI₁ : 0 < Iint (1 / p) r := Iint_pos (by positivity) hr0.le hr1
  have hI₂ : 0 < Iint (1 / p) (1 - r) := Iint_pos (by positivity) h1r.le (by linarith)
  -- `A(λ)` and `A(1/λ)` (line 656)
  have hrl : lam / (1 + lam) = r := by rw [hlam]; field_simp; ring
  have hr0' := hr0.ne'
  have h1r' := h1r.ne'
  have hrl' : 1 / lam / (1 + 1 / lam) = 1 - r := by rw [hlam]; field_simp; ring
  have hK1 : Kfun C lam = C * r := by unfold Kfun; rw [mul_div_assoc, hrl]
  have hK2 : Kfun C (1 / lam) = C * (1 - r) := by unfold Kfun; rw [mul_div_assoc, hrl']
  have hA1 : Aint C (1 / p) lam = r / (1 - r) * (C * r) ^ (1 / p) * Iint (1 / p) r := by
    rw [Aint_eq hC.le (by positivity) hlam0, hK1, hrl]
  have hA2 : Aint C (1 / p) (1 / lam) = (r / (1 - r))⁻¹ * (C * (1 - r)) ^ (1 / p) * Iint (1 / p) (1 - r) := by
    rw [Aint_eq hC.le (by positivity) (by positivity), hK2, hrl', one_div]
  set W := Aint C (1 / p) lam ^ (p / (p + 1)) + lam * Aint C (1 / p) (1 / lam) ^ (p / (p + 1)) with hW
  have hW0 : 0 < W := by
    have h1 : 0 < Aint C (1 / p) lam := by
      rw [hA1]; exact mul_pos (mul_pos hlam0 (Real.rpow_pos_of_pos (mul_pos hC hr0) _)) hI₁
    have h2 : 0 < Aint C (1 / p) (1 / lam) := by
      rw [hA2]; exact mul_pos (mul_pos (inv_pos.2 hlam0) (Real.rpow_pos_of_pos (mul_pos hC h1r) _)) hI₂
    exact add_pos (Real.rpow_pos_of_pos h1 _) (mul_pos hlam0 (Real.rpow_pos_of_pos h2 _))
  have hfs := fun s (hs : 0 < s) => S.forall_s hB hB1 hz hlam0 hs
  have hdual := dual_of_forall_s hp0 hlam0.le hW0 (fun s hs => by
    have := hfs s hs
    rw [show (1:ℝ) / (1 / B) = 1 / p by rw [hpdef]] at this
    exact this)
  have hdual' : ((r / (1 - r) * (C * r) ^ (1 / p) * Iint (1 / p) r) ^ (p / (p + 1)) +
      r / (1 - r) * ((r / (1 - r))⁻¹ * (C * (1 - r)) ^ (1 / p) * Iint (1 / p) (1 - r)) ^ (p / (p + 1))) ^
        (p + 1) / (1 + r / (1 - r)) ^ p ≤ r / (1 - r) * z.1 + z.2 := by
    rw [← hA1, ← hA2]; exact hdual
  have := rbound_of_dual hp0 hC hr0 hr1 hI₁ hI₂ hdual'
  unfold Rfun
  exact this

include S in
/-- The contradiction (lines 662-674): no counterexample sequence exists. -/
theorem false_of_cxSeq (hB : 0 < B) (hB1 : B < 1) : False := by
  have hp0 : 0 < 1 / B := by positivity
  obtain ⟨r₀, hr₀, hr₀', hr₀R⟩ := exists_r0 hp0
  exact step5_close (Rset := S.Rset) (C := S.Cval) (Rf := Rfun (1 / B))
    (lt_of_lt_of_le one_pos (S.one_le_Cval hB hB1.le))
    (fun z hz => ⟨(S.Rset_props hB hB1.le hz).1, (S.Rset_props hB hB1.le hz).2.1⟩)
    (fun ε hε => S.Cval_approx hB hε)
    (fun z hz r hr0 hr1 => S.rbound hB hB1 hz hr0 hr1)
    (continuousOn_Rfun hp0) (fun r hr0 hr1 => Rfun_gt_one hp0 hr0 hr1) hr₀ hr₀' hr₀R (Rfun_symm _ _)

end CxSeq

/-- **The local contraction claim** (RP lines 538-545), for each `0 < B < 1`. -/
theorem localContractionClaimAt {B : ℝ} (hB : 0 < B) (hB1 : B < 1) : LocalContractionClaimAt B := by
  by_contra h
  obtain ⟨S⟩ := cxSeq_of_not h
  exact S.false_of_cxSeq hB hB1

/-- **The local contraction claim** of the proof of Lemma 2.4 of `replica-permutation` (lines 538-545). -/
theorem localContractionClaim : LocalContractionClaim := fun _ hB hB1 => localContractionClaimAt hB hB1

end LeanProofs.IncrRP
