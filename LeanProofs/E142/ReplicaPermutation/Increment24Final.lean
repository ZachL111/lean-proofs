import LeanProofs.E142.ReplicaPermutation.StatementsIncrement23
import LeanProofs.Common.BohrBasic

/-!
# Lemma 2.4 of `replica-permutation`: the final assertion follows from the main one

Line 477: "taking `B = τ/2` and ambient exponent `τ/2` (using `a ≤ C_1 U`), the added rank satisfies
`|Γ_new| ≤ C'(κ, η, τ, C_1) m U^τ`". `lemma_2_4_final_of_main` is that deduction. It needs `a > 0`, which follows
from `v ≤ a` (the cap bound `β‖f*q‖_2^2 ≤ e^a`, `l2sq_conv_le_exp`, RP line 481 "gap `t = a - v ≥ 0`", RS line 332) once `v_high ≥ 1`.
-/

open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis

/-- The cap bound: `β‖f*q‖_2^2 ≤ e^a` for a subdensity `f` with `βf ≤ e^a` and a density `q`. -/
theorem l2sq_conv_le_exp {G : Type*} [AddCommGroup G] [Fintype G] {β a : ℝ} {f q : G → ℝ} (hβ : 0 < β)
    (hf : IsSubdensity f) (hfa : ∀ x, β * f x ≤ Real.exp a) (hq : IsDensity q) :
    β * l2sq (conv f q) ≤ Real.exp a := by
  have hc0 : ∀ x, 0 ≤ conv f q x := conv_nonneg hf.1 hq.1
  have hcap : ∀ x, β * conv f q x ≤ Real.exp a := by
    intro x
    have h1 : conv f q x ≤ conv (fun _ => Real.exp a / β) q x :=
      conv_le_conv (fun y => by rw [le_div_iff₀ hβ, mul_comm]; exact hfa y) hq.1 x
    have h2 : conv (fun _ : G => Real.exp a / β) q x = Real.exp a / β := by
      unfold conv
      rw [← Finset.mul_expect]
      have : 𝔼 y, q (x - y) = 𝔼 y, q y :=
        Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y => rfl
      rw [this, hq.2, mul_one]
    rw [h2] at h1
    rw [le_div_iff₀ hβ] at h1; linarith
  unfold l2sq
  calc β * 𝔼 x, conv f q x ^ 2 = 𝔼 x, (β * conv f q x) * conv f q x := by
        rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun x _ => by ring
    _ ≤ 𝔼 x, Real.exp a * conv f q x :=
        Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (hcap x) (hc0 x)
    _ = Real.exp a * ((𝔼 x, f x) * 𝔼 x, q x) := by rw [← Finset.mul_expect, expect_conv]
    _ ≤ Real.exp a * 1 := by
        rw [hq.2, mul_one]; exact mul_le_mul_of_nonneg_left hf.2 (Real.exp_pos a).le
    _ = Real.exp a := mul_one _

/-- The final assertion of Lemma 2.4 follows from the main assertion (line 477). -/
theorem lemma_2_4_final_of_main (h : Lemma_2_4_main) : Lemma_2_4_final := by
  intro κ η τ C₁ hκ hκ1 hη hη1 hτ hτ1 hC₁
  obtain ⟨vHigh, Cst, U₀, hmain⟩ :=
    h κ η (τ / 2) C₁ (τ / 2) hκ hκ1 hη hη1 (by linarith) (by linarith) hC₁ (by linarith) (by linarith)
  refine ⟨max vHigh 1, Cst * C₁ ^ (τ / 2), max U₀ 1, fun U hU G _ _ hG β a f hf hfa hβ hβ1 haU Γ r hV hreg
    q m j hq hqc hm hj hUm hmU hκa hvh => ?_⟩
  have hU1 : 1 ≤ U := le_trans (le_max_right _ _) hU
  have hU0 : 0 < U := by linarith
  obtain ⟨Γnew, r', h1, h2, h3, h4, h5, h6⟩ := hmain U (le_trans (le_max_left _ _) hU) G hG β a f hf hfa
    hβ hβ1 haU Γ r hV hreg q m j hq hqc hm hj hUm hmU hκa (le_trans (le_max_left _ _) hvh)
  -- `a ≥ v ≥ 1 > 0`
  have hv1 : 1 ≤ Real.log (β * l2sq (conv f q)) := le_trans (le_max_right _ _) hvh
  have hcap := l2sq_conv_le_exp hβ hf hfa hq
  have hnn : 0 ≤ β * l2sq (conv f q) :=
    mul_nonneg hβ.le (Finset.expect_nonneg fun x _ => sq_nonneg _)
  have hpos : 0 < β * l2sq (conv f q) := by
    rcases hnn.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero] at hv1; linarith
    · exact h0
  have hva : Real.log (β * l2sq (conv f q)) ≤ a := by
    rw [← Real.log_exp a]; exact Real.log_le_log hpos hcap
  have ha0 : 0 < a := by linarith
  have hm0 : 0 < m := by linarith
  have haB : a ^ (τ / 2) ≤ C₁ ^ (τ / 2) * U ^ (τ / 2) := by
    rw [← Real.mul_rpow (by linarith) hU0.le]
    exact Real.rpow_le_rpow ha0.le haU (by linarith)
  have hUU : U ^ (τ / 2) * U ^ (τ / 2) = U ^ τ := by
    rw [← Real.rpow_add hU0]; ring_nf
  have hX0 : 0 < m * a ^ (τ / 2) * U ^ (τ / 2) := by positivity
  have hCst : 0 ≤ Cst := by
    have hc0 : (0 : ℝ) ≤ Γnew.card := Nat.cast_nonneg _
    have : 0 ≤ Cst * (m * a ^ (τ / 2) * U ^ (τ / 2)) := by
      calc (0 : ℝ) ≤ Γnew.card := hc0
        _ ≤ Cst * m * a ^ (τ / 2) * U ^ (τ / 2) := h5
        _ = Cst * (m * a ^ (τ / 2) * U ^ (τ / 2)) := by ring
    exact nonneg_of_mul_nonneg_left this hX0
  have hC1 : 1 ≤ C₁ ^ (τ / 2) := Real.one_le_rpow hC₁ (by linarith)
  have hd : (1 : ℝ) ≤ Γ.card := by exact_mod_cast Finset.card_pos.2 hV.1
  have hlogs : 0 ≤ Real.log U * Real.log (2 * (Γ.card : ℝ) * U) :=
    mul_nonneg (Real.log_nonneg hU1) (Real.log_nonneg (by nlinarith))
  refine ⟨Γnew, r', h1, h2, h3, h4, ?_, ?_⟩
  · calc (Γnew.card : ℝ) ≤ Cst * m * a ^ (τ / 2) * U ^ (τ / 2) := h5
      _ ≤ Cst * m * (C₁ ^ (τ / 2) * U ^ (τ / 2)) * U ^ (τ / 2) := by gcongr
      _ = Cst * C₁ ^ (τ / 2) * m * (U ^ (τ / 2) * U ^ (τ / 2)) := by ring
      _ = Cst * C₁ ^ (τ / 2) * m * U ^ τ := by rw [hUU]
  · calc Real.log (r / r') ≤ Cst * Real.log U * Real.log (2 * (Γ.card : ℝ) * U) := h6
      _ = Cst * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U)) := by ring
      _ ≤ (Cst * C₁ ^ (τ / 2)) * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U)) := by
          gcongr; nlinarith
      _ = Cst * C₁ ^ (τ / 2) * Real.log U * Real.log (2 * (Γ.card : ℝ) * U) := by ring

/-- Lemma 2.4 follows from its main assertion. -/
theorem lemma_2_4_of_main (h : Lemma_2_4_main) : Lemma_2_4 := ⟨h, lemma_2_4_final_of_main h⟩

end LeanProofs.E142.ReplicaPermutation
