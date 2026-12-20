import LeanProofs.E142.ReplicaPermutation.Absorb
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# replica-permutation, Lemma 2.19(b): closed statement and proof

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, Lemma 2.19(b) (`lem:sec2-bohr-constructions`,
l.1527-1528), with Definition 2.18(c) (l.1512): the dual box with real half-widths `W_i` is
`{∑ k_i γ_i : |k_i| ≤ W_i}` (`dualBox`, `Hosts.lean`), the lifted uniform law is the push-forward of independent
uniform integers in `[-⌊W_i⌋, ⌊W_i⌋]` (`liftLaw axis ⌊W⌋₊`), and "absorbs" means `h_N(X) = O(M^{-10})`.

Reading: "for any fixed `C_0 ≥ 1`" and "`M` sufficiently large" give `∀ C₀ ≥ 1, ∃ C M₀`; the two conclusions
`h_N(X) = O_{C_0}(M^{-95} log M)` and `≤ O(M^{-10})` are stated as `≤ C M^{-95} log M` and `≤ M^{-10}` for
`M ≥ M₀` (constant `1` in the second, the strongest reading).

Proof: `noiseScore_liftLaw_le_sum` (`Absorb.lean`) gives `h_N(X) ≤ ∑ 2⌊w_i⌋/(2⌊W_i⌋ + 1) ≤ 2 d C₀ M^{-100}
≤ 2 C₀ M^{-96}`, which is better than the paper's bound by the factor `M log M`; the hypothesis
`log_2 |G| ≤ M` is not used (the paper uses it in Fano's inequality).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

/-- **Lemma 2.19(b)** (l.1527-1528). -/
def Lemma_2_19_b : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C M₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M →
    Real.logb 2 (Fintype.card G) ≤ M → ∀ d : ℕ, (d : ℝ) ≤ M ^ 4 →
    ∀ (axis : Fin d → AddChar G ℂ) (W w : Fin d → ℝ), (∀ i, 0 ≤ W i) →
      (∀ i, w i ≤ C₀ * M ^ (-100 : ℝ) * W i) →
    ∀ X : AddChar G ℂ → ℝ, IsLaw X → SupportedOn X (dualBox axis w) →
      noiseScore (liftLaw axis fun i => ⌊W i⌋₊) X ≤ C * M ^ (-95 : ℝ) * Real.log M ∧
      noiseScore (liftLaw axis fun i => ⌊W i⌋₊) X ≤ M ^ (-10 : ℝ)

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma dualBox_subset_intBox {d : ℕ} (axis : Fin d → AddChar G ℂ) (w : Fin d → ℝ) :
    dualBox axis w ⊆ intBox axis fun i => ⌊w i⌋₊ := by
  classical
  intro a ha
  rw [mem_intBox_iff]
  unfold dualBox at ha
  obtain ⟨k, hk, rfl⟩ := mem_image.1 ha
  refine ⟨k, ?_, rfl⟩
  simp only [idxBox, Fintype.mem_piFinset, mem_Icc] at hk ⊢
  intro i
  obtain ⟨h1, h2⟩ := hk i
  have h0 : (0 : ℤ) ≤ ⌊w i⌋ := by omega
  have hw : 0 ≤ w i := by
    by_contra h; push Not at h
    have : ⌊w i⌋ < 0 := Int.floor_lt.2 (by simpa using h)
    omega
  rw [Int.natCast_floor_eq_floor hw]
  exact ⟨h1, h2⟩

end

/-- **Lemma 2.19(b)**, proved: the constant is `C = 2 C₀`, the threshold `M₀ = max 3 (2 C₀)`. -/
theorem lemma_2_19_b : Lemma_2_19_b := by
  intro C₀ hC₀
  refine ⟨2 * C₀, max 3 (2 * C₀), ?_⟩
  intro G _ _ M hM _ d hd axis W w hW hw X hX hsupp
  have hM3 : 3 ≤ M := le_trans (le_max_left _ _) hM
  have hMC : 2 * C₀ ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  -- the additive absorption bound
  have hbase := noiseScore_liftLaw_le_sum axis (fun i => ⌊W i⌋₊) (fun i => ⌊w i⌋₊) hX
    fun a ha => dualBox_subset_intBox axis w (hsupp a ha)
  have hterm : ∀ i, 2 * ((⌊w i⌋₊ : ℕ) : ℝ) / (2 * ((⌊W i⌋₊ : ℕ) : ℝ) + 1) ≤ 2 * C₀ * M ^ (-100 : ℝ) := by
    intro i
    have hden : (0 : ℝ) < 2 * ((⌊W i⌋₊ : ℕ) : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hden]
    rcases Nat.eq_zero_or_pos ⌊w i⌋₊ with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero]; positivity
    · have hw1 : 1 ≤ w i := by
        have := Nat.floor_pos.1 hpos; exact this
      have hs : ((⌊w i⌋₊ : ℕ) : ℝ) ≤ w i := Nat.floor_le (by linarith)
      have hWlt : W i < 2 * ((⌊W i⌋₊ : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (W i)
        have : (0 : ℝ) ≤ ((⌊W i⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hMp : 0 ≤ M ^ (-100 : ℝ) := Real.rpow_nonneg hMpos.le _
      calc 2 * ((⌊w i⌋₊ : ℕ) : ℝ) ≤ 2 * (C₀ * M ^ (-100 : ℝ) * W i) := by linarith [hw i]
        _ ≤ 2 * (C₀ * M ^ (-100 : ℝ) * (2 * ((⌊W i⌋₊ : ℕ) : ℝ) + 1)) := by
          gcongr
        _ = 2 * C₀ * M ^ (-100 : ℝ) * (2 * ((⌊W i⌋₊ : ℕ) : ℝ) + 1) := by ring
  have hsum : noiseScore (liftLaw axis fun i => ⌊W i⌋₊) X ≤ 2 * C₀ * M ^ (-96 : ℝ) := by
    refine hbase.trans ?_
    refine (sum_le_sum fun i _ => hterm i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : (d : ℝ) ≤ M ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hd
    have h96 : M ^ (4 : ℝ) * M ^ (-100 : ℝ) = M ^ (-96 : ℝ) := by
      rw [← Real.rpow_add hMpos]; norm_num
    have hMp : 0 ≤ M ^ (-100 : ℝ) := Real.rpow_nonneg hMpos.le _
    calc (d : ℝ) * (2 * C₀ * M ^ (-100 : ℝ)) = 2 * C₀ * ((d : ℝ) * M ^ (-100 : ℝ)) := by ring
      _ ≤ 2 * C₀ * (M ^ (4 : ℝ) * M ^ (-100 : ℝ)) := by gcongr
      _ = 2 * C₀ * M ^ (-96 : ℝ) := by rw [h96]
  have hlog : 1 ≤ Real.log M := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  constructor
  · refine hsum.trans ?_
    have h96 : M ^ (-96 : ℝ) ≤ M ^ (-95 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hp : 0 ≤ M ^ (-95 : ℝ) := Real.rpow_nonneg hMpos.le _
    have : M ^ (-95 : ℝ) ≤ M ^ (-95 : ℝ) * Real.log M := le_mul_of_one_le_right hp hlog
    nlinarith
  · refine hsum.trans ?_
    have : M ^ (-96 : ℝ) * M ^ (86 : ℝ) = M ^ (-10 : ℝ) := by
      rw [← Real.rpow_add hMpos]; norm_num
    have h86 : M ≤ M ^ (86 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one M]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hp : 0 ≤ M ^ (-96 : ℝ) := Real.rpow_nonneg hMpos.le _
    nlinarith

end LeanProofs.E142.ReplicaPermutation
