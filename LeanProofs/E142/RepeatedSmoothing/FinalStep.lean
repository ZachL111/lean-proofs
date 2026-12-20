import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.Common.R3BoundLemmas

/-!
# The last step of the proof of Theorem 1 (node T1 of the lemma graph)

Section 6 of the paper ends (lines 977-993): "all ranks are `O_τ(L^{3+4τ})` ... `log M ≪_τ L^{4+4τ}(log L)^2`.
Choose `0 < τ < 1/10` such that `1/(4+5τ) > 1/4 - ε` ... We conclude that
`log(N/|A_init|) ≫_ε (log N)^{1/(4+5τ)}`." The bound before the last sentence says, after
`(log L)^2 ≤ C L^τ` and `L ≤ C'(3 + log(N/|A|))`, that `log N ≤ C_τ (3 + log(N/|A|))^{4+5τ}` for every nonempty
progression-free `A ⊆ {1,…,N}`, i.e. `LeanProofs.DensityScaleBound (4 + 5τ)`.

`theorem_1_of_scale` proves Theorem 1 from that family of bounds. The family itself (everything before the
last sentence of the paper's proof) is not proved in Lean.
-/

namespace LeanProofs.E142.RepeatedSmoothing

theorem theorem_1_of_scale
    (h : ∀ τ : ℝ, 0 < τ → τ < 1 / 10 → LeanProofs.DensityScaleBound (4 + 5 * τ)) : Theorem_1 := by
  intro ε hε hε4
  have hfam : ∀ ω : ℝ, 0 < ω → ω < 1 / 2 → LeanProofs.DensityScaleBound (4 + ω) := by
    intro ω hω hω2
    have := h (ω / 5) (by linarith) (by linarith)
    have h5 : 4 + 5 * (ω / 5) = 4 + ω := by ring
    rwa [h5] at this
  exact LeanProofs.r3UpperBound_of_scale_family (e₀ := 4) (W := 1 / 2) (by norm_num) (by norm_num) hfam
    (β := 1 / 4 - ε) (by linarith) (by linarith)

end LeanProofs.E142.RepeatedSmoothing
