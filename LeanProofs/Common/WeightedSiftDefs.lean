import LeanProofs.Common.BohrAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions of the weighted sift (shared by `repeated-smoothing` and `replica-permutation`/`coupled-skipping`)

`repeated-smoothing` l.243-266 (letters `L, ι, b, a_h`) and `replica-permutation` l.386-403 (letters
`U, j, ℓ, u`) define the same objects. The bodies below are those of
`LeanProofs/E142/RepeatedSmoothing/StatementsSift.lean` (unchanged), in the namespace
`LeanProofs.FinAnalysis.WSift`; they are definitionally equal to the `repeated-smoothing` ones.

* `siftJ β f h = β (f ∘ h)` (the paper's `J`);
* `hostPlus Γ ρ L ι = V_{1+(ι+1)ω}` with `ω = (10^4 d L^2)^{-1}` (`V_+`);
* `siftWeight Γ ρ L ι s = μ_{V_s} ∘ μ_{V_+}` (the paper's `ρ`, with `V_* = V_s`);
* `siftMoment ρw J p = 𝔼 ρw J^p` (`M_p`), `siftA = p b - log M_p` (`A_p`), `siftDelta = A_p - A_{p-1}` (`Δ_p`);
* `shell β b g = {e^b ≤ β g < 2 e^b}`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis.WSift

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `J = β (f ∘ h)`. -/
noncomputable def siftJ (β : ℝ) (f h : G → ℝ) : G → ℝ := fun z => β * corr f h z

/-- `V_+ = V_{1+(ι+1)ω}` for the host `V = V(Γ, ρ)`, `ω = (10^4 d L^2)^{-1}`. -/
noncomputable def hostPlus (Γ : Finset (AddChar G ℂ)) (ρ L : ℝ) (ι : ℕ) : Finset G :=
  bohr Γ ((1 + ((ι : ℝ) + 1) * omega Γ.card L) * ρ)

/-- The comparison weight `μ_{V_*} ∘ μ_{V_+}` with `V_* = V(Γ, sρ)`. -/
noncomputable def siftWeight (Γ : Finset (AddChar G ℂ)) (ρ L : ℝ) (ι : ℕ) (s : ℝ) : G → ℝ :=
  corr (mu (bohr Γ (s * ρ))) (mu (hostPlus Γ ρ L ι))

/-- `M_p = 𝔼 ρ J^p`. -/
noncomputable def siftMoment (ρw J : G → ℝ) (p : ℕ) : ℝ := 𝔼 x, ρw x * J x ^ p

/-- `A_p = p b - log M_p`. -/
noncomputable def siftA (ρw J : G → ℝ) (b : ℝ) (p : ℕ) : ℝ := (p : ℝ) * b - Real.log (siftMoment ρw J p)

/-- `Δ_p = A_p - A_{p-1}` (used for `p ≥ 1`). -/
noncomputable def siftDelta (ρw J : G → ℝ) (b : ℝ) (p : ℕ) : ℝ := siftA ρw J b p - siftA ρw J b (p - 1)

open scoped Classical in
/-- The dyadic shell `S = {x : e^b ≤ β g(x) < 2 e^b}`. -/
noncomputable def shell (β b : ℝ) (g : G → ℝ) : Finset G :=
  Finset.univ.filter fun x => Real.exp b ≤ β * g x ∧ β * g x < 2 * Real.exp b

end LeanProofs.FinAnalysis.WSift
