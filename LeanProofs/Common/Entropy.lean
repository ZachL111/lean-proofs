import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.EReal.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset


open Finset
open scoped BigOperators

namespace LeanProofs.Entropy

section Basic

variable {α : Type*} [Fintype α]

/-- A probability law on a finite type. -/
def IsLaw (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Shannon entropy in nats, `H(p) = ∑ -p log p`. -/
noncomputable def entropy (p : α → ℝ) : ℝ := ∑ a, Real.negMulLog (p a)

open Classical in
/-- Relative entropy `D(p ‖ q)` in nats, `+∞` unless `p ≪ q`. -/
noncomputable def klDiv (p q : α → ℝ) : EReal :=
  if ∃ a, p a ≠ 0 ∧ q a = 0 then ⊤ else ((∑ a, p a * Real.log (p a / q a) : ℝ) : EReal)

open Classical in
/-- The uniform law on a finite set `S` (the zero function if `S` is empty). -/
noncomputable def uniformOn (S : Finset α) : α → ℝ := fun a => if a ∈ S then (S.card : ℝ)⁻¹ else 0

open Classical in
/-- The point mass at `a₀`. -/
noncomputable def pointLaw (a₀ : α) : α → ℝ := fun a => if a = a₀ then 1 else 0

/-- A base-`L` quantity: `x / log L` (`H_L = H/Q`, `Q = log L`). -/
noncomputable def baseL (L x : ℝ) : ℝ := x / Real.log L

end Basic

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Law of `X + N` for independent `X ∼ p`, `N ∼ q`: `(p * q)(a) = ∑_b p(b) q(a - b)`. -/
noncomputable def lawConv (p q : G → ℝ) : G → ℝ := fun a => ∑ b, p b * q (a - b)

/-- The noisy entropy score `h_N(p) = H(p * N) - H(N)` (no label). -/
noncomputable def noiseScore (N p : G → ℝ) : ℝ := entropy (lawConv p N) - entropy N

end Group

section Joint

variable {α β : Type*} [Fintype α] [Fintype β]

/-- First marginal of a joint law. -/
noncomputable def fstLaw (r : α × β → ℝ) : α → ℝ := fun a => ∑ b, r (a, b)

/-- Second marginal of a joint law. -/
noncomputable def sndLaw (r : α × β → ℝ) : β → ℝ := fun b => ∑ a, r (a, b)

/-- Conditional entropy `H(X | Y) = H(X,Y) - H(Y)` for `(X,Y) ∼ r`. -/
noncomputable def condEntropy (r : α × β → ℝ) : ℝ := entropy r - entropy (sndLaw r)

/-- Mutual information `I(X;Y) = H(X) + H(Y) - H(X,Y)` for `(X,Y) ∼ r`. -/
noncomputable def mutualInfo (r : α × β → ℝ) : ℝ := entropy (fstLaw r) + entropy (sndLaw r) - entropy r

end Joint

end LeanProofs.Entropy
