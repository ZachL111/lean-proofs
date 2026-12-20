import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Debt: a prime in `(x, (1 + ε) x)` for all large `x` (prime number theorem consequence)

Copied from the Lean statement `prime_between` in `PrimeNumberTheoremAnd/Consequences.lean`
(lines 1558-1559) of AlexKontorovich/PrimeNumberTheoremAnd at commit
471f10c8164d59ed782680c5cd5d884e632e43c9, where it carries the blueprint statement
"For every ε>0, there is a prime between x and (1+ε)x for all sufficiently large x" and is proved
there from the prime number theorem (`pi_alt`). That project builds on a different Mathlib
revision; porting it here is the plan to discharge this debt. Used by: ocp/chung-gcd-band/C5.
-/

namespace LeanProofs.Debts.PNTPrimeBetween

open Filter

/-- `prime_between` of PrimeNumberTheoremAnd (Consequences.lean, commit 471f10c). -/
def prime_between : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p < (1 + ε) * x

end LeanProofs.Debts.PNTPrimeBetween
