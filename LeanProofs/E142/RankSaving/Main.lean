import LeanProofs.E142.RankSaving.TheoremA
import LeanProofs.E142.RepeatedSmoothing.Main

/-!
# A logarithmic saving: Theorem A

`Theorem_A` (there is an absolute `c > 0` with `r_3(n) ≤ n exp(−c (log n)^{1/6})` for every `n ≥ 3`) from
Theorem 1 of the repeated-smoothing paper at `ε = 1/12` (`theorem_A_of_rs`, in `TheoremA.lean`, which also covers
the finitely many `n` below the threshold). This is not the route of the manuscript, which argues directly; the
statement is the manuscript's.
-/

namespace LeanProofs.E142.RankSaving

theorem theorem_A : Theorem_A := theorem_A_of_rs LeanProofs.E142.RepeatedSmoothing.theorem_1

end LeanProofs.E142.RankSaving
