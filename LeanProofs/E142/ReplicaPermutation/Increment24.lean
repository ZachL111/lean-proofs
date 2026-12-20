import LeanProofs.Common.IncrHighMain
import LeanProofs.Common.IncrRPLocalContractionFinal
import LeanProofs.E142.ReplicaPermutation.Increment24Final

/-!
# Lemma 2.4 of `replica-permutation` (high-energy smoothing at arbitrarily small powers)

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 465-664.

`lemma_2_4 : Lemma_2_4` (the statement of `StatementsIncrement23.lean`, unchanged). The main assertion is
`LeanProofs.Incr.high_energy_of_claim` (`LeanProofs/Common/IncrHighMain.lean`: Steps 1, 2 and 6 of the proof)
applied to the local contraction claim (Steps 3 to 5): `LeanProofs.IncrRP.localContractionClaim`, the shared copy
(`LeanProofs/Common/IncrRPLocalContraction*.lean`) of `LocalContraction*.lean` of this directory;
the final assertion follows from the main one (`lemma_2_4_of_main`, `Increment24Final.lean`).
-/

namespace LeanProofs.E142.ReplicaPermutation

/-- The main assertion of Lemma 2.4, eq. (sec2-high-energy). -/
theorem lemma_2_4_main : Lemma_2_4_main := LeanProofs.Incr.high_energy_of_claim LeanProofs.IncrRP.localContractionClaim

/-- **Lemma 2.4 of replica-permutation.** -/
theorem lemma_2_4 : Lemma_2_4 := lemma_2_4_of_main lemma_2_4_main

end LeanProofs.E142.ReplicaPermutation
