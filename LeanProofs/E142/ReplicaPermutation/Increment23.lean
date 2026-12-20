import LeanProofs.E142.ReplicaPermutation.StatementsIncrement23
import LeanProofs.Common.WeightedSift


namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.WSift

theorem lemma_2_3 : Lemma_2_3 := by
  intro G _ _ _ U _ Γ r hpres _ q m j hq hqc _ _ β a u ℓ f h hβ _ hf hh hfa hha hb s hs1 hs2 _ p hp
  have hs0 : 0 ≤ s := le_trans (by have := omega_nonneg Γ.card U; linarith) hs1
  exact weighted_sift hpres.2.1.le hq hqc hβ hf hh hfa hha hb hs0 hs2 hp

end LeanProofs.E142.ReplicaPermutation
