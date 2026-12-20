import LeanProofs.OCP.Erdos470IStructure.Seed315
import LeanProofs.OCP.Erdos470IStructure.Seed1155

/-!
# Lemma 3 of `erdos470-i/structure`

The two cases `(h, p₀, k) = (315, 311, 5)` and `(1155, 1151, 4)`: `seed_lemma3_315` and `seed_lemma3_1155`.
The argument is the paper's (the 28-choice count for `𝒟(h) + p𝒟(h) + q𝒟(h)`, the layer `pq𝒫(h)`, the coins in
increasing order, the residue induction on the exponents), with every finite check of `check.py`'s
`pair_checks` done by the kernel for all prime pairs `p < q` below the eligibility bounds.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem lemma_3 : Lemma_3 := by
  intro h p₀ k hc
  simp only [Cases, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact seed_lemma3_315
  · exact seed_lemma3_1155

end LeanProofs.OCP.Erdos470IStructure
