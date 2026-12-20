import LeanProofs.OCP.Erdos470IStructure.Statements
import LeanProofs.Common.OddWeird.Cutoff


namespace LeanProofs.OCP.Erdos470IStructure

open ArithmeticFunction LeanProofs.OddWeird

theorem lemma_2 : Lemma_2 := by
  intro m hm _ _ hs96 hsm hI p hp hpm _ hps a _
  exact cutoff hm hs96 hsm hI hp hpm hps a

end LeanProofs.OCP.Erdos470IStructure
