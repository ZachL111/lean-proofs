import LeanProofs.OCP.ErdosStrausPackets.Statements
import LeanProofs.OCP.ErdosStrausProfile.Moment

/-! Lemma 4 of erdos-straus-packets: the power-`j` estimate proved for erdos-straus-profile
(`LeanProofs.OCP.ErdosStrausProfile.lemma_4_pow`, from the shared `LeanProofs/Common/DivisorMoment.lean`). -/

namespace LeanProofs.OCP.ErdosStrausPackets

theorem lemma_4 : Lemma_4 := fun m hm j _ => LeanProofs.OCP.ErdosStrausProfile.lemma_4_pow m j hm

end LeanProofs.OCP.ErdosStrausPackets
