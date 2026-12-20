import LeanProofs.OCP.Erdos470IArithmetic.Statements
import LeanProofs.Common.OddWeird.Key


namespace LeanProofs.OCP.Erdos470IArithmetic

open ArithmeticFunction LeanProofs.OddWeird

theorem lemma_2 : Lemma_2 := by
  intro B m p a A hB hm hp hmA hpA hA h1 h2
  exact transfer hB hm hp hmA hpA hA h1 h2

theorem lemma_3 : Lemma_3 := by
  intro B m p hB hp hstep hper m' hodd hdvd
  exact (step_persist hB hp hstep hper hodd hdvd).1

theorem proposition_4 : Proposition_4 := by
  intro B n m k r G d hB hodd hweird hdef hmn hk hsmall hr hcond hG hstep hd hnew
  exact key ⟨hB, hodd, hweird, hdef, hmn, hk, hsmall, hr, hcond, hG, hstep, hd, hnew⟩

end LeanProofs.OCP.Erdos470IArithmetic
