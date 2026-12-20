import LeanProofs.OCP.GjzGcdEqualities.Second

/-! # Theorem 1 of gjz-gcd-equalities (new bridge; exact values by kernel evaluation) -/

namespace LeanProofs.OCP.GjzGcdEqualities

theorem choose_148_74 : Nat.choose 148 74 = 23362265873332749085315221863910685052043000 := by
  rw [central_74]; decide +kernel

set_option maxRecDepth 100000 in
theorem Sf_4_74_eq : Sf 4 74 = (23362265873332749085315221863910685052043000 : ℤ) *
    677456925474577805761824344586828941546945402123957025727297238349219570649500117100317826011596484205046860879 := by
  decide +kernel

theorem S_4_74_eq : S 4 74 = (Nat.choose 148 74 : ℤ) *
    677456925474577805761824344586828941546945402123957025727297238349219570649500117100317826011596484205046860879 := by
  rw [S_eq_Sf, Sf_4_74_eq, choose_148_74]; norm_num

theorem H_4_74 : H 4 74 =
    677456925474577805761824344586828941546945402123957025727297238349219570649500117100317826011596484205046860879 := by
  unfold H
  rw [S_4_74_eq, show 2 * 74 = 148 by norm_num, Int.mul_ediv_cancel_left]
  rw [choose_148_74]; norm_num

theorem theorem_1 : Theorem_1 := by
  refine ⟨by norm_num, beta_74, by norm_num, gamma_74, fun h => second_equality_false ?_, ?_, ?_,
    ?_, choose_148_74, H_4_74, by rw [S_4_74_eq, H_4_74], second_equality_false⟩
  · -- the failure at `n = 74` already refutes the universal statement
    have h1 := h.1 1 le_rfl
    rw [beta_74, gamma_74] at h1
    norm_num at h1
    exact absurd h1 not_dvd_S_4_74
  · intro h
    apply not_dvd_S_4_74
    simpa [mul_comm] using h
  · rw [S_4_74_eq, choose_148_74]; norm_num
  · rw [H_4_74]; norm_num

end LeanProofs.OCP.GjzGcdEqualities
