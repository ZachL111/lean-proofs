import LeanProofs.OCP.CatalanTriangleParity.Proposition12


namespace LeanProofs.OCP.CatalanTriangleParity.Thm1
open Finset LeanProofs.OCP.CatalanTriangleParity

/-- `S = C(2n-1, n) Q` when `m + p` is odd (from Theorem 10 at `q = 1`). -/
lemma S_eq_Hc_mul_Q (h10 : Paper.Theorem_10) (m p n : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hmp : (m + p) % 2 = 1) :
    Paper.S m p n = Paper.Hc n * Paper.Q m p n := by
  obtain ⟨Q0, hQ0⟩ := Prop9.integrality h10 m p n hn hp hmp
  have hH := H_ne_zero n hn
  have hQ : Paper.Q m p n = Q0 := by
    unfold Paper.Q
    rw [S_eq, hQ0, D_eq', D_eq n hn, show 2 * (H n * Q0) = (2 * H n) * Q0 by ring,
      Int.mul_ediv_cancel_left _ (mul_ne_zero two_ne_zero hH)]
  rw [hQ, S_eq, hQ0, Hc_eq]

lemma two_pow_sub_double (a b : ℕ) (hab : b < a) : 2 ^ (a + 1) - 2 ^ (b + 1) = 2 * (2 ^ a - 2 ^ b) := by
  rw [Nat.mul_sub, ← pow_succ', ← pow_succ']

lemma even_form (n : ℕ) :
    (∃ a b : ℕ, b < a ∧ 2 * n = 2 ^ a - 2 ^ b) ↔ ∃ a b : ℕ, b < a ∧ n = 2 ^ a - 2 ^ b := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases b with _ | b
    · exfalso
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have : 2 ^ (0 + c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring_nf
      have hc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      omega
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      refine ⟨a, b, by omega, ?_⟩
      rw [two_pow_sub_double a b (by omega)] at h
      omega
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a + 1, b + 1, by omega, (two_pow_sub_double a b hab).symm⟩

/-- Theorem 1 from Propositions 9 and 12. -/
theorem theorem_1_of (h9 : Paper.Proposition_9) (h12 : Paper.Proposition_12) : Paper.Theorem_1 := by
  intro m p n hp hmp hn
  have P9 := fun (n : ℕ) (hn : n % 2 = 1) => h9 m p n ((m + p - 1) / 2) hn (by omega) hp
  refine ⟨fun hm => ?_, fun hm2 hme => ?_, fun hmo => ?_⟩
  · subst hm
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
      · have hn' : 1 ≤ n' := by omega
        have h := (h12 0 p n' (by omega) hn' hmp).2 rfl
        have hodd : Odd (Paper.Q 0 p (2 * n')) ↔ Odd (Paper.Q 0 p n') := by
          rw [Int.odd_iff, Int.odd_iff, show Paper.Q 0 p (2 * n') % 2 = Paper.Q 0 p n' % 2 from h]
        rw [hodd, ih n' (by omega) hn', even_form]
      · have := (P9 (2 * n' + 1) (by omega)).2.2.1 (by omega)
        rw [this, odd_form _ (by omega)]
  · rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
    · have h := (h12 m p n' (by omega) (by omega) hmp).1 (by omega)
      constructor
      · intro ho; exact absurd ho (Int.not_odd_iff_even.mpr h)
      · rintro ⟨a, ha, he⟩
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
        have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        omega
    · rw [(P9 (2 * n' + 1) (by omega)).2.2.1 (by omega)]
      constructor
      · rintro ⟨a, ha⟩
        rcases a with _ | a
        · simp at ha
        · exact ⟨a + 1, by omega, ha⟩
      · rintro ⟨a, _, ha⟩; exact ⟨a, ha⟩
  · rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
    · have h := (h12 m p n' (by omega) (by omega) hmp).1 (by omega)
      constructor
      · intro ho; exact absurd ho (Int.not_odd_iff_even.mpr h)
      · intro h1; omega
    · exact (P9 (2 * n' + 1) (by omega)).2.2.2 (by omega)

/-- Theorem 1, conditional on the Guo–Wang debt. -/
theorem theorem_1 : LeanProofs.Debts.GuoWangQCatalan.guoWang_theorem_1_3 → Paper.Theorem_1 :=
  fun h => theorem_1_of (Prop9.proposition_9 h) (Prop12.proposition_12 h)

/-- Corollary 2 from Theorems 1, 3 and 10. -/
theorem corollary_2_of (h10 : Paper.Theorem_10) (h1 : Paper.Theorem_1) : Paper.Corollary_2 := by
  refine ⟨fun n r hn hr => ?_, fun n r s hn hr hs => ?_, ?_, fun r n hn hsp => ?_, ⟨rfl, rfl⟩, ?_⟩
  · have hH : Paper.Hc n ≠ 0 := H_ne_zero n hn
    rw [S_eq_Hc_mul_Q h10 0 (2 * r + 1) n hn (by omega) (by omega), D_eq' n, D_eq n hn, ← Hc_eq,
      modeq_H_iff _ _ hH]
    exact (h1 0 (2 * r + 1) n (by omega) (by omega) hn).1 rfl
  · have hH : Paper.Hc n ≠ 0 := H_ne_zero n hn
    have hpar := (h1 (2 * r) (2 * s + 1) n (by omega) (by omega) hn).2.1 (by omega) (by omega)
    rw [S_eq_Hc_mul_Q h10 (2 * r) (2 * s + 1) n hn (by omega) (by omega), D_eq' n, D_eq n hn, ← Hc_eq]
    split_ifs with h
    · refine (modeq_H_iff _ _ hH).mpr (hpar.mpr ?_)
      obtain ⟨a, ha⟩ := h
      rcases a with _ | a
      · simp at ha; omega
      · exact ⟨a + 1, by omega, ha⟩
    · refine (modeq_zero_iff _ _ hH).mpr (Int.not_odd_iff_even.mp fun ho => h ?_)
      obtain ⟨a, _, ha⟩ := hpar.mp ho
      exact ⟨a, ha⟩
  · exact printed73_false
  · have h3 := theorem_3 r n hn
    rw [if_pos (Or.inr hsp)] at h3
    have hD : Paper.D n = 2 * Paper.Hc n := D_eq n (by omega)
    have hH : Paper.Hc n ≠ 0 := H_ne_zero n (by omega)
    rw [hD] at h3 ⊢
    rw [Int.modEq_iff_dvd] at h3
    obtain ⟨x, hx⟩ := h3
    refine ⟨?_, fun hc => ?_⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨2 * x - 1, by linear_combination hx⟩
    · rw [Int.modEq_iff_dvd] at hc
      obtain ⟨y, hy⟩ := hc
      have e : Paper.Hc n * (1 + 2 * y - 4 * x) = 0 := by linear_combination hx - hy
      rcases mul_eq_zero.mp e with h | h
      · exact hH h
      · omega
  · decide

/-- Corollary 2, conditional on the Guo–Wang debt. -/
theorem corollary_2 : LeanProofs.Debts.GuoWangQCatalan.guoWang_theorem_1_3 → Paper.Corollary_2 :=
  fun h => corollary_2_of (Thm10.theorem_10 h) (theorem_1 h)

theorem theorem_1_nonvacuous : ∃ m p n : ℕ, 2 ≤ p ∧ (m + p) % 2 = 1 ∧ 1 ≤ n := ⟨0, 3, 1, by norm_num, by norm_num, le_rfl⟩

end LeanProofs.OCP.CatalanTriangleParity.Thm1
