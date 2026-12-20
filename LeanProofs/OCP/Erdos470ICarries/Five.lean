import LeanProofs.OCP.Erdos470ICarries.Carries


namespace LeanProofs.OCP.Erdos470ICarries

open LeanProofs.OCP.Erdos470ISquares.WeirdSquares

/-!
# The remaining excess-five case

The missing target six forces a second position in the prime-power test.
-/

namespace WeirdSquares
open Finset

variable {q c a j k : ℕ}

lemma step_zero : Step q c 0 k ↔ AllRep c (q*k) := by simp [Step]
lemma step_one_two (hq : q.Prime) : Step q c 1 2 ↔ AllRep c (2*q-1) := by
  have := hq.pos
  constructor
  · rintro ⟨y, hy, he⟩
    have : 2*q-1 = y := by omega
    exact this.symm ▸ hy
  · exact fun h => ⟨_, h, by omega⟩

lemma six_missing (ho : Odd c) (h5 : ¬5 ∣ c) : ¬Rep c 6 := by
  refine exclude {1,3} ?_ (by decide)
  intro d hd hle
  have := Nat.odd_iff.mp (odd_dvd ho hd)
  have h : d ≠ 5 := fun h => h5 (h ▸ hd)
  simp only [mem_insert, mem_singleton]
  omega

lemma base_carries (ho : Odd c) (hw : Weird c) (h7 : 7 ∣ c)
    (he : σ c = 2*c + 5) :
    ¬Residual q c 0 0 ∧ ¬Residual q c 0 1 ∧ Residual q c 0 2 := by
  have hoc := Nat.odd_iff.mp ho
  have h5 : ¬5 ∣ c := fun h => hw.2 ((rep_iff_excess he).mpr (one_coin h (by omega)))
  have hc7 : 7 < c := by
    have hcne : c ≠ 7 := by
      rintro rfl
      unfold σ at he
      rw [(by decide : Nat.Prime 7).divisors, sum_insert (by decide), sum_singleton] at he
      omega
    omega
  unfold σ at he
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  refine ⟨?_, ?_, ?_⟩
  · simpa only [residual_zero, pow_zero, one_mul] using hw.2
  · rw [residual_base]
    rintro ⟨t, ht, heq⟩
    exact six_missing ho h5 (complement (by omega) ht)
  · rw [residual_base]
    exact ⟨c-2, complement (by omega) (one_coin h7 hc7), by omega⟩

lemma two_options (hsize : σ c + 1 < 3*q) (hj : j ≤ 1) (hs : Step q c j k) : k ≤ 2 := by
  obtain ⟨y, hy, he⟩ := hs
  have hlt : q*k < q*3 := by have := allRep_le hy; omega
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

lemma from_one (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (hsize : σ c + 1 < 3*q) (hb : ¬Residual q c 0 1) (h : Residual q c a 1) :
    AllRep c (2*q-1) := by
  induction a with
  | zero => exact (hb h).elim
  | succ a ih =>
    obtain ⟨k, hs, hr⟩ := (residual_succ hc hq hqc).mp h
    have hhi := two_options hsize (show 1 ≤ 1 by decide) hs
    have hlo : k ≠ 0 := by
      rintro rfl
      obtain ⟨y, _, hy⟩ := hs
      omega
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact ih hr
    · exact (step_one_two hq).mp hs

lemma five_path (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (hsize : σ c + 1 < 3*q) (h0 : ¬Residual q c 0 0)
    (h1 : ¬Residual q c 0 1) (h : Residual q c a 0) :
    AllRep c (2*q) ∨ (2 ≤ a ∧ AllRep c q ∧ AllRep c (2*q-1)) := by
  induction a with
  | zero => exact (h0 h).elim
  | succ a ih =>
    obtain ⟨k, hs, hr⟩ := (residual_succ hc hq hqc).mp h
    have hhi := two_options hsize (show 0 ≤ 1 by decide) hs
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rcases ih hr with hy | ⟨hle, hboth⟩
      · exact Or.inl hy
      · exact Or.inr ⟨by omega, hboth⟩
    · have ha : a ≠ 0 := by rintro rfl; exact h1 hr
      exact Or.inr ⟨by omega, by simpa [step_zero] using hs, from_one hc hq hqc hsize h1 hr⟩
    · exact Or.inl (by simpa only [step_zero, mul_comm q] using hs)

lemma five_represented (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c) (ha : 0 < a)
    (h2 : Residual q c 0 2)
    (h : AllRep c (2*q) ∨ (2 ≤ a ∧ AllRep c q ∧ AllRep c (2*q-1))) :
    Rep (q^a*c) (q^a*c) := by
  rcases h with hy | ⟨hle, hy, hz⟩
  · apply lift_rep_pow hq ha
    apply residual_zero.mp
    exact (residual_succ hc hq hqc).mpr ⟨2, step_zero.mpr (by rw [mul_comm q]; exact hy), h2⟩
  · apply lift_rep_pow hq hle
    apply residual_zero.mp
    apply (residual_succ hc hq hqc).mpr
    refine ⟨1, step_zero.mpr (by simpa using hy), ?_⟩
    exact (residual_succ hc hq hqc).mpr ⟨2, (step_one_two hq).mpr hz, h2⟩

/-- The target 2q decides the first power. From the second power onward the
additional obstruction is that both q and 2q−1 can be formed. -/
theorem five_test (ho : Odd c) (hw : Weird c) (h7 : 7 ∣ c) (he : σ c = 2*c + 5)
    (hq : q.Prime) (hqc : ¬q ∣ c) (hsize : σ c < 3*q) (ha : 0 < a) :
    Weird (q^a*c) ↔ ¬AllRep c (2*q) ∧ (2 ≤ a → ¬AllRep c q ∨ ¬AllRep c (2*q-1)) := by
  have hcodd := Nat.odd_iff.mp ho
  have hc : 0 < c := by omega
  have hsize' : σ c + 1 < 3*q := by
    have hqodd := hq.eq_two_or_odd
    rcases hqodd with rfl | hqo
    · omega
    · omega
  obtain ⟨h0, h1, h2⟩ := base_carries (q := q) ho hw h7 he
  constructor
  · intro w
    refine ⟨fun hy => w.2 (five_represented hc hq hqc ha h2 (.inl hy)), ?_⟩
    intro hle
    by_cases hy : AllRep c q
    · exact Or.inr (fun hz => w.2 (five_represented hc hq hqc ha h2 (.inr ⟨hle, hy, hz⟩)))
    · exact Or.inl hy
  · rintro ⟨hno, hex⟩
    refine ⟨lift_abundant hc hw.1 (Nat.pow_pos hq.pos), ?_⟩
    intro hr
    rcases five_path hc hq hqc hsize' h0 h1 (residual_zero.mpr hr) with h | ⟨hle, hy, hz⟩
    · exact hno h
    · exact (hex hle).elim (fun h => h hy) (fun h => h hz)

end WeirdSquares

namespace WeirdSquares

/-- A strict change at the bound. The path 0,1,2 uses the digits 7,13,8. -/
theorem switch_at_two : Cap 7 10 = 2 ∧ Weird (7*10) ∧
    ∀ a : ℕ, 2 ≤ a → ¬Weird (7^a*10) := by
  refine ⟨by decide, ?_, ?_⟩
  · apply weird_of_missing (by decide : 0 < 4) (by decide)
    apply exclude {1,2} _ (by decide)
    intro d hd hle
    have h₃ : d ≠ 3 := fun h => (show ¬3 ∣ 7*10 by decide) (h ▸ hd)
    have h₄ : d ≠ 4 := fun h => (show ¬4 ∣ 7*10 by decide) (h ▸ hd)
    have h₀ : d ≠ 0 := fun h => (show ¬0 ∣ 7*10 by decide) (h ▸ hd)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro a ha hw
    apply hw.2
    apply lift_rep_pow (by decide : Nat.Prime 7) ha
    exact ⟨{2,5,7,14,70,49,98,245}, by decide, by decide⟩

end WeirdSquares


end LeanProofs.OCP.Erdos470ICarries
