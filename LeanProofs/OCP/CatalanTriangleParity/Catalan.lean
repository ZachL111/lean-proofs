import LeanProofs.OCP.CatalanTriangleParity.Chain
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
Copied from open-conjectures-public problems/catalan-triangle-parity/lean/CatParity/Catalan.lean at commit
ba5d7c6 (namespace and imports changed only).

# The Catalan triangle and its power sums

`catB n k = (k / n) * C(2n, n-k)`, an integer for `1 ≤ k ≤ n`, and
`catSum m p n = ∑_{k=1}^{n} k^m * catB n k ^ p`.
-/

namespace LeanProofs.OCP.CatalanTriangleParity
open Finset

/-- The Catalan triangle entry `B_{n,k} = (k/n) C(2n, n-k)` (exact division, see `n_mul_catB`). -/
def catB (n k : ℕ) : ℕ := k * (2 * n).choose (n - k) / n

/-- `∑_{k=1}^{n} k^m B_{n,k}^p`. -/
def catSum (m p n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, (k : ℤ) ^ m * (catB n k : ℤ) ^ p

lemma dvd_catB (n k : ℕ) (hk : k ≤ n) : n ∣ k * (2 * n).choose (n - k) := by
  rcases Nat.eq_zero_or_pos (n - k) with h0 | hpos
  · rw [h0, Nat.choose_zero_right, mul_one]
    exact ⟨1, by omega⟩
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hpos
    rw [hi]
    have E := Nat.add_one_mul_choose_eq (2 * n - 1) i
    rw [show 2 * n - 1 + 1 = 2 * n by omega] at E
    -- E : 2n * C(2n-1, i) = C(2n, i+1) * (i+1)
    have h : k * (2 * n).choose (1 + i) + n * (2 * (2 * n - 1).choose i)
        = n * (2 * n).choose (1 + i) := by
      rw [show 1 + i = i + 1 by omega]
      have : k + (i + 1) = n := by omega
      calc k * (2 * n).choose (i + 1) + n * (2 * (2 * n - 1).choose i)
          = k * (2 * n).choose (i + 1) + (2 * n) * (2 * n - 1).choose i := by ring
        _ = k * (2 * n).choose (i + 1) + (2 * n).choose (i + 1) * (i + 1) := by rw [E]
        _ = (k + (i + 1)) * (2 * n).choose (i + 1) := by ring
        _ = n * (2 * n).choose (i + 1) := by rw [this]
    have hd : n ∣ k * (2 * n).choose (1 + i) + n * (2 * (2 * n - 1).choose i) :=
      h ▸ dvd_mul_right n _
    exact (Nat.dvd_add_left (dvd_mul_right n _)).mp hd

lemma n_mul_catB (n k : ℕ) (hk : k ≤ n) : n * catB n k = k * (2 * n).choose (n - k) :=
  Nat.mul_div_cancel' (dvd_catB n k hk)

/-- `C(2n, n) = 2 C(2n-1, n)` for `n ≥ 1`. -/
lemma central_eq_two_mul (n : ℕ) (hn : 1 ≤ n) :
    (2 * n).choose n = 2 * (2 * n - 1).choose n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * (1 + m) = (2 * m + 1) + 1 by ring, show 1 + m = m + 1 by ring,
    Nat.choose_succ_succ', show 2 * m + 1 + 1 - 1 = 2 * m + 1 by omega,
    Nat.choose_symm_half m]
  ring

lemma sum_Icc_eq (n : ℕ) (g : ℕ → ℤ) (h0 : g 0 = 0) :
    ∑ k ∈ Icc 1 n, g k = ∑ k ∈ range (n + 1), g k := by
  rw [sum_range_succ', h0, add_zero, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  refine sum_congr (by simp) (fun k _ => by rw [add_comm])

/-- The chain identity for the Catalan triangle: for `m + p` odd and `p ≥ 2`,
`2 n^p ∑ k^m B_{n,k}^p = C(2n, n) G_{p-2}(n)` with `R = (m + p - 1) / 2`. -/
theorem chain_catalan (m p n : ℕ) (hp : 2 ≤ p) (hmp : (m + p) % 2 = 1) :
    2 * (n : ℤ) ^ p * catSum m p n
      = (((2 * n).choose n : ℕ) : ℤ) * Gch ((m + p - 1) / 2) n (p - 2) n := by
  have hT := Tsum_eq ((m + p - 1) / 2) n (p - 2)
  rw [show p - 2 + 2 = p by omega] at hT
  rw [← hT]
  have hR : 2 * ((m + p - 1) / 2) + 1 = m + p := by omega
  unfold Tsum catSum
  rw [hR, mul_assoc, mul_sum]
  congr 1
  rw [sum_Icc_eq n _ (by simp [catB]; omega)]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h := congrArg (fun x : ℕ => (x : ℤ)) (n_mul_catB n k hk')
  push_cast at h ⊢
  rw [pow_add]
  calc (n : ℤ) ^ p * ((k : ℤ) ^ m * (catB n k : ℤ) ^ p)
      = (k : ℤ) ^ m * ((n : ℤ) * (catB n k : ℤ)) ^ p := by ring
    _ = _ := by rw [h]; ring

end LeanProofs.OCP.CatalanTriangleParity
