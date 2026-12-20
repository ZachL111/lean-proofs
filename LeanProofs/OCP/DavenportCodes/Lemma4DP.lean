import LeanProofs.OCP.DavenportCodes.Lemma4Check
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset

theorem force_eq (v : ℕ) (k : ℕ → ℕ) : force v k = k v := by
  cases v <;> rfl

theorem rsum_eq (f : ℕ → ℕ) (n : ℕ) : rsum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem rall_iff (f : ℕ → Bool) (n : ℕ) : rall f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [rall]
  | succ n ih =>
    change (rall f n && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- The digit of `a` at position `l` (base 3). -/
def d3 (a l : ℕ) : ℕ := a / 3 ^ l % 3

theorem d3_lt (a l : ℕ) : d3 a l < 3 := Nat.mod_lt _ (by norm_num)

theorem d3_add_low {k a u l : ℕ} (ha : a < 3 ^ k) (hl : l < k) : d3 (3 ^ k * u + a) l = d3 a l := by
  unfold d3
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hl
  rw [show 3 ^ (l + c + 1) * u + a = a + 3 ^ l * (3 * (3 ^ c * u)) by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

theorem d3_add_top {k a u : ℕ} (ha : a < 3 ^ k) (hu : u < 3) : d3 (3 ^ k * u + a) k = u := by
  unfold d3
  rw [show 3 ^ k * u + a = a + 3 ^ k * u by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha, zero_add, Nat.mod_eq_of_lt hu]

theorem sum_range_three_mul (N : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ range (3 * N), f a = ∑ u ∈ range 3, ∑ a ∈ range N, f (N * u + a) := by
  rw [show 3 * N = N + N + N by ring, sum_range_add, sum_range_add]
  simp [sum_range_succ, mul_two, add_assoc]

theorem nz_zero : nz 0 = 0 := rfl

/-- The step of the enumeration, without `force`. -/
theorem step_eq (k M S s : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (u : ℕ) :
    step k M S s f u = f (M + wl k u) (S + fl k u) (s + nz u) := by
  simp only [step, force_eq]; rfl

theorem node_succ (k M S s : ℕ) :
    node (k + 1) M S s = ∑ u ∈ range 3, node k (M + wl k u) (S + fl k u) (s + nz u) := by
  show Nat.add (step k M S s (node k) 0) (Nat.add (step k M S s (node k) 1) (step k M S s (node k) 2)) = _
  simp only [Nat.add_eq, step_eq, sum_range_succ, sum_range_zero, zero_add, add_assoc]

/-- `node k M S s` sums the leaves over all digit strings `a < 3^k`. -/
theorem node_eq : ∀ (k M S s : ℕ), node k M S s =
    ∑ a ∈ range (3 ^ k), leaf (M + ∑ l ∈ range k, wl l (d3 a l)) (S + ∑ l ∈ range k, fl l (d3 a l))
      (s + ∑ l ∈ range k, nz (d3 a l))
  | 0, M, S, s => by simp [node]
  | k + 1, M, S, s => by
    rw [node_succ, pow_succ, mul_comm (3 ^ k) 3, sum_range_three_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    rw [node_eq k]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    simp only [sum_range_succ, d3_add_top ha hu]
    have e : ∀ g : ℕ → ℕ → ℕ, ∑ l ∈ range k, g l (d3 (3 ^ k * u + a) l) = ∑ l ∈ range k, g l (d3 a l) :=
      fun g => sum_congr rfl fun l hl => by rw [d3_add_low ha (mem_range.mp hl)]
    rw [e wl, e fl, e (fun _ u => nz u)]
    congr 1 <;> ring

/-- Base-`B` digits of a packed sum. -/
theorem pack_lt (B : ℕ) (c : ℕ → ℕ) (hc : ∀ x, c x < B) : ∀ n, ∑ x ∈ range n, c x * B ^ x < B ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, pow_succ]
    have := pack_lt B c hc n
    have h2 : c n * B ^ n ≤ (B - 1) * B ^ n := Nat.mul_le_mul_right _ (by have := hc n; omega)
    have hB : 1 ≤ B := by have := hc 0; omega
    calc ∑ x ∈ range n, c x * B ^ x + c n * B ^ n < B ^ n + (B - 1) * B ^ n := by omega
      _ = B ^ n * B := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
        simp; ring

theorem digit_pack (B : ℕ) (c : ℕ → ℕ) (hc : ∀ x, c x < B) :
    ∀ n y, y < n → (∑ x ∈ range n, c x * B ^ x) / B ^ y % B = c y
  | 0, y, h => absurd h (Nat.not_lt_zero _)
  | n + 1, y, h => by
    have hB : 0 < B := by have := hc 0; omega
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_lt h
      rw [show c n * B ^ n = B ^ y * (B * (c n * B ^ c')) by rw [hc']; ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, digit_pack B c hc n y h]
    · rw [show c y * B ^ y = B ^ y * c y by ring, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (pack_lt B c hc y), zero_add, Nat.mod_eq_of_lt (hc y)]

theorem dig5_eq (M x : ℕ) : dig5 M x = M / 32 ^ x % 32 := by
  unfold dig5
  change (M >>> (5 * x)) &&& (2 ^ 5 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]; rfl

end LeanProofs.OCP.DavenportCodes.L4
