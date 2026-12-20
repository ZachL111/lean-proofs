import LeanProofs.OCP.GjzGcdEqualities.Statements
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset


namespace LeanProofs.OCP.GjzGcdEqualities.Chain
open Finset

/-- `1/m!` for integers, with `1/m! = 0` for `m < 0`. -/
def ifac (m : ℤ) : ℚ := if 0 ≤ m then ((m.toNat).factorial : ℚ)⁻¹ else 0

lemma ifac_neg {m : ℤ} (h : m < 0) : ifac m = 0 := by simp [ifac, not_le.mpr h]

lemma ifac_nat (n : ℕ) : ifac n = ((n.factorial : ℕ) : ℚ)⁻¹ := by simp [ifac]

lemma ifac_of_nonneg {m : ℤ} (h : 0 ≤ m) : ifac m = ((m.toNat.factorial : ℕ) : ℚ)⁻¹ := by
  simp [ifac, h]

lemma choose_eq_ifac (a i : ℕ) : (a.choose i : ℚ) = a.factorial * ifac i * ifac ((a : ℤ) - i) := by
  by_cases h : i ≤ a
  · rw [Nat.cast_choose ℚ h, ifac_nat, show ((a : ℤ) - i) = ((a - i : ℕ) : ℤ) by omega, ifac_nat]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), ifac_neg (show (a : ℤ) - i < 0 by omega)]; simp

/-- Sums over the integer interval `[0, N]` are sums over `range (N+1)`. -/
lemma sum_Icc_zero (N : ℕ) (f : ℤ → ℚ) :
    ∑ i ∈ Icc (0 : ℤ) N, f i = ∑ i ∈ range (N + 1), f i := by
  refine sum_nbij' (fun i => i.toNat) (fun j => (j : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp at hi ⊢; omega
  · intro j hj; simp at hj ⊢; omega
  · intro i hi; simp at hi ⊢; omega
  · intro j _; simp
  · intro i hi; simp at hi; congr 1; omega

/-- Two sums agree when the summand's support lies in both index sets. -/
lemma sum_eq_of_support {A B : Finset ℤ} (g : ℤ → ℚ) (h : ∀ i, g i ≠ 0 → i ∈ A ∧ i ∈ B) :
    ∑ i ∈ A, g i = ∑ i ∈ B, g i := by
  have hA : ∑ i ∈ A ∩ B, g i = ∑ i ∈ A, g i :=
    sum_subset inter_subset_left fun i hiA hiAB => by
      by_contra hne; exact hiAB (mem_inter.mpr ⟨hiA, (h i hne).2⟩)
  have hB : ∑ i ∈ A ∩ B, g i = ∑ i ∈ B, g i :=
    sum_subset inter_subset_right fun i hiB hiAB => by
      by_contra hne; exact hiAB (mem_inter.mpr ⟨(h i hne).1, hiB⟩)
  rw [← hA, hB]

/-- Vandermonde's identity with integer lower indices, in terms of `ifac`. -/
lemma vandermonde_ifac (a c : ℕ) (n : ℤ) :
    ((a + c).factorial : ℚ) * ifac n * ifac ((a : ℤ) + c - n) =
      a.factorial * c.factorial * ∑ i ∈ Icc 0 n, ifac i * ifac (a - i) * ifac (n - i) * ifac (c - n + i) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [ifac_neg hn, Icc_eq_empty (by omega)]; simp
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h1 := choose_eq_ifac (a + c) N
  push_cast at h1
  rw [← h1, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_Icc_zero, mul_sum]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [choose_eq_ifac, choose_eq_ifac, show ((N - i : ℕ) : ℤ) = (N : ℤ) - i by omega,
    show (c : ℤ) - ((N : ℤ) - i) = c - N + i by ring]
  ring

/-- Lemma 5 (lem:vdm), for `z ≤ x`: with `D_w(k)⁻¹ = ifac (w-k) * ifac (w+k+b)`,
`(z+x+b)!/(D_z(k) D_x(k)) = Σ_{u=0}^{z} 1/((z-u)!(x-u)! D_u(k))`. -/
lemma lemma5 (b : ℕ) (hb : b ≤ 1) (z x : ℕ) (hzx : z ≤ x) (k : ℤ) :
    ((z + x + b).factorial : ℚ) * (ifac (z - k) * ifac (z + k + b)) * (ifac (x - k) * ifac (x + k + b)) =
      ∑ u ∈ range (z + 1), ifac (u - k) * ifac (u + k + b) * (ifac (z - u) * ifac (x - u)) := by
  -- the right side as an integer-indexed sum, shifted by `k`
  have hR : ∑ u ∈ range (z + 1), ifac (u - k) * ifac (u + k + b) * (ifac (z - u) * ifac (x - u)) =
      ∑ i ∈ Icc (-k) (z - k), ifac i * ifac (z - k - i) * ifac (x - k - i) * ifac (2 * k + b + i) := by
    have hs := sum_Icc_zero z (fun u : ℤ => ifac (u - k) * ifac (u + k + b) * (ifac (z - u) * ifac (x - u)))
    rw [← hs]
    refine sum_nbij' (fun u => u - k) (fun i => i + k) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp at hu ⊢; omega
    · intro i hi; simp at hi ⊢; omega
    · intro u _; simp
    · intro i _; simp
    · intro u _
      rw [show (z : ℤ) - k - (u - k) = z - u by ring, show (x : ℤ) - k - (u - k) = x - u by ring,
        show 2 * k + b + (u - k) = u + k + b by ring]
      ring
  rw [hR]
  rcases lt_or_ge ((z : ℤ) - k) 0 with ha | ha
  · rw [ifac_neg ha]
    simp only [zero_mul, mul_zero]
    symm
    refine sum_eq_zero fun i hi => ?_
    simp at hi
    rw [ifac_neg (show i < 0 by omega)]; simp
  rcases lt_or_ge ((x : ℤ) + k + b) 0 with hc | hc
  · rw [ifac_neg hc]
    simp only [mul_zero, zero_mul]
    symm
    refine sum_eq_zero fun i hi => ?_
    simp at hi
    rw [ifac_neg (show 2 * k + b + i < 0 by omega)]; simp
  obtain ⟨a, ha'⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨c, hc'⟩ := Int.eq_ofNat_of_zero_le hc
  have V := vandermonde_ifac a c (x - k)
  rw [show (a : ℤ) + c - (x - k) = z + k + b by omega, show a + c = z + x + b by omega] at V
  have e : ∑ i ∈ Icc 0 ((x : ℤ) - k), ifac i * ifac (a - i) * ifac (x - k - i) * ifac (c - (x - k) + i) =
      ∑ i ∈ Icc (-k) (z - k), ifac i * ifac (z - k - i) * ifac (x - k - i) * ifac (2 * k + b + i) := by
    rw [← ha', show (c : ℤ) = x + k + b from hc'.symm]
    have e2 : ∀ i : ℤ, (x : ℤ) + k + b - (x - k) + i = 2 * k + b + i := fun i => by ring
    simp_rw [e2]
    apply sum_eq_of_support
    intro i hi
    have h1 : 0 ≤ i := by by_contra h; exact hi (by rw [ifac_neg (by omega)]; simp)
    have h2 : 0 ≤ z - k - i := by by_contra h; exact hi (by rw [ifac_neg (show z - k - i < 0 by omega)]; simp)
    have h3 : 0 ≤ x - k - i := by by_contra h; exact hi (by rw [ifac_neg (show x - k - i < 0 by omega)]; simp)
    have h4 : 0 ≤ 2 * k + b + i := by
      by_contra h; exact hi (by rw [ifac_neg (show 2 * k + b + i < 0 by omega)]; simp)
    simp only [mem_Icc]; omega
  rw [e] at V
  have fa : ifac (z - k) = ((a.factorial : ℕ) : ℚ)⁻¹ := by rw [ha', ifac_nat]
  have fc : ifac (x + k + b) = ((c.factorial : ℕ) : ℚ)⁻¹ := by rw [hc', ifac_nat]
  have h1 : (a.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (c.factorial : ℚ) ≠ 0 := by positivity
  have hsum : ∑ i ∈ Icc (-k) (z - k), ifac i * ifac (z - k - i) * ifac (x - k - i) * ifac (2 * k + b + i) =
      ((z + x + b).factorial : ℚ) * ifac (x - k) * ifac (z + k + b) / (a.factorial * c.factorial) := by
    rw [V]; field_simp
  rw [fa, fc, hsum]
  field_simp

lemma ifac_pred (m : ℤ) : ifac (m - 1) = m * ifac m := by
  rcases lt_or_ge m 1 with h | h
  · rcases lt_or_ge m 0 with h' | h'
    · rw [ifac_neg (by omega), ifac_neg h']; simp
    · rw [ifac_neg (by omega), show m = 0 by omega]; simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 by omega)
    rw [hn, show m = ((n + 1 : ℕ) : ℤ) by push_cast; omega, ifac_nat, ifac_nat, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp

lemma neg_one_pow_natAbs (n : ℤ) (m : ℕ) (h : (n - m) % 2 = 0) :
    (-1 : ℚ) ^ n.natAbs = (-1) ^ m := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, Even.neg_one_pow]
    rw [Int.natAbs_even, Int.even_iff]; obtain ⟨r, hr⟩ := hm; omega
  · rw [hm.neg_one_pow, Odd.neg_one_pow]
    rw [← Nat.not_even_iff_odd, Int.natAbs_even, Int.even_iff]; obtain ⟨r, hr⟩ := hm; omega

/-- The symmetric sum split at zero. -/
lemma sum_Icc_symm (x : ℕ) (f : ℤ → ℚ) :
    ∑ k ∈ Icc (-(x : ℤ)) x, f k = ∑ k ∈ range (x + 1), f k + ∑ k ∈ range x, f (-((k : ℤ) + 1)) := by
  have hU : Icc (-(x : ℤ)) x = Icc (-(x : ℤ)) (-1) ∪ Icc 0 x := by ext k; simp; omega
  have hD : Disjoint (Icc (-(x : ℤ)) (-1)) (Icc 0 x) := by
    rw [disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  rw [hU, sum_union hD, sum_Icc_zero, add_comm]
  congr 1
  refine sum_nbij' (fun k => (-k - 1).toNat) (fun j => -((j : ℤ) + 1)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp at hk ⊢; omega
  · intro j hj; simp at hj ⊢; omega
  · intro k hk; simp at hk ⊢; omega
  · intro j _; simp
  · intro k hk; simp at hk; congr 1; omega

/-- Lemma 6 for `b = 0`: `Σ_k (-1)^k / ((u-k)!(u+k)!) = [u = 0]`. -/
lemma lemma6_zero (u x : ℕ) (hux : u ≤ x) :
    ∑ k ∈ Icc (-(x : ℤ)) x, (-1 : ℚ) ^ k.natAbs * (ifac (u - k) * ifac (u + k)) = if u = 0 then 1 else 0 := by
  have e1 : ∑ k ∈ Icc (-(x : ℤ)) x, (-1 : ℚ) ^ k.natAbs * (ifac (u - k) * ifac (u + k)) =
      ∑ k ∈ Icc (-(u : ℤ)) u, (-1 : ℚ) ^ k.natAbs * (ifac (u - k) * ifac (u + k)) := by
    apply sum_eq_of_support
    intro k hk
    have h1 : 0 ≤ (u : ℤ) - k := by by_contra h; exact hk (by rw [ifac_neg (by omega)]; simp)
    have h2 : 0 ≤ (u : ℤ) + k := by by_contra h; exact hk (by rw [ifac_neg (show (u : ℤ) + k < 0 by omega)]; simp)
    simp only [mem_Icc]; omega
  have e2 : ∑ k ∈ Icc (-(u : ℤ)) u, (-1 : ℚ) ^ k.natAbs * (ifac (u - k) * ifac (u + k)) =
      ∑ m ∈ Icc (0 : ℤ) (2 * u : ℕ), (-1 : ℚ) ^ (u - m).natAbs * (ifac m * ifac ((2 * u : ℕ) - m)) := by
    refine sum_nbij' (fun k => u - k) (fun m => u - m) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp at hk ⊢; omega
    · intro m hm; simp at hm ⊢; omega
    · intro k _; simp
    · intro m _; simp
    · intro k _
      simp only [sub_sub_cancel]
      congr 3; push_cast; ring
  rw [e1, e2, sum_Icc_zero]
  have e3 : ∀ m ∈ range (2 * u + 1), (-1 : ℚ) ^ ((u : ℤ) - (m : ℕ)).natAbs * (ifac (m : ℕ) * ifac ((2 * u : ℕ) - (m : ℕ))) =
      (-1) ^ u / ((2 * u).factorial : ℚ) * ((-1) ^ m * ((2 * u).choose m : ℚ)) := by
    intro m _
    rw [neg_one_pow_natAbs _ (u + m) (by omega), choose_eq_ifac, pow_add]
    have : ((2 * u).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl e3, ← mul_sum]
  have h := Int.alternating_sum_range_choose (n := 2 * u)
  have h' : ∑ m ∈ range (2 * u + 1), ((-1 : ℚ) ^ m * ((2 * u).choose m : ℚ)) =
      if 2 * u = 0 then 1 else 0 := by exact_mod_cast h
  rw [h']
  by_cases hu : u = 0
  · subst hu; simp
  · rw [if_neg (by omega), if_neg hu]; simp

/-- Lemma 6 for `b = 1`: `Σ_{k ≥ 0} (-1)^k (2k+1) / ((u-k)!(u+k+1)!) = [u = 0]`. -/
lemma lemma6_one (u x : ℕ) (hux : u ≤ x) :
    ∑ k ∈ Icc (0 : ℤ) x, (-1 : ℚ) ^ k.natAbs * (2 * k + 1) * (ifac (u - k) * ifac (u + k + 1)) =
      if u = 0 then 1 else 0 := by
  set A : ℤ → ℚ := fun k => ifac (u - k) * ifac (u + k)
  have tele : ∀ k : ℤ, (2 * k + 1 : ℚ) * (ifac (u - k) * ifac (u + k + 1)) = A k - A (k + 1) := by
    intro k
    simp only [A]
    rw [show (u : ℤ) - (k + 1) = (u - k) - 1 by ring, ifac_pred, show (u : ℤ) + k = (u + k + 1) - 1 by ring,
      ifac_pred, show (u : ℤ) + k + 1 - 1 + 1 = u + k + 1 by ring]
    push_cast; ring
  have hA : ∀ k : ℤ, A (-k) = A k := fun k => by
    simp only [A]; rw [show (u : ℤ) - -k = u + k by ring, show (u : ℤ) + -k = u - k by ring, mul_comm]
  have hAx : A ((x : ℤ) + 1) = 0 := by simp only [A]; rw [ifac_neg (by omega)]; simp
  rw [← lemma6_zero u x hux, sum_Icc_zero, sum_Icc_symm]
  simp_rw [mul_assoc, tele]
  change _ = ∑ k ∈ range (x + 1), (-1 : ℚ) ^ ((k : ℤ)).natAbs * A k +
    ∑ k ∈ range x, (-1 : ℚ) ^ (-((k : ℤ) + 1)).natAbs * A (-((k : ℤ) + 1))
  have hneg : ∀ k : ℕ, (-1 : ℚ) ^ (-((k : ℤ) + 1)).natAbs * A (-((k : ℤ) + 1)) =
      -((-1) ^ k * A ((k : ℤ) + 1)) := by
    intro k; rw [hA, show (-((k : ℤ) + 1)).natAbs = k + 1 by omega, pow_succ]; ring
  simp only [hneg, Int.natAbs_natCast, mul_sub, sum_sub_distrib, sum_neg_distrib]
  rw [sum_range_succ (fun k : ℕ => (-1 : ℚ) ^ k * A ((k : ℤ) + 1))]
  simp only [hAx, mul_zero, add_zero]
  ring

/-- The index sets `R_b` (truncated): `[-x, x]` for `b = 0` and `[0, x]` for `b = 1`. -/
def Kset (b x : ℕ) : Finset ℤ := if b = 0 then Icc (-(x : ℤ)) x else Icc 0 x

/-- `λ_k = (-1)^k` for `b = 0` and `(-1)^k (2k+1)` for `b = 1`. -/
def lam (b : ℕ) (k : ℤ) : ℚ := (-1 : ℚ) ^ k.natAbs * (2 * b * k + 1)

/-- `1 / D_w(k) = 1 / ((w-k)! (w+k+b)!)`. -/
def Dinv (b w : ℕ) (k : ℤ) : ℚ := ifac (w - k) * ifac (w + k + b)

lemma lemma6 (b : ℕ) (hb : b ≤ 1) (u x : ℕ) (hux : u ≤ x) :
    ∑ k ∈ Kset b x, lam b k * Dinv b u k = if u = 0 then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · rw [← lemma6_zero u x hux]; simp [Kset, lam, Dinv]
  · rw [← lemma6_one u x hux]; simp only [Kset, lam, Dinv]; simp

lemma expand (b : ℕ) (hb : b ≤ 1) (z x : ℕ) (hzx : z ≤ x) (e : ℕ) :
    ((z + x + b).factorial : ℚ) * ∑ k ∈ Kset b x, lam b k * Dinv b z k * Dinv b x k ^ (e + 1) =
      ∑ u ∈ range (z + 1), ifac ((z : ℤ) - u) * ifac ((x : ℤ) - u) *
        ∑ k ∈ Kset b x, lam b k * Dinv b u k * Dinv b x k ^ e := by
  rw [mul_sum]
  have h : ∀ k ∈ Kset b x, ((z + x + b).factorial : ℚ) * (lam b k * Dinv b z k * Dinv b x k ^ (e + 1)) =
      ∑ u ∈ range (z + 1), ifac ((z : ℤ) - u) * ifac ((x : ℤ) - u) * (lam b k * Dinv b u k * Dinv b x k ^ e) := by
    intro k _
    have L := lemma5 b hb z x hzx k
    have : ((z + x + b).factorial : ℚ) * (lam b k * Dinv b z k * Dinv b x k ^ (e + 1)) =
        lam b k * Dinv b x k ^ e * (((z + x + b).factorial : ℚ) * Dinv b z k * Dinv b x k) := by ring
    rw [this]
    simp only [Dinv] at L ⊢
    rw [L, mul_sum]
    refine sum_congr rfl fun u _ => by ring
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun u _ => by rw [mul_sum]

/-- The invariant of the proof of Proposition 7: `J_t(z)` is the chain sum from `z`. -/
theorem chain_formula (b : ℕ) (hb : b ≤ 1) (x : ℕ) (t : ℕ) : ∀ z, z ≤ x →
    (chainFrom x (2 * x + b) t z : ℚ) = (z.factorial : ℚ) * x.factorial * (z + x + b).factorial *
      ((2 * x + b).factorial : ℚ) ^ t * ∑ k ∈ Kset b x, lam b k * Dinv b z k * Dinv b x k ^ (t + 1) := by
  induction t with
  | zero =>
    intro z hz
    have E := expand b hb z x hz 0
    simp only [pow_zero, mul_one] at E
    simp only [chainFrom, Nat.cast_one, pow_zero, mul_one, zero_add]
    rw [mul_assoc, E]
    rw [sum_eq_single 0]
    · rw [lemma6 b hb 0 x (Nat.zero_le _)]
      simp only [CharP.cast_eq_zero, sub_zero, if_pos, mul_one]
      rw [ifac_nat, ifac_nat]
      have : (z.factorial : ℚ) ≠ 0 := by positivity
      have : (x.factorial : ℚ) ≠ 0 := by positivity
      field_simp
    · intro u hu hu0
      rw [lemma6 b hb u x (by simp at hu; omega), if_neg hu0]; simp
    · simp
  | succ t ih =>
    intro z hz
    have E := expand b hb z x hz (t + 1)
    simp only [chainFrom]
    push_cast
    have step : ∀ u ∈ range (z + 1), ((z.choose u : ℕ) : ℚ) * ((2 * x + b).choose (x - u) : ℕ) *
        (chainFrom x (2 * x + b) t u : ℚ) =
        (z.factorial : ℚ) * x.factorial * ((2 * x + b).factorial : ℚ) ^ (t + 1) *
          (ifac ((z : ℤ) - u) * ifac ((x : ℤ) - u) *
            ∑ k ∈ Kset b x, lam b k * Dinv b u k * Dinv b x k ^ (t + 1)) := by
      intro u hu
      rw [mem_range] at hu
      rw [ih u (by omega), choose_eq_ifac, choose_eq_ifac,
        show ((2 * x + b : ℕ) : ℤ) - ((x - u : ℕ) : ℤ) = ((u + x + b : ℕ) : ℤ) by push_cast; omega,
        show ((x - u : ℕ) : ℤ) = (x : ℤ) - u by omega, ifac_nat, ifac_nat]
      have : (u.factorial : ℚ) ≠ 0 := by positivity
      have : ((u + x + b).factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    rw [sum_congr rfl step, ← mul_sum, ← E]
    ring

lemma one_le_chainFrom (X Y t : ℕ) : 1 ≤ chainFrom X Y t X := by
  induction t with
  | zero => simp [chainFrom]
  | succ t ih =>
    simp only [chainFrom]
    calc 1 ≤ X.choose X * Y.choose (X - X) * chainFrom X Y t X := by simp [ih]
      _ ≤ _ := single_le_sum (f := fun w => X.choose w * Y.choose (X - w) * chainFrom X Y t w)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self X))

lemma Z_formula (b : ℕ) (hb : b ≤ 1) (x t : ℕ) :
    (Z t x (2 * x + b) : ℚ) = (x.factorial : ℚ) ^ 2 / (2 * x + b).factorial *
      ∑ k ∈ Kset b x, lam b k * (((2 * x + b).factorial : ℚ) * Dinv b x k) ^ (t + 2) := by
  unfold Z
  rw [chain_formula b hb x t x le_rfl]
  have hY : ((2 * x + b).factorial : ℚ) ≠ 0 := by positivity
  rw [show x + x + b = 2 * x + b by ring]
  have e : ∀ k, lam b k * (((2 * x + b).factorial : ℚ) * Dinv b x k) ^ (t + 2) =
      ((2 * x + b).factorial : ℚ) ^ (t + 2) * (lam b k * Dinv b x k * Dinv b x k ^ (t + 1)) := fun k => by ring
  simp_rw [e]
  rw [← mul_sum]
  field_simp
  ring

lemma prop7_zero (x s : ℕ) (hs : 2 ≤ s) :
    (Z (s - 2) x (2 * x) : ℚ) = (x.factorial ^ 2 : ℚ) / (2 * x).factorial *
      ∑ k ∈ Icc (-(x : ℤ)) x, (-1 : ℚ) ^ k.natAbs * (Nat.choose (2 * x) (x - k).toNat : ℚ) ^ s := by
  have h := Z_formula 0 (Nat.zero_le _) x (s - 2)
  rw [show s - 2 + 2 = s by omega, add_zero] at h
  rw [h]
  congr 1
  simp only [Kset, if_pos]
  refine sum_congr rfl fun k hk => ?_
  simp at hk
  simp only [lam, Dinv]
  rw [choose_eq_ifac, show (((x - k).toNat : ℕ) : ℤ) = x - k by omega,
    show ((2 * x : ℕ) : ℤ) - (x - k) = x + k + ((0 : ℕ) : ℤ) by push_cast; ring]
  simp [mul_assoc]

lemma prop7_one (x s : ℕ) (hs : 2 ≤ s) :
    (Z (s - 2) x (2 * x + 1) : ℚ) = (x.factorial ^ 2 : ℚ) / (2 * x + 1).factorial *
      ∑ k ∈ range (x + 1), (-1 : ℚ) ^ k * (2 * k + 1) * (Nat.choose (2 * x + 1) (x - k) : ℚ) ^ s := by
  have h := Z_formula 1 le_rfl x (s - 2)
  rw [show s - 2 + 2 = s by omega] at h
  rw [h]
  congr 1
  simp only [Kset, one_ne_zero, if_false]
  rw [sum_Icc_zero]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp only [lam, Dinv, Int.natAbs_natCast]
  rw [choose_eq_ifac, show ((x - k : ℕ) : ℤ) = x - k by omega,
    show ((2 * x + 1 : ℕ) : ℤ) - (x - k) = x + k + ((1 : ℕ) : ℤ) by push_cast; ring]
  push_cast
  ring

/-- `S_s(n)` written with `C(2n, n-k)` (reflection `k ↦ -k`). -/
lemma S_cast (s n : ℕ) :
    (S s n : ℚ) = ∑ k ∈ Icc (-(n : ℤ)) n, (-1 : ℚ) ^ k.natAbs * (Nat.choose (2 * n) (n - k).toNat : ℚ) ^ s := by
  unfold S
  push_cast
  refine sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp at hk ⊢; omega
  · intro k hk; simp at hk ⊢; omega
  · intro k _; simp
  · intro k _; simp
  · intro k _; simp [sub_eq_add_neg]

lemma prop7_S (n s : ℕ) (hs : 2 ≤ s) :
    S s n = (Nat.choose (2 * n) n : ℤ) * (Z (s - 2) n (2 * n) : ℤ) := by
  have h := prop7_zero n s hs
  rw [← S_cast] at h
  have hc : ((Nat.choose (2 * n) n : ℕ) : ℚ) = (2 * n).factorial / (n.factorial ^ 2 : ℚ) := by
    rw [Nat.cast_choose ℚ (by omega), show 2 * n - n = n by omega]; ring
  have : ((S s n : ℤ) : ℚ) = (((Nat.choose (2 * n) n : ℤ) * (Z (s - 2) n (2 * n) : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [hc, h]
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    have : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  exact_mod_cast this

theorem proposition_7 : Proposition_7 := by
  refine ⟨prop7_zero, prop7_one, fun n s hs => ?_⟩
  have hS := prop7_S n s hs
  have hC : (Nat.choose (2 * n) n : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hH : H s n = Z (s - 2) n (2 * n) := by
    unfold H; rw [hS, Int.mul_ediv_cancel_left _ hC]
  refine ⟨⟨_, hS⟩, hH, ?_⟩
  rw [hH]
  exact_mod_cast one_le_chainFrom n (2 * n) (s - 2)

end LeanProofs.OCP.GjzGcdEqualities.Chain
