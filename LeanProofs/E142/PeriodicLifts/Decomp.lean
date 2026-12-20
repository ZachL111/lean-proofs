import LeanProofs.E142.PeriodicLifts.Periodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# periodic-lifts, Lemma 4 (lem:period, "Decomposition")

(a) Route: `t = Δ^D x_0`; Dirichlet gives `1 ≤ p ≤ r` and `j` with `|p t - j| ≤ 1/(r+1)` (the shortest-gap
principle); `w_i = Δ^{D-1}x_{i+p} - Δ^{D-1}x_i ≡ p t (mod 1)` and `|w_i| < 2^{D-1} · r/((r+1)2^{D-1})`, so
`w_i = p t - j` and `Δ^D x` is `p`-periodic, as in the paper. The decomposition is then built directly instead of
by the paper's dimension count: `Δ^D x = c + v` with `v` mean-zero `p`-periodic, `u` = the iterated mean-zero
antidifference of `v`, and `x - u` has constant `D`-th difference, hence is a polynomial of degree `≤ D`.
(b) As in the paper: `Δ^{D+1} u = Δ^{D+1} x` is integral; mean-zero periodic `v` with integral `Δv` has `p v`
integral; iterate `D` times.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem fwdDiff_iter_succ_apply' (z : ℕ → ℝ) (n i : ℕ) :
    (fwdDiff 1)^[n + 1] z i = (fwdDiff 1)^[n] z (i + 1) - (fwdDiff 1)^[n] z i := by
  rw [Function.iterate_succ_apply']; rfl

/-- Lemma 4 (b). -/
theorem lemma_4b {D r k : ℕ} {x : ℕ → ℝ} {P : ℝ[X]} {p : ℕ} {u : ℕ → ℝ} (hk : D + r + 1 ≤ k)
    (hx : CircleDegLE k D x) (hP : P.natDegree ≤ D) (hu : IsPeriodicPart r p u)
    (hxu : ∀ i < k, x i = P.eval (i : ℝ) + u i) (i : ℕ) : ∃ z : ℤ, (Mr D r : ℝ) * (u i - u 0) = z := by
  obtain ⟨hp1, hpr, hper, h0⟩ := hu
  have hper' : Periodic p u := hper
  -- `Δ^{D+1} u` is integral
  have hint0 : ∀ i, ∃ z : ℤ, (fwdDiff 1)^[D + 1] u i = z := by
    intro i
    rw [(hper'.fwdDiff_iter (D + 1)).mod i]
    have hi : i % p + D + 1 < k := by have := Nat.mod_lt i (show 0 < p by omega); omega
    obtain ⟨z, hz⟩ := hx (i % p) hi
    refine ⟨z, ?_⟩
    rw [← hz, fwdDiff_iter_congr (x := x) (y := (fun j : ℕ => P.eval (j : ℝ)) + u)
      (fun j hj => by rw [hxu _ (by omega)]; rfl), fwdDiff_iter_add, Pi.add_apply,
      fwdDiff_iter_poly_eval (by omega), zero_add]
  -- iterate: `p^t Δ^{D+1-t} u` is integral
  have step : ∀ t, t ≤ D → ∀ i, ∃ z : ℤ, (p : ℝ) ^ t * (fwdDiff 1)^[D + 1 - t] u i = z := by
    intro t
    induction t with
    | zero => intro _ i; simpa using hint0 i
    | succ t ih =>
      intro ht i
      set s := D - (t + 1)
      have hs : D + 1 - t = s + 1 + 1 := by omega
      have hs' : D + 1 - (t + 1) = s + 1 := by omega
      set v : ℕ → ℝ := fun j => (p : ℝ) ^ t * (fwdDiff 1)^[s + 1] u j
      have hvper : Periodic p v := fun j => by simp only [v, hper'.fwdDiff_iter (s + 1) j]
      have hv0 : ∑ l ∈ range p, v l = 0 := by
        simp only [v, ← Finset.mul_sum]
        have := (hper'.fwdDiff_iter s).sum_fwdDiff
        simp only [← Function.iterate_succ_apply' (fwdDiff 1)] at this
        rw [this, mul_zero]
      have hvd : ∀ j, ∃ z : ℤ, fwdDiff 1 v j = z := by
        intro j
        obtain ⟨z, hz⟩ := ih (by omega) j
        refine ⟨z, ?_⟩
        rw [← hz, hs]
        simp only [v, fwdDiff, Function.iterate_succ_apply' (fwdDiff 1) (s + 1)]
        ring
      obtain ⟨z, hz⟩ := int_mul_of_int_diff hvper hv0 hvd i
      refine ⟨z, ?_⟩
      rw [← hz, hs']
      simp only [v]; ring
  -- conclusion
  have hD : ∀ i, ∃ z : ℤ, (p : ℝ) ^ D * fwdDiff 1 u i = z := by
    intro i
    obtain ⟨z, hz⟩ := step D le_rfl i
    exact ⟨z, by rw [← hz, show D + 1 - D = 1 by omega]; rfl⟩
  choose f hf using hD
  have hpD : ∃ z : ℤ, (p : ℝ) ^ D * (u i - u 0) = z := by
    refine ⟨∑ l ∈ range i, f l, ?_⟩
    rw [sub_zero_eq_sum, Finset.mul_sum]; push_cast
    exact Finset.sum_congr rfl fun l _ => hf l
  obtain ⟨z, hz⟩ := hpD
  have hdvd : p ∣ (Finset.Icc 1 r).lcm id := Finset.dvd_lcm (Finset.mem_Icc.2 ⟨hp1, hpr⟩)
  obtain ⟨cc, hcc⟩ := hdvd
  refine ⟨cc ^ D * z, ?_⟩
  simp only [Mr, hcc]
  push_cast
  rw [mul_pow, mul_comm ((p : ℝ) ^ D), mul_assoc, hz]

/-- `|Δ^n x_m| < 2^{n-1} c` for `n ≥ 1` when the entries used lie in `[0, c)`. -/
theorem abs_fwdDiff_iter_lt {x : ℕ → ℝ} {c : ℝ} :
    ∀ n m : ℕ, 1 ≤ n → (∀ j ≤ n, 0 ≤ x (m + j) ∧ x (m + j) < c) →
      |(fwdDiff 1)^[n] x m| < 2 ^ (n - 1) * c := by
  intro n
  induction n with
  | zero => intro m h; omega
  | succ n ih =>
    intro m _ hx
    rw [fwdDiff_iter_succ_apply']
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Function.iterate_zero, id, zero_add]
      have h0 := hx 0 (by omega); have h1 := hx 1 (by omega)
      rw [add_zero] at h0
      rw [show (2 : ℝ) ^ (1 - 1) = 1 by norm_num, one_mul]
      rw [abs_lt]; constructor <;> linarith
    · have h1 := ih (m + 1) hn (fun j hj => by rw [add_assoc, add_comm 1 j]; exact hx (j + 1) (by omega))
      have h2 := ih m hn (fun j hj => hx j (by omega))
      have : (2 : ℝ) ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; ring
      rw [this]
      rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith

/-- `a` is an integer. -/
def IsInt (a : ℝ) : Prop := ∃ z : ℤ, a = z

theorem IsInt.add {a b : ℝ} (ha : IsInt a) (hb : IsInt b) : IsInt (a + b) := by
  obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z + w, by push_cast; ring⟩

theorem IsInt.sub {a b : ℝ} (ha : IsInt a) (hb : IsInt b) : IsInt (a - b) := by
  obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z - w, by push_cast; ring⟩

theorem isInt_sum {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ l ∈ s, IsInt (f l)) : IsInt (∑ l ∈ s, f l) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem IsInt.eq_zero {a : ℝ} (ha : IsInt a) (h : |a| < 1) : a = 0 := by
  obtain ⟨z, rfl⟩ := ha
  have : |z| < 1 := by exact_mod_cast h
  rw [Int.abs_lt_one_iff.1 this]; simp

/-- Lemma 4 (a). -/
theorem lemma_4a {D r k : ℕ} {x : ℕ → ℝ} (hD : 1 ≤ D) (hr : 1 ≤ r) (hk : D + r + 1 ≤ k)
    (hx : CircleDegLE k D x) (hb : ∀ i < k, 0 ≤ x i ∧ x i < (r : ℝ) / ((r + 1) * 2 ^ (D - 1))) :
    HasDecomposition k D r x := by
  set c : ℝ := (r : ℝ) / ((r + 1) * 2 ^ (D - 1)) with hc
  set y := (fwdDiff 1)^[D] x with hy
  set t := y 0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- `y m - t` is an integer for `m + D < k`
  have hyt : ∀ m, m + D < k → IsInt (y m - t) := by
    intro m hm
    simp only [t]; rw [sub_zero_eq_sum]
    refine isInt_sum fun l hl => ?_
    have := Finset.mem_range.1 hl
    obtain ⟨z, hz⟩ := hx l (by omega)
    exact ⟨z, by rw [← hz, hy, Function.iterate_succ_apply']⟩
  -- Dirichlet
  obtain ⟨j, kk, hkk0, hkkr, hjk⟩ := Real.exists_int_int_abs_mul_sub_le t (n := r) hr
  set p := kk.toNat
  have hp1 : 1 ≤ p := by omega
  have hpr : p ≤ r := by omega
  have hpk : (p : ℝ) = kk := by simp only [p]; exact_mod_cast Int.toNat_of_nonneg hkk0.le
  -- `w_i = p t - j`
  set S := (fwdDiff 1)^[D - 1] x with hS
  have hSy : ∀ m, S (m + 1) - S m = y m := by
    intro m
    simp only [hS, hy]
    conv_rhs => rw [show D = (D - 1) + 1 by omega]
    rw [fwdDiff_iter_succ_apply']
  have hbound : ∀ m, m + D - 1 < k → (D = 1 → 0 ≤ S m ∧ S m < c) ∧ (2 ≤ D → |S m| < 2 ^ (D - 2) * c) := by
    intro m hm
    constructor
    · intro hD1
      simp only [hS, hD1, Nat.sub_self, Function.iterate_zero, id]
      exact hb m (by omega)
    · intro hD2
      have := abs_fwdDiff_iter_lt (x := x) (c := c) (D - 1) m (by omega)
        (fun l hl => hb (m + l) (by omega))
      rwa [show D - 1 - 1 = D - 2 by omega] at this
  have hc2 : (2 : ℝ) ^ (D - 1) * c = r / (r + 1) := by
    simp only [hc]; field_simp
  have hw : ∀ i, i + p + D ≤ k → S (i + p) - S i = p * t - j := by
    intro i hi
    have hsum : S (i + p) - S i = ∑ l ∈ range p, y (i + l) := by
      have := Finset.sum_range_sub (fun l => S (i + l)) p
      simp only [add_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => by rw [← hSy, add_assoc]
    have hz : IsInt (S (i + p) - S i - (p * t - j)) := by
      have e : S (i + p) - S i - (p * t - j) = ∑ l ∈ range p, (y (i + l) - t) + j := by
        rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [e]
      exact (isInt_sum fun l hl => hyt (i + l) (by have := Finset.mem_range.1 hl; omega)).add ⟨j, rfl⟩
    have habs : |S (i + p) - S i| < r / (r + 1) := by
      rw [← hc2]
      rcases Nat.eq_or_lt_of_le hD with hD1 | hD2
      · have h1 := (hbound (i + p) (by omega)).1 hD1.symm
        have h2 := (hbound i (by omega)).1 hD1.symm
        rw [← hD1]; simp only [Nat.sub_self, pow_zero, one_mul]
        rw [abs_lt]; constructor <;> linarith
      · have h1 := (hbound (i + p) (by omega)).2 hD2
        have h2 := (hbound i (by omega)).2 hD2
        have : (2 : ℝ) ^ (D - 1) = 2 * 2 ^ (D - 2) := by
          rw [show D - 1 = (D - 2) + 1 by omega, pow_succ]; ring
        rw [this]
        rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
    have hsmall : |(p : ℝ) * t - j| ≤ 1 / (r + 1) := by rw [hpk]; exact hjk
    have := hz.eq_zero (by
      calc |S (i + p) - S i - (p * t - j)| ≤ |S (i + p) - S i| + |(p : ℝ) * t - j| := abs_sub _ _
        _ < r / (r + 1) + 1 / (r + 1) := by linarith
        _ = 1 := by field_simp)
    linarith
  -- `y` is `p`-periodic on its range
  have hyper : ∀ i, i + p + D < k → y (i + p) = y i := by
    intro i hi
    have h1 := hw (i + 1) (by omega)
    have h2 := hw i (by omega)
    have e1 := hSy (i + p); have e2 := hSy i
    rw [show i + 1 + p = i + p + 1 by ring] at h1
    linarith
  set yh : ℕ → ℝ := fun i => y (i % p)
  have hyhper : Periodic p yh := fun i => by simp only [yh, Nat.add_mod_right]
  have hyyh : ∀ m, m + D < k → y m = yh m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.lt_or_ge m p with hmp | hmp
      · simp only [yh, Nat.mod_eq_of_lt hmp]
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hmp
        rw [add_comm p m', hyper m' (by omega), ih m' (by omega) (by omega)]
        simp only [yh, Nat.add_mod_right]
  set cc : ℝ := (1 / (p : ℝ)) * ∑ l ∈ range p, yh l
  set v : ℕ → ℝ := fun i => yh i - cc
  have hvper : Periodic p v := fun i => by simp only [v, hyhper i]
  have hv0 : ∑ l ∈ range p, v l = 0 := by
    simp only [v, cc]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    field_simp; ring
  obtain ⟨huper, hu0, hudiff⟩ := exists_iter_antiDiff hp1 hvper hv0 D
  set u := (antiDiff p)^[D] v
  -- `x - u` has degree `≤ D`
  have hz : DegLE k D (x - u) := by
    intro i hi
    have hconst : ∀ m, m + D < k → (fwdDiff 1)^[D] (x - u) m = cc := by
      intro m hm
      rw [fwdDiff_iter_sub_apply, hudiff, ← hy, hyyh m hm]
      simp only [v]; ring
    rw [fwdDiff_iter_succ_apply', hconst (i + 1) (by omega), hconst i (by omega), sub_self]
  obtain ⟨P, hP, hPx⟩ := degLE_iff_exists_poly.1 hz
  refine ⟨P, hP, p, u, ⟨hp1, hpr, huper, hu0⟩, fun i hi => ?_⟩
  have := hPx i hi
  simp only [Pi.sub_apply] at this
  linarith

/-- **Lemma 4** (lem:period). -/
theorem lemma_4 : Lemma_4 :=
  ⟨fun _ _ _ _ hD hr hk hx hb => lemma_4a hD hr hk hx hb,
   fun _ _ _ _ _ _ _ _ _ hk hx hP hu hxu i => lemma_4b hk hx hP hu hxu i⟩

end LeanProofs.E142.PeriodicLifts
