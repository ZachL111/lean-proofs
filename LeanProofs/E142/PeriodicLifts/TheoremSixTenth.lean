import LeanProofs.E142.PeriodicLifts.TheoremSix

/-!
# periodic-lifts, Theorem 6, second assertion: `1/10` is admissible at `(k, 4)` for `k ≥ 14`

The paper: "take `[0,1/10)` and `r = 2`. The entries of `(E+1)Δ⁵x` are integers. The coefficients
`(-1,4,-5,0,5,-4,1)` give absolute value below one, so the entries vanish. Thus `(E²-1)Δ⁴x = 0`, and the same
decomposition and bin argument apply since `K(4,2) = 14`."

`decomp_of_periodic` is the last part of the proof of Lemma 4(a) (from "`(E^p - 1)Δ^D x = 0`" to the
decomposition), taken out of `Decomp.lean` as a lemma; `decomp_tenth` supplies its hypothesis with `p = 2`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset

theorem decomp_of_periodic {D r p k : ℕ} {x : ℕ → ℝ} (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (hyper : ∀ i, i + p + D < k → (fwdDiff 1)^[D] x (i + p) = (fwdDiff 1)^[D] x i) :
    HasDecomposition k D r x := by
  set y := (fwdDiff 1)^[D] x with hy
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

theorem fwdDiff_iter_five_apply (x : ℕ → ℝ) (i : ℕ) :
    (fwdDiff 1)^[5] x i = x (i + 5) - 5 * x (i + 4) + 10 * x (i + 3) - 10 * x (i + 2) + 5 * x (i + 1) - x i := by
  rw [fwdDiff_iter_apply_eq_sum]
  simp [Finset.sum_range_succ, Nat.choose]
  ring

theorem decomp_tenth {k : ℕ} (hk : 14 ≤ k) {x : ℕ → ℝ} (hx : CircleDegLE k 4 x)
    (hb : ∀ i < k, 0 ≤ x i ∧ x i < 1 / 10) : HasDecomposition k 4 2 x := by
  refine decomp_of_periodic (p := 2) (by norm_num) le_rfl fun i hi => ?_
  -- `Δ⁵ x` is integral, of absolute value `< 16/10`, and `(E+1)Δ⁵ x = 0`
  have hT : ∀ j, j + 5 < k → ∃ z : ℤ, (fwdDiff 1)^[5] x j = z := fun j hj => hx j (by omega)
  obtain ⟨z0, hz0⟩ := hT i (by omega)
  obtain ⟨z1, hz1⟩ := hT (i + 1) (by omega)
  rw [fwdDiff_iter_five_apply] at hz0 hz1
  have b := fun j (hj : j ≤ 6) => hb (i + j) (by omega)
  obtain ⟨a0, c0⟩ := b 0 (by norm_num); obtain ⟨a1, c1⟩ := b 1 (by norm_num)
  obtain ⟨a2, c2⟩ := b 2 (by norm_num); obtain ⟨a3, c3⟩ := b 3 (by norm_num)
  obtain ⟨a4, c4⟩ := b 4 (by norm_num); obtain ⟨a5, c5⟩ := b 5 (by norm_num)
  obtain ⟨a6, c6⟩ := b 6 (by norm_num)
  simp only [add_zero] at a0 c0
  rw [show i + 1 + 5 = i + 6 by ring, show i + 1 + 4 = i + 5 by ring, show i + 1 + 3 = i + 4 by ring,
    show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at hz1
  have hsum : z0 + z1 = 0 := by
    have h1 : ((z0 + z1 : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h2 : (-1 : ℝ) < ((z0 + z1 : ℤ) : ℝ) := by push_cast; linarith
    have h1' : z0 + z1 < 1 := by exact_mod_cast h1
    have h2' : -1 < z0 + z1 := by exact_mod_cast h2
    omega
  -- `Δ⁴ x (i+2) - Δ⁴ x i = Δ⁵ x (i+1) + Δ⁵ x i = 0`
  have e1 : (fwdDiff 1)^[4] x (i + 1) - (fwdDiff 1)^[4] x i = (fwdDiff 1)^[5] x i := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply']; rfl
  have e2 : (fwdDiff 1)^[4] x (i + 2) - (fwdDiff 1)^[4] x (i + 1) = (fwdDiff 1)^[5] x (i + 1) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply']; rfl
  rw [fwdDiff_iter_five_apply] at e1 e2
  rw [show i + 1 + 5 = i + 6 by ring, show i + 1 + 4 = i + 5 by ring, show i + 1 + 3 = i + 4 by ring,
    show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at e2
  have : ((z0 + z1 : ℤ) : ℝ) = 0 := by rw [hsum]; simp
  push_cast at this
  linarith

/-- **Theorem 6**, second assertion. -/
theorem theorem_6_tenth {k : ℕ} (hk : 14 ≤ k) : AdmissibleWith k 4 (Mr 4 2) (1 / 10) :=
  admissible_of_decomp (D := 4) (r := 2) (by norm_num) (by norm_num)
    (by rw [show KDr 4 2 = 14 by decide]; exact hk) (by norm_num) (by norm_num)
    fun x hx hb => decomp_tenth hk hx hb

/-- **Theorem 6** (thm:general). -/
theorem theorem_6 : Theorem_6 :=
  ⟨fun _ _ _ hD hr hk => ⟨_, theorem_6_main hD hr hk⟩, fun _ hk => ⟨_, theorem_6_tenth hk⟩⟩

end LeanProofs.E142.PeriodicLifts
