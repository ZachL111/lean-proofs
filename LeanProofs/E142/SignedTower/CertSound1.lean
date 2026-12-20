import LeanProofs.E142.SignedTower.CertAll
import LeanProofs.E142.SignedTower.Interp
import LeanProofs.E142.SignedTower.Statements
import LeanProofs.E142.SignedTower.Geometry

/-!
# signed-tower: soundness of the integer checker, part 1 (primitive and the inactive test)

* the data facts in real form: prefix sums `pre0`, `pre1`, slopes `≤ maxd0` (row 0), slopes `< 2^48` (row 1),
  positivity; hence `fW` is continuous and positive on `I`, `fW 0` is `n · maxd0`-Lipschitz;
* `phiHat_sound`: `phiHat` is `2 n M²` times the real primitive of `fW i`;
* `testIn_sound`: a passed inactive test gives `5L/n² + λ f ≤ (T f)_i(z)` (inactive formula `Tin`).
-/

namespace LeanProofs.E142.SignedTower

open MeasureTheory

theorem fW_eq (i : Fin 2) : fW i = pl (fun j => (wit i j : ℝ)) := rfl

theorem wit_zero (j : ℕ) : wit 0 j = wit0 j := rfl
theorem wit_one (j : ℕ) : wit 1 j = wit1 j := rfl

theorem wit0_lt (j : ℕ) : wit0 j < 2 ^ 48 := Nat.mod_lt _ (by norm_num)
theorem wit1_lt (j : ℕ) : wit1 j < 2 ^ 48 := Nat.mod_lt _ (by norm_num)

theorem pre0_succ {k : ℕ} (hk : k < n) : pre0 (k + 1) = pre0 k + wit0 k + wit0 (k + 1) := by
  have := all_pre0 k (by simpa [n] using hk)
  simpa [chkPre0] using this

theorem pre1_succ {k : ℕ} (hk : k < n) : pre1 (k + 1) = pre1 k + wit1 k + wit1 (k + 1) := by
  have := all_pre1 k (by simpa [n] using hk)
  simpa [chkPre1] using this

theorem slope0 {k : ℕ} (hk : k < n) : |(wit0 (k + 1) : ℝ) - wit0 k| ≤ maxd0 := by
  have := all_slope k (by simpa [n] using hk)
  simp only [chkSlope, Bool.and_eq_true, Nat.ble_eq] at this
  have h1 : (wit0 (k + 1) : ℝ) ≤ wit0 k + maxd0 := by exact_mod_cast this.1
  have h2 : (wit0 k : ℝ) ≤ wit0 (k + 1) + maxd0 := by exact_mod_cast this.2
  rw [abs_le]; constructor <;> linarith

theorem wit_pos (i : Fin 2) {k : ℕ} (hk : k ≤ n) : 0 < wit i k := by
  have := all_pos k (by simp [n] at hk ⊢; omega)
  simp only [chkPos, Bool.and_eq_true, Nat.blt_eq] at this
  fin_cases i
  · exact this.1
  · exact this.2

theorem slope_any (i : Fin 2) (k : ℕ) : |(wit i (k + 1) : ℝ) - wit i k| ≤ 2 ^ 48 := by
  have h1 : (wit i (k + 1) : ℝ) < 2 ^ 48 := by
    fin_cases i
    · exact_mod_cast wit0_lt (k + 1)
    · exact_mod_cast wit1_lt (k + 1)
  have h2 : (wit i k : ℝ) < 2 ^ 48 := by
    fin_cases i
    · exact_mod_cast wit0_lt k
    · exact_mod_cast wit1_lt k
  rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (wit i k) : (0 : ℝ) ≤ _),
    (Nat.cast_nonneg (wit i (k + 1)) : (0 : ℝ) ≤ _)]

theorem fW_continuousOn (i : Fin 2) : ContinuousOn (fW i) I := by
  rw [fW_eq]; exact pl_continuousOn _ (fun k _ => slope_any i k)

theorem fW_pos (i : Fin 2) {z : ℝ} (hz : z ∈ I) : 0 < fW i z := by
  rw [fW_eq]; exact pl_pos _ (fun k hk => by exact_mod_cast wit_pos i hk) hz

/-- `f₀` is `L`-Lipschitz on `I` with `L = n · maxd0`. -/
theorem fW0_lip : ∀ x ∈ I, ∀ y ∈ I, |fW 0 x - fW 0 y| ≤ n * (maxd0 : ℝ) * |x - y| := by
  rw [fW_eq]; exact pl_lip _ (fun k hk => by simpa [wit_zero] using slope0 hk)

theorem fW_gridPt (i : Fin 2) {j : ℕ} (hj : j ≤ n) : fW i (gridPt j) = wit i j := by
  rw [fW_eq]
  rcases Nat.lt_or_ge j n with h | h
  · rw [pl_cell _ h le_rfl (gridPt_mono (Nat.le_succ j)), pos_gridPt]; simp
  · have hjn : j = n := le_antisymm hj h
    subst hjn
    have h1 : gridPt (n - 1) ≤ gridPt n := gridPt_mono (Nat.sub_le n 1)
    have h2 : gridPt n ≤ gridPt (n - 1 + 1) := by rw [show n - 1 + 1 = n by norm_num [n]]
    rw [pl_cell _ (by norm_num [n]) h1 h2, pos_gridPt, show n - 1 + 1 = n by norm_num [n]]
    push_cast [show (n - 1 : ℕ) = 31999 by norm_num [n]]
    rw [n_real]; ring

/-- The primitive in terms of `phiHat` (row `i`, prefix sums `P`). -/
theorem phiHat_sound (i : Fin 2) (P : ℕ → ℕ) (hP0 : P 0 = 0)
    (hP : ∀ k < n, P (k + 1) = P k + wit i k + wit i (k + 1)) {M N : ℕ} (hM : 0 < M) (hN : N ≤ n * M)
    {v : ℝ} (hv : (v + 3 / 8) * n * M = N) :
    ∫ x in (-3 / 8 : ℝ)..v, fW i x = (phiHat P (wit i) M N : ℝ) / (2 * n * M ^ 2) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hnr : (n : ℝ) = 32000 := n_real
  have hvI : v ∈ I := by
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) ≤ n * M := by exact_mod_cast hN
    rw [hnr] at h1 hv
    constructor <;> nlinarith
  set k := min 31999 (N / M) with hk
  have hkn : k < n := by simp only [hk, n]; omega
  have hkM : k * M ≤ N := by
    calc k * M ≤ N / M * M := Nat.mul_le_mul_right _ (min_le_right _ _)
      _ ≤ N := Nat.div_mul_le_self N M
  have hNk : N ≤ (k + 1) * M := by
    have h3 := Nat.lt_div_mul_add (a := N) hM
    rcases le_total (N / M) 31999 with h | h
    · have : k = N / M := by simp [hk, h]
      rw [this, add_mul, one_mul]; omega
    · have : k = 31999 := by simp [hk, h]
      rw [this]; simpa [n] using hN
  have hpos : (v + 3 / 8) * n = N / M := by field_simp; linarith
  have h1 : gridPt k ≤ v := by
    have e := pos_gridPt k
    have : (k : ℝ) * M ≤ N := by exact_mod_cast hkM
    have : (k : ℝ) ≤ N / M := by rw [le_div_iff₀ hMr]; exact this
    rw [hnr] at e hpos; nlinarith
  have h2 : v ≤ gridPt (k + 1) := by
    have e := pos_gridPt (k + 1)
    have : (N : ℝ) ≤ (k + 1) * M := by exact_mod_cast hNk
    have : (N : ℝ) / M ≤ k + 1 := by rw [div_le_iff₀ hMr]; exact this
    push_cast at e; rw [hnr] at e hpos; nlinarith
  rw [fW_eq, pl_integral (fun j => (wit i j : ℝ)) (fun j => (P j : ℝ)) (by simp [hP0])
    (fun k hk => by simp [hP k hk]) (by rw [← fW_eq]; exact fW_continuousOn i) hvI hkn h1 h2]
  unfold phiHat
  simp only []
  rw [← hk]
  have hth : ((N - k * M : ℕ) : ℝ) = N - k * M := by push_cast [hkM]; ring
  have hth2 : N - k * M ≤ 2 * M := by
    have : N - k * M ≤ M := by rw [add_mul, one_mul] at hNk; omega
    omega
  have h2M : ((2 * M - (N - k * M) : ℕ) : ℝ) = 2 * M - (N - k * M) := by
    push_cast [hth2, hkM]; ring
  push_cast [hth2, hkM]
  rw [hpos]
  field_simp
  ring

/-- The inactive expression of (11) for row `i` (as a function of `z`, without the cut). -/
noncomputable def Tin (i : Fin 2) (z : ℝ) : ℝ :=
  1 / (2 * w) * (∫ u in eA i z..eB i z, fW 0 u) + 1 / (4 * w) * (∫ u in eD i z..eE i z, fW 0 u)

/-- The allowance `5L/n²` with `L = n · maxd0`. -/
noncomputable def allow : ℝ := 5 * maxd0 / n

theorem fW0_intervalIntegrable {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (fW 0) volume a b :=
  ((fW_continuousOn 0).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

theorem integral_eq_phi (i : Fin 2) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∫ x in a..b, fW i x = (∫ x in (-3 / 8 : ℝ)..b, fW i x) - ∫ x in (-3 / 8 : ℝ)..a, fW i x := by
  have hint : ∀ x y, x ∈ I → y ∈ I → IntervalIntegrable (fW i) volume x y := fun x y hx hy =>
    ((fW_continuousOn i).mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  rw [intervalIntegral.integral_interval_sub_left (hint _ _ ⟨le_rfl, by norm_num⟩ hb)
    (hint _ _ ⟨le_rfl, by norm_num⟩ ha)]

theorem mem_I_of_pos {M N : ℕ} (hM : 0 < M) (hN : N ≤ n * M) {v : ℝ} (hv : (v + 3 / 8) * n * M = N) :
    v ∈ I := by
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N : ℝ) ≤ n * M := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [n_real] at h1 hv
  constructor <;> nlinarith

/-- A passed inactive test. -/
theorem testIn_sound (i : Fin 2) (z : ℝ) {M A B D E fnum fden : ℕ} (hM : 0 < M) (hfden : 0 < fden)
    (hA : (eA i z + 3 / 8) * n * M = A) (hB : (eB i z + 3 / 8) * n * M = B)
    (hD : (eD i z + 3 / 8) * n * M = D) (hE : (eE i z + 3 / 8) * n * M = E)
    (hA' : A ≤ n * M) (hB' : B ≤ n * M) (hD' : D ≤ n * M) (hE' : E ≤ n * M)
    (h : testIn M A B D E fnum fden = true) :
    allow + lam * ((fnum : ℝ) / fden) ≤ Tin i z := by
  have P0 : ∀ k < n, pre0 (k + 1) = pre0 k + wit 0 k + wit 0 (k + 1) := fun k hk => pre0_succ hk
  have sA := phiHat_sound 0 pre0 pre0_zero P0 hM hA' hA
  have sB := phiHat_sound 0 pre0 pre0_zero P0 hM hB' hB
  have sD := phiHat_sound 0 pre0 pre0_zero P0 hM hD' hD
  have sE := phiHat_sound 0 pre0 pre0_zero P0 hM hE' hE
  unfold Tin
  rw [integral_eq_phi 0 (mem_I_of_pos hM hA' hA) (mem_I_of_pos hM hB' hB),
    integral_eq_phi 0 (mem_I_of_pos hM hD' hD) (mem_I_of_pos hM hE' hE), sA, sB, sD, sE]
  unfold testIn at h
  rw [Nat.ble_eq] at h
  have h' : (10 : ℝ) ^ 8 * fden * (2 * phiHat pre0 wit0 M A + phiHat pre0 wit0 M D) +
      271 * M ^ 2 * (10 ^ 7 * maxd0 * fden + 64000 * 580517 * fnum) ≤
      10 ^ 8 * fden * (2 * phiHat pre0 wit0 M B + phiHat pre0 wit0 M E) := by exact_mod_cast h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hfr : (0 : ℝ) < fden := by exact_mod_cast hfden
  simp only [allow, lam, w, n_real, show wit 0 = wit0 from rfl]
  set pA := (phiHat pre0 wit0 M A : ℝ)
  set pB := (phiHat pre0 wit0 M B : ℝ)
  set pD := (phiHat pre0 wit0 M D : ℝ)
  set pE := (phiHat pre0 wit0 M E : ℝ)
  have hΔ : 0 ≤ 10 ^ 8 * fden * (2 * pB + pE) - (10 ^ 8 * fden * (2 * pA + pD) +
      271 * M ^ 2 * (10 ^ 7 * maxd0 * fden + 64000 * 580517 * fnum)) := by linarith [h']
  rw [← sub_nonneg]
  have key : (1 / (2 * (271 / 400)) * (pB / (2 * 32000 * M ^ 2) - pA / (2 * 32000 * M ^ 2)) +
      1 / (4 * (271 / 400)) * (pE / (2 * 32000 * M ^ 2) - pD / (2 * 32000 * M ^ 2))) -
      (5 * maxd0 / 32000 + 580517 / 10 ^ 6 * (fnum / fden)) =
      (10 ^ 8 * fden * (2 * pB + pE) - (10 ^ 8 * fden * (2 * pA + pD) +
        271 * M ^ 2 * (10 ^ 7 * maxd0 * fden + 64000 * 580517 * fnum))) /
        (271 * 64000 * 10 ^ 6 * M ^ 2 * fden) := by
    field_simp
    ring
  rw [key]
  exact div_nonneg hΔ (by positivity)

end LeanProofs.E142.SignedTower
