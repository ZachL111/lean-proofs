import LeanProofs.OCP.DerivativeCollisions.Collision
import LeanProofs.OCP.DerivativeCollisions.Statements
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq

/-! Proofs of Lemma 2, Lemma 3, Theorem 4 and the bridge for Theorem 1 of "Collisions of generalized
arithmetic derivatives" (open-conjectures-public ba5d7c6). Theorem 1 itself is the ported `collision`
(`Collision.lean`); Lemma 2, Lemma 3 and Theorem 4 are new here and follow the paper's proofs. -/

namespace LeanProofs.OCP.DerivativeCollisions

variable {D : ℕ → ℤ}

lemma supp_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) {c : ℕ} (h : SupportedOn P c) : SupportedOn Q c :=
  fun ℓ hl hd => hPQ (h ℓ hl hd)

lemma supp_mul {P : Finset ℕ} {a b : ℕ} (ha : SupportedOn P a) (hb : SupportedOn P b) :
    SupportedOn P (a * b) := fun ℓ hl hd => (hl.dvd_mul.mp hd).elim (ha ℓ hl) (hb ℓ hl)

lemma supp_pow {P : Finset ℕ} {a : ℕ} (ha : SupportedOn P a) (j : ℕ) : SupportedOn P (a ^ j) :=
  fun ℓ hl hd => ha ℓ hl (hl.dvd_of_dvd_pow hd)

lemma supp_self {n : ℕ} (hn : 0 < n) : SupportedOn n.primeFactors n :=
  fun ℓ hl hd => Nat.mem_primeFactors.mpr ⟨hl, hd, by omega⟩

lemma primeFactors_prime (n : ℕ) : ∀ p ∈ n.primeFactors, p.Prime :=
  fun _ hp => (Nat.mem_primeFactors.mp hp).1

/-- `L(m^j) = j L(m)`, written without division. -/
lemma pow_slope (h : Rule D) {m : ℕ} (hm : 0 < m) {v : ℤ} (hv : D m = m * v) (j : ℕ) :
    D (m ^ j) = (m ^ j : ℕ) * (v * j) := by
  rw [Nat.cast_pow]
  apply scaled h hm
  rw [hv]; ring

/-- `L(nm) = L(n) + L(m)`, written without division. -/
lemma mul_slope (h : Rule D) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {u v : ℤ} (hu : D n = n * u)
    (hv : D m = m * v) : D (n * m) = (n * m : ℕ) * (u + v) := by
  rw [h _ _ hn hm, hu, hv, Nat.cast_mul]; ring

/-- Every element of `G` is congruent modulo `a` to a value of `L`. -/
lemma congr_slope (h : Rule D) {a : ℤ} (ha : 0 < a) {g : ℤ} (hg : g ∈ valueGroup D) :
    ∃ u : ℤ, Slope D u ∧ a ∣ g - u := by
  induction hg using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    exact ⟨D n, realised h hn, by simp⟩
  | zero => exact ⟨0, ⟨1, one_pos, by simp [one h]⟩, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨u, hu, hxu⟩ := ihx
    obtain ⟨v, hv, hyv⟩ := ihy
    exact ⟨u + v, plus h hu hv, by
      have := dvd_add hxu hyv
      rwa [show x - u + (y - v) = x + y - (u + v) by ring] at this⟩
  | neg x _ ihx =>
    obtain ⟨u, hu, hxu⟩ := ihx
    refine ⟨u * ((a - 1).toNat : ℕ), times h hu _, ?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ a - 1)]
    have := dvd_sub (dvd_neg.mpr hxu) (dvd_mul_left a u)
    rwa [show -(x - u) - u * a = -x - u * (a - 1) by ring] at this

/-- One supported representative, bounded by `C`, in each residue class below `r` attained by `L`. -/
lemma reps_supp (a : ℤ) (r : ℕ) : ∃ (C : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime) ∧
    ∀ t : ℤ, 0 ≤ t % a → t % a < r → Slope D t →
      ∃ u : ℤ, ∃ n : ℕ, 0 < n ∧ SupportedOn P n ∧ D n = n * u ∧ u % a = t % a ∧ u ≤ C := by
  induction r with
  | zero => exact ⟨0, ∅, by simp, fun _ h1 h2 _ => by omega⟩
  | succ r ih =>
    obtain ⟨C, P, hP, hc⟩ := ih
    by_cases hex : ∃ u, Slope D u ∧ u % a = (r : ℤ)
    · obtain ⟨u, ⟨n, hn, hnu⟩, hr⟩ := hex
      refine ⟨C + u.toNat, P ∪ n.primeFactors, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hP p hp
        · exact primeFactors_prime n p hp
      intro t h1 h2 ht
      by_cases e : t % a = (r : ℤ)
      · exact ⟨u, n, hn, supp_mono Finset.subset_union_right (supp_self hn), hnu, hr.trans e.symm,
          by omega⟩
      obtain ⟨v, m, hm, hms, hmv, he, hle⟩ := hc t h1 (by omega) ht
      exact ⟨v, m, hm, supp_mono Finset.subset_union_left hms, hmv, he, by omega⟩
    · refine ⟨C, P, hP, ?_⟩
      intro t h1 h2 ht
      have e : t % a ≠ (r : ℤ) := fun he => hex ⟨t, ht, he⟩
      exact hc t h1 (by omega) ht


lemma s_gt_one (h : Rule D) {s : ℕ} (hs : 0 < s) (hDs : 0 < D s) : 1 < s := by
  rcases Nat.lt_or_ge 1 s with h1 | h1
  · exact h1
  · have : s = 1 := by omega
    subst this; rw [one h] at hDs; omega

/-- The first part of Lemma 2, with the set of primes of the representatives. -/
lemma lemma2_core (h : Rule D) {s : ℕ} (hs : 0 < s) (hDs : 0 < D s) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ s.primeFactors ⊆ P ∧ ∃ C : ℤ, 0 ≤ C ∧
      ∀ g ∈ valueGroup D, C < g → ∃ c : ℕ, 0 < c ∧ SupportedOn P c ∧ D c = c * g := by
  set a := D s with ha
  obtain ⟨C, P, hP, hc⟩ := reps_supp (D := D) a a.toNat
  refine ⟨P ∪ s.primeFactors, ?_, Finset.subset_union_right, C, by positivity, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hP p hp
    · exact primeFactors_prime s p hp
  intro g hg hgC
  obtain ⟨u0, hu0, hdu0⟩ := congr_slope h hDs hg
  obtain ⟨u, n, hn, hns, hnu, hmod, hle⟩ := hc u0 (Int.emod_nonneg _ (by omega))
    (by have := Int.emod_lt_of_pos u0 hDs; omega) hu0
  have hdu : a ∣ g - u := by
    have h2 : a ∣ u0 - u := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod.symm)
    have := dvd_add hdu0 h2
    rwa [show g - u0 + (u0 - u) = g - u by ring] at this
  obtain ⟨j, hj⟩ := hdu
  have hj0 : 0 ≤ j := by
    by_contra hneg
    have : a * j < 0 := mul_neg_of_pos_of_neg hDs (by omega)
    omega
  have hss : 0 < s ^ s := pow_pos hs _
  have hA : D (s ^ s) = (s ^ s : ℕ) * a := by
    rw [Nat.cast_pow]; exact scaled h hs _ rfl
  have hAj := pow_slope h hss hA j.toNat
  refine ⟨n * (s ^ s) ^ j.toNat, mul_pos hn (pow_pos hss _), ?_, ?_⟩
  · exact supp_mul (supp_mono Finset.subset_union_left hns)
      (supp_pow (supp_pow (supp_mono Finset.subset_union_right (supp_self hs)) _) _)
  · rw [mul_slope h hn (pow_pos hss _) hnu hAj, Int.toNat_of_nonneg hj0]
    congr 1
    linarith

theorem lemma_2 : Lemma_2 := by
  intro D h s hs hDs
  obtain ⟨P, hP, hsP, C, hC, hrep⟩ := lemma2_core h hs hDs
  by_cases hneg : ∃ t : ℕ, 0 < t ∧ D t < 0
  · obtain ⟨t, ht, hDt⟩ := hneg
    refine ⟨P ∪ t.primeFactors, ?_, C, hC, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hP p hp
      · exact primeFactors_prime t p hp
    · intro g hg hgC
      obtain ⟨c, hc, hcs, hcg⟩ := hrep g hg hgC
      exact ⟨c, hc, supp_mono Finset.subset_union_left hcs, hcg⟩
    · intro _ g hg
      set j : ℕ := (C - g).toNat + 1 with hj
      have hmem : g - j * D t ∈ valueGroup D := by
        refine AddSubgroup.sub_mem _ hg ?_
        have : D t ∈ valueGroup D := AddSubgroup.subset_closure ⟨t, ht, rfl⟩
        have := AddSubgroup.zsmul_mem _ this (j : ℤ)
        simpa [smul_eq_mul] using this
      have hbig : C < g - j * D t := by
        have h1 : (j : ℤ) ≥ C - g + 1 := by omega
        have h2 : (j : ℤ) * (-D t) ≥ j := le_mul_of_one_le_right (by positivity) (by omega)
        linarith
      obtain ⟨c, hc, hcs, hcg⟩ := hrep _ hmem hbig
      have htt : 0 < t ^ t := pow_pos ht _
      have hT : D (t ^ t) = (t ^ t : ℕ) * D t := by
        rw [Nat.cast_pow]; exact scaled h ht _ rfl
      have hTj := pow_slope h htt hT j
      refine ⟨c * (t ^ t) ^ j, mul_pos hc (pow_pos htt _), ?_, ?_⟩
      · exact supp_mul (supp_mono Finset.subset_union_left hcs)
          (supp_pow (supp_pow (supp_mono Finset.subset_union_right (supp_self ht)) _) _)
      · rw [mul_slope h hc (pow_pos htt _) hcg hTj]
        congr 1; ring
  · refine ⟨P, hP, C, hC, hrep, fun hn => absurd hn hneg⟩


/-- If no drop `D(y) - D(y+1)` exceeds `C`, then `D(x) + Cx` is nondecreasing. -/
lemma mono_of_drops {C : ℕ} (hd : ∀ y : ℕ, 0 < y → D y - D (y + 1) ≤ C) :
    ∀ x y : ℕ, 0 < x → x ≤ y → D x + (x : ℤ) * C ≤ D y + (y : ℤ) * C := by
  intro x y hx hxy
  induction hxy with
  | refl => exact le_rfl
  | @step y hy ih =>
    have hstep := hd y (Nat.lt_of_lt_of_le hx hy)
    rw [Nat.cast_succ]; change D y - D y.succ ≤ _ at hstep
    linarith only [hstep, ih]

lemma pow_slope_rat (h : Rule D) {m : ℕ} (hm : 0 < m) {e : ℚ} (he : (D m : ℚ) = m * e) (j : ℕ) :
    (D (m ^ j) : ℚ) = (m : ℚ) ^ j * (j * e) := by
  have hp := power h hm j
  have hq : ((m : ℤ) : ℚ) * (D (m ^ j) : ℚ) = ((m : ℚ) ^ j * j) * (D m : ℚ) := by
    exact_mod_cast hp
  rw [he] at hq
  have hm' : (m : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hm'
  push_cast at hq
  linear_combination hq

theorem lemma_3 : Lemma_3 := by
  intro D h hnn A B hA hAB e he hDA hDB C
  by_contra! hno
  have hmono := mono_of_drops hno
  obtain ⟨k, n, hn, hlo, hhi⟩ := growth (by omega : 0 < A) hAB C
  have hn0 : 0 ≤ D n := hnn n (by omega)
  have hm := hmono _ _ (mul_pos (by omega) (pow_pos (by omega) _)) hlo
  rw [h _ _ (by omega) (pow_pos (by omega) _)] at hm
  have hu := pow_slope_rat h (by omega : 0 < A) hDA (k + 1)
  have hv := pow_slope_rat h (by omega : 0 < B) hDB k
  have hmq : ((n : ℤ) : ℚ) * (D (A ^ (k + 1)) : ℚ) + (((A ^ (k + 1) : ℕ) : ℤ) : ℚ) * (D n : ℚ) +
      (((n * A ^ (k + 1) : ℕ) : ℤ) : ℚ) * (C : ℚ) ≤
      (D (B ^ k) : ℚ) + (((B ^ k : ℕ) : ℤ) : ℚ) * (C : ℚ) := by exact_mod_cast hm
  rw [hu, hv] at hmq
  push_cast at hmq
  set a : ℚ := (A : ℚ) ^ (k + 1)
  set b : ℚ := (B : ℚ) ^ k
  have hw : b < ((n : ℚ) + 1) * a := by
    have : ((B ^ k : ℕ) : ℚ) < (((n + 1) * A ^ (k + 1) : ℕ) : ℚ) := by exact_mod_cast hhi
    push_cast at this; exact this
  have ha : 0 < a := by positivity
  have hke : 0 ≤ (k : ℚ) * e + C := by positivity
  have hl := mul_le_mul_of_nonneg_right hw.le hke
  have hnk : (C : ℚ) + 1 < (n : ℚ) - k := by
    have : (k : ℚ) + C + 1 < n := by exact_mod_cast hn
    linarith
  have hz : (n : ℚ) - k ≤ ((n : ℚ) - k) * e :=
    le_mul_of_one_le_right (by linarith [show (0 : ℚ) ≤ C from by positivity]) he
  have hpos := mul_pos ha (show (0 : ℚ) < ((n : ℚ) - k) * e - C by linarith)
  have hDn : (0 : ℚ) ≤ a * (D n : ℚ) := mul_nonneg ha.le (by exact_mod_cast hn0)
  nlinarith


/-- The jump identity (4): if `L(c) = D(y) - D(y+1)` then `D(cy) = D(c(y+1))`. -/
lemma jump_zero (h : Rule D) {c y : ℕ} (hc : 0 < c) (hy : 0 < y)
    (hcy : D c = c * (D y - D (y + 1))) : D (c * y) = D (c * (y + 1)) := by
  rw [h _ _ hc hy, h _ _ hc (by omega), hcy]; push_cast; ring

lemma pow_self_slope (h : Rule D) {M : ℕ} (hM : 0 < M) : D (M ^ M) = (M ^ M : ℕ) * D M := by
  rw [Nat.cast_pow]; exact scaled h hM _ rfl

/-- Final assembly: from `c₀` with `L(c₀) = D(y) - D(y+1) - D(M)` build `c = M^M c₀`. -/
lemma assemble (h : Rule D) {M : ℕ} (hM : 0 < M) {P : Finset ℕ} (hMP : M.primeFactors ⊆ P)
    {K c0 y : ℕ} (hc0 : 0 < c0) (hc0K : K < c0) (hyK : K < y) (hc0P : SupportedOn P c0)
    (hc0v : D c0 = c0 * (D y - D (y + 1) - D M)) :
    ∃ c y : ℕ, K < c ∧ K < y ∧ M ∣ c ∧ SupportedOn P c ∧ D (c * y) = D (c * (y + 1)) := by
  have hMM : 0 < M ^ M := pow_pos hM _
  refine ⟨M ^ M * c0, y, ?_, hyK, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hc0K (Nat.le_mul_of_pos_left _ hMM)
  · exact dvd_mul_of_dvd_left (dvd_pow_self M (by omega)) _
  · exact supp_mul (supp_pow (supp_mono hMP (supp_self hM)) _) hc0P
  · apply jump_zero h (mul_pos hMM hc0) (by omega)
    rw [mul_slope h hMM hc0 (pow_self_slope h hM) hc0v]
    ring

/-- Two bases with equal logarithmic derivative `e ≥ 1` when `D ≥ 0` and `D(s) > 0`. -/
lemma bases (h : Rule D) (hnn : ∀ n : ℕ, 0 < n → 0 ≤ D n) {s : ℕ} (hs : 0 < s) (hDs : 0 < D s) :
    ∃ A B : ℕ, 1 < A ∧ A < B ∧ ∃ e : ℚ, 1 ≤ e ∧ (D A : ℚ) = A * e ∧ (D B : ℚ) = B * e := by
  have hs1 := s_gt_one h hs hDs
  by_cases hq : ∃ q : ℕ, 1 < q ∧ D q = 0
  · obtain ⟨q, hq1, hq0⟩ := hq
    have hA := pow_self_slope h hs
    have hss : 1 < s ^ s := Nat.one_lt_pow (by omega) hs1
    refine ⟨s ^ s, q * s ^ s, hss, ?_, D s, by exact_mod_cast hDs, by exact_mod_cast hA, ?_⟩
    · exact lt_mul_of_one_lt_left (by omega) hq1
    · have : D (q * s ^ s) = ((q * s ^ s : ℕ) : ℤ) * D s := by
        rw [h _ _ (by omega) (by omega), hA, hq0]; push_cast; ring
      exact_mod_cast this
  · push Not at hq
    have hpos : ∀ x : ℕ, 1 < x → 0 < D x := fun x hx =>
      lt_of_le_of_ne (hnn x (by omega)) (fun e => hq x hx e.symm)
    have h2 := hpos 2 (by decide)
    have h3 := hpos 3 (by decide)
    set i := 2 * (D 3).toNat
    set j := 3 * (D 2).toNat
    have hi : (i : ℤ) = 2 * D 3 := by simp [i, h3.le]
    have hj : (j : ℤ) = 3 * D 2 := by simp [j, h2.le]
    have hA : D (2 ^ i) = ((2 ^ i : ℕ) : ℤ) * (D 2 * D 3) := by
      rw [Nat.cast_pow]; apply scaled h (by decide : 0 < (2 : ℕ)); rw [hi]; push_cast; ring
    have hB : D (3 ^ j) = ((3 ^ j : ℕ) : ℤ) * (D 2 * D 3) := by
      rw [Nat.cast_pow]; apply scaled h (by decide : 0 < (3 : ℕ)); rw [hj]; push_cast; ring
    have he : (1 : ℚ) ≤ ((D 2 * D 3 : ℤ) : ℚ) := by
      exact_mod_cast (show (1 : ℤ) ≤ D 2 * D 3 by nlinarith)
    have hi1 : 1 < 2 ^ i := Nat.one_lt_pow (by omega) (by decide)
    have hj1 : 1 < 3 ^ j := Nat.one_lt_pow (by omega) (by decide)
    rcases lt_trichotomy (2 ^ i) (3 ^ j) with hl | heq | hr
    · exact ⟨_, _, hi1, hl, _, he, by exact_mod_cast hA, by exact_mod_cast hB⟩
    · have hd : 2 ∣ (3 : ℕ) ^ j := by rw [← heq]; exact dvd_pow_self _ (by omega)
      exact absurd (Nat.prime_two.dvd_of_dvd_pow hd) (by decide)
    · exact ⟨_, _, hj1, hr, _, he, by exact_mod_cast hB, by exact_mod_cast hA⟩

/-- Theorem 4 when some value of `D` is positive. -/
lemma thm4_pos (h : Rule D) {s : ℕ} (hs : 0 < s) (hDs : 0 < D s) {M : ℕ} (hM : 0 < M) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ ∀ K : ℕ, ∃ c y : ℕ, K < c ∧ K < y ∧ M ∣ c ∧
      SupportedOn P c ∧ D (c * y) = D (c * (y + 1)) := by
  obtain ⟨P, hP, hsP, C, hC, hrep⟩ := lemma2_core h hs hDs
  have hs1 := s_gt_one h hs hDs
  have memG : ∀ n : ℕ, 0 < n → D n ∈ valueGroup D := fun n hn =>
    AddSubgroup.subset_closure ⟨n, hn, rfl⟩
  have targetG : ∀ y : ℕ, 0 < y → D y - D (y + 1) - D M ∈ valueGroup D := fun y hy =>
    AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (memG y hy) (memG _ (by omega))) (memG M hM)
  by_cases hneg : ∃ t : ℕ, 0 < t ∧ D t < 0
  · obtain ⟨t, ht, hDt⟩ := hneg
    obtain ⟨P2, hP2, C2, -, -, hall⟩ := lemma_2 D h s hs hDs
    have hall := hall ⟨t, ht, hDt⟩
    let Q := P2 ∪ M.primeFactors ∪ s.primeFactors ∪ t.primeFactors
    refine ⟨Q, ?_, ?_⟩
    · intro p hp
      simp only [Q, Finset.mem_union] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact hP2 p hp
      · exact primeFactors_prime M p hp
      · exact primeFactors_prime s p hp
      · exact primeFactors_prime t p hp
    intro K
    obtain ⟨c0, hc0, hc0s, hc0v⟩ := hall _ (targetG (K + 1) (by omega))
    -- a base with logarithmic derivative zero
    set a := (D s).toNat
    set b0 := (-D t).toNat
    have ha : (a : ℤ) = D s := Int.toNat_of_nonneg hDs.le
    have hb : (b0 : ℤ) = -D t := Int.toNat_of_nonneg (by omega)
    have hb1 : 1 ≤ b0 := by omega
    have hS : D (s ^ (s * b0)) = ((s ^ (s * b0) : ℕ) : ℤ) * (D s * b0) := by
      rw [Nat.cast_pow]; apply scaled h hs; push_cast; ring
    have hT : D (t ^ (t * a)) = ((t ^ (t * a) : ℕ) : ℤ) * (D t * a) := by
      rw [Nat.cast_pow]; apply scaled h ht; push_cast; ring
    have hS1 : 2 ≤ s ^ (s * b0) :=
      le_trans hs1 (Nat.le_self_pow (by positivity) s)
    have hT1 : 0 < t ^ (t * a) := pow_pos ht _
    set β := s ^ (s * b0) * t ^ (t * a)
    have hβ : D β = (β : ℤ) * 0 := by
      rw [mul_slope h (by omega) hT1 hS hT]
      have : D s * (b0 : ℤ) + D t * (a : ℤ) = 0 := by rw [hb, ha]; ring
      rw [this]
    have hβ2 : 2 ≤ β := le_trans hS1 (Nat.le_mul_of_pos_right _ hT1)
    have hβK := pow_slope h (by omega) hβ K
    have hβpos : 0 < β ^ K := pow_pos (by omega) _
    have hKβ : K < β ^ K :=
      lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hβ2 K)
    have hQ : SupportedOn Q β := by
      refine supp_mul (supp_pow (supp_mono ?_ (supp_self hs)) _)
        (supp_pow (supp_mono ?_ (supp_self ht)) _)
      · intro x hx; simp [Q, hx]
      · intro x hx; simp [Q, hx]
    refine assemble h hM (by intro x hx; simp [Q, hx]) (c0 := c0 * β ^ K) (y := K + 1)
      (mul_pos hc0 hβpos) (lt_of_lt_of_le hKβ (Nat.le_mul_of_pos_left _ hc0)) (by omega)
      (supp_mul (supp_mono (by intro x hx; simp [Q, hx]) hc0s) (supp_pow hQ _)) ?_
    rw [mul_slope h hc0 hβpos hc0v hβK]; ring
  · push Not at hneg
    have hnn : ∀ n : ℕ, 0 < n → 0 ≤ D n := hneg
    obtain ⟨A, B, hA, hAB, e, he, hDA, hDB⟩ := bases h hnn hs hDs
    refine ⟨P ∪ M.primeFactors, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hP p hp
      · exact primeFactors_prime M p hp
    intro K
    set S : ℕ := ∑ j ∈ Finset.range (K + 2), (D j).toNat
    have hSj : ∀ j : ℕ, 0 < j → j ≤ K + 1 → D j ≤ S := by
      intro j hj hjK
      have h1 : (D j).toNat ≤ S :=
        Finset.single_le_sum (f := fun j => (D j).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      have h2 : D j = ((D j).toNat : ℤ) := (Int.toNat_of_nonneg (hnn j hj)).symm
      omega
    obtain ⟨y, hy, hdrop⟩ := lemma_3 D h hnn A B hA hAB e he hDA hDB (C.toNat + (D M).toNat + S)
    have hyK : K < y := by
      by_contra hle
      have h1 := hSj y hy (by omega)
      have h2 := hnn (y + 1) (by omega)
      push_cast at hdrop
      omega
    have hDM : 0 ≤ D M := hnn M hM
    have hbig : C + S < D y - D (y + 1) - D M := by
      push_cast at hdrop
      have := Int.toNat_of_nonneg hC
      have := Int.toNat_of_nonneg hDM
      omega
    obtain ⟨c0, hc0, hc0s, hc0v⟩ := hrep _ (targetG y hy) (by omega)
    have hc0K : K < c0 := by
      by_contra hle
      have h1 := hSj c0 hc0 (by omega)
      have h2 : D y - D (y + 1) - D M ≤ (c0 : ℤ) * (D y - D (y + 1) - D M) :=
        le_mul_of_one_le_left (by omega) (by exact_mod_cast hc0)
      omega
    exact assemble h hM Finset.subset_union_right hc0 hc0K hyK
      (supp_mono Finset.subset_union_left hc0s) hc0v

theorem theorem_4 : Theorem_4 := by
  intro D h M hM
  by_cases hz : ∀ n : ℕ, 0 < n → D n = 0
  · refine ⟨(2 * M).primeFactors, primeFactors_prime _, fun K => ?_⟩
    refine ⟨(2 * M) ^ (K + 1), K + 1, ?_, by omega, ?_, ?_, ?_⟩
    · calc K < 2 ^ K := Nat.lt_two_pow_self
        _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 * M) ^ (K + 1) := Nat.pow_le_pow_left (by omega) _
    · exact dvd_pow (dvd_mul_left M 2) (by omega)
    · exact supp_pow (supp_self (by omega)) _
    · rw [hz _ (by positivity), hz _ (by positivity)]
  · push Not at hz
    obtain ⟨n, hn, hDn⟩ := hz
    rcases lt_or_gt_of_ne hDn with hlt | hgt
    · have h' : Rule (fun n => -D n) := by
        intro x y hx hy
        change -D (x * y) = _
        rw [h x y hx hy]; ring
      obtain ⟨P, hP, hK⟩ := thm4_pos h' hn (show 0 < -D n by omega) hM
      refine ⟨P, hP, fun K => ?_⟩
      obtain ⟨c, y, h1, h2, h3, h4, h5⟩ := hK K
      exact ⟨c, y, h1, h2, h3, h4, neg_inj.mp h5⟩
    · exact thm4_pos h hn hgt hM

theorem theorem_1 : Theorem_1 := fun D h => collision D h

end LeanProofs.OCP.DerivativeCollisions
