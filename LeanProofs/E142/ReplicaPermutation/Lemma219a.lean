import LeanProofs.E142.ReplicaPermutation.Statements24
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# replica-permutation, Lemma 2.19(a) and the scaling half of Lemma 2.19(c)

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.1525, l.1532-1536 (part (a)) and l.1561 (the
doubling search for `Ω_H = B(c)`).

Both are the same pigeonhole: a nondecreasing chain of finite sets inside a group of order `≤ 2^M` cannot grow by
the factor `1 + x` at each of `n j` steps when `n x ≥ 1` and `2^j > |G|` (`arp11_growth_chain`). The paper takes
`K_1 = ⌊ln 2 / ln(1 + 4τ)⌋` steps in (a) and `M^{30}` steps of size `M^{-30}` in (c); here the number of steps is
`⌈M^{20}⌉(⌈M⌉ + 1)` in (a) and `⌈M^{10}⌉(⌈M⌉ + 1)` steps of size `M^{-35}` in (c), which avoids logarithms. The
threshold is `M ≥ 2` in both.
-/

open Finset
open scoped BigOperators Pointwise

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

/-- A chain `a 0, a 1, …` with `a 0 ≥ 1` and `a (n j) ≤ B < 2^j` cannot satisfy `a (k+1) > (1+x) a k` for every
`k < n j` when `n x ≥ 1`. -/
lemma arp11_growth_chain (a : ℕ → ℝ) (x B : ℝ) (hx : 0 ≤ x) (h0 : 1 ≤ a 0) (n j : ℕ)
    (hn : 1 ≤ (n : ℝ) * x) (hB : a (n * j) ≤ B) (hBj : B < 2 ^ j) :
    ∃ k, k < n * j ∧ a (k + 1) ≤ (1 + x) * a k := by
  by_contra hcon
  have hcon' : ∀ k, k < n * j → (1 + x) * a k < a (k + 1) := by
    intro k hk
    by_contra h
    exact hcon ⟨k, hk, not_lt.1 h⟩
  have hind : ∀ k, k ≤ n * j → (1 + x) ^ k ≤ a k := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hcon' k (Nat.lt_of_succ_le hk)
      have h3 : (1 + x) * (1 + x) ^ k ≤ (1 + x) * a k := mul_le_mul_of_nonneg_left h1 (by linarith)
      calc (1 + x) ^ (k + 1) = (1 + x) * (1 + x) ^ k := by ring
        _ ≤ (1 + x) * a k := h3
        _ ≤ a (k + 1) := h2.le
  have h3 := hind (n * j) le_rfl
  have h4 : (2 : ℝ) ^ j ≤ (1 + x) ^ (n * j) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ j
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ x by linarith) n
    linarith
  linarith

/-- `log_2 |G| ≤ M` gives `|G| < 2^{⌈M⌉ + 1}`. -/
lemma arp11_card_lt_two_pow {G : Type*} [Fintype G] [Nonempty G] {M : ℝ}
    (h : Real.logb 2 (Fintype.card G) ≤ M) : (Fintype.card G : ℝ) < 2 ^ (⌈M⌉₊ + 1) := by
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ M :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos).1 h
  have h2 : M < ((⌈M⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil M
    push_cast
    linarith
  calc (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ M := h1
    _ < (2 : ℝ) ^ ((⌈M⌉₊ + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
    _ = 2 ^ (⌈M⌉₊ + 1) := Real.rpow_natCast 2 _

section Hosts

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma phaseDist_zero (γ : AddChar G ℂ) : phaseDist γ 0 = 0 := by
  unfold phaseDist
  rw [AddChar.map_zero_eq_one, Complex.arg_one, abs_zero, zero_div]

lemma AngularHost.mem_dilate (H : AngularHost G) (u : ℝ) (x : G) :
    x ∈ H.dilate u ↔ ∀ i, phaseDist (H.axis i) x ≤ u * H.radius i := by
  classical
  unfold AngularHost.dilate
  simp only [mem_filter, mem_univ, true_and]

lemma AngularHost.dilate_rescale (H : AngularHost G) (u v : ℝ) :
    (H.rescale u).dilate v = H.dilate (v * u) := by
  ext x
  rw [AngularHost.mem_dilate, AngularHost.mem_dilate]
  constructor
  · intro h i
    have h1 : phaseDist (H.axis i) x ≤ v * (u * H.radius i) := h i
    rw [mul_assoc]; exact h1
  · intro h i
    show phaseDist (H.axis i) x ≤ v * (u * H.radius i)
    rw [← mul_assoc]; exact h i

lemma AngularHost.zero_mem_dilate (H : AngularHost G) {u : ℝ} (h : ∀ i, 0 ≤ u * H.radius i) :
    (0 : G) ∈ H.dilate u := by
  rw [AngularHost.mem_dilate]
  intro i
  rw [phaseDist_zero]
  exact h i

/-- **Lemma 2.19(a)** (l.1525), proved. Threshold `M₀ = 2`. -/
theorem lemma_2_19_a : Lemma_2_19_a := by
  refine ⟨2, ?_⟩
  intro G _ _ M hM hlog H _hd hr
  have hMpos : (0 : ℝ) < M := by linarith
  set τ : ℝ := M ^ (-30 : ℝ) with hτdef
  set x : ℝ := M ^ (-20 : ℝ) with hxdef
  have hτpos : 0 < τ := Real.rpow_pos_of_pos hMpos _
  have hxpos : 0 < x := Real.rpow_pos_of_pos hMpos _
  have hτM : τ * M ^ 30 = 1 := by
    rw [hτdef, show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_pos hMpos 30).ne'
  have hxM : x * M ^ 20 = 1 := by
    rw [hxdef, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_pos hMpos 20).ne'
  set n : ℕ := ⌈M ^ 20⌉₊ with hn
  set j : ℕ := ⌈M⌉₊ + 1 with hj
  have hbase : (1 : ℝ) ≤ 1 + 4 * τ := by linarith
  set a : ℕ → ℝ := fun k => ((H.dilate ((1 + 4 * τ) ^ k)).card : ℝ) with ha
  have ha0 : 1 ≤ a 0 := by
    have hmem : (0 : G) ∈ H.dilate ((1 + 4 * τ) ^ 0) :=
      H.zero_mem_dilate fun i => by rw [pow_zero, one_mul]; exact (hr i).1.le
    show (1 : ℝ) ≤ ((H.dilate ((1 + 4 * τ) ^ 0)).card : ℝ)
    exact_mod_cast Finset.card_pos.2 ⟨0, hmem⟩
  have hnx : 1 ≤ (n : ℝ) * x := by
    have h1 : M ^ 20 ≤ (n : ℝ) := Nat.le_ceil _
    calc (1 : ℝ) = x * M ^ 20 := hxM.symm
      _ ≤ x * n := mul_le_mul_of_nonneg_left h1 hxpos.le
      _ = n * x := mul_comm _ _
  have hB : a (n * j) ≤ (Fintype.card G : ℝ) := by
    show ((H.dilate ((1 + 4 * τ) ^ (n * j))).card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast Finset.card_le_univ _
  obtain ⟨k, hk, hreg⟩ := arp11_growth_chain a x _ hxpos.le ha0 n j hnx hB (arp11_card_lt_two_pow hlog)
  refine ⟨(1 + 4 * τ) ^ k, one_le_pow₀ hbase, ?_, ?_⟩
  · have hk' : (k : ℝ) ≤ (n : ℝ) * (j : ℝ) := by exact_mod_cast hk.le
    have hn' : (n : ℝ) ≤ M ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hj' : (j : ℝ) ≤ M + 2 := by
      have := (Nat.ceil_lt_add_one hMpos.le).le
      rw [hj]; push_cast; linarith
    have hM20 : (1 : ℝ) ≤ M ^ 20 := one_le_pow₀ (by linarith)
    have hM21 : (0 : ℝ) < M ^ 21 := pow_pos hMpos 21
    have hnj : (n : ℝ) * j ≤ 4 * M ^ 21 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      calc (n : ℝ) * j ≤ (M ^ 20 + 1) * (M + 2) := mul_le_mul hn' hj' hj0 (by linarith)
        _ ≤ (2 * M ^ 20) * (2 * M) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        _ = 4 * M ^ 21 := by ring
    have h9 : (32 : ℝ) ≤ M ^ 9 := by
      calc (32 : ℝ) ≤ 2 ^ 9 := by norm_num
        _ ≤ M ^ 9 := pow_le_pow_left₀ (by norm_num) hM 9
    have hsmall : (k : ℝ) * (4 * τ) ≤ 1 / 2 := by
      have h30 : M ^ 30 = M ^ 21 * M ^ 9 := by ring
      have hnn : (0 : ℝ) ≤ 4 * M ^ 21 * (4 * τ) := mul_nonneg (by linarith) (by linarith)
      have h1 : (k : ℝ) * (4 * τ) ≤ 4 * M ^ 21 * (4 * τ) :=
        mul_le_mul_of_nonneg_right (hk'.trans hnj) (by linarith)
      have h2 : 4 * M ^ 21 * (4 * τ) * M ^ 9 = 16 := by
        calc 4 * M ^ 21 * (4 * τ) * M ^ 9 = 16 * (τ * (M ^ 21 * M ^ 9)) := by ring
          _ = 16 := by rw [← h30, hτM]; ring
      have h3 : 4 * M ^ 21 * (4 * τ) * 32 ≤ 4 * M ^ 21 * (4 * τ) * M ^ 9 :=
        mul_le_mul_of_nonneg_left h9 hnn
      linarith
    calc (1 + 4 * τ) ^ k ≤ (Real.exp (4 * τ)) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 * τ)]) k
      _ = Real.exp ((k : ℝ) * (4 * τ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hsmall
      _ ≤ 2 := by
        have h := Real.exp_one_lt_three
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  · unfold AngularHost.IsRegular
    rw [AngularHost.dilate_rescale, AngularHost.dilate_rescale, one_mul, ← hτdef, ← hxdef,
      ← pow_succ' (1 + 4 * τ) k]
    exact hreg

/-! ## Dual boxes -/

lemma mem_dualBox_iff {d : ℕ} (axis : Fin d → AddChar G ℂ) (W : Fin d → ℝ) (a : AddChar G ℂ) :
    a ∈ dualBox axis W ↔
      ∃ k : Fin d → ℤ, (∀ i, -⌊W i⌋ ≤ k i ∧ k i ≤ ⌊W i⌋) ∧ ∑ i, k i • axis i = a := by
  classical
  unfold dualBox
  simp only [mem_image, Fintype.mem_piFinset, mem_Icc]

lemma dualBox_mono {d : ℕ} (axis : Fin d → AddChar G ℂ) {W W' : Fin d → ℝ} (h : ∀ i, W i ≤ W' i) :
    dualBox axis W ⊆ dualBox axis W' := by
  intro a ha
  rw [mem_dualBox_iff] at ha ⊢
  obtain ⟨k, hk, rfl⟩ := ha
  refine ⟨k, fun i => ?_, rfl⟩
  have h1 := Int.floor_le_floor (h i)
  obtain ⟨h2, h3⟩ := hk i
  constructor <;> omega

lemma add_mem_dualBox {d : ℕ} (axis : Fin d → AddChar G ℂ) {W W' : Fin d → ℝ} {b c : AddChar G ℂ}
    (hb : b ∈ dualBox axis W) (hc : c ∈ dualBox axis W') :
    b + c ∈ dualBox axis (fun i => W i + W' i) := by
  rw [mem_dualBox_iff] at hb hc ⊢
  obtain ⟨k, hk, rfl⟩ := hb
  obtain ⟨k', hk', rfl⟩ := hc
  refine ⟨fun i => k i + k' i, fun i => ?_, ?_⟩
  · have h1 := Int.le_floor_add (W i) (W' i)
    obtain ⟨h2, h3⟩ := hk i
    obtain ⟨h4, h5⟩ := hk' i
    show -⌊W i + W' i⌋ ≤ k i + k' i ∧ k i + k' i ≤ ⌊W i + W' i⌋
    constructor <;> omega
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => add_zsmul _ _ _

lemma zero_mem_dualBox {d : ℕ} (axis : Fin d → AddChar G ℂ) {W : Fin d → ℝ} (h : ∀ i, 0 ≤ W i) :
    (0 : AddChar G ℂ) ∈ dualBox axis W := by
  rw [mem_dualBox_iff]
  refine ⟨fun _ => 0, fun i => ?_, by simp⟩
  have h1 := Int.floor_nonneg.2 (h i)
  show -⌊W i⌋ ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ ⌊W i⌋
  constructor <;> omega

/-- `S_H ⊂ Ω_H` at every scaling `c ≥ 1` (Definition 2.18(d), "in particular"), for `M ≥ 1` and positive radii. -/
lemma AngularHost.sBox_subset_omegaSet {M : ℝ} (hM : 1 ≤ M) (H : AngularHost G) (hr : ∀ i, 0 < H.radius i)
    {c : ℝ} (hc : 1 ≤ c) : H.sBox M ⊆ H.omegaSet M c := by
  refine dualBox_mono H.axis fun i => ?_
  have h35 : (0 : ℝ) ≤ M ^ (35 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h70 : M ^ (35 : ℝ) ≤ M ^ (70 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have h1 : M ^ (35 : ℝ) ≤ c * M ^ (70 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (h35.trans h70)]
  exact div_le_div_of_nonneg_right h1 (hr i).le

/-- The scaling half of **Lemma 2.19(c)** (l.1561): a valid host on a group with `log_2 |G| ≤ M`, `M ≥ 2`, has
an admissible scaling `c ∈ [1, 2]`. (Regularity of the host is not needed for this half.) -/
theorem AngularHost.exists_admissibleScaling {M : ℝ} (hM : 2 ≤ M)
    (hlog : Real.logb 2 (Fintype.card G) ≤ M) (H : AngularHost G) (hval : H.IsValid M) :
    ∃ c : ℝ, H.IsAdmissibleScaling M c := by
  have hMpos : (0 : ℝ) < M := by linarith
  have hδpos : (0 : ℝ) < (M ^ 35)⁻¹ := inv_pos.2 (pow_pos hMpos 35)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (M ^ 35)⁻¹ := ⟨_, rfl⟩
  rw [← hδ] at hδpos
  have hδM : δ * M ^ 35 = 1 := by rw [hδ]; exact inv_mul_cancel₀ (pow_pos hMpos 35).ne'
  set x : ℝ := M ^ (-10 : ℝ) with hxdef
  have hxpos : 0 < x := Real.rpow_pos_of_pos hMpos _
  have hxM : x * M ^ 10 = 1 := by
    rw [hxdef, show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_pos hMpos 10).ne'
  have h70 : M ^ (70 : ℝ) = M ^ 35 * M ^ 35 := by
    rw [show (70 : ℝ) = ((70 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h35 : M ^ (35 : ℝ) = M ^ 35 := by
    rw [show (35 : ℝ) = ((35 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set n : ℕ := ⌈M ^ 10⌉₊ with hn
  set j : ℕ := ⌈M⌉₊ + 1 with hj
  set a : ℕ → ℝ := fun k => ((H.omegaSet M (1 + (k : ℝ) * δ)).card : ℝ) with ha
  have ha0 : 1 ≤ a 0 := by
    have hmem : (0 : AddChar G ℂ) ∈ H.omegaSet M (1 + ((0 : ℕ) : ℝ) * δ) :=
      zero_mem_dualBox H.axis fun i =>
        div_nonneg (mul_nonneg (by simp) (Real.rpow_nonneg hMpos.le _)) (hval.2 i).1.le
    show (1 : ℝ) ≤ ((H.omegaSet M (1 + ((0 : ℕ) : ℝ) * δ)).card : ℝ)
    exact_mod_cast Finset.card_pos.2 ⟨0, hmem⟩
  have hnx : 1 ≤ (n : ℝ) * x := by
    have h1 : M ^ 10 ≤ (n : ℝ) := Nat.le_ceil _
    calc (1 : ℝ) = x * M ^ 10 := hxM.symm
      _ ≤ x * n := mul_le_mul_of_nonneg_left h1 hxpos.le
      _ = n * x := mul_comm _ _
  have hB : a (n * j) ≤ (Fintype.card G : ℝ) := by
    have h1 : (H.omegaSet M (1 + ((n * j : ℕ) : ℝ) * δ)).card ≤ Fintype.card G :=
      (Finset.card_le_univ _).trans (le_of_eq AddChar.card_eq)
    show ((H.omegaSet M (1 + ((n * j : ℕ) : ℝ) * δ)).card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast h1
  obtain ⟨k, hk, hstep⟩ := arp11_growth_chain a x _ hxpos.le ha0 n j hnx hB (arp11_card_lt_two_pow hlog)
  have hkδ0 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδpos.le
  refine ⟨1 + (k : ℝ) * δ, ?_⟩
  unfold AngularHost.IsAdmissibleScaling
  refine ⟨by linarith, ?_, ?_⟩
  · have hk' : (k : ℝ) ≤ (n : ℝ) * (j : ℝ) := by exact_mod_cast hk.le
    have hn' : (n : ℝ) ≤ M ^ 10 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hj' : (j : ℝ) ≤ M + 2 := by
      have := (Nat.ceil_lt_add_one hMpos.le).le
      rw [hj]; push_cast; linarith
    have hM10 : (1 : ℝ) ≤ M ^ 10 := one_le_pow₀ (by linarith)
    have hM11 : (0 : ℝ) < M ^ 11 := pow_pos hMpos 11
    have hnj : (n : ℝ) * j ≤ 4 * M ^ 11 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      calc (n : ℝ) * j ≤ (M ^ 10 + 1) * (M + 2) := mul_le_mul hn' hj' hj0 (by linarith)
        _ ≤ (2 * M ^ 10) * (2 * M) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        _ = 4 * M ^ 11 := by ring
    have h24 : (4 : ℝ) ≤ M ^ 24 := by
      calc (4 : ℝ) ≤ 2 ^ 24 := by norm_num
        _ ≤ M ^ 24 := pow_le_pow_left₀ (by norm_num) hM 24
    have hnn : (0 : ℝ) ≤ 4 * M ^ 11 * δ := mul_nonneg (by linarith) hδpos.le
    have h1 : (k : ℝ) * δ ≤ 4 * M ^ 11 * δ := mul_le_mul_of_nonneg_right (hk'.trans hnj) hδpos.le
    have h2 : 4 * M ^ 11 * δ * M ^ 24 = 4 := by
      calc 4 * M ^ 11 * δ * M ^ 24 = 4 * (δ * M ^ 35) := by ring
        _ = 4 := by rw [hδM]; ring
    have h3 : 4 * M ^ 11 * δ * 4 ≤ 4 * M ^ 11 * δ * M ^ 24 := mul_le_mul_of_nonneg_left h24 hnn
    linarith
  · refine le_trans ?_ hstep
    show _ ≤ ((H.omegaSet M (1 + ((k + 1 : ℕ) : ℝ) * δ)).card : ℝ)
    refine Nat.cast_le.2 (Finset.card_le_card ?_)
    intro e he
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 he
    have h1 := add_mem_dualBox H.axis hb hc
    refine dualBox_mono H.axis (fun i => ?_) h1
    show (1 + (k : ℝ) * δ) * M ^ (70 : ℝ) / H.radius i + M ^ (35 : ℝ) / H.radius i ≤
      (1 + ((k + 1 : ℕ) : ℝ) * δ) * M ^ (70 : ℝ) / H.radius i
    rw [h70, h35]
    have he : (1 + ((k + 1 : ℕ) : ℝ) * δ) * (M ^ 35 * M ^ 35) / H.radius i =
        (1 + (k : ℝ) * δ) * (M ^ 35 * M ^ 35) / H.radius i + δ * M ^ 35 * M ^ 35 / H.radius i := by
      push_cast; ring
    refine le_of_eq ?_
    rw [he, hδM, one_mul]

end Hosts

end LeanProofs.E142.ReplicaPermutation
