import LeanProofs.E142.ReplicaPermutation.Lemma220
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# replica-permutation, Lemmas 2.22 and 2.23

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.1660-1707. The proofs are the paper's:
(a) by direct expansion and data processing for relative entropy under convolution (here from the log-sum
inequality); (b) left by Jensen for `exp`, right by the choice `T ∝ P e^{γu} z` in the variational formula.
Lemma 2.23 is (b) at `γ = 1`, `z = |F̂|²`, with Lemma 2.20.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy LeanProofs.FinAnalysis

section KL

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α]

lemma arp11_kl_term {p q : α → ℝ} (h : AbsCont p q) (b : α) :
    p b * Real.log (p b / q b) = p b * Real.log (p b) - p b * Real.log (q b) := by
  by_cases hp : p b = 0
  · rw [hp]; ring
  · have hq : q b ≠ 0 := fun hq => hp (h b hq)
    rw [Real.log_div hp hq]; ring

lemma arp11_sum_mul_log (p : α → ℝ) : ∑ b, p b * Real.log (p b) = -entropy p := by
  unfold entropy
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [Real.negMulLog]; ring

lemma arp11_klReal_eq {p q : α → ℝ} (h : AbsCont p q) :
    klReal p q = -entropy p - ∑ b, p b * Real.log (q b) := by
  unfold klReal
  rw [sum_congr rfl fun b _ => arp11_kl_term h b, sum_sub_distrib, arp11_sum_mul_log]

/-- Gibbs: relative entropy is nonnegative. -/
theorem arp11_klReal_nonneg {p q : α → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : AbsCont p q) :
    0 ≤ klReal p q := by
  have hg := arp11_gibbs hp hq.1
    (fun t ht => lt_of_le_of_ne (hq.1 t) fun h0 => ht.ne' (h t h0.symm))
  rw [hq.2, Real.log_one] at hg
  rw [arp11_klReal_eq h]
  linarith

/-- The log-sum inequality. -/
theorem arp11_log_sum {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, b i = 0 → a i = 0) :
    (∑ i, a i) * Real.log ((∑ i, a i) / ∑ i, b i) ≤ ∑ i, a i * Real.log (a i / b i) := by
  by_cases hA : ∑ i, a i = 0
  · have h0 : ∀ i, a i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 hA i (mem_univ i)
    rw [hA, zero_mul]
    exact le_of_eq (sum_eq_zero fun i _ => by rw [h0 i, zero_mul]).symm
  · have hApos : 0 < ∑ i, a i := lt_of_le_of_ne (sum_nonneg fun i _ => ha i) (Ne.symm hA)
    obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      exact hA (sum_eq_zero fun i _ => not_not.1 fun hi => h ⟨i, hi⟩)
    have hBpos : 0 < ∑ i, b i :=
      lt_of_lt_of_le (lt_of_le_of_ne (hb i₀) fun h0 => hi₀ (hab i₀ h0.symm))
        (single_le_sum (fun i _ => hb i) (mem_univ i₀))
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ i, a i := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i, b i := ⟨_, rfl⟩
    rw [← hAdef] at hApos ⊢
    rw [← hBdef] at hBpos ⊢
    have hp : IsLaw (fun i => a i / A) :=
      ⟨fun i => div_nonneg (ha i) hApos.le, by rw [← sum_div, ← hAdef]; exact div_self hApos.ne'⟩
    have hq : IsLaw (fun i => b i / B) :=
      ⟨fun i => div_nonneg (hb i) hBpos.le, by rw [← sum_div, ← hBdef]; exact div_self hBpos.ne'⟩
    have hac : AbsCont (fun i => a i / A) (fun i => b i / B) := by
      intro i hi
      have hbi : b i = 0 := by
        rcases div_eq_zero_iff.1 hi with h | h
        · exact h
        · exact absurd h hBpos.ne'
      show a i / A = 0
      rw [hab i hbi, zero_div]
    have hkl : 0 ≤ ∑ i, a i / A * Real.log (a i / A / (b i / B)) := arp11_klReal_nonneg hp hq hac
    have hterm : ∀ i, a i / A * Real.log (a i / A / (b i / B)) =
        (a i * Real.log (a i / b i) - a i * Real.log (A / B)) / A := by
      intro i
      by_cases hi : a i = 0
      · rw [hi]; simp
      · have hbi : b i ≠ 0 := fun h => hi (hab i h)
        rw [div_div_div_comm, Real.log_div (div_ne_zero hi hbi) (div_ne_zero hApos.ne' hBpos.ne')]
        ring
    rw [sum_congr rfl fun i _ => hterm i, ← sum_div, sum_sub_distrib, ← sum_mul, ← hAdef] at hkl
    have h2 := mul_nonneg hkl hApos.le
    rw [div_mul_cancel₀ _ hApos.ne'] at h2
    linarith

end KL

section Conv

set_option linter.unusedSectionVars false

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma arp11_sum_shift (N : Γ → ℝ) (x : Γ) : ∑ y, N (y - x) = ∑ y, N y :=
  Equiv.sum_comp (Equiv.subRight x) N

lemma arp11_absCont_conv {T P N : Γ → ℝ} (hP : IsLaw P) (hN : IsLaw N) (h : AbsCont T P) :
    AbsCont (lawConv T N) (lawConv P N) := by
  intro y hy
  have h0 : ∀ b, P b * N (y - b) = 0 := fun b =>
    (sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (hP.1 b) (hN.1 _)).1 hy b (mem_univ b)
  show ∑ b, T b * N (y - b) = 0
  refine sum_eq_zero fun b _ => ?_
  rcases mul_eq_zero.1 (h0 b) with hb | hb
  · rw [h b hb, zero_mul]
  · rw [hb, mul_zero]

/-- Data processing for relative entropy under convolution with `N`. -/
theorem arp11_kl_conv_le {T P N : Γ → ℝ} (hT : IsLaw T) (hP : IsLaw P) (hN : IsLaw N) (h : AbsCont T P) :
    klReal (lawConv T N) (lawConv P N) ≤ klReal T P := by
  have h1 : ∀ y, lawConv T N y * Real.log (lawConv T N y / lawConv P N y) ≤
      ∑ x, T x * N (y - x) * Real.log (T x / P x) := by
    intro y
    have hls : (∑ x, T x * N (y - x)) * Real.log ((∑ x, T x * N (y - x)) / ∑ x, P x * N (y - x)) ≤
        ∑ x, T x * N (y - x) * Real.log (T x * N (y - x) / (P x * N (y - x))) :=
      arp11_log_sum (a := fun x => T x * N (y - x)) (b := fun x => P x * N (y - x))
        (fun x => mul_nonneg (hT.1 x) (hN.1 _)) (fun x => mul_nonneg (hP.1 x) (hN.1 _))
        (fun x hx => by
          show T x * N (y - x) = 0
          rcases mul_eq_zero.1 hx with hb | hb
          · rw [h x hb, zero_mul]
          · rw [hb, mul_zero])
    have hterm : ∀ x, T x * N (y - x) * Real.log (T x * N (y - x) / (P x * N (y - x))) =
        T x * N (y - x) * Real.log (T x / P x) := by
      intro x
      by_cases hn : N (y - x) = 0
      · rw [hn]; simp
      · rw [mul_div_mul_right _ _ hn]
    rw [sum_congr rfl fun x _ => hterm x] at hls
    exact hls
  unfold klReal
  calc ∑ y, lawConv T N y * Real.log (lawConv T N y / lawConv P N y)
      ≤ ∑ y, ∑ x, T x * N (y - x) * Real.log (T x / P x) := sum_le_sum fun y _ => h1 y
    _ = ∑ x, ∑ y, T x * N (y - x) * Real.log (T x / P x) := sum_comm
    _ = ∑ x, T x * Real.log (T x / P x) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, ← mul_sum, arp11_sum_shift, hN.2, mul_one]

/-- Lemma 2.22(a), the identity `E_T u = h_N(T) + D_P(T)`. -/
theorem arp11_proj_identity {T P N : Γ → ℝ} (hT : IsLaw T) (hP : IsLaw P) (hN : IsLaw N)
    (h : AbsCont T P) :
    ∑ x, T x * projU N P x = noiseScore N T + klReal (lawConv T N) (lawConv P N) := by
  have hac := arp11_absCont_conv (T := T) hP hN h
  have hQpos : ∀ x y, T x ≠ 0 → N (y - x) ≠ 0 → lawConv P N y ≠ 0 := by
    intro x y hx hn hQ
    have h0 := (sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (hP.1 b) (hN.1 (y - b))).1 hQ x
      (mem_univ x)
    rcases mul_eq_zero.1 h0 with hb | hb
    · exact hx (h x hb)
    · exact hn hb
  have hterm : ∀ x y, T x * (N (y - x) * Real.log (N (y - x) / lawConv P N y)) =
      T x * (N (y - x) * Real.log (N (y - x))) - T x * N (y - x) * Real.log (lawConv P N y) := by
    intro x y
    by_cases hx : T x = 0
    · rw [hx]; ring
    · by_cases hn : N (y - x) = 0
      · rw [hn]; ring
      · rw [Real.log_div hn (hQpos x y hx hn)]; ring
  have hN' : ∀ x, ∑ y, N (y - x) * Real.log (N (y - x)) = -entropy N := fun x =>
    (Equiv.sum_comp (Equiv.subRight x) fun w => N w * Real.log (N w)).trans (arp11_sum_mul_log N)
  have h1 : ∑ x, T x * projU N P x = ∑ x, ∑ y, (T x * (N (y - x) * Real.log (N (y - x))) -
      T x * N (y - x) * Real.log (lawConv P N y)) := by
    refine sum_congr rfl fun x _ => ?_
    show T x * ∑ y, N (y - x) * Real.log (N (y - x) / lawConv P N y) = _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => hterm x y
  have h2 : ∑ x, ∑ y, T x * (N (y - x) * Real.log (N (y - x))) = -entropy N := by
    calc ∑ x, ∑ y, T x * (N (y - x) * Real.log (N (y - x))) = ∑ x, T x * -entropy N :=
          sum_congr rfl fun x _ => by rw [← mul_sum, hN' x]
      _ = -entropy N := by rw [← sum_mul, hT.2, one_mul]
  have h3 : ∑ x, ∑ y, T x * N (y - x) * Real.log (lawConv P N y) =
      ∑ y, lawConv T N y * Real.log (lawConv P N y) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    show ∑ x, T x * N (y - x) * Real.log (lawConv P N y) =
      (∑ x, T x * N (y - x)) * Real.log (lawConv P N y)
    rw [sum_mul]
  rw [h1, arp11_klReal_eq hac]
  unfold noiseScore
  simp only [sum_sub_distrib]
  rw [h2, h3]
  ring

end Conv

section Proj

set_option linter.unusedSectionVars false

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma arp11_klReal_self (q : Γ → ℝ) : klReal q q = 0 := by
  unfold klReal
  refine sum_eq_zero fun b _ => ?_
  by_cases hb : q b = 0
  · rw [hb, zero_mul]
  · rw [div_self hb, Real.log_one, mul_zero]

/-- Lemma 2.22(a), "in particular": `E_P u = h_N(P)`. -/
theorem arp11_proj_self {P N : Γ → ℝ} (hP : IsLaw P) (hN : IsLaw N) :
    ∑ x, P x * projU N P x = noiseScore N P := by
  rw [arp11_proj_identity hP hP hN (fun _ h => h), arp11_klReal_self, add_zero]

/-- Lemma 2.22(b), left inequality (Jensen). -/
theorem arp11_proj_left {P N : Γ → ℝ} (hP : IsLaw P) (hN : IsLaw N) (γ : ℝ) {z : Γ → ℝ}
    (hz : ∀ x, 0 ≤ z x) : projVal N γ z P ≤ ∑ x, P x * Real.exp (γ * projU N P x) * z x := by
  classical
  unfold projVal
  split_ifs with hzero
  · exact sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hP.1 x) (Real.exp_pos _).le) (hz x)
  · have hzero' : ∀ x, P x ≠ 0 → z x ≠ 0 := fun x hx hzx => hzero ⟨x, hx, hzx⟩
    have hJ : Real.exp (∑ x, P x • (Real.log (z x) + γ * projU N P x)) ≤
        ∑ x, P x • Real.exp (Real.log (z x) + γ * projU N P x) :=
      convexOn_exp.map_sum_le (fun x _ => hP.1 x) hP.2 (fun x _ => Set.mem_univ _)
    have e1 : ∑ x, P x • (Real.log (z x) + γ * projU N P x) =
        ∑ x, P x * Real.log (z x) + γ * noiseScore N P := by
      have h1 : ∀ x, P x • (Real.log (z x) + γ * projU N P x) =
          P x * Real.log (z x) + γ * (P x * projU N P x) := fun x => by
        rw [smul_eq_mul]; ring
      rw [sum_congr rfl fun x _ => h1 x, sum_add_distrib, ← mul_sum, arp11_proj_self hP hN]
    have e2 : ∀ x, P x • Real.exp (Real.log (z x) + γ * projU N P x) =
        P x * Real.exp (γ * projU N P x) * z x := by
      intro x
      by_cases hx : P x = 0
      · rw [hx, zero_smul, zero_mul, zero_mul]
      · have hzx : 0 < z x := lt_of_le_of_ne (hz x) (Ne.symm (hzero' x hx))
        rw [smul_eq_mul, Real.exp_add, Real.exp_log hzx]; ring
    rw [e1, sum_congr rfl fun x _ => e2 x] at hJ
    exact hJ

/-- Lemma 2.22(b), right inequality: the sum is at most every upper bound of
`exp(E_T log z + γ h_N(T))`, `T ≪ P`. -/
theorem arp11_proj_right {P N : Γ → ℝ} (hP : IsLaw P) (hN : IsLaw N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {z : Γ → ℝ} (hz : ∀ x, 0 ≤ z x) {c : ℝ}
    (hc : ∀ T : Γ → ℝ, IsLaw T → AbsCont T P → projVal N γ z T ≤ c) :
    ∑ x, P x * Real.exp (γ * projU N P x) * z x ≤ c := by
  classical
  have hc0 : 0 ≤ c := by
    refine le_trans ?_ (hc P hP fun _ h => h)
    unfold projVal
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  obtain ⟨w, hw⟩ : ∃ w : Γ → ℝ, w = fun x => P x * Real.exp (γ * projU N P x) * z x := ⟨_, rfl⟩
  have hwx : ∀ x, w x = P x * Real.exp (γ * projU N P x) * z x := fun x => by rw [hw]
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    rw [hwx]; exact mul_nonneg (mul_nonneg (hP.1 x) (Real.exp_pos _).le) (hz x)
  rw [← sum_congr rfl fun x _ => hwx x]
  by_cases hS : ∑ x, w x = 0
  · rw [hS]; exact hc0
  · have hSpos : 0 < ∑ x, w x := lt_of_le_of_ne (sum_nonneg fun x _ => hw0 x) (Ne.symm hS)
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ x, w x := ⟨_, rfl⟩
    rw [← hSdef] at hSpos ⊢
    obtain ⟨T, hTdef⟩ : ∃ T : Γ → ℝ, T = fun x => w x / S := ⟨_, rfl⟩
    have hTx : ∀ x, T x = w x / S := fun x => by rw [hTdef]
    have hTlaw : IsLaw T := by
      refine ⟨fun x => by rw [hTx]; exact div_nonneg (hw0 x) hSpos.le, ?_⟩
      rw [sum_congr rfl fun x _ => hTx x, ← sum_div, ← hSdef]
      exact div_self hSpos.ne'
    have hTP : AbsCont T P := by
      intro x hx
      rw [hTx, hwx, hx, zero_mul, zero_mul, zero_div]
    have hTz : ¬∃ x, T x ≠ 0 ∧ z x = 0 := by
      rintro ⟨x, hx, hzx⟩
      apply hx
      rw [hTx, hwx, hzx, mul_zero, zero_div]
    have hval := hc T hTlaw hTP
    unfold projVal at hval
    rw [if_neg hTz] at hval
    refine le_trans (le_trans (le_of_eq (Real.exp_log hSpos).symm) (Real.exp_le_exp.2 ?_)) hval
    have hid := arp11_proj_identity hTlaw hP hN hTP
    have hDP := arp11_kl_conv_le hTlaw hP hN hTP
    have hKL0 := arp11_klReal_nonneg hTlaw hP hTP
    have hterm : ∀ x, T x * Real.log (T x / P x) =
        γ * (T x * projU N P x) + T x * Real.log (z x) - T x * Real.log S := by
      intro x
      by_cases hx : T x = 0
      · rw [hx]; ring
      · have hPx : P x ≠ 0 := fun h => hx (hTP x h)
        have hzx : z x ≠ 0 := fun h => hTz ⟨x, hx, h⟩
        have hq : T x / P x = Real.exp (γ * projU N P x) * z x / S := by
          rw [hTx, hwx, div_right_comm, mul_assoc, mul_div_cancel_left₀ _ hPx]
        rw [hq, Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hzx) hSpos.ne',
          Real.log_mul (Real.exp_pos _).ne' hzx, Real.log_exp]
        ring
    have hkey : klReal T P =
        γ * ∑ x, T x * projU N P x + ∑ x, T x * Real.log (z x) - Real.log S := by
      unfold klReal
      rw [sum_congr rfl fun x _ => hterm x, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
        hTlaw.2, one_mul]
    rw [hid] at hkey
    nlinarith [mul_nonneg hγ0 (sub_nonneg.2 hDP), mul_nonneg (sub_nonneg.2 hγ1) hKL0]

end Proj

/-- **Lemma 2.22** (`lem:proj-duality`, l.1660-1673), proved. -/
theorem lemma_2_22 : Lemma_2_22 := by
  intro Γ _ _ P N hP hN
  exact ⟨fun T hT hTP => ⟨arp11_proj_identity hT hP hN hTP,
      arp11_klReal_nonneg (isLaw_lawConv hT hN) (isLaw_lawConv hP hN) (arp11_absCont_conv hP hN hTP),
      arp11_kl_conv_le hT hP hN hTP⟩,
    arp11_proj_self hP hN,
    fun γ z hγ0 hγ1 hz => ⟨arp11_proj_left hP hN γ hz, fun c hc => arp11_proj_right hP hN hγ0 hγ1 hz hc⟩⟩

/-- Lemma 2.23 with the explicit constant `3` (`lem:proj-l2`, l.1695-1700), proved from Lemma 2.22(b) at `γ = 1`
and Lemma 2.20. -/
theorem lemma_2_23_explicit : Lemma_2_23_explicit := by
  obtain ⟨M₀, h220⟩ := lemma_2_20
  refine ⟨max M₀ 1, ?_⟩
  intro G _ _ M hM hlog H hval hreg c hc P hP F hF
  classical
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hc1 : 1 ≤ c := hc.1
  have hN : IsLaw (H.noise M c) :=
    isLaw_uniformOn _ ⟨0, zero_mem_dualBox H.axis fun i =>
      div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hMpos.le _)) (hval.2 i).1.le⟩
  have hz : ∀ x : AddChar G ℂ, 0 ≤ ‖ftC F x‖ ^ 2 := fun x => by positivity
  have hgoal : ∑ x, P x * Real.exp (projU (H.noise M c) P x) * ‖ftC F x‖ ^ 2 =
      ∑ x, P x * Real.exp (1 * projU (H.noise M c) P x) * ‖ftC F x‖ ^ 2 := by
    simp only [one_mul]
  rw [hgoal]
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hvolpos : 0 < H.volume := by
    have hmem : (0 : G) ∈ H.dilate 1 :=
      H.zero_mem_dilate fun i => by rw [one_mul]; exact (hval.2 i).1.le
    have h1 : (0 : ℝ) < ((H.dilate 1).card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨0, hmem⟩
    exact div_pos h1 hcard
  have hE0 : 0 ≤ 𝔼 x, ‖F x‖ ^ 2 := Finset.expect_nonneg fun x _ => by positivity
  have hδ0 : (0 : ℝ) ≤ M ^ (-10 : ℝ) := Real.rpow_nonneg hMpos.le _
  refine arp11_proj_right hP hN zero_le_one le_rfl hz fun T hT _ => ?_
  unfold projVal
  split_ifs with hzero
  · exact mul_nonneg (by linarith) (mul_nonneg hvolpos.le hE0)
  · have hFT : ∀ γ, T γ ≠ 0 → ftC F γ ≠ 0 := by
      intro γ hγ hF0
      refine hzero ⟨γ, hγ, ?_⟩
      show ‖ftC F γ‖ ^ 2 = 0
      rw [hF0, norm_zero]
      norm_num
    have h := h220 G M hM0 hlog H hval hreg c hc F hF T hT hFT
    -- `F ≠ 0`, hence `𝔼 |F|² > 0`
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ, T γ ≠ 0 := by
      by_contra hno
      have h0 : ∑ γ, T γ = 0 := sum_eq_zero fun γ _ => not_not.1 fun hγ => hno ⟨γ, hγ⟩
      linarith [hT.2]
    have hEpos : 0 < 𝔼 x, ‖F x‖ ^ 2 := by
      refine lt_of_le_of_ne hE0 fun h0 => hFT γ₀ hγ₀ ?_
      have hsum : ∑ x, ‖F x‖ ^ 2 = 0 := by
        have h1 := h0.symm
        rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at h1
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd h1 hcard.ne'
      have hF0 : ∀ x, F x = 0 := fun x => by
        have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 hsum x (mem_univ x)
        exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
      unfold ftC
      exact Finset.expect_eq_zero fun x _ => by rw [hF0 x, zero_mul]
    have hCpos : 0 < (1 + 3 * M ^ (-10 : ℝ)) * (H.volume * 𝔼 x, ‖F x‖ ^ 2) :=
      mul_pos (by linarith) (mul_pos hvolpos hEpos)
    have hexp : ∑ x, T x * Real.log (‖ftC F x‖ ^ 2) + 1 * noiseScore (H.noise M c) T =
        2 * ∑ γ, T γ * Real.log ‖ftC F γ‖ + noiseScore (H.noise M c) T := by
      rw [one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    show Real.exp (∑ x, T x * Real.log (‖ftC F x‖ ^ 2) + 1 * noiseScore (H.noise M c) T) ≤
      (1 + 3 * M ^ (-10 : ℝ)) * (H.volume * 𝔼 x, ‖F x‖ ^ 2)
    rw [hexp]
    calc Real.exp (2 * ∑ γ, T γ * Real.log ‖ftC F γ‖ + noiseScore (H.noise M c) T)
        ≤ Real.exp (Real.log ((1 + 3 * M ^ (-10 : ℝ)) * (H.volume * 𝔼 x, ‖F x‖ ^ 2))) :=
          Real.exp_le_exp.2 h
      _ = (1 + 3 * M ^ (-10 : ℝ)) * (H.volume * 𝔼 x, ‖F x‖ ^ 2) := Real.exp_log hCpos

/-- **Lemma 2.23** (`lem:proj-l2`, l.1695-1700) as printed, with the `O(M^{-10})` an absolute constant times
`M^{-10}`: from the explicit form with `C = 3`. -/
theorem lemma_2_23 : Lemma_2_23 := ⟨3, by norm_num, lemma_2_23_explicit⟩

end LeanProofs.E142.ReplicaPermutation
