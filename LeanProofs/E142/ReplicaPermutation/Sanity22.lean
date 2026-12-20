import LeanProofs.E142.ReplicaPermutation.Statements23
import LeanProofs.E142.ReplicaPermutation.Statements24
import LeanProofs.Common.EntropySanity
import LeanProofs.E142.ReplicaPermutation.Lemma219a


open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

/-! ## Sanity lemmas -/

/-- One bit is `log 2` nats. -/
theorem bit_log_two : bit (Real.log 2) = 1 := by
  unfold bit
  exact div_self (Real.log_pos (by norm_num)).ne'

theorem bit_zero : bit 0 = 0 := by
  unfold bit
  exact zero_div _

section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The point mass at `0` is a symmetric noise. -/
theorem isSymmLaw_pointLaw_zero : IsSymmLaw (pointLaw (0 : G)) := by
  classical
  refine ⟨isLaw_pointLaw 0, fun a => ?_⟩
  unfold pointLaw
  simp [neg_eq_zero]

/-- `0 ∈ B^{[u]}` for every `u` ("including `0`", l.804). -/
theorem zero_mem_sumsUpTo (B : G → ℝ) (u : ℕ) : (0 : G) ∈ sumsUpTo B u := by
  show ∃ l : List G, l.length ≤ u ∧ (∀ x ∈ l, B x ≠ 0) ∧ l.sum = 0
  exact ⟨[], Nat.zero_le _, fun x hx => (List.not_mem_nil hx).elim, rfl⟩

/-- `B^{[u]}` grows with `u`. -/
theorem sumsUpTo_mono (B : G → ℝ) {u v : ℕ} (h : u ≤ v) : sumsUpTo B u ⊆ sumsUpTo B v := by
  rintro g ⟨l, hl, hB, rfl⟩
  exact ⟨l, hl.trans h, hB, rfl⟩

/-- The trivial extension `δ_0` is supported in `N^{[u]} + Box_u` on any number of axes. -/
theorem suppInBox_pointLaw (N : G → ℝ) (u r : ℕ) : SuppInBox N (pointLaw 0) u r := by
  classical
  refine ⟨fun _ => 0, fun a ha => ?_⟩
  have h0 : a = 0 := by
    by_contra h
    exact ha (by simp [pointLaw, h])
  refine ⟨0, zero_mem_sumsUpTo N u, 0, ?_, by rw [h0, add_zero]⟩
  refine (mem_intBox_iff (fun _ : Fin r => (0 : G)) (fun _ => u) 0).2 ⟨fun _ => 0, ?_, ?_⟩
  · simp [idxBox, Fintype.mem_piFinset]
  · simp [axSum]

/-- `p_N(δ_0) = 0` (l.1021). -/
theorem extCost_pointLaw (B₀ : ℝ) (N : G → ℝ) : extCost B₀ N (pointLaw 0) = 0 := by
  unfold extCost
  exact if_pos rfl

/-- `S_0 = X`: the sign pattern on the cube of dimension `0` is `+`. -/
theorem cubeNeg_zero (v : Fin 0 → Bool) : cubeNeg 0 v = false := by
  unfold cubeNeg
  simp

/-- `S_1 = X - X'`: on the cube of dimension `1` the vertex `1` carries the sign `-` and the vertex `0` the sign `+`. -/
theorem cubeNeg_one : cubeNeg 1 (fun _ => true) = true ∧ cubeNeg 1 (fun _ => false) = false := by
  constructor <;> decide

/-- Rescaling by `1` does not change the dilates. -/
theorem AngularHost.dilate_rescale_one (H : AngularHost G) (v : ℝ) : (H.rescale 1).dilate v = H.dilate v := by
  rw [AngularHost.dilate_rescale, mul_one]

end

/-! ## Non-vacuity witnesses -/

theorem lemma_2_7_nonvacuous : ∃ M : ℝ, Real.logb 2 (Fintype.card Unit) ≤ M ∧
    ∃ (r : Unit × Unit → ℝ) (N : Unit → ℝ), IsLaw r ∧ IsLaw N :=
  ⟨0, by rw [Fintype.card_unit, Nat.cast_one, Real.logb_one], pointLaw ((), ()), pointLaw (),
    isLaw_pointLaw _, isLaw_pointLaw _⟩

/-- Parameters for Proposition 2.8 exist, and for every `ε_0 > 0` the scalar hypotheses and the ladder
(sec2-ladder-abs) can be met (with the trivial noises on the trivial group). -/
theorem proposition_2_8_nonvacuous :
    (∃ C lam C₀ : ℝ, 2 < C ∧ 1 < lam ∧ lam < C / 2 ∧ 1 ≤ C₀) ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ (H₀ Dstar A η ε : ℝ) (J : ℕ), 1 ≤ H₀ ∧ 1 ≤ Dstar ∧ A ≤ 1 * H₀ ∧ 0 < η ∧ η ≤ 1 ∧
      0 < ε ∧ ε ≤ ε₀ ∧ 1 ≤ J ∧ Real.log (3 * 1 / η) ≤ J * Real.sqrt ε ∧
      ∃ (R : ℕ → Unit → ℝ) (Rstar : Unit → ℝ), (∀ v, IsLaw (R v)) ∧ IsLaw Rstar ∧
        (∀ v, noiseScore (R (v + 1)) (R v) ≤ H₀ * ε) ∧ (∀ v, noiseScore Rstar (R v) ≤ H₀ * ε) := by
  refine ⟨⟨3, 5 / 4, 1, by norm_num, by norm_num, by norm_num, le_rfl⟩, fun ε₀ hε₀ => ?_⟩
  have hsq : 0 < Real.sqrt ε₀ := Real.sqrt_pos.2 hε₀
  have hscore : noiseScore (pointLaw (0 : Unit)) (pointLaw (0 : Unit)) = 0 := by
    rw [noiseScore_pointLaw_zero, entropy_pointLaw]
  refine ⟨1, 1, 0, 1, ε₀, ⌈Real.log 3 / Real.sqrt ε₀⌉₊ + 1, le_rfl, le_rfl, by norm_num, by norm_num,
    le_rfl, hε₀, le_rfl, Nat.le_add_left _ _, ?_, fun _ => pointLaw 0, pointLaw 0,
    fun _ => isLaw_pointLaw _, isLaw_pointLaw _, fun _ => ?_, fun _ => ?_⟩
  · have h1 : Real.log 3 / Real.sqrt ε₀ ≤ (⌈Real.log 3 / Real.sqrt ε₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : Real.log 3 ≤ (⌈Real.log 3 / Real.sqrt ε₀⌉₊ : ℝ) * Real.sqrt ε₀ := by
      rw [← div_le_iff₀ hsq]; exact h1
    have h3 : (3 * 1 / 1 : ℝ) = 3 := by norm_num
    rw [h3]
    push_cast
    linarith
  · show noiseScore (pointLaw (0 : Unit)) (pointLaw (0 : Unit)) ≤ 1 * ε₀
    rw [hscore]; linarith
  · show noiseScore (pointLaw (0 : Unit)) (pointLaw (0 : Unit)) ≤ 1 * ε₀
    rw [hscore]; linarith

theorem lemma_2_9_nonvacuous : ∃ α γ : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < γ ∧ γ < 1 / 4 ∧
    ∃ P X : Unit → ℝ, IsSymmLaw P ∧ IsLaw X :=
  ⟨1 / 4, 1 / 8, by norm_num, le_rfl, by norm_num, by norm_num, pointLaw 0, pointLaw 0,
    isSymmLaw_pointLaw_zero, isLaw_pointLaw _⟩

theorem lemma_2_10_nonvacuous : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ M : ℝ, 1 ≤ M → ∃ B₀ : ℝ, 1 ≤ B₀ ∧ B₀ ≤ 2 * M ∧
    ∃ (N : Unit → ℝ) (r : Unit × Unit → ℝ), IsSymmLaw N ∧ IsLaw r :=
  ⟨1, by norm_num, le_rfl, fun M hM => ⟨1, le_rfl, by linarith, pointLaw 0, pointLaw ((), ()),
    isSymmLaw_pointLaw_zero, isLaw_pointLaw _⟩⟩

theorem theorem_2_11_nonvacuous : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
    ∃ (N : Unit → ℝ) (r : Unit × Unit → ℝ) (E : ℝ), IsSymmLaw N ∧ IsLaw r ∧ 0 ≤ E :=
  ⟨1, by norm_num, le_rfl, pointLaw 0, pointLaw ((), ()), 0, isSymmLaw_pointLaw_zero, isLaw_pointLaw _,
    le_rfl⟩

theorem theorem_2_12_nonvacuous : ∃ D σ : ℝ, 0 < D ∧ 0 < σ ∧ σ ≤ 1 ∧ ∀ M : ℝ, 2 ≤ M →
    ∃ (J : ℕ) (H₀ : ℝ), 1 ≤ J ∧ (2 : ℝ) ^ J ≤ M ^ D ∧ 1 ≤ H₀ ∧ H₀ ≤ 2 * M := by
  refine ⟨1, 1, by norm_num, by norm_num, le_rfl, fun M hM => ⟨1, 1, le_rfl, ?_, le_rfl, by linarith⟩⟩
  rw [Real.rpow_one]
  norm_num
  exact hM

theorem lemma_2_14_nonvacuous : ∃ (P : Unit → ℝ), IsLaw P ∧
    CondCopies P (fun _ : Unit => ((0 : Unit), ())) (fun _ => ((), (0 : Unit)))
      (fun (_ : Fin 1) (_ : Unit) => ((0 : Unit), ())) := by
  classical
  refine ⟨pointLaw (), isLaw_pointLaw _, ?_⟩
  intro x b xs
  have hx : x = ((0 : Unit), ()) := Subsingleton.elim _ _
  have hb : b = ((), (0 : Unit)) := Subsingleton.elim _ _
  have hxs : xs = fun _ => ((0 : Unit), ()) := Subsingleton.elim _ _
  subst hx hb hxs
  simp [pr, pointLaw]

theorem lemma_2_15_nonvacuous : ∃ (D : ℝ) (K : ℕ), 1 ≤ D ∧ D < K ∧ 4 ≤ Real.log (K / D) ^ ((1 : ℝ) / 3) := by
  refine ⟨1, ⌈Real.exp 64⌉₊, le_rfl, ?_, ?_⟩
  · have h1 : Real.exp 64 ≤ (⌈Real.exp 64⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := Real.add_one_le_exp (64 : ℝ)
    linarith
  · have h1 : Real.exp 64 ≤ (⌈Real.exp 64⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (64 : ℝ) ≤ Real.log ((⌈Real.exp 64⌉₊ : ℝ) / 1) := by
      rw [div_one]
      calc (64 : ℝ) = Real.log (Real.exp 64) := (Real.log_exp 64).symm
        _ ≤ Real.log (⌈Real.exp 64⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos 64) h1
    calc (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ Real.log ((⌈Real.exp 64⌉₊ : ℝ) / 1) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) h2 (by norm_num)

theorem theorem_2_16_nonvacuous : ∃ (Dbg Hbg : ℝ) (K : ℕ), 1 ≤ Dbg ∧ 0 < Hbg ∧ Dbg < K ∧
    4 ≤ Real.log (K / Dbg) ^ ((1 : ℝ) / 3) := by
  obtain ⟨D, K, h1, h2, h3⟩ := lemma_2_15_nonvacuous
  exact ⟨D, 1, K, h1, one_pos, h2, h3⟩

theorem lemma_2_17_nonvacuous : ∃ (Dset : Unit → Finset Unit) (b : ℕ),
    (∀ d, (0 : Unit) ∈ Dset d ∧ ∀ x ∈ Dset d, -x ∈ Dset d) ∧ 1 ≤ b ∧
    ∃ ρ : Unit × Unit → ℝ, IsLaw ρ :=
  ⟨fun _ => {0}, 1, fun _ => ⟨Finset.mem_singleton.2 rfl,
    fun _ _ => Finset.mem_singleton.2 (Subsingleton.elim _ _)⟩, le_rfl, pointLaw ((), ()),
    isLaw_pointLaw _⟩

/-- The trivial host (no axes) on the trivial group is valid and regular for every `M ≥ 1`. -/
theorem lemma_2_19_nonvacuous (M : ℝ) (hM : 1 ≤ M) :
    Real.logb 2 (Fintype.card Unit) ≤ M ∧
      ∃ H : AngularHost Unit, H.IsValid M ∧ H.IsRegular M ∧
        (H.d : ℝ) ≤ M ^ 4 ∧ ∀ i, 0 < H.radius i ∧ H.radius i ≤ 1 / 20 := by
  have hM0 : (0 : ℝ) < M := by linarith
  have hM4 : ((0 : ℕ) : ℝ) ≤ M ^ 4 := by rw [Nat.cast_zero]; positivity
  have hcard : Real.logb 2 (Fintype.card Unit) ≤ M := by
    rw [Fintype.card_unit, Nat.cast_one, Real.logb_one]; linarith
  refine ⟨hcard, ⟨0, Fin.elim0, Fin.elim0⟩, ⟨hM4, fun i => i.elim0⟩, ?_, hM4, fun i => i.elim0⟩
  unfold AngularHost.IsRegular
  have h1 : ∀ u : ℝ, (⟨0, Fin.elim0, Fin.elim0⟩ : AngularHost Unit).dilate u = Finset.univ := by
    intro u
    ext x
    rw [AngularHost.mem_dilate]
    exact ⟨fun _ => Finset.mem_univ _, fun _ i => i.elim0⟩
  rw [h1, h1]
  have h2 : (0 : ℝ) ≤ M ^ (-20 : ℝ) := Real.rpow_nonneg hM0.le _
  have h3 : (0 : ℝ) ≤ ((Finset.univ : Finset Unit).card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h2 h3]

theorem lemma_2_20_nonvacuous (M : ℝ) (hM : 1 ≤ M) :
    ∃ H : AngularHost Unit, H.IsValid M ∧ H.IsRegular M ∧
      ∃ (F : Unit → ℂ) (P : AddChar Unit ℂ → ℝ), (∀ x, F x ≠ 0 → x ∈ H.dilate (1 + M ^ (-30 : ℝ))) ∧ IsLaw P := by
  obtain ⟨_, H, hv, hr, _, _⟩ := lemma_2_19_nonvacuous M hM
  exact ⟨H, hv, hr, fun _ => 0, pointLaw 0, fun x hx => (hx rfl).elim, isLaw_pointLaw _⟩

theorem lemma_2_21_nonvacuous : ∃ (m : ℝ) (V : Finset Unit), 1 ≤ m ∧ V.Nonempty ∧
    ∃ Q : AddChar Unit ℂ → ℝ, IsLaw Q :=
  ⟨1, Finset.univ, le_rfl, Finset.univ_nonempty, pointLaw 0, isLaw_pointLaw _⟩

theorem lemma_2_22_nonvacuous : ∃ (P N T : Unit → ℝ), IsLaw P ∧ IsLaw N ∧ IsLaw T ∧ AbsCont T P :=
  ⟨pointLaw 0, pointLaw 0, pointLaw 0, isLaw_pointLaw _, isLaw_pointLaw _, isLaw_pointLaw _, fun _ h => h⟩

theorem lemma_2_23_nonvacuous (M : ℝ) (hM : 1 ≤ M) :
    ∃ H : AngularHost Unit, H.IsValid M ∧ H.IsRegular M ∧
      ∃ (F : Unit → ℂ) (P : AddChar Unit ℂ → ℝ), (∀ x, F x ≠ 0 → x ∈ H.dilate (1 + M ^ (-30 : ℝ))) ∧ IsLaw P :=
  lemma_2_20_nonvacuous M hM

end LeanProofs.E142.ReplicaPermutation
