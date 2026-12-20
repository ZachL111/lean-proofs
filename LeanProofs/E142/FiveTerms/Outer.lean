import LeanProofs.E142.FiveTerms.Cells
import LeanProofs.E142.FiveTerms.Count
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# five-terms, Lemma 3 (the outer set)

Proof of `Lemma_3` along the paper (page 2): allowed digits, Chebyshev for the weight `W` through the digit
sum `S` (`|W - S| ≤ d/q`), the most populated bin of width `η = 1/(10d)`, Lemma 2 in every digit, and the
digits of `2n` read off the affine residues `R_j`. Constants: `c = 1/500`, `d₀ = 10`.
-/

namespace LeanProofs.E142.FiveTerms

open Finset

/-- The number of allowed words is at least `(1/10) q^d (2/3)^d`. -/
theorem card_dig_pow_ge {q d : ℕ} (hd : 10 ≤ d) (hq : d ^ 2 ≤ q) :
    (1 / 10 : ℝ) * (q : ℝ) ^ d * (2 / 3) ^ d ≤ ((dig q (1 / (10 * d))).card : ℝ) ^ d := by
  have hd1 : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : (d : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by nlinarith
  set η : ℝ := 1 / (10 * d) with hη
  have hη0 : 0 ≤ η := by positivity
  have hdη : (d : ℝ) * η = 1 / 10 := by rw [hη]; field_simp
  have hdq : (d : ℝ) / q ≤ 1 / 10 := by
    rw [div_le_iff₀ hqpos]; nlinarith
  have hD := card_digN_ge (q := q) (η := η) hη0 (by rw [hη]; rw [div_le_iff₀ (by positivity)]; linarith)
  rw [← card_dig hη0] at hD
  set a : ℝ := -(3 * η + 6 / q) with ha
  have hηs : η ≤ 1 / 100 := by rw [hη, div_le_iff₀ (by positivity)]; linarith
  have h6q : 6 / (q : ℝ) ≤ 6 / 100 := by
    rw [div_le_div_iff₀ hqpos (by norm_num)]; nlinarith
  have ha2 : -2 ≤ a := by rw [ha]; linarith
  have hbern := one_add_mul_le_pow ha2 d
  have hda : 1 + (d : ℝ) * a ≥ 1 / 10 := by
    have : (d : ℝ) * (6 / q) = 6 * (d / q) := by ring
    rw [ha]; nlinarith
  have hbase : (2 / 3 : ℝ) * q * (1 + a) ≤ ((dig q η).card : ℝ) := by
    have e4 : (2 / 3 : ℝ) * q * (6 / q) = 4 := by field_simp; norm_num
    have : (2 / 3 : ℝ) * q * (1 + a) = (2 / 3) * q - 2 * q * η - (2 / 3 : ℝ) * q * (6 / q) := by
      rw [ha]; ring
    linarith
  have h1a : 0 ≤ 1 + a := by rw [ha]; linarith
  calc (1 / 10 : ℝ) * (q : ℝ) ^ d * (2 / 3) ^ d ≤ ((2 / 3 : ℝ) * q) ^ d * (1 + a) ^ d := by
        rw [mul_pow]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) d,
          pow_nonneg hqpos.le d, mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) d)
            (pow_nonneg hqpos.le d)]
    _ = ((2 / 3 : ℝ) * q * (1 + a)) ^ d := by rw [mul_pow (2 / 3 * (q : ℝ)), mul_pow (2 / 3 : ℝ)]
    _ ≤ ((dig q η).card : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase d

/-- From Lemma 2's conclusion in digit `j`, the residue `R_{j+1}` is affine along the progression. -/
theorem affine_R {q j a e : ℕ} (hq : 0 < q)
    (h : IsRealProg5 (fun i : Fin 5 => Int.fract (2 * xj q j (a + (i : ℕ) * e)))) :
    ∃ α β : ℝ, ∀ i : ℕ, i < 5 → (Rj q (j + 1) (a + i * e) : ℝ) = α + β * i := by
  obtain ⟨a', b', hab⟩ := h
  refine ⟨((q ^ (j + 1) : ℕ) : ℝ) * a', ((q ^ (j + 1) : ℕ) : ℝ) * b', fun i hi => ?_⟩
  have := hab ⟨i, hi⟩
  simp only [fract_two_xj] at this
  have hQ : ((q ^ (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp at this; rw [this]; ring

/-- From affine `R_j` and `R_{j+1}`, the digit `V_j` is affine. -/
theorem affine_V {q j a e : ℕ} (hq : 0 < q)
    (h0 : ∃ α β : ℝ, ∀ i : ℕ, i < 5 → (Rj q j (a + i * e) : ℝ) = α + β * i)
    (h1 : ∃ α β : ℝ, ∀ i : ℕ, i < 5 → (Rj q (j + 1) (a + i * e) : ℝ) = α + β * i) :
    ∃ v w : ℝ, ∀ i : ℕ, i < 5 → (V q j (a + i * e) : ℝ) = v + i * w := by
  obtain ⟨α0, β0, e0⟩ := h0
  obtain ⟨α1, β1, e1⟩ := h1
  have hqj : (0 : ℝ) < (q : ℝ) ^ j := by positivity
  refine ⟨(α1 - α0) / (q : ℝ) ^ j, (β1 - β0) / (q : ℝ) ^ j, fun i hi => ?_⟩
  have hs := Rj_succ q j (a + i * e)
  have hs' : (Rj q (j + 1) (a + i * e) : ℝ) = Rj q j (a + i * e) + (q : ℝ) ^ j * V q j (a + i * e) := by
    exact_mod_cast hs
  rw [e0 i hi, e1 i hi] at hs'
  field_simp
  linarith

theorem lemma_3 : Lemma_3 := by
  refine ⟨1 / 500, by norm_num, 10, fun d hd _ q hqodd hdq => ?_⟩
  have hd1 : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : (d : ℝ) ^ 2 ≤ q := by exact_mod_cast hdq
  have hqposR : (0 : ℝ) < q := by nlinarith
  have hqpos : 0 < q := by exact_mod_cast hqposR
  set η : ℝ := 1 / (10 * d) with hη
  have hη0 : 0 < η := by positivity
  have hηs : η < 1 / 3 := by rw [hη, div_lt_iff₀ (by positivity)]; linarith
  set D := dig q η with hDdef
  set P := Fintype.piFinset (fun _ : Fin d => D) with hP
  set g : Fin q → ℝ := fun b => |sRep (((b : ℕ) : ℝ) / q)| with hg
  have hcardP : P.card = D.card ^ d := by rw [hP, Fintype.card_piFinset]; simp
  have hDpow := card_dig_pow_ge hd hdq
  rw [← hη] at hDpow
  have hDpos : (0 : ℝ) < (D.card : ℝ) ^ d := lt_of_lt_of_le (by positivity) hDpow
  have hDne : D.Nonempty := by
    have hne : D.card ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_pow (by omega)] at hDpos
      exact lt_irrefl _ hDpos
    exact Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
  have hDcard : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.2 hDne
  have gb : ∀ b ∈ D, 0 ≤ g b ∧ g b ≤ 1 / 3 := by
    intro b hb
    have hb' : (b : ℕ) ∈ digN q η := (Finset.mem_filter.1 hb).2
    obtain ⟨-, h0, h1, -⟩ := cell_facts hqpos hη0.le hηs hb' (le_refl _)
      (by rw [div_lt_div_iff_of_pos_right hqposR]; linarith)
    exact ⟨h0, h1⟩
  set μ := (∑ b ∈ D, g b) / D.card with hμ
  have hsumμ : ∑ b ∈ D, (g b - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hμ]; field_simp; ring
  have μb : 0 ≤ μ ∧ μ ≤ 1 / 3 := by
    have s0 : 0 ≤ ∑ b ∈ D, g b := Finset.sum_nonneg (fun b hb => (gb b hb).1)
    have s1 : ∑ b ∈ D, g b ≤ D.card * (1 / 3) := by
      have := Finset.sum_le_sum (fun b hb => (gb b hb).2)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    refine ⟨div_nonneg s0 hDcard.le, ?_⟩
    rw [hμ, div_le_iff₀ hDcard]; linarith
  set S : (Fin d → Fin q) → ℝ := fun f => ∑ j, g (f j) with hS
  set W : (Fin d → Fin q) → ℝ := fun f => ∑ j : Fin d, |sRep (xj q j (num q d f))| with hW
  have wf : ∀ f ∈ P, (∀ j : Fin d, InX η (xj q j (num q d f))) ∧ |W f - S f| ≤ d / q := by
    intro f hf
    have hfj : ∀ j, (f j : ℕ) ∈ digN q η := fun j =>
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hf j)).2
    have cf := fun j => cell_facts hqpos hη0.le hηs (hfj j) (xj_mem_cell q d hqpos f j).1
      (xj_mem_cell q d hqpos f j).2
    refine ⟨fun j => (cf j).1, ?_⟩
    rw [hW, hS]; simp only
    rw [← Finset.sum_sub_distrib]
    calc abs (∑ j : Fin d, (|sRep (xj q j (num q d f))| - g (f j)))
          ≤ ∑ j : Fin d, abs (|sRep (xj q j (num q d f))| - g (f j)) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, 1 / (q : ℝ) := Finset.sum_le_sum (fun j _ => ((cf j).2.2.2).le)
      _ = d / q := by simp [Finset.sum_const]; ring
  -- second moment
  have hsm : ∑ f ∈ P, (S f - d * μ) ^ 2 ≤ d * (D.card : ℝ) ^ d / 9 := by
    have e : ∀ f : Fin d → Fin q, S f - d * μ = ∑ j, (g (f j) - μ) := by
      intro f; rw [Finset.sum_sub_distrib]; simp [hS]
    simp_rw [e]
    rw [sum_sq_piFinset d D (fun b => g b - μ) hsumμ]
    have hsq : ∑ b ∈ D, (g b - μ) ^ 2 ≤ D.card * (1 / 9) := by
      have := Finset.sum_le_sum (fun b hb => show (g b - μ) ^ 2 ≤ 1 / 9 by
        obtain ⟨g0, g1⟩ := gb b hb; nlinarith)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hd0 : d = (d - 1) + 1 := by omega
    have hpow : (D.card : ℝ) ^ d = (D.card : ℝ) ^ (d - 1) * D.card := by
      conv_lhs => rw [hd0]
      rw [pow_succ]
    rw [hpow]
    have : 0 ≤ (d : ℝ) * (D.card : ℝ) ^ (d - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    nlinarith
  -- Chebyshev with τ = √d
  have hsqd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have hbad := card_dev_le P S (d * μ) (Real.sqrt d) hsqd
  rw [Real.sq_sqrt (by linarith)] at hbad
  set Good := P.filter (fun f => |S f - d * μ| < Real.sqrt d) with hGood
  have hsplit := Finset.card_filter_add_card_filter_not (s := P)
    (fun f => Real.sqrt d ≤ |S f - d * μ|)
  have hneg : P.filter (fun f => ¬ (Real.sqrt d ≤ |S f - d * μ|)) = Good := by
    rw [hGood]; congr 1; ext f; simp [not_le]
  rw [hneg] at hsplit
  have hGoodcard : (8 / 9 : ℝ) * (D.card : ℝ) ^ d ≤ Good.card := by
    have h1 : ((P.filter (fun f => Real.sqrt d ≤ |S f - d * μ|)).card : ℝ) ≤ (D.card : ℝ) ^ d / 9 := by
      have hdpos : (0 : ℝ) < d := by linarith
      have := hbad.trans hsm
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h2 : ((P.filter (fun f => Real.sqrt d ≤ |S f - d * μ|)).card : ℝ) + Good.card = (D.card : ℝ) ^ d := by
      have h3 := hsplit; rw [hcardP] at h3; exact_mod_cast h3
    linarith
  have hGoodne : Good.Nonempty := by
    rw [← Finset.card_pos]; have : (0 : ℝ) < Good.card := by nlinarith
    exact_mod_cast this
  have hdq' : (d : ℝ) / q < 1 := by rw [div_lt_iff₀ hqposR]; nlinarith
  have hF : ∀ f ∈ Good, d * μ - (Real.sqrt d + 1) < W f ∧ W f < d * μ + (Real.sqrt d + 1) := by
    intro f hf
    have hfP : f ∈ P := (Finset.mem_filter.1 hf).1
    have h1 := (Finset.mem_filter.1 hf).2
    have h2 := (wf f hfP).2
    rw [abs_lt] at h1; rw [abs_le] at h2
    constructor <;> linarith
  obtain ⟨hbin, hbinc⟩ := exists_bin Good hGoodne W (d * μ) (Real.sqrt d + 1) η hη0 hF
  set fib := Good.filter (fun f => ⌊W f / η⌋ = hbin) with hfib
  have hfibP : ∀ f ∈ fib, f ∈ P := fun f hf => (Finset.mem_filter.1 (Finset.mem_filter.1 hf).1).1
  refine ⟨fib.image (num q d), ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (num_lt q d f)
  · rw [Finset.card_image_of_injective _ (num_injective q d)]
    have hK : 2 * (Real.sqrt d + 1) / η + 2 ≤ 42 * (d * Real.sqrt d) := by
      have hs1 : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; linarith
      have : 2 * (Real.sqrt d + 1) / η = 20 * d * (Real.sqrt d + 1) := by rw [hη]; field_simp; norm_num
      rw [this]; nlinarith
    have hpow32 : (d : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (d * Real.sqrt d) := by
      rw [Real.rpow_neg (by linarith), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    rw [hpow32]
    have hdsd : (0 : ℝ) < d * Real.sqrt d := by positivity
    have hfibc : (Good.card : ℝ) ≤ 42 * (d * Real.sqrt d) * fib.card :=
      hbinc.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
    rw [mul_one_div, div_le_iff₀ hdsd]
    nlinarith
  · intro n hn n' hn' heq
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hn'
    exact V_injective hqodd (num_lt q d f) (num_lt q d f') (fun j hj => congrFun heq ⟨j, hj⟩)
  · intro a e hA
    have hpick : ∀ i : Fin 5, ∃ f ∈ fib, num q d f = a + (i : ℕ) * e := fun i =>
      Finset.mem_image.1 (hA i i.isLt)
    choose F hF hFe using hpick
    -- the bin bound on W
    have hWbin : ∀ i, (hbin : ℝ) * η ≤ W (F i) ∧ W (F i) < ((hbin : ℝ) + 1) * η := by
      intro i
      have hfl := (Finset.mem_filter.1 (hF i)).2
      have h1 := Int.floor_le (W (F i) / η); have h2 := Int.lt_floor_add_one (W (F i) / η)
      rw [hfl] at h1 h2
      constructor
      · have := (le_div_iff₀ hη0).1 h1; linarith
      · have := (div_lt_iff₀ hη0).1 h2; linarith
    -- Lemma 2 in every digit
    have L2 : ∀ j : Fin d,
        0 ≤ |sRep (xj q j (a + ((0 : Fin 5) : ℕ) * e))| + |sRep (xj q j (a + ((4 : Fin 5) : ℕ) * e))| -
            2 * |sRep (xj q j (a + ((2 : Fin 5) : ℕ) * e))| ∧
        (|sRep (xj q j (a + ((0 : Fin 5) : ℕ) * e))| + |sRep (xj q j (a + ((4 : Fin 5) : ℕ) * e))| -
            2 * |sRep (xj q j (a + ((2 : Fin 5) : ℕ) * e))| < 2 * η →
          IsRealProg5 (fun i : Fin 5 => Int.fract (2 * xj q j (a + (i : ℕ) * e)))) := by
      intro j
      refine lemma_2 η hη0 hηs (fun i : Fin 5 => xj q j (a + (i : ℕ) * e)) (isCircleProg5_xj q j a e hqpos)
        (fun i => ?_)
      rw [← hFe i]; exact (wf (F i) (hfibP _ (hF i))).1 j
    set J : Fin d → ℝ := fun j =>
      |sRep (xj q j (a + ((0 : Fin 5) : ℕ) * e))| + |sRep (xj q j (a + ((4 : Fin 5) : ℕ) * e))| -
        2 * |sRep (xj q j (a + ((2 : Fin 5) : ℕ) * e))| with hJ
    have hJsum : ∑ j, J j = W (F 0) + W (F 4) - 2 * W (F 2) := by
      simp only [hJ, hW, ← hFe]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hJlt : ∀ j, J j < 2 * η := by
      intro j
      have hle : J j ≤ ∑ j, J j :=
        Finset.single_le_sum (fun j _ => (L2 j).1) (Finset.mem_univ j)
      have b0 := hWbin 0; have b2 := hWbin 2; have b4 := hWbin 4
      rw [hJsum] at hle
      linarith
    have hRaff : ∀ k : ℕ, k ≤ d → ∃ α β : ℝ, ∀ i : ℕ, i < 5 → (Rj q k (a + i * e) : ℝ) = α + β * i := by
      intro k hk
      rcases k with _ | k
      · exact ⟨0, 0, fun i _ => by simp [Rj, Nat.mod_one]⟩
      · exact affine_R hqpos ((L2 ⟨k, by omega⟩).2 (hJlt ⟨k, by omega⟩))
    have hVaff : ∀ j : Fin d, ∃ v w : ℝ, ∀ i : ℕ, i < 5 → (V q j (a + i * e) : ℝ) = v + i * w :=
      fun j => affine_V hqpos (hRaff j (by omega)) (hRaff (j + 1) (by omega))
    choose v w hvw using hVaff
    exact ⟨v, w, fun i hi j => hvw j i hi⟩

end LeanProofs.E142.FiveTerms
