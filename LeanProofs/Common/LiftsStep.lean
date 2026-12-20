import LeanProofs.Common.LiftsCells
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators

/-!
# The step lemma from an admissible density (periodic-lifts, Lemma 2)

`step_of_admissible`: if `ρ` is admissible at `(k,D)` with modulus `M`, there are `C > 0`, `e` and `d₀` such that
for `d ≥ d₀`, `q ≡ 1 (mod M)`, `q ≤ H^{1/d} < q + M` and `q ≥ d²`,
`C ρ^d d^{-e} r_{k,2D}(d q²)/(d q²) ≤ r_{k,D}(H)/H`.

Proof as in the paper: allowed digits (`card_fullCells_ge`), words with allowed digits (prefixes in `X_d`),
a largest class, `lift_core`; then `q^d ≥ H e^{-M}` and `(1 - c₁/d)^d ≥ e^{-2c₁}`.
-/

namespace LeanProofs

open Finset MeasureTheory

theorem exp_neg_two_mul_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-2 * t) ≤ 1 - t := by
  have h := Real.add_one_le_exp (2 * t)
  have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' hpos]
  nlinarith

theorem exp_le_one_sub_pow {c₁ : ℝ} {d : ℕ} (hc : 0 ≤ c₁) (hd : 2 * c₁ ≤ d) (hd1 : 1 ≤ d) :
    Real.exp (-2 * c₁) ≤ (1 - c₁ / d) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have ht : c₁ / d ≤ 1 / 2 := by rw [div_le_iff₀ hd']; linarith
  have h := exp_neg_two_mul_le_one_sub (div_nonneg hc hd'.le) ht
  calc Real.exp (-2 * c₁) = Real.exp (-2 * (c₁ / d)) ^ d := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ (1 - c₁ / d) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le h d

theorem rpow_one_div_pow (H d : ℕ) (hd : 1 ≤ d) : ((H : ℝ) ^ (1 / (d : ℝ))) ^ d = H := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hd'.ne', Real.rpow_one]

/-- `H ≤ q^d e^M` when `H^{1/d} < q + M` and `d ≤ q`. -/
theorem H_le_of_lt {d H q M : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hdq : d ≤ q)
    (hlt : (H : ℝ) ^ (1 / (d : ℝ)) < q + M) : (H : ℝ) ≤ (q : ℝ) ^ d * Real.exp M := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hH : (H : ℝ) = ((H : ℝ) ^ (1 / (d : ℝ))) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hd'.ne',
      Real.rpow_one]
  have h1 : (H : ℝ) ≤ ((q : ℝ) + M) ^ d := by
    rw [hH]; exact pow_le_pow_left₀ (by positivity) hlt.le d
  have h2 : ((q : ℝ) + M) ^ d = (q : ℝ) ^ d * (1 + M / q) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  have h3 : (1 + (M : ℝ) / q) ^ d ≤ Real.exp M := by
    calc (1 + (M : ℝ) / q) ^ d ≤ Real.exp ((M : ℝ) / q) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have := Real.add_one_le_exp ((M : ℝ) / q); linarith
      _ = Real.exp ((d : ℝ) * (M / q)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp M := by
          apply Real.exp_le_exp.2
          have : (d : ℝ) ≤ q := by exact_mod_cast hdq
          rw [mul_div_assoc', div_le_iff₀ hq']
          have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          nlinarith
  rw [h2] at h1
  calc (H : ℝ) ≤ (q : ℝ) ^ d * (1 + M / q) ^ d := h1
    _ ≤ (q : ℝ) ^ d * Real.exp M := by gcongr

/-- The integer with base-`q` digits `f 0, f 1, …` (least significant first). -/
def numOf (q d : ℕ) (f : Fin d → Fin q) : ℕ := (finFunctionFinEquiv f : ℕ)

theorem numOf_lt (q d : ℕ) (f : Fin d → Fin q) : numOf q d f < q ^ d := (finFunctionFinEquiv f).isLt

theorem numOf_injective (q d : ℕ) : Function.Injective (numOf q d) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

theorem numOf_digit (q d : ℕ) (f : Fin d → Fin q) (j : Fin d) : numOf q d f / q ^ (j : ℕ) % q = f j := by
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) j
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- **Words with allowed digits.** For a set `G ⊆ [0, q)` of digits, the integers `< q^d` all of whose digits lie
in `G` form a set of size `|G|^d`; the prefix `x_j` of such an integer lies in the cell of an allowed digit. -/
theorem exists_words {q d : ℕ} (hq : 0 < q) (G : Finset ℕ) (hG : G ⊆ range q) :
    ∃ A₀ : Finset ℕ, A₀ ⊆ range (q ^ d) ∧ A₀.card = G.card ^ d ∧
      ∀ x ∈ A₀, ∀ j : Fin d, x / q ^ (j : ℕ) % q ∈ G := by
  classical
  set dig : Finset (Fin q) := univ.filter (fun b => (b : ℕ) ∈ G)
  have hdig : dig.card = G.card := by
    refine Finset.card_bij (fun b _ => (b : ℕ)) (fun b hb => (Finset.mem_filter.1 hb).2)
      (fun b _ b' _ h => Fin.ext h) (fun n hn => ⟨⟨n, Finset.mem_range.1 (hG hn)⟩, ?_, rfl⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩
  refine ⟨(Fintype.piFinset fun _ : Fin d => dig).image (numOf q d), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (numOf_lt q d f)
  · rw [Finset.card_image_of_injective _ (numOf_injective q d), Fintype.card_piFinset]
    simp [hdig]
  · intro x hx j
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
    rw [numOf_digit]
    exact (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hf j)).2

/-- **Lemma 2 of periodic-lifts, the size estimate**, in the form used everywhere: with `q ≤ H^{1/d} < q + M`. -/
theorem step_of_admissible {k D M : ℕ} {ρ : ℝ} (h : AdmissibleWith k D M ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℝ, ∃ d₀ : ℕ, ∀ d H q : ℕ, d₀ ≤ d → q ≡ 1 [MOD M] →
      (q : ℝ) ≤ (H : ℝ) ^ (1 / (d : ℝ)) → (H : ℝ) ^ (1 / (d : ℝ)) < q + M → d ^ 2 ≤ q →
      C * ρ ^ d * (d : ℝ) ^ (-e) * ((rkD k (2 * D) (d * q ^ 2) : ℝ) / ((d * q ^ 2 : ℕ) : ℝ))
        ≤ (rkD k D H : ℝ) / H := by
  classical
  obtain ⟨hk, hρ, hM, m, c, e, d₀, hadm⟩ := h
  set c₁ : ℝ := (|c| + 2 * m) / ρ with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨Real.exp (-2 * c₁ - M) / (2 * (|c| + 1)), by positivity, |e|,
    max d₀ (max (⌈2 * c₁⌉₊ + 1) 1), ?_⟩
  intro d H q hd hqM hqH hHq hdq
  have hd0 : d₀ ≤ d := le_of_max_le_left hd
  have hd1 : 1 ≤ d := le_of_max_le_right (le_of_max_le_right hd)
  have hdc : 2 * c₁ ≤ d := by
    have := le_of_max_le_left (le_of_max_le_right hd)
    have h' := Nat.le_ceil (2 * c₁)
    have : ((⌈2 * c₁⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast this
    push_cast at this; linarith
  have hq1 : 1 ≤ q := le_trans (Nat.one_le_pow _ _ hd1) hdq
  have hdq' : d ≤ q := le_trans (by nlinarith) hdq
  have hq0 : 0 < q := hq1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hdqR : (d : ℝ) ≤ q := by exact_mod_cast hdq'
  have hHle := H_le_of_lt hd1 hq1 hdq' hHq
  have hqdH : q ^ d ≤ H := by
    have h1 : (q : ℝ) ^ d ≤ ((H : ℝ) ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ hq'.le hqH d
    rw [rpow_one_div_pow H d hd1] at h1
    exact_mod_cast h1
  have hH0 : (0 : ℝ) < H := by
    have : 1 ≤ H := le_trans (Nat.one_le_pow _ _ hq0) hqdH
    exact_mod_cast this
  have hcop : Nat.Coprime M q := by
    have h1 : Nat.gcd q M = Nat.gcd 1 M := Nat.ModEq.gcd_eq hqM
    rw [Nat.gcd_one_left] at h1
    exact Nat.Coprime.symm h1
  obtain ⟨X, hX, hU, hvol, cls, hcls, hlift⟩ := hadm d hd0
  -- allowed digits and words
  set G := fullCells q X
  have hGsub : G ⊆ range q := Finset.filter_subset _ _
  have hGcard := card_fullCells_ge hq0 hX hU
  obtain ⟨A₀, hA₀sub, hA₀card, hA₀dig⟩ := exists_words (d := d) hq0 G hGsub
  have hpref : ∀ x ∈ A₀, ∀ j : Fin d, prefixCol q d x j ∈ X := by
    intro x hx j
    have hb := hA₀dig x hx j
    exact (Finset.mem_filter.1 hb).2 (prefixDigit_mem_cell q j x hq0)
  -- labels
  set L : ℕ := ⌊|c| * (d : ℝ) ^ |e|⌋₊ + 1
  have hdpow : (1 : ℝ) ≤ (d : ℝ) ^ |e| := Real.one_le_rpow (by exact_mod_cast hd1) (abs_nonneg _)
  have hlab : ∀ x ∈ A₀, cls (prefixCol q d x) ∈ range L := by
    intro x hx
    have h1 := hcls _ (hpref x hx)
    have h2 : c * (d : ℝ) ^ e ≤ |c| * (d : ℝ) ^ |e| := by
      have : (d : ℝ) ^ e ≤ (d : ℝ) ^ |e| :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (le_abs_self e)
      have hpos : 0 < (d : ℝ) ^ e := Real.rpow_pos_of_pos hd' e
      calc c * (d : ℝ) ^ e ≤ |c| * (d : ℝ) ^ e := mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le
        _ ≤ |c| * (d : ℝ) ^ |e| := mul_le_mul_of_nonneg_left this (abs_nonneg c)
    rw [Finset.mem_range]
    have := Nat.le_floor (h1.trans h2)
    omega
  have hLR : (L : ℝ) ≤ (|c| + 1) * (d : ℝ) ^ |e| := by
    have := Nat.floor_le (show 0 ≤ |c| * (d : ℝ) ^ |e| by positivity)
    push_cast [L]; nlinarith [abs_nonneg c]
  have hL0 : (0 : ℝ) < L := by positivity
  have hge : (q : ℝ) * ρ * (1 - c₁ / d) ≤ G.card := by
    have h1 : (q : ℝ) * (ρ - c / d) - 2 * m ≤ G.card := by
      refine le_trans ?_ hGcard
      have := mul_le_mul_of_nonneg_left hvol hq'.le
      linarith
    have h2 : (q : ℝ) * ρ * (1 - c₁ / d) ≤ (q : ℝ) * (ρ - c / d) - 2 * m := by
      have hmq : (2 * m : ℝ) ≤ 2 * m * q / d := by
        rw [le_div_iff₀ hd']; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      have hcq : (q : ℝ) * (c / d) ≤ |c| * q / d := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hd']; nlinarith [le_abs_self c]
      have e1 : (q : ℝ) * ρ * (1 - c₁ / d) = q * ρ - (|c| * q / d + 2 * m * q / d) := by
        rw [hc₁]; field_simp
      have e2 : (q : ℝ) * (ρ - c / d) = q * ρ - q * (c / d) := by ring
      rw [e1, e2]; linarith
    linarith
  rcases A₀.eq_empty_or_nonempty with hAe | hAne
  · -- no words: impossible for large `d`, but the inequality is then shown from `|G| = 0` below
    have hG0 : G.card ^ d = 0 := by rw [← hA₀card, hAe, Finset.card_empty]
    have hG0' : G.card = 0 := pow_eq_zero_iff (by omega) |>.1 hG0
    -- `q ρ (1 - c₁/d) ≤ |G|`, positive: contradiction
    exfalso
    have hpos : 0 < (q : ℝ) * ρ * (1 - c₁ / d) := by
      have : c₁ / d ≤ 1 / 2 := by rw [div_le_iff₀ hd']; linarith
      have : 0 < 1 - c₁ / d := by linarith
      positivity
    rw [hG0'] at hge; push_cast at hge; linarith
  obtain ⟨l, -, hl⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hlab
    ⟨0, by simp [L]⟩ (b := (A₀.card : ℝ) / L) (by
      rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hL0.ne'])
  set A := A₀.filter (fun x => cls (prefixCol q d x) = l)
  have hAsub : A ⊆ range (q ^ d) := (Finset.filter_subset _ _).trans hA₀sub
  have hcore := lift_core (C := {x : Fin d → ℝ | (∀ j, x j ∈ X) ∧ cls x = l}) hk hq0 hd1 hcop A hAsub
    (hlift l) (fun x hx => ⟨hpref x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
  have hmono := rkD_mono (k := k) (D := D) hqdH
  -- real inequalities
  set r' : ℝ := ((rkD k (2 * D) (d * q ^ 2) : ℕ) : ℝ)
  set R : ℝ := ((rkD k D H : ℕ) : ℝ)
  set H' : ℝ := ((d * q ^ 2 : ℕ) : ℝ)
  have hH'0 : 0 < H' := by simp only [H']; positivity
  have hcoreR : (A.card : ℝ) * r' ≤ 2 * H' * R := by
    have h1 : ((A.card * rkD k (2 * D) (d * q ^ 2) : ℕ) : ℝ) ≤
        ((2 * (d * q ^ 2) * rkD k D H : ℕ) : ℝ) := by
      exact_mod_cast hcore.trans (Nat.mul_le_mul_left _ hmono)
    push_cast at h1; simpa [H', r', R] using h1
  -- size of `A₀`
  have hA₀R : (q : ℝ) ^ d * ρ ^ d * Real.exp (-2 * c₁) ≤ A₀.card := by
    have hpos : 0 ≤ 1 - c₁ / d := by
      have : c₁ / d ≤ 1 / 2 := by rw [div_le_iff₀ hd']; linarith
      linarith
    have hpow : ((q : ℝ) * ρ * (1 - c₁ / d)) ^ d ≤ (G.card : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) hge d
    have hexp := exp_le_one_sub_pow hc₁0 hdc hd1
    rw [hA₀card]; push_cast
    calc (q : ℝ) ^ d * ρ ^ d * Real.exp (-2 * c₁) ≤ (q : ℝ) ^ d * ρ ^ d * (1 - c₁ / d) ^ d :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((q : ℝ) * ρ * (1 - c₁ / d)) ^ d := by rw [mul_pow, mul_pow]
      _ ≤ (G.card : ℝ) ^ d := hpow
  -- assemble
  have hAL : (A₀.card : ℝ) ≤ L * A.card := by
    have := hl; rw [div_le_iff₀ hL0] at this; linarith
  have hdne : (d : ℝ) ^ (-|e|) = ((d : ℝ) ^ |e|)⁻¹ := Real.rpow_neg hd'.le _
  rw [hdne, le_div_iff₀ hH0]
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hr'0 : 0 ≤ r' := Nat.cast_nonneg _
  have hdpos : 0 < (d : ℝ) ^ |e| := by positivity
  -- chain: C ρ^d d^{-e} r'/H' H ≤ C ρ^d d^{-e} r' q^d e^M / H' ≤ ... ≤ R
  have key : (q : ℝ) ^ d * ρ ^ d * Real.exp (-2 * c₁) * r' ≤ (|c| + 1) * (d : ℝ) ^ |e| * (2 * H' * R) := by
    calc (q : ℝ) ^ d * ρ ^ d * Real.exp (-2 * c₁) * r' ≤ A₀.card * r' :=
          mul_le_mul_of_nonneg_right hA₀R hr'0
      _ ≤ (L * A.card) * r' := mul_le_mul_of_nonneg_right hAL hr'0
      _ = L * (A.card * r') := by ring
      _ ≤ L * (2 * H' * R) := mul_le_mul_of_nonneg_left hcoreR hL0.le
      _ ≤ (|c| + 1) * (d : ℝ) ^ |e| * (2 * H' * R) := mul_le_mul_of_nonneg_right hLR (by positivity)
  have hexpM : Real.exp (-2 * c₁ - M) = Real.exp (-2 * c₁) / Real.exp M := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  rw [hexpM]
  have hEM : 0 < Real.exp (M : ℝ) := Real.exp_pos _
  have hE2 : 0 < Real.exp (-2 * c₁) := Real.exp_pos _
  have hρd : 0 < ρ ^ d := pow_pos hρ d
  -- goal: e^{-2c₁}/e^M/(2(|c|+1)) * ρ^d * (d^|e|)⁻¹ * (r'/H') * H ≤ R
  have hH'' : (H : ℝ) ≤ (q : ℝ) ^ d * Real.exp M := hHle
  have lhs_eq : Real.exp (-2 * c₁) / Real.exp M / (2 * (|c| + 1)) * ρ ^ d * ((d : ℝ) ^ |e|)⁻¹ *
      (r' / H') * H = (Real.exp (-2 * c₁) * ρ ^ d * r' * H) /
        (Real.exp M * (2 * (|c| + 1)) * (d : ℝ) ^ |e| * H') := by
    field_simp
  rw [lhs_eq, div_le_iff₀ (by positivity)]
  have hstep : Real.exp (-2 * c₁) * ρ ^ d * r' * H ≤
      Real.exp (-2 * c₁) * ρ ^ d * r' * ((q : ℝ) ^ d * Real.exp M) :=
    mul_le_mul_of_nonneg_left hH'' (by positivity)
  nlinarith [key, hstep]

end LeanProofs
