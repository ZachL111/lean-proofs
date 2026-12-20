import LeanProofs.E142.RepeatedSmoothing.ShellSelect

/-!
# repeated-smoothing, equation (9) (node H2, lines 345-360 of `main.tex`)

`eq9_at_shell` proves the inequalities of (9) at any shell carrying energy `≥ η e^v`; `equation_9` combines it
with the shell selection `exists_shell` and makes the constants of `O_{η₀}(1)` and `≪_{η₀}` explicit.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
open scoped Classical in
theorem expect_ite_mem_const (S : Finset G) (c : ℝ) :
    𝔼 x, (if x ∈ S then c else 0) = c * beta S := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, beta]
  ring

open scoped Classical in
/-- H2: the inequalities of eq. (9) at a shell `S = {e^b ≤ βg < 2e^b}` carrying energy at least `η e^v`
(lines 345-360). Also `v - b ≤ log(4/η)` (line 358) and `v ≤ a` (the gap is nonnegative, line 333). -/
theorem eq9_at_shell {β a v b η : ℝ} {g : G → ℝ} (hβ : 0 < β) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : 𝔼 x, g x ≤ 1) (hga : ∀ x, β * g x ≤ Real.exp a) (hv : Real.exp v = β * l2sq g)
    (hη : 0 < η)
    (hE : η * Real.exp v ≤ 𝔼 x, g x * (β * g x) * (if x ∈ shell β b g then (1 : ℝ) else 0)) :
    b ≤ a ∧ Real.exp b ≤ β / beta (shell β b g) ∧
    β / beta (shell β b g) ≤ 4 * Real.exp (2 * b - v) / η ∧
    (∀ x, mu (shell β b g) x ≤ β / beta (shell β b g) * Real.exp (-b) * g x) ∧
    Real.exp b ≤ β * 𝔼 x, g x * mu (shell β b g) x ∧
    v - Real.log (256 / η) ≤ 2 * b - Real.log (β / beta (shell β b g)) ∧
    2 * b - Real.log (β / beta (shell β b g)) ≤ v ∧
    v - b ≤ Real.log (4 / η) ∧ v ≤ a := by
  set S := shell β b g with hSdef
  set E := 𝔼 x, g x * (β * g x) * (if x ∈ S then (1 : ℝ) else 0) with hEdef
  have hmem : ∀ x, x ∈ S ↔ Real.exp b ≤ β * g x ∧ β * g x < 2 * Real.exp b := fun x => mem_shell_iff
  have heb := Real.exp_pos b
  have hev := Real.exp_pos v
  -- `S` is nonempty
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h0 | h0
    · exfalso
      have : E = 0 := by
        simp only [hEdef, h0, Finset.notMem_empty, if_false, mul_zero, Finset.expect_const_zero]
      have : 0 < η * Real.exp v := by positivity
      linarith
    · exact h0
  have hβS : 0 < beta S := beta_pos hSne
  -- energy bounds on the shell
  have hsq : ∀ x, g x * (β * g x) = (β * g x) ^ 2 / β := fun x => by field_simp
  have hElow : Real.exp (2 * b) / β * beta S ≤ E := by
    rw [← expect_ite_mem_const]
    refine Finset.expect_le_expect fun x _ => ?_
    split_ifs with hx
    · rw [mul_one, hsq, show Real.exp (2 * b) = Real.exp b ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      have := ((hmem x).1 hx).1
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ heb.le this 2) hβ.le
    · simp
  have hEup : E ≤ 4 * Real.exp (2 * b) / β * beta S := by
    rw [← expect_ite_mem_const]
    refine Finset.expect_le_expect fun x _ => ?_
    split_ifs with hx
    · rw [mul_one, hsq, show 4 * Real.exp (2 * b) = (2 * Real.exp b) ^ 2 by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num]
      have h := (hmem x).1 hx
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hβ.le (hg0 x)) h.2.le 2) hβ.le
    · simp
  have hEtot : E ≤ Real.exp v := by
    rw [hv, l2sq, Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    split_ifs
    · rw [mul_one]; ring_nf; exact le_rfl
    · rw [mul_zero]; positivity
  have hgS : Real.exp b / β * beta S ≤ 1 := by
    rw [← expect_ite_mem_const]
    refine le_trans (Finset.expect_le_expect fun x _ => ?_) hg1
    split_ifs with hx
    · rw [div_le_iff₀ hβ, mul_comm]; exact ((hmem x).1 hx).1
    · exact hg0 x
  -- `v ≤ a`
  have hva : v ≤ a := by
    rw [← Real.exp_le_exp, hv, l2sq, Finset.mul_expect]
    calc 𝔼 x, β * g x ^ 2 ≤ 𝔼 x, Real.exp a * g x :=
          Finset.expect_le_expect fun x _ => by
            rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hga x) (hg0 x)
      _ = Real.exp a * 𝔼 x, g x := by rw [Finset.mul_expect]
      _ ≤ Real.exp a * 1 := mul_le_mul_of_nonneg_left hg1 (Real.exp_pos a).le
      _ = Real.exp a := mul_one _
  -- the conclusions
  have hb_le_H : Real.exp b ≤ β / beta S := by
    rw [le_div_iff₀ hβS]; rw [div_mul_eq_mul_div, div_le_one hβ] at hgS; exact hgS
  have hH_le : β / beta S ≤ 4 * Real.exp (2 * b - v) / η := by
    rw [le_div_iff₀ hη, Real.exp_sub, mul_div_assoc', le_div_iff₀ hev]
    have h1 : η * Real.exp v ≤ 4 * Real.exp (2 * b) / β * beta S := hE.trans hEup
    have h2 : β / beta S * (η * Real.exp v) ≤ β / beta S * (4 * Real.exp (2 * b) / β * beta S) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : β / beta S * (4 * Real.exp (2 * b) / β * beta S) = 4 * Real.exp (2 * b) := by
      field_simp
    nlinarith
  have hHpos : 0 < β / beta S := by positivity
  refine ⟨?_, hb_le_H, hH_le, ?_, ?_, ?_, ?_, ?_, hva⟩
  · obtain ⟨x, hx⟩ := hSne
    have := ((hmem x).1 hx).1
    rw [← Real.exp_le_exp]; exact this.trans (hga x)
  · intro x
    classical
    rw [mu_apply]
    split_ifs with hx
    · have h := ((hmem x).1 hx).1
      rw [show β / beta S * Real.exp (-b) * g x = (beta S)⁻¹ * ((β * g x) * Real.exp (-b)) by ring]
      refine le_mul_of_one_le_right (inv_nonneg.2 hβS.le) ?_
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div heb]; exact h
    · exact mul_nonneg (mul_nonneg hHpos.le (Real.exp_pos _).le) (hg0 x)
  · have h1 : Real.exp b / β / beta S * beta S ≤ 𝔼 x, g x * mu S x := by
      rw [← expect_ite_mem_const]
      refine Finset.expect_le_expect fun x _ => ?_
      classical
      rw [mu_apply]
      split_ifs with hx
      · have h := ((hmem x).1 hx).1
        rw [show g x * (beta S)⁻¹ = (β * g x) / β / beta S by field_simp]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hβ.le) hβS.le
      · rw [mul_zero]
    have h2 : Real.exp b / β / beta S * beta S = Real.exp b / β := by field_simp
    rw [h2] at h1
    rw [div_le_iff₀ hβ] at h1
    linarith
  · have h1 : Real.log (β / beta S) ≤ Real.log 4 + (2 * b - v) - Real.log η := by
      have := Real.log_le_log hHpos hH_le
      rw [Real.log_div (by positivity) hη.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
        Real.log_exp] at this
      exact this
    have h2 : Real.log (256 / η) = Real.log 256 - Real.log η := Real.log_div (by norm_num) hη.ne'
    have h3 : Real.log 4 ≤ Real.log 256 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  · have h1 : Real.exp (2 * b) / (β / beta S) ≤ Real.exp v := by
      have : Real.exp (2 * b) / (β / beta S) = Real.exp (2 * b) / β * beta S := by field_simp
      rw [this]; exact hElow.trans hEtot
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' hHpos.ne', Real.log_exp, Real.log_exp] at h2
    exact h2
  · have h1 : Real.exp b ≤ 4 * Real.exp (2 * b - v) / η := hb_le_H.trans hH_le
    have h2 : Real.exp (v - b) ≤ 4 / η := by
      rw [le_div_iff₀ hη] at h1 ⊢
      have : Real.exp (2 * b - v) = Real.exp b * Real.exp (b - v) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (v - b) * Real.exp (b - v) = 1 := by rw [← Real.exp_add]; simp
      have h4 : Real.exp b * η ≤ 4 * (Real.exp b * Real.exp (b - v)) := by rw [← this]; exact h1
      have h5 : η ≤ 4 * Real.exp (b - v) := by nlinarith
      nlinarith [Real.exp_pos (v - b)]
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this

/-- **Equation (9)** of repeated-smoothing with the shell selection (lines 329-360), with
`c_{η₀} = η₀/5`, `K = max(0, 2 log(4/c) + 4 log 4)` (the `O_{η₀}(1)`) and
`K' = max(0, log(256/c) + 2 log(1+K))/log 2 + 2` (the `≪_{η₀}`). -/
theorem equation_9 : Equation_9 := by
  intro η₀ hη₀
  set c := η₀ / 5 with hc
  have hcpos : 0 < c := by positivity
  set K := max 0 (2 * Real.log (4 / c) + 4 * Real.log 4) with hK
  have hK0 : 0 ≤ K := le_max_left _ _
  set C0 := max 0 (Real.log (256 / c) + 2 * Real.log (1 + K)) with hC0def
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC0 : 0 ≤ C0 := le_max_left _ _
  refine ⟨c, hcpos, K, C0 / Real.log 2 + 2, by positivity, ?_⟩
  intro B₀ hB₀ G _ _ _ β a v f q hβ hf hfa hq hv hv0 hyp
  set g := conv f q with hgdef
  have hg0 : ∀ x, 0 ≤ g x := conv_nonneg hf.1 hq.1
  have hg1 : 𝔼 x, g x ≤ 1 := (hf.conv hq).2
  have hga : ∀ x, β * g x ≤ Real.exp a := fun x => by
    have : g x ≤ Real.exp a / β :=
      conv_le_of_le (fun y => by rw [le_div_iff₀ hβ, mul_comm]; exact hfa y) hq x
    rw [le_div_iff₀ hβ] at this; linarith [mul_comm (g x) β]
  obtain ⟨i, hi⟩ := exists_shell hβ.le hg0 (by linarith : (0 : ℝ) ≤ B₀) hη₀ hyp
  rw [← hc] at hi
  refine ⟨i, ?_⟩
  set b := B₀ + i * Real.log 2 with hbdef
  have hη : 0 < c / (1 + |b - v|) ^ 2 := by positivity
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := eq9_at_shell hβ hg0 hg1 hga hv hη hi
  have hlogη : ∀ A : ℝ, 0 < A → Real.log (A / (c / (1 + |b - v|) ^ 2)) =
      Real.log (A / c) + 2 * Real.log (1 + |b - v|) := by
    intro A hA
    rw [show A / (c / (1 + |b - v|) ^ 2) = A / c * (1 + |b - v|) ^ 2 by field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  -- `v ≤ b + O_{η₀}(1)`
  have hvb : v ≤ b + K := by
    rcases le_or_gt (v - b) 0 with hx | hx
    · linarith
    · have habs : |b - v| = v - b := by rw [abs_sub_comm, abs_of_pos hx]
      rw [hlogη 4 (by norm_num), habs] at h8
      have hl : Real.log (1 + (v - b)) ≤ Real.log 4 + (1 + (v - b)) / 4 - 1 := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + (v - b)) / 4)
        rw [Real.log_div (by positivity) (by norm_num)] at this
        linarith
      have : v - b ≤ 2 * Real.log (4 / c) + 4 * Real.log 4 := by linarith
      linarith [le_max_right 0 (2 * Real.log (4 / c) + 4 * Real.log 4)]
  -- `w ≪_{η₀} log(2 + min(b, t))`
  have hb1 : 1 ≤ b := by
    have : 0 ≤ (i : ℝ) * Real.log 2 := by positivity
    linarith
  have ht0 : 0 ≤ a - v := by linarith
  have hy0 : 0 ≤ min b (a - v) := le_min (by linarith) ht0
  have habs : |b - v| ≤ min b (a - v) + K := by
    rcases le_or_gt 0 (b - v) with hx | hx
    · rw [abs_of_nonneg hx]
      have : b - v ≤ min b (a - v) := le_min (by linarith) (by linarith)
      linarith
    · rw [abs_of_neg hx]; linarith
  have hprod : 1 + |b - v| ≤ (1 + K) * (2 + min b (a - v)) := by
    nlinarith [abs_nonneg (b - v), mul_nonneg hK0 hy0]
  have hlogle : Real.log (1 + |b - v|) ≤ Real.log (1 + K) + Real.log (2 + min b (a - v)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hprod
  have hlog2y : Real.log 2 ≤ Real.log (2 + min b (a - v)) := Real.log_le_log (by norm_num) (by linarith)
  have hC : Real.log (256 / c) + 2 * Real.log (1 + K) ≤ C0 := le_max_right _ _
  have hCy : C0 ≤ C0 / Real.log 2 * Real.log (2 + min b (a - v)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hlog2y hC0
  have hw : Real.log (256 / (c / (1 + |b - v|) ^ 2)) ≤
      (C0 / Real.log 2 + 2) * Real.log (2 + min b (a - v)) := by
    rw [hlogη 256 (by norm_num), add_mul]
    linarith
  exact ⟨hi, h1, h2, h3, h4, h5, h6, h7, hvb, hw⟩

end LeanProofs.E142.RepeatedSmoothing
