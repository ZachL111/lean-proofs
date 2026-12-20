import LeanProofs.E142.RepeatedSmoothing.Section6Terminal

/-!
# repeated-smoothing, Section 6, node T1i: the iteration (lines 966-986)

"Start with the whole group, using the trivial character and radius one. ... At each increment replace the set
by its translate restricted to the new host. The relative densities increase, so the same `L` remains
admissible. All sets are contained in translates of `A_init`. The hosts need not be nested. The log gains sum
to at most `L`. By (28) there are `O(L)` steps, all ranks are `O_τ(L^{3+4τ})`, and all log inverse radii are
`O_τ(L(log L)²)`."

The invariants carried by the induction: with `a = log α - log α₀ ∈ [0, L]`,
`d ≤ 1 + K L^{2+4τ} a` and `log(1/r) ≤ 2^{13} W a`, where `W = K' log L log(2DL)`, `D = 1 + K L^{3+4τ}`;
each increment raises `log α` by `g ≥ 2^{-13}`, which bounds the number of steps by `2^{13} log(1/α₀)`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- `D = 1 + K L^{3+4τ}`, the bound for all ranks. -/
noncomputable def rankBound (K τ L : ℝ) : ℝ := 1 + K * L ^ (3 + 4 * τ)

/-- `W = K' log L log(2DL)`, the bound for the radius loss of one step. -/
noncomputable def stepRad (K K' τ L : ℝ) : ℝ := K' * (Real.log L * Real.log (2 * rankBound K τ L * L))

theorem log_terminal_eq {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    Real.log (8 * (4 * d / cloc) ^ 2 / r) =
      Real.log (128 / cloc ^ 2) + 2 * Real.log d + Real.log (1 / r) := by
  have hc := cloc_pos
  have e : 8 * (4 * d / cloc) ^ 2 / r = (128 / cloc ^ 2) * d ^ 2 * (1 / r) := by field_simp; ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast; ring

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The invariants of the iteration at a state `(Γ, r, A)`. -/
def IterInv (K K' τ L α₀ : ℝ) (A₀card : ℝ) (Γ : Finset (AddChar G ℂ)) (r : ℝ) (A : Finset G) : Prop :=
  IsBohrPresentation Γ r ∧ IsRegular Γ r ∧ A ⊆ bohr Γ r ∧ A.Nonempty ∧ ThreeAPFree (A : Set G) ∧
    (A.card : ℝ) ≤ A₀card ∧ α₀ ≤ (A.card : ℝ) / (bohr Γ r).card ∧
    (Γ.card : ℝ) ≤ 1 + K * L ^ (2 + 4 * τ) * (Real.log ((A.card : ℝ) / (bohr Γ r).card) - Real.log α₀) ∧
    Real.log (1 / r) ≤ 2 ^ 13 * stepRad K K' τ L *
      (Real.log ((A.card : ℝ) / (bohr Γ r).card) - Real.log α₀)

theorem iterInv_facts {K K' τ L α₀ A₀card : ℝ} (hK : 0 < K) (hK' : 0 < K') (hL : 3 ≤ L) (hα₀ : 0 < α₀)
    (hLα : 3 + Real.log (2 / α₀) ≤ L) {Γ : Finset (AddChar G ℂ)} {r : ℝ} {A : Finset G}
    (hI : IterInv K K' τ L α₀ A₀card Γ r A) :
    0 ≤ Real.log ((A.card : ℝ) / (bohr Γ r).card) - Real.log α₀ ∧
      Real.log ((A.card : ℝ) / (bohr Γ r).card) - Real.log α₀ ≤ L ∧
      (Γ.card : ℝ) ≤ rankBound K τ L ∧ 0 ≤ stepRad K K' τ L ∧
      (A.card : ℝ) / (bohr Γ r).card ≤ 1 ∧ 3 + Real.log (2 / ((A.card : ℝ) / (bohr Γ r).card)) ≤ L := by
  obtain ⟨hB, -, hA, hAne, -, -, hαα, hrank, -⟩ := hI
  have hBc : (0 : ℝ) < (bohr Γ r).card := by exact_mod_cast card_bohr_pos' Γ hB.2.1.le
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  set α := (A.card : ℝ) / (bohr Γ r).card with hα
  have hα0 : 0 < α := div_pos hAc hBc
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hBc]; exact_mod_cast card_le_card hA
  have ha0 : 0 ≤ Real.log α - Real.log α₀ := by
    have := Real.log_le_log hα₀ hαα; linarith
  have hlogα : Real.log α ≤ 0 := Real.log_nonpos hα0.le hα1
  have hlog₀ : -Real.log α₀ ≤ L := by
    have h2 : Real.log (2 / α₀) = Real.log 2 - Real.log α₀ := Real.log_div (by norm_num) hα₀.ne'
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have haL : Real.log α - Real.log α₀ ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hLp : 0 ≤ L ^ (2 + 4 * τ) := Real.rpow_nonneg hL0 _
  have hD : (Γ.card : ℝ) ≤ rankBound K τ L := by
    unfold rankBound
    have e : L ^ (3 + 4 * τ) = L ^ (2 + 4 * τ) * L := by
      rw [show (3 : ℝ) + 4 * τ = (2 + 4 * τ) + 1 by ring, Real.rpow_add_one (by linarith)]
    rw [e]
    have : K * L ^ (2 + 4 * τ) * (Real.log α - Real.log α₀) ≤ K * L ^ (2 + 4 * τ) * L :=
      mul_le_mul_of_nonneg_left haL (by positivity)
    linarith
  have hD1 : 1 ≤ rankBound K τ L := by
    unfold rankBound; have := Real.rpow_nonneg hL0 (3 + 4 * τ); nlinarith
  have hW : 0 ≤ stepRad K K' τ L := by
    unfold stepRad
    have h1 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (2 * rankBound K τ L * L) := Real.log_nonneg (by nlinarith)
    positivity
  refine ⟨ha0, haL, hD, hW, hα1, ?_⟩
  have : Real.log (2 / α) ≤ Real.log (2 / α₀) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hα₀ hαα)
  linarith

/-- One increment preserves the invariants and raises `log α` by at least `2^{-13}`. -/
theorem iterInv_step {K K' τ L α₀ A₀card : ℝ} (hK : 0 < K) (hK' : 0 < K') (hL : 3 ≤ L) (hα₀ : 0 < α₀)
    (hLα : 3 + Real.log (2 / α₀) ≤ L) {Γ : Finset (AddChar G ℂ)} {r : ℝ} {A : Finset G}
    (hI : IterInv K K' τ L α₀ A₀card Γ r A) (hinc : StepIncrement K K' τ L Γ r A) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (r' : ℝ) (A' : Finset G), IterInv K K' τ L α₀ A₀card Γ' r' A' ∧
      Real.log ((A.card : ℝ) / (bohr Γ r).card) + (2 : ℝ)⁻¹ ^ 13 ≤
        Real.log ((A'.card : ℝ) / (bohr Γ' r').card) := by
  obtain ⟨ha0, haL, hD, hW, hα1, -⟩ := iterInv_facts hK hK' hL hα₀ hLα hI
  obtain ⟨hB, -, hA, hAne, hfree, hAcard, hαα, hrank, hrad⟩ := hI
  obtain ⟨Γ', r', A', t, g, hC, hCreg, hA'C, hA't, hg, hdens, hrank', hrad'⟩ := hinc
  have hBc : (0 : ℝ) < (bohr Γ r).card := by exact_mod_cast card_bohr_pos' Γ hB.2.1.le
  have hB'c : (0 : ℝ) < (bohr Γ' r').card := by exact_mod_cast card_bohr_pos' Γ' hC.2.1.le
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  set α := (A.card : ℝ) / (bohr Γ r).card with hα
  have hα0 : 0 < α := div_pos hAc hBc
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have hA'pos : (0 : ℝ) < A'.card := lt_of_lt_of_le (by positivity) hdens
  have hA'ne : A'.Nonempty := card_pos.1 (by exact_mod_cast hA'pos)
  set α' := (A'.card : ℝ) / (bohr Γ' r').card with hα'
  have hα'ge : Real.exp g * α ≤ α' := by rw [hα', le_div_iff₀ hB'c]; exact hdens
  have hlog' : g + Real.log α ≤ Real.log α' := by
    have := Real.log_le_log (by positivity) hα'ge
    rwa [Real.log_mul (Real.exp_pos g).ne' hα0.ne', Real.log_exp] at this
  have hL0 : 0 ≤ L := by linarith
  have hLp : 0 ≤ L ^ (2 + 4 * τ) := Real.rpow_nonneg hL0 _
  refine ⟨Γ', r', A', ⟨hC, hCreg, hA'C, hA'ne, threeAPFree_of_subset_image_add hfree hA't, ?_, ?_, ?_, ?_⟩,
    by linarith⟩
  · calc (A'.card : ℝ) ≤ (A.image (· + t)).card := by exact_mod_cast card_le_card hA't
      _ = A.card := by rw [card_image_add]
      _ ≤ A₀card := hAcard
  · have : α ≤ α' := le_trans (le_mul_of_one_le_left hα0.le (Real.one_le_exp hg0.le)) hα'ge
    linarith
  · have : K * L ^ (2 + 4 * τ) * (Real.log α - Real.log α₀) + K * (g * L ^ (2 + 4 * τ)) ≤
        K * L ^ (2 + 4 * τ) * (Real.log α' - Real.log α₀) := by
      have h1 : K * (g * L ^ (2 + 4 * τ)) = K * L ^ (2 + 4 * τ) * g := by ring
      rw [h1, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have hr0 : 0 < r := hB.2.1
    have hr'0 : 0 < r' := hC.2.1
    have hsplit : Real.log (1 / r') = Real.log (1 / r) + Real.log (r / r') := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have hstep : K' * (Real.log L * Real.log (2 * Γ.card * L)) ≤ stepRad K K' τ L := by
      unfold stepRad
      apply mul_le_mul_of_nonneg_left _ hK'.le
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by linarith))
      have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hB.1.card_pos
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hWg : stepRad K K' τ L ≤ 2 ^ 13 * stepRad K K' τ L * g := by
      have : (1 : ℝ) ≤ 2 ^ 13 * g := by
        have := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2 ^ 13)
        norm_num at this ⊢; linarith
      nlinarith
    rw [hsplit]
    have : 2 ^ 13 * stepRad K K' τ L * (Real.log α - Real.log α₀) + 2 ^ 13 * stepRad K K' τ L * g ≤
        2 ^ 13 * stepRad K K' τ L * (Real.log α' - Real.log α₀) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end LeanProofs.E142.RepeatedSmoothing
