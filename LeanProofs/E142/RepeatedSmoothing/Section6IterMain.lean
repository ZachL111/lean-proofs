import LeanProofs.E142.RepeatedSmoothing.Section6Iteration

/-!
# repeated-smoothing, Section 6, node T1i: the iteration bound (lines 966-986)

`iteration_bound`: if one step is available at every admissible state (the conclusion of `section6_step` at a fixed
`L` and group), then starting from the whole group (trivial character, radius one) and a nonempty
progression-free `A₀` with `L ≥ 3 + log(2/α₀)`,
`log M ≤ log 4 + 2 log(1/α₀) + 2D(log(128/c_loc²) + 2 log D + 2^{13} W L)` with `D = 1 + K L^{3+4τ}`,
`W = K' log L log(2DL)`: the paper's `log M ≤ log 4 + 2log(1/α_0) + 2d log(8(4d/c_loc)²/r)` with the bounds
`d ≤ D` ("all ranks are `O_τ(L^{3+4τ})`") and `log(1/r) ≤ 2^{13} W L` ("all log inverse radii are
`O_τ(L(log L)²)`").
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The terminal case of the iteration, with the invariant bounds on rank and radius. -/
theorem terminal_case {K K' τ L α₀ : ℝ} (hK : 0 < K) (hK' : 0 < K') (hL : 3 ≤ L) (hα₀ : 0 < α₀)
    (hLα : 3 + Real.log (2 / α₀) ≤ L) {Γ : Finset (AddChar G ℂ)} {r : ℝ} {A : Finset G}
    (hI : IterInv K K' τ L α₀ (α₀ * Fintype.card G) Γ r A) (hcount : StepCount Γ r A) :
    Real.log (Fintype.card G) ≤ Real.log 4 + 2 * Real.log (1 / α₀) +
      2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
        2 ^ 13 * stepRad K K' τ L * L) := by
  obtain ⟨ha0, haL, hD, hW, hα1, -⟩ := iterInv_facts hK hK' hL hα₀ hLα hI
  obtain ⟨hB, -, -, -, hfr, hAcard, hαα, -, hrad⟩ := hI
  obtain ⟨hΓ, hr, hr1⟩ := hB
  have hT := terminal_bound hΓ hr hr1 hfr hα₀ hAcard hαα hcount
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hΓ.card_pos
  have hd0 : (0 : ℝ) < Γ.card := by linarith
  rw [log_terminal_eq hd0 hr] at hT
  have hc := cloc_pos
  have hcl := cloc_le
  have hlogd : Real.log Γ.card ≤ Real.log (rankBound K τ L) := Real.log_le_log hd0 hD
  have hradL : Real.log (1 / r) ≤ 2 ^ 13 * stepRad K K' τ L * L := by
    refine hrad.trans (mul_le_mul_of_nonneg_left haL (by positivity))
  have hT0 : 0 ≤ Real.log (128 / cloc ^ 2) + 2 * Real.log Γ.card + Real.log (1 / r) := by
    have h1 : 0 ≤ Real.log (128 / cloc ^ 2) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    have h2 : 0 ≤ Real.log (Γ.card : ℝ) := Real.log_nonneg hd1
    have h3 : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
    linarith
  have hY : Real.log (128 / cloc ^ 2) + 2 * Real.log Γ.card + Real.log (1 / r) ≤
      Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) + 2 ^ 13 * stepRad K K' τ L * L := by
    linarith
  have h2 : 2 * (Γ.card : ℝ) * (Real.log (128 / cloc ^ 2) + 2 * Real.log Γ.card + Real.log (1 / r)) ≤
      2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
        2 ^ 13 * stepRad K K' τ L * L) := by
    apply mul_le_mul (by linarith) hY hT0 (by linarith)
  linarith

/-- **Node T1i** (lines 966-986). -/
theorem iteration_bound {K K' τ L : ℝ} (hK : 0 < K) (hK' : 0 < K') (hL : 3 ≤ L)
    (hstep : ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
      ∀ A : Finset G, A ⊆ bohr Γ r → A.Nonempty →
        3 + Real.log (2 / ((A.card : ℝ) / (bohr Γ r).card)) ≤ L →
        StepCount Γ r A ∨ StepIncrement K K' τ L Γ r A)
    {A₀ : Finset G} (hA₀ : A₀.Nonempty) (hfree : ThreeAPFree (A₀ : Set G))
    (hLα : 3 + Real.log (2 / ((A₀.card : ℝ) / Fintype.card G)) ≤ L) :
    Real.log (Fintype.card G) ≤ Real.log 4 + 2 * Real.log (1 / ((A₀.card : ℝ) / Fintype.card G)) +
      2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
        2 ^ 13 * stepRad K K' τ L * L) := by
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  have hA₀c : (0 : ℝ) < A₀.card := by exact_mod_cast hA₀.card_pos
  set α₀ : ℝ := (A₀.card : ℝ) / Fintype.card G with hα₀def
  have hα₀ : 0 < α₀ := div_pos hA₀c hM
  set bound := Real.log 4 + 2 * Real.log (1 / α₀) +
      2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
        2 ^ 13 * stepRad K K' τ L * L) with hbound
  have hLα0 : 3 + Real.log (2 / α₀) ≤ L := hLα
  have claim : ∀ n : ℕ, ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ) (A : Finset G),
      IterInv K K' τ L α₀ (α₀ * Fintype.card G) Γ r A →
      -Real.log ((A.card : ℝ) / (bohr Γ r).card) ≤ n * (2 : ℝ)⁻¹ ^ 13 →
      Real.log (Fintype.card G) ≤ bound := by
    intro n
    induction n with
    | zero =>
      intro Γ r A hI hn
      obtain ⟨-, -, -, -, hα1, hLα'⟩ := iterInv_facts hK hK' hL hα₀ hLα hI
      obtain ⟨hB, hreg, hA, hAne, -, -, -, -, -⟩ := id hI
      rcases hstep Γ r hB hreg A hA hAne hLα' with hcount | hinc
      · exact terminal_case hK hK' hL hα₀ hLα hI hcount
      · exfalso
        obtain ⟨Γ', r', A', hI', hup⟩ := iterInv_step hK hK' hL hα₀ hLα hI hinc
        obtain ⟨-, -, -, -, hα1', -⟩ := iterInv_facts hK hK' hL hα₀ hLα hI'
        obtain ⟨hB', -, -, hA'ne, -, -, -, -, -⟩ := hI'
        have hB'c : (0 : ℝ) < (bohr Γ' r').card := by exact_mod_cast card_bohr_pos' Γ' hB'.2.1.le
        have hA'c : (0 : ℝ) < A'.card := by exact_mod_cast hA'ne.card_pos
        have := Real.log_nonpos (div_pos hA'c hB'c).le hα1'
        have h0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 13 := by norm_num
        push_cast at hn
        linarith
    | succ m ih =>
      intro Γ r A hI hn
      obtain ⟨-, -, -, -, hα1, hLα'⟩ := iterInv_facts hK hK' hL hα₀ hLα hI
      obtain ⟨hB, hreg, hA, hAne, -, -, -, -, -⟩ := id hI
      rcases hstep Γ r hB hreg A hA hAne hLα' with hcount | hinc
      · exact terminal_case hK hK' hL hα₀ hLα hI hcount
      · obtain ⟨Γ', r', A', hI', hup⟩ := iterInv_step hK hK' hL hα₀ hLα hI hinc
        refine ih Γ' r' A' hI' ?_
        push_cast at hn ⊢
        linarith
  -- the start: the whole group, the trivial character, radius one
  have huniv : bohr ({0} : Finset (AddChar G ℂ)) 1 = univ := bohr_trivial zero_le_one
  have hI0 : IterInv K K' τ L α₀ (α₀ * Fintype.card G) {0} 1 A₀ := by
    have hα : (A₀.card : ℝ) / (bohr ({0} : Finset (AddChar G ℂ)) 1).card = α₀ := by
      rw [huniv, card_univ]
    refine ⟨isBohrPresentation_trivial, isRegular_trivial one_pos, by rw [huniv]; exact subset_univ _,
      hA₀, hfree, ?_, ?_, ?_, ?_⟩
    · rw [hα₀def]; field_simp; exact le_rfl
    · rw [hα]
    · rw [hα, sub_self, mul_zero, add_zero]; simp
    · rw [hα, sub_self, mul_zero]; simp
  refine claim ⌈-Real.log α₀ * 2 ^ 13⌉₊ {0} 1 A₀ hI0 ?_
  have hα : (A₀.card : ℝ) / (bohr ({0} : Finset (AddChar G ℂ)) 1).card = α₀ := by
    rw [huniv, card_univ]
  rw [hα]
  have h := Nat.le_ceil (-Real.log α₀ * 2 ^ 13)
  calc -Real.log α₀ = (-Real.log α₀ * 2 ^ 13) * (2 : ℝ)⁻¹ ^ 13 := by ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

end LeanProofs.E142.RepeatedSmoothing
