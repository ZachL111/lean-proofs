import LeanProofs.E142.RepeatedSmoothing.SiftLemma3
import LeanProofs.Common.BohrAnalysisSanity
import LeanProofs.E142.RepeatedSmoothing.ShellEq9

/-!
# Sanity lemmas for the definitions of `StatementsSift.lean`, and the non-vacuity witness of Lemma 3
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

section sanity

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `J` of two constant functions: `β (c ∘ c') = β c c'`. -/
theorem siftJ_const (β c c' : ℝ) (z : G) : siftJ β (fun _ => c) (fun _ => c') z = β * (c * c') := by
  simp [siftJ, corr]

/-- With the trivial character, `V_+` is the whole group. -/
theorem hostPlus_trivial {ρ L : ℝ} (hρ : 0 ≤ ρ) (ι : ℕ) :
    hostPlus ({0} : Finset (AddChar G ℂ)) ρ L ι = univ :=
  bohr_trivial (mul_nonneg (by
    have h1 := omega_nonneg ({0} : Finset (AddChar G ℂ)).card L
    have h2 : 0 ≤ ((ι : ℝ) + 1) * omega ({0} : Finset (AddChar G ℂ)).card L := by positivity
    linarith) hρ)

/-- `ρ = μ_{V_*} ∘ μ_{V_+}` is a density. -/
theorem isDensity_siftWeight (Γ : Finset (AddChar G ℂ)) {ρ L s : ℝ} (ι : ℕ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    IsDensity (siftWeight Γ ρ L ι s) :=
  ⟨corr_nonneg (mu_nonneg _) (mu_nonneg _), by
    rw [siftWeight, expect_corr, expect_mu (bohr_nonempty Γ (mul_nonneg hs hρ)),
      expect_mu (hostPlus_nonempty hρ), one_mul]⟩

/-- With trivial characters `ρ ≡ 1`. -/
theorem siftWeight_trivial {ρ L s : ℝ} (ι : ℕ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (z : G) :
    siftWeight ({0} : Finset (AddChar G ℂ)) ρ L ι s z = 1 := by
  rw [siftWeight, hostPlus_trivial hρ, bohr_trivial (mul_nonneg hs hρ)]
  simp [corr, mu_univ]

omit [AddCommGroup G] in
/-- `M_p` of the constant weight `1` and a constant `J ≡ c` is `c^p`. -/
theorem siftMoment_const [Nonempty G] (c : ℝ) (p : ℕ) :
    siftMoment (fun _ : G => (1 : ℝ)) (fun _ => c) p = c ^ p := by
  simp [siftMoment]

omit [AddCommGroup G] in
/-- `A_0 = 0` when `M_0 = 1`. -/
theorem siftA_zero {w J : G → ℝ} (b : ℝ) (hw1 : 𝔼 x, w x = 1) : siftA w J b 0 = 0 := by
  simp [siftA, siftMoment, hw1]

omit [AddCommGroup G] in
/-- `Δ_1 = A_1` when `M_0 = 1`. -/
theorem siftDelta_one {w J : G → ℝ} (b : ℝ) (hw1 : 𝔼 x, w x = 1) : siftDelta w J b 1 = siftA w J b 1 := by
  simp [siftDelta, siftA_zero b hw1]

omit [AddCommGroup G] in
/-- Membership in the shell `S = {e^b ≤ βg < 2e^b}`. -/
theorem mem_shell {β b : ℝ} {g : G → ℝ} {x : G} :
    x ∈ shell β b g ↔ Real.exp b ≤ β * g x ∧ β * g x < 2 * Real.exp b := by
  classical
  simp [shell]

end sanity

/-- A small case: `M_p`, `A_p`, `Δ_p` for `J ≡ c > 0` under any density weight: `A_p = p(b - log c)`
and `Δ_p = b - log c`. -/
example (c b : ℝ) :
    siftA (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => c) b 2 = 2 * (b - Real.log c) := by
  rw [siftA, siftMoment_const, Real.log_pow]; push_cast; ring

/-- The hypotheses of Lemma 3 can be met: `G = ZMod 3`, the trivial character, `ρ = 1`, `L = 1`, `q = f = h = 1`,
`m = 1`, `ι = 0`, `β = 1`, `a = a_h = b = 0`, `s = ω`, `p = 1`. -/
theorem lemma_3_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (L : ℝ) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ)
      (q : G → ℝ) (m : ℝ) (ι : ℕ) (β a aₕ b : ℝ) (f h : G → ℝ) (s : ℝ) (p : ℕ),
      Odd (Fintype.card G) ∧ IsBohrPresentation Γ ρ ∧ IsRegular Γ ρ ∧
      IsDensity q ∧ HasPointCost q Γ ρ L m ι ∧ 1 ≤ m ∧ (ι : ℝ) ≤ L ∧
      0 < β ∧ β ≤ 1 ∧ IsSubdensity f ∧ IsSubdensity h ∧
      (∀ x, β * f x ≤ Real.exp a) ∧ (∀ x, β * h x ≤ Real.exp aₕ) ∧
      Real.exp b ≤ β * 𝔼 x, conv f q x * h x ∧
      omega Γ.card L / 2 ≤ s ∧ s ≤ omega Γ.card L ∧ IsRegular Γ (s * ρ) ∧ 1 ≤ p := by
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  have hd1 : IsDensity (fun _ : ZMod 3 => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
  have hω : 0 < omega ({0} : Finset (AddChar (ZMod 3) ℂ)).card 1 := by
    simp only [omega, Finset.card_singleton]; norm_num
  have hconv : ∀ x : ZMod 3, conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1) x = 1 := fun x => by
    simp [conv]
  refine ⟨ZMod 3, inferInstance, inferInstance, 1, {0}, 1, fun _ => 1, 1, 0, 1, 0, 0, 0,
    fun _ => 1, fun _ => 1, omega ({0} : Finset (AddChar (ZMod 3) ℂ)).card 1, 1,
    by rw [ZMod.card]; exact ⟨1, rfl⟩, isBohrPresentation_trivial, isRegular_trivial one_pos, hd1,
    ⟨fun x _ => ?_, fun x => ?_⟩, le_rfl, by norm_num, one_pos, le_rfl, hd1.isSubdensity,
    hd1.isSubdensity, fun x => by simp, fun x => by simp, ?_, by linarith, le_rfl,
    isRegular_trivial (by rw [mul_one]; exact hω), le_rfl⟩
  · rw [bohr_trivial (by simp)]; exact Finset.mem_univ x
  · rw [bohr_trivial zero_le_one, Finset.card_univ, hcard]
    have : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    exact div_le_div_of_nonneg_right this (by norm_num)
  · simp only [hconv, Real.exp_zero, one_mul, mul_one]
    simp

/-- The hypotheses of `Equation_6` can be met for every `L ≥ 1` (so beyond the threshold `L₀ = 1` of
`equation_6`): the same instance as `lemma_3_nonvacuous`, with `s = ω`. -/
theorem equation_6_nonvacuous (L : ℝ) (hL : 1 ≤ L) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ)
      (q : G → ℝ) (m : ℝ) (ι : ℕ) (β a aₕ b : ℝ) (f h : G → ℝ) (s : ℝ),
      Odd (Fintype.card G) ∧ IsBohrPresentation Γ ρ ∧ IsRegular Γ ρ ∧
      IsDensity q ∧ HasPointCost q Γ ρ L m ι ∧ 1 ≤ m ∧ (ι : ℝ) ≤ L ∧
      0 < β ∧ β ≤ 1 ∧ IsSubdensity f ∧ IsSubdensity h ∧
      (∀ x, β * f x ≤ Real.exp a) ∧ (∀ x, β * h x ≤ Real.exp aₕ) ∧
      Real.exp b ≤ β * 𝔼 x, conv f q x * h x ∧
      omega Γ.card L / 2 ≤ s ∧ s ≤ omega Γ.card L ∧ IsRegular Γ (s * ρ) := by
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  have hd1 : IsDensity (fun _ : ZMod 3 => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
  have hω : 0 < omega ({0} : Finset (AddChar (ZMod 3) ℂ)).card L :=
    omega_pos (by simp) (by linarith)
  have hconv : ∀ x : ZMod 3, conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1) x = 1 := fun x => by
    simp [conv]
  refine ⟨ZMod 3, inferInstance, inferInstance, {0}, 1, fun _ => 1, 1, 0, 1, 0, 0, 0,
    fun _ => 1, fun _ => 1, omega ({0} : Finset (AddChar (ZMod 3) ℂ)).card L,
    by rw [ZMod.card]; exact ⟨1, rfl⟩, isBohrPresentation_trivial, isRegular_trivial one_pos, hd1,
    ⟨fun x _ => ?_, fun x => ?_⟩, le_rfl, by norm_num; linarith, one_pos, le_rfl, hd1.isSubdensity,
    hd1.isSubdensity, fun x => by simp, fun x => by simp, ?_, by linarith, le_rfl,
    isRegular_trivial (by rw [mul_one]; exact hω)⟩
  · rw [bohr_trivial (by have := omega_nonneg ({0} : Finset (AddChar (ZMod 3) ℂ)).card L; simp)]
    exact Finset.mem_univ x
  · rw [bohr_trivial zero_le_one, Finset.card_univ, hcard]
    have : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    exact div_le_div_of_nonneg_right this (by norm_num)
  · simp only [hconv, Real.exp_zero, one_mul, mul_one]
    simp

open scoped Classical in
/-- The hypotheses of `Equation_9` can be met for every `0 < η₀ ≤ 1`, with `B₀ = 1`: `G = ZMod 3`,
`f = q` the point mass at `0`, `β = 1`, `a = v = log 3`. -/
theorem equation_9_nonvacuous (η₀ : ℝ) (hη : 0 < η₀) (hη1 : η₀ ≤ 1) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (β a v : ℝ) (f q : G → ℝ),
      Odd (Fintype.card G) ∧ 0 < β ∧ IsSubdensity f ∧ (∀ x, β * f x ≤ Real.exp a) ∧ IsDensity q ∧
      Real.exp v = β * l2sq (conv f q) ∧ 0 < v ∧
      η₀ * Real.exp v ≤
        𝔼 x, conv f q x * (β * conv f q x) * (if Real.exp 1 ≤ β * conv f q x then (1 : ℝ) else 0) := by
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  have hg : conv (pointMass : ZMod 3 → ℝ) pointMass = pointMass := funext fun x => conv_pointMass _ x
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  refine ⟨ZMod 3, inferInstance, inferInstance, 1, Real.log 3, Real.log 3, pointMass, pointMass,
    by rw [ZMod.card]; exact ⟨1, rfl⟩, one_pos, isDensity_pointMass.isSubdensity, fun x => ?_,
    isDensity_pointMass, ?_, Real.log_pos (by norm_num), ?_⟩
  · rw [one_mul, Real.exp_log (by norm_num), ← hcard]; exact pointMass_le x
  · rw [hg, one_mul, l2sq_pointMass, hcard, Real.exp_log (by norm_num)]
  · rw [hg, Real.exp_log (by norm_num)]
    have hpt : ∀ x : ZMod 3, (pointMass x : ℝ) * (1 * pointMass x) *
        (if Real.exp 1 ≤ 1 * pointMass x then (1 : ℝ) else 0) = pointMass x ^ 2 := by
      intro x
      unfold pointMass
      split_ifs with h1 h2 h2 <;> simp_all <;> norm_num
    simp only [hpt]
    have : 𝔼 x : ZMod 3, (pointMass x : ℝ) ^ 2 = 3 := by
      have := l2sq_pointMass (G := ZMod 3); rw [hcard] at this; exact this
    rw [this]; linarith

end LeanProofs.E142.RepeatedSmoothing
