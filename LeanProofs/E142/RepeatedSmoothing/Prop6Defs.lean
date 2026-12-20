import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.E142.RepeatedSmoothing.ShellEq9
import LeanProofs.E142.RepeatedSmoothing.CapTest
import LeanProofs.E142.RepeatedSmoothing.Lemma4Energy

/-!
# repeated-smoothing, Proposition 6: the called lemmas in per-group form, the goal, the cap test

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 647-863.

The proof of Proposition 6 calls Lemma 4 twice with fixed parameters, Lemma 5 once and eq. (9) once, each
many times along the iteration but always in one fixed group and with one fixed `L`. `Lemma4At`, `Lemma5At`
and `Eq9At` are the bodies of the statements `Lemma_4`, `Lemma_5`, `Equation_9` for one group and one value
of the constants; `lemma4At_of_lemma_4`, `lemma5At` and `eq9At` say that the statements give them (the first
two by unfolding only). `P6Goal` is the conclusion (18) of `Proposition_6`. `cap_test` is the test of
lines 693-703 in the form used after every candidate Bohr set.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- The body of `Lemma_4` for one group, one `L` and given constants. -/
def Lemma4At (G : Type) [AddCommGroup G] [Fintype G] (κ η τ C₁ vhigh K K' L : ℝ) : Prop :=
  ∀ (β a : ℝ) (f : G → ℝ), 0 < β → β ≤ 1 → IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → a ≤ C₁ * L →
    ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
    ∀ (q : G → ℝ) (m : ℝ) (ι : ℕ), IsDensity q → HasPointCost q Γ ρ L m ι → (ι : ℝ) ≤ L / 2 →
      L ^ 2 ≤ m → m ≤ L ^ 6 →
      κ * a ≤ Real.log (β * l2sq (conv f q)) → vhigh ≤ Real.log (β * l2sq (conv f q)) →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧ ρ' ≤ ρ ∧
      Real.exp ((1 - η) * Real.log (β * l2sq (conv f q))) ≤ β * l2sq (conv f (mu (bohr Γ' ρ'))) ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (m * a ^ (1 + τ) * L ^ τ) ∧
      Real.log (ρ / ρ') ≤ K' * (Real.log L * Real.log (2 * (Γ.card : ℝ) * L))

/-- `Lemma_4` is: for all admissible fixed parameters there are constants with `Lemma4At` for every large
`L` and every group of odd order. -/
theorem lemma4At_of_lemma_4 (h : Lemma_4) {κ η τ C₁ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hη : 0 < η)
    (hη1 : η < 1 / 4) (hτ : 0 < τ) (hτ1 : τ < 1 / 4) (hC : 1 ≤ C₁) :
    ∃ vhigh L₀ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
        Lemma4At G κ η τ C₁ vhigh K K' L :=
  h κ η τ C₁ hκ hκ1 hη hη1 hτ hτ1 hC

/-- The body of `Lemma_5` for one group, one `L` and given constants. -/
def Lemma5At (G : Type) [AddCommGroup G] [Fintype G] (B₀ η₀ K K' L : ℝ) : Prop :=
  ∀ (β a : ℝ) (f : G → ℝ), 0 < β → β ≤ 1 → IsDensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < a → a ≤ L →
    ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
    ∀ (q : G → ℝ) (m : ℝ) (ι : ℕ), IsDensity q → HasPointCost q Γ ρ L m ι → 1 ≤ m → (ι : ℝ) ≤ L →
      m ≤ L ^ 6 →
      1 ≤ β * l2sq (conv f q) →
      (𝔼 x, conv f q x * (β * conv f q x) *
          (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0)) < η₀ * (β * l2sq (conv f q)) →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (m * (1 + a)) ∧
      ρ / (2 * (Γ.card : ℝ) * L) ^ K' ≤ ρ' ∧ ρ' ≤ ρ ∧
      (1 - 2 * η₀) ^ 2 * (β * l2sq (conv f q)) ≤ β * l2sq (conv (conv f (mu (bohr Γ' ρ'))) q)

/-- `Lemma_5` in per-group form. -/
theorem lemma5At_of_lemma_5 (h : Lemma_5) {B₀ η₀ : ℝ} (hB : 1 < B₀) (hη : 0 < η₀) (hη1 : η₀ < 1 / 100) :
    ∃ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ L : ℝ,
      ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → Lemma5At G B₀ η₀ K K' L :=
  h B₀ η₀ hB hη hη1

/-- What the proof of Proposition 6 takes from the shell selection and eq. (9) (lines 329-360), for one
group: a shell height `b ≥ B₀` and the shell `Sh`, with `h = μ_Sh`, `H = β/β_Sh`, `D = He^{-b}`, and the
inequalities `b ≤ a`, `e^b ≤ H`, `h ≤ D g`, `β 𝔼 g h ≥ e^b`, `v - w ≤ 2b - log H ≤ v`, `v ≤ b + K`,
`w ≤ K' log(2 + min(b, a - v))`. -/
def Eq9At (G : Type) [AddCommGroup G] [Fintype G] (η₀ K K' B₀ : ℝ) : Prop :=
  ∀ (β a v : ℝ) (f q : G → ℝ), 0 < β → IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → IsDensity q →
    Real.exp v = β * l2sq (conv f q) → 0 < v →
    η₀ * Real.exp v ≤
      𝔼 x, conv f q x * (β * conv f q x) * (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0) →
  ∃ (b : ℝ) (Sh : Finset G), B₀ ≤ b ∧ b ≤ a ∧ Real.exp b ≤ β / beta Sh ∧
    (∀ x, mu Sh x ≤ β / beta Sh * Real.exp (-b) * conv f q x) ∧
    Real.exp b ≤ β * 𝔼 x, conv f q x * mu Sh x ∧
    2 * b - Real.log (β / beta Sh) ≤ v ∧ v ≤ b + K ∧
    ∃ w : ℝ, v - w ≤ 2 * b - Real.log (β / beta Sh) ∧ w ≤ K' * Real.log (2 + min b (a - v))

/-- `Equation_9` gives `Eq9At`, with constants depending on `η₀` only and chosen before `B₀`. -/
theorem eq9At_of_equation_9 (h : Equation_9) {η₀ : ℝ} (hη : 0 < η₀) :
    ∃ K K' : ℝ, 0 < K' ∧ ∀ B₀ : ℝ, 1 ≤ B₀ →
      ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → Eq9At G η₀ K K' B₀ := by
  obtain ⟨c, _, K, K', hK', h9⟩ := h η₀ hη
  refine ⟨K, K', hK', fun B₀ hB₀ G _ _ hodd => ?_⟩
  intro β a v f q hβ hf hfa hq hv hv0 hyp
  obtain ⟨i, _, h1, h2, _, h4, h5, h6, h7, h8, h9'⟩ :=
    h9 B₀ hB₀ G hodd β a v f q hβ hf hfa hq hv hv0 (by convert hyp)
  refine ⟨B₀ + i * Real.log 2, shell β (B₀ + i * Real.log 2) (conv f q), ?_, h1, h2, h4, h5, h7, h8,
    _, h6, h9'⟩
  have : 0 ≤ (i : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  linarith

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The conclusion (18) of Proposition 6 for given data and constants. -/
def P6Goal (f₀ : G → ℝ) (Γ : Finset (AddChar G ℂ)) (ρ β L τ K K' : ℝ) : Prop :=
  ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' R : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧ ρ' ≤ ρ ∧
    (2 : ℝ)⁻¹ ^ 10 ≤ R ∧
    R ≤ Real.log (β * supNorm (conv f₀ (mu (bohr Γ' ρ')))) ∧
    (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (R * L ^ (2 + 4 * τ)) ∧
    Real.log (ρ / ρ') ≤ K' * (Real.log L * Real.log (2 * (Γ.card : ℝ) * L))

/-- **The cap test** (lines 693-703) for a candidate `C = V(Γ', ρ')` whose rank and radius are within the
bounds of (18) for `R = a'`: either (18) holds, or `a'` is a cap for every smoothing of `f₀` by `μ_C`. -/
theorem p6_cap_test {f₀ : G → ℝ} {Γ Γ' : Finset (AddChar G ℂ)} {ρ ρ' β L τ K K' a' : ℝ} (hβ : 0 < β)
    (hV : IsBohrPresentation Γ' ρ') (hreg : IsRegular Γ' ρ') (hρ : ρ' ≤ ρ) (ha : (2 : ℝ)⁻¹ ^ 10 ≤ a')
    (hrank : (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (a' * L ^ (2 + 4 * τ)))
    (hrad : Real.log (ρ / ρ') ≤ K' * (Real.log L * Real.log (2 * (Γ.card : ℝ) * L))) :
    P6Goal f₀ Γ ρ β L τ K K' ∨
      ∀ θ : G → ℝ, IsDensity θ → ∀ x, β * conv (conv f₀ θ) (mu (bohr Γ' ρ')) x ≤ Real.exp a' := by
  by_cases htest : a' ≤ Real.log (β * supNorm (conv f₀ (mu (bohr Γ' ρ'))))
  · exact Or.inl ⟨Γ', ρ', a', hV, hreg, hρ, ha, htest, hrank, hrad⟩
  · right
    rw [not_le] at htest
    have hfail : β * supNorm (conv f₀ (mu (bohr Γ' ρ'))) < Real.exp a' := by
      by_cases hpos : 0 < β * supNorm (conv f₀ (mu (bohr Γ' ρ')))
      · rwa [Real.log_lt_iff_lt_exp hpos] at htest
      · exact lt_of_le_of_lt (not_lt.1 hpos) (Real.exp_pos _)
    exact fun θ hθ x => cap_of_failed_test hβ.le hθ hfail x

/-! ### Small facts of analysis used along the proof -/

/-- Cauchy-Schwarz for a pairing: `e^t ≤ β 𝔼 u v` gives positive energies with
`2t ≤ log(β‖u‖₂²) + log(β‖v‖₂²)`. -/
theorem p6_pair_cs {β t : ℝ} {u v : G → ℝ} (hβ : 0 < β) (hp : Real.exp t ≤ β * 𝔼 x, u x * v x) :
    0 < β * l2sq u ∧ 0 < β * l2sq v ∧
      2 * t ≤ Real.log (β * l2sq u) + Real.log (β * l2sq v) := by
  have hE : 0 < β * 𝔼 x, u x * v x := lt_of_lt_of_le (Real.exp_pos t) hp
  have hcs := l4_expect_mul_sq_le u v
  have hu0 := l2sq_nonneg u
  have hv0 := l2sq_nonneg v
  have hsq : Real.exp t ^ 2 ≤ (β * l2sq u) * (β * l2sq v) := by
    have h1 : Real.exp t ^ 2 ≤ (β * 𝔼 x, u x * v x) ^ 2 := pow_le_pow_left₀ (Real.exp_pos t).le hp 2
    have h2 : (β * 𝔼 x, u x * v x) ^ 2 ≤ β ^ 2 * (l2sq u * l2sq v) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
    nlinarith
  have hprod : 0 < (β * l2sq u) * (β * l2sq v) := lt_of_lt_of_le (by positivity) hsq
  have hupos : 0 < l2sq u := by
    rcases hu0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hprod; simp at hprod
  have hvpos : 0 < l2sq v := by
    rcases hv0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hprod; simp at hprod
  refine ⟨by positivity, by positivity, ?_⟩
  have h3 := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Real.log_exp, Real.log_mul (by positivity) (by positivity)] at h3
  push_cast at h3
  linarith

omit [AddCommGroup G] in
/-- Clipping at height `T` (line 749): `𝔼 (u - min(u, T)) ≤ ‖u‖₂²/T` for `u ≥ 0`. -/
theorem p6_expect_sub_min_le {u : G → ℝ} (hu : ∀ x, 0 ≤ u x) {T : ℝ} (hT : 0 < T) :
    𝔼 x, (u x - min (u x) T) ≤ l2sq u / T := by
  unfold l2sq
  rw [Finset.expect_div]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [le_div_iff₀ hT]
  rcases le_total (u x) T with h | h
  · rw [min_eq_left h]; nlinarith [hu x]
  · rw [min_eq_right h]; nlinarith [hu x]

/-- `μ_C` is symmetric for a Bohr set `C`. -/
theorem p6_mu_bohr_neg (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x : G) :
    mu (bohr Γ ρ) (-x) = mu (bohr Γ ρ) x := by
  classical
  rw [mu_apply, mu_apply]
  by_cases hx : x ∈ bohr Γ ρ
  · rw [if_pos hx, if_pos (neg_mem_bohr hx)]
  · have : -x ∉ bohr Γ ρ := fun h => hx (by simpa using neg_mem_bohr h)
    rw [if_neg hx, if_neg this]

/-- Moving a symmetric smoothing across a pairing: `𝔼 (u*μ) h = 𝔼 u (h*μ)` (line 836). -/
theorem p6_expect_conv_mul_symm (u h μ : G → ℝ) (hμ : ∀ x, μ (-x) = μ x) :
    𝔼 x, conv u μ x * h x = 𝔼 x, u x * conv h μ x := by
  unfold conv
  simp_rw [Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun x _ => ?_
  have : μ (x - y) = μ (y - x) := by rw [← hμ (x - y), neg_sub]
  rw [this]; ring

end LeanProofs.E142.RepeatedSmoothing
