import LeanProofs.E142.RepeatedSmoothing.Section6Basic
import LeanProofs.E142.RepeatedSmoothing.SiftShifts

/-!
# repeated-smoothing, Section 6, node T1f: the sift to (17) (lines 937-954)

"Take `ℓ = max(6p, 1024)` and `s_mom = (E ρ D^ℓ)^{1/ℓ}`. Intersect `V` with `ℓ` independent uniform translates
of `P`, obtaining `X` of relative size `υ` in `V`. A pair `x, y ∈ V` survives one shift with probability
`βα_P² D(y-x)`. Thus `E υ = (βα_P)^ℓ`, `E υ² = (βα_P² s_mom)^ℓ`. Under weighting by `υ²/E υ²`, the
expectation of `1/υ` is at most `(α_P s_mom)^{-ℓ}`, and the expected fraction of pairs in `X` with
`D(y-x) < (1-2^{-7})s_mom` is at most `(1-2^{-7})^ℓ`. Choose an outcome for which both quantities are at most
four times these bounds. As `4(1-2^{-7})^{1024} < 2^{-7}`, `log(|V|/|X|) ≪ L²`,
`β‖μ_P*μ_X‖₂² = E_{x,y∈X} D(y-x) ≥ (1-2^{-7})²(1+2^{-5}) > 1+2^{-7}`."

Lean works with the unnormalised counts: for `ζ : Fin ℓ → G`, `X_ζ = {x ∈ V : x + ζ_i ∈ P ∀ i}` (the
intersection of `V` with the translates `P - ζ_i`); the sums over all `ζ` replace the expectations (each
`ζ_i` uniform on `G`). With `S = E ρ D^ℓ = s_mom^ℓ`, a pair is bad when `D(y-x)^ℓ < (1-2^{-7})^ℓ S`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The indicator of `P` as a real function. -/
noncomputable def ind (P : Finset G) (x : G) : ℝ := if x ∈ P then 1 else 0

/-- `N(z) = #{u ∈ P : u + z ∈ P}`. -/
noncomputable def pairCount (P : Finset G) (z : G) : ℝ := ∑ u, ind P u * ind P (u + z)

/-- The sifted set `X_ζ = V ∩ ⋂_i (P - ζ_i)`. -/
noncomputable def siftSet (V P : Finset G) {ℓ : ℕ} (ζ : Fin ℓ → G) : Finset G :=
  V.filter fun x => ∀ i, x + ζ i ∈ P

theorem ind_nonneg (P : Finset G) (x : G) : 0 ≤ ind P x := by unfold ind; split_ifs <;> norm_num

theorem prod_ind (P : Finset G) {ℓ : ℕ} (ζ : Fin ℓ → G) (x : G) :
    ∏ i, ind P (x + ζ i) = if ∀ i, x + ζ i ∈ P then 1 else 0 := by
  unfold ind; rw [Finset.prod_boole]; simp

theorem sum_siftSet (V P : Finset G) {ℓ : ℕ} (ζ : Fin ℓ → G) (f : G → ℝ) :
    ∑ x ∈ siftSet V P ζ, f x = ∑ x ∈ V, (∏ i, ind P (x + ζ i)) * f x := by
  unfold siftSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_ind]; split_ifs <;> simp

/-- `Σ_z 1_P(x+z) 1_P(y+z) = N(y - x)`. -/
theorem sum_ind_mul_ind (P : Finset G) (x y : G) :
    ∑ z, ind P (x + z) * ind P (y + z) = pairCount P (y - x) := by
  unfold pairCount
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => by
    simp only [Equiv.coe_addLeft]; congr 2; abel

/-- `Σ_ζ |X_ζ| = |V| |P|^ℓ` (line 942, `E υ = (βα_P)^ℓ`). -/
theorem sum_card_siftSet (V P : Finset G) (ℓ : ℕ) :
    ∑ ζ : Fin ℓ → G, ((siftSet V P ζ).card : ℝ) = V.card * (P.card : ℝ) ^ ℓ := by
  have h1 : ∀ ζ : Fin ℓ → G, ((siftSet V P ζ).card : ℝ) = ∑ x ∈ V, ∏ i, ind P (x + ζ i) := by
    intro ζ
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_siftSet]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : G, ∑ ζ : Fin ℓ → G, ∏ i, ind P (x + ζ i) = (P.card : ℝ) ^ ℓ := by
    intro x
    rw [sum_pi_prod ℓ (fun z => ind P (x + z))]
    congr 1
    unfold ind
    rw [Finset.sum_boole]
    have : (univ.filter fun z => x + z ∈ P) = P.image (fun u => u - x) := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨x + z, h, by abel⟩
      · rintro ⟨u, hu, rfl⟩; simpa using hu
    rw [this, card_image_of_injective _ sub_left_injective]
  simp_rw [h2]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The double count over pairs (lines 941-946): for any weight `c`,
`Σ_ζ Σ_{x,y ∈ X_ζ} c(x,y) = Σ_{x,y ∈ V} c(x,y) N(y-x)^ℓ`. -/
theorem sum_pairs_siftSet (V P : Finset G) (ℓ : ℕ) (c : G → G → ℝ) :
    ∑ ζ : Fin ℓ → G, ∑ x ∈ siftSet V P ζ, ∑ y ∈ siftSet V P ζ, c x y =
      ∑ x ∈ V, ∑ y ∈ V, c x y * pairCount P (y - x) ^ ℓ := by
  have h1 : ∀ ζ : Fin ℓ → G, ∑ x ∈ siftSet V P ζ, ∑ y ∈ siftSet V P ζ, c x y =
      ∑ x ∈ V, ∑ y ∈ V, c x y * ∏ i, (ind P (x + ζ i) * ind P (y + ζ i)) := by
    intro ζ
    rw [sum_siftSet]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_siftSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, sum_pi_prod ℓ (fun z => ind P (x + z) * ind P (y + z)), sum_ind_mul_ind]

/-- `N(z) = (M β_P²/β) D(z)` with `D = β(μ_P∘μ_P)` (line 941: survival probability `βα_P²D(y-x)`). -/
theorem pairCount_eq (P : Finset G) {β : ℝ} (hβ : 0 < β) (z : G) :
    pairCount P z = (Fintype.card G : ℝ) * beta P ^ 2 / β * (β * corr (mu P) (mu P) z) := by
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  unfold corr pairCount
  rw [Fintype.expect_eq_sum_div_card]
  have : ∀ u, mu P u * mu P (u + z) = (beta P)⁻¹ ^ 2 * (ind P u * ind P (u + z)) := by
    intro u; rw [mu_apply, mu_apply]; unfold ind; split_ifs <;> ring
  simp_rw [this, ← Finset.mul_sum]
  rcases (beta_nonneg P).eq_or_lt with hb | hb
  · -- `P` empty
    have hP : P = ∅ := by
      unfold beta at hb
      have : (P.card : ℝ) = 0 := by
        rcases div_eq_zero_iff.1 hb.symm with h | h
        · exact h
        · exact absurd h hM.ne'
      exact card_eq_zero.1 (by exact_mod_cast this)
    subst hP; simp [ind]
  · field_simp

theorem sum_mu_mul (X : Finset G) (g : G → ℝ) : ∑ y, mu X y * g y = (beta X)⁻¹ * ∑ y ∈ X, g y := by
  rw [Finset.mul_sum]
  calc ∑ y, mu X y * g y = ∑ y ∈ X, mu X y * g y :=
        (Finset.sum_subset (subset_univ X) fun y _ hy => by rw [mu_apply, if_neg hy, zero_mul]).symm
    _ = _ := Finset.sum_congr rfl fun y hy => by rw [mu_apply, if_pos hy]

/-- `E_x E_y μ_X(x) μ_X(y) φ(x,y) = |X|^{-2} Σ_{x,y ∈ X} φ(x,y)`. -/
theorem expect_expect_mu (X : Finset G) (φ : G → G → ℝ) :
    𝔼 x, 𝔼 y, mu X x * mu X y * φ x y = (∑ x ∈ X, ∑ y ∈ X, φ x y) / (X.card : ℝ) ^ 2 := by
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  simp_rw [Fintype.expect_eq_sum_div_card]
  have h1 : ∀ x, (∑ y, mu X x * mu X y * φ x y) / (Fintype.card G : ℝ) =
      mu X x * ((beta X)⁻¹ * (∑ y ∈ X, φ x y) / (Fintype.card G : ℝ)) := by
    intro x
    have : ∑ y, mu X x * mu X y * φ x y = mu X x * ∑ y, mu X y * φ x y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, sum_mu_mul]; ring
  simp_rw [h1]
  rw [sum_mu_mul, ← Finset.sum_div, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos X.card with hX | hX
  · rw [card_eq_zero.1 hX]; simp
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hX
  unfold beta
  field_simp

/-- `β‖μ_P*μ_X‖₂² = E_{x,y∈X} D(y - x)` (line 947). -/
theorem beta_l2sq_conv_mu (P X : Finset G) (β : ℝ) :
    β * l2sq (conv (mu P) (mu X)) =
      (∑ x ∈ X, ∑ y ∈ X, β * corr (mu P) (mu P) (y - x)) / (X.card : ℝ) ^ 2 := by
  have h := expect_conv_mul_conv β (mu P) (mu P) (mu X) (mu X)
  unfold l2sq
  simp_rw [sq]
  rw [h, expect_expect_mu X (fun x y => siftJ β (mu P) (mu P) (y - x)), sq]
  rfl

end LeanProofs.E142.RepeatedSmoothing
