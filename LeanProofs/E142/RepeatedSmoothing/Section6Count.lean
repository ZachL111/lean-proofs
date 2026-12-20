import LeanProofs.E142.RepeatedSmoothing.Section6Basic

/-!
# repeated-smoothing, Section 6, node T1b: the count (26) (lines 888-898)

"If `β E(μ_P*μ_P)μ_{C_mid} ≥ 1/2`, counting ordered endpoints in `P` gives at least
`M² β_{B_end} β_{B_mid} α_P² γ/2 ≥ α³ M² β_{B_end} β_{B_mid}/4` ordered solutions `x+z=2y` in `A`. Indeed the
average on the left of the test is the number of pairs `x,z ∈ P` with `x+z ∈ C_mid`, multiplied by
`|B_end|/(|P|²|C_mid|)`. Each pair gives a unique midpoint."

Here `C_mid = 2·Q` with `Q = A⁺ ∩ B_mid`, `P = A⁺ ∩ B_end`, `γ = |C_mid|/|B_dbl| = |Q|/|B_mid|`, and
`M² β_{B_end} β_{B_mid} = |B_end| |B_mid|`. The solutions are counted in `A⁺` (a translate of `A`, with the
same number of solutions).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The pairs `(x, z) ∈ P²` with `x + z ∈ C`. -/
noncomputable def pairsInto [DecidableEq G] (P C : Finset G) : Finset (G × G) :=
  (P ×ˢ P).filter fun p => p.1 + p.2 ∈ C

/-- Line 896: `β_T E(μ_P*μ_P)μ_C = #{(x,z) ∈ P² : x+z ∈ C} · |T|/(|P|²|C|)`. -/
theorem beta_expect_conv_mu_mul_mu [DecidableEq G] (P C T : Finset G) :
    beta T * 𝔼 x, conv (mu P) (mu P) x * mu C x =
      ((pairsInto P C).card : ℝ) * T.card / ((P.card : ℝ) ^ 2 * C.card) := by
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  have key : ∑ x, ∑ y, (if y ∈ P then (1:ℝ) else 0) * (if x - y ∈ P then 1 else 0) *
      (if x ∈ C then 1 else 0) = (pairsInto P C).card := by
    rw [Finset.sum_comm]
    have h1 : ∀ y : G, ∑ x, (if y ∈ P then (1:ℝ) else 0) * (if x - y ∈ P then 1 else 0) *
        (if x ∈ C then 1 else 0) =
        ∑ z, (if y ∈ P then (1:ℝ) else 0) * (if z ∈ P then 1 else 0) * (if y + z ∈ C then 1 else 0) := by
      intro y
      exact Fintype.sum_equiv (Equiv.addLeft (-y)) _ _ fun x => by
        simp [sub_eq_neg_add, add_comm]
    simp_rw [h1]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    unfold pairsInto
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_subset (subset_univ (P ×ˢ P))]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      simp [h1, h2]
    · intro p _ hp
      rw [mem_product, not_and_or] at hp
      rcases hp with hp | hp <;> simp [hp]
  have hx : ∀ x, conv (mu P) (mu P) x * mu C x = (beta P)⁻¹ ^ 2 * (beta C)⁻¹ / (Fintype.card G : ℝ) *
      ∑ y, (if y ∈ P then (1:ℝ) else 0) * (if x - y ∈ P then 1 else 0) * (if x ∈ C then 1 else 0) := by
    intro x
    unfold conv
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mu_apply P, mu_apply P, mu_apply C]
    split_ifs <;> ring
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [hx]
  rw [← Finset.mul_sum, key]
  unfold beta
  rcases Nat.eq_zero_or_pos P.card with hP | hP
  · simp [hP]
  rcases Nat.eq_zero_or_pos C.card with hC | hC
  · simp [hC]
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hP
  have hCc : (0 : ℝ) < C.card := by exact_mod_cast hC
  field_simp

/-- Every pair `(x, z) ∈ P²` with `x + z ∈ 2·Q` gives a solution `x + z = 2y` in `A⁺` (`P, Q ⊆ A⁺`). -/
theorem card_pairsInto_le [DecidableEq G] {Ap P Q : Finset G} (hP : P ⊆ Ap) (hQ : Q ⊆ Ap) :
    (pairsInto P (Q.image (2 • ·))).card ≤ threeAPCount Ap := by
  unfold threeAPCount
  refine le_trans (card_le_card ?_) (card_image_le (f := fun p : G × G × G => (p.1, p.2.2)))
  intro p hp
  unfold pairsInto at hp
  simp only [mem_filter, mem_product, mem_image] at hp
  obtain ⟨⟨hx, hz⟩, y, hy, hyxz⟩ := hp
  rw [mem_image]
  refine ⟨(p.1, y, p.2), ?_, rfl⟩
  simp only [mem_filter, mem_product]
  refine ⟨⟨hP hx, hQ hy, hP hz⟩, ?_⟩
  rw [← hyxz, two_nsmul]

/-- **Node T1b, eq. (26)** (lines 888-898). `P, Q ⊆ A⁺`, `C_mid = 2·Q`, hosts `B_end = T`, `B_mid`.
If the test `β_T E(μ_P*μ_P)μ_{C_mid} ≥ 1/2` succeeds, `A⁺` has at least
`α_P² γ |B_end| |B_mid|/2` ordered solutions of `x + z = 2y`, where `α_P = |P|/|B_end|`,
`γ = |C_mid|/|B_mid|` (`= |Q|/|B_mid|` by `card_image_two_nsmul`); if moreover
`α_P, γ ≥ (1-4σ)α` this is at least `α³ |B_end| |B_mid|/4`. -/
theorem count_26 [DecidableEq G] {Ap P Q T Bm : Finset G} (hP : P ⊆ Ap) (hQ : Q ⊆ Ap)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) (hT : T.Nonempty) (hBm : Bm.Nonempty)
    (htest : 1 / 2 ≤ beta T * 𝔼 x, conv (mu P) (mu P) x * mu (Q.image (2 • ·)) x) :
    ((P.card : ℝ) / T.card) ^ 2 * (((Q.image (2 • ·)).card : ℝ) / Bm.card) * T.card * Bm.card / 2 ≤
      threeAPCount Ap := by
  rw [beta_expect_conv_mu_mul_mu] at htest
  have hC : (Q.image (2 • ·)).Nonempty := hQne.image _
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
  have hCc : (0 : ℝ) < (Q.image (2 • ·)).card := by exact_mod_cast hC.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hBc : (0 : ℝ) < Bm.card := by exact_mod_cast hBm.card_pos
  have hcount : ((pairsInto P (Q.image (2 • ·))).card : ℝ) ≤ threeAPCount Ap := by
    exact_mod_cast card_pairsInto_le hP hQ
  refine le_trans ?_ hcount
  rw [le_div_iff₀ (by positivity)] at htest
  have e : ((P.card : ℝ) / T.card) ^ 2 * (((Q.image (2 • ·)).card : ℝ) / Bm.card) * T.card * Bm.card / 2
      = (P.card : ℝ) ^ 2 * (Q.image (2 • ·)).card / (2 * T.card) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

/-- `|2·Q| = |Q|` in a group of odd order (`γ = |C_mid|/|B_dbl| = |Q|/|B_mid|`). -/
theorem card_image_two_nsmul [DecidableEq G] (hG : Odd (Fintype.card G)) (Q : Finset G) :
    (Q.image (2 • · : G → G)).card = Q.card :=
  card_image_of_injective _ (doubleHom_injective hG)

/-- The second inequality of (26): `α_P²γ/2 ≥ α³/4` when `α_P, γ ≥ (1-4σ)α ≥ 0`. -/
theorem count_26_lower {α αP γ : ℝ} (hα : 0 ≤ α) (hP : (1 - 4 * sig) * α ≤ αP)
    (hγ : (1 - 4 * sig) * α ≤ γ) : α ^ 3 / 4 ≤ αP ^ 2 * γ / 2 := by
  have hs : 0 ≤ 1 - 4 * sig := by have := sig_le; linarith
  have h0 : 0 ≤ (1 - 4 * sig) * α := mul_nonneg hs hα
  have h1 : ((1 - 4 * sig) * α) ^ 2 ≤ αP ^ 2 := pow_le_pow_left₀ h0 hP 2
  have h2 : ((1 - 4 * sig) * α) ^ 2 * ((1 - 4 * sig) * α) ≤ αP ^ 2 * γ :=
    mul_le_mul h1 hγ h0 (by positivity)
  have h3 : (1 : ℝ) / 2 ≤ (1 - 4 * sig) ^ 3 := by
    have hx : (9 : ℝ) / 10 ≤ 1 - 4 * sig := by have := sig_le; linarith
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢; linarith
  have h4 : α ^ 3 / 2 ≤ ((1 - 4 * sig) * α) ^ 2 * ((1 - 4 * sig) * α) := by
    have : ((1 - 4 * sig) * α) ^ 2 * ((1 - 4 * sig) * α) = (1 - 4 * sig) ^ 3 * α ^ 3 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h3 (pow_nonneg hα 3)
    linarith
  linarith

end LeanProofs.E142.RepeatedSmoothing
