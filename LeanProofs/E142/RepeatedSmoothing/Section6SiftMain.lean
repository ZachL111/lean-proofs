import LeanProofs.E142.RepeatedSmoothing.Section6Sift

/-!
# repeated-smoothing, Section 6, node T1f: the sift to (17), main statement (lines 937-954)

See `Section6Sift.lean` for the counting identities. Here: the monotonicity of moment norms that turns the
`6p`-moment bound of T1e into the `ℓ`-moment bound (`ℓ = max(6p, 1024) ≥ 6p`), and the selection of one
outcome of the `ℓ` random translates.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Moment norms under a probability weight increase with the order (line 938, `s_mom ≥ ‖D‖_{L^{6p}(ρ)}`):
`a^n ≤ E w f^n` and `n ≤ k` give `a^k ≤ E w f^k`. -/
theorem moment_pow_mono {w f : G → ℝ} (hw : ∀ x, 0 ≤ w x) (hw1 : 𝔼 x, w x = 1) (hf : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 0 ≤ a) {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (h : a ^ n ≤ 𝔼 x, w x * f x ^ n) :
    a ^ k ≤ 𝔼 x, w x * f x ^ k := by
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hm := moment_norm_mono w f hw hw1 (p := (n : ℝ)) (r := (k : ℝ)) (by exact_mod_cast hn)
    (by exact_mod_cast hnk)
  have e : ∀ j : ℕ, 𝔼 x, w x * |f x| ^ (j : ℝ) = 𝔼 x, w x * f x ^ j := fun j =>
    Finset.expect_congr rfl fun x _ => by rw [abs_of_nonneg (hf x), Real.rpow_natCast]
  rw [e, e, one_div, one_div] at hm
  have hEn : 0 ≤ 𝔼 x, w x * f x ^ n := le_trans (pow_nonneg ha n) h
  have hEk : 0 ≤ 𝔼 x, w x * f x ^ k :=
    Finset.expect_nonneg fun x _ => mul_nonneg (hw x) (pow_nonneg (hf x) k)
  have h1 : a ≤ (𝔼 x, w x * f x ^ n) ^ ((n : ℝ)⁻¹) := by
    calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)
  have h2 := h1.trans hm
  calc a ^ k ≤ ((𝔼 x, w x * f x ^ k) ^ ((k : ℝ)⁻¹)) ^ k := pow_le_pow_left₀ ha h2 k
    _ = _ := Real.rpow_inv_natCast_pow hEk hk.ne'

variable [DecidableEq G]

/-- The selection of one outcome (lines 943-945: "Choose an outcome for which both quantities are at most
four times these bounds"), by Markov's inequality and the union bound under the weight `|X_ζ|²`. -/
theorem sift_select {ι : Type*} [Fintype ι] (X : ι → Finset G) (c : G → G → ℝ) (hc0 : ∀ x y, 0 ≤ c x y)
    {t : ℝ} (ht : 0 < t) (hS1 : 0 < ∑ i, ((X i).card : ℝ)) (hS2 : 0 < ∑ i, ((X i).card : ℝ) ^ 2)
    (hS3 : ∑ i, ∑ x ∈ X i, ∑ y ∈ X i, c x y ≤ t * ∑ i, ((X i).card : ℝ) ^ 2) :
    ∃ i, 0 < ((X i).card : ℝ) ∧
      ∑ i, ((X i).card : ℝ) ^ 2 ≤ 4 * (∑ i, ((X i).card : ℝ)) * (X i).card ∧
      ∑ x ∈ X i, ∑ y ∈ X i, c x y ≤ 4 * t * ((X i).card : ℝ) ^ 2 := by
  obtain ⟨S1, hS1d⟩ : ∃ S1, ∑ i, ((X i).card : ℝ) = S1 := ⟨_, rfl⟩
  obtain ⟨S2, hS2d⟩ : ∃ S2, ∑ i, ((X i).card : ℝ) ^ 2 = S2 := ⟨_, rfl⟩
  obtain ⟨bad, hbd⟩ : ∃ bad : ι → ℝ, ∀ i, ∑ x ∈ X i, ∑ y ∈ X i, c x y = bad i := ⟨_, fun _ => rfl⟩
  rw [hS1d] at hS1 ⊢
  rw [hS2d] at hS2 hS3 ⊢
  simp only [hbd] at hS3 ⊢
  have hbad0 : ∀ i, 0 ≤ bad i := fun i => by
    rw [← hbd]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hc0 x y
  have hbadE : ∀ i, X i = ∅ → bad i = 0 := fun i h => by rw [← hbd, h, Finset.sum_empty]
  obtain ⟨i, hw, hA, hB, -⟩ := select_three (ι := ι)
    (fun i => ((X i).card : ℝ) ^ 2 / S2) (fun i => S2 / (S1 * (X i).card))
    (fun i => bad i / (t * ((X i).card : ℝ) ^ 2)) (fun _ => 0)
    (fun i => div_nonneg (sq_nonneg _) hS2.le)
    (by rw [← Finset.sum_div, hS2d, div_self hS2.ne'])
    (fun i => div_nonneg hS2.le (mul_nonneg hS1.le (Nat.cast_nonneg _)))
    (fun i => div_nonneg (hbad0 i) (mul_nonneg ht.le (sq_nonneg _)))
    (fun _ => le_rfl)
    (by
      have : ∀ i, ((X i).card : ℝ) ^ 2 / S2 * (S2 / (S1 * (X i).card)) = (X i).card / S1 := by
        intro i
        rcases Nat.eq_zero_or_pos (X i).card with h0 | h0
        · rw [h0]; simp
        · have : (0 : ℝ) < (X i).card := by exact_mod_cast h0
          field_simp
      simp_rw [this]
      rw [← Finset.sum_div, hS1d, div_self hS1.ne'])
    (by
      have : ∀ i, ((X i).card : ℝ) ^ 2 / S2 * (bad i / (t * ((X i).card : ℝ) ^ 2)) =
          bad i / (t * S2) := by
        intro i
        rcases Nat.eq_zero_or_pos (X i).card with h0 | h0
        · rw [h0, hbadE i (card_eq_zero.1 h0)]; simp
        · have : (0 : ℝ) < (X i).card := by exact_mod_cast h0
          field_simp
      simp_rw [this]
      rw [← Finset.sum_div, div_le_one (mul_pos ht hS2)]
      exact hS3)
    (by simp)
  have hXc : (0 : ℝ) < (X i).card := by
    rcases Nat.eq_zero_or_pos (X i).card with h0 | h0
    · rw [h0] at hw; simp at hw
    · exact_mod_cast h0
  refine ⟨i, hXc, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos hS1 hXc)] at hA; linarith
  · rw [div_le_iff₀ (mul_pos ht (pow_pos hXc 2))] at hB; linarith

/-- The arithmetic at the end of T1f (line 947): if at most a fraction `4θ^ℓ ≤ 4θ^{1024}` of the pairs is bad
and the good pairs have `D ≥ θ a`, then the average of `D` exceeds `1 + 2^{-7}`. -/
theorem sift_energy_arith {n2 bad sm θ a θl : ℝ} (hn2 : 0 < n2) (ha : 0 < a) (hθ : θ = 1 - (2 : ℝ)⁻¹ ^ 7)
    (hθl : θl ≤ θ ^ 1024) (hbad : bad ≤ 4 * θl * n2) (hsum : θ * a * (n2 - bad) ≤ sm)
    (hen : 1 + (2 : ℝ)⁻¹ ^ 7 < θ ^ 2 * a) : (1 + (2 : ℝ)⁻¹ ^ 7) * n2 < sm := by
  have hsmall : 4 * θ ^ 1024 < (2 : ℝ)⁻¹ ^ 7 := by rw [hθ]; exact bad_pairs_small
  have hθ0 : 0 < θ := by rw [hθ]; norm_num
  have h6 : bad < (2 : ℝ)⁻¹ ^ 7 * n2 := by
    have : 4 * θl * n2 ≤ 4 * θ ^ 1024 * n2 := by
      have := mul_le_mul_of_nonneg_right hθl hn2.le; linarith
    have h' : 4 * θ ^ 1024 * n2 < (2 : ℝ)⁻¹ ^ 7 * n2 := mul_lt_mul_of_pos_right hsmall hn2
    linarith
  have h7 : θ * n2 < n2 - bad := by rw [hθ]; linarith
  have h8 : θ * a * (θ * n2) < θ * a * (n2 - bad) := mul_lt_mul_of_pos_left h7 (mul_pos hθ0 ha)
  have h9 : (1 + (2 : ℝ)⁻¹ ^ 7) * n2 < θ ^ 2 * a * n2 := mul_lt_mul_of_pos_right hen hn2
  have e : θ ^ 2 * a * n2 = θ * a * (θ * n2) := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **Node T1f** (lines 937-954). `V, P` nonempty, `β > 0`, `D = β(μ_P∘μ_P)`, `ρ = μ_V∘μ_V`, `ℓ ≥ 1024`,
and `E ρ D^ℓ ≥ (1+2^{-5})^ℓ`. Then some nonempty `X ⊆ V` (an intersection of `V` with `ℓ` translates of `P`)
has `|V| ≤ 4 α_P^{-ℓ} |X|`, where `α_P = β_P/β` (i.e. `log(|V|/|X|) ≤ log 4 + ℓ log(1/α_P)`), and
`β‖μ_P*μ_X‖₂² > 1 + 2^{-7}`. -/
theorem sift_17 {V P : Finset G} (hV : V.Nonempty) (hP : P.Nonempty) {β : ℝ} (hβ : 0 < β) {ℓ : ℕ}
    (hℓ : 1024 ≤ ℓ)
    (hS : (1 + (2 : ℝ)⁻¹ ^ 5) ^ ℓ ≤ 𝔼 z, corr (mu V) (mu V) z * (β * corr (mu P) (mu P) z) ^ ℓ) :
    ∃ X ⊆ V, X.Nonempty ∧ (V.card : ℝ) ≤ 4 * (beta P / β)⁻¹ ^ ℓ * X.card ∧
      1 + (2 : ℝ)⁻¹ ^ 7 < β * l2sq (conv (mu P) (mu X)) := by
  have hD0 : ∀ z, 0 ≤ β * corr (mu P) (mu P) z :=
    fun z => mul_nonneg hβ.le (corr_nonneg (mu_nonneg _) (mu_nonneg _) z)
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  have hbP : 0 < beta P := beta_pos hP
  have hVc : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hN : ∀ z, pairCount P z = (Fintype.card G : ℝ) * beta P ^ 2 / β * (β * corr (mu P) (mu P) z) :=
    fun z => pairCount_eq P hβ z
  have hVV : ∑ x ∈ V, ∑ y ∈ V, (β * corr (mu P) (mu P) (y - x)) ^ ℓ =
      (V.card : ℝ) ^ 2 * 𝔼 z, corr (mu V) (mu V) z * (β * corr (mu P) (mu P) z) ^ ℓ := by
    have := expect_corr_mu_mul V V (fun z => (β * corr (mu P) (mu P) z) ^ ℓ)
    rw [this]; field_simp
  generalize hDd : (fun z => β * corr (mu P) (mu P) z) = D at *
  have hDz : ∀ z, β * corr (mu P) (mu P) z = D z := fun z => by rw [← hDd]
  simp only [hDz] at hD0 hN hVV hS ⊢
  generalize hSd : 𝔼 z, corr (mu V) (mu V) z * D z ^ ℓ = S at *
  generalize hKd : (Fintype.card G : ℝ) * beta P ^ 2 / β = K at hN
  have hK0 : 0 < K := by rw [← hKd]; positivity
  have hKP : K = beta P / β * P.card := by rw [← hKd]; unfold beta; field_simp
  set a : ℝ := 1 + (2 : ℝ)⁻¹ ^ 5 with ha
  set θ : ℝ := 1 - (2 : ℝ)⁻¹ ^ 7 with hθ
  have ha1 : 1 ≤ a := by rw [ha]; norm_num
  have hθ0 : 0 < θ := by rw [hθ]; norm_num
  have hθ1 : θ ≤ 1 := by rw [hθ]; norm_num
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ ha1) hS
  have hθl : 0 < θ ^ ℓ := pow_pos hθ0 ℓ
  -- the three sums over the outcomes
  let c : G → G → ℝ := fun x y => if D (y - x) ^ ℓ < θ ^ ℓ * S then 1 else 0
  have hc0 : ∀ x y, 0 ≤ c x y := fun x y => by simp only [c]; split_ifs <;> norm_num
  have hcard2 : ∀ ζ : Fin ℓ → G, ((siftSet V P ζ).card : ℝ) ^ 2 =
      ∑ x ∈ siftSet V P ζ, ∑ y ∈ siftSet V P ζ, (1 : ℝ) := by
    intro ζ; simp [sq]
  have eS1 := sum_card_siftSet V P ℓ
  have eS2 : ∑ ζ : Fin ℓ → G, ((siftSet V P ζ).card : ℝ) ^ 2 = K ^ ℓ * ((V.card : ℝ) ^ 2 * S) := by
    simp_rw [hcard2]
    rw [sum_pairs_siftSet V P ℓ (fun _ _ => 1), ← hVV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hN, one_mul, mul_pow]
  have hS3 : ∑ ζ : Fin ℓ → G, ∑ x ∈ siftSet V P ζ, ∑ y ∈ siftSet V P ζ, c x y ≤
      θ ^ ℓ * ∑ ζ : Fin ℓ → G, ((siftSet V P ζ).card : ℝ) ^ 2 := by
    rw [sum_pairs_siftSet V P ℓ c, eS2]
    have : ∀ x y, c x y * pairCount P (y - x) ^ ℓ ≤ K ^ ℓ * (θ ^ ℓ * S) := by
      intro x y
      rw [hN, mul_pow]
      simp only [c]
      split_ifs with h
      · rw [one_mul]; exact mul_le_mul_of_nonneg_left h.le (pow_nonneg hK0.le ℓ)
      · rw [zero_mul]; exact mul_nonneg (pow_nonneg hK0.le ℓ) (mul_nonneg hθl.le (by linarith))
    calc ∑ x ∈ V, ∑ y ∈ V, c x y * pairCount P (y - x) ^ ℓ
        ≤ ∑ x ∈ V, ∑ y ∈ V, K ^ ℓ * (θ ^ ℓ * S) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => this x y
      _ = θ ^ ℓ * (K ^ ℓ * ((V.card : ℝ) ^ 2 * S)) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hS1pos : 0 < ∑ ζ : Fin ℓ → G, ((siftSet V P ζ).card : ℝ) := by
    rw [eS1]; positivity
  have hS2pos : 0 < ∑ ζ : Fin ℓ → G, ((siftSet V P ζ).card : ℝ) ^ 2 := by
    rw [eS2]; exact mul_pos (pow_pos hK0 ℓ) (mul_pos (pow_pos hVc 2) (by linarith))
  obtain ⟨ζ, hXc, hA, hB⟩ := sift_select (fun ζ : Fin ℓ → G => siftSet V P ζ) c hc0 hθl hS1pos hS2pos hS3
  have hXne : (siftSet V P ζ).Nonempty := card_pos.1 (by exact_mod_cast hXc)
  refine ⟨siftSet V P ζ, filter_subset _ _, hXne, ?_, ?_⟩
  · -- `|V| ≤ 4 α_P^{-ℓ} |X|`
    rw [eS2, eS1, hKP, mul_pow] at hA
    have hαP : 0 < beta P / β := div_pos hbP hβ
    have hα : 0 < (beta P / β) ^ ℓ := pow_pos hαP ℓ
    have hPl : 0 < (P.card : ℝ) ^ ℓ := pow_pos hPc ℓ
    have h2 : (P.card : ℝ) ^ ℓ * (V.card * ((V.card : ℝ) * (beta P / β) ^ ℓ * S)) ≤
        (P.card : ℝ) ^ ℓ * (V.card * (4 * (siftSet V P ζ).card)) := by
      have e1 : (beta P / β) ^ ℓ * (P.card : ℝ) ^ ℓ * ((V.card : ℝ) ^ 2 * S) =
          (P.card : ℝ) ^ ℓ * (V.card * ((V.card : ℝ) * (beta P / β) ^ ℓ * S)) := by ring
      have e2 : 4 * (V.card * (P.card : ℝ) ^ ℓ) * (siftSet V P ζ).card =
          (P.card : ℝ) ^ ℓ * (V.card * (4 * (siftSet V P ζ).card)) := by ring
      rw [← e1, ← e2]; exact hA
    have h1 := le_of_mul_le_mul_left (le_of_mul_le_mul_left h2 hPl) hVc
    have h3 : (V.card : ℝ) * (beta P / β) ^ ℓ ≤ 4 * (siftSet V P ζ).card := by
      have : (V.card : ℝ) * (beta P / β) ^ ℓ * 1 ≤ (V.card : ℝ) * (beta P / β) ^ ℓ * S :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
      linarith
    rw [inv_pow, mul_comm 4, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hα]
    linarith
  · -- the energy of `μ_P * μ_X`
    rw [beta_l2sq_conv_mu]
    simp only [hDz]
    have hpt : ∀ x y, θ * a * (1 - c x y) ≤ D (y - x) := by
      intro x y
      simp only [c]
      split_ifs with h
      · rw [sub_self, mul_zero]; exact hD0 _
      · push Not at h
        rw [sub_zero, mul_one]
        have h4 : (θ * a) ^ ℓ ≤ D (y - x) ^ ℓ := by
          rw [mul_pow]
          exact le_trans (mul_le_mul_of_nonneg_left hS hθl.le) h
        exact (pow_le_pow_iff_left₀ (by positivity) (hD0 _) (by omega)).1 h4
    have hsum : θ * a * (((siftSet V P ζ).card : ℝ) ^ 2 -
          ∑ x ∈ siftSet V P ζ, ∑ y ∈ siftSet V P ζ, c x y) ≤
        ∑ x ∈ siftSet V P ζ, ∑ y ∈ siftSet V P ζ, D (y - x) := by
      rw [hcard2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => hpt x y
    rw [lt_div_iff₀ (pow_pos hXc 2)]
    exact sift_energy_arith (pow_pos hXc 2) (by linarith) hθ
      (pow_le_pow_of_le_one hθ0.le hθ1 hℓ) hB hsum energy_start

end LeanProofs.E142.RepeatedSmoothing
