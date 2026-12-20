import LeanProofs.Standalone.NonuniformCrootSisask.FiberEntropy
import LeanProofs.Standalone.NonuniformCrootSisask.SanityMain

/-!
# Lemma 4.1 of nonuniform-croot-sisask: Shannon-entropy fiber extraction

Route of the paper (source lines 503-537), with entropies in nats: the grouping identity on `𝒢 ⊔ 𝒢ᶜ` gives
`H(μ_𝒢) ≥ k log N - 2k D(Q) log 2 - 2 log 2`; splitting `μ_𝒢` along `u = X - X₁` (with `X = (z + u_i)_i`) gives
`H(μ_𝒢) ≤ log #{u : u₁ = 0} + max_u log |T_u| = (k-1) log N + max_u log |T_u|`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset Real

/-- `-β log β - (1-β) log(1-β) ≤ log 2`. -/
lemma binEntropy_le (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : negMulLog β + negMulLog (1 - β) ≤ Real.log 2 := by
  have := sum_negMulLog_le (S := (univ : Finset (Fin 2))) (a := ![β, 1 - β])
    (fun i _ => by fin_cases i <;> simp [h0, h1])
  simpa [Fin.sum_univ_two] using this

theorem lemma_4_1 : Lemma_4_1 := by
  intro G _ _ Q hQ k hk E hE
  classical
  have hN1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hNpos : (0 : ℝ) < Fintype.card G := by linarith
  set N : ℝ := (Fintype.card G : ℝ)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set f : (Fin k → G) → ℝ := prodW Q
  have hf0 : ∀ X, 0 ≤ f X := fun X => prod_nonneg fun j _ => hQ.1 _
  set β := ∑ X ∈ E, f X with hβdef
  have hβE : β = prodMass Q E := rfl
  have htot : ∑ X, f X = 1 := prodMass_univ hQ k
  have hβ1 : β ≤ 1 := htot ▸ sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun X _ _ => hf0 X)
  have hβ2 : 1 / 2 ≤ β := hE
  have hβ0 : 0 < β := by linarith
  set H := ∑ x, negMulLog (Q x)
  have hHk := sum_negMulLog_prodW hQ k
  have hD := deficiency_mul_log_two hQ
  set D := deficiency Q
  -- `|G^k| = N^k`
  have hcardk : ((univ : Finset (Fin k → G)).card : ℝ) = N ^ k := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  -- the complement `𝒢ᶜ`
  have hEc : ∑ X ∈ univ.filter (fun X => X ∉ E), negMulLog (f X) ≤ (1 - β) * (k * Real.log N) +
      negMulLog (1 - β) := by
    have hα : ∑ X ∈ univ.filter (fun X => X ∉ E), f X = 1 - β := by
      rw [← htot, ← Finset.sum_filter_add_sum_filter_not univ (fun X => X ∈ E), Finset.filter_mem_eq_inter,
        Finset.univ_inter]; ring
    have h := sum_negMulLog_le (univ.filter (fun X => X ∉ E)) f (fun X _ => hf0 X)
    rw [hα] at h
    refine h.trans (add_le_add ?_ le_rfl)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rcases Nat.eq_zero_or_pos (univ.filter (fun X : Fin k → G => X ∉ E)).card with h0 | hpos
    · rw [h0]; simp; positivity
    · calc Real.log ((univ.filter (fun X : Fin k → G => X ∉ E)).card : ℝ)
          ≤ Real.log (N ^ k) := Real.log_le_log (by exact_mod_cast hpos)
            (by rw [← hcardk]; exact_mod_cast card_le_card (filter_subset _ _))
        _ = k * Real.log N := by rw [Real.log_pow]
  -- entropy of `μ = f 1_𝒢 / β`
  set HE := ∑ X ∈ E, negMulLog (f X / β)
  have hHE : β * HE = ∑ X ∈ E, negMulLog (f X) + β * Real.log β := by
    have h1 : (∑ X ∈ E, f X * Real.log β) = β * Real.log β := by rw [← Finset.sum_mul]
    simp only [HE, mul_sum]
    rw [← h1, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    unfold negMulLog
    by_cases hX : f X = 0
    · simp [hX]
    · rw [Real.log_div hX hβ0.ne']; field_simp; ring
  have hsplit : ∑ X, negMulLog (f X) = ∑ X ∈ E, negMulLog (f X) +
      ∑ X ∈ univ.filter (fun X => X ∉ E), negMulLog (f X) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun X => X ∈ E), Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hbin := binEntropy_le β hβ0.le hβ1
  have hlower : k * Real.log N - 2 * k * D * Real.log 2 - 2 * Real.log 2 ≤ HE := by
    have h1 : β * HE ≥ k * H - ((1 - β) * (k * Real.log N) + negMulLog (1 - β)) + β * Real.log β := by
      rw [hHE]; linarith
    have hH : H = Real.log N - D * Real.log 2 := by linarith
    rw [hH] at h1
    have hnb : β * Real.log β = -negMulLog β := by unfold negMulLog; ring
    rw [hnb] at h1
    -- `β HE ≥ β k log N - k D log 2 - (negMulLog β + negMulLog (1-β))`
    have h2 : β * HE ≥ β * (k * Real.log N) - k * D * Real.log 2 - Real.log 2 := by nlinarith
    have hD0 : 0 ≤ D * Real.log 2 := by
      rw [hD]
      have := sum_negMulLog_le (univ : Finset G) Q (fun x _ => hQ.1 x)
      rw [hQ.2, card_univ, one_mul, Real.negMulLog_one, add_zero] at this
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 : β * (k * Real.log N - 2 * k * D * Real.log 2 - 2 * Real.log 2) ≤ β * HE := by
      have : β * (2 * k * D * Real.log 2 + 2 * Real.log 2) ≥ k * D * Real.log 2 + Real.log 2 := by
        nlinarith [mul_nonneg hk0 hD0]
      nlinarith
    exact le_of_mul_le_mul_left h3 hβ0
  -- the decomposition along `u = X - X₁`
  set U := univ.filter (fun u : Fin k → G => u ⟨0, hk⟩ = 0)
  set T : (Fin k → G) → Finset G := fun u => fiber E u
  have hcardU : (U.card : ℝ) * N = N ^ k := by
    rw [← hcardk]
    have : (univ : Finset (Fin k → G)).card = (U ×ˢ (univ : Finset G)).card := by
      refine Finset.card_nbij' (fun X => ((fun i => X i - X ⟨0, hk⟩), X ⟨0, hk⟩))
        (fun p => fun i => p.2 + p.1 i) ?_ ?_ ?_ ?_
      · intro X _; simp [U]
      · intro p _; simp
      · intro X _; ext i; simp
      · intro p hp
        simp only [U, coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
          Set.mem_univ, and_true] at hp
        ext i <;> simp [hp]
    rw [this, card_product, card_univ]; push_cast; rfl
  have hUlog : Real.log U.card = (k - 1) * Real.log N := by
    have hU : (U.card : ℝ) = N ^ (k - 1) := by
      have : N ^ k = N ^ (k - 1) * N := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [this] at hcardU
      exact mul_right_cancel₀ hNpos.ne' hcardU
    rw [hU, Real.log_pow, Nat.cast_sub (by omega)]; push_cast; ring
  set μ : (Fin k → G) → ℝ := fun X => f X / β
  have hμ0 : ∀ X, 0 ≤ μ X := fun X => div_nonneg (hf0 X) hβ0.le
  have hfib : ∀ φ : (Fin k → G) → ℝ, ∑ X ∈ E, φ X = ∑ u ∈ U, ∑ z ∈ T u, φ (fun i => z + u i) := by
    intro φ
    rw [← sum_fiberwise_of_maps_to (s := E) (t := U) (g := fun X => fun i => X i - X ⟨0, hk⟩)
      (fun X _ => by simp [U])]
    refine sum_congr rfl fun u hu => ?_
    have hu0 : u ⟨0, hk⟩ = 0 := (mem_filter.1 hu).2
    refine Finset.sum_nbij' (fun X => X ⟨0, hk⟩) (fun z => fun i => z + u i) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      simp only [mem_filter] at hX
      simp only [T, fiber, mem_filter, mem_univ, true_and]
      rw [← hX.2]; simpa using hX.1
    · intro z hz
      simp only [T, fiber, mem_filter, mem_univ, true_and] at hz
      simp only [mem_filter]
      exact ⟨hz, by ext i; simp [hu0]⟩
    · intro X hX
      simp only [mem_filter] at hX
      rw [← hX.2]; ext i; simp
    · intro z _; simp [hu0]
    · intro X hX
      simp only [mem_filter] at hX
      congr 1; rw [← hX.2]; ext i; simp
  set ν : (Fin k → G) → ℝ := fun u => ∑ z ∈ T u, μ (fun i => z + u i)
  have hν1 : ∑ u ∈ U, ν u = 1 := by
    rw [← hfib μ]
    simp only [μ, ← sum_div]
    exact div_self hβ0.ne'
  have hν0 : ∀ u, 0 ≤ ν u := fun u => sum_nonneg fun z _ => hμ0 _
  -- the largest fiber
  obtain ⟨u₀, hu₀U, hu₀max⟩ := exists_max_image U (fun u => (T u).card) ⟨0, by simp [U]⟩
  have hT0 : (T u₀).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hall : ∀ u ∈ U, ν u = 0 := by
      intro u hu
      have := hu₀max u hu
      rw [hcon, card_empty, Nat.le_zero, card_eq_zero] at this
      simp [ν, this]
    rw [sum_eq_zero hall] at hν1
    exact zero_ne_one hν1
  have hT1 : (1 : ℝ) ≤ (T u₀).card := by exact_mod_cast hT0.card_pos
  have hlogT : ∀ u ∈ U, Real.log (T u).card ≤ Real.log (T u₀).card := by
    intro u hu
    rcases Nat.eq_zero_or_pos (T u).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hT1
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hu₀max u hu)
  have hupper : HE ≤ (k - 1) * Real.log N + Real.log (T u₀).card := by
    have e : HE = ∑ u ∈ U, ∑ z ∈ T u, negMulLog (μ (fun i => z + u i)) := hfib (fun X => negMulLog (μ X))
    have h1 : ∀ u ∈ U, ∑ z ∈ T u, negMulLog (μ (fun i => z + u i)) ≤
        ν u * Real.log (T u₀).card + negMulLog (ν u) := by
      intro u hu
      refine (sum_negMulLog_le (T u) (fun z => μ (fun i => z + u i)) (fun z _ => hμ0 _)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (hlogT u hu) (hν0 u)) le_rfl
    have h2 : ∑ u ∈ U, negMulLog (ν u) ≤ Real.log U.card := by
      have := sum_negMulLog_le U ν (fun u _ => hν0 u)
      rwa [hν1, one_mul, Real.negMulLog_one, add_zero] at this
    calc HE ≤ ∑ u ∈ U, (ν u * Real.log (T u₀).card + negMulLog (ν u)) := e ▸ sum_le_sum h1
      _ = Real.log (T u₀).card + ∑ u ∈ U, negMulLog (ν u) := by
          rw [sum_add_distrib, ← sum_mul, hν1, one_mul]
      _ ≤ (k - 1) * Real.log N + Real.log (T u₀).card := by rw [← hUlog]; linarith
  refine ⟨u₀, (mem_filter.1 hu₀U).2, hT0, ?_⟩
  -- conclude
  have hkey : Real.log N - Real.log (T u₀).card ≤ (2 * k * D + 2) * Real.log 2 := by
    have := hlower.trans hupper
    nlinarith
  rw [Real.logb, div_le_iff₀ hl2, Real.log_div hNpos.ne' (by linarith)]
  linarith


theorem lemma_4_1_check : Lemma_4_1 := lemma_4_1

end LeanProofs.Standalone.NonuniformCrootSisask
