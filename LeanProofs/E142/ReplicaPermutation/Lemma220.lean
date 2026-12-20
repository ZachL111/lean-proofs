import LeanProofs.E142.ReplicaPermutation.Lemma219c
import LeanProofs.E142.ReplicaPermutation.FourierC

/-!
# replica-permutation, Lemma 2.20 (local Bessel and observation-entropy inequality)

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.1564-1586. The proof is the paper's:
`F = φ_H F_0`, `F̂(x) = ∑_{u ∈ S_H} φ̂_H(u) F̂_0(x - u)` (inversion for `φ_H`), Cauchy-Schwarz and Parseval give
`|F̂(x)|² ≤ ‖φ_H‖₂² ∑_{y ∈ t - (Ω_H + S_H)} |F̂_0(y)|² =: A(t)` for every `t ∈ x + Ω_H`, `∑_t A(t) =
‖φ_H‖₂² |Ω_H + S_H| ∫|F_0|²`, and the log-sum inequality for the law of `T = X + N`.

`arp11_bessel_core` is the argument for an abstract majorant and abstract sets; `lemma_2_20` plugs in Lemma
2.19(c). The constant is `(1 + M^{-10})² ≤ 1 + 3M^{-10}`. Threshold `M₀ = 5`.
-/

open Finset
open scoped BigOperators ComplexConjugate Pointwise

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis LeanProofs.Entropy

section

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G]

open Classical in
/-- An admissible scaling gives a set `W ⊇ Ω_H + S_H` of size at most `(1 + M^{-10}) |Ω_H|`. -/
lemma AngularHost.IsAdmissibleScaling.exists_cover {M c : ℝ} {H : AngularHost G}
    (h : H.IsAdmissibleScaling M c) :
    ∃ W : Finset (AddChar G ℂ), (∀ ω ∈ H.omegaSet M c, ∀ u ∈ H.sBox M, ω + u ∈ W) ∧
      (W.card : ℝ) ≤ (1 + M ^ (-10 : ℝ)) * ((H.omegaSet M c).card : ℝ) :=
  ⟨H.omegaSet M c + H.sBox M, fun _ hω _ hu => Finset.add_mem_add hω hu, h.2.2⟩

/-- The core of Lemma 2.20: `φ ≥ 1` on `Hp`, `supp φ̂ ⊂ S`, `Ω + S ⊂ W`, `F` supported on `Hp`. -/
theorem arp11_bessel_core {φ : G → ℝ} {Hp : Finset G} (hφ1 : ∀ x ∈ Hp, 1 ≤ φ x)
    {S Ωs W : Finset (AddChar G ℂ)} (hS : ∀ γ, ft φ γ ≠ 0 → γ ∈ S) (hΩ : Ωs.Nonempty)
    (hW : ∀ ω ∈ Ωs, ∀ u ∈ S, ω + u ∈ W) (F : G → ℂ) (hF : ∀ x, F x ≠ 0 → x ∈ Hp)
    (P : AddChar G ℂ → ℝ) (hP : IsLaw P) (hFP : ∀ γ, P γ ≠ 0 → ftC F γ ≠ 0) {B : ℝ}
    (hB : l2sq φ * (W.card : ℝ) * (𝔼 x, ‖F x‖ ^ 2) / Ωs.card ≤ B) :
    2 * ∑ γ, P γ * Real.log ‖ftC F γ‖ + noiseScore (uniformOn Ωs) P ≤ Real.log B := by
  classical
  -- the quotient `F₀ = F / φ` on `Hp`
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : G → ℂ, F₀ = fun x => if x ∈ Hp then F x / (φ x : ℂ) else 0 := ⟨_, rfl⟩
  have hF₀in : ∀ x, x ∈ Hp → F₀ x = F x / (φ x : ℂ) := fun x hx => by rw [hF₀]; exact if_pos hx
  have hF₀out : ∀ x, x ∉ Hp → F₀ x = 0 := fun x hx => by rw [hF₀]; exact if_neg hx
  have hFfac : ∀ x, F x = (φ x : ℂ) * F₀ x := by
    intro x
    by_cases hx : x ∈ Hp
    · have hφx : (φ x : ℂ) ≠ 0 := by
        have h1 := hφ1 x hx
        exact Complex.ofReal_ne_zero.2 (by linarith : φ x ≠ 0)
      rw [hF₀in x hx, mul_comm, div_mul_cancel₀ _ hφx]
    · have h0 : F x = 0 := by
        by_contra h
        exact hx (hF x h)
      rw [hF₀out x hx, h0, mul_zero]
  have hF₀le : ∀ x, ‖F₀ x‖ ^ 2 ≤ ‖F x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ Hp
    · have h1 := hφ1 x hx
      have h2 : ‖F₀ x‖ ≤ ‖F x‖ := by
        rw [hF₀in x hx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact div_le_self (norm_nonneg _) h1
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    · calc ‖F₀ x‖ ^ 2 = 0 := by rw [hF₀out x hx, norm_zero]; norm_num
        _ ≤ ‖F x‖ ^ 2 := by positivity
  -- Step A: `F̂(x) = ∑_{u ∈ S} φ̂(u) F̂₀(x - u)`
  have hA : ∀ x : AddChar G ℂ, ftC F x = ∑ u ∈ S, ft φ u * ftC F₀ (x - u) := by
    intro x
    have h1 : ftC F x = ∑ u : AddChar G ℂ, ft φ u * ftC F₀ (x - u) := by
      unfold ftC
      calc 𝔼 s, F s * conj (x s) = 𝔼 s, ∑ u : AddChar G ℂ, ft φ u * (F₀ s * conj ((x - u) s)) := by
            refine Finset.expect_congr rfl fun s _ => ?_
            rw [hFfac s, ft_inversion φ s, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [AddChar.sub_apply, AddChar.map_neg_eq_conj, map_mul, Complex.conj_conj]
            ring
        _ = ∑ u : AddChar G ℂ, 𝔼 s, ft φ u * (F₀ s * conj ((x - u) s)) := Finset.expect_sum_comm _ _ _
        _ = ∑ u : AddChar G ℂ, ft φ u * 𝔼 s, F₀ s * conj ((x - u) s) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_expect]
    rw [h1]
    refine (Finset.sum_subset (Finset.subset_univ S) fun u _ hu => ?_).symm
    have h0 : ft φ u = 0 := by
      by_contra h
      exact hu (hS u h)
    rw [h0, zero_mul]
  -- Step B: Cauchy-Schwarz and Parseval for `φ`
  have hl2φ : 0 ≤ l2sq φ := l2sq_nonneg φ
  have hBd : ∀ x : AddChar G ℂ, ‖ftC F x‖ ^ 2 ≤ l2sq φ * ∑ u ∈ S, ‖ftC F₀ (x - u)‖ ^ 2 := by
    intro x
    rw [hA x]
    have h1 : ‖∑ u ∈ S, ft φ u * ftC F₀ (x - u)‖ ≤ ∑ u ∈ S, ‖ft φ u‖ * ‖ftC F₀ (x - u)‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => norm_mul _ _))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun u => ‖ft φ u‖) (fun u => ‖ftC F₀ (x - u)‖)
    have h3 : ∑ u ∈ S, ‖ft φ u‖ ^ 2 ≤ l2sq φ := by
      rw [parseval φ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun u _ _ => by positivity
    calc ‖∑ u ∈ S, ft φ u * ftC F₀ (x - u)‖ ^ 2
        ≤ (∑ u ∈ S, ‖ft φ u‖ * ‖ftC F₀ (x - u)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ u ∈ S, ‖ft φ u‖ ^ 2) * ∑ u ∈ S, ‖ftC F₀ (x - u)‖ ^ 2 := h2
      _ ≤ l2sq φ * ∑ u ∈ S, ‖ftC F₀ (x - u)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun u _ => by positivity)
  -- Step C: enlarge the window to `W` around `t = x + ω`
  have hC : ∀ x ω : AddChar G ℂ, ω ∈ Ωs →
      ∑ u ∈ S, ‖ftC F₀ (x - u)‖ ^ 2 ≤ ∑ v ∈ W, ‖ftC F₀ (x + ω - v)‖ ^ 2 := by
    intro x ω hω
    have h1 : ∑ u ∈ S, ‖ftC F₀ (x - u)‖ ^ 2 =
        ∑ v ∈ S.image (fun u => ω + u), ‖ftC F₀ (x + ω - v)‖ ^ 2 := by
      rw [Finset.sum_image fun a _ b _ h => add_left_cancel h]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show x + ω - (ω + u) = x - u by abel]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => by positivity
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact hW ω hω u hu
  have hsumB : ∑ t : AddChar G ℂ, ∑ v ∈ W, ‖ftC F₀ (t - v)‖ ^ 2 = (W.card : ℝ) * 𝔼 x, ‖F₀ x‖ ^ 2 := by
    rw [Finset.sum_comm]
    have h1 : ∀ v ∈ W, ∑ t : AddChar G ℂ, ‖ftC F₀ (t - v)‖ ^ 2 = 𝔼 x, ‖F₀ x‖ ^ 2 := by
      intro v _
      rw [arp11_parsevalC F₀]
      exact Equiv.sum_comp (Equiv.subRight v) fun y => ‖ftC F₀ y‖ ^ 2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  -- Step D: the law of `T = X + N` and the log-sum inequality
  obtain ⟨N, hNdef⟩ : ∃ N : AddChar G ℂ → ℝ, N = uniformOn Ωs := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : IsLaw N := by rw [hNdef]; exact isLaw_uniformOn Ωs hΩ
  have hNout : ∀ a, a ∉ Ωs → N a = 0 := fun a ha => by rw [hNdef]; unfold uniformOn; exact if_neg ha
  obtain ⟨q, hq⟩ : ∃ q : AddChar G ℂ → ℝ, q = lawConv P N := ⟨_, rfl⟩
  have hqt : ∀ t, q t = ∑ x, P x * N (t - x) := fun t => by rw [hq]; rfl
  have hqlaw : IsLaw q := by rw [hq]; exact isLaw_lawConv hP hN
  obtain ⟨A, hAdef⟩ : ∃ A : AddChar G ℂ → ℝ, A = fun t => l2sq φ * ∑ v ∈ W, ‖ftC F₀ (t - v)‖ ^ 2 :=
    ⟨_, rfl⟩
  have hAt : ∀ t, A t = l2sq φ * ∑ v ∈ W, ‖ftC F₀ (t - v)‖ ^ 2 := fun t => by rw [hAdef]
  have hA0 : ∀ t, 0 ≤ A t := fun t => by
    rw [hAt]; exact mul_nonneg hl2φ (Finset.sum_nonneg fun v _ => by positivity)
  have hpt : ∀ x t : AddChar G ℂ, t - x ∈ Ωs → ‖ftC F x‖ ^ 2 ≤ A t := by
    intro x t ht
    have h2 := hC x (t - x) ht
    rw [show x + (t - x) = t by abel] at h2
    rw [hAt]
    exact (hBd x).trans (mul_le_mul_of_nonneg_left h2 hl2φ)
  have hqsupp : ∀ t, 0 < q t → ∃ x, P x ≠ 0 ∧ t - x ∈ Ωs := by
    intro t ht
    by_contra h
    have h0 : q t = 0 := by
      rw [hqt]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : P x = 0
      · rw [hx, zero_mul]
      · have hnot : t - x ∉ Ωs := fun hmem => h ⟨x, hx, hmem⟩
        rw [hNout _ hnot, mul_zero]
    linarith
  have hApos : ∀ t, 0 < q t → 0 < A t := by
    intro t ht
    obtain ⟨x, hx, htx⟩ := hqsupp t ht
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 (hFP x hx)) 2) (hpt x t htx)
  have hgibbs := arp11_gibbs hqlaw hA0 hApos
  have hlog : 2 * ∑ x, P x * Real.log ‖ftC F x‖ ≤ ∑ t, q t * Real.log (A t) := by
    have h1 : ∀ x, P x * (2 * Real.log ‖ftC F x‖) ≤ ∑ t, P x * N (t - x) * Real.log (A t) := by
      intro x
      by_cases hx : P x = 0
      · rw [hx, zero_mul]
        exact le_of_eq (Finset.sum_eq_zero fun t _ => by rw [zero_mul, zero_mul]).symm
      · have hPx : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hx)
        have hsumN : ∑ t, N (t - x) = 1 := (Equiv.sum_comp (Equiv.subRight x) N).trans hN.2
        have hpos : 0 < ‖ftC F x‖ := norm_pos_iff.2 (hFP x hx)
        have h2log : 2 * Real.log ‖ftC F x‖ = Real.log (‖ftC F x‖ ^ 2) := by
          rw [Real.log_pow]; norm_num
        calc P x * (2 * Real.log ‖ftC F x‖)
            = ∑ t, P x * N (t - x) * (2 * Real.log ‖ftC F x‖) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hsumN, mul_one]
          _ ≤ ∑ t, P x * N (t - x) * Real.log (A t) := by
              refine Finset.sum_le_sum fun t _ => ?_
              by_cases ht : t - x ∈ Ωs
              · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hPx.le (hN.1 _))
                rw [h2log]
                exact Real.log_le_log (pow_pos hpos 2) (hpt x t ht)
              · rw [hNout _ ht, mul_zero, zero_mul, zero_mul]
    calc 2 * ∑ x, P x * Real.log ‖ftC F x‖ = ∑ x, P x * (2 * Real.log ‖ftC F x‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x, ∑ t, P x * N (t - x) * Real.log (A t) := Finset.sum_le_sum fun x _ => h1 x
      _ = ∑ t, ∑ x, P x * N (t - x) * Real.log (A t) := Finset.sum_comm
      _ = ∑ t, q t * Real.log (A t) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hqt, Finset.sum_mul]
  have hΩpos : (0 : ℝ) < Ωs.card := by exact_mod_cast Finset.card_pos.2 hΩ
  have hscore : noiseScore N P = entropy q - Real.log Ωs.card := by
    unfold noiseScore
    rw [← hq, hNdef, entropy_uniformOn Ωs hΩ]
  have hsumA : ∑ t, A t = l2sq φ * ((W.card : ℝ) * 𝔼 x, ‖F₀ x‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun t _ => hAt t, ← Finset.mul_sum, hsumB]
  have hEle : 𝔼 x, ‖F₀ x‖ ^ 2 ≤ 𝔼 x, ‖F x‖ ^ 2 := Finset.expect_le_expect fun x _ => hF₀le x
  obtain ⟨t₀, ht₀⟩ : ∃ t, 0 < q t := by
    by_contra h
    have h' : ∀ t, q t ≤ 0 := fun t => not_lt.1 fun ht => h ⟨t, ht⟩
    have h2 : ∑ t, q t ≤ 0 := Finset.sum_nonpos fun t _ => h' t
    linarith [hqlaw.2]
  have hSApos : 0 < ∑ t, A t :=
    lt_of_lt_of_le (hApos t₀ ht₀) (Finset.single_le_sum (fun t _ => hA0 t) (mem_univ t₀))
  have hfinal : (∑ t, A t) / Ωs.card ≤ B := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hΩpos.le) hB
    rw [hsumA, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEle (Nat.cast_nonneg _)) hl2φ
  calc 2 * ∑ γ, P γ * Real.log ‖ftC F γ‖ + noiseScore N P
      ≤ ∑ t, q t * Real.log (A t) + (entropy q - Real.log Ωs.card) := by rw [hscore]; linarith
    _ ≤ Real.log (∑ t, A t) - Real.log Ωs.card := by linarith
    _ = Real.log ((∑ t, A t) / Ωs.card) := (Real.log_div hSApos.ne' hΩpos.ne').symm
    _ ≤ Real.log B := Real.log_le_log (div_pos hSApos hΩpos) hfinal

/-- **Lemma 2.20** (`lem:local-bessel`, l.1564-1570), proved. Threshold `M₀ = 5`. -/
theorem lemma_2_20 : Lemma_2_20 := by
  refine ⟨5, ?_⟩
  intro G _ _ M hM hlog H hval hreg c hc F hF P hP hFP
  have hMpos : (0 : ℝ) < M := by linarith
  obtain ⟨φ, _, hφ1, hφ2, hφ3⟩ := H.exists_majorant hM hlog hval hreg
  obtain ⟨W, hW, hWcard⟩ := hc.exists_cover
  have hc1 : 1 ≤ c := hc.1
  have hΩne : (H.omegaSet M c).Nonempty :=
    ⟨0, zero_mem_dualBox H.axis fun i =>
      div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hMpos.le _)) (hval.2 i).1.le⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = M ^ (-10 : ℝ) := ⟨_, rfl⟩
  rw [← hδ] at hφ2 hWcard ⊢
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact Real.rpow_nonneg hMpos.le _
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hΩpos : (0 : ℝ) < (H.omegaSet M c).card := by exact_mod_cast Finset.card_pos.2 hΩne
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hvol0 : 0 ≤ H.volume := div_nonneg (Nat.cast_nonneg _) hN.le
  have hE0 : 0 ≤ 𝔼 x, ‖F x‖ ^ 2 := Finset.expect_nonneg fun x _ => by positivity
  have hφ2' : l2sq φ ≤ (1 + δ) * H.volume := hφ2
  have hB : l2sq φ * (W.card : ℝ) * (𝔼 x, ‖F x‖ ^ 2) / (H.omegaSet M c).card ≤
      (1 + 3 * δ) * (H.volume * 𝔼 x, ‖F x‖ ^ 2) := by
    have h1 : l2sq φ * (W.card : ℝ) ≤ (1 + δ) * H.volume * ((1 + δ) * ((H.omegaSet M c).card : ℝ)) :=
      mul_le_mul hφ2' hWcard (Nat.cast_nonneg _) (mul_nonneg (by linarith) hvol0)
    have h2 : l2sq φ * (W.card : ℝ) * (𝔼 x, ‖F x‖ ^ 2) / (H.omegaSet M c).card ≤
        (1 + δ) * H.volume * ((1 + δ) * ((H.omegaSet M c).card : ℝ)) * (𝔼 x, ‖F x‖ ^ 2) /
          (H.omegaSet M c).card :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hE0) hΩpos.le
    have h3 : (1 + δ) * H.volume * ((1 + δ) * ((H.omegaSet M c).card : ℝ)) * (𝔼 x, ‖F x‖ ^ 2) /
        (H.omegaSet M c).card = (1 + δ) ^ 2 * (H.volume * 𝔼 x, ‖F x‖ ^ 2) := by
      rw [show (1 + δ) * H.volume * ((1 + δ) * ((H.omegaSet M c).card : ℝ)) * (𝔼 x, ‖F x‖ ^ 2) =
        (1 + δ) ^ 2 * (H.volume * 𝔼 x, ‖F x‖ ^ 2) * ((H.omegaSet M c).card : ℝ) by ring,
        mul_div_assoc, div_self hΩpos.ne', mul_one]
    have h4 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith [mul_nonneg hδ0 (sub_nonneg.2 hδ1)]
    calc l2sq φ * (W.card : ℝ) * (𝔼 x, ‖F x‖ ^ 2) / (H.omegaSet M c).card
        ≤ (1 + δ) ^ 2 * (H.volume * 𝔼 x, ‖F x‖ ^ 2) := h2.trans (le_of_eq h3)
      _ ≤ (1 + 3 * δ) * (H.volume * 𝔼 x, ‖F x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg hvol0 hE0)
  exact arp11_bessel_core hφ1 hφ3 hΩne hW F hF P hP hFP hB

end

end LeanProofs.E142.ReplicaPermutation
