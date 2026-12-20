import LeanProofs.OCP.HypergeometricCoupling.Sharp6

/-!
# Theorem 1 assembled
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set LeanProofs

variable {N n r : ℕ}

/-- Under (hyp), `X(G(j)) = j` for every feasible `j`. -/
lemma quantile_tableG (hyp : IntersectionInequality N n r) {j : ℤ} (h1 : tableLo N n r ≤ j)
    (h2 : (j : ℝ) ≤ tableHi n r) : quantile N n r (tableG N n r j) = j := by
  obtain ⟨hl, hu⟩ := hyp j h1 h2
  unfold quantile
  set S := {k : ℤ | stdNormalCDF (tableG N n r j) ≤ hyperCDF N n r k}
  have hjS : j ∈ S := hu.le
  have hlb : ∀ k ∈ S, j ≤ k := by
    intro k hk; by_contra h; push_neg at h
    have := hyperCDF_mono (N := N) (n := n) (r := r) (show k ≤ j - 1 by omega)
    have hk' : stdNormalCDF (tableG N n r j) ≤ hyperCDF N n r k := hk
    linarith
  exact le_antisymm (csInf_le ⟨j, hlb⟩ hjS) (le_csInf ⟨j, hjS⟩ hlb)

set_option maxHeartbeats 1000000 in
/-- Theorem 1, sharpness of `1/6` under (hyp). -/
theorem theorem_1_sharp_sixth : (∀ N n r : ℕ, ValidTable N n r → IntersectionInequality N n r) →
    ∀ b : ℝ, b < 1 / 6 → ∀ C : ℝ, ∃ N n r : ℕ, ValidTable N n r ∧ ∃ y : ℝ,
      C + sigma N n r * |y| + b * kappa N n r * y ^ 2 ≤ |(quantile N n r y : ℝ) - tableMean N n r| := by
  intro hyp b hb C
  set β := max b 0 with hβ
  have hbβ : b ≤ β := le_max_left _ _
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hβ6 : β < 1 / 6 := max_lt hb (by norm_num)
  set δ := 1 - 6 * β with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set κ' := (1 + 6 * β) / 8 with hκ'
  have hκ'0 : 0 < κ' := by rw [hκ']; positivity
  set ε := δ / 32 with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 32 := by rw [hε]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε + 432 * |C| / (δ * ε ^ 2) + 1)
  have hKpos' : 0 ≤ 2 / ε + 432 * |C| / (δ * ε ^ 2) := by positivity
  have hK1 : (1:ℝ) < K := by linarith
  have hKN : 1 ≤ K := by exact_mod_cast hK1.le
  have hεK : 2 < ε * K := by
    have : 2 / ε < K := by linarith [show 0 ≤ 432 * |C| / (δ * ε ^ 2) by positivity]
    rwa [div_lt_iff₀ hε0, mul_comm] at this
  set t : ℕ := ⌊ε * K⌋₊ with ht
  have ht1 : (t:ℝ) ≤ ε * K := Nat.floor_le (by positivity)
  have ht2 : ε * K - 1 < t := Nat.sub_one_lt_floor _
  have ht3 : ε * K / 2 ≤ t := by linarith
  have htpos : (0:ℝ) < t := by linarith
  have hεK1 : ε * K ≤ K / 32 := by nlinarith
  have htK : (t:ℝ) ≤ K / 32 := le_trans ht1 hεK1
  -- the table
  have hv : ValidTable (16 * K) (4 * K) (4 * K) := ⟨by omega, by omega, by omega, by omega⟩
  have P := Pos.of_valid hv
  have hKr : (0:ℝ) < K := by linarith
  have hμ : tableMean (16 * K) (4 * K) (4 * K) = K := by unfold tableMean; push_cast; field_simp; ring
  have hσ2 : sigma (16 * K) (4 * K) (4 * K) ^ 2 = 9 * K / 16 := by
    rw [sigma_sq P]; push_cast; field_simp; ring
  have hκ : kappa (16 * K) (4 * K) (4 * K) = 1 / 4 := by
    unfold kappa; push_cast
    rw [show ((16:ℝ) * K - 2 * (4 * K)) * (16 * K - 2 * (4 * K)) = (8 * K) ^ 2 by ring,
      abs_of_nonneg (by positivity)]
    field_simp; ring
  have hσ := sigma_pos P
  set σ := sigma (16 * K) (4 * K) (4 * K)
  have hm := mcell_pos P
  have hmv : mcell (16 * K) (4 * K) (4 * K) = ![(K:ℝ), 3 * K, 3 * K, 9 * K] := by
    ext i; fin_cases i <;> simp [mcell] <;> field_simp <;> ring
  have hmK : ∀ i, (K:ℝ) ≤ mcell (16 * K) (4 * K) (4 * K) i := by
    rw [hmv]; intro i; fin_cases i <;> simp <;> linarith
  have h1 := sigma_sum_inv P
  have h2 : σ ^ 4 * ∑ i, splus i / mcell (16 * K) (4 * K) (4 * K) i ^ 2 = 1 / 4 := by
    rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ2, hmv]
    simp [splus, Fin.sum_univ_four]
    field_simp; ring
  have hhi : tableHi (4 * K) (4 * K) = 4 * K := by unfold tableHi; push_cast; simp
  have hlo : tableLo (16 * K) (4 * K) (4 * K) = 0 := by
    unfold tableLo; push_cast; apply max_eq_left; linarith
  have hTp := hi_cells P
  rw [hhi, hμ] at hTp
  refine ⟨16 * K, 4 * K, 4 * K, hv, tableG (16 * K) (4 * K) (4 * K) ((K + t : ℕ) : ℤ), ?_⟩
  set y := tableG (16 * K) (4 * K) (4 * K) ((K + t : ℕ) : ℤ) with hy
  have hX : quantile (16 * K) (4 * K) (4 * K) y = ((K + t : ℕ) : ℤ) := by
    apply quantile_tableG (hyp _ _ _ hv)
    · rw [hlo]; positivity
    · rw [hhi]; push_cast; linarith
  rw [hX, hμ, hκ]
  have hyD : y = √(2 * cellD (mcell (16 * K) (4 * K) (4 * K)) splus t) := by
    rw [hy]
    have := tableG_plus P (t := t) htpos.le
    rw [hμ] at this
    push_cast
    exact this
  have hDnn : 0 ≤ cellD (mcell (16 * K) (4 * K) (4 * K)) splus t := by
    rw [← cellD_zero (s := splus) hm]
    exact (cellD_strictMonoOn hm splus_sq splus_sum hTp).monotoneOn ⟨le_rfl, by linarith⟩
      ⟨htpos.le, by linarith⟩ htpos.le
  have hy0 : 0 ≤ y := by rw [hyD]; exact sqrt_nonneg _
  rw [abs_of_nonneg hy0]
  have hXμ : |(((K + t : ℕ) : ℤ) : ℝ) - K| = t := by push_cast; rw [add_sub_cancel_left, abs_of_pos htpos]
  rw [hXμ]
  -- upper comparison: y ≤ w with t = σ w + κ' w²/6
  have hup := cellD_le_Bplus hm splus_sq splus_sum (κ := 1 / 4) (κ' := κ') (M := K) (T1 := ε * K) hσ hκ'0
    h1 h2 hmK (by positivity) (by nlinarith) (by
      rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ2]
      have hKε : 0 < (K:ℝ) - ε * K := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : (1:ℝ) / 4 - κ' = δ / 8 := by rw [hκ', hδ]; ring
      rw [e1]
      have : 4 * (ε * K) * (9 * K / 16) ^ 2 ≤ δ / 8 * (K ^ 2 * (K - ε * K)) := by
        have hK31 : 31 / 32 * (K:ℝ) ≤ K - ε * K := by linarith
        have e : 4 * (ε * K) * (9 * K / 16) ^ 2 = (81 / 2048) * δ * (K:ℝ) ^ 3 := by rw [hε]; ring
        have h' : δ / 8 * (K ^ 2 * (31 / 32 * K)) ≤ δ / 8 * (K ^ 2 * (K - ε * K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK31 (sq_nonneg _)) (by positivity)
        have e2 : δ / 8 * ((K:ℝ) ^ 2 * (31 / 32 * K)) = (31 / 256) * δ * (K:ℝ) ^ 3 := by ring
        have hδK : 0 ≤ δ * (K:ℝ) ^ 3 := by positivity
        linarith
      linarith) ⟨htpos.le, ht1⟩
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = √(σ ^ 2 + 2 * κ' * t / 3) := ⟨_, rfl⟩
  rw [← hvdef] at hup
  have hvσ : σ ≤ v := by
    rw [hvdef]
    have h0 : 0 ≤ 2 * κ' * (t:ℝ) / 3 := by positivity
    calc σ = √(σ ^ 2) := (sqrt_sq hσ.le).symm
      _ ≤ _ := sqrt_le_sqrt (by linarith)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 3 * (v - σ) / κ' := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; apply div_nonneg _ hκ'0.le; linarith
  have hvw : v = σ + κ' * w / 3 := by rw [hw]; field_simp; ring
  have htw : (t:ℝ) = σ * w + κ' * w ^ 2 / 6 := by
    have hv2 : v ^ 2 = σ ^ 2 + 2 * κ' * t / 3 := by rw [hvdef, sq_sqrt (by positivity)]
    rw [hvw] at hv2
    have h3 : 2 * κ' / 3 * (t : ℝ) = 2 * κ' / 3 * (σ * w + κ' * w ^ 2 / 6) := by
      linear_combination (-1 : ℝ) * hv2
    exact mul_left_cancel₀ (by positivity) h3
  have hyw : y ≤ w := by
    rw [hyD]
    calc √(2 * cellD (mcell (16 * K) (4 * K) (4 * K)) splus t) ≤ √(2 * (9 * (v - σ) ^ 2 / (2 * κ' ^ 2))) :=
          sqrt_le_sqrt (by linarith)
      _ = w := by
        rw [show 2 * (9 * (v - σ) ^ 2 / (2 * κ' ^ 2)) = w ^ 2 by rw [hw]; field_simp; ring]
        exact sqrt_sq hw0
  -- lower comparison: y ≥ t/(2σ)
  have hylow : (t:ℝ) / (2 * σ) ≤ y := by
    have hz : 0 ≤ (t:ℝ) / (2 * σ) := by positivity
    have hzt : σ * (t / (2 * σ)) + 1 / 4 * (t / (2 * σ)) ^ 2 / 6 ≤ t := by
      have e : σ * (t / (2 * σ)) + 1 / 4 * (t / (2 * σ)) ^ 2 / 6 = t / 2 + t ^ 2 / (96 * σ ^ 2) := by
        field_simp; ring
      rw [e, hσ2]
      have : (t:ℝ) ^ 2 / (96 * (9 * K / 16)) ≤ t / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hT : σ * (t / (2 * σ)) + 1 / 4 * (t / (2 * σ)) ^ 2 / 6 ≤ 4 * K - K := by linarith
    have hsq := sq_half_le_cellD hm splus_sq splus_sum hσ (by norm_num) h1 (by rw [h2]) hTp hz hT
    have hmono := (cellD_strictMonoOn hm splus_sq splus_sum hTp).monotoneOn
      ⟨by positivity, hT⟩ ⟨htpos.le, by linarith⟩ hzt
    rw [hyD]
    exact le_sqrt_two_mul hz (hsq.trans hmono)
  -- assemble
  have hgap : δ / 48 ≤ κ' / 6 - b * (1 / 4) := by rw [hκ', hδ]; nlinarith
  have hy2 : ε ^ 2 * K / 9 ≤ y ^ 2 := by
    have h' : ((t:ℝ) / (2 * σ)) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hylow 2
    have e : ((t:ℝ) / (2 * σ)) ^ 2 = 4 * t ^ 2 / (9 * K) := by
      rw [div_pow, mul_pow, hσ2]; field_simp; ring
    rw [e] at h'
    have : ε ^ 2 * K / 9 ≤ 4 * t ^ 2 / (9 * K) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [ht3]
    linarith
  have hC : C ≤ (δ / 48) * (ε ^ 2 * K / 9) := by
    have h0 : 0 ≤ 2 / ε := by positivity
    have hK' : 432 * |C| / (δ * ε ^ 2) ≤ K := by linarith
    rw [div_le_iff₀ (by positivity)] at hK'
    have e : δ / 48 * (ε ^ 2 * K / 9) = K * (δ * ε ^ 2) / 432 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    linarith [le_abs_self C]
  have hmain : σ * y + κ' * y ^ 2 / 6 ≤ t := by
    rw [htw]
    have a1 : σ * y ≤ σ * w := mul_le_mul_of_nonneg_left hyw hσ.le
    have a2 : y ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hy0 hyw 2
    have a3 : κ' * y ^ 2 / 6 ≤ κ' * w ^ 2 / 6 := by
      have := mul_le_mul_of_nonneg_left a2 hκ'0.le; linarith
    linarith
  have a4 := mul_le_mul_of_nonneg_right hgap (sq_nonneg y)
  have a5 : δ / 48 * (ε ^ 2 * K / 9) ≤ δ / 48 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
  have e6 : (κ' / 6 - b * (1 / 4)) * y ^ 2 = κ' * y ^ 2 / 6 - b * (1 / 4) * y ^ 2 := by ring
  linarith

/-- Theorem 1 of the paper, all three clauses. The third clause (sharpness of `1/4` under (hyp)) follows from the
unconditional remark `theorem_1_sharp_quarter`. -/
theorem theorem_1 : Theorem_1 :=
  ⟨theorem_1_bounds, theorem_1_sharp_sixth, fun _ => theorem_1_sharp_quarter⟩

end LeanProofs.OCP.HypergeometricCoupling
