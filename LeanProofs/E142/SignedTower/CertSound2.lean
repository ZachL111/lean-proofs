import LeanProofs.E142.SignedTower.CertSound1
import LeanProofs.E142.SignedTower.Regions


namespace LeanProofs.E142.SignedTower

open MeasureTheory

theorem toNat_cast_real {x : ℤ} (h : 0 ≤ x) : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
  have : ((x.toNat : ℤ)) = x := Int.toNat_of_nonneg h
  exact_mod_cast this

theorem chkInC_sound (i : Fin 2) (z : ℝ) (a0 a1 b0 b1 d0 d1 e0 e1 : ℤ) (uz j : ℕ)
    (hA : (eA i z + 3 / 8) * n * certM = ((a0 + a1 * j : ℤ) : ℝ))
    (hB : (eB i z + 3 / 8) * n * certM = ((b0 + b1 * j : ℤ) : ℝ))
    (hD : (eD i z + 3 / 8) * n * certM = ((d0 + d1 * j : ℤ) : ℝ))
    (hE : (eE i z + 3 / 8) * n * certM = ((e0 + e1 * j : ℤ) : ℝ))
    (h : chkInC (a0, a1, b0, b1, d0, d1, e0, e1) uz j = true) :
    allow + lam * (uz : ℝ) ≤ Tin i z := by
  simp only [chkInC, Bool.and_eq_true, inRange, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hA0, hA1⟩, hB0, hB1⟩, hD0, hD1⟩, hE0, hE1⟩, ht⟩ := h
  have hnM : n * certM = 19200000000 := by norm_num [n, certM]
  have := testIn_sound i z (M := certM) (fnum := uz) (fden := 1) (by norm_num [certM]) one_pos
    (by rw [hA, toNat_cast_real hA0]) (by rw [hB, toNat_cast_real hB0])
    (by rw [hD, toNat_cast_real hD0]) (by rw [hE, toNat_cast_real hE0])
    (by rw [hnM]; omega) (by rw [hnM]; omega) (by rw [hnM]; omega) (by rw [hnM]; omega) ht
  simpa using this

theorem chkIn_sound_0_1 {j : ℕ} (hhi : j ≤ 12000) (h : chkInC (coef 0 1) (witRow 0 j) j = true) :
    allow + lam * (wit 0 j : ℝ) ≤ Tin 0 (gridPt j) := by
  have hh : (j : ℝ) ≤ 12000 := by exact_mod_cast hhi
  have hz : gridPt j ≤ 0 := by simp only [gridPt, n, a_zero, g, w]; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R1_forms (i := 0) hz
  have := chkInC_sound 0 (gridPt j) _ _ _ _ _ _ _ _ (witRow 0 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    h
  simpa [witRow, wit] using this

theorem chkIn_sound_0_2 {j : ℕ} (hlo : 12000 < j) (hhi : j ≤ 20000) (h : chkInC (coef 0 2) (witRow 0 j) j = true) :
    allow + lam * (wit 0 j : ℝ) ≤ Tin 0 (gridPt j) := by
  have hl : (12000 : ℝ) + 1 ≤ j := by exact_mod_cast hlo
  have hh : (j : ℝ) ≤ 20000 := by exact_mod_cast hhi
  have h0 : 0 ≤ gridPt j := by simp only [gridPt, n, a_zero, g, w]; linarith
  have h1 : a 0 * gridPt j ≤ 1 / 4 := by simp only [gridPt, n, a_zero, g, w]; ring_nf; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R2_forms (i := 0) h0 h1
  have := chkInC_sound 0 (gridPt j) _ _ _ _ _ _ _ _ (witRow 0 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    h
  simpa [witRow, wit] using this

theorem chkIn_sound_0_3 {j : ℕ} (hlo : 20000 < j) (hhi : j ≤ 21122) (h : chkInC (coef 0 3) (witRow 0 j) j = true) :
    allow + lam * (wit 0 j : ℝ) ≤ Tin 0 (gridPt j) := by
  have hl : (20000 : ℝ) + 1 ≤ j := by exact_mod_cast hlo
  have hh : (j : ℝ) ≤ 21122 := by exact_mod_cast hhi
  have h1 : 1 / 4 ≤ a 0 * gridPt j := by simp only [gridPt, n, a_zero, g, w]; ring_nf; linarith
  have h2 : a 0 * gridPt j - 1 / 4 ≤ -g * gridPt j / (2 * w) := by simp only [gridPt, n, a_zero, g, w]; ring_nf; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R3_forms (i := 0) h1 h2
  have := chkInC_sound 0 (gridPt j) _ _ _ _ _ _ _ _ (witRow 0 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    h
  simpa [witRow, wit] using this

theorem chkIn_sound_0_4 {j : ℕ} (hlo : 21122 < j) (hhi : j ≤ 21311) (h : chkInC (coef 0 4) (witRow 0 j) j = true) :
    allow + lam * (wit 0 j : ℝ) ≤ Tin 0 (gridPt j) := by
  have hl : (21122 : ℝ) + 1 ≤ j := by exact_mod_cast hlo
  have hh : (j : ℝ) ≤ 21311 := by exact_mod_cast hhi
  have h0 : 0 ≤ gridPt j := by simp only [gridPt, n, a_zero, g, w]; linarith
  have h2 : -g * gridPt j / (2 * w) ≤ a 0 * gridPt j - 1 / 4 := by simp only [gridPt, n, a_zero, g, w]; ring_nf; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R4_forms (i := 0) h0 h2
  have := chkInC_sound 0 (gridPt j) _ _ _ _ _ _ _ _ (witRow 0 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_zero]; push_cast; ring)
    h
  simpa [witRow, wit] using this

theorem chkIn_sound_1_1 {j : ℕ} (hhi : j ≤ 12000) (h : chkInC (coef 1 1) (witRow 1 j) j = true) :
    allow + lam * (wit 1 j : ℝ) ≤ Tin 1 (gridPt j) := by
  have hh : (j : ℝ) ≤ 12000 := by exact_mod_cast hhi
  have hz : gridPt j ≤ 0 := by simp only [gridPt, n, a_one, g, w]; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R1_forms (i := 1) hz
  have := chkInC_sound 1 (gridPt j) _ _ _ _ _ _ _ _ (witRow 1 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    h
  simpa [witRow, wit] using this

theorem chkIn_sound_1_2 {j : ℕ} (hlo : 12000 < j) (hhi : j ≤ 20221) (h : chkInC (coef 1 2) (witRow 1 j) j = true) :
    allow + lam * (wit 1 j : ℝ) ≤ Tin 1 (gridPt j) := by
  have hl : (12000 : ℝ) + 1 ≤ j := by exact_mod_cast hlo
  have hh : (j : ℝ) ≤ 20221 := by exact_mod_cast hhi
  have h0 : 0 ≤ gridPt j := by simp only [gridPt, n, a_one, g, w]; linarith
  have h1 : a 1 * gridPt j ≤ 1 / 4 := by simp only [gridPt, n, a_one, g, w]; ring_nf; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R2_forms (i := 1) h0 h1
  have := chkInC_sound 1 (gridPt j) _ _ _ _ _ _ _ _ (witRow 1 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    h
  simpa [witRow, wit] using this

theorem chkIn_sound_1_3 {j : ℕ} (hlo : 20221 < j) (hhi : j ≤ 21411) (h : chkInC (coef 1 3) (witRow 1 j) j = true) :
    allow + lam * (wit 1 j : ℝ) ≤ Tin 1 (gridPt j) := by
  have hl : (20221 : ℝ) + 1 ≤ j := by exact_mod_cast hlo
  have hh : (j : ℝ) ≤ 21411 := by exact_mod_cast hhi
  have h1 : 1 / 4 ≤ a 1 * gridPt j := by simp only [gridPt, n, a_one, g, w]; ring_nf; linarith
  have h2 : a 1 * gridPt j - 1 / 4 ≤ -g * gridPt j / (2 * w) := by simp only [gridPt, n, a_one, g, w]; ring_nf; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R3_forms (i := 1) h1 h2
  have := chkInC_sound 1 (gridPt j) _ _ _ _ _ _ _ _ (witRow 1 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    h
  simpa [witRow, wit] using this

theorem chkIn_sound_1_4 {j : ℕ} (hlo : 21411 < j) (hhi : j ≤ 21607) (h : chkInC (coef 1 4) (witRow 1 j) j = true) :
    allow + lam * (wit 1 j : ℝ) ≤ Tin 1 (gridPt j) := by
  have hl : (21411 : ℝ) + 1 ≤ j := by exact_mod_cast hlo
  have hh : (j : ℝ) ≤ 21607 := by exact_mod_cast hhi
  have h0 : 0 ≤ gridPt j := by simp only [gridPt, n, a_one, g, w]; linarith
  have h2 : -g * gridPt j / (2 * w) ≤ a 1 * gridPt j - 1 / 4 := by simp only [gridPt, n, a_one, g, w]; ring_nf; linarith
  obtain ⟨eA', eB', eD', eE'⟩ := R4_forms (i := 1) h0 h2
  have := chkInC_sound 1 (gridPt j) _ _ _ _ _ _ _ _ (witRow 1 j) j
    (by rw [eA']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eB']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eD']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    (by rw [eE']; simp only [gridPt, g, w, n, certM, a_one]; push_cast; ring)
    h
  simpa [witRow, wit] using this

/-- The inactive grid test, all regions. -/
theorem chkIn_sound0 {j : ℕ} (hj : j ≤ 21311) (h : chkIn 0 j = true) :
    allow + lam * (wit 0 j : ℝ) ≤ Tin 0 (gridPt j) := by
  unfold chkIn region at h
  simp only [bnd2, bnd3, if_true] at h
  split_ifs at h with h1 h2 h3
  · exact chkIn_sound_0_1 h1 h
  · exact chkIn_sound_0_2 (by omega) h2 h
  · exact chkIn_sound_0_3 (by omega) h3 h
  · exact chkIn_sound_0_4 (by omega) hj h

theorem chkIn_sound1 {j : ℕ} (hj : j ≤ 21607) (h : chkIn 1 j = true) :
    allow + lam * (wit 1 j : ℝ) ≤ Tin 1 (gridPt j) := by
  unfold chkIn region at h
  simp only [bnd2, bnd3, one_ne_zero, if_false] at h
  split_ifs at h with h1 h2 h3
  · exact chkIn_sound_1_1 h1 h
  · exact chkIn_sound_1_2 (by omega) h2 h
  · exact chkIn_sound_1_3 (by omega) h3 h
  · exact chkIn_sound_1_4 (by omega) hj h

/-- A passed breakpoint test. -/
theorem chkBrk_sound (i : Fin 2) (c : ℝ) {k thn thd M A B D E : ℕ} (hk : k < n) (hM : 0 < M) (hthd : 0 < thd)
    (hc1 : gridPt k ≤ c) (hc2 : c ≤ gridPt (k + 1)) (hθ : (c + 3 / 8) * n - k = (thn : ℝ) / thd)
    (hA : (eA i c + 3 / 8) * n * M = A) (hB : (eB i c + 3 / 8) * n * M = B)
    (hD : (eD i c + 3 / 8) * n * M = D) (hE : (eE i c + 3 / 8) * n * M = E)
    (hA' : A ≤ n * M) (hB' : B ≤ n * M) (hD' : D ≤ n * M) (hE' : E ≤ n * M)
    (h : chkBrk i k thn thd M A B D E = true) :
    allow + lam * fW i c ≤ Tin i c := by
  simp only [chkBrk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hle, ht⟩ := h
  have := testIn_sound i c hM hthd hA hB hD hE hA' hB' hD' hE' ht
  convert this using 3
  rw [fW_eq, pl_cell _ hk hc1 hc2, hθ]
  have hw : ∀ j, (witRow i j : ℝ) = (wit i j : ℝ) := by
    intro j; fin_cases i <;> simp [witRow, wit]
  push_cast [hle, hw]
  field_simp
  ring

/-- `c₃ = 1/(4(a₀ + g/(2w))) = 813/2852` for row 0. -/
theorem brk_good_0 : allow + lam * fW 0 (813 / 2852) ≤ Tin 0 (813 / 2852) := by
  have h0 : (0 : ℝ) ≤ 813 / 2852 := by norm_num
  have h2 : -g * (813 / 2852) / (2 * w) ≤ a 0 * (813 / 2852) - 1 / 4 := by
    rw [a_zero]; norm_num [g, w]
  obtain ⟨eA', eB', eD', eE'⟩ := R4_forms (i := 0) h0 h2
  refine chkBrk_sound 0 _ (k := 21122) (by norm_num [n]) (by norm_num) (by norm_num)
    (by norm_num [gridPt, n]) (by norm_num [gridPt, n]) (by norm_num [n])
    (by rw [eA']; norm_num [w, n]) (by rw [eB']; norm_num [w, n])
    (by rw [eD']; norm_num [w, n]) (by rw [eE']; norm_num [w, n])
    (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) cert_brk0

/-- `c₂ = 1/(4a₁) = 250/973` for row 1. -/
theorem brk_good_1 : allow + lam * fW 1 (250 / 973) ≤ Tin 1 (250 / 973) := by
  have h0 : (0 : ℝ) ≤ 250 / 973 := by norm_num
  have h1 : a 1 * (250 / 973) ≤ 1 / 4 := by rw [a_one]; norm_num
  obtain ⟨eA', eB', eD', eE'⟩ := R2_forms (i := 1) h0 h1
  refine chkBrk_sound 1 _ (k := 20221) (by norm_num [n]) (by norm_num) (by norm_num)
    (by norm_num [gridPt, n]) (by norm_num [gridPt, n]) (by norm_num [n])
    (by rw [eA']; norm_num [w, n, g, a_one]) (by rw [eB']; norm_num [w, n, g, a_one])
    (by rw [eD']; norm_num [w, n, g, a_one]) (by rw [eE']; norm_num [w, n, g, a_one])
    (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) cert_brk1

/-- `c₃ = 1/(4(a₁ + g/(2w))) = 203250/691049` for row 1. -/
theorem brk_good_2 : allow + lam * fW 1 (203250 / 691049) ≤ Tin 1 (203250 / 691049) := by
  have h0 : (0 : ℝ) ≤ 203250 / 691049 := by norm_num
  have h2 : -g * (203250 / 691049) / (2 * w) ≤ a 1 * (203250 / 691049) - 1 / 4 := by
    rw [a_one]; norm_num [g, w]
  obtain ⟨eA', eB', eD', eE'⟩ := R4_forms (i := 1) h0 h2
  refine chkBrk_sound 1 _ (k := 21411) (by norm_num [n]) (by norm_num) (by norm_num)
    (by norm_num [gridPt, n]) (by norm_num [gridPt, n]) (by norm_num [n])
    (by rw [eA']; norm_num [w, n]) (by rw [eB']; norm_num [w, n])
    (by rw [eD']; norm_num [w, n]) (by rw [eE']; norm_num [w, n])
    (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) cert_brk2

/-- The active value `(3/(4w)) ∫_{-w/3}^{2w/3} f₁`. -/
noncomputable def actVal : ℝ := 3 / (4 * w) * ∫ u in (-w / 3)..(2 * w / 3), fW 1 u

/-- A passed active test. -/
theorem chkAct_sound (i : Fin 2) {j : ℕ} (h : chkAct i j = true) : allow + lam * (wit i j : ℝ) ≤ actVal := by
  have P1 : ∀ k < n, pre1 (k + 1) = pre1 k + wit 1 k + wit 1 (k + 1) := fun k hk => pre1_succ hk
  have hM : 0 < certM := by norm_num [certM]
  have sA := phiHat_sound 1 pre1 pre1_zero P1 hM (N := 2864000000) (by norm_num [n, certM]) (v := -w / 3)
    (by norm_num [w, n, certM])
  have sB := phiHat_sound 1 pre1 pre1_zero P1 hM (N := 15872000000) (by norm_num [n, certM]) (v := 2 * w / 3)
    (by norm_num [w, n, certM])
  have hAI : -w / 3 ∈ I := ⟨by norm_num [w], by norm_num [w]⟩
  have hBI : 2 * w / 3 ∈ I := ⟨by norm_num [w], by norm_num [w]⟩
  unfold actVal
  rw [integral_eq_phi 1 hAI hBI, sA, sB]
  unfold chkAct at h
  rw [Nat.ble_eq] at h
  have hw : (witRow i j : ℝ) = (wit i j : ℝ) := by fin_cases i <;> simp [witRow, wit]
  have h' : (3 : ℝ) * 10 ^ 8 * phiHat pre1 wit1 certM 2864000000 +
      271 * certM ^ 2 * (10 ^ 7 * maxd0 + 64000 * 580517 * witRow i j) ≤
      3 * 10 ^ 8 * phiHat pre1 wit1 certM 15872000000 := by exact_mod_cast h
  rw [hw] at h'
  simp only [allow, lam, w, n_real, certM, show wit 1 = wit1 from rfl] at h' ⊢
  push_cast at h' ⊢
  rw [div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
  field_simp
  nlinarith [h']

end LeanProofs.E142.SignedTower
