import LeanProofs.OCP.HypergeometricCoupling.Lemma3
import LeanProofs.OCP.HypergeometricCoupling.Sharp
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Lemma 2: `|X(y) - h(y)| < 1` under (hyp)

Needs: `G` continuous and strictly increasing on the support, `F(j) = 0` below the support and `F(j) = 1`
from its top (Vandermonde), and the defining property of the quantile.
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set LeanProofs

variable {N n r : ℕ}

/-! ## The distribution function -/

lemma hyperPMF_nonneg (i : ℤ) : 0 ≤ hyperPMF N n r i := by
  unfold hyperPMF; split_ifs <;> positivity

lemma Icc_eq_map (m : ℕ) : Finset.Icc (0:ℤ) m = (Finset.range (m + 1)).map Nat.castEmbedding := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨x.toNat, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; omega

lemma hyperCDF_n (h : ValidTable N n r) : hyperCDF N n r n = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold hyperCDF
  rw [Icc_eq_map, Finset.sum_map]
  have hC : (0:ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos h2.le
  have e : ∀ k ∈ Finset.range (n + 1), hyperPMF N n r (Nat.castEmbedding k) =
      ((r.choose k : ℝ) * ((N - r).choose (n - k) : ℝ)) / (N.choose n : ℝ) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    unfold hyperPMF
    rw [if_pos (by simp only [Nat.castEmbedding_apply]; omega)]
    simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, div_eq_one_iff_eq hC.ne']
  have hv := Nat.add_choose_eq r (N - r) n
  rw [Nat.add_sub_cancel' h4.le, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => r.choose i * (N - r).choose j)] at hv
  rw [hv]; push_cast; rfl

lemma hyperPMF_eq_zero_of_gt_hi {i : ℤ} (hi : tableHi n r < i) : hyperPMF N n r i = 0 := by
  unfold hyperPMF tableHi at *
  split_ifs with h
  · rcases min_lt_iff.1 hi with h2 | h2
    · exfalso
      have : (i:ℝ) ≤ n := by exact_mod_cast h.2
      linarith
    have : r < i.toNat := by
      have : (r:ℝ) < (i.toNat : ℤ) := by rw [Int.toNat_of_nonneg h.1]; exact h2
      exact_mod_cast this
    rw [Nat.choose_eq_zero_of_lt this]; simp
  · rfl

lemma hyperCDF_of_ge_hi (h : ValidTable N n r) {j : ℤ} (hj : tableHi n r ≤ j) : hyperCDF N n r j = 1 := by
  rw [← hyperCDF_n h]
  unfold hyperCDF
  have hn : (0:ℤ) ≤ n := by positivity
  have hhi : tableHi n r ≤ n := min_le_left _ _
  rcases le_total j n with hjn | hjn
  · apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hjn)
    intro i hi hi'
    simp only [Finset.mem_Icc, not_and, not_le] at hi hi'
    apply hyperPMF_eq_zero_of_gt_hi
    have := hi' hi.1
    calc tableHi n r ≤ j := hj
      _ < i := by exact_mod_cast this
  · symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hjn)
    intro i hi hi'
    simp only [Finset.mem_Icc, not_and, not_le] at hi hi'
    unfold hyperPMF
    rw [if_neg (by have := hi' hi.1; omega)]

lemma hyperCDF_of_lt_lo (hrN : r ≤ N) {j : ℤ} (hj : (j:ℝ) < tableLo N n r) : hyperCDF N n r j = 0 := by
  unfold hyperCDF
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_Icc] at hi
  unfold hyperPMF
  split_ifs with h
  · have hlo : (i:ℝ) < (n:ℝ) + r - N := by
      have : (i:ℝ) ≤ j := by exact_mod_cast hi.2
      rcases max_choice 0 ((n:ℝ) + r - N) with h' | h'
      · unfold tableLo at hj; rw [h'] at hj
        have : (0:ℝ) ≤ i := by exact_mod_cast hi.1
        linarith
      · unfold tableLo at hj; rw [h'] at hj; linarith
    have : N - r < n - i.toNat := by
      have hi0 := Int.toNat_of_nonneg hi.1
      have : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi0
      have h3 : (i.toNat : ℝ) + N < n + r := by linarith
      have h4 : i.toNat + N < n + r := by exact_mod_cast h3
      omega
    rw [Nat.choose_eq_zero_of_lt this]; simp
  · rfl

lemma hyperCDF_mono {j k : ℤ} (hjk : j ≤ k) : hyperCDF N n r j ≤ hyperCDF N n r k := by
  unfold hyperCDF
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hjk)
    (fun i _ _ => hyperPMF_nonneg i)

/-! ## The signed root is continuous and strictly increasing -/

lemma tableG_eq (P : Pos N n r) : tableG N n r = fun u =>
    if u ≤ tableMean N n r then -√(2 * cellD (mcell N n r) sminus (tableMean N n r - u))
    else √(2 * cellD (mcell N n r) splus (u - tableMean N n r)) := by
  funext u
  rcases lt_trichotomy u (tableMean N n r) with h | h | h
  · rw [if_pos h.le]
    have := tableG_minus P (t := tableMean N n r - u) (by linarith)
    rwa [show tableMean N n r - (tableMean N n r - u) = u by ring] at this
  · rw [if_pos h.le, h]
    have := tableG_plus P (t := 0) le_rfl
    rw [add_zero] at this
    rw [this, sub_self, cellD_zero (s := splus) (mcell_pos P), cellD_zero (s := sminus) (mcell_pos P)]
    simp
  · rw [if_neg (not_le.2 h)]
    have := tableG_plus P (t := u - tableMean N n r) (by linarith)
    rwa [show tableMean N n r + (u - tableMean N n r) = u by ring] at this

lemma continuous_tableG (P : Pos N n r) : Continuous (tableG N n r) := by
  rw [tableG_eq P]
  apply Continuous.if_le
  · exact (continuous_sqrt.comp (continuous_const.mul ((continuous_cellD _ _).comp
      (continuous_const.sub continuous_id)))).neg
  · exact continuous_sqrt.comp (continuous_const.mul ((continuous_cellD _ _).comp
      (continuous_id.sub continuous_const)))
  · exact continuous_id
  · exact continuous_const
  · intro x hx
    rw [hx, sub_self, cellD_zero (s := splus) (mcell_pos P), cellD_zero (s := sminus) (mcell_pos P)]
    simp

lemma tableG_strictMonoOn (P : Pos N n r) :
    StrictMonoOn (tableG N n r) (Icc (tableLo N n r) (tableHi n r)) := by
  have hm := mcell_pos P
  have monoP := cellD_strictMonoOn hm splus_sq splus_sum (hi_cells P)
  have monoM := cellD_strictMonoOn hm sminus_sq sminus_sum (lo_cells P)
  intro u hu v hv huv
  rw [tableG_eq P]
  simp only
  set μ := tableMean N n r
  split_ifs with h1 h2 h2
  · -- both ≤ μ
    have : cellD (mcell N n r) sminus (μ - v) < cellD (mcell N n r) sminus (μ - u) :=
      monoM ⟨by linarith, by linarith [hv.1]⟩ ⟨by linarith, by linarith [hu.1]⟩ (by linarith)
    have hnn : 0 ≤ cellD (mcell N n r) sminus (μ - v) := by
      rw [← cellD_zero (s := sminus) hm]
      exact monoM.monotoneOn ⟨le_rfl, by linarith [lo_lt_mean P]⟩ ⟨by linarith, by linarith [hv.1]⟩
        (by linarith)
    have := sqrt_lt_sqrt (by linarith) (show 2 * cellD (mcell N n r) sminus (μ - v) <
      2 * cellD (mcell N n r) sminus (μ - u) by linarith)
    linarith
  · -- u ≤ μ < v
    have hpos : 0 < cellD (mcell N n r) splus (v - μ) := by
      rw [← cellD_zero (s := splus) hm]
      exact monoP ⟨le_rfl, by linarith [mean_lt_hi P]⟩ ⟨by linarith, by linarith [hv.2]⟩ (by linarith)
    have := sqrt_pos.2 (show 0 < 2 * cellD (mcell N n r) splus (v - μ) by linarith)
    linarith [sqrt_nonneg (2 * cellD (mcell N n r) sminus (μ - u))]
  · exfalso; linarith
  · -- both > μ
    have : cellD (mcell N n r) splus (u - μ) < cellD (mcell N n r) splus (v - μ) :=
      monoP ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hv.2]⟩ (by linarith)
    have hnn : 0 ≤ cellD (mcell N n r) splus (u - μ) := by
      rw [← cellD_zero (s := splus) hm]
      exact monoP.monotoneOn ⟨le_rfl, by linarith [mean_lt_hi P]⟩ ⟨by linarith, by linarith [hu.2]⟩
        (by linarith)
    exact sqrt_lt_sqrt (by linarith) (by linarith)

/-! ## Lemma 2 -/

lemma lo_int (N n r : ℕ) : ∃ k : ℤ, (k : ℝ) = tableLo N n r := by
  unfold tableLo
  rcases max_choice 0 ((n:ℝ) + r - N) with h | h
  · exact ⟨0, by rw [h]; simp⟩
  · exact ⟨(n:ℤ) + r - N, by rw [h]; push_cast; ring⟩

lemma hi_int (n r : ℕ) : ∃ k : ℤ, (k : ℝ) = tableHi n r := by
  unfold tableHi
  rcases min_choice (n:ℝ) r with h | h
  · exact ⟨n, by rw [h]; simp⟩
  · exact ⟨r, by rw [h]; simp⟩

theorem lemma_2 : Lemma_2 := by
  intro N n r hv hyp y
  have P := Pos.of_valid hv
  have hlo := lo_lt_mean P
  have hhi := mean_lt_hi P
  have hGc := continuous_tableG P
  have hGm := tableG_strictMonoOn P
  obtain ⟨kl, hkl⟩ := lo_int N n r
  obtain ⟨kh, hkh⟩ := hi_int n r
  set lo := tableLo N n r
  set hi := tableHi n r
  set S := {j : ℤ | stdNormalCDF y ≤ hyperCDF N n r j} with hS
  have hlb : ∀ j ∈ S, (0:ℤ) ≤ j := by
    intro j hj; by_contra h
    have h1 : hyperCDF N n r j = 0 := hyperCDF_neg N n r (by omega)
    have h2 : stdNormalCDF y ≤ hyperCDF N n r j := hj
    rw [h1] at h2; linarith [stdNormalCDF_pos y]
  have hkhS : kh ∈ S := by
    show stdNormalCDF y ≤ hyperCDF N n r kh
    rw [hyperCDF_of_ge_hi hv (by rw [hkh])]; exact (stdNormalCDF_lt_one y).le
  have hne : S.Nonempty := ⟨kh, hkhS⟩
  have hbdd : BddBelow S := ⟨0, hlb⟩
  set a := quantile N n r y with ha
  have haS : a ∈ S := Int.csInf_mem hne hbdd
  have haF : stdNormalCDF y ≤ hyperCDF N n r a := haS
  have ha1 : hyperCDF N n r (a - 1) < stdNormalCDF y := by
    have haeq : a = sInf S := rfl
    have : a - 1 ∉ S := notMem_of_lt_csInf (by rw [← haeq]; omega) hbdd
    simpa [hS] using this
  have hakh : a ≤ kh := csInf_le hbdd hkhS
  have hakl : kl ≤ a := by
    by_contra h; push_neg at h
    have : (a:ℝ) < lo := by rw [← hkl]; exact_mod_cast h
    have := hyperCDF_of_lt_lo (N := N) (n := n) (r := r) hv.2.2.2.le this
    rw [this] at haF; linarith [stdNormalCDF_pos y]
  -- h(y) ≥ lo and h(y) ≤ hi in all cases
  set Sy := {u : ℝ | u ∈ Icc lo hi ∧ tableG N n r u ≤ y} with hSy
  have hbddy : BddAbove Sy := ⟨hi, fun u hu => hu.1.2⟩
  have hinv_lo : lo ≤ inv N n r y := by
    unfold inv
    split_ifs with h
    · exact le_rfl
    · exact le_csSup hbddy ⟨⟨le_rfl, by linarith⟩, not_lt.1 h⟩
  have hinv_hi : inv N n r y ≤ hi := by
    unfold inv
    split_ifs with h
    · linarith
    · exact csSup_le ⟨lo, ⟨le_rfl, by linarith⟩, not_lt.1 h⟩ (fun u hu => hu.1.2)
  suffices hboth : (a:ℝ) - 1 < inv N n r y ∧ inv N n r y < (a:ℝ) + 1 by
    rw [abs_lt]; constructor <;> linarith [hboth.1, hboth.2]
  constructor
  · -- h(y) > a - 1
    by_cases hfe : lo ≤ ((a - 1 : ℤ) : ℝ)
    · have hah : ((a - 1 : ℤ) : ℝ) < hi := by
        by_contra hc; push_neg at hc
        have := hyperCDF_of_ge_hi hv hc
        rw [this] at ha1; linarith [stdNormalCDF_le_one y]
      have hG := (hyp (a - 1) hfe hah.le).2
      have hGy : tableG N n r ((a - 1 : ℤ) : ℝ) < y := by
        by_contra hc; push_neg at hc
        have := stdNormalCDF_mono hc
        linarith
      -- not the clipped branch
      have hnot : ¬ y < tableG N n r lo := by
        intro hc
        have := hGm.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hfe, hah.le⟩ hfe
        linarith
      have hinv : inv N n r y = sSup Sy := by unfold inv; rw [if_neg hnot]
      -- continuity at a-1 gives a point of Sy beyond a-1
      have hcont := hGc.continuousAt (x := ((a - 1 : ℤ) : ℝ))
      obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hcont (y - tableG N n r ((a - 1 : ℤ) : ℝ))
        (by linarith)
      set u := min (((a - 1 : ℤ) : ℝ) + ε / 2) hi
      have hu1 : ((a - 1 : ℤ) : ℝ) < u := lt_min (by linarith) hah
      have hu2 : u ≤ ((a - 1 : ℤ) : ℝ) + ε / 2 := min_le_left _ _
      have huS : u ∈ Sy := by
        refine ⟨⟨by linarith, min_le_right _ _⟩, ?_⟩
        have hd : dist u ((a - 1 : ℤ) : ℝ) < ε := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
        have := hball hd
        rw [Real.dist_eq] at this
        have := (abs_lt.1 this).2
        linarith
      have : u ≤ inv N n r y := by rw [hinv]; exact le_csSup hbddy huS
      push_cast at hu1
      linarith
    · push_neg at hfe
      push_cast at hfe
      linarith
  · -- h(y) < a + 1
    by_cases hfe : ((a + 1 : ℤ) : ℝ) ≤ hi
    · have hal : lo < ((a + 1 : ℤ) : ℝ) := by
        have : (kl:ℝ) ≤ a := by exact_mod_cast hakl
        push_cast; linarith
      have hG := (hyp (a + 1) hal.le hfe).1
      have hya : stdNormalCDF y < stdNormalCDF (tableG N n r ((a + 1 : ℤ) : ℝ)) := by
        have : a + 1 - 1 = a := by ring
        rw [this] at hG; linarith
      have hGy : y < tableG N n r ((a + 1 : ℤ) : ℝ) := by
        by_contra hc; push_neg at hc
        have := stdNormalCDF_mono hc; linarith
      unfold inv
      split_ifs with hc
      · have : (kl:ℝ) ≤ a := by exact_mod_cast hakl
        linarith
      · have hcont := hGc.continuousAt (x := ((a + 1 : ℤ) : ℝ))
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (tableG N n r ((a + 1 : ℤ) : ℝ) - y)
          (by linarith)
        have hle : sSup Sy ≤ ((a + 1 : ℤ) : ℝ) - δ / 2 := by
          refine csSup_le ⟨lo, ⟨le_rfl, by linarith⟩, not_lt.1 hc⟩ (fun u hu => ?_)
          by_contra hcon; push_neg at hcon
          rcases le_or_gt u ((a + 1 : ℤ) : ℝ) with h' | h'
          · have hd : dist u ((a + 1 : ℤ) : ℝ) < δ := by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith
            have := hball hd
            rw [Real.dist_eq] at this
            have := (abs_lt.1 this).1
            linarith [hu.2]
          · have := hGm ⟨hal.le, hfe⟩ hu.1 h'
            linarith [hu.2]
        push_cast at hle
        linarith
    · push_neg at hfe
      have : (a:ℝ) ≤ kh := by exact_mod_cast hakh
      push_cast at hfe
      linarith

end LeanProofs.OCP.HypergeometricCoupling
