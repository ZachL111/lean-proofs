import LeanProofs.E142.PeriodicLifts.L5
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset MeasureTheory

/-- The trimmed alphabet `{x ∈ [0,ρ) : ‖M x‖ ≥ 1/d}`, written as a union of `M` intervals. -/
def trim (ρ : ℝ) (M d : ℕ) : Set ℝ :=
  ⋃ n : Fin M, Set.Ico 0 ρ ∩ Set.Icc (((n : ℕ) + 1 / (d : ℝ)) / M) (((n : ℕ) + 1 - 1 / (d : ℝ)) / M)

theorem trim_subset (ρ : ℝ) (M d : ℕ) : trim ρ M d ⊆ Set.Ico 0 ρ := by
  intro x hx
  simp only [trim, Set.mem_iUnion, Set.mem_inter_iff] at hx
  obtain ⟨_, h, _⟩ := hx; exact h

theorem isIntervalUnion_trim (ρ : ℝ) (M d : ℕ) : IsIntervalUnion M (trim ρ M d) :=
  ⟨fun n => Set.Ico 0 ρ ∩ Set.Icc (((n : ℕ) + 1 / (d : ℝ)) / M) (((n : ℕ) + 1 - 1 / (d : ℝ)) / M),
    fun _ => Set.ordConnected_Ico.inter Set.ordConnected_Icc, rfl⟩

theorem circNorm_of_mem_trim {ρ : ℝ} {M d : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ trim ρ M d) :
    1 / (d : ℝ) ≤ circNorm ((M : ℝ) * x) := by
  simp only [trim, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc] at hx
  obtain ⟨n, -, h1, h2⟩ := hx
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ hM'] at h1
  rw [le_div_iff₀ hM'] at h2
  have hd0 : 0 ≤ 1 / (d : ℝ) := by positivity
  unfold circNorm
  set z := round ((M : ℝ) * x)
  rcases le_or_gt z (n : ℤ) with hz | hz
  · have : (z : ℝ) ≤ (n : ℕ) := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : ((n : ℕ) : ℝ) + 1 ≤ z := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Trimming loses at most `4/d` in measure. -/
theorem volume_trim {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) :
    ρ - 4 / d ≤ (volume (trim ρ M d)).toReal := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set U : Set ℝ := ⋃ n ∈ range (M + 1), Set.Icc (((n : ℝ) - 1 / d) / M) (((n : ℝ) + 1 / d) / M) with hU
  have hcover : Set.Ico 0 ρ ⊆ trim ρ M d ∪ U := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨hxt, hxU⟩ := hcon
    have hx0 : 0 ≤ x := hx.1
    have hxM : (M : ℝ) * x < M := by nlinarith [hx.2]
    set n := ⌊(M : ℝ) * x⌋ with hn
    have hn0 : 0 ≤ n := Int.floor_nonneg.2 (by positivity)
    have hnM : n < M := by
      have := Int.floor_le ((M : ℝ) * x)
      have : (n : ℝ) < M := by linarith
      exact_mod_cast this
    have hfl := Int.floor_le ((M : ℝ) * x)
    have hfl2 := Int.lt_floor_add_one ((M : ℝ) * x)
    rw [← hn] at hfl hfl2
    rcases lt_or_ge ((M : ℝ) * x - n) (1 / d) with h1 | h1
    · apply hxU
      simp only [hU, Set.mem_iUnion, Set.mem_Icc, mem_range]
      refine ⟨n.toNat, by omega, ?_⟩
      rw [show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn0]
      constructor
      · rw [div_le_iff₀ hM']; have : 0 < 1 / (d : ℝ) := by positivity
        linarith
      · rw [le_div_iff₀ hM']; linarith
    · rcases le_or_gt ((M : ℝ) * x - n) (1 - 1 / d) with h2 | h2
      · apply hxt
        simp only [trim, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
        refine ⟨⟨n.toNat, by omega⟩, hx, ?_, ?_⟩
        · rw [show (((⟨n.toNat, by omega⟩ : Fin M) : ℕ) : ℝ) = (n : ℝ) by
            simp; exact_mod_cast Int.toNat_of_nonneg hn0, div_le_iff₀ hM']; linarith
        · rw [show (((⟨n.toNat, by omega⟩ : Fin M) : ℕ) : ℝ) = (n : ℝ) by
            simp; exact_mod_cast Int.toNat_of_nonneg hn0, le_div_iff₀ hM']; linarith
      · apply hxU
        simp only [hU, Set.mem_iUnion, Set.mem_Icc, mem_range]
        refine ⟨n.toNat + 1, by omega, ?_⟩
        rw [Nat.cast_add, Nat.cast_one,
          show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn0]
        constructor
        · rw [div_le_iff₀ hM']; linarith
        · rw [le_div_iff₀ hM']; have : 0 < 1 / (d : ℝ) := by positivity
          linarith
  have hUvol : volume U ≤ ENNReal.ofReal (4 / d) := by
    calc volume U ≤ ∑ n ∈ range (M + 1), volume (Set.Icc (((n : ℝ) - 1 / d) / M) (((n : ℝ) + 1 / d) / M)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _n ∈ range (M + 1), ENNReal.ofReal (2 / (d * M)) := by
          refine sum_congr rfl fun n _ => ?_
          rw [Real.volume_Icc]; congr 1; field_simp; ring
      _ = ENNReal.ofReal ((M + 1) * (2 / (d * M))) := by
          rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [← ENNReal.ofReal_natCast]; norm_num
      _ ≤ ENNReal.ofReal (4 / d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (4 : ℝ) / d = 2 * (2 / (d * M)) * M by field_simp; ring]
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
          have : (M : ℝ) + 1 ≤ 2 * M := by linarith
          have h2 : 0 ≤ 2 / ((d : ℝ) * M) := by positivity
          nlinarith
  have hfin : volume (trim ρ M d) ≠ ⊤ :=
    (measure_mono ((trim_subset ρ M d).trans Set.Ico_subset_Icc_self)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) |>.ne
  have h1 : ENNReal.ofReal ρ ≤ volume (trim ρ M d) + ENNReal.ofReal (4 / d) := by
    calc ENNReal.ofReal ρ = volume (Set.Ico 0 ρ) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ volume (trim ρ M d ∪ U) := measure_mono hcover
      _ ≤ volume (trim ρ M d) + volume U := measure_union_le _ _
      _ ≤ volume (trim ρ M d) + ENNReal.ofReal (4 / d) := by gcongr
  have h2 := ENNReal.toReal_mono (by simp [hfin]) h1
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hρ0,
    ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

/-- The class of a column: `⌊d^{3D} ∑_j x_j²⌋`. -/
noncomputable def clsSq (D : ℕ) {d : ℕ} (v : Fin d → ℝ) : ℕ := ⌊(d : ℝ) ^ (3 * D) * ∑ j, v j ^ 2⌋₊

theorem clsSq_bin {D d l : ℕ} (hd : 1 ≤ d) {v : Fin d → ℝ} (hv : clsSq D v = l) :
    (l : ℝ) * (d : ℝ) ^ (-(3 * D : ℝ)) ≤ ∑ j, v j ^ 2 ∧
      ∑ j, v j ^ 2 ≤ (l : ℝ) * (d : ℝ) ^ (-(3 * D : ℝ)) + (d : ℝ) ^ (-(3 * D : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (d : ℝ) ^ (3 * D) := by positivity
  have hneg : (d : ℝ) ^ (-(3 * D : ℝ)) = 1 / (d : ℝ) ^ (3 * D) := by
    rw [Real.rpow_neg hd'.le, ← Real.rpow_natCast]; push_cast; rw [one_div]
  have h0 : 0 ≤ (d : ℝ) ^ (3 * D) * ∑ j, v j ^ 2 := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((d : ℝ) ^ (3 * D) * ∑ j, v j ^ 2)
  unfold clsSq at hv
  rw [hv] at h1 h2
  rw [hneg]
  constructor
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos]; linarith
  · rw [← mul_div_assoc, mul_one, ← add_div, le_div_iff₀ hpos]; linarith

/-- The common shape of the two admissibility proofs: on the trimmed set, decompositions plus Lemma 5 give the
lift. -/
theorem admissible_of_decomp {D r k : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r) (hk : KDr D r ≤ k) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hdec : ∀ x : ℕ → ℝ, CircleDegLE k D x → (∀ i < k, 0 ≤ x i ∧ x i < ρ) → HasDecomposition k D r x) :
    AdmissibleWith k D (Mr D r) ρ := by
  have hMr : 1 ≤ Mr D r := Nat.one_le_iff_ne_zero.2 (by
    unfold Mr; exact pow_ne_zero _ (Nat.pos_iff_ne_zero.1 (Nat.pos_of_ne_zero (by
      rw [Ne, Finset.lcm_eq_zero_iff]; simp))))
  obtain ⟨d₀, hd₀⟩ := lemma_5 D r k hD hr hk
  have hk2 : 2 * D < k := by have := KDr_ge hD hr; unfold KDr at hk; omega
  refine ⟨hk2, hρ0, hMr, Mr D r, 4, (3 * D + 1 : ℕ), max d₀ 1, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := le_of_max_le_right hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  refine ⟨trim ρ (Mr D r) d, (trim_subset ρ _ d).trans (Set.Ico_subset_Ico le_rfl hρ1),
    isIntervalUnion_trim ρ _ d, volume_trim hρ0.le hρ1 hMr hd1, clsSq D, ?_, fun l => ?_⟩
  · intro v hv
    have hsum : ∑ j, v j ^ 2 ≤ d := by
      calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := sum_le_sum fun j _ => by
            have := (trim_subset ρ _ d) (hv j)
            nlinarith [this.1, this.2]
        _ = d := by simp
    have h0 : 0 ≤ (d : ℝ) ^ (3 * D) * ∑ j, v j ^ 2 := by positivity
    calc (clsSq D v : ℝ) ≤ (d : ℝ) ^ (3 * D) * ∑ j, v j ^ 2 := Nat.floor_le h0
      _ ≤ (d : ℝ) ^ (3 * D) * d := by gcongr
      _ = (d : ℝ) ^ ((3 * D + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_succ]
      _ ≤ 4 * (d : ℝ) ^ ((3 * D + 1 : ℕ) : ℝ) := le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro x hx hcirc j
    have hmem : ∀ i < k, ∀ j, x i j ∈ trim ρ (Mr D r) d := fun i hi j => (hx i hi).1 j
    have hcls : ∀ i < k, clsSq D (x i) = l := fun i hi => (hx i hi).2
    refine hd₀ d (le_of_max_le_left hd) x (fun i hi j => ?_) hcirc (fun j => ?_) (fun j => ?_) ?_ j
    · have := (trim_subset ρ _ d) (hmem i hi j)
      exact ⟨this.1, this.2.trans_le hρ1⟩
    · exact hdec _ (hcirc j) fun i hi => (trim_subset ρ _ d) (hmem i hi j)
    · exact circNorm_of_mem_trim hMr (hmem 0 (by omega) j)
    · exact ⟨(l : ℝ) * (d : ℝ) ^ (-(3 * D : ℝ)), fun i hi => clsSq_bin hd1 (hcls i hi)⟩

/-- **Theorem 6**, first assertion. -/
theorem theorem_6_main {D r k : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r) (hk : KDr D r ≤ k) :
    AdmissibleWith k D (Mr D r) ((r : ℝ) / ((r + 1) * 2 ^ (D - 1))) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine admissible_of_decomp hD hr hk (by positivity) ?_ fun x hx hb =>
    lemma_4a hD hr ((KDr_ge hD hr).trans hk) hx hb
  rw [div_le_one (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ (D - 1) := one_le_pow₀ (by norm_num)
  nlinarith

end LeanProofs.E142.PeriodicLifts
