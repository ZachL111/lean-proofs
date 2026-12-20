import LeanProofs.OCP.HypergeometricCoupling.Table

/-!
# Lemma 3: `σ z - z²/4 ≤ |h(y) - μ| ≤ σ z + κ z²/6`
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set LeanProofs

variable {m s : Fin 4 → ℝ}

lemma cellD1_pos (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) {T : ℝ} (hT : ∀ i, 0 ≤ m i + s i * T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < cellD1 m s t := by
  have hpos' := fun t (ht : t ∈ Ico (0:ℝ) T) => cell_pos hm hs hT ht.1 ht.2
  have hsm : StrictMonoOn (cellD1 m s) (Ico 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 T) (continuousOn_cellD1 hm hpos')
    rw [interior_Ico]
    intro x hx
    rw [(hasDerivAt_cellD1 hm hs (hpos' x ⟨hx.1.le, hx.2⟩)).deriv]
    unfold cellD2
    exact Finset.sum_pos (fun i _ => one_div_pos.2 (hpos' x ⟨hx.1.le, hx.2⟩ i)) Finset.univ_nonempty
  have := hsm ⟨le_rfl, ht.1.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rwa [cellD1_zero hm] at this

lemma cellD_strictMonoOn (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) (hs0 : ∑ i, s i = 0) {T : ℝ}
    (hT : ∀ i, 0 ≤ m i + s i * T) : StrictMonoOn (cellD m s) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 T) (continuous_cellD m s).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(hasDerivAt_cellD hm hs hs0 (cell_pos hm hs hT hx.1.le hx.2)).deriv]
  exact cellD1_pos hm hs hT hx

lemma sqrt_two_mul_le {D z : ℝ} (hz : 0 ≤ z) (h : D ≤ z ^ 2 / 2) : √(2 * D) ≤ z := by
  calc √(2 * D) ≤ √(z ^ 2) := sqrt_le_sqrt (by linarith)
    _ = z := sqrt_sq hz

lemma lt_sqrt_two_mul {D z : ℝ} (hz : 0 ≤ z) (h : z ^ 2 / 2 < D) : z < √(2 * D) := by
  calc z = √(z ^ 2) := (sqrt_sq hz).symm
    _ < √(2 * D) := sqrt_lt_sqrt (sq_nonneg z) (by linarith)

lemma le_sqrt_two_mul {D z : ℝ} (hz : 0 ≤ z) (h : z ^ 2 / 2 ≤ D) : z ≤ √(2 * D) := by
  calc z = √(z ^ 2) := (sqrt_sq hz).symm
    _ ≤ √(2 * D) := sqrt_le_sqrt (by linarith)

lemma sqrt_two_mul_lt {D z : ℝ} (hz : 0 ≤ z) (hD : 0 ≤ D) (h : D < z ^ 2 / 2) : √(2 * D) < z := by
  calc √(2 * D) < √(z ^ 2) := sqrt_lt_sqrt (by linarith) (by linarith)
    _ = z := sqrt_sq hz

variable {N n r : ℕ}

lemma tableG_plus (h : Pos N n r) {t : ℝ} (ht : 0 ≤ t) :
    tableG N n r (tableMean N n r + t) = √(2 * cellD (mcell N n r) splus t) := by
  unfold tableG; rw [if_neg (by linarith), tableD_plus h]

lemma tableG_minus (h : Pos N n r) {t : ℝ} (ht : 0 < t) :
    tableG N n r (tableMean N n r - t) = -√(2 * cellD (mcell N n r) sminus t) := by
  unfold tableG; rw [if_pos (by linarith), tableD_minus h]

/-- The `w`-quadratic bound used in both directions: `σ z - z²/4 ≤ t'` with `t' = σ z' - z'²/4`,
`z' = min z (2σ)`, and `0 ≤ t' ≤ σ²`. -/
lemma tprime_facts {σ z : ℝ} (hσ : 0 < σ) (hz : 0 ≤ z) :
    let z' := min z (2 * σ)
    0 ≤ z' ∧ z' ≤ 2 * σ ∧ z' ≤ z ∧ σ * z - z ^ 2 / 4 ≤ σ * z' - z' ^ 2 / 4 ∧
      0 ≤ σ * z' - z' ^ 2 / 4 ∧ σ * z' - z' ^ 2 / 4 ≤ σ ^ 2 := by
  intro z'
  have h1 : 0 ≤ z' := le_min hz (by linarith)
  have h2 : z' ≤ 2 * σ := min_le_right _ _
  have h3 : z' ≤ z := min_le_left _ _
  refine ⟨h1, h2, h3, ?_, by nlinarith, by nlinarith [sq_nonneg (z' - 2 * σ)]⟩
  rcases min_choice z (2 * σ) with h | h
  · simp only [z', h, le_refl]
  · simp only [z', h]; nlinarith [sq_nonneg (z - 2 * σ)]

theorem lemma_3 : Lemma_3 := by
  intro N n r hv y
  have P := Pos.of_valid hv
  have hm := mcell_pos P
  have hσ := sigma_pos P
  have h1 := sigma_sum_inv P
  have hκ : 0 ≤ kappa N n r := kappa_nonneg
  have hlo := lo_lt_mean P
  have hhi := mean_lt_hi P
  have hTp := hi_cells P
  have hTm := lo_cells P
  have hσp := sigma_sq_le_hi P
  have hσm := sigma_sq_le_lo P
  have hDp0 : cellD (mcell N n r) splus 0 = 0 := cellD_zero hm
  have hDm0 : cellD (mcell N n r) sminus 0 = 0 := cellD_zero hm
  have monoP := cellD_strictMonoOn hm splus_sq splus_sum hTp
  have monoM := cellD_strictMonoOn hm sminus_sq sminus_sum hTm
  have upP := fun {z : ℝ} (hz : 0 ≤ z)
    (hzT : sigma N n r * z + kappa N n r * z ^ 2 / 6 ≤ tableHi n r - tableMean N n r) =>
    sq_half_le_cellD hm splus_sq splus_sum hσ hκ h1 (sigma_sum_sq P splus (Or.inl rfl)) hTp hz hzT
  have upM := fun {z : ℝ} (hz : 0 ≤ z)
    (hzT : sigma N n r * z + kappa N n r * z ^ 2 / 6 ≤ tableMean N n r - tableLo N n r) =>
    sq_half_le_cellD hm sminus_sq sminus_sum hσ hκ h1 (sigma_sum_sq P sminus (Or.inr rfl)) hTm hz hzT
  have loP := fun {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2 * sigma N n r) =>
    cellD_le_sq_half hm splus_sq splus_sum hσ h1 hw hw2
  have loM := fun {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2 * sigma N n r) =>
    cellD_le_sq_half hm sminus_sq sminus_sum hσ h1 hw hw2
  have DmNN : ∀ t ∈ Icc 0 (tableMean N n r - tableLo N n r), 0 ≤ cellD (mcell N n r) sminus t :=
    fun t ht => by rw [← hDm0]; exact monoM.monotoneOn ⟨le_rfl, by linarith⟩ ht ht.1
  have Gplus := fun {t : ℝ} (ht : 0 ≤ t) => tableG_plus P ht
  have Gminus := fun {t : ℝ} (ht : 0 < t) => tableG_minus P ht
  have Gnn : ∀ u, tableMean N n r ≤ u → 0 ≤ tableG N n r u := by
    intro u hu
    have := Gplus (t := u - tableMean N n r) (by linarith)
    rw [show tableMean N n r + (u - tableMean N n r) = u by ring] at this
    rw [this]; exact sqrt_nonneg _
  have Glo : tableG N n r (tableLo N n r) =
      -√(2 * cellD (mcell N n r) sminus (tableMean N n r - tableLo N n r)) := by
    have := Gminus (t := tableMean N n r - tableLo N n r) (by linarith)
    rwa [show tableMean N n r - (tableMean N n r - tableLo N n r) = tableLo N n r by ring] at this
  have Gmu : tableG N n r (tableMean N n r) = 0 := by
    have := Gplus (t := 0) le_rfl; rw [add_zero, hDp0] at this; rw [this]; simp
  set μ := tableMean N n r with hμ
  set σ := sigma N n r with hσdef
  set κ := kappa N n r with hκdef
  set lo := tableLo N n r
  set hi := tableHi n r
  set Dp := cellD (mcell N n r) splus
  set Dm := cellD (mcell N n r) sminus
  set S := {u : ℝ | u ∈ Icc lo hi ∧ tableG N n r u ≤ y} with hS
  have hbdd : BddAbove S := ⟨hi, fun u hu => hu.1.2⟩
  obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := tprime_facts hσ (abs_nonneg y)
  set z' := min |y| (2 * σ)
  set t' := σ * z' - z' ^ 2 / 4
  set tstar := σ * |y| + κ * |y| ^ 2 / 6
  have htstar0 : 0 ≤ tstar := by positivity
  rcases le_or_gt 0 y with hy | hy
  · -- y ≥ 0
    have hya : |y| = y := abs_of_nonneg hy
    have hGlo : ¬ y < tableG N n r lo := by
      rw [Glo]; push_neg; linarith [sqrt_nonneg (2 * Dm (μ - lo))]
    have hinv : inv N n r y = sSup S := by unfold inv; rw [if_neg hGlo]
    have hμS : μ ∈ S := ⟨⟨hlo.le, hhi.le⟩, by rw [Gmu]; exact hy⟩
    have hge : μ ≤ inv N n r y := by rw [hinv]; exact le_csSup hbdd hμS
    rw [abs_of_nonneg (show 0 ≤ inv N n r y - μ by linarith)]
    constructor
    · -- lower bound: μ + t' ∈ S
      have hmem : μ + t' ∈ S := by
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [Gplus hz5]
        exact (sqrt_two_mul_le hz1 (loP hz1 hz2)).trans (by rw [← hya]; exact hz3)
      have : μ + t' ≤ inv N n r y := by rw [hinv]; exact le_csSup hbdd hmem
      linarith
    · -- upper bound
      suffices hsup : sSup S ≤ μ + tstar by rw [hinv]; linarith
      refine csSup_le ⟨μ, hμS⟩ (fun u hu => ?_)
      by_contra hcon
      push_neg at hcon
      have hu1 : u ≤ hi := hu.1.2
      have htT : tstar ≤ hi - μ := by linarith
      have hup := upP (abs_nonneg y) htT
      have hlt : Dp tstar < Dp (u - μ) :=
        monoP ⟨htstar0, htT⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hGu := Gplus (t := u - μ) (by linarith)
      rw [show μ + (u - μ) = u by ring] at hGu
      have : y < tableG N n r u := by
        rw [hGu, ← hya]; exact lt_sqrt_two_mul (abs_nonneg y) (by linarith)
      linarith [hu.2]
  · -- y < 0
    have hya : |y| = -y := abs_of_neg hy
    have hz0 : 0 < |y| := by rw [hya]; linarith
    have htstar : 0 < tstar := by positivity
    have hneg : ∀ u ∈ S, u < μ := by
      intro u hu; by_contra h; push_neg at h
      have := Gnn u h; linarith [hu.2]
    by_cases hGlo : y < tableG N n r lo
    · have hinv : inv N n r y = lo := by unfold inv; rw [if_pos hGlo]
      rw [hinv, abs_of_neg (show lo - μ < 0 by linarith), neg_sub]
      constructor
      · linarith
      · by_contra hcon
        push_neg at hcon
        have hup := upM (abs_nonneg y) hcon.le
        have hle : Dm tstar ≤ Dm (μ - lo) :=
          monoM.monotoneOn ⟨htstar0, hcon.le⟩ ⟨by linarith, le_rfl⟩ hcon.le
        have : tableG N n r lo ≤ y := by
          rw [Glo]
          have := le_sqrt_two_mul (abs_nonneg y) (hup.trans hle)
          linarith
        linarith
    · push_neg at hGlo
      have hinv : inv N n r y = sSup S := by unfold inv; rw [if_neg (not_lt.2 hGlo)]
      have hloS : lo ∈ S := ⟨⟨le_rfl, by linarith⟩, hGlo⟩
      have hle : inv N n r y ≤ μ := by
        rw [hinv]; exact csSup_le ⟨lo, hloS⟩ (fun u hu => (hneg u hu).le)
      rw [abs_of_nonpos (show inv N n r y - μ ≤ 0 by linarith), neg_sub]
      constructor
      · -- every u ∈ S satisfies u ≤ μ - t'
        have : inv N n r y ≤ μ - t' := by
          rw [hinv]
          refine csSup_le ⟨lo, hloS⟩ (fun u hu => ?_)
          by_contra hcon
          push_neg at hcon
          have hu' := hneg u hu
          have hτ : 0 < μ - u := by linarith
          have htp : t' ≤ μ - lo := by linarith
          have hlt : Dm (μ - u) < Dm t' :=
            monoM ⟨hτ.le, by linarith [hu.1.1]⟩ ⟨hz5, htp⟩ (by linarith)
          have hD := loM hz1 hz2
          have hGu := Gminus hτ
          rw [show μ - (μ - u) = u by ring] at hGu
          have hDnn := DmNN (μ - u) ⟨hτ.le, by linarith [hu.1.1]⟩
          have : √(2 * Dm (μ - u)) < |y| := by
            apply sqrt_two_mul_lt (abs_nonneg y) hDnn
            have : z' ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ hz1 hz3 2
            linarith
          have : y < tableG N n r u := by rw [hGu, hya] at *; linarith
          linarith [hu.2]
        linarith
      · -- μ - tstar ≤ h
        rcases le_or_gt tstar (μ - lo) with ht | ht
        · have hmem : μ - tstar ∈ S := by
            refine ⟨⟨by linarith, by linarith⟩, ?_⟩
            rw [Gminus htstar]
            have h' := le_sqrt_two_mul (abs_nonneg y) (upM (abs_nonneg y) ht)
            change |y| ≤ √(2 * Dm tstar) at h'
            linarith
          have : μ - tstar ≤ inv N n r y := by rw [hinv]; exact le_csSup hbdd hmem
          linarith
        · have : lo ≤ inv N n r y := by rw [hinv]; exact le_csSup hbdd hloS
          linarith

end LeanProofs.OCP.HypergeometricCoupling
