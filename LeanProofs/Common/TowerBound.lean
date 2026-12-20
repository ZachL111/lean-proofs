import LeanProofs.Common.TowerCount

/-!
# Torus towers: the finite transfer inequality `N |S|^B ≤ (8 (BM + 1) Q²/c + 2) r₃(N)`

See `LeanProofs.Common.TowerCount` for the leaves. This is the counting step of signed-tower Section 6.
-/

namespace LeanProofs

open MeasureTheory
open scoped ENNReal

/-- The finite transfer (signed-tower Section 6, for fixed `N`, `B = h/d` blocks and odd `Q` with
`Q^{Bd} > N`). -/
theorem tower_count_bound {d : ℕ} {S : Set (Torus d)} (hS : MeasurableSet S) {F : Torus d → ℝ} {M c : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ S, |F x| ≤ M) (hc : 0 < c) {e : ℕ} (hH : HeightIneq S F c (2 ^ e))
    {B Q N : ℕ} (hQ : Odd Q) (hQ2 : 2 ≤ Q) (hN : N < Q ^ (B * d)) :
    (N : ℝ) * (volume S).toReal ^ B ≤ (8 * (B * M + 1) * Q ^ 2 / c + 2) * r 3 N := by
  classical
  set A : Set (Fin B → Torus d) := Set.univ.pi (fun _ => S) with hAdef
  have hA : MeasurableSet A := MeasurableSet.univ_pi (fun _ => hS)
  obtain ⟨θ, hθ⟩ := exists_translate_card_ge (volume : Measure (Fin B → Torus d)) hA (Finset.Icc 1 N)
    (towerEmb d Q B)
  set s := (Finset.Icc 1 N).filter (fun m => towerEmb d Q B m + θ ∈ A) with hsdef
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hD0 : 0 ≤ 8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2 := by positivity
  -- the averaging step in real numbers
  have hcardR : (N : ℝ) * (volume S).toReal ^ B ≤ s.card := by
    have h1 := ENNReal.toReal_mono (by simp) hθ
    rw [hAdef, volume_univ_pi, Nat.card_Icc, Nat.add_sub_cancel] at h1
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h1
  rcases s.eq_empty_or_nonempty with hs0 | hs
  · rw [hs0, Finset.card_empty, Nat.cast_zero] at hcardR
    exact hcardR.trans (by positivity)
  set H : ℕ → ℝ := fun m => ∑ b : Fin B, F ((towerEmb d Q B m + θ) b) with hHdef
  have memS : ∀ m ∈ s, ∀ b : Fin B, (towerEmb d Q B m + θ) b ∈ S := by
    intro m hm b
    have := (Finset.mem_filter.1 hm).2
    rw [hAdef, Set.mem_univ_pi] at this
    exact this b
  have hHb : ∀ m ∈ s, 0 - (B * M + 1) < H m ∧ H m < 0 + (B * M + 1) := by
    intro m hm
    have : |H m| ≤ B * M := by
      calc |H m| ≤ ∑ b : Fin B, |F ((towerEmb d Q B m + θ) b)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : Fin B, M := Finset.sum_le_sum fun b _ => hM _ (memS m hm b)
        _ = B * M := by simp
    rw [abs_le] at this
    constructor <;> linarith
  set η : ℝ := c / (4 * Q ^ 2) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨h, hbin⟩ := exists_bin_of_bounded s hs H 0 (B * M + 1) η hη hHb
  set T := s.filter (fun m => ⌊H m / η⌋ = h) with hTdef
  have hTsub : T ⊆ Finset.Icc 1 N := fun m hm =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).1
  have hfree : ThreeAPFree (T : Set ℕ) := by
    intro a ha b hb c' hc' habc
    by_contra hab
    have hac : a ≠ c' := fun h' => hab (by omega)
    have haT := Finset.mem_filter.1 ha
    have hbT := Finset.mem_filter.1 hb
    have hcT := Finset.mem_filter.1 hc'
    obtain ⟨b0, i0, hfar⟩ := exists_coord_far e hQ hQ2 hN (hTsub ha) (hTsub hc') hac θ
    -- the height defect is at least `c / Q²`
    have hsum : c * ∑ b : Fin B, ∑ i : Fin d,
        ‖(2 ^ e : ℕ) • ((towerEmb d Q B a + θ) b i - (towerEmb d Q B c' + θ) b i)‖ ^ 2 ≤
        H a + H c' - 2 * H b := by
      rw [Finset.mul_sum, hHdef]
      simp only
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun b' _ => ?_
      exact hH _ (memS a haT.1 b') _ (memS b hbT.1 b') _ (memS c' hcT.1 b') (towerEmb_prog habc θ b')
    have hlow : c * (1 / (Q : ℝ)) ^ 2 ≤ c * ∑ b : Fin B, ∑ i : Fin d,
        ‖(2 ^ e : ℕ) • ((towerEmb d Q B a + θ) b i - (towerEmb d Q B c' + θ) b i)‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      calc (1 / (Q : ℝ)) ^ 2
          ≤ ‖(2 ^ e : ℕ) • ((towerEmb d Q B a + θ) b0 i0 - (towerEmb d Q B c' + θ) b0 i0)‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (Q : ℝ)) hfar 2
        _ ≤ ∑ i : Fin d,
            ‖(2 ^ e : ℕ) • ((towerEmb d Q B a + θ) b0 i - (towerEmb d Q B c' + θ) b0 i)‖ ^ 2 :=
            Finset.single_le_sum (f := fun i => ‖(2 ^ e : ℕ) • ((towerEmb d Q B a + θ) b0 i -
              (towerEmb d Q B c' + θ) b0 i)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i0)
        _ ≤ _ := Finset.single_le_sum (f := fun b => ∑ i : Fin d,
              ‖(2 ^ e : ℕ) • ((towerEmb d Q B a + θ) b i - (towerEmb d Q B c' + θ) b i)‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b0)
    -- one bin: the defect is below `2η = c / (2Q²)`
    have fl : ∀ x, ⌊H x / η⌋ = h → (h : ℝ) ≤ H x / η ∧ H x / η < h + 1 := fun x hx =>
      ⟨by rw [← hx]; exact Int.floor_le _, by rw [← hx]; exact Int.lt_floor_add_one _⟩
    obtain ⟨a1, a2⟩ := fl a haT.2
    obtain ⟨b1, b2⟩ := fl b hbT.2
    obtain ⟨c1, c2⟩ := fl c' hcT.2
    have hup : (H a + H c' - 2 * H b) / η < 2 := by
      rw [sub_div, add_div, mul_div_assoc]; linarith
    rw [div_lt_iff₀ hη] at hup
    have : c * (1 / (Q : ℝ)) ^ 2 = 4 * η := by rw [hηdef]; field_simp
    linarith
  have hTr : (T.card : ℝ) ≤ r 3 N := by
    exact_mod_cast card_le_r hTsub (isAPOfLengthFree_three_iff_threeAPFree.2 hfree)
  have e2 : 2 * (B * M + 1) / η + 2 = 8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2 := by
    rw [hηdef]; field_simp; ring
  rw [e2] at hbin
  calc (N : ℝ) * (volume S).toReal ^ B ≤ s.card := hcardR
    _ ≤ _ := hbin
    _ ≤ _ := mul_le_mul_of_nonneg_left hTr hD0

end LeanProofs
