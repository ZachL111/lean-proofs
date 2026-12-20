import LeanProofs.E142.RepeatedSmoothing.SiftSelect
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# repeated-smoothing, Lemma 3 (consecutive moments, lines 275-325 of `main.tex`)

`sift_core` builds the two normalised laws at the selected shift tuple and proves eq. (8) by Jensen for the
reciprocal; `lemma_3 : Lemma_3` instantiates it at `S = V_*`, `T = V_+` and converts the point bounds into the
costs (7). `M_k > 0` is proved without `|V_+| ≤ 2|V|` (`siftMoment_pos_of_support`), so Lemma 3 holds for
every real `L` (no threshold), as stated.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The analytic content of Lemma 3 (lines 289-325) for arbitrary nonempty `S = V_*`, `T = V_+`: densities
`X` on `S`, `Y` on `T` with point probabilities at most `4e^{pa}/(M_p|S|)`, `4e^{pa_h}/(M_p|T|)` and
`β 𝔼 (f*Y)(h*X) ≥ M_p/(4 M_{p-1})`. -/
theorem sift_core {S T : Finset G} (hS : S.Nonempty) (hT : T.Nonempty) {β a aₕ : ℝ} {f h : G → ℝ}
    (hβ : 0 < β) (hf : IsSubdensity f) (hh : IsSubdensity h)
    (hfa : ∀ x, β * f x ≤ Real.exp a) (hha : ∀ x, β * h x ≤ Real.exp aₕ) {p : ℕ} (hp : 1 ≤ p)
    (hMp : 0 < siftMoment (corr (mu S) (mu T)) (siftJ β f h) p)
    (hMq : 0 < siftMoment (corr (mu S) (mu T)) (siftJ β f h) (p - 1)) :
    ∃ X Y : G → ℝ, IsDensity X ∧ IsDensity Y ∧ (∀ x, X x ≠ 0 → x ∈ S) ∧ (∀ y, Y y ≠ 0 → y ∈ T) ∧
      (∀ x, X x / (Fintype.card G : ℝ) ≤
        4 * Real.exp (p * a) / (siftMoment (corr (mu S) (mu T)) (siftJ β f h) p * S.card)) ∧
      (∀ y, Y y / (Fintype.card G : ℝ) ≤
        4 * Real.exp (p * aₕ) / (siftMoment (corr (mu S) (mu T)) (siftJ β f h) p * T.card)) ∧
      siftMoment (corr (mu S) (mu T)) (siftJ β f h) p /
          (4 * siftMoment (corr (mu S) (mu T)) (siftJ β f h) (p - 1)) ≤
        β * 𝔼 x, conv f Y x * conv h X x := by
  classical
  obtain ⟨ζ, hs1p, hs2p, h1, h2, h3⟩ := exists_good_shift hS hT hβ hf hh hfa hha hp hMp hMq
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  set J := siftJ β f h with hJdef
  set Mp := siftMoment (corr (mu S) (mu T)) J p with hMpdef
  set Mq := siftMoment (corr (mu S) (mu T)) J (p - 1) with hMqdef
  set W1 : G → ℝ := fun x => shiftWeight β a f ζ x with hW1def
  set W2 : G → ℝ := fun y => shiftWeight β aₕ h ζ y with hW2def
  set s1 := ∑ x ∈ S, W1 x with hs1def
  set s2 := ∑ y ∈ T, W2 y with hs2def
  have hN : 0 < N := card_pos_real
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hJ0 : ∀ z, 0 ≤ J z := siftJ_nonneg hβ.le hf.1 hh.1
  have hW1 : ∀ x, 0 ≤ W1 x := fun x => shiftWeight_nonneg hβ.le hf.1 ζ x
  have hW2 : ∀ y, 0 ≤ W2 y := fun y => shiftWeight_nonneg hβ.le hh.1 ζ y
  have hW1le : ∀ x, W1 x ≤ 1 := fun x => shiftWeight_le_one hβ.le hf.1 hfa ζ x
  have hW2le : ∀ y, W2 y ≤ 1 := fun y => shiftWeight_le_one hβ.le hh.1 hha ζ y
  set X : G → ℝ := fun x => if x ∈ S then N * W1 x / s1 else 0 with hXdef
  set Y : G → ℝ := fun y => if y ∈ T then N * W2 y / s2 else 0 with hYdef
  have hX0 : ∀ x, 0 ≤ X x := fun x => by
    simp only [hXdef]; split_ifs
    · exact div_nonneg (mul_nonneg hN.le (hW1 x)) hs1p.le
    · exact le_rfl
  have hY0 : ∀ y, 0 ≤ Y y := fun y => by
    simp only [hYdef]; split_ifs
    · exact div_nonneg (mul_nonneg hN.le (hW2 y)) hs2p.le
    · exact le_rfl
  have hXd : IsDensity X := by
    refine ⟨hX0, ?_⟩
    rw [Fintype.expect_eq_sum_div_card]
    simp only [hXdef]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← Finset.mul_sum, ← hs1def, ← hNdef]
    field_simp
  have hYd : IsDensity Y := by
    refine ⟨hY0, ?_⟩
    rw [Fintype.expect_eq_sum_div_card]
    simp only [hYdef]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← Finset.mul_sum, ← hs2def, ← hNdef]
    field_simp
  -- `e^{pa} e^{-a p} = 1`
  have hexp1 : Real.exp (p * a) * Real.exp (-a) ^ p = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  have hexp2 : Real.exp (p * aₕ) * Real.exp (-aₕ) ^ p = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  refine ⟨X, Y, hXd, hYd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; by_contra hS'; exact hx (by simp only [hXdef, if_neg hS'])
  · intro y hy; by_contra hT'; exact hy (by simp only [hYdef, if_neg hT'])
  · intro x
    by_cases hx : x ∈ S
    · simp only [hXdef, if_pos hx]
      rw [show N * W1 x / s1 / N = W1 x / s1 by field_simp]
      rw [div_le_div_iff₀ hs1p (by positivity)]
      -- `W_1 ≤ 1` and `|S| M_p ≤ 4 e^{pa} s_1`
      have h1' : (S.card : ℝ) * Mp ≤ 4 * Real.exp (p * a) * s1 := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (p * a)).le
        calc (S.card : ℝ) * Mp = Real.exp (p * a) * ((S.card : ℝ) * Mp * Real.exp (-a) ^ p) := by
              rw [show Real.exp (p * a) * ((S.card : ℝ) * Mp * Real.exp (-a) ^ p) =
                (S.card : ℝ) * Mp * (Real.exp (p * a) * Real.exp (-a) ^ p) by ring, hexp1, mul_one]
          _ ≤ Real.exp (p * a) * (4 * s1) := this
          _ = 4 * Real.exp (p * a) * s1 := by ring
      calc W1 x * (Mp * S.card) ≤ 1 * (Mp * S.card) :=
            mul_le_mul_of_nonneg_right (hW1le x) (by positivity)
        _ ≤ 4 * Real.exp (p * a) * s1 := by linarith
    · simp only [hXdef, if_neg hx, zero_div]; positivity
  · intro y
    by_cases hy : y ∈ T
    · simp only [hYdef, if_pos hy]
      rw [show N * W2 y / s2 / N = W2 y / s2 by field_simp]
      rw [div_le_div_iff₀ hs2p (by positivity)]
      have h2' : (T.card : ℝ) * Mp ≤ 4 * Real.exp (p * aₕ) * s2 := by
        have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (p * aₕ)).le
        calc (T.card : ℝ) * Mp = Real.exp (p * aₕ) * ((T.card : ℝ) * Mp * Real.exp (-aₕ) ^ p) := by
              rw [show Real.exp (p * aₕ) * ((T.card : ℝ) * Mp * Real.exp (-aₕ) ^ p) =
                (T.card : ℝ) * Mp * (Real.exp (p * aₕ) * Real.exp (-aₕ) ^ p) by ring, hexp2, mul_one]
          _ ≤ Real.exp (p * aₕ) * (4 * s2) := this
          _ = 4 * Real.exp (p * aₕ) * s2 := by ring
      calc W2 y * (Mp * T.card) ≤ 1 * (Mp * T.card) :=
            mul_le_mul_of_nonneg_right (hW2le y) (by positivity)
        _ ≤ 4 * Real.exp (p * aₕ) * s2 := by linarith
    · simp only [hYdef, if_neg hy, zero_div]; positivity
  · -- the pair average
    rw [expect_conv_mul_conv]
    have hsum : 𝔼 x, 𝔼 y, X x * Y y * J (y - x) =
        ∑ xy ∈ S ×ˢ T, W1 xy.1 * W2 xy.2 / (s1 * s2) * J (xy.2 - xy.1) := by
      rw [Finset.sum_product]
      simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div, div_div]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx =>
        Finset.sum_eq_zero fun y _ => by simp only [hXdef, if_neg hx, zero_mul, zero_div])]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun y _ hy => by
        simp only [hYdef, if_neg hy, mul_zero, zero_mul, zero_div])]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [hXdef, hYdef, if_pos hx, if_pos hy]
      rw [← hNdef]
      field_simp
    rw [hsum]
    have hπ1 : ∑ xy ∈ S ×ˢ T, W1 xy.1 * W2 xy.2 / (s1 * s2) = 1 := by
      rw [← Finset.sum_div, Finset.sum_product, ← Finset.sum_mul_sum, ← hs1def, ← hs2def]
      exact div_self (by positivity)
    have hpos : ∀ xy ∈ S ×ˢ T, 0 < W1 xy.1 * W2 xy.2 / (s1 * s2) → 0 < J (xy.2 - xy.1) := by
      intro xy _ hxy
      have hW : 0 < W1 xy.1 * W2 xy.2 := (div_pos_iff_of_pos_right (by positivity)).1 hxy
      have hle : W1 xy.1 * W2 xy.2 ≤ ∑ ζ' : Fin p → G,
          shiftWeight β a f ζ' xy.1 * shiftWeight β aₕ h ζ' xy.2 :=
        Finset.single_le_sum (f := fun ζ' => shiftWeight β a f ζ' xy.1 * shiftWeight β aₕ h ζ' xy.2)
          (fun ζ' _ => mul_nonneg (shiftWeight_nonneg hβ.le hf.1 ζ' _)
            (shiftWeight_nonneg hβ.le hh.1 ζ' _)) (Finset.mem_univ ζ)
      rw [sum_shiftWeight_mul] at hle
      rcases (hJ0 (xy.2 - xy.1)).eq_or_lt with h0 | h0
      · exfalso
        rw [← hJdef, ← h0, mul_zero, zero_pow (by omega)] at hle
        linarith
      · exact h0
    have hR : ∑ xy ∈ S ×ˢ T, W1 xy.1 * W2 xy.2 / (s1 * s2) / J (xy.2 - xy.1) ≤ 4 * Mq / Mp := by
      rw [Finset.sum_product]
      calc ∑ x ∈ S, ∑ y ∈ T, W1 x * W2 y / (s1 * s2) / J (y - x)
          = ∑ x ∈ S, ∑ y ∈ T, W1 x * W2 y / (s1 * s2 * J (y - x)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [div_div]
        _ ≤ 4 * Mq / Mp := h3
    have hc : 0 < 4 * Mq / Mp := by positivity
    have key := one_div_le_sum_mul (S ×ˢ T) (fun xy => W1 xy.1 * W2 xy.2 / (s1 * s2))
      (fun xy => J (xy.2 - xy.1))
      (fun xy _ => div_nonneg (mul_nonneg (hW1 _) (hW2 _)) (by positivity)) hπ1 hpos hc hR
    calc Mp / (4 * Mq) = 1 / (4 * Mq / Mp) := by field_simp
      _ ≤ _ := key

/-- `M_k > 0` for every `k` (line 270), from one point `z ∈ supp q` with `J(z) > 0`, where `ρ(z) = 1/β_{V_+}`.
This route does not need `|V_+| ≤ 2|V|`. -/
theorem siftMoment_pos_of_support {S T : Finset G} (hS : S.Nonempty) {q J : G → ℝ}
    (hq0 : ∀ z, 0 ≤ q z) (hsupp : ∀ z, q z ≠ 0 → ∀ x ∈ S, x + z ∈ T) (hJ : ∀ z, 0 ≤ J z)
    (hqJ : 0 < 𝔼 z, q z * J z) (k : ℕ) : 0 < siftMoment (corr (mu S) (mu T)) J k := by
  obtain ⟨z, -, hz⟩ := Finset.exists_lt_of_lt_expect Finset.univ_nonempty hqJ
  have hqz : q z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz; exact lt_irrefl _ hz
  have hJz : 0 < J z := pos_of_mul_pos_right hz (hq0 z)
  obtain ⟨x0, hx0⟩ := hS
  have hTne : T.Nonempty := ⟨x0 + z, hsupp z hqz x0 hx0⟩
  have hw : corr (mu S) (mu T) z = (beta T)⁻¹ := corr_mu_of_add_mem ⟨x0, hx0⟩ z (hsupp z hqz)
  unfold siftMoment
  refine Finset.expect_pos' (fun y _ => mul_nonneg (corr_nonneg (mu_nonneg _) (mu_nonneg _) y)
    (pow_nonneg (hJ y) k)) ⟨z, Finset.mem_univ _, ?_⟩
  rw [hw]; exact mul_pos (inv_pos.2 (beta_pos hTne)) (pow_pos hJz k)

/-- `M_p ≤ e^{pc}` when `J ≤ e^c` and the weight is a density (line 321: the costs are at least `log 4`). -/
theorem siftMoment_le_exp {w J : G → ℝ} (hw : ∀ z, 0 ≤ w z) (hw1 : 𝔼 z, w z = 1) (hJ : ∀ z, 0 ≤ J z)
    {c : ℝ} (hJc : ∀ z, J z ≤ Real.exp c) (p : ℕ) : siftMoment w J p ≤ Real.exp (p * c) := by
  unfold siftMoment
  calc 𝔼 z, w z * J z ^ p ≤ 𝔼 z, w z * Real.exp c ^ p :=
        Finset.expect_le_expect fun z _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hJ z) (hJc z) p) (hw z)
    _ = Real.exp (p * c) := by rw [← Finset.expect_mul, hw1, one_mul, ← Real.exp_nat_mul]

theorem one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- **Lemma 3** of repeated-smoothing (consecutive moments, lines 275-325). -/
theorem lemma_3 : Lemma_3 := by
  intro G _ _ _ L Γ ρ hpres hreg q m ι hq hqc hm hι β a aₕ b f h hβ hβ1 hf hh hfa hha hb s hs1 hs2
    hsreg p hp
  classical
  have hρ : 0 ≤ ρ := hpres.2.1.le
  have hs0 : 0 ≤ s := le_trans (by have := omega_nonneg Γ.card L; linarith) hs1
  have hSne : (bohr Γ (s * ρ)).Nonempty := bohr_nonempty Γ (mul_nonneg hs0 hρ)
  have hTne : (hostPlus Γ ρ L ι).Nonempty := hostPlus_nonempty hρ
  have hsupp : ∀ z, q z ≠ 0 → ∀ x ∈ bohr Γ (s * ρ), x + z ∈ hostPlus Γ ρ L ι :=
    fun z hz x hx => add_mem_hostPlus hρ hs2 hx (hqc.1 z hz)
  have hJ := siftJ_nonneg hβ.le hf.1 hh.1
  have hqJ : 0 < 𝔼 z, q z * siftJ β f h z := by
    rw [expect_mul_siftJ]; exact lt_of_lt_of_le (Real.exp_pos b) hb
  have hMpos : ∀ k, 0 < siftMoment (siftWeight Γ ρ L ι s) (siftJ β f h) k :=
    fun k => siftMoment_pos_of_support hSne hq.1 hsupp hJ hqJ k
  have hw0 : ∀ z, 0 ≤ siftWeight Γ ρ L ι s z := corr_nonneg (mu_nonneg _) (mu_nonneg _)
  have hw1 : 𝔼 z, siftWeight Γ ρ L ι s z = 1 := by
    rw [siftWeight, expect_corr, expect_mu hSne, expect_mu hTne, one_mul]
  obtain ⟨X, Y, hX, hY, hXs, hYs, hXb, hYb, hpair⟩ :=
    sift_core hSne hTne hβ hf hh hfa hha hp (hMpos p) (hMpos (p - 1))
  set Mp := siftMoment (siftWeight Γ ρ L ι s) (siftJ β f h) p with hMpdef
  set Mq := siftMoment (siftWeight Γ ρ L ι s) (siftJ β f h) (p - 1) with hMqdef
  have hN : (0 : ℝ) < Fintype.card G := card_pos_real
  have hV : (0 : ℝ) < (bohr Γ ρ).card := by exact_mod_cast (bohr_nonempty Γ hρ).card_pos
  have hVT : ((bohr Γ ρ).card : ℝ) ≤ (hostPlus Γ ρ L ι).card := by
    exact_mod_cast Finset.card_le_card (bohr_subset_hostPlus Γ hρ)
  have hSc : (0 : ℝ) < (bohr Γ (s * ρ)).card := by exact_mod_cast hSne.card_pos
  have hcost : ∀ c : ℝ, Real.exp (Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p +
      p * (c - b)) = 4 * Real.exp (p * c) / Mp := by
    intro c
    unfold siftA
    rw [← hMpdef, show Real.log 4 + (p * b - Real.log Mp) + p * (c - b) =
      Real.log 4 + p * c - Real.log Mp by ring, Real.exp_sub, Real.exp_add,
      Real.exp_log (by norm_num), Real.exp_log (hMpos p)]
  have hlow : ∀ c : ℝ, (∀ z, siftJ β f h z ≤ Real.exp c) →
      Real.log 4 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (c - b) := by
    intro c hc
    have h1 := siftMoment_le_exp hw0 hw1 hJ hc p
    have h2 : Real.log Mp ≤ p * c := by
      rw [← Real.log_exp (p * c)]; exact Real.log_le_log (hMpos p) h1
    unfold siftA; rw [← hMpdef]; nlinarith
  have hXlow := hlow a (siftJ_le_left hfa hh)
  have hYlow := hlow aₕ (siftJ_le_right hha hf)
  refine ⟨X, Y, hX, hY, ⟨fun x hx => by simpa using hXs x hx, fun x => ?_⟩,
    ⟨fun y hy => ?_, fun y => ?_⟩, hXlow, hYlow, one_le_log_four.trans hXlow,
    one_le_log_four.trans hYlow, ?_⟩
  · rw [hcost a]
    calc X x / (Fintype.card G : ℝ) ≤ 4 * Real.exp (p * a) / (Mp * (bohr Γ (s * ρ)).card) := hXb x
      _ = 4 * Real.exp (p * a) / Mp / (bohr Γ (s * ρ)).card := by rw [div_div]
  · rw [Nat.cast_add, Nat.cast_one]; exact hYs y hy
  · rw [hcost aₕ]
    calc Y y / (Fintype.card G : ℝ) ≤ 4 * Real.exp (p * aₕ) / (Mp * (hostPlus Γ ρ L ι).card) := hYb y
      _ = 4 * Real.exp (p * aₕ) / Mp / (hostPlus Γ ρ L ι).card := by rw [div_div]
      _ ≤ 4 * Real.exp (p * aₕ) / Mp / (bohr Γ ρ).card :=
          div_le_div_of_nonneg_left (by have := hMpos p; positivity) hV hVT
  · have hdelta : b - siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b p = Real.log Mp - Real.log Mq := by
      unfold siftDelta siftA
      rw [← hMpdef, ← hMqdef, Nat.cast_sub hp, Nat.cast_one]
      ring
    rw [hdelta, Real.exp_sub, Real.exp_log (hMpos p), Real.exp_log (hMpos (p - 1))]
    calc Mp / Mq / 4 = Mp / (4 * Mq) := by rw [div_div, mul_comm]
      _ ≤ _ := hpair

end LeanProofs.E142.RepeatedSmoothing
