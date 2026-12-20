import LeanProofs.Common.WeightedSiftCore


open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis.WSift

open LeanProofs.FinAnalysis

/-- **The weighted sift** (RS Lemma 3, RP/CSk Lemma 2.3) under the hypotheses its proof uses. -/
theorem weighted_sift {G : Type*} [AddCommGroup G] [Fintype G] {L : ℝ} {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {q : G → ℝ} {m : ℝ} {ι : ℕ} (hq : IsDensity q)
    (hqc : HasPointCost q Γ ρ L m ι) {β a aₕ b : ℝ} {f h : G → ℝ} (hβ : 0 < β)
    (hf : IsSubdensity f) (hh : IsSubdensity h)
    (hfa : ∀ x, β * f x ≤ Real.exp a) (hha : ∀ x, β * h x ≤ Real.exp aₕ)
    (hb : Real.exp b ≤ β * 𝔼 x, conv f q x * h x) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ omega Γ.card L)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ X Y : G → ℝ, IsDensity X ∧ IsDensity Y ∧
      HasPointCost X Γ (s * ρ) L
        (Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (a - b)) 0 ∧
      HasPointCost Y Γ ρ L
        (Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (aₕ - b)) (ι + 1) ∧
      Real.log 4 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (a - b) ∧
      Real.log 4 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (aₕ - b) ∧
      1 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (a - b) ∧
      1 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (aₕ - b) ∧
      Real.exp (b - siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b p) / 4 ≤
        β * 𝔼 x, conv f Y x * conv h X x := by
  classical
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

end LeanProofs.FinAnalysis.WSift
