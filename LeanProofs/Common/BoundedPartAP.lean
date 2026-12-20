import LeanProofs.Common.BoundedPartSampling

/-!
# Bounded part of the second moment, step L5c: almost periods

`repeated-smoothing` Lemma 5, the claim of RS lines 592-621, and `replica-permutation` /
`coupled-skipping` Lemma 2.5, claim (sec2-kU-claim), RP lines 684-693. From the sampling bound (L5b),
Markov's inequality gives at least half of the tuples (in probability) with `‖P_y - P‖_{2n}` small; the
point bound on `q` turns this into a count; the fibres of `(y, z) ↦ (y_i + z)_i` give a large set `U` on
which `P_y(· + z)` does not depend on `z`; `k` shifts and Hölder finish.

`kDiff U k` is the set `kU - kU` of the papers (the `k`-fold sumset minus itself).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `kU - kU = {u_1 + ⋯ + u_k - v_1 - ⋯ - v_k : u_i, v_i ∈ U}`. -/
def kDiff (U : Finset G) (k : ℕ) : Set G :=
  {t | ∃ u v : Fin k → G, (∀ i, u i ∈ U) ∧ (∀ i, v i ∈ U) ∧ t = ∑ i, u i - ∑ i, v i}

theorem zero_mem_kDiff_zero (U : Finset G) : (0 : G) ∈ kDiff U 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem lpNorm_zero_fun {p : ℝ} (hp : 0 < p) : lpNorm p (fun _ : G => (0 : ℝ)) = 0 := by
  unfold lpNorm
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.2 hp).ne']

/-- Summing `k` shifts (RS line 618, RP line 692): if `‖P(·+z) - P(·+z')‖_p ≤ c` for `z, z' ∈ U`, then
`‖P(·+t) - P‖_p ≤ k c` for `t ∈ kU - kU`. -/
theorem lpNorm_shift_le_of_kDiff {P : G → ℝ} {U : Finset G} {p c : ℝ} (hp : 1 ≤ p)
    (hU : ∀ z ∈ U, ∀ z' ∈ U, lpNorm p (fun x => P (x + z) - P (x + z')) ≤ c) :
    ∀ (k : ℕ), ∀ t ∈ kDiff U k, lpNorm p (fun x => P (x + t) - P x) ≤ k * c := by
  intro k
  induction k with
  | zero =>
    rintro t ⟨u, v, -, -, rfl⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, add_zero, Nat.cast_zero, zero_mul]
    exact (lpNorm_zero_fun (by linarith)).le
  | succ k ih =>
    rintro t ⟨u, v, hu, hv, rfl⟩
    set t' : G := ∑ i : Fin k, u i.succ - ∑ i : Fin k, v i.succ with ht'
    have ht'mem : t' ∈ kDiff U k := ⟨fun i => u i.succ, fun i => v i.succ, fun i => hu _,
      fun i => hv _, rfl⟩
    have ht : ∑ i, u i - ∑ i, v i = t' + (u 0 - v 0) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ht']; abel
    rw [ht]
    have h1 : lpNorm p (fun x => P (x + (t' + (u 0 - v 0))) - P (x + t')) ≤ c := by
      have e : (fun x => P (x + (t' + (u 0 - v 0))) - P (x + t')) =
          fun x => (fun y => P (y + u 0) - P (y + v 0)) (x + (t' - v 0)) := by
        funext x; simp only
        congr 2 <;> abel
      rw [e]
      exact (lpNorm_comp_add p (fun y => P (y + u 0) - P (y + v 0)) (t' - v 0)).le.trans
        (hU _ (hu 0) _ (hv 0))
    calc lpNorm p (fun x => P (x + (t' + (u 0 - v 0))) - P x)
        ≤ lpNorm p (fun x => P (x + (t' + (u 0 - v 0))) - P (x + t')) +
            lpNorm p (fun x => P (x + t') - P x) := lpNorm_sub_le_add hp _ _ _
      _ ≤ c + k * c := add_le_add h1 (ih t' ht'mem)
      _ = ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring

/-- `(θ (𝔼φ)^{1/(2n)})^{2n} = θ^{2n} 𝔼 φ`. -/
theorem pow_mul_rpow_inv_two_mul {θ E : ℝ} (hE : 0 ≤ E) {n : ℕ} (hn : 1 ≤ n) :
    (θ * E ^ (((2 * n : ℕ) : ℝ))⁻¹) ^ (2 * n) = θ ^ (2 * n) * E := by
  have hp : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : 0 < 2 * n := by omega
    exact_mod_cast this
  rw [mul_pow, ← Real.rpow_natCast (E ^ _), ← Real.rpow_mul hE, inv_mul_cancel₀ hp.ne',
    Real.rpow_one]

section counting

variable [DecidableEq G]

/-- The double count behind the fibre argument (RS lines 613-617, RP lines 686-689): with
`U_w = {z ∈ Z : w - z ∈ Good}`, `∑_{w ∈ S'^ℓ} |U_w| = |Z| |Good|` when every `y ∈ Good`, `z ∈ Z` has
`y + z ∈ S'^ℓ`. -/
theorem sum_card_fibre {ℓ : ℕ} (Good : Finset (Fin ℓ → G)) (Z S' : Finset G)
    (hmaps : ∀ y ∈ Good, ∀ z ∈ Z, ∀ i, y i + z ∈ S') :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin ℓ => S'), (Z.filter (fun z => (fun i => w i - z) ∈ Good)).card =
      Z.card * Good.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones Z, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  rw [← Finset.card_filter]
  refine Finset.card_nbij' (fun w i => w i - z) (fun y i => y i + z) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hw
    exact hw.2
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset]
    refine ⟨fun i => hmaps y hy z hz i, ?_⟩
    have : (fun i => y i + z - z) = y := by funext i; abel
    rw [this]; exact hy
  · intro w _; funext i; simp
  · intro y _; funext i; simp

end counting

/-- **The almost-period set** (the first half of the claim of RS L5c / RP (sec2-kU-claim)). Let `q` be a
density with `q(y)/M ≤ e^m/N`, `0 ≤ φ ≤ 1` with `𝔼 φ > 0`, and `Z, S'` finite sets with `|S'| ≤ 2N` and
`y + z ∈ S'` whenever `q(y) ≠ 0`, `z ∈ Z`. If `ℓ θ² ≥ 16 e n`, there is `U ⊆ Z` with
`|U| ≥ |Z| (e^{-m}/2)^ℓ / 2` and `‖P(·+z) - P(·+z')‖_{2n} ≤ 2 θ (𝔼 φ)^{1/(2n)}` for `z, z' ∈ U`. -/
theorem exists_almost_period_set {q φ : G → ℝ} (hq : IsDensity q) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x, φ x ≤ 1) (hEφ : 0 < 𝔼 x, φ x) {Z S' : Finset G} {N m : ℝ} (hN : 0 < N)
    (hpt : ∀ y, q y / (Fintype.card G : ℝ) ≤ Real.exp m / N) (hS' : (S'.card : ℝ) ≤ 2 * N)
    (hsupp : ∀ y z, q y ≠ 0 → z ∈ Z → y + z ∈ S')
    {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (hℓθ : 16 * Real.exp 1 * n ≤ ℓ * θ ^ 2) :
    ∃ U ⊆ Z, (Z.card : ℝ) * (Real.exp (-m) / 2) ^ ℓ / 2 ≤ U.card ∧
      ∀ z ∈ U, ∀ z' ∈ U, lpNorm ((2 * n : ℕ) : ℝ)
        (fun x => sampleMean q φ (x + z) - sampleMean q φ (x + z')) ≤
          2 * (θ * (𝔼 x, φ x) ^ (((2 * n : ℕ) : ℝ))⁻¹) := by
  classical
  set p : ℝ := ((2 * n : ℕ) : ℝ) with hp_def
  have hp1 : 1 ≤ p := by
    have : 1 ≤ 2 * n := by omega
    rw [hp_def]; exact_mod_cast this
  set E : (Fin ℓ → G) → ℝ := fun y => 𝔼 x, (sampleAvg φ y x - sampleMean q φ x) ^ (2 * n) with hE
  set c₀ : ℝ := θ ^ (2 * n) * 𝔼 x, φ x with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set Good : Finset (Fin ℓ → G) := Finset.univ.filter (fun y => E y ≤ c₀ ∧ ∀ i, q (y i) ≠ 0) with hGood
  -- Markov: the bad tuples have probability at most `1/2`
  have hbad : ∑ y ∈ Finset.univ.filter (fun y => ¬ (E y ≤ c₀ ∧ ∀ i, q (y i) ≠ 0)), drawProb q y ≤ 1 / 2 := by
    have hpt' : ∀ y ∈ Finset.univ.filter (fun y => ¬ (E y ≤ c₀ ∧ ∀ i, q (y i) ≠ 0)),
        drawProb q y ≤ drawProb q y * E y / c₀ := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_forall,
        not_not] at hy
      rcases hy with h | ⟨i, hi⟩
      · rw [le_div_iff₀ hc₀]
        exact mul_le_mul_of_nonneg_left h.le (drawProb_nonneg hq.1 y)
      · have h0 : drawProb q y = 0 := by
          unfold drawProb
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_div])
        rw [h0]; simp
    have hEnn : ∀ y, 0 ≤ E y := fun y =>
      Finset.expect_nonneg (fun x _ => Even.pow_nonneg (even_two_mul n) _)
    calc ∑ y ∈ Finset.univ.filter (fun y => ¬ (E y ≤ c₀ ∧ ∀ i, q (y i) ≠ 0)), drawProb q y
        ≤ ∑ y ∈ Finset.univ.filter (fun y => ¬ (E y ≤ c₀ ∧ ∀ i, q (y i) ≠ 0)),
            drawProb q y * E y / c₀ := Finset.sum_le_sum hpt'
      _ ≤ ∑ y : Fin ℓ → G, drawProb q y * E y / c₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun y _ _ => div_nonneg (mul_nonneg (drawProb_nonneg hq.1 y) (hEnn y)) hc₀.le)
      _ = (∑ y : Fin ℓ → G, drawProb q y * E y) / c₀ := by rw [Finset.sum_div]
      _ ≤ (4 * (2 * Real.exp 1 * n / ℓ) ^ n * 𝔼 x, φ x) / c₀ :=
          div_le_div_of_nonneg_right (sampling_bound hq hφ0 hφ1 hℓ hn) hc₀.le
      _ = 4 * (2 * Real.exp 1 * n / (ℓ * θ ^ 2)) ^ n := by
          have hθ' : θ ≠ 0 := hθ.ne'
          rw [hc₀def, pow_mul θ 2 n, div_pow, div_pow, mul_pow]; field_simp; ring
      _ ≤ 4 * (1 / 8) ^ n := by
          have hℓ0 : (0 : ℝ) < ℓ * θ ^ 2 := by
            have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
            positivity
          have h8 : 2 * Real.exp 1 * n / (ℓ * θ ^ 2) ≤ 1 / 8 := by
            rw [div_le_iff₀ hℓ0]; linarith
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h8 n) (by norm_num)
      _ ≤ 4 * (1 / 8) ^ 1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
      _ = 1 / 2 := by norm_num
  -- the good tuples have probability at least `1/2`
  have hgoodP : 1 / 2 ≤ ∑ y ∈ Good, drawProb q y := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin ℓ → G))
      (fun y => E y ≤ c₀ ∧ ∀ i, q (y i) ≠ 0) (drawProb q)
    rw [sum_drawProb hq] at h
    rw [hGood]; linarith
  -- each tuple has probability at most `(e^m/N)^ℓ`
  have hdraw_le : ∀ y : Fin ℓ → G, drawProb q y ≤ (Real.exp m / N) ^ ℓ := by
    intro y
    unfold drawProb
    calc ∏ i, q (y i) / (Fintype.card G : ℝ) ≤ ∏ _i : Fin ℓ, Real.exp m / N :=
          Finset.prod_le_prod (fun i _ => div_nonneg (hq.1 _) card_pos_real.le) (fun i _ => hpt _)
      _ = (Real.exp m / N) ^ ℓ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardGood : 1 / 2 ≤ (Good.card : ℝ) * (Real.exp m / N) ^ ℓ := by
    calc 1 / 2 ≤ ∑ y ∈ Good, drawProb q y := hgoodP
      _ ≤ ∑ _y ∈ Good, (Real.exp m / N) ^ ℓ := Finset.sum_le_sum (fun y _ => hdraw_le y)
      _ = (Good.card : ℝ) * (Real.exp m / N) ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- an empty `Z` is trivial
  rcases Z.eq_empty_or_nonempty with hZe | ⟨z₀, hz₀⟩
  · refine ⟨∅, Finset.empty_subset _, by simp [hZe], fun z hz => by simp at hz⟩
  -- the fibre count
  set T : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ => S') with hT
  have hmaps : ∀ y ∈ Good, ∀ z ∈ Z, ∀ i, y i + z ∈ S' := by
    intro y hy z hz i
    simp only [hGood, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hsupp _ _ (hy.2 i) hz
  have hsum := sum_card_fibre Good Z S' hmaps
  have hTcard : (T.card : ℝ) = (S'.card : ℝ) ^ ℓ := by
    rw [hT, Fintype.card_piFinset]; simp
  have hGood_pos : (0 : ℝ) < Good.card := by
    by_contra h
    push Not at h
    have : (Good.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, zero_mul] at hcardGood; linarith
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 (by exact_mod_cast hGood_pos)
  have hTne : T.Nonempty := ⟨fun i => y₀ i + z₀, by
    rw [hT, Fintype.mem_piFinset]; exact fun i => hmaps y₀ hy₀ z₀ hz₀ i⟩
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have hsumR : ∑ w ∈ T, ((Z.filter (fun z => (fun i => w i - z) ∈ Good)).card : ℝ) =
      (Z.card : ℝ) * Good.card := by exact_mod_cast hsum
  obtain ⟨w, hwT, hw⟩ := Finset.exists_le_of_sum_le hTne
    (f := fun _ => (Z.card : ℝ) * Good.card / T.card)
    (g := fun w => ((Z.filter (fun z => (fun i => w i - z) ∈ Good)).card : ℝ)) (by
      rw [hsumR, Finset.sum_const, nsmul_eq_mul]; field_simp; exact le_rfl)
  set U := Z.filter (fun z => (fun i => w i - z) ∈ Good) with hU
  refine ⟨U, Finset.filter_subset _ _, ?_, ?_⟩
  · -- the size of `U`
    refine le_trans ?_ hw
    have hS'0 : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _
    have hTle : (T.card : ℝ) ≤ (2 * N) ^ ℓ := by
      rw [hTcard]; exact pow_le_pow_left₀ hS'0 hS' ℓ
    have hr1 : (Real.exp m / N) ^ ℓ * (Real.exp (-m) * N) ^ ℓ = 1 := by
      rw [← mul_pow, Real.exp_neg]; field_simp; simp
    have hr2 : (Real.exp (-m) / 2) ^ ℓ * (2 * N) ^ ℓ = (Real.exp (-m) * N) ^ ℓ := by
      rw [← mul_pow]; congr 1; field_simp
    have hr0 : 0 ≤ (Real.exp (-m) * N) ^ ℓ := by positivity
    have hG2 : (Real.exp (-m) * N) ^ ℓ ≤ 2 * Good.card := by
      have := mul_le_mul_of_nonneg_right hcardGood hr0
      rw [mul_assoc, hr1] at this; linarith
    have hZ0 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by norm_num) hTpos]
    calc (Z.card : ℝ) * (Real.exp (-m) / 2) ^ ℓ * T.card
        ≤ (Z.card : ℝ) * (Real.exp (-m) / 2) ^ ℓ * (2 * N) ^ ℓ := by gcongr
      _ = (Z.card : ℝ) * (Real.exp (-m) * N) ^ ℓ := by rw [mul_assoc, hr2]
      _ ≤ (Z.card : ℝ) * (2 * Good.card) := mul_le_mul_of_nonneg_left hG2 hZ0
      _ = (Z.card : ℝ) * Good.card * 2 := by ring
  · -- almost periodicity on `U`
    set R : G → ℝ := fun x => (ℓ : ℝ)⁻¹ * ∑ i, φ (x + w i) with hR
    set c : ℝ := θ * (𝔼 x, φ x) ^ p⁻¹ with hc
    have hc0 : 0 ≤ c := by positivity
    have hone : ∀ z ∈ U, lpNorm p (fun x => sampleMean q φ (x + z) - R x) ≤ c := by
      intro z hz
      have hzG : (fun i => w i - z) ∈ Good := (Finset.mem_filter.1 hz).2
      have hEz : E (fun i => w i - z) ≤ c₀ := by
        simp only [hGood, Finset.mem_filter, Finset.mem_univ, true_and] at hzG
        exact hzG.1
      have hnorm : lpNorm p (fun x => sampleAvg φ (fun i => w i - z) x - sampleMean q φ x) ≤ c := by
        rw [hp_def]
        refine lpNorm_even_le hn hc0 ?_
        rw [hc, hp_def, pow_mul_rpow_inv_two_mul hEφ.le hn]
        exact hEz
      have hRz : ∀ x, sampleAvg φ (fun i => w i - z) (x + z) = R x := by
        intro x
        simp only [sampleAvg, hR]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        congr 1; abel
      have e : (fun x => sampleMean q φ (x + z) - R x) =
          fun x => (fun u => sampleMean q φ u - sampleAvg φ (fun i => w i - z) u) (x + z) := by
        funext x; simp only [hRz]
      rw [e, lpNorm_comp_add p (fun u => sampleMean q φ u - sampleAvg φ (fun i => w i - z) u) z,
        lpNorm_sub_comm]
      exact hnorm
    intro z hz z' hz'
    calc lpNorm p (fun x => sampleMean q φ (x + z) - sampleMean q φ (x + z'))
        ≤ lpNorm p (fun x => sampleMean q φ (x + z) - R x) +
            lpNorm p (fun x => R x - sampleMean q φ (x + z')) := lpNorm_sub_le_add hp1 _ _ _
      _ ≤ c + c := by
          refine add_le_add (hone z hz) ?_
          rw [lpNorm_sub_comm]; exact hone z' hz'
      _ = 2 * c := by ring

/-- **L5c, the claim of RS lines 592-621 (RP (sec2-kU-claim))**: for `V_◇ = Z` there is `U ⊆ Z` with
`|U| ≥ |Z| (e^{-m}/2)^ℓ / 2` (so `log(2|Z|/|U|) ≤ log 4 + ℓ (m + log 2)`) and `|Φ(t) - Φ(0)| ≤ ξ` on
`kU - kU`, where `Φ = (f * q) ∘ φ`. Hypotheses: `f` a subdensity with `βf ≤ e^a`, `p = 2n ≥ a`,
`0 ≤ φ ≤ 1`, `0 < 𝔼 φ ≤ β/T`, `T ≥ 1`, and `ℓ ≥ 16 e n / θ²` with `θ = ξ/(2ke)`. -/
theorem almost_periods_claim {f q φ : G → ℝ} {β a T ξ : ℝ} (hβ : 0 < β) (hf : IsSubdensity f)
    (hfa : ∀ x, β * f x ≤ Real.exp a) (hq : IsDensity q) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hEφ : 0 < 𝔼 x, φ x) (hEφT : 𝔼 x, φ x ≤ β / T) (hT : 1 ≤ T)
    {Z S' : Finset G} {N m : ℝ} (hN : 0 < N)
    (hpt : ∀ y, q y / (Fintype.card G : ℝ) ≤ Real.exp m / N) (hS' : (S'.card : ℝ) ≤ 2 * N)
    (hsupp : ∀ y z, q y ≠ 0 → z ∈ Z → y + z ∈ S')
    {ℓ n k : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hpa : a ≤ 2 * n) (hξ : 0 < ξ)
    (hℓθ : 16 * Real.exp 1 * n ≤ ℓ * (ξ / (2 * k * Real.exp 1)) ^ 2) :
    ∃ U ⊆ Z, (Z.card : ℝ) * (Real.exp (-m) / 2) ^ ℓ / 2 ≤ U.card ∧
      ∀ t ∈ kDiff U k, |corr (conv f q) φ t - corr (conv f q) φ 0| ≤ ξ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set θ : ℝ := ξ / (2 * k * Real.exp 1) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨U, hUZ, hUcard, hUper⟩ :=
    exists_almost_period_set hq hφ0 hφ1 hEφ hN hpt hS' hsupp hℓ hn hθ0 hℓθ
  refine ⟨U, hUZ, hUcard, fun t ht => ?_⟩
  set p : ℝ := ((2 * n : ℕ) : ℝ) with hp_def
  have hp2 : 2 ≤ p := by
    have : 2 ≤ 2 * n := by omega
    rw [hp_def]; exact_mod_cast this
  have hp0 : 0 < p := by linarith
  have hshift := lpNorm_shift_le_of_kDiff (by linarith : (1 : ℝ) ≤ p) hUper k t ht
  have hdiff : corr (conv f q) φ t - corr (conv f q) φ 0 =
      𝔼 x, f x * (sampleMean q φ (x + t) - sampleMean q φ x) := by
    rw [corr_conv_eq, corr_conv_eq, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl (fun x _ => ?_)
    rw [add_zero, mul_sub]
  rw [hdiff]
  have hH := abs_expect_mul_le_lpNorm (D := fun x => sampleMean q φ (x + t) - sampleMean q φ x)
    hβ hf hfa (by linarith : (1 : ℝ) < p)
  have hEa : Real.exp a / β * 𝔼 x, φ x ≤ Real.exp a := by
    calc Real.exp a / β * 𝔼 x, φ x ≤ Real.exp a / β * (β / T) :=
          mul_le_mul_of_nonneg_left hEφT (by positivity)
      _ = Real.exp a / T := by field_simp
      _ ≤ Real.exp a := div_le_self (Real.exp_pos a).le hT
  have hroot : (Real.exp a / β) ^ (1 / p) * (𝔼 x, φ x) ^ p⁻¹ ≤ Real.exp 1 := by
    rw [← one_div, ← Real.mul_rpow (by positivity) hEφ.le]
    calc (Real.exp a / β * 𝔼 x, φ x) ^ (1 / p) ≤ (Real.exp a) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hEa (by positivity)
      _ = Real.exp (a * (1 / p)) := (Real.exp_mul a (1 / p)).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.2
          rw [mul_one_div, div_le_one hp0]
          rw [hp_def]; push_cast; linarith
  calc |𝔼 x, f x * (sampleMean q φ (x + t) - sampleMean q φ x)|
      ≤ (Real.exp a / β) ^ (1 / p) *
          lpNorm p (fun x => sampleMean q φ (x + t) - sampleMean q φ x) := hH
    _ ≤ (Real.exp a / β) ^ (1 / p) * (k * (2 * (θ * (𝔼 x, φ x) ^ p⁻¹))) :=
        mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = 2 * k * θ * ((Real.exp a / β) ^ (1 / p) * (𝔼 x, φ x) ^ p⁻¹) := by ring
    _ ≤ 2 * k * θ * Real.exp 1 := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = ξ := by rw [hθ]; field_simp

end LeanProofs.FinAnalysis
