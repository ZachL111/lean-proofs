import LeanProofs.OCP.GraphHunt2WeightedVoter.Identity

/-!
# Uniqueness of the consensus probability, and witnesses for Theorem 1 and Proposition 3

* `consensusProb_unique`: on a connected graph with positive rates and `d > 0`, the first-step equations with
  the consensus boundary values have at most one solution (maximum principle, `harmonic_nonpos`). So the
  statements' "every solution `f`" is "the probability of consensus" whenever a solution exists.
* `errProb`: for two options with rates `1` and `r > 1`, `f(σ) = (Π_v λ_{σ v} - 1)/(r^N - 1)` solves the
  equations for consensus on option two (from the harmonic product `gen_prod`), and `1 - f` for option one.
* `proposition_3_nonvacuous_two`: Proposition 3's hypotheses with two options of different rates.
* `theorem_1_nonvacuous_k0`: Theorem 1's hypotheses with `k = 0`, with a rate vector and a solution `f`.
-/

namespace LeanProofs.OCP.GraphHunt2WeightedVoter

open Finset

variable {N h : ℕ}

/-- The generator of an affine image. -/
theorem gen_affine (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin h → ℝ)
    (a b : ℝ) (g : (Fin N → Fin h) → ℝ) (σ : Fin N → Fin h) :
    gen G d rate (fun τ => a * g τ + b) σ = a * gen G d rate g σ := by
  unfold gen
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The generator of a difference. -/
theorem gen_sub (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin h → ℝ)
    (f g : (Fin N → Fin h) → ℝ) (σ : Fin N → Fin h) :
    gen G d rate (fun τ => f τ - g τ) σ = gen G d rate f σ - gen G d rate g σ := by
  unfold gen
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- Uniqueness: on a connected graph with `d > 0` and positive rates, two solutions of the first-step
equations with the same consensus boundary values agree everywhere. -/
theorem consensusProb_unique (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected) (d : ℕ)
    (hd : 0 < d) (rate : Fin h → ℝ) (hr : ∀ c, 0 < rate c) (T : Set (Fin h))
    (f g : (Fin N → Fin h) → ℝ) (hf : IsConsensusProb G d rate T f) (hg : IsConsensusProb G d rate T g) :
    f = g := by
  funext σ
  have h1 := harmonic_nonpos G hG d hd rate hr (fun τ => f τ - g τ)
    (fun τ => by rw [gen_sub, hf.1, hg.1, sub_self]) (fun c => by simp [hf.2 c, hg.2 c]) σ
  have h2 := harmonic_nonpos G hG d hd rate hr (fun τ => g τ - f τ)
    (fun τ => by rw [gen_sub, hf.1, hg.1, sub_self]) (fun c => by simp [hf.2 c, hg.2 c]) σ
  linarith

/-- Rates satisfying Theorem 1's hypotheses are positive (`λ_c ≥ λ₁ = 1`). -/
theorem RatesOK.pos {rate : Fin h → ℝ} {r : ℝ} {h1 : 1 < h} (hR : RatesOK rate r h1) (c : Fin h) :
    0 < rate c := by
  have : rate ⟨0, by omega⟩ ≤ rate c := hR.1.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  linarith [hR.2.1]

/-- In the setting of Theorem 1 (complete graph on `N ≥ 2` vertices, `d = N - 1`, admissible rates) the
first-step equations with the consensus boundary values have at most one solution, so the `f` of Theorem 1 is
the probability of error. -/
theorem theorem_1_solution_unique (N h : ℕ) (h1 : 1 < h) (hN : 2 ≤ N) (rate : Fin h → ℝ) (r : ℝ)
    (hR : RatesOK rate r h1) (T : Set (Fin h)) (f g : (Fin N → Fin h) → ℝ)
    (hf : IsConsensusProb (⊤ : SimpleGraph (Fin N)) (N - 1) rate T f)
    (hg : IsConsensusProb (⊤ : SimpleGraph (Fin N)) (N - 1) rate T g) : f = g := by
  have : NeZero N := ⟨by omega⟩
  exact consensusProb_unique ⊤ SimpleGraph.connected_top (N - 1) (by omega) rate hR.pos T f g hf hg

/-- For two options: `(Π_v λ_{σ v} - 1)/(λ₂^N - 1)`, the probability of consensus on option two. -/
noncomputable def errProb (rate : Fin 2 → ℝ) (σ : Fin N → Fin 2) : ℝ :=
  (∏ v, rate (σ v) - 1) / (rate 1 ^ N - 1)

theorem errProb_harmonic (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin 2 → ℝ)
    (hr : ∀ c, 0 < rate c) (σ : Fin N → Fin 2) : gen G d rate (errProb rate) σ = 0 := by
  have e : errProb (N := N) rate =
      fun τ => (1 / (rate 1 ^ N - 1)) * (∏ v, rate (τ v)) + (-(1 / (rate 1 ^ N - 1))) := by
    funext τ; unfold errProb; ring
  rw [e, gen_affine, gen_prod G d rate hr, mul_zero]

theorem errProb_const (rate : Fin 2 → ℝ) (h0 : rate 0 = 1) (hN : rate 1 ^ N ≠ 1) (c : Fin 2) :
    errProb (N := N) rate (fun _ => c) = if c = 1 then 1 else 0 := by
  unfold errProb
  have hne : rate 1 ^ N - 1 ≠ 0 := sub_ne_zero.mpr hN
  fin_cases c
  · simp [h0]
  · simp [hne]

/-- `errProb` solves the equations for consensus on option two. -/
theorem errProb_isConsensusProb (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin 2 → ℝ)
    (hr : ∀ c, 0 < rate c) (h0 : rate 0 = 1) (hN : rate 1 ^ N ≠ 1) :
    IsConsensusProb G d rate {1} (errProb rate) := by
  refine ⟨errProb_harmonic G d rate hr, fun c => ?_⟩
  rw [errProb_const rate h0 hN c]
  fin_cases c <;> simp

/-- `1 - errProb` solves the equations for consensus on option one. -/
theorem one_sub_errProb_isConsensusProb (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ)
    (rate : Fin 2 → ℝ) (hr : ∀ c, 0 < rate c) (h0 : rate 0 = 1) (hN : rate 1 ^ N ≠ 1) :
    IsConsensusProb G d rate {0} (fun τ => 1 - errProb rate τ) := by
  refine ⟨fun σ => ?_, fun c => ?_⟩
  · have e : (fun τ => 1 - errProb (N := N) rate τ) = fun τ => (-1) * errProb rate τ + 1 := by
      funext τ; ring
    rw [e, gen_affine, errProb_harmonic G d rate hr, mul_zero]
  · show 1 - errProb rate (fun _ => c) = _
    rw [errProb_const rate h0 hN c]
    fin_cases c <;> simp

/-- Non-vacuity of Proposition 3 with two options of different rates (`λ = (1, 2)`) on the triangle, a
connected `2`-regular graph. -/
theorem proposition_3_nonvacuous_two :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj), G.Connected ∧ G.IsRegularOfDegree 2 ∧
      ∃ rate : Fin 2 → ℝ, (∀ c, 0 < rate c) ∧ rate 0 ≠ rate 1 ∧
        ∃ π : Fin 2 → (Fin 3 → Fin 2) → ℝ, ∀ c, IsConsensusProb G 2 rate {c} (π c) := by
  have hr : ∀ c, 0 < (![1, 2] : Fin 2 → ℝ) c := by intro c; fin_cases c <;> norm_num
  have hN : (![1, 2] : Fin 2 → ℝ) 1 ^ 3 ≠ 1 := by norm_num
  refine ⟨⊤, inferInstance, SimpleGraph.connected_top, ?_, ![1, 2], hr, by norm_num,
    ![fun τ => 1 - errProb ![1, 2] τ, errProb ![1, 2]], fun c => ?_⟩
  · simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))
  · fin_cases c
    · exact one_sub_errProb_isConsensusProb _ _ _ hr rfl hN
    · exact errProb_isConsensusProb _ _ _ hr rfl hN

/-- Non-vacuity of the `k = 0` clause of Theorem 1: `N = 3`, two options, initial counts `i = 1`, `j = 2`
(so `k = 0`), `r = 2`, rates `(1, 2)`, and a solution `f` of the equations for consensus on an option other than
option one (unique by `consensusProb_unique`). -/
theorem theorem_1_nonvacuous_k0 :
    ∃ (N h : ℕ) (h1 : 1 < h) (σ : Fin N → Fin h) (r : ℝ), 1 < r ∧
      (∀ c, 1 ≤ cnt σ c) ∧ 1 ≤ cnt σ ⟨0, by omega⟩ ∧ 1 ≤ cnt σ ⟨1, h1⟩ ∧
      N - (cnt σ ⟨0, by omega⟩ + cnt σ ⟨1, h1⟩) = 0 ∧
      ∃ (rate : Fin h → ℝ) (f : (Fin N → Fin h) → ℝ), RatesOK rate r h1 ∧
        IsConsensusProb (⊤ : SimpleGraph (Fin N)) (N - 1) rate {c | c ≠ ⟨0, by omega⟩} f := by
  have hr : ∀ c, 0 < (![1, 2] : Fin 2 → ℝ) c := by intro c; fin_cases c <;> norm_num
  have hN : (![1, 2] : Fin 2 → ℝ) 1 ^ 3 ≠ 1 := by norm_num
  have hT : {c : Fin 2 | c ≠ ⟨0, by omega⟩} = {1} := by
    ext c; fin_cases c <;> simp
  refine ⟨3, 2, by omega, ![0, 1, 1], 2, by norm_num, by decide, by decide, by decide, by decide,
    ![1, 2], errProb ![1, 2], ⟨?_, rfl, rfl⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · rw [hT]
    exact errProb_isConsensusProb _ _ _ hr rfl hN

end LeanProofs.OCP.GraphHunt2WeightedVoter
