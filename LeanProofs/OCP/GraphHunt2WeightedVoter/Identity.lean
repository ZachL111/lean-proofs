import LeanProofs.OCP.GraphHunt2WeightedVoter.Statements
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proposition 3 of graph-hunt-2/weighted-voter (new in this library)

The paper's martingale proof in harmonic-function form: `M(σ) = Π_v λ(σ v)` is harmonic for the
generator, so `D = Σ_c λ_c^N π_c - M` is harmonic and vanishes at consensus; by the maximum principle
(positive rates, connected graph) `D = 0`.
-/

namespace LeanProofs.OCP.GraphHunt2WeightedVoter

open Finset

variable {N h : ℕ}

/-- The generator is linear. -/
theorem gen_linear (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin h → ℝ)
    (a : Fin h → ℝ) (f : Fin h → (Fin N → Fin h) → ℝ) (g : (Fin N → Fin h) → ℝ) (σ : Fin N → Fin h) :
    gen G d rate (fun τ => ∑ c, a c * f c τ - g τ) σ = ∑ c, a c * gen G d rate (f c) σ - gen G d rate g σ := by
  unfold gen
  have e1 : ∀ v, ∀ w ∈ G.neighborFinset v,
      rate (σ v) / d * ((∑ c, a c * f c (Function.update σ v (σ w)) - g (Function.update σ v (σ w))) -
        (∑ c, a c * f c σ - g σ)) =
      ∑ c, a c * (rate (σ v) / d * (f c (Function.update σ v (σ w)) - f c σ)) -
        rate (σ v) / d * (g (Function.update σ v (σ w)) - g σ) := by
    intro v w _
    rw [show ∑ c, a c * (rate (σ v) / d * (f c (Function.update σ v (σ w)) - f c σ)) =
      rate (σ v) / d * (∑ c, a c * f c (Function.update σ v (σ w)) - ∑ c, a c * f c σ) by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring]
    ring
  rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl (e1 v)]
  simp only [Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- Symmetry of sums over ordered adjacent pairs. -/
theorem sum_adj_swap (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (g : Fin N → ℝ) :
    ∑ v, ∑ w ∈ G.neighborFinset v, (g w - g v) = 0 := by
  have h1 : ∑ v, ∑ w ∈ G.neighborFinset v, g w = ∑ v, ∑ w ∈ G.neighborFinset v, g v := by
    simp only [← Finset.sum_filter, SimpleGraph.neighborFinset_eq_filter]
    rw [Finset.sum_comm' (t' := univ) (s' := fun w => univ.filter (G.Adj w))]
    intro v w
    simp [SimpleGraph.adj_comm]
  simp only [Finset.sum_sub_distrib, h1, sub_self]

/-- `M(σ) = Π_v λ(σ v)` is harmonic. -/
theorem gen_prod (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin h → ℝ)
    (hr : ∀ c, 0 < rate c) (σ : Fin N → Fin h) :
    gen G d rate (fun τ => ∏ v, rate (τ v)) σ = 0 := by
  unfold gen
  have key : ∀ v w, ∏ x, rate (Function.update σ v (σ w) x) =
      (∏ x, rate (σ x)) * rate (σ w) / rate (σ v) := by
    intro v w
    have e : (fun x => rate (Function.update σ v (σ w) x)) = Function.update (fun x => rate (σ x)) v (rate (σ w)) := by
      funext x; by_cases hx : x = v
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    rw [e, Finset.prod_update_of_mem (mem_univ v), ← Finset.mul_prod_erase univ (fun x => rate (σ x)) (mem_univ v)]
    have := (hr (σ v)).ne'
    rw [show univ \ {v} = univ.erase v by ext; simp]
    field_simp
  simp only [key]
  have : ∀ v w, rate (σ v) / d * ((∏ x, rate (σ x)) * rate (σ w) / rate (σ v) - ∏ x, rate (σ x)) =
      (∏ x, rate (σ x)) / d * (rate (σ w) - rate (σ v)) := by
    intro v w; have := (hr (σ v)).ne'; field_simp
  simp only [this, ← Finset.mul_sum]
  rw [sum_adj_swap G (fun w => rate (σ w)), mul_zero]

/-- A connected graph has an edge leaving the colour class of `v₀` when the colouring is not
constant. -/
theorem exists_boundary_edge (G : SimpleGraph (Fin N)) (hG : G.Connected) (σ : Fin N → Fin h)
    (v₀ u : Fin N) (hu : σ u ≠ σ v₀) : ∃ v w, G.Adj v w ∧ σ w = σ v₀ ∧ σ v ≠ σ v₀ := by
  obtain ⟨p⟩ := hG.preconnected v₀ u
  suffices H : ∀ (a b : Fin N) (q : G.Walk a b), σ a = σ v₀ → σ b ≠ σ v₀ →
      ∃ v w, G.Adj v w ∧ σ w = σ v₀ ∧ σ v ≠ σ v₀ from H _ _ p rfl hu
  intro a b q
  induction q with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons a a' b hadj q ih =>
    intro h1 h2
    by_cases h : σ a' = σ v₀
    · exact ih h h2
    · exact ⟨a', a, hadj.symm, h1, h⟩

/-- Maximum principle: a harmonic function vanishing at consensus is nonpositive. -/
theorem harmonic_nonpos (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected) (d : ℕ)
    (hd : 0 < d) (rate : Fin h → ℝ) (hr : ∀ c, 0 < rate c) (F : (Fin N → Fin h) → ℝ)
    (hF : ∀ σ, gen G d rate F σ = 0) (h0 : ∀ c, F (fun _ => c) = 0) (σ : Fin N → Fin h) : F σ ≤ 0 := by
  obtain ⟨σm, -, hm⟩ := Finset.exists_max_image univ F ⟨σ, mem_univ _⟩
  -- neighbours of a maximiser are maximisers
  have prop : ∀ τ, (∀ ρ, F ρ ≤ F τ) → ∀ v, ∀ w ∈ G.neighborFinset v,
      ∀ ρ, F ρ ≤ F (Function.update τ v (τ w)) := by
    intro τ hτ v w hw ρ
    have hsum := hF τ
    unfold gen at hsum
    have terms : ∀ v, ∀ w ∈ G.neighborFinset v,
        rate (τ v) / d * (F (Function.update τ v (τ w)) - F τ) ≤ 0 := fun v w _ =>
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hr _).le (Nat.cast_nonneg _))
        (sub_nonpos.mpr (hτ _))
    have inner : ∀ v, ∑ w ∈ G.neighborFinset v, rate (τ v) / d * (F (Function.update τ v (τ w)) - F τ) = 0 := by
      have hle : ∀ v ∈ univ, ∑ w ∈ G.neighborFinset v,
          rate (τ v) / d * (F (Function.update τ v (τ w)) - F τ) ≤ 0 :=
        fun v _ => Finset.sum_nonpos (terms v)
      intro v
      exact (Finset.sum_eq_zero_iff_of_nonpos hle).1 hsum v (mem_univ v)
    have := (Finset.sum_eq_zero_iff_of_nonpos (terms v)).1 (inner v) w hw
    have hpos : 0 < rate (τ v) / d := div_pos (hr _) (by exact_mod_cast hd)
    have : F (Function.update τ v (τ w)) = F τ := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpos.ne'
      · linarith
    rw [this]; exact hτ ρ
  -- walk from the maximiser to a consensus state through maximisers
  obtain ⟨v₀⟩ := hG.nonempty
  suffices H : ∀ k : ℕ, ∀ τ : Fin N → Fin h, (∀ ρ, F ρ ≤ F τ) →
      #{v | τ v ≠ τ v₀} = k → F τ ≤ 0 by
    exact (hm σ (mem_univ _)).trans (H _ σm (fun ρ => hm ρ (mem_univ _)) rfl)
  intro k
  induction k with
  | zero =>
    intro τ _ hk
    have hc : τ = fun _ => τ v₀ := by
      funext x
      by_contra hx
      have : x ∈ (univ.filter fun v => τ v ≠ τ v₀) := by simp [hx]
      rw [Finset.card_eq_zero.mp hk] at this
      simp at this
    rw [hc, h0]
  | succ k ih =>
    intro τ hτ hk
    obtain ⟨u, hu⟩ : ∃ u, τ u ≠ τ v₀ := by
      by_contra hno
      push Not at hno
      have : (univ.filter fun v => τ v ≠ τ v₀) = ∅ := by
        ext x; simp [hno x]
      rw [this] at hk; simp at hk
    obtain ⟨v, w, hvw, hw, hv⟩ := exists_boundary_edge G hG τ v₀ u hu
    set τ' := Function.update τ v (τ w) with hτ'
    have hmax' := prop τ hτ v w (by simpa using hvw)
    have hv0 : v ≠ v₀ := fun e => hv (e ▸ rfl)
    have h0' : τ' v₀ = τ v₀ := by rw [hτ', Function.update_of_ne hv0.symm]
    have hk' : #{x | τ' x ≠ τ' v₀} = k := by
      have : (univ.filter fun x => τ' x ≠ τ' v₀) = (univ.filter fun x => τ x ≠ τ v₀).erase v := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_erase, h0']
        by_cases hx : x = v
        · subst hx; simp [hτ', hw]
        · simp [hτ', Function.update_of_ne hx, hx]
      rw [this, Finset.card_erase_of_mem (by simp [hv]), hk]; rfl
    have := ih τ' hmax' hk'
    linarith [hτ τ', hmax' τ]

theorem proposition_3 : Proposition_3 := by
  intro N h d G _ hG hreg hd rate hr π hπ σ
  have hd0 : 0 < d := by omega
  let D : (Fin N → Fin h) → ℝ := fun τ => ∑ c, rate c ^ N * π c τ - ∏ v, rate (τ v)
  have hD : ∀ τ, gen G d rate D τ = 0 := by
    intro τ
    rw [show D = fun τ => ∑ c, rate c ^ N * π c τ - ∏ v, rate (τ v) from rfl, gen_linear,
      gen_prod G d rate hr τ]
    simp [(hπ _).1 τ]
  have hD0 : ∀ c₀, D (fun _ => c₀) = 0 := by
    intro c₀
    simp only [D, (hπ _).2, Set.indicator, Set.mem_singleton_iff, Finset.prod_const, card_univ,
      Fintype.card_fin]
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  have hle := harmonic_nonpos G hG d hd0 rate hr D hD hD0 σ
  have hge := harmonic_nonpos G hG d hd0 rate hr (fun τ => -D τ)
    (fun τ => by
      have := gen_linear G d rate (fun _ => 0) (fun _ _ => 0) D τ
      simp only [zero_mul, Finset.sum_const_zero, zero_sub] at this
      rw [this, hD τ, neg_zero])
    (fun c => by simp [hD0 c]) σ
  have hzero : D σ = 0 := by linarith
  have hprod : ∏ v, rate (σ v) = ∏ c, rate c ^ cnt σ c := by
    rw [← Finset.prod_fiberwise univ σ (fun v => rate (σ v))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.prod_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]), Finset.prod_const]
    rfl
  rw [← hprod]
  simpa [D, sub_eq_zero] using hzero

end LeanProofs.OCP.GraphHunt2WeightedVoter

namespace LeanProofs.OCP.GraphHunt2WeightedVoter

/-- Non-vacuity of Proposition 3: the triangle (2-regular, connected) with one option of rate 1 and
the constant consensus probability `1`. -/
theorem proposition_3_nonvacuous :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj), G.Connected ∧ G.IsRegularOfDegree 2 ∧
      ∃ rate : Fin 1 → ℝ, (∀ c, 0 < rate c) ∧
        ∃ π : Fin 1 → (Fin 3 → Fin 1) → ℝ, ∀ c, IsConsensusProb G 2 rate {c} (π c) := by
  refine ⟨⊤, inferInstance, SimpleGraph.connected_top, ?_, fun _ => 1, fun _ => one_pos,
    fun _ _ => 1, fun c => ⟨fun σ => by simp [gen], fun c' => ?_⟩⟩
  · simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))
  · have : c' = c := Subsingleton.elim _ _
    simp [this]

end LeanProofs.OCP.GraphHunt2WeightedVoter
