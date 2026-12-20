import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The local contraction claim, Step 4: the tilted experiment (RP lines 592-626), as finite algebra

For weights `φ, ψ : G → [0,1]`, host sets `A = V_*`, `Bs = V_+` and a length `N`, the law `P` on shift tuples
`(T_1, ..., T_N)` of the text has density `e^{-X_N - Y_N}/Z` with `e^{-X_i} = 𝔼_{v ∈ A} ∏_{k ≤ i} φ(v + T_k)`,
`e^{-Y_i} = 𝔼_{v' ∈ Bs} ∏_{k ≤ i} ψ(v' + T_k)`. Here the law is handled through its marginals: the weight
`W(i, T)` of a history of length `i` is `𝔼_{v, v'} ∏_k φ(v+T_k)ψ(v'+T_k) · J(v,v')^{N-i}` (so
`𝔼_y W(i+1, (y,T)) = W(i,T)` and `W(N,T) = e^{-X_N} e^{-Y_N}`), the conditional density of the next shift is
`r_i = W(i+1, ·)/W(i, ·)`, and `Ep i F` is the expectation under `P` of a function of the first `i` shifts.

* `Ep_succ` (tower property), `Ep_const`, `Ep_jensen` (Jensen under `P`), `expect_r` (`r_i` is a density).
* `path_step`: (sec2-path-step) before rescaling: from the per-history inequality (supplied by (sec2-shift-avg)
  at the one-step extension) and convexity, `θ(𝔼X_{i+1} - 𝔼X_i) + (U_{i+1} - U_i) ≥ Φ(𝔼 X_i)`.
* `crossed`: the cross-cancellation of lines 613-617, `U_N + 𝔼 Y_N = -log Z - N log κ`.
* `swap`: exchanging `(φ, A)` and `(ψ, Bs)` leaves `W`, `P`, `r` unchanged (the `h`-chain).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis.LC

/-- Plain data of the tilted experiment of Step 4 (RP lines 592-603): two weights `φ, ψ` (in the text
`φ = βf e^{-a'}`, `ψ = βh e^{-u} = 1_S`), two host sets `A = V_*`, `Bs = V_+`, and the length `N`. -/
structure Tilt (G : Type*) where
  φ : G → ℝ
  ψ : G → ℝ
  A : Finset G
  Bs : Finset G
  N : ℕ

namespace Tilt

variable {G : Type*} [AddCommGroup G] [Fintype G] (τ : Tilt G)

/-- `J(v, v') = 𝔼_y φ(v+y) ψ(v'+y)`. -/
noncomputable def Jp (v v' : G) : ℝ := 𝔼 y, τ.φ (v + y) * τ.ψ (v' + y)

/-- The unnormalised marginal weight of a history `(T_1, ..., T_i)` (newest first). -/
noncomputable def W (i : ℕ) (T : Fin i → G) : ℝ :=
  𝔼 v ∈ τ.A, 𝔼 v' ∈ τ.Bs, (∏ k, τ.φ (v + T k) * τ.ψ (v' + T k)) * τ.Jp v v' ^ (τ.N - i)

/-- The normalising constant `Z = 𝔼_{v ∈ A, v' ∈ Bs} J(v,v')^N`. -/
noncomputable def Z : ℝ := τ.W 0 Fin.elim0

/-- Expectation under the law `P` of a function of the first `i` shifts. -/
noncomputable def Ep (i : ℕ) (F : (Fin i → G) → ℝ) : ℝ := 𝔼 T : Fin i → G, τ.W i T / τ.Z * F T

/-- The conditional density of the next shift given the history. -/
noncomputable def r (i : ℕ) (T : Fin i → G) (y : G) : ℝ := τ.W (i + 1) (Fin.cons y T) / τ.W i T

/-- `e^{-X_i} = 𝔼_{v ∈ A} ∏_k φ(v + T_k)`. -/
noncomputable def Ff (i : ℕ) (T : Fin i → G) : ℝ := 𝔼 v ∈ τ.A, ∏ k, τ.φ (v + T k)

/-- `e^{-Y_i} = 𝔼_{v' ∈ Bs} ∏_k ψ(v' + T_k)`. -/
noncomputable def Fh (i : ℕ) (T : Fin i → G) : ℝ := 𝔼 v ∈ τ.Bs, ∏ k, τ.ψ (v + T k)

/-- The ratio `e^{-(X_{i+1} - X_i)}` at the next shift `y`. -/
noncomputable def lamf (i : ℕ) (T : Fin i → G) (y : G) : ℝ := τ.Ff (i + 1) (Fin.cons y T) / τ.Ff i T

/-- The swapped experiment (roles of `(φ, A)` and `(ψ, Bs)` exchanged). -/
def swap : Tilt G := ⟨τ.ψ, τ.φ, τ.Bs, τ.A, τ.N⟩

/-- Standing hypotheses. -/
structure Good : Prop where
  φ_nonneg : ∀ x, 0 ≤ τ.φ x
  ψ_nonneg : ∀ x, 0 ≤ τ.ψ x
  φ_le : ∀ x, τ.φ x ≤ 1
  ψ_le : ∀ x, τ.ψ x ≤ 1
  A_ne : τ.A.Nonempty
  Bs_ne : τ.Bs.Nonempty
  Z_pos : 0 < τ.Z

variable {τ}

theorem Jp_nonneg (h : τ.Good) (v v' : G) : 0 ≤ τ.Jp v v' :=
  Finset.expect_nonneg fun y _ => mul_nonneg (h.φ_nonneg _) (h.ψ_nonneg _)

theorem W_nonneg (h : τ.Good) (i : ℕ) (T : Fin i → G) : 0 ≤ τ.W i T := by
  unfold W
  refine Finset.expect_nonneg fun v _ => Finset.expect_nonneg fun v' _ => ?_
  exact mul_nonneg (Finset.prod_nonneg fun k _ => mul_nonneg (h.φ_nonneg _) (h.ψ_nonneg _))
    (pow_nonneg (Jp_nonneg h v v') _)

theorem W_swap (i : ℕ) (T : Fin i → G) : τ.swap.W i T = τ.W i T := by
  unfold W Jp swap
  simp only
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun v _ => Finset.expect_congr rfl fun v' _ => ?_
  congr 1
  · exact Finset.prod_congr rfl fun k _ => mul_comm _ _
  · congr 1; exact Finset.expect_congr rfl fun y _ => mul_comm _ _

theorem Z_swap : τ.swap.Z = τ.Z := W_swap 0 _

theorem Good.swap (h : τ.Good) : τ.swap.Good where
  φ_nonneg := h.ψ_nonneg
  ψ_nonneg := h.φ_nonneg
  φ_le := h.ψ_le
  ψ_le := h.φ_le
  A_ne := h.Bs_ne
  Bs_ne := h.A_ne
  Z_pos := by rw [Z_swap]; exact h.Z_pos

theorem Ep_swap (i : ℕ) (F : (Fin i → G) → ℝ) : τ.swap.Ep i F = τ.Ep i F := by
  unfold Ep; rw [Z_swap]; simp only [W_swap]

theorem r_swap (i : ℕ) (T : Fin i → G) (y : G) : τ.swap.r i T y = τ.r i T y := by
  unfold r; rw [W_swap, W_swap]

/-- `𝔼_y W(i+1, (y, T)) = W(i, T)` for `i < N`. -/
theorem expect_W_succ {i : ℕ} (hi : i < τ.N) (T : Fin i → G) :
    𝔼 y, τ.W (i + 1) (Fin.cons y T) = τ.W i T := by
  unfold W
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun v _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun v' _ => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hpow : τ.Jp v v' ^ (τ.N - i) = τ.Jp v v' * τ.Jp v v' ^ (τ.N - (i + 1)) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow, ← Finset.expect_mul, ← Finset.expect_mul]
  unfold Jp
  ring

/-- Expectation over `Fin (i+1) → G` splits as `𝔼_y 𝔼_T` over `Fin.cons y T`. -/
theorem expect_fin_succ (i : ℕ) (F : (Fin (i + 1) → G) → ℝ) :
    𝔼 T : Fin (i + 1) → G, F T = 𝔼 y, 𝔼 T : Fin i → G, F (Fin.cons y T) := by
  rw [← Finset.expect_product' (s := Finset.univ) (t := Finset.univ) (f := fun y T => F (Fin.cons y T)),
    Finset.univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => G) _ _ fun p => rfl).symm

theorem W_succ_eq_zero (h : τ.Good) {i : ℕ} (hi : i < τ.N) {T : Fin i → G} (hT : τ.W i T = 0) (y : G) :
    τ.W (i + 1) (Fin.cons y T) = 0 := by
  have hsum := expect_W_succ hi T
  rw [hT] at hsum
  have hnn : ∀ y ∈ (Finset.univ : Finset G), 0 ≤ τ.W (i + 1) (Fin.cons y T) := fun y _ => W_nonneg h _ _
  exact (Finset.expect_eq_zero_iff_of_nonneg hnn).1 hsum y (Finset.mem_univ _)

/-- The tower property. -/
theorem Ep_succ (h : τ.Good) {i : ℕ} (hi : i < τ.N) (F : (Fin (i + 1) → G) → ℝ) :
    τ.Ep (i + 1) F = τ.Ep i (fun T => 𝔼 y, τ.r i T y * F (Fin.cons y T)) := by
  unfold Ep
  rw [expect_fin_succ, Finset.expect_comm]
  refine Finset.expect_congr rfl fun T _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  unfold r
  by_cases hT : τ.W i T = 0
  · rw [W_succ_eq_zero h hi hT y, hT]; simp
  · field_simp

theorem r_nonneg (h : τ.Good) (i : ℕ) (T : Fin i → G) (y : G) : 0 ≤ τ.r i T y :=
  div_nonneg (W_nonneg h _ _) (W_nonneg h _ _)

theorem expect_r (h : τ.Good) {i : ℕ} (hi : i < τ.N) {T : Fin i → G} (hT : 0 < τ.W i T) :
    𝔼 y, τ.r i T y = 1 := by
  unfold r
  rw [← Finset.expect_div, expect_W_succ hi T, div_self hT.ne']

theorem Ep_zero (F : (Fin 0 → G) → ℝ) (hZ : 0 < τ.Z) : τ.Ep 0 F = F Fin.elim0 := by
  unfold Ep
  have e : ∀ T : Fin 0 → G, T = Fin.elim0 := fun T => Subsingleton.elim _ _
  rw [Finset.expect_congr rfl (g := fun _ => τ.W 0 Fin.elim0 / τ.Z * F Fin.elim0) (fun T _ => by rw [e T]),
    Fintype.expect_const]
  rw [show τ.W 0 Fin.elim0 = τ.Z from rfl, div_self hZ.ne', one_mul]

theorem Ep_congr {i : ℕ} {F F' : (Fin i → G) → ℝ} (hF : ∀ T, 0 < τ.W i T → F T = F' T) (h : τ.Good) :
    τ.Ep i F = τ.Ep i F' := by
  unfold Ep
  refine Finset.expect_congr rfl fun T _ => ?_
  rcases (W_nonneg h i T).lt_or_eq with hT | hT
  · rw [hF T hT]
  · rw [← hT]; simp

theorem Ep_mono {i : ℕ} {F F' : (Fin i → G) → ℝ} (hF : ∀ T, 0 < τ.W i T → F T ≤ F' T) (h : τ.Good) :
    τ.Ep i F ≤ τ.Ep i F' := by
  unfold Ep
  refine Finset.expect_le_expect fun T _ => ?_
  rcases (W_nonneg h i T).lt_or_eq with hT | hT
  · exact mul_le_mul_of_nonneg_left (hF T hT) (div_nonneg hT.le h.Z_pos.le)
  · rw [← hT]; simp

theorem Ep_add (i : ℕ) (F F' : (Fin i → G) → ℝ) : τ.Ep i (fun T => F T + F' T) = τ.Ep i F + τ.Ep i F' := by
  unfold Ep; rw [← Finset.expect_add_distrib]; simp only [mul_add]

theorem Ep_smul (i : ℕ) (c : ℝ) (F : (Fin i → G) → ℝ) : τ.Ep i (fun T => c * F T) = c * τ.Ep i F := by
  unfold Ep; rw [Finset.mul_expect]; refine Finset.expect_congr rfl fun T _ => ?_; ring

theorem Ep_sub (i : ℕ) (F F' : (Fin i → G) → ℝ) : τ.Ep i (fun T => F T - F' T) = τ.Ep i F - τ.Ep i F' := by
  unfold Ep; rw [← Finset.expect_sub_distrib]; simp only [mul_sub]

theorem Ep_const (h : τ.Good) : ∀ {i : ℕ}, i ≤ τ.N → ∀ c : ℝ, τ.Ep i (fun _ => c) = c
  | 0, _, c => Ep_zero _ h.Z_pos
  | i + 1, hi, c => by
    rw [Ep_succ h (by omega)]
    rw [Ep_congr (F' := fun _ => c) (fun T hT => by
      rw [← Finset.expect_mul, expect_r h (by omega) hT, one_mul]) h]
    exact Ep_const h (by omega) c

theorem Ff_nonneg (h : τ.Good) (i : ℕ) (T : Fin i → G) : 0 ≤ τ.Ff i T :=
  Finset.expect_nonneg fun v _ => Finset.prod_nonneg fun k _ => h.φ_nonneg _

theorem Ff_le_one (h : τ.Good) (i : ℕ) (T : Fin i → G) : τ.Ff i T ≤ 1 := by
  unfold Ff
  calc 𝔼 v ∈ τ.A, ∏ k, τ.φ (v + T k) ≤ 𝔼 v ∈ τ.A, (1:ℝ) :=
        Finset.expect_le_expect fun v _ => Finset.prod_le_one (fun k _ => h.φ_nonneg _) (fun k _ => h.φ_le _)
    _ = 1 := Finset.expect_const h.A_ne 1

theorem Ff_zero (h : τ.Good) : τ.Ff 0 Fin.elim0 = 1 := by
  unfold Ff; simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact Finset.expect_const h.A_ne 1

theorem Fh_eq_swap (i : ℕ) (T : Fin i → G) : τ.Fh i T = τ.swap.Ff i T := rfl

/-- `W(N, T) = e^{-X_N} e^{-Y_N}`. -/
theorem W_last (T : Fin τ.N → G) : τ.W τ.N T = τ.Ff τ.N T * τ.Fh τ.N T := by
  unfold W Ff Fh
  simp only [Nat.sub_self, pow_zero, mul_one, Finset.prod_mul_distrib]
  rw [Finset.expect_mul_expect]

/-- `W(i, T) > 0` forces `e^{-X_i} > 0`. -/
theorem Ff_pos_of_W_pos (h : τ.Good) {i : ℕ} {T : Fin i → G} (hT : 0 < τ.W i T) : 0 < τ.Ff i T := by
  rcases (Ff_nonneg h i T).lt_or_eq with hF | hF
  · exact hF
  exfalso
  have hz : ∀ v ∈ τ.A, ∏ k, τ.φ (v + T k) = 0 :=
    (Finset.expect_eq_zero_iff_of_nonneg fun v _ => Finset.prod_nonneg fun k _ => h.φ_nonneg _).1 hF.symm
  have : τ.W i T = 0 := by
    unfold W
    refine Finset.expect_eq_zero fun v hv => Finset.expect_eq_zero fun v' _ => ?_
    rw [Finset.prod_mul_distrib, hz v hv, zero_mul, zero_mul]
  linarith

theorem Fh_pos_of_W_pos (h : τ.Good) {i : ℕ} {T : Fin i → G} (hT : 0 < τ.W i T) : 0 < τ.Fh i T := by
  rw [Fh_eq_swap]; exact Ff_pos_of_W_pos h.swap (by rw [W_swap]; exact hT)

theorem W_succ_pos_of_r_pos (h : τ.Good) {i : ℕ} {T : Fin i → G} {y : G} (hr : 0 < τ.r i T y) :
    0 < τ.W (i + 1) (Fin.cons y T) := by
  rcases (W_nonneg h _ (Fin.cons y T)).lt_or_eq with hW | hW
  · exact hW
  · unfold r at hr; rw [← hW, zero_div] at hr; exact absurd hr (lt_irrefl _)

theorem W_pos_of_r_pos (h : τ.Good) {i : ℕ} {T : Fin i → G} {y : G} (hr : 0 < τ.r i T y) :
    0 < τ.W i T := by
  rcases (W_nonneg h i T).lt_or_eq with hW | hW
  · exact hW
  · unfold r at hr; rw [← hW, div_zero] at hr; exact absurd hr (lt_irrefl _)

/-- Jensen under `P` for a function of the first `i` shifts. -/
theorem Ep_jensen (h : τ.Good) {i : ℕ} (hi : i ≤ τ.N) {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {F : (Fin i → G) → ℝ} (hF : ∀ T, 0 < τ.W i T → F T ∈ s) :
    g (τ.Ep i F) ≤ τ.Ep i (fun T => g (F T)) := by
  classical
  set t := Finset.univ.filter fun T : Fin i → G => 0 < τ.W i T
  set w : (Fin i → G) → ℝ := fun T => τ.W i T / τ.Z / (Fintype.card (Fin i → G) : ℝ)
  have hcard : (0:ℝ) < Fintype.card (Fin i → G) := by exact_mod_cast Fintype.card_pos
  have hrestrict : ∀ H : (Fin i → G) → ℝ, τ.Ep i H = ∑ T ∈ t, w T • H T := by
    intro H
    unfold Ep
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => 0 < τ.W i T)]
    have h0 : ∑ T ∈ Finset.univ.filter (fun T => ¬ 0 < τ.W i T), τ.W i T / τ.Z * H T /
        (Fintype.card (Fin i → G) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      rw [Finset.mem_filter] at hT
      have : τ.W i T = 0 := le_antisymm (not_lt.1 hT.2) (W_nonneg h i T)
      rw [this]; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [w, smul_eq_mul]; ring
  have hw0 : ∀ T ∈ t, 0 ≤ w T := fun T _ => by
    simp only [w]; exact div_nonneg (div_nonneg (W_nonneg h _ _) h.Z_pos.le) hcard.le
  have hw1 : ∑ T ∈ t, w T = 1 := by
    have := hrestrict (fun _ => 1)
    rw [Ep_const h hi] at this
    simpa using this.symm
  rw [hrestrict, hrestrict]
  exact hg.map_sum_le hw0 hw1 fun T hT => hF T (Finset.mem_filter.1 hT).2

/-- `X_i = -log 𝔼_{v ∈ A} ∏_k φ(v + T_k)`. -/
noncomputable def X (τ : Tilt G) (i : ℕ) (T : Fin i → G) : ℝ := -Real.log (τ.Ff i T)

/-- `𝔼_P X_i`. -/
noncomputable def xs (τ : Tilt G) (i : ℕ) : ℝ := τ.Ep i (τ.X i)

/-- The conditional relative entropy term `𝔼_{r_i} log(r_i/g_{fi})`, with `g_{fi} = κ · lamf`. -/
noncomputable def KLf (τ : Tilt G) (κ : ℝ) (i : ℕ) (T : Fin i → G) : ℝ :=
  𝔼 y, τ.r i T y * Real.log (τ.r i T y / (κ * τ.lamf i T y))

/-- `Σ_{k<i} 𝔼_P log(r_k/g_{fk})`. -/
noncomputable def Us (τ : Tilt G) (κ : ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, τ.Ep k (τ.KLf κ k)

theorem X_nonneg (h : τ.Good) {i : ℕ} {T : Fin i → G} : 0 ≤ τ.X i T := by
  unfold X
  have := Real.log_nonpos (Ff_nonneg h i T) (Ff_le_one h i T)
  linarith

/-- The increment of `X` along the path: `X_{i+1}(y,T) - X_i(T) = -log lamf` where `r_i > 0`. -/
theorem X_succ_sub (h : τ.Good) {i : ℕ} {T : Fin i → G} {y : G} (hr : 0 < τ.r i T y) :
    τ.X (i + 1) (Fin.cons y T) - τ.X i T = -Real.log (τ.lamf i T y) := by
  have h1 := Ff_pos_of_W_pos h (W_succ_pos_of_r_pos h hr)
  have h2 := Ff_pos_of_W_pos h (W_pos_of_r_pos h hr)
  unfold X lamf
  rw [Real.log_div h1.ne' h2.ne']; ring

theorem expect_r_mul_sub (h : τ.Good) {i : ℕ} (hi : i < τ.N) {T : Fin i → G} (hT : 0 < τ.W i T)
    (F : G → ℝ) (c : ℝ) : 𝔼 y, τ.r i T y * F y - c = 𝔼 y, τ.r i T y * (F y - c) := by
  have : 𝔼 y, τ.r i T y * (F y - c) = 𝔼 y, τ.r i T y * F y - (𝔼 y, τ.r i T y) * c := by
    rw [Finset.expect_mul, ← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun y _ => by ring
  rw [this, expect_r h hi hT, one_mul]

/-- (sec2-path-step) before rescaling (lines 619-626): if at every history the conditional law satisfies
`θ 𝔼_r[-log lamf] + 𝔼_r log(r/(κ lamf)) ≥ Φ(X_i)` and `Φ` is convex on `[0, ∞)`, then
`θ (𝔼 X_{i+1} - 𝔼 X_i) + (U_{i+1} - U_i) ≥ Φ(𝔼 X_i)`. -/
theorem path_step (h : τ.Good) {i : ℕ} (hi : i < τ.N) {θ κ : ℝ} {Φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hH : ∀ T, 0 < τ.W i T → Φ (τ.X i T) ≤
      𝔼 y, τ.r i T y * (θ * (-Real.log (τ.lamf i T y)) + Real.log (τ.r i T y / (κ * τ.lamf i T y)))) :
    Φ (τ.xs i) ≤ θ * (τ.xs (i + 1) - τ.xs i) + (τ.Us κ (i + 1) - τ.Us κ i) := by
  have hx : τ.xs (i + 1) - τ.xs i = τ.Ep i (fun T => 𝔼 y, τ.r i T y * (-Real.log (τ.lamf i T y))) := by
    unfold xs
    rw [Ep_succ h hi, ← Ep_sub]
    refine Ep_congr (fun T hT => ?_) h
    rw [expect_r_mul_sub h hi hT]
    refine Finset.expect_congr rfl fun y _ => ?_
    rcases (r_nonneg h i T y).lt_or_eq with hr | hr
    · rw [X_succ_sub h hr]
    · rw [← hr]; simp
  have hU : τ.Us κ (i + 1) - τ.Us κ i = τ.Ep i (τ.KLf κ i) := by
    unfold Us; rw [Finset.sum_range_succ]; ring
  rw [hx, hU, ← Ep_smul, ← Ep_add]
  calc Φ (τ.xs i) ≤ τ.Ep i (fun T => Φ (τ.X i T)) :=
        Ep_jensen h hi.le hconv fun T _ => X_nonneg h
    _ ≤ _ := by
        refine Ep_mono (fun T hT => ?_) h
        refine le_trans (hH T hT) (le_of_eq ?_)
        unfold KLf
        rw [Finset.mul_expect, ← Finset.expect_add_distrib]
        exact Finset.expect_congr rfl fun y _ => by ring

/-- The potential `log(W_i/Z) - log e^{-X_i}` used for the cross-cancellation. -/
noncomputable def pot (τ : Tilt G) (i : ℕ) (T : Fin i → G) : ℝ :=
  Real.log (τ.W i T) - Real.log τ.Z - Real.log (τ.Ff i T)

theorem Us_eq_pot (h : τ.Good) {κ : ℝ} (hκ : 0 < κ) : ∀ {i : ℕ}, i ≤ τ.N →
    τ.Us κ i = τ.Ep i (τ.pot i) - i * Real.log κ
  | 0, _ => by
    rw [Ep_zero _ h.Z_pos]
    unfold Us pot
    rw [Ff_zero h, show τ.W 0 Fin.elim0 = τ.Z from rfl]
    simp
  | i + 1, hi => by
    have ih := Us_eq_pot h hκ (i := i) (by omega)
    have hU : τ.Us κ (i + 1) = τ.Us κ i + τ.Ep i (τ.KLf κ i) := by
      unfold Us; rw [Finset.sum_range_succ]
    have hstep : τ.Ep i (τ.KLf κ i) = τ.Ep (i + 1) (τ.pot (i + 1)) - τ.Ep i (τ.pot i) - Real.log κ := by
      rw [Ep_succ h (by omega), ← Ep_const h (by omega : i ≤ τ.N) (Real.log κ), ← Ep_sub, ← Ep_sub]
      refine Ep_congr (fun T hT => ?_) h
      rw [expect_r_mul_sub h (by omega) hT, expect_r_mul_sub h (by omega) hT]
      unfold KLf
      refine Finset.expect_congr rfl fun y _ => ?_
      rcases (r_nonneg h i T y).lt_or_eq with hr | hr
      · congr 1
        have hW1 := W_succ_pos_of_r_pos h hr
        have hW0 := W_pos_of_r_pos h hr
        have hF1 := Ff_pos_of_W_pos h hW1
        have hF0 := Ff_pos_of_W_pos h hW0
        unfold pot r lamf
        rw [Real.log_div (div_pos hW1 hW0).ne' (mul_pos hκ (div_pos hF1 hF0)).ne',
          Real.log_div hW1.ne' hW0.ne', Real.log_mul hκ.ne' (div_pos hF1 hF0).ne',
          Real.log_div hF1.ne' hF0.ne']
        ring
      · rw [← hr]; simp
    rw [hU, ih, hstep]; push_cast; ring

/-- The cross-cancellation of lines 613-617: `U_N + 𝔼 Y_N = -log Z - N log κ`, where
`Y_N = -log 𝔼_{v' ∈ Bs} ∏ ψ(v' + T_k)` and `g_{fk} = κ lamf`. -/
theorem crossed (h : τ.Good) {κ : ℝ} (hκ : 0 < κ) :
    τ.Us κ τ.N + τ.Ep τ.N (fun T => -Real.log (τ.Fh τ.N T)) = -Real.log τ.Z - τ.N * Real.log κ := by
  rw [Us_eq_pot h hκ le_rfl]
  have hpot : τ.Ep τ.N (τ.pot τ.N) =
      τ.Ep τ.N (fun T => Real.log (τ.Fh τ.N T) - Real.log τ.Z) := by
    refine Ep_congr (fun T hT => ?_) h
    unfold pot
    rw [W_last, Real.log_mul (Ff_pos_of_W_pos h hT).ne' (Fh_pos_of_W_pos h hT).ne']
    ring
  rw [hpot, Ep_sub, Ep_const h le_rfl]
  have : τ.Ep τ.N (fun T => -Real.log (τ.Fh τ.N T)) = -τ.Ep τ.N (fun T => Real.log (τ.Fh τ.N T)) := by
    rw [show (fun T => -Real.log (τ.Fh τ.N T)) = fun T => (-1) * Real.log (τ.Fh τ.N T) by
      funext T; ring, Ep_smul]; ring
  rw [this]; ring

end Tilt

end LeanProofs.FinAnalysis.LC
