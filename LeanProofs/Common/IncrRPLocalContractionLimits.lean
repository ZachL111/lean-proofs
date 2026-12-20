import LeanProofs.Common.IncrRPLocalContractionSeq
import Mathlib.Analysis.Convex.SpecificFunctions.Basic


/-!
# The local contraction claim: reachable states, the limit pairs `ℛ`, the constant `C`, (sec2-best-level)

RP lines 549-579, along the ultrafilter `𝒰` of `LocalContractionSeq.lean`.

* `Reach n k X κ e`: `e` ends a chain of at most `k` steps from the `n`-th counterexample state with all budgets at
  most `X m_n`, its own budget at least `m_n/X`, and cap at least `a_n - κ t_n` ("fixed reachability bounds").
* `fail_reach` ((sec2-fail-lb), uniformly for fixed bounds): eventually `t' ≥ (1 - ε_n) τ_n(x)` with
  `ε_n = (p+1)/(n+1)`, at every reachable state (zero steps included).
* `P n k X κ`: the normalised pairs `(d_1/τ, d_2/τ)` of all levels of all such states; `Rset` (the text's `ℛ`): the
  `𝒰`-cluster points of these sets for some fixed bounds; `Cval` (the text's `C`): the infimum of `D/(1-r) + E/r`
  over `ℛ × (0,1)`.
* `Rset_nonneg`, `Rset_sum_ge` (`D + E ≥ 1`), `Rset_nonempty` (from the level `{βg ≥ e^{v}/2}` of the initial
  state; the text uses the initial shell, any level with `d_1 + d_2 = O(t)` will do), `one_le_Cval`, `best_level`.
-/

open scoped BigOperators
open Filter Topology

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

/-- A nonempty level `(T, ℓ)` of a state: `βg ≥ e^ℓ` on `T`. -/
def IsLevel {G : Type*} [AddCommGroup G] [Fintype G] (e : LCState G) (T : Finset G) (ℓ : ℝ) : Prop :=
  T.Nonempty ∧ ∀ x ∈ T, Real.exp ℓ ≤ e.β * conv e.f e.q x

/-- The level `{βg ≥ e^v/2}` of a state with positive energy: `d_2 ≤ 2t + 2 log 2`. -/
theorem crude_level {G : Type*} [AddCommGroup G] [Fintype G] {U : ℝ} {e : LCState G} (he : e.Valid U)
    (hpos : 0 < e.β * l2sq (conv e.f e.q)) :
    IsLevel e (Finset.univ.filter fun x => Real.exp (lcEnergy e - Real.log 2) ≤ e.β * conv e.f e.q x)
      (lcEnergy e - Real.log 2) ∧
    Real.log (e.β / beta (Finset.univ.filter fun x => Real.exp (lcEnergy e - Real.log 2) ≤
      e.β * conv e.f e.q x)) - (lcEnergy e - Real.log 2) ≤ 2 * lcGap e + 2 * Real.log 2 := by
  classical
  set g := conv e.f e.q with hg
  set T := Finset.univ.filter fun x => Real.exp (lcEnergy e - Real.log 2) ≤ e.β * g x with hT
  have hβ : 0 < e.β := he.2.2.2.2.2.1
  have hg0 : ∀ x, 0 ≤ g x := he.conv_nonneg'
  have hcap : ∀ x, e.β * g x ≤ Real.exp e.a := he.conv_le_exp
  have hEg : 𝔼 x, g x ≤ 1 := he.expect_conv_le
  have hv : Real.exp (lcEnergy e) = e.β * l2sq g := by unfold lcEnergy; rw [Real.exp_log hpos]
  have hhalf : Real.exp (lcEnergy e - Real.log 2) = Real.exp (lcEnergy e) / 2 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  -- `𝔼 g βg 1_T ≥ e^v/2`
  have hsplit : e.β * l2sq g = 𝔼 x, (if x ∈ T then g x * (e.β * g x) else 0) +
      𝔼 x, (if x ∈ T then 0 else g x * (e.β * g x)) := by
    unfold l2sq
    rw [← Finset.expect_add_distrib, Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hlow : 𝔼 x, (if x ∈ T then 0 else g x * (e.β * g x)) ≤ Real.exp (lcEnergy e) / 2 := by
    calc 𝔼 x, (if x ∈ T then 0 else g x * (e.β * g x)) ≤ 𝔼 x, (Real.exp (lcEnergy e) / 2) * g x := by
          refine Finset.expect_le_expect fun x _ => ?_
          split_ifs with hx
          · exact mul_nonneg (by positivity) (hg0 x)
          · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
            rw [hhalf] at hx
            rw [mul_comm (Real.exp (lcEnergy e) / 2)]
            exact mul_le_mul_of_nonneg_left hx.le (hg0 x)
      _ = Real.exp (lcEnergy e) / 2 * 𝔼 x, g x := by rw [Finset.mul_expect]
      _ ≤ Real.exp (lcEnergy e) / 2 * 1 := mul_le_mul_of_nonneg_left hEg (by positivity)
      _ = _ := mul_one _
  have hhigh : Real.exp (lcEnergy e) / 2 ≤ 𝔼 x, (if x ∈ T then g x * (e.β * g x) else 0) := by
    rw [hv] at hlow ⊢; linarith
  have hTup : 𝔼 x, (if x ∈ T then g x * (e.β * g x) else 0) ≤ Real.exp (2 * e.a) / e.β * beta T := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_filter,
      show Finset.univ.filter (fun x => x ∈ T) = T by ext; simp]
    unfold beta
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ card_pos_real.le
    calc ∑ x ∈ T, g x * (e.β * g x) ≤ ∑ x ∈ T, Real.exp e.a / e.β * Real.exp e.a := by
          refine Finset.sum_le_sum fun x _ => ?_
          apply mul_le_mul _ (hcap x) (mul_nonneg hβ.le (hg0 x)) (by positivity)
          rw [le_div_iff₀ hβ, mul_comm]; exact hcap x
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, show 2 * e.a = e.a + e.a by ring, Real.exp_add]; ring
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : 𝔼 x, (if x ∈ T then g x * (e.β * g x) else 0) = 0 := by simp [hne]
    have := Real.exp_pos (lcEnergy e)
    linarith
  refine ⟨⟨hTne, fun x hx => (Finset.mem_filter.1 hx).2⟩, ?_⟩
  have hbT := beta_pos hTne
  have hb : Real.exp (lcEnergy e) / 2 * e.β / Real.exp (2 * e.a) ≤ beta T := by
    have := le_trans hhigh hTup
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ] at this
    linarith
  have hlog : Real.log (e.β / beta T) ≤ Real.log 2 + 2 * e.a - lcEnergy e := by
    have hpos' : 0 < Real.exp (lcEnergy e) / 2 * e.β / Real.exp (2 * e.a) := by positivity
    have h1 : e.β / beta T ≤ e.β / (Real.exp (lcEnergy e) / 2 * e.β / Real.exp (2 * e.a)) :=
      div_le_div_of_nonneg_left hβ.le hpos' hb
    have h2 : e.β / (Real.exp (lcEnergy e) / 2 * e.β / Real.exp (2 * e.a)) =
        Real.exp (Real.log 2 + 2 * e.a - lcEnergy e) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num)]; field_simp
    have := Real.log_le_log (div_pos hβ hbT) (h1.trans h2.le)
    rwa [Real.log_exp] at this
  unfold lcGap
  linarith

namespace CxSeq

variable {B : ℝ} (S : CxSeq B)

/-- Reachable states with bounds `(k, X, κ)` at index `n` (line 549). -/
def Reach (n k : ℕ) (X κ : ℝ) (e : LCState (S.G n)) : Prop :=
  ∃ j ≤ k, LCReachN (S.U n) (X * S.m n) j (S.s n) e ∧ S.m n ≤ X * e.m ∧ S.a n - κ * S.t n ≤ e.a

/-- The normalised deficits of a level (line 568). -/
noncomputable def pair (n : ℕ) (e : LCState (S.G n)) (T : Finset (S.G n)) (ℓ : ℝ) : ℝ × ℝ :=
  ((e.a - ℓ) / S.τ n (e.m / S.m n), (Real.log (e.β / beta T) - ℓ) / S.τ n (e.m / S.m n))

/-- All normalised pairs at index `n` for the bounds `(k, X, κ)`. -/
def P (n k : ℕ) (X κ : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ e, S.Reach n k X κ e ∧ ∃ T ℓ, IsLevel e T ℓ ∧ z = S.pair n e T ℓ}

/-- The text's `ℛ` (line 567): limit pairs for some fixed reachability bounds. -/
def Rset : Set (ℝ × ℝ) :=
  {z | ∃ (k : ℕ) (X κ : ℝ), 1 ≤ X ∧ 0 ≤ κ ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in (𝒰 : Filter ℕ), ∃ z' ∈ S.P n k X κ, |z'.1 - z.1| < ε ∧ |z'.2 - z.2| < ε}

/-- The values `D/(1-r) + E/r` over `ℛ × (0,1)`. -/
def Yset : Set ℝ := {y | ∃ z ∈ S.Rset, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ y = z.1 / (1 - r) + z.2 / r}

/-- The text's `C` (line 572). -/
noncomputable def Cval : ℝ := sInf S.Yset

/-- The deterministic error of (sec2-fail-lb). -/
noncomputable def epsn (n : ℕ) : ℝ := (1 / B + 1) / ((n : ℝ) + 1)

theorem epsn_nonneg (hB : 0 < B) (n : ℕ) : 0 ≤ epsn (B := B) n := by unfold epsn; positivity

theorem epsn_small (hB : 0 < B) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in (𝒰 : Filter ℕ), epsn (B := B) n < δ := by
  apply eventually_of_atTop
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / B + 1) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold epsn
  rw [div_lt_iff₀ (by positivity)]
  have : ((1 / B + 1) / δ) < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_lt_iff₀ hδ] at this; linarith

/-- `(1 - 1/(20(n+1))) (1 - 1/(n+1))^p ≥ 1 - ε_n`. -/
theorem fail_factor (hB : 0 < B) (hB1 : B ≤ 1) (n : ℕ) :
    1 - epsn (B := B) n ≤ (1 - 1 / (20 * ((n : ℝ) + 1))) * (1 - 1 / ((n : ℝ) + 1)) ^ (1 / B) := by
  have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
  have hp : 1 ≤ 1 / B := by rw [le_div_iff₀ hB]; linarith
  have hbern := one_add_mul_self_le_rpow_one_add (s := -(1 / ((n : ℝ) + 1)))
    (by rw [neg_le_neg_iff, div_le_one hn]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) hp
  rw [← sub_eq_add_neg] at hbern
  have h1 : 0 ≤ 1 - 1 / (20 * ((n : ℝ) + 1)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h2 : 1 - 1 / (20 * ((n : ℝ) + 1)) ≤ 1 := by
    have : 0 ≤ 1 / (20 * ((n : ℝ) + 1)) := by positivity
    linarith
  unfold epsn
  rcases le_or_gt 0 (1 + 1 / B * -(1 / ((n : ℝ) + 1))) with hpos | hneg
  · calc 1 - (1 / B + 1) / ((n : ℝ) + 1)
        ≤ (1 - 1 / (20 * ((n : ℝ) + 1))) * (1 + 1 / B * -(1 / ((n : ℝ) + 1))) := by
          have e : (1 - 1 / (20 * ((n : ℝ) + 1))) * (1 + 1 / B * -(1 / ((n : ℝ) + 1))) =
              1 - (1 / B) / ((n : ℝ) + 1) - 1 / (20 * ((n : ℝ) + 1)) +
                (1 / B) / (20 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
          rw [e]
          have : 0 ≤ (1 / B) / (20 * ((n : ℝ) + 1) ^ 2) := by positivity
          have : 1 / (20 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left (by norm_num) hn (by linarith)
          have e2 : (1 / B + 1) / ((n : ℝ) + 1) = (1 / B) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hbern h1
  · have hc1 : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hn]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have : 0 ≤ (1 - 1 / (20 * ((n : ℝ) + 1))) * (1 - 1 / ((n : ℝ) + 1)) ^ (1 / B) :=
      mul_nonneg h1 (Real.rpow_nonneg hc1 _)
    have e : 1 + 1 / B * -(1 / ((n : ℝ) + 1)) = 1 - (1 / B) / ((n : ℝ) + 1) := by ring
    rw [e] at hneg
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have e2 : (1 / B + 1) / ((n : ℝ) + 1) = (1 / B) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    linarith

/-- (sec2-fail-lb) for fixed bounds, uniformly (lines 549-559). -/
theorem fail_reach (hB : 0 < B) (hB1 : B ≤ 1) {k : ℕ} {X κ : ℝ} (hX : 1 ≤ X) (hκ : 0 ≤ κ) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ e, S.Reach n k X κ e →
      (1 - epsn (B := B) n) * S.τ n (e.m / S.m n) ≤ lcGap e := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max X κ)
  filter_upwards [eventually_ge (max k N)] with n hn e he
  obtain ⟨j, hjk, hreach, hmX, hcap⟩ := he
  have hKk : k ≤ n + 1 := by have := le_of_max_le_left hn; omega
  have hKX : X ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    push_cast; linarith [le_max_left X κ]
  have hKκ : κ ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    push_cast; linarith [le_max_right X κ]
  have hm := S.m_pos n
  have hn1 : (1:ℝ) ≤ n := by
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    linarith [le_max_left X κ]
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · -- zero steps: `e` is the state itself
    subst hj0
    obtain ⟨σ, h0, -, hlast⟩ := hreach
    have he : e = S.s n := by rw [← hlast, ← h0]; rfl
    subst he
    rw [show (S.s n).m / S.m n = 1 from div_self hm.ne', S.τ_one]
    have := S.t_pos n
    have := epsn_nonneg hB n
    show (1 - epsn n) * S.t n ≤ S.t n
    nlinarith
  · have hreach' := hreach.mono (Kb' := ((n + 1 : ℕ) : ℝ) * (S.s n).m)
      (mul_le_mul_of_nonneg_right hKX hm.le)
    have hKG := S.KG_lt n
    have hcap' : (1 - ((n + 1 : ℕ) : ℝ) * S.Gg n) * (S.s n).a ≤ e.a := by
      have ht := S.t_eq n
      have hlt := S.lam_lt n
      have ha := S.a_pos n
      have hκt : κ * S.t n ≤ ((n + 1 : ℕ) : ℝ) * S.Gg n * S.a n := by
        rw [ht]
        have h1 : κ * (S.lam n * S.a n) ≤ κ * (S.Gg n * S.a n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlt.le ha.le) hκ
        have h2 : κ * (S.Gg n * S.a n) ≤ ((n + 1 : ℕ) : ℝ) * (S.Gg n * S.a n) :=
          mul_le_mul_of_nonneg_right hKκ (mul_nonneg (S.Gg_pos n).le ha.le)
        linarith
      show (1 - ((n + 1 : ℕ) : ℝ) * S.Gg n) * S.a n ≤ e.a
      linarith
    have hf := fail_of_reach (S.U_ge_one n) hB (S.fail n) (S.valid n) (S.lam_pos n) (S.lam_lt n)
      (S.a_pos n) hKG (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith)
      hj1 (by omega) hreach' hcap'
    have ht : 0 < lcGap (S.s n) := S.t_pos n
    rw [le_div_iff₀ ht] at hf
    -- compare the factors
    have hw := S.w_pos hB n (x := e.m / S.m n) (div_nonneg (by linarith [(hreach.valid (S.U_ge_one n)
      (S.valid n)).2.2]) hm.le)
    have hKG' := S.KG n
    have hfac := fail_factor hB hB1 n
    have hcpow : 0 ≤ (1 - 1 / ((n : ℝ) + 1)) ^ (1 / B) := Real.rpow_nonneg (by
      rw [sub_nonneg, div_le_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) _
    have hτ : S.τ n (e.m / S.m n) = S.t n * S.w n (e.m / S.m n) ^ (-(1 / B)) := by
      unfold τ; rw [Real.rpow_neg hw.le, div_eq_mul_inv]
    rw [hτ]
    have hwp : 0 ≤ S.w n (e.m / S.m n) ^ (-(1 / B)) := Real.rpow_nonneg hw.le _
    calc (1 - epsn n) * (S.t n * S.w n (e.m / S.m n) ^ (-(1 / B)))
        ≤ ((1 - 1 / (20 * ((n : ℝ) + 1))) * (1 - 1 / ((n : ℝ) + 1)) ^ (1 / B)) *
            (S.t n * S.w n (e.m / S.m n) ^ (-(1 / B))) :=
          mul_le_mul_of_nonneg_right hfac (mul_nonneg ht.le hwp)
      _ ≤ (1 - ((n + 1 : ℕ) : ℝ) * S.Gg n) * ((1 - 1 / ((n : ℝ) + 1)) ^ (1 / B) *
            S.w n (e.m / S.m n) ^ (-(1 / B))) * S.t n := by
          have : 1 - 1 / (20 * ((n : ℝ) + 1)) ≤ 1 - ((n + 1 : ℕ) : ℝ) * S.Gg n := by linarith
          have ht' : 0 < S.t n := S.t_pos n
          have := mul_le_mul_of_nonneg_right this (mul_nonneg (mul_nonneg hcpow hwp) ht'.le)
          linarith
      _ ≤ lcGap e := by
          unfold w b σ lam
          exact hf

end CxSeq

end LeanProofs.IncrRP
