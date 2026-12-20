import LeanProofs.Common.IncrRPLocalContractionReach
import LeanProofs.Common.IncrRPLocalContractionReal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Filter.Cofinite


/-!
# The local contraction claim: the counterexample sequence and the ultrafilter (RP lines 547-552)

The proof of the claim is by contradiction: `claimAt_of_not_seq` turns a failure of the claim for `B` into a
counterexample sequence. `CxSeq B` holds one chosen such sequence (a group, a cap parameter, a gap parameter and a
state for each index `n`). Every "pass to a subsequence" of the text is replaced by limits along one non-principal
ultrafilter `𝒰 = hyperfilter ℕ`; every "`o(1)`" uniform over a class of states fixed before the limit becomes a
statement `∀ᶠ n in 𝒰, ∀ states of that class at index n, ...`.

Scalars at index `n` (line 548): `t_n` (gap), `a_n`, `m_n`, `λ_n = t_n/a_n`, `b_n = (λ_n/G_gap)^B`, `σ_n = 1 - b_n`,
`w_n(x) = b_n + σ_n x`, `τ_n(x) = t_n / w_n(x)^p` with `p = 1/B` (line 568).
-/

open scoped BigOperators
open Filter Topology

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

/-- A chosen counterexample sequence for `B` (line 547). -/
structure CxSeq (B : ℝ) : Type 1 where
  U : ℕ → ℝ
  Gg : ℕ → ℝ
  G : ℕ → Type
  grp : ∀ n, AddCommGroup (G n)
  fin : ∀ n, Fintype (G n)
  odd : ∀ n, Odd (@Fintype.card (G n) (fin n))
  s : ∀ n, @LCState (G n) (grp n) (fin n)
  hU10 : ∀ n, 10 ≤ U n
  hUK : ∀ n, ((n + 1 : ℕ) : ℝ) ≤ U n
  hyp : ∀ n, @LCHyp (G n) (grp n) (fin n) (U n) (n + 1) (1 / (20 * ((n : ℝ) + 1) ^ 2)) ((n : ℝ) + 2) (Gg n) (s n)
  fail : ∀ n, ¬ @LCConclusion (G n) (grp n) (fin n) (U n) B (n + 1) (1 / ((n : ℝ) + 1)) (Gg n) (s n)

attribute [instance] CxSeq.grp CxSeq.fin

theorem cxSeq_of_not {B : ℝ} (h : ¬ LocalContractionClaimAt B) : Nonempty (CxSeq B) := by
  have hseq : LCCounterexampleSeq B := by
    by_contra hc; exact h (claimAt_of_not_seq hc)
  choose U Gg hU10 hUK G grp fin hodd s hhyp hfail using hseq
  exact ⟨⟨U, Gg, G, grp, fin, hodd, s, hU10, hUK, hhyp, hfail⟩⟩

namespace CxSeq

variable {B : ℝ} (S : CxSeq B)

/-- The ultrafilter along which all limits are taken. -/
noncomputable abbrev 𝒰 : Ultrafilter ℕ := hyperfilter ℕ

theorem eventually_of_atTop {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in (𝒰 : Filter ℕ), P n :=
  hyperfilter_le_cofinite (by rw [Nat.cofinite_eq_atTop]; exact h)

theorem eventually_ge (N : ℕ) : ∀ᶠ n in (𝒰 : Filter ℕ), N ≤ n :=
  eventually_of_atTop (eventually_ge_atTop N)

/-- A bounded real sequence converges along `𝒰`. -/
theorem exists_lim {u : ℕ → ℝ} {lo hi : ℝ} (h : ∀ᶠ n in (𝒰 : Filter ℕ), u n ∈ Set.Icc lo hi) :
    ∃ L ∈ Set.Icc lo hi, Tendsto u (𝒰 : Filter ℕ) (𝓝 L) := by
  obtain ⟨L, hL, hle⟩ := (isCompact_Icc : IsCompact (Set.Icc lo hi)).ultrafilter_le_nhds
    (Ultrafilter.map u 𝒰) (by rw [Ultrafilter.coe_map, le_principal_iff]; exact h)
  exact ⟨L, hL, hle⟩

/-! Scalars at index `n`. -/

noncomputable def t (n : ℕ) : ℝ := lcGap (S.s n)
noncomputable def a (n : ℕ) : ℝ := (S.s n).a
noncomputable def m (n : ℕ) : ℝ := (S.s n).m
noncomputable def lam (n : ℕ) : ℝ := lcLam (S.s n)
noncomputable def b (n : ℕ) : ℝ := (S.lam n / S.Gg n) ^ B
noncomputable def σ (n : ℕ) : ℝ := 1 - S.b n
noncomputable def w (n : ℕ) (x : ℝ) : ℝ := S.b n + S.σ n * x
noncomputable def τ (n : ℕ) (x : ℝ) : ℝ := S.t n / S.w n x ^ (1 / B)
/-- `K_n = n + 1`. -/
def Kn (n : ℕ) : ℕ := n + 1
noncomputable def G0 (n : ℕ) : ℝ := 1 / (20 * ((n : ℝ) + 1) ^ 2)
noncomputable def c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem valid (n : ℕ) : (S.s n).Valid (S.U n) := (S.hyp n).1

theorem lam_pos (n : ℕ) : 0 < S.lam n := (S.hyp n).2.2.1
theorem lam_lt (n : ℕ) : S.lam n < S.Gg n := (S.hyp n).2.2.2.1
theorem Gg_le (n : ℕ) : S.Gg n ≤ G0 n := (S.hyp n).2.2.2.2.1
theorem t_gt (n : ℕ) : (n : ℝ) + 2 < S.t n := (S.hyp n).2.2.2.2.2.1
theorem t_div_m (n : ℕ) : S.t n / S.m n ≤ G0 n := (S.hyp n).2.2.2.2.2.2
theorem j_add (n : ℕ) : ((S.s n).j : ℝ) + ((n + 1 : ℕ) : ℝ) ≤ S.U n := (S.hyp n).2.1

omit S in
theorem G0_pos (n : ℕ) : 0 < G0 n := by unfold G0; positivity
theorem Gg_pos (n : ℕ) : 0 < S.Gg n := lt_trans (S.lam_pos n) (S.lam_lt n)
theorem t_pos (n : ℕ) : 0 < S.t n := lt_trans (by positivity) (S.t_gt n)
theorem m_ge_one (n : ℕ) : 1 ≤ S.m n := (S.valid n).2.2.2.2.1
theorem m_pos (n : ℕ) : 0 < S.m n := lt_of_lt_of_le one_pos (S.m_ge_one n)
theorem U_ge_one (n : ℕ) : 1 ≤ S.U n := le_trans (by norm_num) (S.hU10 n)

theorem t_eq (n : ℕ) : S.t n = S.lam n * S.a n := by
  have ha : S.a n ≠ 0 := by
    intro h; have := S.lam_pos n; unfold lam lcLam at this; rw [show (S.s n).a = S.a n from rfl, h,
      div_zero] at this; exact lt_irrefl _ this
  unfold t lam lcLam
  have ha' : (S.s n).a ≠ 0 := ha
  rw [div_mul_eq_mul_div, mul_div_assoc, show S.a n = (S.s n).a from rfl, div_self ha', mul_one]

theorem a_pos (n : ℕ) : 0 < S.a n := by
  have h := S.t_eq n
  have := S.t_pos n
  have := S.lam_pos n
  by_contra hle; rw [not_lt] at hle; nlinarith

theorem b_pos (n : ℕ) : 0 < S.b n := Real.rpow_pos_of_pos (div_pos (S.lam_pos n) (S.Gg_pos n)) _
theorem b_lt_one (hB : 0 < B) (n : ℕ) : S.b n < 1 :=
  Real.rpow_lt_one (div_pos (S.lam_pos n) (S.Gg_pos n)).le ((div_lt_one (S.Gg_pos n)).2 (S.lam_lt n)) hB
theorem σ_pos (hB : 0 < B) (n : ℕ) : 0 < S.σ n := by unfold σ; linarith [S.b_lt_one hB n]
theorem σ_le_one (n : ℕ) : S.σ n ≤ 1 := by unfold σ; linarith [S.b_pos n]

theorem w_one (n : ℕ) : S.w n 1 = 1 := by unfold w σ; ring

/-- `w_n(x) ≥ min(1, x)`: it is a convex combination of `1` and `x`. -/
theorem w_ge (hB : 0 < B) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : min 1 x ≤ S.w n x := by
  unfold w σ
  have h1 := S.b_pos n
  have h2 := S.b_lt_one hB n
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

theorem w_pos (hB : 0 < B) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < S.w n x := by
  unfold w; have := S.b_pos n; have := S.σ_pos hB n; positivity

theorem w_le (hB : 0 < B) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : S.w n x ≤ max 1 x := by
  unfold w σ
  have h1 := S.b_pos n
  have h2 := S.b_lt_one hB n
  rcases le_total 1 x with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith [S.b_pos n]

theorem τ_one (n : ℕ) : S.τ n 1 = S.t n := by unfold τ; rw [S.w_one, Real.one_rpow, div_one]

theorem τ_pos (hB : 0 < B) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < S.τ n x := by
  unfold τ; have := S.w_pos hB n hx; have := S.t_pos n; positivity

/-- `K_n G_n = 1/(20(n+1))`. -/
theorem KG (n : ℕ) : ((n + 1 : ℕ) : ℝ) * S.Gg n ≤ 1 / (20 * ((n : ℝ) + 1)) := by
  have h := S.Gg_le n
  have e : ((n + 1 : ℕ) : ℝ) * G0 n = 1 / (20 * ((n : ℝ) + 1)) := by
    unfold G0; push_cast; field_simp
  rw [← e]; exact mul_le_mul_of_nonneg_left h (by positivity)

theorem KG_lt (n : ℕ) : ((n + 1 : ℕ) : ℝ) * S.Gg n < 1 :=
  lt_of_le_of_lt (S.KG n) (by rw [div_lt_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)

/-- `m_n ≥ t_n / G_0 ≥ (n+2) · 20 (n+1)^2`, so `m_n → ∞`. -/
theorem m_ge (n : ℕ) : (n : ℝ) + 2 ≤ S.m n := by
  have h1 := S.t_div_m n
  have hm := S.m_pos n
  rw [div_le_iff₀ hm] at h1
  have hG : G0 n ≤ 1 := by
    unfold G0; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have := S.t_gt n
  nlinarith [G0_pos n]

end CxSeq

end LeanProofs.IncrRP
