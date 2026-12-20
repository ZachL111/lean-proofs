import LeanProofs.Common.IncrRPLocalContractionValid
import LeanProofs.Common.LCRealSteps
import LeanProofs.Common.BoundedPartCore


/-!
# The local contraction claim: reachable states and (sec2-fail-lb) at them (RP lines 547-559)

* `LCStep.valid`: a step preserves the setting of the proof (`LCState.Valid`), and the index grows by at most `1`.
* `LCReachN U Kb j s e`: `e` is the end of a chain of exactly `j` steps from `s` with all budgets `≤ Kb`
  (the text's "reachable" states, line 549, with the bounds made explicit); `refl`, `snoc`, `valid`, `j_le`.
* `fail_of_reach`: at the end of a chain of `1 ≤ j ≤ K` steps with budgets `≤ Km` and cap `a' ≥ (1 - K G_gap) a`,
  failure of (sec2-local-conc) gives (sec2-fail-lb):
  `t'/t ≥ (1 - K G_gap)(1-c)^p (b + σ x)^{-p}`, `x = m'/m`, `b = (λ/G_gap)^B`, `σ = 1 - b`, `p = 1/B`.
-/

open scoped BigOperators

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A step preserves the setting (lines 531-536, "both templates preserve (sec2-energy-inv)"; the setting of a
state is preserved by construction). -/
theorem LCStep.valid {U : ℝ} (hU : 1 ≤ U) {s s' : LCState G} (hs : s.Valid U) (h : LCStep U s s') :
    s'.Valid U := by
  obtain ⟨S, ℓ, hS, hℓ, htemp, hq', hm', hΓ, hhost⟩ := h
  obtain ⟨hpres, hreg, hq, hpc, hm, hβ, hβ1, hf, hfa⟩ := hs
  have hs' : s.Valid U := ⟨hpres, hreg, hq, hpc, hm, hβ, hβ1, hf, hfa⟩
  have hd : 1 ≤ s.Γ.card := Finset.card_pos.2 hpres.1
  -- the host part
  have hhost' : IsBohrPresentation s'.Γ s'.ρ ∧ IsRegular s'.Γ s'.ρ ∧
      HasPointCost s'.q s'.Γ s'.ρ U s'.m s'.j := by
    rcases hhost with ⟨σ, hσ1, hσ2, hσreg, hρ', hj', hpc'⟩ | ⟨hρ', hj', hpc'⟩
    · have hω0 := omega_pos' hd hU
      have hω1 := omega_le_one hd hU
      refine ⟨⟨hΓ ▸ hpres.1, ?_, ?_⟩, ?_, ?_⟩
      · rw [hρ']; exact mul_pos (by linarith) hpres.2.1
      · rw [hρ']; nlinarith [hpres.2.1, hpres.2.2]
      · rw [hΓ, hρ']; exact hσreg
      · rw [hΓ, hρ', hj']; exact hpc'
    · refine ⟨?_, ?_, ?_⟩
      · rw [hΓ, hρ']; exact hpres
      · rw [hΓ, hρ']; exact hreg
      · rw [hΓ, hρ', hj']; exact hpc'
  refine ⟨hhost'.1, hhost'.2.1, hq', hhost'.2.2, hm', ?_⟩
  rcases htemp with ⟨hf', hβ', ha'⟩ | ⟨hf', hβ', ha'⟩
  · rw [hf', hβ', ha']; exact ⟨hβ, hβ1, hf, hfa⟩
  · have hd2 := level_d2_nonneg hs' hS hℓ
    have hbS := beta_pos hS
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hβ']; positivity
    · rw [hβ']
      have : Real.exp (-2 * (Real.log (s.β / beta S) - ℓ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      nlinarith [Real.exp_pos (-2 * (Real.log (s.β / beta S) - ℓ))]
    · rw [hf']; exact (isDensity_mu hS).isSubdensity
    · intro x
      rw [hf', hβ', ha']
      have hmu := mu_le S x
      have heq : s.β * Real.exp (-2 * (Real.log (s.β / beta S) - ℓ)) * (beta S)⁻¹ =
          Real.exp (s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ)) := by
        have e1 : Real.exp (-2 * (Real.log (s.β / beta S) - ℓ)) = (beta S / s.β) ^ 2 * Real.exp (2 * ℓ) := by
          rw [show -2 * (Real.log (s.β / beta S) - ℓ) = 2 * ℓ + 2 * Real.log (beta S / s.β) by
            rw [Real.log_div hβ.ne' hbS.ne', Real.log_div hbS.ne' hβ.ne']; ring]
          rw [Real.exp_add, show 2 * Real.log (beta S / s.β) = ((2:ℕ):ℝ) * Real.log (beta S / s.β) by
            norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]; ring
        have e2 : Real.exp (s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ)) =
            Real.exp (2 * ℓ) * (beta S / s.β) := by
          rw [show s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ) = 2 * ℓ + Real.log (beta S / s.β) by
            rw [Real.log_div hβ.ne' hbS.ne', Real.log_div hbS.ne' hβ.ne']; ring]
          rw [Real.exp_add, Real.exp_log (by positivity)]
        rw [e1, e2]; field_simp
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hmu (by positivity)

theorem LCStep.j_le {U : ℝ} {s s' : LCState G} (h : LCStep U s s') : s'.j ≤ s.j + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hhost⟩ := h
  rcases hhost with ⟨-, -, -, -, -, hj, -⟩ | ⟨-, hj, -⟩ <;> omega

/-- `e` ends a chain of exactly `j` steps from `s` with budgets at most `Kb`. -/
def LCReachN (U Kb : ℝ) (j : ℕ) (s e : LCState G) : Prop :=
  ∃ σ : Fin (j + 1) → LCState G, σ 0 = s ∧ LCChain U Kb j σ ∧ σ (Fin.last j) = e

theorem LCReachN.refl (U Kb : ℝ) (s : LCState G) : LCReachN U Kb 0 s s :=
  ⟨fun _ => s, rfl, fun i => i.elim0, rfl⟩

theorem LCReachN.snoc {U Kb : ℝ} {j : ℕ} {s e e' : LCState G} (h : LCReachN U Kb j s e)
    (hst : LCStep U e e') (hm : e'.m ≤ Kb) : LCReachN U Kb (j + 1) s e' := by
  obtain ⟨σ, h0, hch, hlast⟩ := h
  refine ⟨Fin.snoc σ e', ?_, ?_, by simp⟩
  · rw [show (0 : Fin (j + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]; exact h0
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [show (Fin.last j).castSucc = Fin.castSucc (Fin.last j) from rfl, Fin.snoc_castSucc,
        show (Fin.last j).succ = Fin.last (j + 1) from rfl, Fin.snoc_last, hlast]
      exact ⟨hst, hm⟩
    · rw [show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hch i

theorem LCReachN.mono {U Kb Kb' : ℝ} {j : ℕ} {s e : LCState G} (h : LCReachN U Kb j s e) (hK : Kb ≤ Kb') :
    LCReachN U Kb' j s e := by
  obtain ⟨σ, h0, hch, hlast⟩ := h
  exact ⟨σ, h0, fun i => ⟨(hch i).1, le_trans (hch i).2 hK⟩, hlast⟩

/-- Every state of a chain from a valid state is valid, with index at most `s.j + (its position)`. -/
theorem LCReachN.valid {U Kb : ℝ} (hU : 1 ≤ U) {j : ℕ} {s e : LCState G} (h : LCReachN U Kb j s e)
    (hs : s.Valid U) : e.Valid U ∧ e.j ≤ s.j + j ∧ 1 ≤ e.m := by
  obtain ⟨σ, h0, hch, hlast⟩ := h
  have key : ∀ i : ℕ, ∀ hi : i < j + 1, (σ ⟨i, hi⟩).Valid U ∧ (σ ⟨i, hi⟩).j ≤ s.j + i := by
    intro i
    induction i with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin (j + 1)) = 0 from rfl, h0]; exact ⟨hs, by simp⟩
    | succ i ih =>
      intro hi
      have hst := (hch ⟨i, by omega⟩).1
      have hprev := ih (by omega)
      have e1 : (⟨i, by omega⟩ : Fin j).castSucc = ⟨i, by omega⟩ := rfl
      have e2 : (⟨i, by omega⟩ : Fin j).succ = ⟨i + 1, hi⟩ := rfl
      rw [e1, e2] at hst
      exact ⟨hst.valid hU hprev.1, by have := hst.j_le; push_cast; omega⟩
  have := key j (by omega)
  rw [show (⟨j, _⟩ : Fin (j + 1)) = Fin.last j from rfl, hlast] at this
  exact ⟨this.1, this.2, this.1.2.2.2.2.1⟩

/-- (sec2-fail-lb), lines 553-559: at the end `e` of a chain of `1 ≤ j ≤ K` steps from a state `s` at which the
claim's conclusion fails, with budgets `≤ K m` and cap `a' ≥ (1 - K G_gap) a`,
`(1 - K G_gap)(1-c)^p (b + σx)^{-p} ≤ t'/t`. -/
theorem fail_of_reach {U B c Gg : ℝ} {K : ℕ} (hU : 1 ≤ U) (hB : 0 < B) {s e : LCState G}
    (hfail : ¬ LCConclusion U B K c Gg s) (hs : s.Valid U) (hlam0 : 0 < lcLam s) (hlamG : lcLam s < Gg)
    (ha : 0 < s.a) (hKG : (K : ℝ) * Gg < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (hreach : LCReachN U (K * s.m) j s e)
    (hcap : (1 - K * Gg) * s.a ≤ e.a) :
    (1 - K * Gg) * ((1 - c) ^ (1 / B) * ((lcLam s / Gg) ^ B + (1 - (lcLam s / Gg) ^ B) * (e.m / s.m)) ^ (-(1 / B)))
      ≤ lcGap e / lcGap s := by
  have hG : 0 < Gg := lt_trans hlam0 hlamG
  have hm : 0 < s.m := by linarith [hs.2.2.2.2.1]
  obtain ⟨hev, -, hem⟩ := hreach.valid hU hs
  have hea : 0 < e.a := lt_of_lt_of_le (mul_pos (by linarith) ha) hcap
  have het := hev.gap_nonneg hea.le
  have hst : 0 < lcGap s := by
    have : lcGap s = lcLam s * s.a := by unfold lcLam; field_simp
    rw [this]; positivity
  have hb0 : 0 < (lcLam s / Gg) ^ B := Real.rpow_pos_of_pos (div_pos hlam0 hG) _
  have hb1 : (lcLam s / Gg) ^ B < 1 := Real.rpow_lt_one (div_pos hlam0 hG).le ((div_lt_one hG).2 hlamG) hB
  have hx : 0 ≤ e.m / s.m := div_nonneg (by linarith) hm.le
  -- the endpoint has `λ' > 0`: otherwise the conclusion would hold
  have hPsi : 0 < lcPsi B Gg s := by
    unfold lcPsi
    rw [if_neg hlam0.ne']
    apply div_pos hm
    rw [sub_pos]
    exact Real.rpow_lt_rpow_of_neg hlam0 hlamG (by linarith)
  have hlam' : 0 < lcLam e := by
    rcases (div_nonneg het hea.le : 0 ≤ lcGap e / e.a).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hfail
      obtain ⟨σ, h0, hch, hlast⟩ := hreach
      have hlam0 : lcLam e = 0 := h.symm
      refine ⟨j, σ, hj1, hjK, h0, hch, by rw [hlast]; exact hcap, by rw [hlast]; exact hlam0.ge,
        by rw [hlast, hlam0]; exact hG, ?_⟩
      rw [hlast]
      unfold lcPsi
      rw [if_pos hlam0]
      exact mul_nonneg (by linarith) hPsi.le
  -- the failure alternative
  have halt : Gg ≤ lcLam e ∨ (lcLam e < Gg ∧
      (1 - c) * (s.m / (lcLam s ^ (-B) - Gg ^ (-B))) < e.m / s.m * s.m / (lcLam e ^ (-B) - Gg ^ (-B))) := by
    by_contra hno
    rw [not_or, not_le, not_and, not_lt] at hno
    apply hfail
    obtain ⟨σ, h0, hch, hlast⟩ := hreach
    refine ⟨j, σ, hj1, hjK, h0, hch, by rw [hlast]; exact hcap, by rw [hlast]; exact hlam'.le,
      by rw [hlast]; exact hno.1, ?_⟩
    rw [hlast]
    have h2 := hno.2 hno.1
    unfold lcPsi
    rw [if_neg hlam'.ne', if_neg hlam0.ne']
    rw [div_mul_cancel₀ _ hm.ne'] at h2
    exact h2
  have h1 := LeanProofs.FinAnalysis.LC.fail_lb hB hlam0 hlamG hlam' ha hcap (by linarith) hc0 hc1 hx hm halt
  have h2 := LeanProofs.FinAnalysis.LC.fail_lb_weak (b := (lcLam s / Gg) ^ B) (σ := 1 - (lcLam s / Gg) ^ B)
    (x := e.m / s.m) (p := 1 / B) hb0 (by linarith) hx hc0 hc1 (by positivity)
  have hratio : (lcLam e * e.a) / (lcLam s * s.a) = lcGap e / lcGap s := by
    unfold lcLam; field_simp
  rw [← hratio]
  calc (1 - K * Gg) * ((1 - c) ^ (1 / B) * ((lcLam s / Gg) ^ B + (1 - (lcLam s / Gg) ^ B) * (e.m / s.m)) ^ (-(1 / B)))
      ≤ (1 - K * Gg) * ((lcLam s / Gg) ^ B + (1 - (lcLam s / Gg) ^ B) * (e.m / s.m) / (1 - c)) ^ (-(1 / B)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ _ := h1

end LeanProofs.IncrRP
