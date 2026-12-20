import LeanProofs.Common.IncrHighGroup
import LeanProofs.Common.IncrRSLemma4Exits

/-!
# Lemma 2.4 of `replica-permutation` and `coupled-skipping`: the induction along a run, and the first exit

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 481-513 and 660-663.

* `rp_induct`: the induction. A run of the scalar model (Step 2 = `Coarse` of repeated-smoothing, then
  `Group`s of the contraction phase) is followed with a real state attached to its last scalar state. At a
  state: `t ≤ T` is the small-gap exit; `v ≥ a/2 ∧ m ≤ ηa/100` the low-cost exit; otherwise, while no group
  has been made and `t/a > G_gap/2`, one step of Step 2 with the moment `p = ⌈4m/(ξt)⌉` and the side by the
  rule of line 513; else one group. A run longer than the scalar bound `Kn` cannot exist.
* `exit1_axes`: the small-gap exit for the input, with the frequency set of the output written as
  `Γ ∪ Γ_new` ("adding `O_T(m)` new characters to `Γ`", line 490).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.IterScalar
open LeanProofs.IncrRS LeanProofs.IncrRP

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- **The induction along a run** (Step 2, then groups). -/
theorem rp_induct {PC : L4Par} {P : RPPar} (hξ : 0 < PC.ξ) (hT1 : 1 ≤ PC.T) (hTeq : PC.T = P.T)
    (hGeq : PC.G = P.G) {Inv : AState G → Prop} {Good Pre : L4State → Prop} {Q : Prop} {Kn : ℝ}
    {s0 : L4State}
    (hsc : ∀ (n1 n2 : ℕ) (s1 s : L4State), Run (Coarse PC) n1 s0 s1 →
      (n2 = 0 ∨ s1.t ≤ P.G / 2 * s1.a) → Run (LeanProofs.IncrRP.Group P) n2 s1 s →
      (n1 : ℝ) + n2 ≤ Kn ∧ Good s ∧ 1 ≤ s.m ∧
      (P.T < s.t → ¬ (s.a / 2 ≤ s.v ∧ s.m ≤ P.η * s.a / 100) →
        (1 ≤ n2 ∨ s.t ≤ P.G / 2 * s.a) → Pre s))
    (hstep : ∀ S : AState G, Inv S → Good S.shadow → PC.T < S.shadow.t →
      ∃ d : SiftData PC.C9 PC.Cw S.shadow, ∀ p : ℕ, 1 ≤ p →
        (∀ m', d.mX p ≤ m' → ∃ S' : AState G, Inv S' ∧ S'.shadow = d.stX p m') ∧
        (∀ m', d.mY p ≤ m' → ∃ S' : AState G, Inv S' ∧ S'.shadow = d.stY p m'))
    (hgroup : ∀ S : AState G, Inv S → Good S.shadow → Pre S.shadow →
      ∃ S' : AState G, Inv S' ∧ LeanProofs.IncrRP.Group P S.shadow S'.shadow)
    (hexit1 : ∀ S : AState G, Inv S → Good S.shadow → S.shadow.t ≤ P.T → Q)
    (hexit2 : ∀ S : AState G, Inv S → Good S.shadow → S.shadow.a / 2 ≤ S.shadow.v →
      S.shadow.m ≤ P.η * S.shadow.a / 100 → Q)
    (S0 : AState G) (h0 : Inv S0) (hs0 : S0.shadow = s0) : Q := by
  have key : ∀ k : ℕ, ∀ (n1 n2 : ℕ) (s1 : L4State) (S : AState G), Inv S →
      Run (Coarse PC) n1 s0 s1 → (n2 = 0 ∨ s1.t ≤ P.G / 2 * s1.a) →
      Run (LeanProofs.IncrRP.Group P) n2 s1 S.shadow →
      Kn < (n1 : ℝ) + n2 + k → Q := by
    intro k
    induction k with
    | zero =>
      intro n1 n2 s1 S _ r1 hsw r2 hk
      have := (hsc n1 n2 s1 S.shadow r1 hsw r2).1
      simp at hk; linarith
    | succ k ih =>
      intro n1 n2 s1 S hS r1 hsw r2 hk
      obtain ⟨_, hgood, hm1, hprog⟩ := hsc n1 n2 s1 S.shadow r1 hsw r2
      by_cases hT : S.shadow.t ≤ P.T
      · exact hexit1 S hS hgood hT
      rw [not_le] at hT
      by_cases hE2 : S.shadow.a / 2 ≤ S.shadow.v ∧ S.shadow.m ≤ P.η * S.shadow.a / 100
      · exact hexit2 S hS hgood hE2.1 hE2.2
      have hTC : PC.T < S.shadow.t := by rw [hTeq]; exact hT
      by_cases hpart : n2 = 0 ∧ P.G / 2 * S.shadow.a < S.shadow.t
      · -- Step 2
        obtain ⟨hn2, hG⟩ := hpart
        subst hn2
        obtain ⟨d, hd⟩ := hstep S hS hgood hTC
        have hs1 : S.shadow = s1 := r2.zero_eq
        have ht0 : 0 < S.shadow.t := lt_of_lt_of_le (by linarith) hTC.le
        have hGC : PC.G / 2 * S.shadow.a < S.shadow.t := by rw [hGeq]; exact hG
        have hp1 : 1 ≤ pCoarse PC S.shadow := by
          unfold pCoarse
          rw [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero.symm, Nat.ceil_pos]
          have : 0 < S.shadow.m := by linarith
          positivity
        have hk' : Kn < ((n1 + 1 : ℕ) : ℝ) + (0 : ℕ) + k := by push_cast at hk ⊢; linarith
        by_cases hY : S.shadow.a - d.vY (pCoarse PC S.shadow) ≤ (1 - PC.ξ) * S.shadow.t
        · have hc := Coarse.Y S.shadow d hTC hGC hY
          obtain ⟨S', hS', hsh⟩ := (hd _ hp1).2 _ (le_max_right S.shadow.m _)
          rw [← hsh, hs1] at hc
          exact ih (n1 + 1) 0 S'.shadow S' hS' (Run.tail r1 hc) (Or.inl rfl) (Run.refl _) hk'
        · have hc := Coarse.X S.shadow d hTC hGC hY
          obtain ⟨S', hS', hsh⟩ := (hd _ hp1).1 _ (le_max_right S.shadow.m _)
          rw [← hsh, hs1] at hc
          exact ih (n1 + 1) 0 S'.shadow S' hS' (Run.tail r1 hc) (Or.inl rfl) (Run.refl _) hk'
      · -- one group
        have hcase : 1 ≤ n2 ∨ S.shadow.t ≤ P.G / 2 * S.shadow.a := by
          by_contra hno
          rw [not_or, not_le, not_le] at hno
          exact hpart ⟨by omega, hno.2⟩
        obtain ⟨S', hS', hgr⟩ := hgroup S hS hgood (hprog hT hE2 hcase)
        have hsw' : n2 + 1 = 0 ∨ s1.t ≤ P.G / 2 * s1.a := by
          right
          rcases hsw with h | h
          · subst h
            have hs1 : S.shadow = s1 := r2.zero_eq
            rcases hcase with h' | h'
            · omega
            · rw [← hs1]; exact h'
          · exact h
        have hk' : Kn < (n1 : ℝ) + ((n2 + 1 : ℕ) : ℝ) + k := by push_cast at hk ⊢; linarith
        exact ih n1 (n2 + 1) s1 S' hS' r1 hsw' (Run.tail r2 hgr) hk'
  obtain ⟨k, hk⟩ := exists_nat_gt Kn
  refine key k 0 0 s0 S0 h0 (Run.refl _) (Or.inl rfl) ?_ ?_
  · rw [hs0]; exact Run.refl _
  · simpa using hk

/-- The small-gap exit, for the input, keeping the axes: the frequency set of `C` is `Γ ∪ Γ_new` with
`|Γ_new| ≤ 6500 e^T m` (line 490). -/
theorem exit1_axes {L : ℝ} {Γ : Finset (AddChar G ℂ)} {βin : ℝ} {fin : G → ℝ} {ρ₀ : ℝ} {S : AState G}
    (hS : AInv L Γ (fun θ => βin * l2sq (conv fin θ)) ρ₀ S) (hL : 1 ≤ L) (hm : 1 ≤ S.m)
    (hidx : (S.idx : ℝ) ≤ L) {T Vin : ℝ} (hT : 0 ≤ T) (hpos : 0 < S.β * l2sq (conv S.f S.q))
    (ht : S.shadow.t ≤ T) (hV : Vin ≤ S.v - Real.log 2) :
    ∃ (Γnew : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation (Γ ∪ Γnew) ρ' ∧
      IsRegular (Γ ∪ Γnew) ρ' ∧ ρ' ≤ ρ₀ ∧
      Real.exp Vin ≤ βin * l2sq (conv fin (mu (bohr (Γ ∪ Γnew) ρ'))) ∧
      (Γnew.card : ℝ) ≤ 6500 * Real.exp T * S.m ∧
      ρ₀ * (omega Γ.card L / 2) ^ S.host / (41600000000 * Real.exp T * ((Γ.card : ℝ) ^ 2 * S.m)) ≤ ρ' := by
  classical
  obtain ⟨Γ', ρ', hsub, hcard, hV', hreg', hlo, hhi, hen⟩ :=
    exit1 hS.pres hS.reg hS.dens hS.cost hm hL hidx hS.β_pos hS.subd hS.cap hT hpos ht
  have hd : (0 : ℝ) < Γ.card := by exact_mod_cast hS.pres.1.card_pos
  have hunion : Γ ∪ (Γ' \ Γ) = Γ' := Finset.union_sdiff_of_subset hsub
  refine ⟨Γ' \ Γ, ρ', ?_, ?_, hhi.trans hS.ρ_le, ?_, ?_, ?_⟩
  · rw [hunion]; exact hV'
  · rw [hunion]; exact hreg'
  · rw [hunion]
    have h1 := hS.inv11 (mu (bohr Γ' ρ')) (isDensity_mu (bohr_nonempty Γ' hV'.2.1.le))
    have h2 : Real.exp Vin ≤ S.β * l2sq (conv S.f S.q) / 2 := by
      calc Real.exp Vin ≤ Real.exp (S.v - Real.log 2) := Real.exp_le_exp.2 hV
        _ = S.β * l2sq (conv S.f S.q) / 2 := by
            rw [Real.exp_sub, Real.exp_log (by norm_num), AState.v, Real.exp_log hpos]
    exact h2.trans (hen.trans h1)
  · have h1 : ((Γ' \ Γ).card : ℝ) + Γ.card = Γ'.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    linarith
  · refine le_trans ?_ hlo
    exact div_le_div_of_nonneg_right hS.ρ_ge (by positivity)

end LeanProofs.Incr
