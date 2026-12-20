import LeanProofs.Common.IncrRPLocalContractionReach
import LeanProofs.Common.IncrRPIncrementHighScalar
import LeanProofs.Common.IncrRSLemma4Step

/-!
# Lemma 2.4 of `replica-permutation` and `coupled-skipping`: one group of the contraction phase

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 522-535 and 661-663.

The local contraction claim returns a chain of between `1` and `K` generalized steps (`LCStep`). This file
attaches the real objects to such a chain:

* `LInv`: what the proof of Lemma 2.4 carries at a state, written for an `LCState`: the setting
  (`LCState.Valid`), the fixed axis list, the energy comparison (sec2-energy-inv), and the radius between
  `ρ_in (ω/2)^h` and `ρ_in` after at most `h` host changes;
* `lcStep_linv`: one generalized step keeps it ("both templates preserve (sec2-energy-inv)", line 526), and
  does not raise the cap; `chain_linv`: so does a chain;
* `lcPsi_eq_psiB`: the potential of the claim is the potential of the scalar model;
* `group_step`: at a real state where (sec2-local-hyp) holds, the claim gives a real state satisfying the
  invariant whose scalar shadow is a `Group` transition of the model.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis
open LeanProofs.IncrRS LeanProofs.IncrRP

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The state of the local contraction claim behind a state of the assembly. -/
def toLC (Γ : Finset (AddChar G ℂ)) (S : AState G) : LCState G :=
  ⟨Γ, S.ρ, S.idx, S.f, S.q, S.β, S.a, S.m⟩

/-- The state of the assembly behind a state of the claim, with a host counter. -/
def ofLC (s : LCState G) (host : ℕ) : AState G := ⟨s.β, s.a, s.f, s.ρ, s.q, s.m, s.j, host⟩

/-- What the proof of Lemma 2.4 carries at a state (lines 481-485), for an `LCState`. -/
structure LInv (U : ℝ) (Γ : Finset (AddChar G ℂ)) (E₀ : (G → ℝ) → ℝ) (ρ₀ : ℝ) (h : ℕ)
    (s : LCState G) : Prop where
  valid : s.Valid U
  hΓ : s.Γ = Γ
  inv11 : ∀ θ : G → ℝ, IsDensity θ → s.β * l2sq (conv s.f θ) ≤ E₀ θ
  ρ_le : s.ρ ≤ ρ₀
  ρ_ge : ρ₀ * (omega Γ.card U / 2) ^ h ≤ s.ρ

theorem LInv.of_ainv {U : ℝ} {Γ : Finset (AddChar G ℂ)} {E₀ : (G → ℝ) → ℝ} {ρ₀ : ℝ} {S : AState G}
    (hS : AInv U Γ E₀ ρ₀ S) (hm : 1 ≤ S.m) : LInv U Γ E₀ ρ₀ S.host (toLC Γ S) :=
  ⟨⟨hS.pres, hS.reg, hS.dens, hS.cost, hm, hS.β_pos, hS.β_le, hS.subd, hS.cap⟩, rfl, hS.inv11,
    hS.ρ_le, hS.ρ_ge⟩

theorem LInv.ainv {U : ℝ} {Γ : Finset (AddChar G ℂ)} {E₀ : (G → ℝ) → ℝ} {ρ₀ : ℝ} {h : ℕ}
    {s : LCState G} (hs : LInv U Γ E₀ ρ₀ h s) : AInv U Γ E₀ ρ₀ (ofLC s h) := by
  obtain ⟨hpres, hreg, hq, hpc, hm, hβ, hβ1, hf, hfa⟩ := hs.valid
  have hΓ := hs.hΓ
  exact
    { β_pos := hβ
      β_le := hβ1
      subd := hf
      cap := hfa
      pres := hΓ ▸ hpres
      reg := hΓ ▸ hreg
      dens := hq
      cost := hΓ ▸ hpc
      inv11 := hs.inv11
      ρ_le := hs.ρ_le
      ρ_ge := hs.ρ_ge }

/-- On a level `S` with `βg ≥ e^ℓ`: `μ_S ≤ e^{d₂} g`, `d₂ = log(β/b_S) - ℓ` (line 526). -/
theorem mu_le_level {β ℓ : ℝ} {g : G → ℝ} {S : Finset G} (hβ : 0 < β) (hS : S.Nonempty)
    (hg : ∀ x, 0 ≤ g x) (hℓ : ∀ x ∈ S, Real.exp ℓ ≤ β * g x) (x : G) :
    mu S x ≤ Real.exp (Real.log (β / beta S) - ℓ) * g x := by
  classical
  have hbS := beta_pos hS
  have hH : 0 < β / beta S := by positivity
  rw [mu_apply]
  split_ifs with hx
  · have h1 := hℓ x hx
    rw [Real.exp_sub, Real.exp_log hH]
    have h2 : (beta S)⁻¹ = β / beta S / Real.exp ℓ * (Real.exp ℓ / β) := by
      field_simp
    rw [h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hβ]; linarith
  · exact mul_nonneg (Real.exp_pos _).le (hg x)

/-- **One generalized step keeps the invariant** (line 526), and does not raise the cap. -/
theorem lcStep_linv {U : ℝ} (hU : 1 ≤ U) {Γ : Finset (AddChar G ℂ)} {E₀ : (G → ℝ) → ℝ} {ρ₀ : ℝ}
    {h : ℕ} {s s' : LCState G} (hs : LInv U Γ E₀ ρ₀ h s) (hst : LCStep U s s') :
    LInv U Γ E₀ ρ₀ (h + 1) s' ∧ s'.a ≤ s.a := by
  have hval' := hst.valid hU hs.valid
  obtain ⟨S, ℓ, hS, hℓ, htemp, hq', hm', hΓ', hhost⟩ := hst
  have hval := hs.valid
  obtain ⟨hpres, hreg, hq, hpc, hm, hβ, hβ1, hf, hfa⟩ := hs.valid
  have hΓ := hs.hΓ
  have hd : 1 ≤ Γ.card := by rw [← hΓ]; exact Finset.card_pos.2 hpres.1
  have hω0 := omega_pos' hd hU
  have hω1 := omega_le_one hd hU
  have hρ : 0 < s.ρ := hpres.2.1
  have hρ₀ : 0 < ρ₀ := lt_of_lt_of_le hρ hs.ρ_le
  have hpow : 0 ≤ ρ₀ * (omega Γ.card U / 2) ^ h := by positivity
  have hd1 := level_d1_nonneg hval hS hℓ
  have hd2 := level_d2_nonneg hval hS hℓ
  refine ⟨⟨hval', hΓ'.trans hΓ, ?_, ?_, ?_⟩, ?_⟩
  · -- the energy comparison
    intro θ hθ
    rcases htemp with ⟨hf', hβ', -⟩ | ⟨hf', hβ', -⟩
    · rw [hf', hβ']; exact hs.inv11 θ hθ
    · rw [hf', hβ']
      have hD : 0 < Real.exp (Real.log (s.β / beta S) - ℓ) := Real.exp_pos _
      have key := inv11_X (β := s.β) (D := Real.exp (Real.log (s.β / beta S) - ℓ)) (f := s.f)
        (q := s.q) (h := mu S) (θ := θ) hβ.le hD hq (mu_nonneg S) hθ.1
        (mu_le_level hβ hS (conv_nonneg hf.1 hq.1) hℓ)
      have e : s.β * Real.exp (-2 * (Real.log (s.β / beta S) - ℓ))
          = s.β / Real.exp (Real.log (s.β / beta S) - ℓ) ^ 2 := by
        rw [← Real.exp_nat_mul, eq_div_iff (Real.exp_pos _).ne', mul_assoc, ← Real.exp_add]
        have e0 : -2 * (Real.log (s.β / beta S) - ℓ) + ((2 : ℕ) : ℝ) * (Real.log (s.β / beta S) - ℓ)
            = 0 := by push_cast; ring
        rw [e0, Real.exp_zero, mul_one]
      rw [e]
      exact key.trans (hs.inv11 θ hθ)
  · -- the radius from above
    rcases hhost with ⟨σ, hσ1, hσ2, -, hρ', -, -⟩ | ⟨hρ', -, -⟩
    · rw [hρ']
      rw [hΓ] at hσ2
      have : σ * s.ρ ≤ 1 * s.ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      linarith [hs.ρ_le]
    · rw [hρ']; exact hs.ρ_le
  · -- the radius from below
    have e : ρ₀ * (omega Γ.card U / 2) ^ (h + 1)
        = omega Γ.card U / 2 * (ρ₀ * (omega Γ.card U / 2) ^ h) := by ring
    rw [e]
    rcases hhost with ⟨σ, hσ1, hσ2, -, hρ', -, -⟩ | ⟨hρ', -, -⟩
    · rw [hρ']
      rw [hΓ] at hσ1
      calc omega Γ.card U / 2 * (ρ₀ * (omega Γ.card U / 2) ^ h)
          ≤ omega Γ.card U / 2 * s.ρ := mul_le_mul_of_nonneg_left hs.ρ_ge (by positivity)
        _ ≤ σ * s.ρ := mul_le_mul_of_nonneg_right hσ1 hρ.le
    · rw [hρ']
      calc omega Γ.card U / 2 * (ρ₀ * (omega Γ.card U / 2) ^ h)
          ≤ 1 * (ρ₀ * (omega Γ.card U / 2) ^ h) := mul_le_mul_of_nonneg_right (by linarith) hpow
        _ ≤ s.ρ := by rw [one_mul]; exact hs.ρ_ge
  · rcases htemp with ⟨-, -, ha'⟩ | ⟨-, -, ha'⟩
    · rw [ha']
    · rw [ha']; linarith

/-- A chain of generalized steps keeps the invariant; the cap does not increase, the index grows by at most
one per step, and every state after the first has budget at most the chain's bound. -/
theorem chain_linv {U Kb : ℝ} (hU : 1 ≤ U) {Γ : Finset (AddChar G ℂ)} {E₀ : (G → ℝ) → ℝ} {ρ₀ : ℝ}
    {h n : ℕ} {σ : Fin (n + 1) → LCState G} (hs : LInv U Γ E₀ ρ₀ h (σ 0)) (hch : LCChain U Kb n σ) :
    LInv U Γ E₀ ρ₀ (h + n) (σ (Fin.last n)) ∧ (σ (Fin.last n)).a ≤ (σ 0).a ∧
    (σ (Fin.last n)).j ≤ (σ 0).j + n ∧ (1 ≤ n → (σ (Fin.last n)).m ≤ Kb) := by
  have key : ∀ i : ℕ, ∀ hi : i < n + 1, LInv U Γ E₀ ρ₀ (h + i) (σ ⟨i, hi⟩) ∧
      (σ ⟨i, hi⟩).a ≤ (σ 0).a ∧ (σ ⟨i, hi⟩).j ≤ (σ 0).j + i ∧ (1 ≤ i → (σ ⟨i, hi⟩).m ≤ Kb) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl]
      exact ⟨hs, le_rfl, by simp, by intro h0; omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨hst, hbud⟩ := hch ⟨i, by omega⟩
      obtain ⟨p1, p2, p3, -⟩ := ih (by omega)
      have e1 : (⟨i, by omega⟩ : Fin n).castSucc = ⟨i, by omega⟩ := rfl
      have e2 : (⟨i, by omega⟩ : Fin n).succ = ⟨i + 1, hi⟩ := rfl
      rw [e1, e2] at hst
      rw [e2] at hbud
      obtain ⟨q1, q2⟩ := lcStep_linv hU p1 hst
      have hj := hst.j_le
      exact ⟨q1, q2.trans p2, by omega, fun _ => hbud⟩
  exact key n (by omega)

/-- The potential of the claim is the potential of the scalar model. -/
theorem lcPsi_eq_psiB {B Gg : ℝ} (hGg : 0 < Gg) {s : LCState G} (ha : 0 < s.a) (ht : 0 ≤ lcGap s) :
    lcPsi B Gg s = psiB B Gg s.m s.a (lcGap s) := by
  unfold lcPsi psiB lcLam
  by_cases h0 : lcGap s = 0
  · simp [h0]
  · have htp : 0 < lcGap s := lt_of_le_of_ne ht (Ne.symm h0)
    have hne : lcGap s / s.a ≠ 0 := (div_pos htp ha).ne'
    rw [if_neg hne, if_neg h0]
    have e1 : (lcGap s / s.a) ^ (-B) = (s.a / lcGap s) ^ B := by
      rw [Real.rpow_neg (div_pos htp ha).le, ← Real.inv_rpow (div_pos htp ha).le, inv_div]
    have e2 : Gg ^ (-B) = (1 / Gg) ^ B := by
      rw [Real.rpow_neg hGg.le, ← Real.inv_rpow hGg.le, one_div]
    rw [e1, e2]

/-- **One group of the contraction phase, with the real objects attached** (lines 528-535, 661). `hclaim` is
the local contraction claim for this group, cap parameter and gap parameter; `c' ≤ c` lets the model use a
contraction constant below one. -/
theorem group_step {B c c' G₀ T₀ T η Gg U : ℝ} {K : ℕ} (hU : 1 ≤ U) (hB : 0 < B) (hc' : c' ≤ c)
    (hGg : 0 < Gg) (hKG : (K : ℝ) * Gg < 1) (hGG0 : Gg ≤ G₀) (hT₀ : 0 ≤ T₀)
    (hclaim : ∀ s : LCState G, LCHyp U K G₀ T₀ Gg s → LCConclusion U B K c Gg s)
    {Γ : Finset (AddChar G ℂ)} {E₀ : (G → ℝ) → ℝ} {ρ₀ : ℝ} {S : AState G}
    (hS : AInv U Γ E₀ ρ₀ S) (hm : 1 ≤ S.m) (hidx : (S.idx : ℝ) + K ≤ U) (ha : 0 < S.a)
    (hT : T < S.shadow.t) (hG : S.shadow.t < Gg * S.shadow.a) (hE : η * S.shadow.a / 100 < S.shadow.m)
    (hT0 : T₀ < S.shadow.t) (hG0m : S.shadow.t ≤ G₀ * S.shadow.m) :
    ∃ S' : AState G, AInv U Γ E₀ ρ₀ S' ∧ Group ⟨B, K, c', G₀, T₀, T, η, Gg⟩ S.shadow S'.shadow := by
  have hgap : lcGap (toLC Γ S) = S.shadow.t := rfl
  have hinv := LInv.of_ainv hS hm
  have ht0 : 0 < S.shadow.t := lt_of_le_of_lt hT₀ hT0
  have hm0 : 0 < S.m := by linarith
  have hhyp : LCHyp U K G₀ T₀ Gg (toLC Γ S) := by
    refine ⟨hinv.valid, hidx, ?_, ?_, hGG0, ?_, ?_⟩
    · unfold lcLam; rw [hgap]; exact div_pos ht0 ha
    · show S.shadow.t / S.a < Gg
      rw [div_lt_iff₀ ha]; exact hG
    · rw [hgap]; exact hT0
    · rw [hgap]; show S.shadow.t / S.m ≤ G₀
      rw [div_le_iff₀ hm0]; exact hG0m
  obtain ⟨n, σ, hn1, hnK, hσ0, hch, hcap, hlam0, hlam, hΨ⟩ := hclaim _ hhyp
  have hinv0 : LInv U Γ E₀ ρ₀ S.host (σ 0) := by rw [hσ0]; exact hinv
  obtain ⟨hfin, hale, hjle, hbud⟩ := chain_linv hU hinv0 hch
  rw [hσ0] at hale hjle
  have hKr : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hae : 0 < (σ (Fin.last n)).a := by
    have h1 : 0 < (1 - K * Gg) * S.a := mul_pos (by linarith) ha
    exact lt_of_lt_of_le h1 hcap
  have hte : 0 ≤ lcGap (σ (Fin.last n)) := by
    by_contra hneg
    rw [not_le] at hneg
    have : lcLam (σ (Fin.last n)) < 0 := div_neg_of_neg_of_pos hneg hae
    linarith
  have hlam' : lcGap (σ (Fin.last n)) < Gg * (σ (Fin.last n)).a := by
    have := hlam; unfold lcLam at this; rwa [div_lt_iff₀ hae] at this
  have hΨ0 : 0 ≤ psiB B Gg S.m S.a S.shadow.t := psiB_nonneg hB hGg hm0.le ht0.le hG.le
  have hΨ' : psiB B Gg (σ (Fin.last n)).m (σ (Fin.last n)).a (lcGap (σ (Fin.last n)))
      ≤ (1 - c') * psiB B Gg S.m S.a S.shadow.t := by
    have h1 := lcPsi_eq_psiB (B := B) hGg hae hte
    have h2 := lcPsi_eq_psiB (B := B) hGg (s := toLC Γ S) ha (by rw [hgap]; exact ht0.le)
    rw [h1, h2, hgap] at hΨ
    have h3 : (1 - c) * psiB B Gg S.m S.a S.shadow.t ≤ (1 - c') * psiB B Gg S.m S.a S.shadow.t :=
      mul_le_mul_of_nonneg_right (by linarith) hΨ0
    exact hΨ.trans h3
  refine ⟨ofLC (σ (Fin.last n)) (S.host + n), hfin.ainv, ?_⟩
  refine LeanProofs.IncrRP.Group.mk S.shadow (ofLC (σ (Fin.last n)) (S.host + n)).shadow hT hG hE hcap hale hte hlam'
    hΨ' hfin.valid.2.2.2.2.1 (hbud hn1) ?_ ?_
  · show (σ (Fin.last n)).j ≤ S.idx + K
    have : (σ (Fin.last n)).j ≤ S.idx + n := hjle
    omega
  · show S.host + n ≤ S.host + K
    omega

end LeanProofs.Incr
