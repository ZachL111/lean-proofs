import LeanProofs.Common.BohrAnalysis


open scoped BigOperators

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

/-- A state of the proof of Lemma 2.4 (line 481): plain data, no estimate. -/
structure LCState (G : Type*) [AddCommGroup G] [Fintype G] where
  /-- frequency set of the host `V` -/
  Γ : Finset (AddChar G ℂ)
  /-- radius of the host `V` -/
  ρ : ℝ
  /-- support index -/
  j : ℕ
  f : G → ℝ
  q : G → ℝ
  β : ℝ
  /-- cap logarithm -/
  a : ℝ
  /-- point budget -/
  m : ℝ

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- What every state of the proof of Lemma 2.4 satisfies (lines 386-393, 481). -/
def LCState.Valid (U : ℝ) (s : LCState G) : Prop :=
  IsBohrPresentation s.Γ s.ρ ∧ IsRegular s.Γ s.ρ ∧ IsDensity s.q ∧ HasPointCost s.q s.Γ s.ρ U s.m s.j ∧
    1 ≤ s.m ∧ 0 < s.β ∧ s.β ≤ 1 ∧ IsSubdensity s.f ∧ ∀ x, s.β * s.f x ≤ Real.exp s.a

/-- The energy `v = log(β‖f*q‖_2^2)`. -/
noncomputable def lcEnergy (s : LCState G) : ℝ := Real.log (s.β * l2sq (conv s.f s.q))

/-- The gap `t = a - v`. -/
noncomputable def lcGap (s : LCState G) : ℝ := s.a - lcEnergy s

/-- The relative gap `λ = t/a`. -/
noncomputable def lcLam (s : LCState G) : ℝ := lcGap s / s.a

/-- The potential `Ψ = m/(λ^{-B} - G_gap^{-B})` for `λ ≠ 0`, and `Ψ = 0` at `λ = 0` (line 528). -/
noncomputable def lcPsi (B Gg : ℝ) (s : LCState G) : ℝ :=
  if lcLam s = 0 then 0 else s.m / (lcLam s ^ (-B) - Gg ^ (-B))

/-- One step (lines 531-536). -/
def LCStep (U : ℝ) (s s' : LCState G) : Prop :=
  ∃ (S : Finset G) (ℓ : ℝ), S.Nonempty ∧ (∀ x ∈ S, Real.exp ℓ ≤ s.β * conv s.f s.q x) ∧
    -- the two templates, with `u = log(β/b_S)`, `d_1 = a - ℓ`, `d_2 = u - ℓ`
    ((s'.f = s.f ∧ s'.β = s.β ∧ s'.a = s.a) ∨
      (s'.f = mu S ∧ s'.β = s.β * Real.exp (-2 * (Real.log (s.β / beta S) - ℓ)) ∧
        s'.a = s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ))) ∧
    -- the new density, with any valid point budget `≥ 1`
    IsDensity s'.q ∧ 1 ≤ s'.m ∧ s'.Γ = s.Γ ∧
    ((∃ σ : ℝ, omega s.Γ.card U / 2 ≤ σ ∧ σ ≤ omega s.Γ.card U ∧ IsRegular s.Γ (σ * s.ρ) ∧
        s'.ρ = σ * s.ρ ∧ s'.j = 0 ∧ HasPointCost s'.q s.Γ (σ * s.ρ) U s'.m 0) ∨
      (s'.ρ = s.ρ ∧ s'.j = s.j + 1 ∧ HasPointCost s'.q s.Γ s.ρ U s'.m (s.j + 1)))

/-- A sequence of `n` steps from `s` with every point budget at most `Kbud`, ending at `σ (Fin.last n)`. -/
def LCChain (U Kbud : ℝ) (n : ℕ) (σ : Fin (n + 1) → LCState G) : Prop :=
  ∀ i : Fin n, LCStep U (σ i.castSucc) (σ i.succ) ∧ (σ i.succ).m ≤ Kbud

/-- The conclusion (sec2-local-conc) of the claim for a state `s`, with constants `K`, `c`. -/
def LCConclusion (U B : ℝ) (K : ℕ) (c Gg : ℝ) (s : LCState G) : Prop :=
  ∃ (n : ℕ) (σ : Fin (n + 1) → LCState G), 1 ≤ n ∧ n ≤ K ∧ σ 0 = s ∧ LCChain U (K * s.m) n σ ∧
    (1 - K * Gg) * s.a ≤ (σ (Fin.last n)).a ∧ 0 ≤ lcLam (σ (Fin.last n)) ∧ lcLam (σ (Fin.last n)) < Gg ∧
    lcPsi B Gg (σ (Fin.last n)) ≤ (1 - c) * lcPsi B Gg s

/-- The hypotheses (sec2-local-hyp) of the claim, for a state `s` and constants `K, G₀, T₀`. -/
def LCHyp (U : ℝ) (K : ℕ) (G₀ T₀ Gg : ℝ) (s : LCState G) : Prop :=
  s.Valid U ∧ (s.j : ℝ) + K ≤ U ∧ 0 < lcLam s ∧ lcLam s < Gg ∧ Gg ≤ G₀ ∧ T₀ < lcGap s ∧
    lcGap s / s.m ≤ G₀

/-- **The local contraction claim** (lines 538-545), for a fixed `0 < B < 1`. -/
def LocalContractionClaimAt (B : ℝ) : Prop :=
  ∃ (K : ℕ) (c G₀ T₀ : ℝ), 1 ≤ K ∧ 0 < c ∧ 0 < G₀ ∧ 1 < T₀ ∧ (K : ℝ) * G₀ < 1 / 10 ∧
  ∀ (U Gg : ℝ), 10 ≤ U → (K : ℝ) ≤ U →
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ s : LCState G, LCHyp U K G₀ T₀ Gg s → LCConclusion U B K c Gg s

/-- The local contraction claim for every `0 < B < 1` (the constants depend only on `B`). -/
def LocalContractionClaim : Prop := ∀ B : ℝ, 0 < B → B < 1 → LocalContractionClaimAt B

/-- A **counterexample sequence** (line 547): the first limit of the proof. For each `n` a group, a cap parameter,
a gap parameter and a state satisfying the hypotheses with `K_n = n + 1`, `c_n = 1/(n+1)`,
`G₀_n = 1/(20(n+1)^2)`, `T₀_n = n + 2` (so `K_n → ∞`, `T₀_n → ∞`, `c_n, G₀_n → 0`, `K_n G₀_n → 0`), at which the conclusion fails. The
proof passes to subsequences of such a sequence (along which `b = ((t/a)/G_gap)^B` converges, and then the
further limits of Steps 3-5). -/
def LCCounterexampleSeq (B : ℝ) : Prop :=
  ∀ n : ℕ, ∃ (U Gg : ℝ), 10 ≤ U ∧ ((n + 1 : ℕ) : ℝ) ≤ U ∧
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Odd (Fintype.card G) ∧
    ∃ s : LCState G, LCHyp U (n + 1) (1 / (20 * ((n : ℝ) + 1) ^ 2)) ((n : ℝ) + 2) Gg s ∧
      ¬ LCConclusion U B (n + 1) (1 / ((n : ℝ) + 1)) Gg s

end LeanProofs.IncrRP
