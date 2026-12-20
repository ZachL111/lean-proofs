import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic

/-!
# Statements: "Weighted voter consensus: the conjectured error bound fails" (open-conjectures-public,
problems/graph-hunt-2/weighted-voter, source commit ba5d7c6)

The process: on a graph `G` on `Fin N`, `d`-regular, each vertex holding option `c` updates at rate
`λ c` and copies a uniform neighbour. Options are `Fin h`; the paper's option one is `0`, option two
is `1`. A probability of reaching a set of consensus states is represented, as in the paper's own
Lean file, by a solution of the first-step (generator) equations with the boundary values at the
consensus configurations; the statements quantify over every such solution (the solution exists and
is unique because consensus is reached almost surely; existence is part of the non-vacuity work).
-/

namespace LeanProofs.OCP.GraphHunt2WeightedVoter

open Finset

variable {N h : ℕ}

/-- The generator of the weighted voter model applied to `f` at configuration `σ`. -/
noncomputable def gen (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin h → ℝ)
    (f : (Fin N → Fin h) → ℝ) (σ : Fin N → Fin h) : ℝ :=
  ∑ v, ∑ w ∈ G.neighborFinset v, rate (σ v) / d * (f (Function.update σ v (σ w)) - f σ)

/-- `f` is the probability of reaching consensus on an option of `T`: it satisfies the first-step
equations everywhere and equals `1` at consensus on an option of `T`, `0` at the other consensus
configurations. -/
def IsConsensusProb (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) (rate : Fin h → ℝ)
    (T : Set (Fin h)) (f : (Fin N → Fin h) → ℝ) : Prop :=
  (∀ σ, gen G d rate f σ = 0) ∧ ∀ c : Fin h, f (fun _ => c) = T.indicator (fun _ => (1 : ℝ)) c

/-- `H(x) = (r^(N-x) - 1)/(r^N - 1)`. -/
noncomputable def Hfun (N : ℕ) (r x : ℝ) : ℝ := (r ^ ((N : ℝ) - x) - 1) / (r ^ (N : ℝ) - 1)

/-- `L(i,j) = Σ_{u=i}^{N-j} C(u-1,i-1) C(N-u-1,j-1) / C(N-1,m-1) · H(u)` (eq. (2)). -/
noncomputable def Lfun (N : ℕ) (r : ℝ) (i j : ℕ) : ℝ :=
  ∑ u ∈ Icc i (N - j), ((Nat.choose (u - 1) (i - 1) * Nat.choose (N - u - 1) (j - 1) : ℕ) : ℝ) /
    (Nat.choose (N - 1) (i + j - 1) : ℝ) * Hfun N r u

/-- Number of vertices of `σ` holding option `c`. -/
def cnt (σ : Fin N → Fin h) (c : Fin h) : ℕ := #{v | σ v = c}

/-- The hypotheses of Theorem 1 on the rates: `1 = λ₁ < λ₂ = r < λ₃ < ⋯ < λ_h`. -/
def RatesOK (rate : Fin h → ℝ) (r : ℝ) (h1 : 1 < h) : Prop :=
  StrictMono rate ∧ rate ⟨0, by omega⟩ = 1 ∧ rate ⟨1, h1⟩ = r

/-- Theorem 1 (th:range, p. 2). On the complete graph (`d = N - 1`), with all options present, the
initial counts fixed, `i, j ≥ 1`, `r > 1`, `k = N - i - j`: if `k ≥ 1` then
`H(Ni/m) < L(i,j) < P(error) < H(i)` for all ordered rates, the error exceeds `L(i,j)` by at most
`r(N-1)/λ₃ · Σ_{s ≤ k} 1/s`, and the attainable error probabilities, as the remaining rates vary,
form exactly the open interval `(L(i,j), H(i))`; if `k = 0` all four quantities coincide.
(Error = consensus on an option other than option one.) -/
def Theorem_1 : Prop :=
  ∀ (N h : ℕ) (h1 : 1 < h) (σ : Fin N → Fin h) (r : ℝ), 1 < r →
    (∀ c, 1 ≤ cnt σ c) → 1 ≤ cnt σ ⟨0, by omega⟩ → 1 ≤ cnt σ ⟨1, h1⟩ →
    let i := cnt σ ⟨0, by omega⟩
    let j := cnt σ ⟨1, h1⟩
    let k := N - (i + j)
    (∀ (rate : Fin h → ℝ) (f : (Fin N → Fin h) → ℝ), RatesOK rate r h1 →
        IsConsensusProb (⊤ : SimpleGraph (Fin N)) (N - 1) rate {c | c ≠ ⟨0, by omega⟩} f →
      (1 ≤ k → Hfun N r ((N : ℝ) * i / (i + j)) < Lfun N r i j ∧ Lfun N r i j < f σ ∧
          f σ < Hfun N r i) ∧
      (1 ≤ k → ∀ h2 : 2 < h,
          f σ - Lfun N r i j ≤ r * (N - 1) / rate ⟨2, h2⟩ * ∑ s ∈ Icc 1 k, (1 / s : ℝ)) ∧
      (k = 0 → Hfun N r ((N : ℝ) * i / (i + j)) = Lfun N r i j ∧ Lfun N r i j = f σ ∧
          f σ = Hfun N r i)) ∧
    (1 ≤ k → {e : ℝ | ∃ (rate : Fin h → ℝ) (f : (Fin N → Fin h) → ℝ), RatesOK rate r h1 ∧
        IsConsensusProb (⊤ : SimpleGraph (Fin N)) (N - 1) rate {c | c ≠ ⟨0, by omega⟩} f ∧
        e = f σ} = Set.Ioo (Lfun N r i j) (Hfun N r i))

/-- Proposition 3 (prop:identity, p. 5). On a connected `d`-regular graph with `N` vertices, with
`n_c` the initial number of vertices holding `c` and `π_c` the probability of consensus on `c`,
for arbitrary positive rates `Σ_c λ_c^N π_c = Π_c λ_c^{n_c}`. -/
def Proposition_3 : Prop :=
  ∀ (N h d : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G.Connected →
    G.IsRegularOfDegree d → 2 ≤ d →
    ∀ (rate : Fin h → ℝ), (∀ c, 0 < rate c) →
    ∀ (π : Fin h → (Fin N → Fin h) → ℝ), (∀ c, IsConsensusProb G d rate {c} (π c)) →
    ∀ σ : Fin N → Fin h, ∑ c, rate c ^ N * π c σ = ∏ c, rate c ^ cnt σ c

end LeanProofs.OCP.GraphHunt2WeightedVoter
