import LeanProofs.E142.ReplicaPermutation.ReplicaCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Real


open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy Replica

section Defs

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The per-word column-shuffle entropy gain `G_shuf(q) = (H_L(W̃) - H_L(W))/n` (l.7373-7376). -/
noncomputable def gShuf (n : ℕ) (q : Word V → ℝ) (L : ℝ) : ℝ :=
  (ent (baseLaw n q) (shufOf n) - ent (baseLaw n q) (fun y => y.1)) / n / Real.log L

/-- `E d(Π)`. -/
noncomputable def expDefect (n : ℕ) [NeZero n] (q : Word V → ℝ) : ℝ :=
  expect (coupling n q) (fun ω => defect (partOf ω))

/-- `C_TC = E_Π[TC_L((V'_D)_{D ∈ Π} | Π)]`. -/
noncomputable def cTC (n : ℕ) [NeZero n] (q : Word V → ℝ) (L : ℝ) : ℝ :=
  (∑ π ∈ univ.image (partOf (V := V) (n := n)), pr (coupling n q) partOf π *
    (∑ D ∈ π.parts, ent (condP (coupling n q) partOf π) (fun ω => Replica.restrict D (Vp ω)) -
      ent (condP (coupling n q) partOf π) Vp)) / Real.log L

/-- `N_KL = E_Π[∑_{D ∈ Π} D_L(q_{D|Π} ‖ q_D)]`. -/
noncomputable def nKL (n : ℕ) [NeZero n] (q : Word V → ℝ) (L : ℝ) : ℝ :=
  (∑ π ∈ univ.image (partOf (V := V) (n := n)), pr (coupling n q) partOf π *
    ∑ D ∈ π.parts, klReal (qDpi n q π D) (margD q D)) / Real.log L

/-- `E_Z[D_L(q_Z ‖ R_Z)]`. -/
noncomputable def eZ (n : ℕ) [NeZero n] (q : Word V → ℝ) (L : ℝ) : ℝ :=
  expect (coupling n q) (fun ω => klReal (qZ n q (Zc ω)) (RZ n (Zc ω))) / Real.log L

/-- `E log_L (1/w_Π)`. -/
noncomputable def eLogW (n : ℕ) [NeZero n] (q : Word V → ℝ) (L : ℝ) : ℝ :=
  expect (coupling n q) (fun ω => Real.log (1 / wPi n (partOf ω))) / Real.log L

/-- `∑_{i ∈ J} I_L(V_i^{(1)}; V_{<i}^{(1)} | Z)`, with `V^{(1)} = W^{(1)}` the first row of `W`. -/
noncomputable def chainMI (n : ℕ) [NeZero n] (q : Word V → ℝ) (L : ℝ) : ℝ :=
  (∑ i, cminf (coupling n q) (fun ω => Wc ω 0 i) (fun ω (i' : {i' : Fin l // i' < i}) => Wc ω 0 i'.1) Zc) /
    Real.log L

end Defs


def Lemma_6_8 : Prop :=
  ∀ (l : ℕ) (V : Fin l → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (n : ℕ) [NeZero n],
    1 ≤ l → ∀ q : Word V → ℝ, IsLaw q → ∀ L : ℝ, 1 < L →
    -- (a)
    (Real.log (n.factorial : ℝ) / Real.log L / n * expDefect n q -
        cent (coupling n q) partOf Vp / Real.log L ≤ gShuf n q L ∧
      ∀ s : ℝ, L ^ s ≤ (n : ℝ) →
        s * expDefect n q - cent (coupling n q) partOf Vp / Real.log L - l / Real.log L ≤ gShuf n q L) ∧
    -- (b)
    ((∀ ω, 0 < coupling n q ω → AbsCont (qZ n q (Zc ω)) (RZ n (Zc ω))) ∧
      (∀ ω, 0 < coupling n q ω → ∀ D ∈ (partOf ω).parts, AbsCont (qDpi n q (partOf ω) D) (margD q D)) ∧
      0 ≤ cTC n q L ∧ 0 ≤ nKL n q L ∧
      eZ n q L - l / Real.log L ≤ gShuf n q L ∧
      eLogW n q L - ent (coupling n q) partOf / Real.log L + cTC n q L + nKL n q L - l / Real.log L ≤
        eZ n q L - l / Real.log L ∧
      eZ n q L = chainMI n q L ∧
      ∀ s : ℝ, L ^ s ≤ (n : ℝ) →
        (∀ π : Finpartition (univ : Finset (Fin l)),
          wPi n π ≤ (n : ℝ) ^ (-defect π) ∧ (n : ℝ) ^ (-defect π) ≤ L ^ (-(s * defect π))) ∧
        s * expDefect n q - ent (coupling n q) partOf / Real.log L + cTC n q L + nKL n q L -
          l / Real.log L ≤ gShuf n q L) ∧
    -- (c)
    ent (coupling n q) partOf / Real.log L ≤
      Real.log l / Real.log L * expDefect n q + l * Real.log 2 / Real.log L +
        Real.log (l + 1) / Real.log L

/-- Lemma 6.8(c) alone (eq. (sec6-pi-entropy), used by Proposition 6.10(2)): the partition-entropy bound, the
last conjunct of `Lemma_6_8`. Stated separately because its proof uses nothing about the coupling. -/
def Lemma_6_8_c : Prop :=
  ∀ (l : ℕ) (V : Fin l → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (n : ℕ) [NeZero n],
    1 ≤ l → ∀ q : Word V → ℝ, IsLaw q → ∀ L : ℝ, 1 < L →
    ent (coupling n q) partOf / Real.log L ≤
      Real.log l / Real.log L * expDefect n q + l * Real.log 2 / Real.log L +
        Real.log (l + 1) / Real.log L

end LeanProofs.E142.ReplicaPermutation
