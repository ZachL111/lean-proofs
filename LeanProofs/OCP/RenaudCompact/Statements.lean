import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements: "Compactness of extremal union-closed families fails" (open-conjectures-public,
problems/renaud-compact, source commit ba5d7c6)

Families are finite sets of distinct finite sets over an arbitrary ground type. `f(𝓕)` is the maximum,
over the points of `⋃𝓕`, of the number of members containing the point.
-/

namespace LeanProofs.OCP.RenaudCompact.Paper

open Finset

variable {α : Type} [DecidableEq α]

/-- Union closure. -/
def UC (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- The number of members containing `x`. -/
def freq (F : Finset (Finset α)) (x : α) : ℕ := #{A ∈ F | x ∈ A}

/-- `⋃ 𝓕`. -/
def pts (F : Finset (Finset α)) : Finset α := F.sup id

/-- `f(𝓕)`: the maximum frequency over the points of `⋃ 𝓕`. -/
def maxFreq (F : Finset (Finset α)) : ℕ := (pts F).sup (freq F)

/-- Separating: any two points of `⋃ 𝓕` have different membership columns. -/
def Separating (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ pts F, ∀ y ∈ pts F, x ≠ y → ∃ A ∈ F, (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)

/-- `𝓐 = {1, 2, 12, 123, 1234}`. -/
def famA : Finset (Finset ℕ) := {{1}, {2}, {1, 2}, {1, 2, 3}, {1, 2, 3, 4}}

/-- `𝓕 = 𝓐 ∪ {∅}`. -/
def famF : Finset (Finset ℕ) := insert ∅ famA

/-- Theorem 1 (small, p. 1). `𝓐` is extremal among union-closed families of five nonempty sets
(Renaud's convention) and `𝓕` among union-closed families of six sets (empty set allowed); the
inclusion order of `𝓐` does not embed in the three-cube (into subsets of a 3-set, no closure
condition, empty set allowed); `𝓕` is noncompact (`2^(k-1) < n ≤ 2^k` fails for `k = 4` points,
`n = 6`); both families separate all four points. -/
def Theorem_1 : Prop :=
  (UC famA ∧ famA.card = 5 ∧ (∀ A ∈ famA, A.Nonempty) ∧
    ∀ (β : Type) [DecidableEq β] (G : Finset (Finset β)), UC G → G.card = 5 → (∀ A ∈ G, A.Nonempty) →
      maxFreq famA ≤ maxFreq G) ∧
  (UC famF ∧ famF.card = 6 ∧
    ∀ (β : Type) [DecidableEq β] (G : Finset (Finset β)), UC G → G.card = 6 → maxFreq famF ≤ maxFreq G) ∧
  (¬ ∃ g : Finset ℕ → Finset (Fin 3), ∀ X ∈ famA, ∀ Y ∈ famA, g X ⊆ g Y ↔ X ⊆ Y) ∧
  (pts famF).card = 4 ∧ ¬ (2 ^ ((pts famF).card - 1) < famF.card ∧ famF.card ≤ 2 ^ (pts famF).card) ∧
  pts famA = {1, 2, 3, 4} ∧ pts famF = {1, 2, 3, 4} ∧ Separating famA ∧ Separating famF

/-- `φ(n)`: the minimum of `f` over union-closed families of `n` sets (empty set allowed); the ground
set is taken to be `ℕ`, which loses nothing since families are finite. -/
noncomputable def phi (n : ℕ) : ℕ :=
  sInf {m | ∃ G : Finset (Finset ℕ), UC G ∧ G.card = n ∧ maxFreq G = m}

/-- Extremal: a union-closed family of `n` sets attaining `φ(n)`. -/
def Extremal (F : Finset (Finset ℕ)) : Prop := UC F ∧ maxFreq F = phi F.card

/-- `n` is a failure: some separating extremal family of `n` sets contains `∅` and the inclusion order
of `𝓕 \ {∅}` does not embed in the `k`-cube, `k = ⌈log₂ n⌉`. -/
def Failure (n : ℕ) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card = n ∧ Extremal F ∧ Separating F ∧ ∅ ∈ F ∧
    ¬ ∃ g : Finset ℕ → Finset (Fin (Nat.clog 2 n)),
      ∀ X ∈ F.erase ∅, ∀ Y ∈ F.erase ∅, g X ⊆ g Y ↔ X ⊆ Y

/-- Theorem 3 (many, p. 3). The number of failures at most `N` is at least
`N/2 - 1 - 2⌈log₂ N⌉` for `N ≥ 2`. -/
def Theorem_3 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ((N : ℝ) / 2 - 1 - 2 * Nat.clog 2 N ≤ (Nat.card {n : ℕ // n ≤ N ∧ Failure n} : ℝ))

/-- Frankl's union-closed sets conjecture: every union-closed family with a nonempty member has a
point in at least half of the members. -/
def Frankl : Prop :=
  ∀ G : Finset (Finset ℕ), UC G → (∃ A ∈ G, A.Nonempty) → ∃ x, G.card ≤ 2 * freq G x

/-- Theorem 4 (limit, p. 4). For each fixed `q ≥ 2`,
`φ(n)/n ≤ φ(q)/q + O_q(log log n / log n)` as `n → ∞`. Consequently `φ(n)/n → θ = inf_{q ≥ 2} φ(q)/q`.
If Frankl's conjecture fails, every sufficiently large `n` admits a counterexample, and the failures
of Section 3 have density one. -/
def Theorem_4 : Prop :=
  (∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    (phi n : ℝ) / n ≤ (phi q : ℝ) / q + C * (Real.log (Real.log n) / Real.log n)) ∧
  Filter.Tendsto (fun n : ℕ => (phi n : ℝ) / n) Filter.atTop
    (nhds (⨅ q : {q : ℕ // 2 ≤ q}, (phi q : ℝ) / q)) ∧
  (¬ Frankl →
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ G : Finset (Finset ℕ), UC G ∧ G.card = n ∧ (∃ A ∈ G, A.Nonempty) ∧
      ∀ x, 2 * freq G x < G.card) ∧
    Filter.Tendsto (fun N : ℕ => (Nat.card {n : ℕ // n ≤ N ∧ Failure n} : ℝ) / N) Filter.atTop (nhds 1))

end LeanProofs.OCP.RenaudCompact.Paper
