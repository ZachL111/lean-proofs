import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Statements: "Integrality of the Boolean factorial ratio of Chen and Wang" (open-conjectures-public,
problems/chen-wang-boolean, source commit ba5d7c6)

`[j] = 1 + q + ⋯ + q^(j-1)`, `[j]! = Π_{i=1}^j [i]` in `ℤ[q]`. A family of nonempty subsets of
`I = Fin n` with multiplicities is `c : Finset (Fin n) → ℕ` (the value at `∅` is not used);
`d_i = Σ_{S ∋ i} c_S`.
-/

namespace LeanProofs.OCP.ChenWangBoolean.Paper

open Finset Polynomial

/-- `[j]! = Π_{i=1}^{j} [i]`, with `[i] = Σ_{k<i} q^k`. -/
noncomputable def qFac (j : ℕ) : ℤ[X] := ∏ i ∈ range j, ∑ k ∈ range (i + 1), X ^ k

/-- The nonempty subsets of `Fin n`. -/
def nonempties (n : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset.erase ∅

/-- The degree `d_i = Σ_{S ∋ i} c_S`. -/
def deg {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) : ℕ := ∑ S ∈ nonempties n with i ∈ S, c S

/-- Theorem 1 (ratio, p. 1). Suppose all `d_i` equal `M`, `c_T ≥ c_S` for every `∅ ≠ T ⊆ S`, and
`c_S ≥ 1` whenever `1 ≤ |S| ≤ 3`. For every nonnegative integer vector `a`,
`Π_i [M a_i]! / Π_{S ≠ ∅} [a(S)]!^{c_S} ∈ ℤ[q]`; in particular the ordinary factorial ratio is an
integer. (`n ≥ 1`.) -/
def Theorem_1 : Prop :=
  ∀ (n : ℕ) (c : Finset (Fin n) → ℕ) (M : ℕ), 1 ≤ n → (∀ i, deg c i = M) →
    (∀ T S : Finset (Fin n), T.Nonempty → T ⊆ S → c S ≤ c T) →
    (∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ 3 → 1 ≤ c S) →
    ∀ a : Fin n → ℕ,
      (∏ S ∈ nonempties n, qFac (∑ i ∈ S, a i) ^ c S) ∣ ∏ i, qFac (M * a i) ∧
      (∏ S ∈ nonempties n, (∑ i ∈ S, a i).factorial ^ c S) ∣ ∏ i, (M * a i).factorial

/-- Proposition 3 (obstruct, p. 3). Let `n ≥ 2` and `d_1 > max_{i>1} d_i` in a simple family
(`c_S ∈ {0,1}`). If `d_1 ≥ 2`, the ratio `Π_i (d_i a_i)! / Π_S a(S)!^{c_S}` is nonintegral for
infinitely many positive integer vectors `a`. (Vertex `1` is `0 : Fin n`.) -/
def Proposition_3 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (c : Finset (Fin n) → ℕ), (∀ S, c S ≤ 1) →
    (∀ i : Fin n, i ≠ ⟨0, by omega⟩ → deg c i < deg c ⟨0, by omega⟩) → 2 ≤ deg c ⟨0, by omega⟩ →
    Set.Infinite {a : Fin n → ℕ | (∀ i, 0 < a i) ∧
      ¬ (∏ S ∈ nonempties n, (∑ i ∈ S, a i).factorial ^ c S) ∣ ∏ i, (deg c i * a i).factorial}

/-- Proposition 4 (capacity, p. 4). Let `A = (a_ij)` be a matrix of nonnegative integers with
nonzero rows and columns, `d_j = Σ_i a_ij`, `R` the rows that are not coordinate unit vectors, and
for `i ∈ R`: `w_i = Σ_j a_ij/d_j`, `D_i = lcm_{j : a_ij > 0} d_j / gcd(d_j, a_ij)`,
`η_i = 1 - w_i + 1/D_i`. If `η_i > 0` for every `i ∈ R` and `Σ_{i ∈ R} a_ij/η_i ≤ d_j` for each `j`,
then `Q_A(b) = Π_j [d_j b_j]! / Π_i [A_i b]!` belongs to `ℤ[q]` for every `b`. -/
def Proposition_4 : Prop :=
  ∀ (r c : ℕ) (A : Fin r → Fin c → ℕ), (∀ i, ∃ j, 0 < A i j) → (∀ j, ∃ i, 0 < A i j) →
    let d : Fin c → ℕ := fun j => ∑ i, A i j
    let R : Finset (Fin r) := {i | ¬ ∃ j₀, ∀ j, A i j = if j = j₀ then 1 else 0}
    let w : Fin r → ℚ := fun i => ∑ j, (A i j : ℚ) / d j
    let D : Fin r → ℕ := fun i => ({j | 0 < A i j} : Finset (Fin c)).lcm fun j => d j / Nat.gcd (d j) (A i j)
    let η : Fin r → ℚ := fun i => 1 - w i + 1 / (D i : ℚ)
    (∀ i ∈ R, 0 < η i) → (∀ j, ∑ i ∈ R, (A i j : ℚ) / η i ≤ d j) →
    ∀ b : Fin c → ℕ, (∏ i, qFac (∑ j, A i j * b j)) ∣ ∏ j, qFac (d j * b j)

end LeanProofs.OCP.ChenWangBoolean.Paper
