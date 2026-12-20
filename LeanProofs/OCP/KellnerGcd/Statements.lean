import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements: Counterexamples to Kellner's gcd conjecture for consecutive power sums

Paper: open-conjectures-public commit ba5d7c6, `problems/kellner-gcd/main.tex` (Z. J. Lewis, 17 Dec 2026).
Only definitions and closed `Prop` statements live here.

Conventions of the paper (Section 1): `S_k(m) = ∑_{1 ≤ j < m} j^k`, `B_k = N_k / D_k` in lowest terms with
`D_k > 0`, `g_k(m) = gcd(S_k(m), S_k(m+1)) / m`, `M_k = max_{m ≥ 1} g_k(m)`.
A claim `M_k ≥ X` is stated as `∃ m ≥ 1, g_k(m) ≥ X`, which is equivalent because `M_k` is a maximum
over `m ≥ 1` (see the notes file).
-/

namespace LeanProofs.OCP.KellnerGcd

open Filter Topology

/-- `S_k(m) = ∑_{1 ≤ j < m} j^k`. -/
def powSum (k m : ℕ) : ℕ := ∑ j ∈ Finset.Ico 1 m, j ^ k

/-- `|N_k|`, the absolute value of the numerator of the Bernoulli number `B_k` (Mathlib's `bernoulli`,
with `B_1 = -1/2`; the paper uses only even `k ≥ 4`). -/
def numAbs (k : ℕ) : ℕ := (bernoulli k).num.natAbs

/-- `D_k`, the positive denominator of `B_k`. -/
def den (k : ℕ) : ℕ := (bernoulli k).den

/-- `g_k(m) = gcd(S_k(m), S_k(m+1)) / m`, as a real number. -/
noncomputable def g (k m : ℕ) : ℝ := (Nat.gcd (powSum k m) (powSum k (m + 1)) : ℝ) / (m : ℝ)

/-- `A_k = k(k-1)/6 · B_{k-2}` (equation (2) of the paper). -/
def A (k : ℕ) : ℚ := (k : ℚ) * ((k : ℚ) - 1) / 6 * bernoulli (k - 2)

/-- Reduction modulo `p` of a rational number, `num · den⁻¹` in `ZMod p`. Used only for `p`-integral
rationals, where it is the residue in the local ring. -/
def ratMod (p : ℕ) (x : ℚ) : ZMod p := (x.num : ZMod p) * ((x.den : ZMod p))⁻¹

/-- The exceptional case of Lemma 2: `k ≥ 4` even (standing convention), `p ≥ 7` prime,
`n = v_p(B_k) = 2e ≥ 1` (so `e ≥ 1`), `v_p(A_k) = 0` (`A_k` a `p`-adic unit, in particular nonzero), and
`-B_k / (p^{2e} A_k)` is a nonzero square modulo `p`. -/
def Exceptional (k p e : ℕ) : Prop :=
  4 ≤ k ∧ Even k ∧ p.Prime ∧ 7 ≤ p ∧ 1 ≤ e ∧
  padicValRat p (bernoulli k) = 2 * e ∧ A k ≠ 0 ∧ padicValRat p (A k) = 0 ∧
  ∃ y : ZMod p, y ≠ 0 ∧ ratMod p (-(bernoulli k) / ((p : ℚ) ^ (2 * e) * A k)) = y ^ 2

/-- Natural density `d` of a set of positive integers: `|A ∩ [1, n]| / n → d`. -/
def HasNatDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((S ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) atTop (𝓝 d)

/-- `limsup_{k → ∞, P k} log M_k / log |N_k| ≥ 3/2`, written without `M_k`: for every `ε > 0` there are
arbitrarily large `k` with `P k` and some `m ≥ 1` such that `log g_k(m) ≥ (3/2 - ε) log |N_k|`. -/
def LimsupAtLeastThreeHalves (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ P k ∧
    ∃ m : ℕ, 0 < m ∧ (3 / 2 - ε) * Real.log (numAbs k) ≤ Real.log (g k m)

/-- `K = 2 lcm(1, …, 100042)`. -/
def Kbig : ℕ := 2 * (Finset.Icc 1 100042).lcm id

/-- Theorem 1 (page 1). There is a set of positive integers `k` of natural density `1/2736`, all even, on
which `M_k ≥ |N_k| 37^{k-3}`. In particular this holds whenever `k ≡ 284 (mod 49284)`. Moreover
`limsup_{k → ∞, 2 ∣ k} log M_k / log |N_k| ≥ 3/2`, and the limsup bound still holds on restricting to multiples
of `2 lcm(1, …, 100042)`. -/
def Theorem_1 : Prop :=
  (∃ T : Set ℕ, (∀ k ∈ T, 0 < k ∧ Even k ∧
      ∃ m : ℕ, 0 < m ∧ (numAbs k : ℝ) * (37 : ℝ) ^ ((k : ℤ) - 3) ≤ g k m) ∧
    HasNatDensity T (1 / 2736)) ∧
  (∀ k : ℕ, 0 < k → k % 49284 = 284 →
      ∃ m : ℕ, 0 < m ∧ (numAbs k : ℝ) * (37 : ℝ) ^ ((k : ℤ) - 3) ≤ g k m) ∧
  LimsupAtLeastThreeHalves (fun k => Even k) ∧
  LimsupAtLeastThreeHalves (fun k => Kbig ∣ k)

/-- Proposition 4 (page 4). For every `k, p, e` in the exceptional case of Lemma 2 and any positive integer
`H` there is an `m` with `gcd(m, D_k) = 1`, `v_p(m) = e`, `g_k(m) ≥ |N_k| p^{e(k-3)}` and
`S_k(m) ≡ m^k (mod H)`. For the second row (`p = 200087`) with `K ∣ k`, every such `m` has no prime divisor
below `200087`. Reading of "the second row": the second row of the table in Section 4 (`p = 200087`,
`r = 29515006016`). The second clause is stated for `p = 200087` and every `k, e` in the exceptional case with
`K ∣ k`, not only for the `k` in the progression built from that row's `r`; this is the stronger of the two
readings and implies the other. -/
def Proposition_4 : Prop :=
  (∀ k p e : ℕ, Exceptional k p e → ∀ H : ℕ, 0 < H →
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m (den k) ∧ padicValNat p m = e ∧
      (numAbs k : ℝ) * (p : ℝ) ^ (e * (k - 3)) ≤ g k m ∧ powSum k m ≡ m ^ k [MOD H]) ∧
  (∀ k e : ℕ, Exceptional k 200087 e → Kbig ∣ k → ∀ H m : ℕ, 0 < H → 0 < m →
    Nat.Coprime m (den k) → padicValNat 200087 m = e →
    (numAbs k : ℝ) * (200087 : ℝ) ^ (e * (k - 3)) ≤ g k m → powSum k m ≡ m ^ k [MOD H] →
    ∀ q : ℕ, q.Prime → q ∣ m → 200087 ≤ q)

/-- Theorem 5 (page 5). For `p = 37` and every `k = 284 + 36 p^3 n`, `n ≥ 0`, some positive integer `m`
satisfies `m |N_k| p^{k-3} ∣ gcd(S_k(m), S_k(m+1))`. Consequently, given any `r, C ∈ ℕ`, there are even
`k ≥ 10` with `k > C` and positive `m` for which `g_k(m) > |N_k| (log |N_k|)^r`. -/
def Theorem_5 : Prop :=
  (∀ n : ℕ, ∃ m : ℕ, 0 < m ∧
    m * numAbs (284 + 36 * 37 ^ 3 * n) * 37 ^ (284 + 36 * 37 ^ 3 * n - 3) ∣
      Nat.gcd (powSum (284 + 36 * 37 ^ 3 * n) m) (powSum (284 + 36 * 37 ^ 3 * n) (m + 1))) ∧
  (∀ r C : ℕ, ∃ k m : ℕ, Even k ∧ 10 ≤ k ∧ C < k ∧ 0 < m ∧
    (numAbs k : ℝ) * (Real.log (numAbs k)) ^ r < g k m)

end LeanProofs.OCP.KellnerGcd
