import LeanProofs.E142.ReplicaPermutation.Statements22
import Mathlib.Analysis.SpecialFunctions.Log.Base


open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

section Extensions

variable {G : Type*} [AddCommGroup G] [Fintype G] {𝒵 : Type*} [Fintype 𝒵]

/-- `B^{[u]}`: the set of all sums of at most `u` elements of `supp B`, including `0` (l.804). -/
def sumsUpTo (B : G → ℝ) (u : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ u ∧ (∀ x ∈ l, B x ≠ 0) ∧ l.sum = g}

/-- `supp A ⊂ N^{[u]} + Box_u` on `r` axes: there are `r` axes `g_1, …, g_r ∈ G` such that every point of the
support of `A` is a sum of at most `u` elements of `supp N` plus `∑ k_i g_i` with integers `|k_i| ≤ u` (l.804). -/
def SuppInBox (N A : G → ℝ) (u r : ℕ) : Prop :=
  ∃ axis : Fin r → G, ∀ a, A a ≠ 0 → ∃ s ∈ sumsUpTo N u, ∃ b ∈ intBox axis (fun _ => u), a = s + b

open Classical in
/-- The extension cost `p_N(A)` at scale `B_0` (eq. (sec2-ext-cost), l.1021-1024): `0` if `A = δ_0`, otherwise the
minimum of `r + B_0 (k + 2)` over integers `r, k ≥ 0` with `supp A ⊂ N^{[2^k]} + Box_{2^k}` on `r` axes. -/
noncomputable def extCost (B₀ : ℝ) (N A : G → ℝ) : ℝ :=
  if A = pointLaw 0 then 0
  else sInf {c : ℝ | ∃ r k : ℕ, SuppInBox N A (2 ^ k) r ∧ c = r + B₀ * (k + 2)}

/-- The profile `T_λ(N, X) = max_A [h_N(X) - h_{N+A}(X) - λ p_N(A)]` over symmetric noises `A` (l.1026-1027), in
bits. -/
noncomputable def profile (B₀ lam : ℝ) (N : G → ℝ) (r : G × 𝒵 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ A : G → ℝ, IsSymmLaw A ∧ v = scoreDrop N A r - lam * extCost B₀ N A}

/-- The doubling deficit `b_N(X) = 2 h_N(X) - h_N(X - X')` (l.1027), in bits. -/
noncomputable def dblDeficit (N : G → ℝ) (r : G × 𝒵 → ℝ) : ℝ :=
  2 * bit (labScore N r) - bit (labScore N (labSub r r))

/-- The additive doubling deficit `2 h_N(X) - h_N(X + X')` (l.1039), in bits. -/
noncomputable def addDeficit (N : G → ℝ) (r : G × 𝒵 → ℝ) : ℝ :=
  2 * bit (labScore N r) - bit (labScore N (labAdd r r))

end Extensions

/-- **Lemma 2.9** (`lem:sec2-small-doubling`, l.964-973). -/
def Lemma_2_9 : Prop :=
  ∀ α γ : ℝ, 0 < α → α ≤ 1 / 4 → 0 < γ → γ < 1 / 4 → ∃ δ : ℝ, 0 < δ ∧ ∃ C M₀ : ℝ,
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (P X : G → ℝ), IsSymmLaw P → IsLaw X →
    M ^ (-(1 / 4) : ℝ) ≤ bit (noiseScore P X) →
    bit (noiseScore P (lawConv X (lawNeg X))) ≤ (1 + δ) * bit (noiseScore P X) →
    ∃ B : G → ℝ, IsSymmLaw B ∧ bit (noiseScore (lawConv P B) X) ≤ γ * bit (noiseScore P X) ∧
      ∃ r k : ℕ, SuppInBox P B (2 ^ k) r ∧ (r : ℝ) ≤ C * bit (noiseScore P X) * M ^ α ∧
        (k : ℝ) ≤ C * Real.logb 2 M ^ 2

/-- **Lemma 2.10** (`lem:sec2-priced-deficit`, l.1034-1040): if `T_{M^{-ξ}}(N, X) = 0` then
`b_N(X) ≤ C(ξ) (h_N(X) + B_0 M^{-ξ/10}) / log_2 M`, and the additive deficit obeys the same bound with `2C(ξ)`. -/
def Lemma_2_10 : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ,
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
  ∀ B₀ : ℝ, 1 ≤ B₀ → B₀ ≤ 2 * M →
  ∀ (N : G → ℝ), IsSymmLaw N → ∀ (𝒵 : Type) [Fintype 𝒵] (r : G × 𝒵 → ℝ), IsLaw r →
    profile B₀ (M ^ (-ξ)) N r = 0 →
      dblDeficit N r ≤ C * (bit (labScore N r) + B₀ * M ^ (-ξ / 10)) / Real.logb 2 M ∧
      addDeficit N r ≤ 2 * C * (bit (labScore N r) + B₀ * M ^ (-ξ / 10)) / Real.logb 2 M

open Classical in
/-- **Theorem 2.11** (`thm:entropy-transport`, l.1157-1167). `h = h_N(X)`, `H_2 = h_N(X_1 - X_2)`,
`H_4 = h_N(X_1 - X_2 - X_3 + X_4)` (separate labels), `K = ⌈2^{M^α}⌉`. Hypotheses (i), (ii) as printed. The label
`F` consists of the label list `L = (Z_1, …, Z_4)` and the four edge differences `X_1 - X_2`, `X_3 - X_4`,
`X_1 - X_3`, `X_2 - X_4` observed through fresh independent `N` errors; it is written over an arbitrary finite
probability space carrying four i.i.d. copies and four independent errors (indices `0, …, 3`). -/
def Theorem_2_11 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ M₀ : ℝ,
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (N : G → ℝ), IsSymmLaw N → ∀ (𝒵 : Type) [Fintype 𝒵] (r : G × 𝒵 → ℝ), IsLaw r → ∀ E : ℝ, 0 ≤ E →
    (∀ (rk : ℕ) (A : G → ℝ), IsSymmLaw A → SuppInBox N A ⌈(2 : ℝ) ^ (M ^ α)⌉₊ rk →
      scoreDrop N A r ≤ E + rk * M ^ (-α)) →
    (∀ A : G → ℝ, IsSymmLaw A → SuppInBox N A ⌈(2 : ℝ) ^ (M ^ α)⌉₊ 0 →
      scoreDrop N A (labSub (labSub r r) (labSub r r)) ≤ E) →
    (∀ (Ω : Type) [Fintype Ω] (P : Ω → ℝ) (X : Fin 4 → Ω → G) (Z : Fin 4 → Ω → 𝒵) (Er : Fin 4 → Ω → G),
      IsLaw P →
      (∀ (xz : Fin 4 → G × 𝒵) (e : Fin 4 → G),
        pr P (fun ω => ((fun j => (X j ω, Z j ω)), fun j => Er j ω)) (xz, e) =
          (∏ j, r (xz j)) * ∏ j, N (e j)) →
      bit (labScore N (pr P fun ω => (X 0 ω, ((fun j => Z j ω),
          (X 0 ω - X 1 ω + Er 0 ω, X 2 ω - X 3 ω + Er 1 ω, X 0 ω - X 2 ω + Er 2 ω,
            X 1 ω - X 3 ω + Er 3 ω))))) ≤
        C * (E + (1 + bit (labScore N r)) * M ^ (-c))) ∧
    bit (labScore N (labSub (labSub r r) (labSub r r))) - 4 * bit (labScore N (labSub r r)) +
        4 * bit (labScore N r) ≤ C * (E + (1 + bit (labScore N r)) * M ^ (-c))

/-- The index set of the observations of Theorem 2.12(c) for a partition of the `n` coordinate bits given by
`part : Fin n → Fin n` (bit `i` lies in the part named `part i`): pairs `(B, u)` of a nonempty part `B` and
`u ∈ {0,1}^B`, with `u` written as a function on all bits that vanishes off `B`. -/
def ObsIdx {n : ℕ} (part : Fin n → Fin n) : Type :=
  {p : Fin n × (Fin n → Bool) // (∃ i, part i = p.1) ∧ ∀ i, part i ≠ p.1 → p.2 i = false}

noncomputable instance {n : ℕ} (part : Fin n → Fin n) : Fintype (ObsIdx part) := by
  unfold ObsIdx; classical exact inferInstance

open Classical in
/-- The assertion of Theorem 2.12 for given constants `c`, `C` and threshold `M₀` (so that Theorem 2.16(b), which
uses "`c`, `C` from Theorem 2.12", can refer to them). `q = 2^J ≤ M^D`, `J ≥ 1`, `1 ≤ H_0 ≤ 2M` (bits),
`T = N + A`, `e_j = 2^{-j} h_T(S_j)`, `f_j = min(e_j, H_0)`.
(a) support and rank bound (sec2-interp-support). (b) second differences (sec2-second-diff), chord interpolation
(sec2-chord), and the comparison with positive sums of `2^{j-1}` copies at `N` and at `T`.
(c) array margin reconstruction (sec2-margin-recon): if `h_N(X | Z) ≤ H_0`, then for `1 ≤ n ≤ J` and any
partition of the `n` coordinate bits, with `O_{B,u} = ∑_{v|_B = u} (-1)^{|v|} X_v + T_{B,u}`,
`h_T((X_v)_v | L, O) ≤ C 2^n H_0 M^{-c/2}`. -/
def Thm212Body (D σ c C M₀ : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (𝒵 : Type) [Fintype 𝒵] (r : G × 𝒵 → ℝ), IsLaw r → ∀ N : G → ℝ, IsSymmLaw N →
  ∀ (J : ℕ) (H₀ : ℝ), 1 ≤ J → (2 : ℝ) ^ J ≤ M ^ D → 1 ≤ H₀ → H₀ ≤ 2 * M →
  ∃ A : G → ℝ, IsSymmLaw A ∧
    (∃ rk : ℕ, SuppInBox N A ⌈(2 : ℝ) ^ (M ^ σ)⌉₊ rk ∧ (rk : ℝ) ≤ H₀ * 2 ^ J * M ^ σ) ∧
    (∀ j : ℕ, j + 2 ≤ J →
      min (bit (labScore (lawConv N A) (cubeDiff r (j + 2))) / 2 ^ (j + 2)) H₀ -
          2 * min (bit (labScore (lawConv N A) (cubeDiff r (j + 1))) / 2 ^ (j + 1)) H₀ +
          min (bit (labScore (lawConv N A) (cubeDiff r j)) / 2 ^ j) H₀ ≤ C * H₀ * M ^ (-c)) ∧
    (∀ u j v : ℕ, u < j → j < v → v ≤ J →
      (1 - ((j : ℝ) - u) / ((v : ℝ) - u)) * min (bit (labScore (lawConv N A) (cubeDiff r u)) / 2 ^ u) H₀ +
          ((j : ℝ) - u) / ((v : ℝ) - u) * min (bit (labScore (lawConv N A) (cubeDiff r v)) / 2 ^ v) H₀ -
          C * H₀ * M ^ (-c / 2) ≤
        min (bit (labScore (lawConv N A) (cubeDiff r j)) / 2 ^ j) H₀) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ J →
      bit (labScore (lawConv N A) (cubeDiff r j)) / 2 ^ j ≤
          bit (labScore N (iidSum r (2 ^ (j - 1)))) / 2 ^ (j - 1) ∧
      bit (labScore (lawConv N A) (cubeDiff r j)) / 2 ^ j ≤
          bit (labScore (lawConv N A) (iidSum r (2 ^ (j - 1)))) / 2 ^ (j - 1)) ∧
    (bit (labScore N r) ≤ H₀ → ∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ part : Fin n → Fin n,
      ∀ (Ω : Type) [Fintype Ω] (P : Ω → ℝ) (X : (Fin n → Bool) → Ω → G) (Z : (Fin n → Bool) → Ω → 𝒵)
        (Tn : ObsIdx part → Ω → G), IsLaw P →
      (∀ (xz : (Fin n → Bool) → G × 𝒵) (t : ObsIdx part → G),
        pr P (fun ω => ((fun v => (X v ω, Z v ω)), fun p => Tn p ω)) (xz, t) =
          (∏ v, r (xz v)) * ∏ p, lawConv N A (t p)) →
      bit (labScore (prodNoise (Fin n → Bool) (lawConv N A))
          (pr P fun ω => ((fun v => X v ω), ((fun v => Z v ω),
            fun p : ObsIdx part =>
              (∑ v : Fin n → Bool, if (∀ i, part i = p.1.1 → v i = p.1.2 i) then
                (if cubeNeg n v then -X v ω else X v ω) else 0) + Tn p ω)))) ≤
        C * 2 ^ n * H₀ * M ^ (-c / 2))

/-- **Theorem 2.12** (`thm:entropy-interp`, l.1231-1256): for `D > 0`, `0 < σ ≤ 1` there are `c, C > 0` depending
only on `(D, σ)` such that `Thm212Body` holds for all large `M`. -/
def Theorem_2_12 : Prop :=
  ∀ D σ : ℝ, 0 < D → 0 < σ → σ ≤ 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ M₀ : ℝ, Thm212Body D σ c C M₀

end LeanProofs.E142.ReplicaPermutation
