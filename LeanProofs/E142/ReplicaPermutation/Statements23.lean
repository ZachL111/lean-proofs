import LeanProofs.Common.EntropyRV3
import LeanProofs.E142.ReplicaPermutation.Statements22b
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy


open Finset
open scoped BigOperators Pointwise

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

section Background

variable {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
variable {G 𝓕 Λ α β : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq 𝓕] [DecidableEq Λ]
  [DecidableEq α] [DecidableEq β]

/-- `i(B) = I(X; B)` for `X = (Y, F)`, `B = (L, W)` (eq. (sec2-K1)). -/
noncomputable def bgI (Y : Ω → G) (F : Ω → 𝓕) (L : Ω → Λ) (W : Ω → G) : ℝ :=
  minf P (fun ω => (Y ω, F ω)) (fun ω => (L ω, W ω))

/-- `t(B) = H(Y | F, L, W + Y)` (eq. (sec2-K1)). -/
noncomputable def bgT (Y : Ω → G) (F : Ω → 𝓕) (L : Ω → Λ) (W : Ω → G) : ℝ :=
  cent P Y (fun ω => (F ω, L ω, W ω + Y ω))

/-- `u(B) = H(Y | F) - i(B) - t(B)` (eq. (sec2-K1)). -/
noncomputable def bgU (Y : Ω → G) (F : Ω → 𝓕) (L : Ω → Λ) (W : Ω → G) : ℝ :=
  cent P Y F - bgI P Y F L W - bgT P Y F L W

/-- `Φ(B) = H(W + Y | L, F) - H(W | L)` (eq. (sec2-K1)). -/
noncomputable def bgPhi (Y : Ω → G) (F : Ω → 𝓕) (L : Ω → Λ) (W : Ω → G) : ℝ :=
  cent P (fun ω => W ω + Y ω) (fun ω => (L ω, F ω)) - cent P W L

/-- `X_1, …, X_l` are conditionally independent copies of `X` given `B`, and independent of `X` given `B`. -/
def CondCopies (X : Ω → α) (B : Ω → β) {l : ℕ} (Xs : Fin l → Ω → α) : Prop :=
  ∀ (x : α) (b : β) (xs : Fin l → α),
    pr P (fun ω => (X ω, B ω, fun a => Xs a ω)) (x, b, xs) * pr P B b ^ l =
      pr P (fun ω => (X ω, B ω)) (x, b) * ∏ a, pr P (fun ω => (X ω, B ω)) (xs a, b)

/-- Independence of two random variables. -/
def IndepRV (U : Ω → α) (V : Ω → β) : Prop :=
  ∀ u v, pr P (fun ω => (U ω, V ω)) (u, v) = pr P U u * pr P V v

end Background

open Classical in
/-- **Lemma 2.14** (`lem:sec2-private-bg`, l.1306-1326), parts (a), (b), (c). -/
def Lemma_2_14 : Prop :=
  ∀ (G 𝓕 Λ Ω : Type) [AddCommGroup G] [Fintype G] [Fintype 𝓕] [Fintype Λ] [Fintype Ω] (P : Ω → ℝ), IsLaw P →
  ∀ (Y : Ω → G) (F : Ω → 𝓕) (L : Ω → Λ) (W : Ω → G),
    (bgPhi P Y F L W = bgU P Y F L W + minf P F L ∧
      bgI P Y F L W ≤ bgU P Y F L W + 2 * bgI P Y F L W ∧ 0 ≤ bgI P Y F L W) ∧
    (∀ (Y' : Ω → G) (F' : Ω → 𝓕),
      CondCopies P (fun ω => (Y ω, F ω)) (fun ω => (L ω, W ω)) (fun (_ : Fin 1) ω => (Y' ω, F' ω)) →
      0 ≤ bgI P Y F L W - bgI P Y F (fun ω => (L ω, F' ω)) (fun ω => W ω + Y' ω) ∧
      bgT P Y F L W - (bgI P Y F L W - bgI P Y F (fun ω => (L ω, F' ω)) (fun ω => W ω + Y' ω)) ≤
        bgT P Y F (fun ω => (L ω, F' ω)) (fun ω => W ω + Y' ω) ∧
      bgU P Y F (fun ω => (L ω, F' ω)) (fun ω => W ω + Y' ω) +
          2 * bgI P Y F (fun ω => (L ω, F' ω)) (fun ω => W ω + Y' ω) ≤
        bgU P Y F L W + 2 * bgI P Y F L W) ∧
    (∀ (Y' : Ω → G) (F' : Ω → 𝓕) (l : ℕ) (Ys : Fin l → Ω → G) (Fs : Fin l → Ω → 𝓕) (Nv : Ω → G),
      CondCopies P (fun ω => (Y ω, F ω)) (fun ω => (L ω, W ω)) (fun (_ : Fin 1) ω => (Y' ω, F' ω)) →
      CondCopies P (fun ω => (Y ω, F ω)) (fun ω => (L ω, W ω)) (fun a ω => (Ys a ω, Fs a ω)) →
      IndepRV P Nv (fun ω => ((Y ω, F ω), (L ω, W ω), fun a => (Ys a ω, Fs a ω))) →
      bgPhi P Y F (fun ω => (L ω, fun a => Fs a ω)) (fun ω => W ω + ∑ a, Ys a ω + Nv ω) ≤
        bgU P Y F L W + bgI P Y F L W +
          l * (bgI P Y F L W - bgI P Y F (fun ω => (L ω, F' ω)) (fun ω => W ω + Y' ω)))

open Classical in
/-- **Lemma 2.15** (`lem:sec2-private-iid`, l.1358-1367). `ρ₀` is the joint law of `(X, B_0) = ((Y, F), (L_0, W_0))`;
`P_* = Φ(B_0) + 2 i(B_0)`, `b_0 = h_N(W_0 | L_0)`, `ρ = (ln(K/D))^{1/3} ≥ 4`. There is a channel `κ` from `B_0`
such that `E[e_K(L(X | B^*))] ≤ (1 + 6/ρ) P_* + (1/ρ)(b_0/D)`, with `e_K(P) = (1/K) h_N(∑_{a ≤ K} Y_a | F_1..F_K)`. -/
def Lemma_2_15 : Prop :=
  ∀ (G 𝓕 Λ : Type) [AddCommGroup G] [Fintype G] [Fintype 𝓕] [Fintype Λ]
    (ρ₀ : (G × 𝓕) × (Λ × G) → ℝ) (N : G → ℝ), IsLaw ρ₀ → IsLaw N →
  ∀ (D : ℝ) (K : ℕ), 1 ≤ D → D < K → 4 ≤ Real.log (K / D) ^ ((1 : ℝ) / 3) →
  ∃ (𝓑 : Type) (_ : Fintype 𝓑) (κ : Λ × G → 𝓑 → ℝ), (∀ b₀, IsLaw (κ b₀)) ∧
    ∑ b : 𝓑, (∑ x, ∑ b₀, ρ₀ (x, b₀) * κ b₀ b) *
        (labScore N (iidSum (fun x => (∑ b₀, ρ₀ (x, b₀) * κ b₀ b) / ∑ x', ∑ b₀, ρ₀ (x', b₀) * κ b₀ b) K) / K) ≤
      (1 + 6 / Real.log (K / D) ^ ((1 : ℝ) / 3)) *
          (bgPhi ρ₀ (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.2.2) +
            2 * bgI ρ₀ (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2.1) (fun ω => ω.2.2)) +
        1 / Real.log (K / D) ^ ((1 : ℝ) / 3) * (labScore N (pr ρ₀ fun ω => (ω.2.2, ω.2.1)) / D)

section CondScores

variable {G : Type*} [AddCommGroup G] [Fintype G]

open Classical in
/-- `h_{𝒩}(V | C, lab)` for a noise prescribed by the conditioning: the average over `ω` of the score, at the noise
`𝒩 ω`, of the conditional law of `(V, lab)` given `C = C(ω)`. (`𝒩` is meant to be constant on the fibres of `C`.) -/
noncomputable def condScore {Ω γ β : Type*} [Fintype Ω] [Fintype β] (P : Ω → ℝ) (C : Ω → γ)
    (𝒩 : Ω → G → ℝ) (V : Ω → G) (lab : Ω → β) : ℝ :=
  ∑ ω, P ω * labScore (𝒩 ω) (pr (condP P C (C ω)) fun ω' => (V ω', lab ω'))

open Classical in
/-- `E[e_K(L(X | C))]` at a noise prescribed by the conditioning: the average over `ω` of
`(1/K) h_{𝒩 ω}(∑_{a ≤ K} Y_a | F_1, …, F_K)` for i.i.d. draws `(Y_a, F_a)` from the conditional law of `X` given
`C = C(ω)`. -/
noncomputable def condIidScore {Ω γ 𝓕 : Type*} [Fintype Ω] [Fintype 𝓕] (P : Ω → ℝ) (C : Ω → γ)
    (𝒩 : Ω → G → ℝ) (X : Ω → G × 𝓕) (K : ℕ) : ℝ :=
  ∑ ω, P ω * (labScore (𝒩 ω) (iidSum (pr (condP P C (C ω)) X) K) / K)

end CondScores

open Classical in
/-- **Theorem 2.16** (`thm:cond-private-sums`, l.1400-1424), parts (a) and (b). See the file header for the
reading. `ρ` is the joint law of `(A, X_1, …, X_n)`, `X_i = (Y_i, F_i)`; `Z_i = X_{<i}`;
`B_{0i} = (F_{<i}, ∑_{t<i} Y_t + R)`. -/
def Theorem_2_16 : Prop :=
  ∀ (G 𝓕 𝒜 : Type) [AddCommGroup G] [Fintype G] [Fintype 𝓕] [Fintype 𝒜] (n : ℕ)
    (ρ : 𝒜 × (Fin n → G × 𝓕) → ℝ) (R N : 𝒜 → G → ℝ), IsLaw ρ → (∀ a, IsLaw (R a)) → (∀ a, IsLaw (N a)) →
  ∀ Dbg Hbg : ℝ, 1 ≤ Dbg → 0 < Hbg →
    -- (sec2-bg-bound)
    (∀ i : Fin n,
      condScore (fun ω : (𝒜 × (Fin n → G × 𝓕)) × G => ρ ω.1 * R ω.1.1 ω.2) (fun ω => ω.1.1)
        (fun ω => N ω.1.1) (fun ω => (∑ t : Fin n, if t < i then (ω.1.2 t).1 else 0) + ω.2)
        (fun ω => preRV (fun ω' : (𝒜 × (Fin n → G × 𝓕)) × G => fun t => (ω'.1.2 t).2) i ω) ≤ Dbg * Hbg) →
  ∀ K : ℕ, Dbg < K → 4 ≤ Real.log (K / Dbg) ^ ((1 : ℝ) / 3) →
  ∃ (𝓑 : Type) (_ : Fintype 𝓑) (κ : Fin n → 𝒜 × (Fin n → G × 𝓕) → 𝓑 → ℝ),
    (∀ i ω, IsLaw (κ i ω)) ∧
    (∀ i (ω ω' : 𝒜 × (Fin n → G × 𝓕)), ω.1 = ω'.1 → (∀ t, t < i → ω.2 t = ω'.2 t) → κ i ω = κ i ω') ∧
    -- (sec2-K5)
    ∑ i, condIidScore (fun ω : (𝒜 × (Fin n → G × 𝓕)) × 𝓑 => ρ ω.1 * κ i ω.1 ω.2) (fun ω => (ω.1.1, ω.2))
        (fun ω => N ω.1.1) (fun ω => ω.1.2 i) K ≤
      (1 + 6 / Real.log (K / Dbg) ^ ((1 : ℝ) / 3)) *
          (condScore ρ (fun ω => ω.1) (fun ω => R ω.1) (fun ω => ∑ i, (ω.2 i).1) (fun ω i => (ω.2 i).2) +
            2 * (∑ i, cent ρ (fun ω => ω.2 i) (fun ω => ω.1) - cent ρ (fun ω => ω.2) (fun ω => ω.1))) +
        n * Hbg / Real.log (K / Dbg) ^ ((1 : ℝ) / 3) ∧
    -- part (b)
    ∀ (Dlen σ c C M₀ : ℝ), 0 < Dlen → 0 < σ → σ ≤ 1 → Thm212Body Dlen σ c C M₀ →
    ∀ M : ℝ, M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M → (∀ a, IsSymmLaw (N a)) →
    ∀ j₀ J : ℕ, K = 2 ^ j₀ → (2 : ℝ) ^ J ≤ M ^ Dlen → j₀ + 1 < J →
    ∀ u : ℝ, Real.log 2 ≤ u → u ≤ (2 * M - 1) * Real.log 2 →
      (∀ i (ω : 𝒜 × (Fin n → G × 𝓕)) (b : 𝓑), ρ ω * κ i ω b ≠ 0 →
        labScore (N ω.1)
          (pr (condP (fun ω' : (𝒜 × (Fin n → G × 𝓕)) × 𝓑 => ρ ω'.1 * κ i ω'.1 ω'.2)
            (fun ω' => (ω'.1.1, ω'.2)) (ω.1, b)) fun ω' => ω'.1.2 i) ≤ u) →
    ∃ Δ : Fin n → 𝒜 × (Fin n → G × 𝓕) → G → ℝ,
      (∀ i ω, IsSymmLaw (Δ i ω)) ∧
      (∀ i (ω ω' : 𝒜 × (Fin n → G × 𝓕)), ω.1 = ω'.1 → (∀ t, t < i → ω.2 t = ω'.2 t) → Δ i ω = Δ i ω') ∧
      -- (sec2-K6-rank)
      (∀ i ω, ∃ rk : ℕ, SuppInBox (N ω.1) (Δ i ω) ⌈(2 : ℝ) ^ (M ^ σ)⌉₊ rk ∧
        (rk : ℝ) ≤ (1 + u / Real.log 2) * 2 ^ J * M ^ σ) ∧
      -- (sec2-K6)
      (1 - ((j₀ : ℝ) + 1) / J) *
          ∑ i : Fin n, condScore ρ (fun ω => (ω.1, preRV (fun ω' : 𝒜 × (Fin n → G × 𝓕) => ω'.2) i ω))
            (fun ω => lawConv (N ω.1) (Δ i ω)) (fun ω => (ω.2 i).1) (fun ω => (ω.2 i).2) ≤
        (1 + 6 / Real.log (K / Dbg) ^ ((1 : ℝ) / 3)) *
            (condScore ρ (fun ω => ω.1) (fun ω => R ω.1) (fun ω => ∑ i, (ω.2 i).1) (fun ω i => (ω.2 i).2) +
              2 * (∑ i, cent ρ (fun ω => ω.2 i) (fun ω => ω.1) - cent ρ (fun ω => ω.2) (fun ω => ω.1))) +
          n * Hbg / Real.log (K / Dbg) ^ ((1 : ℝ) / 3) +
          C * M ^ (-c / 2) *
            ∑ i : Fin n, (Real.log 2 +
              condScore ρ (fun ω => ω.1) (fun ω => N ω.1) (fun ω => (ω.2 i).1) (fun ω => (ω.2 i).2))

/-! ## Lemma 2.17 (`lem:rounded-maps`, l.1461-1474) -/

/-- The right side of (sec2-round-ent): `h_nat(p) + p ln |G|` with `p = min(2 ln|G| / b, 1/2)`. -/
noncomputable def roundBound (G : Type) [Fintype G] (b : ℕ) : ℝ :=
  Real.binEntropy (min (2 * Real.log (Fintype.card G) / b) (1 / 2)) +
    min (2 * Real.log (Fintype.card G) / b) (1 / 2) * Real.log (Fintype.card G)

open Classical in
/-- The property of the rounding maps `f_D` in Lemma 2.17(a), for the joint law `ρ` of `(Y, D)`, the sets
`𝒟(D)` and the parameter `b`: `f_D(y) - y ∈ 2b𝒟` for every `y`, and for every random error `B` supported in `𝒟`
(arbitrarily dependent on `(Y, D)`), `H(f_D(Y) | D, Y + B) ≤ h_nat(p) + p ln|G|`. -/
def RoundingGood {G 𝒟 : Type} [AddCommGroup G] [Fintype G] [Fintype 𝒟] (ρ : G × 𝒟 → ℝ) (Dset : 𝒟 → Finset G)
    (b : ℕ) (f : 𝒟 → G → G) : Prop :=
  (∀ d y, f d y - y ∈ (2 * b) • Dset d) ∧
    ∀ (Ω : Type) [Fintype Ω] (P : Ω → ℝ) (Y : Ω → G) (D : Ω → 𝒟) (B : Ω → G), IsLaw P →
      (pr P fun ω => (Y ω, D ω)) = ρ → (∀ ω, P ω ≠ 0 → B ω ∈ Dset (D ω)) →
      cent P (fun ω => f (D ω) (Y ω)) (fun ω => (D ω, Y ω + B ω)) ≤ roundBound G b

/-- Lemma 2.17(a): the rounding maps exist; the bound is `≤ M^{-90}` for `b = ⌈M^{100}⌉` and `M` large, and
`≤ C_0 M² (ln b)/b` for `b ≥ 4M²`, with an absolute constant `C_0`. -/
def Lemma_2_17_a : Prop :=
  (∀ (G 𝒟 : Type) [AddCommGroup G] [Fintype G] [Fintype 𝒟] (ρ : G × 𝒟 → ℝ), IsLaw ρ →
    ∀ Dset : 𝒟 → Finset G, (∀ d, (0 : G) ∈ Dset d ∧ ∀ x ∈ Dset d, -x ∈ Dset d) → ∀ b : ℕ, 1 ≤ b →
      ∃ f : 𝒟 → G → G, RoundingGood ρ Dset b f) ∧
  (∃ M₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
    roundBound G ⌈M ^ (100 : ℝ)⌉₊ ≤ M ^ (-90 : ℝ)) ∧
  (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), Real.logb 2 (Fintype.card G) ≤ M →
    ∀ b : ℕ, 1 ≤ b → 4 * M ^ 2 ≤ b → roundBound G b ≤ C₀ * M ^ 2 * Real.log b / b)

open Classical in
/-- Lemma 2.17(b), nested sets (`0`-based indices): for nested symmetric sets `𝒟_0 ⊃ 𝒟_1 ⊃ ⋯ ∋ 0`, maps `f_l` with
the property of (a) for `(Y_l, 𝒟_l)`, an index `i` such that the differences `Y_l - Y_i` (`l ≤ i`) are functions of
`D`, and every error `B` supported in `𝒟_i`: `H(E_0, …, E_i | D, Y_i + B) ≤ (i + 1)(h_nat(p) + p ln|G|)`. -/
def Lemma_2_17_b : Prop :=
  ∀ (G 𝒟 : Type) [AddCommGroup G] [Fintype G] [Fintype 𝒟] (m : ℕ) (Dset : Fin m → 𝒟 → Finset G),
    (∀ l d, (0 : G) ∈ Dset l d ∧ ∀ x ∈ Dset l d, -x ∈ Dset l d) →
    (∀ l l' d, l ≤ l' → Dset l' d ⊆ Dset l d) → ∀ b : ℕ, 1 ≤ b →
  ∀ (Ω : Type) [Fintype Ω] (P : Ω → ℝ), IsLaw P →
  ∀ (D : Ω → 𝒟) (Y : Fin m → Ω → G) (f : Fin m → 𝒟 → G → G),
    (∀ l, RoundingGood (pr P fun ω => (Y l ω, D ω)) (Dset l) b (f l)) →
  ∀ i : Fin m, (∀ l, l ≤ i → ∃ g : 𝒟 → G, ∀ ω, P ω ≠ 0 → Y l ω - Y i ω = g (D ω)) →
  ∀ B : Ω → G, (∀ ω, P ω ≠ 0 → B ω ∈ Dset i (D ω)) →
    cent P (fun ω => fun l : {l : Fin m // l ≤ i} => f l.1 (D ω) (Y l.1 ω)) (fun ω => (D ω, Y i ω + B ω)) ≤
      ((i : ℕ) + 1) * roundBound G b

/-- **Lemma 2.17** (`lem:rounded-maps`, l.1461-1474). -/
def Lemma_2_17 : Prop := Lemma_2_17_a ∧ Lemma_2_17_b

end LeanProofs.E142.ReplicaPermutation
