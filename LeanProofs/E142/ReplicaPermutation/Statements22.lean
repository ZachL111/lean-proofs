import LeanProofs.Common.EntropyRV
import LeanProofs.E142.ReplicaPermutation.Statements2
import LeanProofs.E142.ReplicaPermutation.Objects3


open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

/-- A quantity measured in nats, expressed in bits. -/
noncomputable def bit (x : ℝ) : ℝ := x / Real.log 2

section Labelled

variable {G : Type*} [AddCommGroup G] [Fintype G] {𝒵 𝒵' : Type*} [Fintype 𝒵] [Fintype 𝒵']

/-- The law of `(X + N, Z)` for `(X, Z) ∼ r` and an independent noise `N`. -/
noncomputable def labConv (r : G × 𝒵 → ℝ) (N : G → ℝ) : G × 𝒵 → ℝ :=
  fun x => ∑ y, r (y, x.2) * N (x.1 - y)

/-- The noisy entropy score `h_N(X | Z) = H(X + N | Z) - H(N)` (l.800-803), in nats. -/
noncomputable def labScore (N : G → ℝ) (r : G × 𝒵 → ℝ) : ℝ :=
  entropy (labConv r N) - entropy (sndLaw r) - entropy N

/-- The law of `(X + X', (Z, Z'))` for independent `(X, Z) ∼ r` and `(X', Z') ∼ r'` (separate labels). -/
noncomputable def labAdd (r : G × 𝒵 → ℝ) (r' : G × 𝒵' → ℝ) : G × (𝒵 × 𝒵') → ℝ :=
  fun x => ∑ y, r (y, x.2.1) * r' (x.1 - y, x.2.2)

/-- The law of `(-X, Z)`. -/
def labNeg (r : G × 𝒵 → ℝ) : G × 𝒵 → ℝ := fun x => r (-x.1, x.2)

/-- The law of `(X - X', (Z, Z'))` for independent `(X, Z) ∼ r` and `(X', Z') ∼ r'`. -/
noncomputable def labSub (r : G × 𝒵 → ℝ) (r' : G × 𝒵' → ℝ) : G × (𝒵 × 𝒵') → ℝ := labAdd r (labNeg r')

/-- An unlabelled variable, as a labelled law with the trivial label. -/
def unlab (p : G → ℝ) : G × Unit → ℝ := fun x => p x.1

/-- Forget the second half of a pair label: the law of `(X, Z)` from the law of `(X, (Z, Z'))`. -/
noncomputable def dropLabel (r : G × (𝒵 × 𝒵') → ℝ) : G × 𝒵 → ℝ := fun x => ∑ z', r (x.1, (x.2, z'))

open Classical in
/-- The law of `(∑_i ε_i X_i, (Z_i)_i)` for independent copies `(X_i, Z_i) ∼ r` indexed by `ι`, with sign
`ε_i = -1` when `neg i` and `+1` otherwise. -/
noncomputable def signedSum {ι : Type*} [Fintype ι] (r : G × 𝒵 → ℝ) (neg : ι → Bool) : G × (ι → 𝒵) → ℝ :=
  fun x => ∑ y : ι → G, if ∑ i, (if neg i then -y i else y i) = x.1 then ∏ i, r (y i, x.2 i) else 0

/-- The law of `(X_1 + ⋯ + X_k, (Z_1, …, Z_k))` for i.i.d. copies with separate labels. -/
noncomputable def iidSum (r : G × 𝒵 → ℝ) (k : ℕ) : G × (Fin k → 𝒵) → ℝ := signedSum r fun _ : Fin k => false

/-- The sign pattern of the iterated difference `S_j` on the cube `{0,1}^j`: minus at vertices of odd weight. -/
def cubeNeg (j : ℕ) (v : Fin j → Bool) : Bool := decide (Odd (univ.filter fun i => v i = true).card)

/-- The iterated independent-difference sum `S_j` (`S_0 = X`, `S_{j+1} = S_j - S_j'`, separate labels for all
`2^j` copies; l.1232): `S_j = ∑_{v ∈ {0,1}^j} (-1)^{|v|} X_v`. -/
noncomputable def cubeDiff (r : G × 𝒵 → ℝ) (j : ℕ) : G × ((Fin j → Bool) → 𝒵) → ℝ := signedSum r (cubeNeg j)

/-- `N° = (N + δ_0)/2`, the equal mixture of `N` with the point mass at `0` (l.804). -/
noncomputable def halfMix (N : G → ℝ) : G → ℝ := fun g => (N g + pointLaw 0 g) / 2

/-- The noise with independent coordinates `N` on `G^ι` (l.804). -/
noncomputable def prodNoise (ι : Type*) [Fintype ι] (N : G → ℝ) : (ι → G) → ℝ := fun n => ∏ i, N (n i)

/-- The law of `-X`. -/
def lawNeg (p : G → ℝ) : G → ℝ := fun g => p (-g)

open Classical in
/-- The law of `(X_i, Z)` from the law of a vector `((X_1, …, X_k), Z)`. -/
noncomputable def coordLaw {k : ℕ} (r : (Fin k → G) × 𝒵 → ℝ) (i : Fin k) : G × 𝒵 → ℝ :=
  fun x => ∑ y : Fin k → G, if y i = x.1 then r (y, x.2) else 0

open Classical in
/-- The convolution of a finite family of laws: the law of `∑_i R_i` for independent `R_i ∼ p i`. -/
noncomputable def convFam {t : ℕ} (p : Fin t → G → ℝ) : G → ℝ :=
  fun g => ∑ y : Fin t → G, if ∑ i, y i = g then ∏ i, p i (y i) else 0

/-- The score drop `h_N(X | Z) - h_{N+B}(X | Z)` under the convolution extension `N → N + B`, in bits. -/
noncomputable def scoreDrop (N B : G → ℝ) (r : G × 𝒵 → ℝ) : ℝ :=
  bit (labScore N r) - bit (labScore (lawConv N B) r)

end Labelled

/-! ## Lemma 2.7 (`lem:sec2-score-basics`, l.806-827) -/

/-- Lemma 2.7(a): `0 ≤ h_N(X | Z) ≤ min(H(X | Z), log_2 |G|) ≤ M` (bits). -/
def Lemma_2_7_a : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (𝒵 : Type) [Fintype 𝒵] (r : G × 𝒵 → ℝ) (N : G → ℝ), IsLaw r → IsLaw N →
    0 ≤ bit (labScore N r) ∧
    bit (labScore N r) ≤ min (bit (condEntropy r)) (Real.logb 2 (Fintype.card G)) ∧
    min (bit (condEntropy r)) (Real.logb 2 (Fintype.card G)) ≤ M

open Classical in
/-- Lemma 2.7(b). The four assertions: the identity `h_N(X|Z) - h_{N+B}(X|Z) = I(B; N+B) - I(B; X+N+B | Z) ≥ 0`
(on any probability space carrying `(X, Z)`, `N`, `B` independent); the drop does not increase when labels are
adjoined; it does not decrease when an independent summand with its own label is added; for a vector with
independent coordinate noises the drop is at most the sum of the coordinate drops. -/
def Lemma_2_7_b : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (N B : G → ℝ), IsLaw N → IsLaw B →
    (∀ (𝒵 : Type) [Fintype 𝒵] (r : G × 𝒵 → ℝ), IsLaw r →
      (∀ (Ω : Type) [Fintype Ω] (P : Ω → ℝ) (X : Ω → G) (Z : Ω → 𝒵) (Nv Bv : Ω → G), IsLaw P →
        (∀ x z n b, pr P (fun ω => ((X ω, Z ω), Nv ω, Bv ω)) ((x, z), n, b) = r (x, z) * N n * B b) →
        scoreDrop N B r =
          bit (minf P Bv fun ω => Nv ω + Bv ω) - bit (cminf P Bv (fun ω => X ω + Nv ω + Bv ω) Z)) ∧
      0 ≤ scoreDrop N B r) ∧
    (∀ (𝒵 𝒵' : Type) [Fintype 𝒵] [Fintype 𝒵'] (r : G × (𝒵 × 𝒵') → ℝ), IsLaw r →
      scoreDrop N B r ≤ scoreDrop N B (dropLabel r)) ∧
    (∀ (𝒵 𝒵' : Type) [Fintype 𝒵] [Fintype 𝒵'] (r : G × 𝒵 → ℝ) (r' : G × 𝒵' → ℝ), IsLaw r → IsLaw r' →
      scoreDrop N B r ≤ scoreDrop N B (labAdd r r')) ∧
    (∀ (𝒵 : Type) [Fintype 𝒵] (k : ℕ) (r : (Fin k → G) × 𝒵 → ℝ), IsLaw r →
      bit (labScore (prodNoise (Fin k) N) r) - bit (labScore (prodNoise (Fin k) (lawConv N B)) r) ≤
        ∑ i, scoreDrop N B (coordLaw r i))

/-- Lemma 2.7(c): for independent `(X, Z)`, `(X', Z')`,
`max(h_N(X|Z), h_N(X'|Z')) ≤ h_N(X+X' | Z,Z') ≤ h_N(X|Z) + h_N(X'|Z')`, and the increments of the scores of
i.i.d. sums with separate labels are nonincreasing in `k ≥ 1`. -/
def Lemma_2_7_c : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (N : G → ℝ), IsLaw N →
    (∀ (𝒵 𝒵' : Type) [Fintype 𝒵] [Fintype 𝒵'] (r : G × 𝒵 → ℝ) (r' : G × 𝒵' → ℝ), IsLaw r → IsLaw r' →
      max (bit (labScore N r)) (bit (labScore N r')) ≤ bit (labScore N (labAdd r r')) ∧
      bit (labScore N (labAdd r r')) ≤ bit (labScore N r) + bit (labScore N r')) ∧
    (∀ (𝒵 : Type) [Fintype 𝒵] (r : G × 𝒵 → ℝ), IsLaw r → ∀ k : ℕ, 1 ≤ k →
      bit (labScore N (iidSum r (k + 1))) - bit (labScore N (iidSum r k)) ≤
        bit (labScore N (iidSum r k)) - bit (labScore N (iidSum r (k - 1))))

open Classical in
/-- Lemma 2.7(d). First assertion: if an observation `O` together with `Z` determines an estimator
`X̂ = est O Z`, then for a fresh `N` (independent of `(X, Z, O)`),
`h_N(X | Z) ≤ I(X + N; O | Z) + h_N(X - X̂)`. The paper suppresses the label of the last score; both readings are
stated: with the label `(O, Z)` (the form the proof displays, and the smaller right side) and with no label.
Second assertion: `h_N(X | Z) ≤ h_B(X | Z) + h_N(B)` for any noise `B`. -/
def Lemma_2_7_d : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (N : G → ℝ), IsLaw N →
    (∀ (𝒵 𝒪 Ω : Type) [Fintype 𝒵] [Fintype 𝒪] [Fintype Ω] (P : Ω → ℝ) (X : Ω → G) (Z : Ω → 𝒵) (O : Ω → 𝒪)
        (Nv : Ω → G) (est : 𝒪 → 𝒵 → G), IsLaw P →
      (∀ x z o n, pr P (fun ω => ((X ω, Z ω, O ω), Nv ω)) ((x, z, o), n) =
        pr P (fun ω => (X ω, Z ω, O ω)) (x, z, o) * N n) →
      bit (labScore N (pr P fun ω => (X ω, Z ω))) ≤
          bit (cminf P (fun ω => X ω + Nv ω) O Z) +
            bit (labScore N (pr P fun ω => (X ω - est (O ω) (Z ω), (O ω, Z ω)))) ∧
        bit (labScore N (pr P fun ω => (X ω - est (O ω) (Z ω), (O ω, Z ω)))) ≤
          bit (noiseScore N (pr P fun ω => X ω - est (O ω) (Z ω)))) ∧
    (∀ (𝒵 : Type) [Fintype 𝒵] (r : G × 𝒵 → ℝ) (B : G → ℝ), IsLaw r → IsLaw B →
      bit (labScore N r) ≤ bit (labScore B r) + bit (noiseScore N B))

open Classical in
/-- Lemma 2.7(e). (1) `h_{lP}(tP) ≤ tM/l`. (2) For possibly dependent `E_1, …, E_t` with marginal laws `P_i` and
`R = ∑_i l P_i`: `h_R(∑ E_i) ≤ tM/l`. (3) If `P` is symmetric and each `E_i` has marginal law
`(1 - α_i) δ_0 + α_i P`: `h_{tl P°}(∑ E_i) ≤ 2tM/l`, and for every `l_0 ≥ t`, `h_{l_0 P°}(∑ E_i) ≤ 4t²M/l_0`. -/
def Lemma_2_7_e : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), Real.logb 2 (Fintype.card G) ≤ M →
    (∀ (P : G → ℝ), IsLaw P → ∀ l t : ℕ, 1 ≤ l → 1 ≤ t →
      bit (noiseScore (lawConvPow P l) (lawConvPow P t)) ≤ t * M / l) ∧
    (∀ (Ω : Type) [Fintype Ω] (Pr : Ω → ℝ), IsLaw Pr → ∀ l t : ℕ, 1 ≤ l → 1 ≤ t → ∀ E : Fin t → Ω → G,
      bit (noiseScore (convFam fun i => lawConvPow (pr Pr (E i)) l) (pr Pr fun ω => ∑ i, E i ω)) ≤ t * M / l) ∧
    (∀ (P : G → ℝ), IsSymmLaw P → ∀ (Ω : Type) [Fintype Ω] (Pr : Ω → ℝ), IsLaw Pr → ∀ t : ℕ, 1 ≤ t →
      ∀ (E : Fin t → Ω → G) (α : Fin t → ℝ), (∀ i, 0 ≤ α i ∧ α i ≤ 1) →
      (∀ i g, pr Pr (E i) g = (1 - α i) * pointLaw 0 g + α i * P g) →
        (∀ l : ℕ, 1 ≤ l →
          bit (noiseScore (lawConvPow (halfMix P) (t * l)) (pr Pr fun ω => ∑ i, E i ω)) ≤ 2 * t * M / l) ∧
        (∀ l₀ : ℕ, t ≤ l₀ →
          bit (noiseScore (lawConvPow (halfMix P) l₀) (pr Pr fun ω => ∑ i, E i ω)) ≤ 4 * (t : ℝ) ^ 2 * M / l₀))

/-- **Lemma 2.7** (`lem:sec2-score-basics`, l.806-827), all five parts. -/
def Lemma_2_7 : Prop := Lemma_2_7_a ∧ Lemma_2_7_b ∧ Lemma_2_7_c ∧ Lemma_2_7_d ∧ Lemma_2_7_e

/-! ## Proposition 2.8 (`prop:entropy-margin`, l.856-876), in bits and in nats, with consequences (i), (ii) -/

/-- The implication of Proposition 2.8 for one set of parameters, with every entropy multiplied by the unit
factor `s` (`s = 1`: nats; `s = 1/log 2`: bits): if the ladder (sec2-ladder-abs) and the i.i.d. lower bound
(sec2-iid-lb) hold, then every channel output `(L, Y)` with `h_{R_0}(Y | L) ≤ H_0 D_*` satisfies
(sec2-margin-bound). The objects are those of `Statements2.lean`. -/
def Prop28Instance (s C lam K : ℝ) (G Λ 𝒵 : Type) [AddCommGroup G] [Fintype G] [Fintype Λ] [Fintype 𝒵]
    (H₀ Dstar A η ε : ℝ) (J : ℕ) : Prop :=
  ∀ (r : G × 𝒵 → ℝ), IsLaw r →
  ∀ (R : ℕ → G → ℝ) (Rstar : G → ℝ), (∀ v, v ≤ J + 1 → IsLaw (R v)) → IsLaw Rstar →
    (∀ v, v ≤ J → s * noiseScore (R (v + 1)) (R v) ≤ H₀ * ε) →
    (∀ v, v ≤ J → s * noiseScore Rstar (R v) ≤ H₀ * ε) →
    (∀ κ : 𝒵 → Λ × G → ℝ, IsChannel κ → ∀ j : ℕ, (2 : ℝ) ^ j ≤ Dstar * (K / η) ^ K →
      A - C * (s * infoUB r κ) ≤ s * iidSumScore r κ Rstar (2 ^ j) / 2 ^ j) →
    ∀ κ' : 𝒵 → Λ × G → ℝ, IsChannel κ' → s * scoreYgivenL r κ' (R 0) ≤ H₀ * Dstar →
      A - C * (s * infoU_LYR r κ' (R 0)) - η * H₀ ≤
        lam * (s * scoreYUgivenL r κ' (R 0) - s * scoreYgivenL r κ' (R 0))

/-- The main assertion of Proposition 2.8 at unit factor `s`, for given constants `K`, `ε_0`. -/
def Prop28Main (s C lam C₀ K ε₀ : ℝ) : Prop :=
  ∀ (G Λ 𝒵 : Type) [AddCommGroup G] [Fintype G] [Fintype Λ] [Fintype 𝒵],
  ∀ (H₀ Dstar A η ε : ℝ) (J : ℕ), 1 ≤ H₀ → 1 ≤ Dstar → A ≤ C₀ * H₀ → 0 < η → η ≤ 1 → 0 < ε →
    ε ≤ ε₀ → 1 ≤ J → Real.log (3 * C₀ / η) ≤ J * Real.sqrt ε →
    Prop28Instance s C lam K G Λ 𝒵 H₀ Dstar A η ε J

/-- Consequence (i) (l.873): for any fixed `δ > 0` there is `c > 0` such that for all large `M`, on groups with
`log_2 |G| ≤ M`, taking `J ≥ M^δ` and `ε = M^{-δ}` gives (sec2-margin-bound) with `η = M^{-c}`. -/
def Prop28ConsI (s C lam C₀ K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
  ∀ (G Λ 𝒵 : Type) [AddCommGroup G] [Fintype G] [Fintype Λ] [Fintype 𝒵], Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (H₀ Dstar A : ℝ) (J : ℕ), 1 ≤ H₀ → 1 ≤ Dstar → A ≤ C₀ * H₀ → M ^ δ ≤ J →
    Prop28Instance s C lam K G Λ 𝒵 H₀ Dstar A (M ^ (-c)) (M ^ (-δ)) J

/-- Consequence (ii) (l.874): for all large `M`, on groups with `log_2 |G| ≤ M`, for any `1 ≤ H_0 ≤ M`, taking
`J = ⌈(ln M)²⌉` and `ε = 1/ln M` gives (sec2-margin-bound) at any `η ≥ 1/H_0` (`η ≤ 1` is the standing range of
`η`). -/
def Prop28ConsII (s C lam C₀ K : ℝ) : Prop :=
  ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
  ∀ (G Λ 𝒵 : Type) [AddCommGroup G] [Fintype G] [Fintype Λ] [Fintype 𝒵], Real.logb 2 (Fintype.card G) ≤ M →
  ∀ (H₀ Dstar A η : ℝ), 1 ≤ H₀ → H₀ ≤ M → 1 ≤ Dstar → A ≤ C₀ * H₀ → 1 / H₀ ≤ η → η ≤ 1 →
    Prop28Instance s C lam K G Λ 𝒵 H₀ Dstar A η (1 / Real.log M) ⌈Real.log M ^ 2⌉₊

/-- **Proposition 2.8** (`prop:entropy-margin`, l.856-876) as printed: for `C > 2`, `1 < λ < C/2`, `C_0 ≥ 1` there
are `K ≥ 1` and `ε_0 ∈ (0, 1/4)` such that the main assertion and the consequences (i), (ii) hold "either entirely
in bits or entirely in nats" (unit factor `1/log 2` or `1`), with the same constants for both units. -/
def Proposition_2_8_full : Prop :=
  ∀ C lam C₀ : ℝ, 2 < C → 1 < lam → lam < C / 2 → 1 ≤ C₀ →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 4 ∧
      ∀ s : ℝ, s = 1 ∨ s = 1 / Real.log 2 →
        Prop28Main s C lam C₀ K ε₀ ∧ Prop28ConsI s C lam C₀ K ∧ Prop28ConsII s C lam C₀ K

end LeanProofs.E142.ReplicaPermutation
