import LeanProofs.E142.ReplicaPermutation.Lemma219b
import LeanProofs.E142.ReplicaPermutation.Statements22b


open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

section Defs

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The host with the same axes and radii `u r_i` (so that its dilate `v` is `H_{uv}`). -/
def AngularHost.rescale (H : AngularHost G) (u : ℝ) : AngularHost G where
  d := H.d
  axis := H.axis
  radius := fun i => u * H.radius i

/-- Definition 2.18(d): `φ` is a majorant for the host `H`: nonnegative, `φ ≥ 1` on `H^+ = H_{1+τ}`
(`τ = M^{-30}`), `∫ |φ|² ≤ (1 + M^{-10}) b_H`, and `supp φ̂ ⊂ S_H`. -/
def AngularHost.IsMajorant (M : ℝ) (H : AngularHost G) (φ : G → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ H.dilate (1 + M ^ (-30 : ℝ)), 1 ≤ φ x) ∧
    𝔼 x, φ x ^ 2 ≤ (1 + M ^ (-10 : ℝ)) * H.volume ∧
    ∀ γ : AddChar G ℂ, ftC (fun x => (φ x : ℂ)) γ ≠ 0 → γ ∈ H.sBox M

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

open Classical in
/-- The law of the signed sum `∑_j ε_j X_j` of `q` independent copies of `P` (`ε_j = -1` when `neg j`). -/
noncomputable def signedSumLaw {q : ℕ} (P : Γ → ℝ) (neg : Fin q → Bool) : Γ → ℝ :=
  fun s => ∑ y : Fin q → Γ, if ∑ j, (if neg j then -y j else y j) = s then ∏ j, P (y j) else 0

/-- `u(x) = D_KL(δ_x * N ‖ P * N)` of Lemma 2.22 (l.1663). -/
noncomputable def projU (N P : Γ → ℝ) (x : Γ) : ℝ := klReal (fun y => N (y - x)) (lawConv P N)

open Classical in
/-- `exp(E_T log z + γ h_N(T))` with the convention `exp(-∞) = 0` (l.1669-1671). -/
noncomputable def projVal (N : Γ → ℝ) (γ : ℝ) (z T : Γ → ℝ) : ℝ :=
  if ∃ x, T x ≠ 0 ∧ z x = 0 then 0 else Real.exp (∑ x, T x * Real.log (z x) + γ * noiseScore N T)

end Defs

/-! ## Lemma 2.19 (`lem:sec2-bohr-constructions`, l.1522-1529) -/

/-- Lemma 2.19(a) (l.1525): for `d ≤ M^4` axes with starting radii `0 < r_i ≤ 1/20` there is a common scaling
factor `u ∈ [1, 2]` such that the rescaled host is regular. -/
def Lemma_2_19_a : Prop :=
  ∃ M₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
    ∀ H : AngularHost G, (H.d : ℝ) ≤ M ^ 4 → (∀ i, 0 < H.radius i ∧ H.radius i ≤ 1 / 20) →
      ∃ u : ℝ, 1 ≤ u ∧ u ≤ 2 ∧ (H.rescale u).IsRegular M

/-- Lemma 2.19(c) (l.1527): every regular angular host of rank `d ≤ M^4` admits a majorant and a frequency set
with all the properties of Definition 2.18(d): a majorant, an admissible scaling, and `S_H ⊂ Ω_H`. -/
def Lemma_2_19_c : Prop :=
  ∃ M₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
    ∀ H : AngularHost G, H.IsValid M → H.IsRegular M →
      (∃ φ : G → ℝ, H.IsMajorant M φ) ∧ (∃ c : ℝ, H.IsAdmissibleScaling M c) ∧
        ∀ c : ℝ, 1 ≤ c → H.sBox M ⊆ H.omegaSet M c

/-- **Lemma 2.19** (`lem:sec2-bohr-constructions`, l.1522-1529), parts (a), (b), (c). -/
def Lemma_2_19 : Prop := Lemma_2_19_a ∧ Lemma_2_19_b ∧ Lemma_2_19_c

/-! ## Lemma 2.20 (`lem:local-bessel`, l.1564-1570) -/

/-- **Lemma 2.20**: for a regular angular host `H` with attached noise `N_H`, every `F : G → ℂ` supported on `H^+`
and every law `P` on `Ĝ` (with `F̂ ≠ 0` on `supp P`):
`2 E_P log |F̂| + h_{N_H}(P) ≤ log((1 + 3M^{-10}) b_H ∫|F|²)`. -/
def Lemma_2_20 : Prop :=
  ∃ M₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
    ∀ H : AngularHost G, H.IsValid M → H.IsRegular M → ∀ c : ℝ, H.IsAdmissibleScaling M c →
    ∀ F : G → ℂ, (∀ x, F x ≠ 0 → x ∈ H.dilate (1 + M ^ (-30 : ℝ))) →
    ∀ P : AddChar G ℂ → ℝ, IsLaw P → (∀ γ, P γ ≠ 0 → ftC F γ ≠ 0) →
      2 * ∑ γ, P γ * Real.log ‖ftC F γ‖ + noiseScore (H.noise M c) P ≤
        Real.log ((1 + 3 * M ^ (-10 : ℝ)) * (H.volume * 𝔼 x, ‖F x‖ ^ 2))

/-! ## Lemma 2.21 (`lem:long-signed-sums`, l.1590-1607) -/

open Classical in
/-- Lemma 2.21(a): the lower bound (sec2-long-signed) for long signed sums. -/
def Lemma_2_21_a : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (m : ℝ), 1 ≤ m → ∀ V : Finset G, V.Nonempty →
  ∀ Q : AddChar G ℂ → ℝ, IsLaw Q → ∀ W : Finset G, W ⊆ V →
    (V.card : ℝ) * Real.exp (-m / 2) ≤ W.card →
    (∀ lam lam' : AddChar G ℂ, Q lam ≠ 0 → Q lam' ≠ 0 → 1 / 2 ≤ ‖𝔼 x ∈ W, (lam - lam') x‖) →
  ∀ (a : AddChar G ℂ → ℝ) (C : ℝ), (∀ γ, 0 ≤ a γ) → 0 < C →
    (∀ p : G → ℝ, (∀ x, 0 ≤ p x) → 𝔼 x, p x = 1 → (∀ x, p x ≠ 0 → x ∈ V) →
      (∀ x, p x / Fintype.card G ≤ Real.exp m / V.card) →
      ∑ γ, a γ * ‖ftC (fun x => (p x : ℂ)) γ‖ ^ 2 ≤ C) →
  ∀ A P : AddChar G ℂ → ℝ, (∀ γ, 0 ≤ A γ ∧ A γ ≤ a γ) → IsLaw P → (∀ γ, P γ ≠ 0 → 0 < A γ) →
  ∀ q : ℕ, 1 ≤ q → q * (1 + max (Real.log ((∑ γ, A γ) / C)) 0) ≤ m / 4 →
  ∀ neg : Fin q → Bool,
    entropy P + ∑ γ, P γ * Real.log (A γ) - Real.log C - 4 ≤ noiseScore Q (signedSumLaw P neg) / q

/-- Lemma 2.21(b): securing (sec2-phase-coh) for box-extended noises. -/
def Lemma_2_21_b : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (m : ℝ), 1 ≤ m → ∀ V : Finset G, V.Nonempty →
  ∀ N A : AddChar G ℂ → ℝ, IsLaw N → IsLaw A → ∀ (K r : ℕ) (ψ : Fin r → AddChar G ℂ),
    (∀ a, A a ≠ 0 → ∃ s ∈ sumsUpTo N K, ∃ b ∈ intBox ψ (fun _ => K), a = s + b) →
    (∀ γ, N γ ≠ 0 → ∀ x ∈ V, ∀ x' ∈ V, phaseDist γ (x - x') ≤ 1 / (100 * ((K : ℝ) + 1))) →
    (r : ℝ) * Real.log (⌈(100 * ((r : ℝ) + 1) * K)⌉₊ : ℝ) ≤ m / 2 →
    ∃ W : Finset G, W ⊆ V ∧ (V.card : ℝ) * Real.exp (-m / 2) ≤ W.card ∧
      ∀ lam lam' : AddChar G ℂ, lawConv N A lam ≠ 0 → lawConv N A lam' ≠ 0 →
        1 / 2 ≤ ‖𝔼 x ∈ W, (lam - lam') x‖

/-- **Lemma 2.21** (`lem:long-signed-sums`, l.1590-1607). -/
def Lemma_2_21 : Prop := Lemma_2_21_a ∧ Lemma_2_21_b

/-! ## Lemmas 2.22 and 2.23 (`lem:proj-duality`, `lem:proj-l2`, l.1660-1700) -/

/-- **Lemma 2.22**: (a) `E_T u = h_N(T) + D_P(T)` and `0 ≤ D_P(T) ≤ D_KL(T ‖ P)` for `T ≪ P`, in particular
`E_P u = h_N(P)`; (b) the two inequalities (sec2-proj-duality) for `0 ≤ γ ≤ 1` and `z ≥ 0`. -/
def Lemma_2_22 : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ] (P N : Γ → ℝ), IsLaw P → IsLaw N →
    (∀ T : Γ → ℝ, IsLaw T → AbsCont T P →
      ∑ x, T x * projU N P x = noiseScore N T + klReal (lawConv T N) (lawConv P N) ∧
      0 ≤ klReal (lawConv T N) (lawConv P N) ∧ klReal (lawConv T N) (lawConv P N) ≤ klReal T P) ∧
    ∑ x, P x * projU N P x = noiseScore N P ∧
    ∀ (γ : ℝ) (z : Γ → ℝ), 0 ≤ γ → γ ≤ 1 → (∀ x, 0 ≤ z x) →
      projVal N γ z P ≤ ∑ x, P x * Real.exp (γ * projU N P x) * z x ∧
      ∀ c : ℝ, (∀ T : Γ → ℝ, IsLaw T → AbsCont T P → projVal N γ z T ≤ c) →
        ∑ x, P x * Real.exp (γ * projU N P x) * z x ≤ c

/-- Lemma 2.23 with the explicit constant `3` in place of the `O(M^{-10})` of (sec2-proj-l2):
`∑_{x ∈ supp P} P(x) e^{u(x)} |F̂(x)|² ≤ (1 + 3M^{-10}) b_H ∫|F|²` for `F` supported on `H^+`. -/
def Lemma_2_23_explicit : Prop :=
  ∃ M₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
    ∀ H : AngularHost G, H.IsValid M → H.IsRegular M → ∀ c : ℝ, H.IsAdmissibleScaling M c →
    ∀ P : AddChar G ℂ → ℝ, IsLaw P →
    ∀ F : G → ℂ, (∀ x, F x ≠ 0 → x ∈ H.dilate (1 + M ^ (-30 : ℝ))) →
      ∑ x, P x * Real.exp (projU (H.noise M c) P x) * ‖ftC F x‖ ^ 2 ≤
        (1 + 3 * M ^ (-10 : ℝ)) * (H.volume * 𝔼 x, ‖F x‖ ^ 2)

/-- **Lemma 2.23** (`lem:proj-l2`, l.1695-1700):
`∑_{x ∈ supp P} P(x) e^{u(x)} |F̂(x)|² ≤ (1 + O(M^{-10})) b_H ∫|F|²` for `F` supported on `H^+`. The `O(M^{-10})` is
`C M^{-10}` with an absolute constant `C > 0`, chosen before the group, the host and all other data. -/
def Lemma_2_23 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M → Real.logb 2 (Fintype.card G) ≤ M →
    ∀ H : AngularHost G, H.IsValid M → H.IsRegular M → ∀ c : ℝ, H.IsAdmissibleScaling M c →
    ∀ P : AddChar G ℂ → ℝ, IsLaw P →
    ∀ F : G → ℂ, (∀ x, F x ≠ 0 → x ∈ H.dilate (1 + M ^ (-30 : ℝ))) →
      ∑ x, P x * Real.exp (projU (H.noise M c) P x) * ‖ftC F x‖ ^ 2 ≤
        (1 + C * M ^ (-10 : ℝ)) * (H.volume * 𝔼 x, ‖F x‖ ^ 2)

end LeanProofs.E142.ReplicaPermutation
