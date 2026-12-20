import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Statements of "Plus-minus Davenport constants and nine-cycle codes" (Z. J. Lewis), open-conjectures-public
commit ba5d7c6, `problems/davenport-codes/main.tex`.

`C_b` is `ZMod b`; `C_2 ⊕ C_3^r` is `ZMod 2 × (Fin r → ZMod 3)`, and so on. A sequence of length `m` is a
map `Fin m → G`. -/

namespace LeanProofs.OCP.DavenportCodes

open Finset

/-- Signed coefficients `ε ∈ {-1, 0, 1}^m`. -/
def IsSigned {m : ℕ} (ε : Fin m → ℤ) : Prop := ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1

/-- A sequence is dissociated if no nonzero signed combination vanishes. -/
def Dissociated {G : Type} [AddCommGroup G] {m : ℕ} (g : Fin m → G) : Prop :=
  ∀ ε : Fin m → ℤ, IsSigned ε → ∑ i, ε i • g i = 0 → ε = 0

/-- The plus-minus weighted Davenport constant `𝖣_±(G)`: the least `ℓ` such that every sequence of length `ℓ`
has a nonempty signed zero-sum. -/
noncomputable def davenportPM (G : Type) [AddCommGroup G] : ℕ :=
  sInf {ℓ | ∀ g : Fin ℓ → G, ¬ Dissociated g}

/-- `d(G)`: the largest length of a dissociated sequence. -/
noncomputable def dissocMax (G : Type) [AddCommGroup G] : ℕ :=
  sSup {m | ∃ g : Fin m → G, Dissociated g}

/-- `𝖣_±^even(G)`: the least `ℓ` such that every sequence of length `ℓ` has a nonempty signed zero-sum using an
even number of terms. -/
noncomputable def davenportEven (G : Type) [AddCommGroup G] : ℕ :=
  sInf {ℓ | ∀ g : Fin ℓ → G, ∃ ε : Fin ℓ → ℤ, IsSigned ε ∧ ε ≠ 0 ∧ ∑ i, ε i • g i = 0 ∧
    Even (univ.filter fun i => ε i ≠ 0).card}

/-- `T(r) = max {t ≥ 0 : 3^t ≤ 2(r + t) + 1}`. -/
noncomputable def T (r : ℕ) : ℕ := sSup {t | 3 ^ t ≤ 2 * (r + t) + 1}

/-- Theorem 1 (page 1). `𝖣_±(C_2 ⊕ C_3^r) = 𝖣_±^even(C_3^r) = 1 + r + T(r)` for all `r`; the common value is
strictly less than `1 + ⌊log₂(2·3^r)⌋` exactly when `r ≥ 4`; and uniformly for `1 ≤ q ≤ r`,
`𝖣_±(C_2^q ⊕ C_3^r) = r + q log₃(r/q) + O(q)`. -/
def Theorem_1 : Prop :=
  (∀ r : ℕ, davenportPM (ZMod 2 × (Fin r → ZMod 3)) = 1 + r + T r ∧
      davenportEven (Fin r → ZMod 3) = 1 + r + T r) ∧
    (∀ r : ℕ, 1 + r + T r < 1 + Nat.log 2 (2 * 3 ^ r) ↔ 4 ≤ r) ∧
    ∃ C : ℝ, ∀ q r : ℕ, 1 ≤ q → q ≤ r →
      |(davenportPM ((Fin q → ZMod 2) × (Fin r → ZMod 3)) : ℝ) - (r + q * Real.logb 3 (r / q))| ≤ C * q

/-- Equivalence of sequences: an automorphism, a permutation of the terms and individual sign changes. -/
def SeqEquiv {G : Type} [AddCommGroup G] {m : ℕ} (g g' : Fin m → G) : Prop :=
  ∃ (φ : G ≃+ G) (σ : Equiv.Perm (Fin m)) (δ : Fin m → ℤ), (∀ i, δ i = 1 ∨ δ i = -1) ∧
    ∀ i, g' i = δ i • φ (g (σ i))

/-- `C_3^r ⊕ C_9^s`. -/
abbrev G39 (r s : ℕ) := (Fin r → ZMod 3) × (Fin s → ZMod 9)

/-- Theorem 2 (page 1). For all `r, s`: `r + 3s + min{s, ⌊r/3⌋} ≤ d(C_3^r ⊕ C_9^s) ≤ r + 4s`; hence equality
`r + 4s` for `r ≥ 3s`; for `s = 1` the lower bound is exact for every `r`; and all dissociated sequences of
length seven in `C_3^3 ⊕ C_9` are equivalent. -/
def Theorem_2 : Prop :=
  (∀ r s : ℕ, r + 3 * s + min s (r / 3) ≤ dissocMax (G39 r s) ∧ dissocMax (G39 r s) ≤ r + 4 * s) ∧
    (∀ r s : ℕ, 3 * s ≤ r → dissocMax (G39 r s) = r + 4 * s) ∧
    (∀ r : ℕ, dissocMax (G39 r 1) = r + 3 + min 1 (r / 3)) ∧
    ∀ g g' : Fin 7 → G39 3 1, Dissociated g → Dissociated g' → SeqEquiv g g'

/-- Condition (sep) for `f : 𝔽_3^m → 𝔽_3^r` and binary labels `b_i ∈ 𝔽_2^q`. -/
def Separating {m r q : ℕ} (f : (Fin m → ZMod 3) → (Fin r → ZMod 3)) (b : Fin m → Fin q → ZMod 2) :
    Prop :=
  ∀ x y : Fin m → ZMod 3, x ≠ y → f x = f y → ∑ i ∈ univ.filter (fun i => x i ≠ y i), b i ≠ 0

/-- Lemma 3 (page 2). For any `f : 𝔽_3^m → 𝔽_3^r` and binary labels satisfying (sep),
`3^m ≤ 3^r ∑_{j=0}^{min(q,m)} 2^j C(m,j) ≤ 3^r (2m+1)^q`. -/
def Lemma_3 : Prop :=
  ∀ (m r q : ℕ) (f : (Fin m → ZMod 3) → (Fin r → ZMod 3)) (b : Fin m → Fin q → ZMod 2),
    Separating f b →
      3 ^ m ≤ 3 ^ r * ∑ j ∈ range (min q m + 1), 2 ^ j * m.choose j ∧
      3 ^ r * ∑ j ∈ range (min q m + 1), 2 ^ j * m.choose j ≤ 3 ^ r * (2 * m + 1) ^ q

/-- `H ≤ (ℤ/9ℤ)^m` is a code for the strong power of the nine-cycle: distinct words differ by more than one
cyclic step in some coordinate. -/
def IsNineCycleCode {m : ℕ} (H : AddSubgroup (Fin m → ZMod 9)) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ∃ i, x i - y i ≠ 0 ∧ x i - y i ≠ 1 ∧ x i - y i ≠ -1

/-- `H` has quotient `(ℤ/9ℤ)^m / H ≅ C_3^r ⊕ C_9^s`. -/
def HasQuotient {m : ℕ} (H : AddSubgroup (Fin m → ZMod 9)) (r s : ℕ) : Prop :=
  Nonempty (((Fin m → ZMod 9) ⧸ H) ≃+ G39 r s)

/-- Corollary 5 (page 6). Every subgroup code with quotient `C_3^r ⊕ C_9^s`, `r ≥ 2s`, satisfies the
conjectured bound `|H| ≤ 81^{m/3}`; for `r ≥ 3s` the maximum length of a subgroup code with this quotient is
exactly `r + 4s`. -/
def Corollary_5 : Prop :=
  (∀ (m r s : ℕ) (H : AddSubgroup (Fin m → ZMod 9)), IsNineCycleCode H → HasQuotient H r s → 2 * s ≤ r →
      (Nat.card H : ℝ) ≤ (81 : ℝ) ^ ((m : ℝ) / 3)) ∧
    ∀ r s : ℕ, 3 * s ≤ r →
      (∃ H : AddSubgroup (Fin (r + 4 * s) → ZMod 9), IsNineCycleCode H ∧ HasQuotient H r s) ∧
      ∀ (m : ℕ) (H : AddSubgroup (Fin m → ZMod 9)), IsNineCycleCode H → HasQuotient H r s → m ≤ r + 4 * s

/-- The balanced lift `[v] ∈ {-1, 0, 1}` of `v ∈ 𝔽_3` (Section 3). -/
def bal3 (v : ZMod 3) : ℤ := if v = 2 then -1 else (v.val : ℤ)

/-- The list `𝓛` of Section 4: the 13 nonzero linear forms on `𝔽_3^3` whose first nonzero coefficient is one
(a form is its coefficient vector; `l(x) = l ⬝ᵥ x`). Sanity lemmas: these are exactly the forms with first
nonzero coefficient one, each once. -/
def formL : Fin 13 → Fin 3 → ZMod 3 :=
  ![![1, 1, 0], ![1, 2, 0], ![1, 0, 1], ![1, 0, 2], ![0, 1, 1], ![0, 1, 2], ![1, 1, 1], ![1, 1, 2], ![1, 2, 1],
    ![1, 2, 2], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

open Matrix in
/-- Condition (profile) of Section 4 for `b = (b_l)_{l ∈ 𝓛}` with `b_l ∈ {-1, 0, 1}` (taken in `𝔽_3`, with
integer value `[b_l]`) and a linear form `h`: `∑_l b_l l = 0` over `𝔽_3`, and
`h(x) + (∑_l b_l [l(x)])/3 ≠ 0 (mod 3)` for every `0 ≠ x ∈ 𝔽_3^3`. -/
def Profile (b : Fin 13 → ZMod 3) (h : Fin 3 → ZMod 3) : Prop :=
  ∑ l, b l • formL l = 0 ∧
    ∀ x : Fin 3 → ZMod 3, x ≠ 0 →
      h ⬝ᵥ x + (((∑ l, bal3 (b l) * bal3 (formL l ⬝ᵥ x)) / 3 : ℤ) : ZMod 3) ≠ 0

/-- `|{l : b_l ≠ 0}|`. -/
def suppL (b : Fin 13 → ZMod 3) : ℕ := (Finset.univ.filter fun l => b l ≠ 0).card

open Matrix in
/-- The action of an invertible substitution `x = A y` on a pair `(b, h)`: the form `l` becomes `l ∘ A = l ᵥ* A`,
which is returned to its representative in `𝓛` by a sign that is moved onto the coefficient; `h` becomes
`h ᵥ* A`. -/
def actPair (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) :
    (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3) :=
  (fun l' => (∑ l, if formL l ᵥ* A = formL l' then p.1 l else 0) +
      ∑ l, if formL l ᵥ* A = -formL l' then -p.1 l else 0,
    p.2 ᵥ* A)

open Classical in
/-- Lemma 4 (Finite calculation, page 5). The pairs `(b, h)` satisfying (profile) number 3744, 3744 and 288 for
supports 7, 10 and 13, and none for any other support; the pairs of support seven form one orbit under
simultaneous invertible linear changes of the forms and `h`. -/
def Lemma_4 : Prop :=
  (∀ s : ℕ, (Finset.univ.filter fun p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3) =>
      Profile p.1 p.2 ∧ suppL p.1 = s).card =
      if s = 7 then 3744 else if s = 10 then 3744 else if s = 13 then 288 else 0) ∧
  ∃ p₀ : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3), ∀ p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3),
    (Profile p.1 p.2 ∧ suppL p.1 = 7) ↔
      ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 3), IsUnit A.det ∧ p = actPair A p₀

end LeanProofs.OCP.DavenportCodes
