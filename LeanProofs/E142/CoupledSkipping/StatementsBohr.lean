import LeanProofs.Common.BohrAnalysis

/-!
# Statements: Lemmas 2.1 and 2.2 of `coupled-skipping` (chordal Bohr sets)

Paper: erdos-142 commit 1d79401, `coupled-skipping/main.tex`, Section 2.1, lines 225-306 (word for word the same as
`replica-permutation` Lemmas 2.1 and 2.2). Only definitions
and closed `Prop` statements live here; the proofs are in `Bohr21.lean`.

Standing setting of Section 2.1 (line 225): `G` is a finite abelian group of odd order with uniform probability
measure; `b_S = |S|/|G|` (`beta`), `μ_S = 1_S/b_S` (`mu`); densities; `f̂(χ) = 𝔼 f conj χ` (`ft`). A chordal
Bohr set is `V(Γ, r) = {x : |1 - χ(x)| ≤ r, χ ∈ Γ}` with `d = |Γ| ≥ 1`, `0 < r ≤ 1` (`bohr`,
`IsBohrPresentation`), dilates `V_t = V(Γ, t r)`; regular means `100`-regular (`IsRegular`), and
`C`-regular is `IsRegularC C`. `‖f‖_1 = 𝔼 |f|` is `lpNorm 1`. Groups are quantified over `Type`.
All definitions are those of `LeanProofs/Common/BohrAnalysis.lean`.
-/

namespace LeanProofs.E142.CoupledSkipping

open LeanProofs.FinAnalysis

/-- Lemma 2.1 (`lem:sec2-bohr-prelim`, page 4). For a chordal Bohr set `V = V(Γ, r)` of rank `d = |Γ| ≥ 1`
and radius `0 < r ≤ 1`: (a) `b_V ≥ (r/8)^d` and `|V| ≤ 8^d |V_{1/2}|`; (b) for every `0 < t ≤ 1` there is
`s ∈ [t/2, t]` with `V_s` `50`-regular (and hence `100`-regular); (c) if `V` is regular and `z ∈ V_u` with
`0 < u ≤ 1/(100 d)`, then `‖μ_V(· + z) - μ_V‖_1 ≤ 200 d u`. -/
def Lemma_2_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r →
    ((r / 8) ^ Γ.card ≤ beta (bohr Γ r) ∧
      (bohr Γ r).card ≤ 8 ^ Γ.card * (bohr Γ ((1 / 2) * r)).card) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ s : ℝ, t / 2 ≤ s ∧ s ≤ t ∧ IsRegularC 50 Γ (s * r) ∧ IsRegular Γ (s * r)) ∧
    (IsRegular Γ r → ∀ (u : ℝ) (z : G), 0 < u → u ≤ 1 / (100 * (Γ.card : ℝ)) → z ∈ bohr Γ (u * r) →
      lpNorm 1 (fun x => mu (bohr Γ r) (x + z) - mu (bohr Γ r) x) ≤ 200 * (Γ.card : ℝ) * u)

/-- Lemma 2.2 (`lem:sec2-local-spectrum`, local large spectrum with retained axes, page 5). `V = V(Γ, r)`
regular of rank `d ≥ 1` and radius `r ∈ (0, 1]`, `q` a density supported on `V_{1+1/(200d)}` with
`q(x)/|G| ≤ e^m/|V|`, `m ≥ 1`; `0 < δ, ν ≤ 1`, `R = δ^{-2} m`. Then there is a regular chordal Bohr set `C`
with frequency set `Γ ∪ Γ₁`, `|Γ₁| < ⌈64 R⌉`, radius `c₀ r ν/(d² R) ≤ r(C) ≤ r` for an absolute constant
`c₀ > 0`, and `|1 - χ(x)| ≤ ν` for all `x ∈ C` and all `χ` with `|q̂(χ)| ≥ δ`. -/
def Lemma_2_2 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
    ∀ (q : G → ℝ) (m : ℝ), IsDensity q → 1 ≤ m →
      (∀ x, q x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * r)) →
      (∀ x, q x / (Fintype.card G : ℝ) ≤ Real.exp m / ((bohr Γ r).card : ℝ)) →
    ∀ δ ν : ℝ, 0 < δ → δ ≤ 1 → 0 < ν → ν ≤ 1 →
    ∃ (Γ₁ : Finset (AddChar G ℂ)) (r' : ℝ), Γ₁.card < ⌈64 * (δ⁻¹ ^ 2 * m)⌉₊ ∧
      IsBohrPresentation (Γ ∪ Γ₁) r' ∧ IsRegular (Γ ∪ Γ₁) r' ∧
      c₀ * r * ν / ((Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) ≤ r' ∧ r' ≤ r ∧
      ∀ x ∈ bohr (Γ ∪ Γ₁) r', ∀ χ : AddChar G ℂ, δ ≤ ‖ft q χ‖ → ‖1 - χ x‖ ≤ ν

end LeanProofs.E142.CoupledSkipping
