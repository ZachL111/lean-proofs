import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ENNReal.Operations
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Statements: "Extending witnesses in union-closed families" (open-conjectures-public,
problems/frankl-extension, source commit ba5d7c6)

The families of the paper are finite families of distinct finite sets (rows), union-closed, with
`U = ⋃𝓕` nonempty; the empty row is allowed. For the universal constant `α` and the equivalences we
take the ground set `ℕ` (finite families embed in `ℕ`).
-/

namespace LeanProofs.OCP.FranklExtension.Paper

open Finset

variable {β : Type} [DecidableEq β]

/-- Union closure. -/
def UC (F : Finset (Finset β)) : Prop := ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F

/-- `U = ⋃𝓕`. -/
def U (F : Finset (Finset β)) : Finset β := F.sup id

/-- A family of the paper: union-closed with nonempty union. -/
def Fam (F : Finset (Finset β)) : Prop := UC F ∧ (U F).Nonempty

/-- `a(B) = #{A ∈ 𝓕 : A ∩ B = ∅}`. -/
def a (F : Finset (Finset β)) (B : Finset β) : ℕ := #{A ∈ F | Disjoint A B}

/-- `b(B) = #{A ∈ 𝓕 : B ⊆ A}`. -/
def b (F : Finset (Finset β)) (B : Finset β) : ℕ := #{A ∈ F | B ⊆ A}

/-- `r(B) = b(B)/a(B)` in `[0, ∞]` (infinite when `a(B) = 0`, since then `b(B) ≥ 1`). -/
noncomputable def r (F : Finset (Finset β)) (B : Finset β) : ENNReal := (b F B : ENNReal) / (a F B : ENNReal)

/-- A witness: `r(B) ≥ 1`, i.e. `a(B) ≤ b(B)`. -/
def Witness (F : Finset (Finset β)) (B : Finset β) : Prop := a F B ≤ b F B

/-- The number of rows containing `i`. -/
def freq (F : Finset (Finset β)) (i : β) : ℕ := #{A ∈ F | i ∈ A}

/-- `max_{i ∈ U} p_i` with `p_i = freq/|𝓕|`. -/
noncomputable def maxFrac (F : Finset (Finset ℕ)) (h : (U F).Nonempty) : ℝ :=
  (U F).sup' h fun i => (freq F i : ℝ) / F.card

/-- `α = inf_𝓕 max_{i ∈ U} p_i`. -/
noncomputable def alpha : ℝ :=
  sInf {x | ∃ (F : Finset (Finset ℕ)) (h : (U F).Nonempty), UC F ∧ x = maxFrac F h}

/-- `ρ = α/(1-α)`. -/
noncomputable def rho : ℝ := alpha / (1 - alpha)

/-- A union-closed counterexample to Frankl's conjecture: a nonempty row exists and every point lies
in fewer than half of the rows. -/
def Counterexample (G : Finset (Finset β)) : Prop :=
  UC G ∧ (∃ A ∈ G, A.Nonempty) ∧ ∀ i, 2 * freq G i < G.card

/-- Theorem 1 (add, p. 1). For every proper subset `B` of `U` there is `i ∈ U \ B` with
`r(B+i) ≥ ρ min{1, r(B)}`. The factor `ρ` is best possible even for any prescribed positive size of
`B` with `b(B) < a(B)`. -/
def Theorem_1 : Prop :=
  (∀ F : Finset (Finset ℕ), Fam F → ∀ B, B ⊂ U F →
    ∃ i ∈ U F \ B, ENNReal.ofReal rho * min 1 (r F B) ≤ r F (insert i B)) ∧
  (∀ c : ℝ, rho < c → ∀ k : ℕ, 1 ≤ k →
    ∃ (F : Finset (Finset ℕ)) (B : Finset ℕ), Fam F ∧ B ⊂ U F ∧ B.card = k ∧ b F B < a F B ∧
      ∀ i ∈ U F \ B, r F (insert i B) < ENNReal.ofReal c * min 1 (r F B))

/-- Theorem 2 (finite, p. 2). Let `∅ ≠ B ⊊ U` be a witness and `a = a(B)`. If no `B+i`
(`i ∈ U \ B`) is a witness, then `a ≥ 2` and `𝓕` contains a union-closed counterexample to Frankl's
conjecture of size `2a - 1 < |𝓕|`. -/
def Theorem_2 : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)), Fam F → ∀ B : Finset β, B.Nonempty →
    B ⊂ U F → Witness F B → (¬ ∃ i ∈ U F \ B, Witness F (insert i B)) →
    2 ≤ a F B ∧ ∃ G ⊆ F, Counterexample G ∧ G.card = 2 * a F B - 1 ∧ 2 * a F B - 1 < F.card

/-- Frankl's conjecture over the families of the paper. -/
def Frankl : Prop := ∀ F : Finset (Finset ℕ), Fam F → ∃ i, F.card ≤ 2 * freq F i

/-- Assertion 2 of Corollary 3, optionally restricted to witnesses of size `s`. -/
def Extends (size : Finset ℕ → Prop) : Prop :=
  ∀ F : Finset (Finset ℕ), Fam F → ∀ B, B.Nonempty → B ⊂ U F → size B → Witness F B →
    ∃ i ∈ U F \ B, Witness F (insert i B)

/-- Bouchard's Question 2.5: a family with a singleton witness has witnesses of all larger sizes. -/
def Bouchard : Prop :=
  ∀ F : Finset (Finset ℕ), Fam F → (∃ x ∈ U F, Witness F {x}) →
    ∀ k, 1 ≤ k → k ≤ (U F).card → ∃ C ⊆ U F, C.card = k ∧ Witness F C

/-- Assertion 4: for `|U| ≥ 2`, a singleton witness implies some two-point witness. -/
def TwoPoint : Prop :=
  ∀ F : Finset (Finset ℕ), Fam F → 2 ≤ (U F).card → (∃ x ∈ U F, Witness F {x}) →
    ∃ C ⊆ U F, C.card = 2 ∧ Witness F C

/-- Corollary 3 (equiv, p. 2). Frankl's conjecture, the one-point extension of every nonempty proper
witness, Bouchard's Question 2.5 and the two-point assertion are equivalent; for each fixed `s ≥ 1`
the extension restricted to witnesses of size `s` is also equivalent. -/
def Corollary_3 : Prop :=
  (Frankl ↔ Extends fun _ => True) ∧ (Extends (fun _ => True) ↔ Bouchard) ∧ (Bouchard ↔ TwoPoint) ∧
  ∀ s : ℕ, 1 ≤ s → (Frankl ↔ Extends fun B => B.card = s)

/-- The section families `𝓐_T = {A \ S : A ∈ 𝓕, A ∩ S = T}` of a trace `T` of `S`. -/
def sec (F : Finset (Finset ℕ)) (S T : Finset ℕ) : Finset (Finset ℕ) := (F.filter fun A => A ∩ S = T).image (· \ S)

/-- The traces of `S`. -/
def traces (F : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) := F.image (· ∩ S)

/-- `N_T(i) = #{X ∈ 𝓐_T : i ∈ X}`. -/
def N (F : Finset (Finset ℕ)) (S T : Finset ℕ) (i : ℕ) : ℕ := #{X ∈ sec F S T | i ∈ X}

/-- Theorem 5 (strict, p. 3). Fix `S ⊊ U` with `m_T > m_R` whenever `T ⊊ R` are traces. For every
probability vector `λ` on the traces, `max_{i ∈ V} Σ_T λ_T N_T(i)/m_T ≥ α` (`V = U \ S`); equivalently
some probability vector `w` on `V` has `Σ_i w_i N_T(i) ≥ α m_T` for every trace. -/
def Theorem_5 : Prop :=
  ∀ F : Finset (Finset ℕ), Fam F → ∀ S, S ⊂ U F →
    (∀ T ∈ traces F S, ∀ R ∈ traces F S, T ⊂ R → (sec F S R).card < (sec F S T).card) →
    (∀ lam : Finset ℕ → ℝ, (∀ T, 0 ≤ lam T) → ∑ T ∈ traces F S, lam T = 1 →
      ∃ i ∈ U F \ S, alpha ≤ ∑ T ∈ traces F S, lam T * (N F S T i : ℝ) / (sec F S T).card) ∧
    (∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i ∈ U F \ S, w i = 1 ∧
      ∀ T ∈ traces F S, alpha * (sec F S T).card ≤ ∑ i ∈ U F \ S, w i * N F S T i)

/-- Theorem 6 (chain, p. 4). For any chain of traces `T_1 ⊊ ⋯ ⊊ T_l` with a nonempty row in
`𝓐_{T_1}`, and `d_j = min_{h ≤ j} m_{T_h}`, there are nonnegative weights `w_i` on `V` summing to one
with `Σ_i w_i N_{T_j}(i) ≥ α d_j` for every `j`. -/
def Theorem_6 : Prop :=
  ∀ F : Finset (Finset ℕ), Fam F → ∀ S, S ⊂ U F → ∀ (l : ℕ) (T : Fin (l + 1) → Finset ℕ),
    (∀ j, T j ∈ traces F S) → StrictMono T → (∃ X ∈ sec F S (T 0), X.Nonempty) →
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i ∈ U F \ S, w i = 1 ∧
      ∀ j : Fin (l + 1), alpha * ((univ.filter fun h : Fin (l + 1) => h ≤ j).inf' ⟨j, by simp⟩
          fun h => (sec F S (T h)).card : ℕ) ≤ ∑ i ∈ U F \ S, w i * N F S (T j) i

/-- Corollary 7 (two, p. 5). For `|U| ≥ 2` let `p₁ ≥ p₂` be the two largest membership fractions
(points counted separately). Then `p₂ ≥ α min{1, 2(1-p₁)}` and `inf_{|U| ≥ 2} (p₁ + p₂) = 2α`; the first
bound is sharp at `p₁ = 1/2`. -/
def Corollary_7 : Prop :=
  (∀ (F : Finset (Finset ℕ)) (x y : ℕ), Fam F → x ∈ U F → y ∈ U F → x ≠ y →
    (∀ z ∈ U F, z ≠ x → freq F z ≤ freq F y) → (∀ z ∈ U F, freq F z ≤ freq F x) →
    alpha * min 1 (2 * (1 - (freq F x : ℝ) / F.card)) ≤ (freq F y : ℝ) / F.card) ∧
  sInf {s | ∃ (F : Finset (Finset ℕ)) (x y : ℕ), Fam F ∧ x ∈ U F ∧ y ∈ U F ∧ x ≠ y ∧
      (∀ z ∈ U F, z ≠ x → freq F z ≤ freq F y) ∧ (∀ z ∈ U F, freq F z ≤ freq F x) ∧
      s = ((freq F x : ℝ) + freq F y) / F.card} = 2 * alpha ∧
  sInf {p | ∃ (F : Finset (Finset ℕ)) (x y : ℕ), Fam F ∧ x ∈ U F ∧ y ∈ U F ∧ x ≠ y ∧
      (∀ z ∈ U F, z ≠ x → freq F z ≤ freq F y) ∧ (∀ z ∈ U F, freq F z ≤ freq F x) ∧
      (freq F x : ℝ) / F.card = 1 / 2 ∧ p = (freq F y : ℝ) / F.card} = alpha

end LeanProofs.OCP.FranklExtension.Paper
