import LeanProofs.E142.Table.Statements
import LeanProofs.Common.LiftsPoly
import LeanProofs.E142.PeriodicLifts.AffineData
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Order.Partition.Finpartition
import Mathlib.LinearAlgebra.Dimension.Finrank


namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Polynomial Finset
open LeanProofs.E142.Table (lg Record coeff)

/-! ### Theorem 1 -/

/-- The coefficient of Table 1 (tab:coeff): `C_k = n (2^{n-1} γ ∏_{j ≤ n-2} lg(1/ρ_{2^j}))^{1/n}` with the
table's rational inputs; `n = 3` for `k ≤ 8`, `n = 4` for `9 ≤ k ≤ 16`. -/
noncomputable def Ck : ℕ → ℝ
  | 5 => coeff 3 1 [lg (3 / 2), lg 4]
  | 6 => coeff 3 1 [lg (3 / 2), lg 4]
  | 7 => coeff 3 (2 / 3) [lg (4 / 3), lg (90 / 23)]
  | 8 => coeff 3 (1 / 2) [lg (4 / 3), lg 3]
  | 9 => coeff 4 1 [lg (4 / 3), lg (1728 / 583), lg 16]
  | 10 => coeff 4 1 [lg (5 / 4), lg (144 / 49), lg (1344000 / 84911)]
  | 11 => coeff 4 (4 / 5) [lg (5 / 4), lg (864 / 295), lg (43200 / 2857)]
  | 12 => coeff 4 (4 / 5) [lg (5 / 4), lg (1890 / 647), lg (1512000 / 105409)]
  | 13 => coeff 4 (2 / 3) [lg (60 / 49), lg (1260 / 437), lg (1760 / 123)]
  | 14 => coeff 4 (2 / 3) [lg (6 / 5), lg (8 / 3), lg 10]
  | 15 => coeff 4 (4 / 7) [lg (20 / 17), lg (8 / 3), lg 10]
  | 16 => coeff 4 (1 / 2) [lg (20 / 17), lg (8 / 3), lg 10]
  | _ => 0

/-- Theorem 1 (thm:main, page 1): for `5 ≤ k ≤ 16`, `r_k(N) ≥ N 2^{-(C_k+o(1)) L^{1/n}}`, `n = ⌈lg k⌉`. -/
def Theorem_1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 16 → Record k (if k ≤ 8 then 3 else 4) (Ck k)

/-! ### Section 2: from a circle test to a lower bound -/

/-- `q` is the largest integer at most `H^{1/d}` congruent to `1 mod M`. -/
def IsStepBase (M d H q : ℕ) : Prop :=
  q ≡ 1 [MOD M] ∧ (q : ℝ) ≤ (H : ℝ) ^ (1 / (d : ℝ)) ∧
    ∀ q' : ℕ, q' ≡ 1 [MOD M] → (q' : ℝ) ≤ (H : ℝ) ^ (1 / (d : ℝ)) → q' ≤ q

/-- Lemma 2 (lem:step, page 2). If `ρ` is admissible at `(k,D)` with lift modulus `M`, then for `d` large and `q`
the largest integer `≤ H^{1/d}` with `q ≡ 1 mod M`, `q ≥ d²`, `H' = d q²`:
`r_{k,D}(H)/H ≫ ρ^d d^{-O(1)} r_{k,2D}(H')/H'` (constants depending on the admissible test only), and
`lg H' = 2 lg H / d + lg d + O_M(1/q)` (the constant depending on `M` only). -/
def Lemma_2 : Prop :=
  (∀ (k D M : ℕ) (ρ : ℝ), AdmissibleWith k D M ρ →
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℝ, ∃ d₀ : ℕ, ∀ d H q : ℕ, d₀ ≤ d → IsStepBase M d H q → d ^ 2 ≤ q →
      C * ρ ^ d * (d : ℝ) ^ (-e) * ((rkD k (2 * D) (d * q ^ 2) : ℝ) / ((d * q ^ 2 : ℕ) : ℝ))
        ≤ (rkD k D H : ℝ) / H) ∧
  (∀ M : ℕ, 0 < M → ∃ c' : ℝ, ∀ d H q : ℕ, 1 ≤ d → IsStepBase M d H q → d ^ 2 ≤ q →
      |lg ((d * q ^ 2 : ℕ) : ℝ) - (2 * lg H / d + lg d)| ≤ c' / q)

/-- Proposition 3 (prop:compose, page 3, "Composition"). `n = ⌈lg k⌉`; if `ρ_{2^j} ∈ (0,1)` is admissible at
`(k, 2^j)` for `0 ≤ j ≤ n-2`, `0 < γ ≤ 1` and `r_{k,2^{n-1}}(H) ≥ H^{1-γ-o(1)}`, then
`r_k(N) ≥ N 2^{-(C+o(1)) L^{1/n}}` with `C = n (2^{n-1} γ ∏_j lg(1/ρ_{2^j}))^{1/n}`. Here `ρ j` is `ρ_{2^j}`. -/
def Proposition_3 : Prop :=
  ∀ (k : ℕ) (ρ : ℕ → ℝ) (γ : ℝ),
    (∀ j : ℕ, j + 2 ≤ Nat.clog 2 k → 0 < ρ j ∧ ρ j < 1 ∧ Admissible k (2 ^ j) (ρ j)) →
    0 < γ → γ ≤ 1 → TerminalBound k (2 ^ (Nat.clog 2 k - 1)) γ →
    Record k (Nat.clog 2 k) (rankinCoeff (Nat.clog 2 k) γ ρ)

/-! ### Section 3: a criterion using periodic components -/

/-- `u` is a mean-zero periodic sequence of period `p` with `1 ≤ p ≤ r`. -/
def IsPeriodicPart (r p : ℕ) (u : ℕ → ℝ) : Prop :=
  1 ≤ p ∧ p ≤ r ∧ (∀ i, u (i + p) = u i) ∧ ∑ i ∈ range p, u i = 0

/-- A decomposition `x_i = P(i) + u_i` on `0 ≤ i < k` with `P` real of degree `≤ D` and `u` mean-zero periodic of
period `p ≤ r` (as in Lemma 4). -/
def HasDecomposition (k D r : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ D ∧ ∃ p : ℕ, ∃ u : ℕ → ℝ, IsPeriodicPart r p u ∧
    ∀ i < k, x i = P.eval (i : ℝ) + u i

/-- Lemma 4 (lem:period, page 4, "Decomposition"), `r, D ≥ 1`. (a) If `k ≥ D + r + 1` and `x_0, …, x_{k-1}` has
circle degree `≤ D` with `0 ≤ x_i < r/((r+1)2^{D-1})`, then `x = P + u` as in `HasDecomposition`. (b) For any such
decomposition of a circle sequence (no interval hypothesis), `M_r (u_i - u_0) ∈ ℤ`. -/
def Lemma_4 : Prop :=
  (∀ (D r k : ℕ) (x : ℕ → ℝ), 1 ≤ D → 1 ≤ r → D + r + 1 ≤ k → CircleDegLE k D x →
    (∀ i < k, 0 ≤ x i ∧ x i < (r : ℝ) / ((r + 1) * 2 ^ (D - 1))) → HasDecomposition k D r x) ∧
  (∀ (D r k : ℕ) (x : ℕ → ℝ) (P : ℝ[X]) (p : ℕ) (u : ℕ → ℝ), 1 ≤ D → 1 ≤ r → D + r + 1 ≤ k →
    CircleDegLE k D x → P.natDegree ≤ D → IsPeriodicPart r p u → (∀ i < k, x i = P.eval (i : ℝ) + u i) →
    ∀ i : ℕ, ∃ z : ℤ, (Mr D r : ℝ) * (u i - u 0) = z)

/-- Lemma 5 (lem:bin, page 4, "A common sum of squares"), `r, D ≥ 1`, `k ≥ K(D,r)`: there is `d₀` such that for
every `d ≥ d₀` and every `d × k` array in `[0,1)` (rows `j`, positions `i`) whose rows have circle degree `≤ D` and
decompositions as in Lemma 4 (periods `≤ r`, possibly different), with `‖M_r x_{j,0}‖ ≥ 1/d` for every row and the
`k` column sums of squares in one interval of length `d^{-3D}`, every row `{M_r x_{j,i}}` has real degree
`≤ D`. -/
def Lemma_5 : Prop :=
  ∀ D r k : ℕ, 1 ≤ D → 1 ≤ r → KDr D r ≤ k → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ x : ℕ → Fin d → ℝ, (∀ i < k, ∀ j, 0 ≤ x i j ∧ x i j < 1) →
    (∀ j, CircleDegLE k D (fun i => x i j)) → (∀ j, HasDecomposition k D r (fun i => x i j)) →
    (∀ j, 1 / (d : ℝ) ≤ circNorm ((Mr D r : ℝ) * x 0 j)) →
    (∃ β : ℝ, ∀ i < k, β ≤ ∑ j, x i j ^ 2 ∧ ∑ j, x i j ^ 2 ≤ β + (d : ℝ) ^ (-(3 * D : ℝ))) →
    ∀ j, DegLE k D (fun i => Int.fract ((Mr D r : ℝ) * x i j))

/-- Theorem 6 (thm:general, page 5). If `r, D ≥ 1` and `k ≥ K(D,r)`, `ρ = r/((r+1)2^{D-1})` is admissible at
`(k,D)`. Also `1/10` is admissible at `(k,4)` for `k ≥ 14`. -/
def Theorem_6 : Prop :=
  (∀ D r k : ℕ, 1 ≤ D → 1 ≤ r → KDr D r ≤ k → Admissible k D ((r : ℝ) / ((r + 1) * 2 ^ (D - 1)))) ∧
  (∀ k : ℕ, 14 ≤ k → Admissible k 4 (1 / 10))

/-- `F = ∏_{p=1}^r Φ_p` (page 5). -/
noncomputable def cycloProd (r : ℕ) : ℝ[X] := ∏ p ∈ Finset.Icc 1 r, Polynomial.cyclotomic p ℝ

/-- Proposition 7 (prop:convex, page 5), `r ≥ 1`, `I = (0, r/(r+1))`. Let `w` be convex and not affine on `I`, and
`B(z) = ∑_{i<k} b_i z^i` a nonzero real polynomial with `B(1) = 0`. If `∑_i b_i w(x_i) ≥ 0` for every circle
progression `x_0, …, x_{k-1}` in `I`, then `F² ∣ B`; in particular `k ≥ 2 A_r + 1`. -/
def Proposition_7 : Prop :=
  ∀ (r k : ℕ) (w : ℝ → ℝ) (B : ℝ[X]), 1 ≤ r →
    ConvexOn ℝ (Set.Ioo (0 : ℝ) (r / (r + 1))) w →
    (¬ ∃ α β : ℝ, ∀ y ∈ Set.Ioo (0 : ℝ) (r / (r + 1)), w y = α * y + β) →
    B ≠ 0 → B.natDegree < k → B.eval 1 = 0 →
    (∀ x : ℕ → ℝ, (∀ i < k, x i ∈ Set.Ioo (0 : ℝ) (r / (r + 1))) → CircleDegLE k 1 x →
      0 ≤ ∑ i ∈ range k, B.coeff i * w (x i)) →
    (cycloProd r) ^ 2 ∣ B ∧ 2 * Ar r + 1 ≤ k

/-! ### Section 4: linear tests -/

/-- A parameter set of Section 4: length `k`, grid `B`, numerator `a` (density `a/B`), multiplier `M`, and the
weight array `T` (rows `0 ≤ i ≤ (k-1)/2`, columns `0 ≤ v ≤ a/2`). -/
structure AffineTest where
  k : ℕ
  B : ℕ
  a : ℕ
  M : ℕ
  T : List (List ℤ)

/-- `f_i(v) = T_{min(i,k-1-i), min(v,a-v)}` at the integers `0 ≤ v ≤ a` (page 6). -/
def AffineTest.val (τ : AffineTest) (i v : ℕ) : ℤ :=
  (τ.T.getD (min i (τ.k - 1 - i)) []).getD (min v (τ.a - v)) 0

/-- `f_i` on `[0,a]`: linear interpolation of the integer values. -/
noncomputable def AffineTest.f (τ : AffineTest) (i : ℕ) (v : ℝ) : ℝ :=
  (1 - (v - ⌊v⌋₊)) * τ.val i ⌊v⌋₊ + (v - ⌊v⌋₊) * τ.val i (⌊v⌋₊ + 1)

/-- The cost `𝒞 = ∑_i f_i(B x_i)`. -/
noncomputable def AffineTest.cost (τ : AffineTest) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range τ.k, τ.f i (τ.B * x i)

/-- The five parameter sets (page 6): `(k, B, a, M) = (7,12,9,6), (10,60,48,12), (13,60,49,60), (14,60,50,60),
(15,60,51,60)` with the arrays `SEVEN, TEN, THIRTEEN, FOURTEEN, FIFTEEN` of `affine.py`. -/
def affineTests : List AffineTest :=
  [⟨7, 12, 9, 6, tableSeven⟩, ⟨10, 60, 48, 12, tableTen⟩, ⟨13, 60, 49, 60, tableThirteen⟩,
   ⟨14, 60, 50, 60, tableFourteen⟩, ⟨15, 60, 51, 60, tableFifteen⟩]

/-- Lemma 8 (lem:linear, page 6). For each parameter set: if `x_0, …, x_{k-1}` is a circle progression in
`[0, a/B)` and `‖B x_i‖ ≥ η > 0` at all positions, then `𝒞 ≥ 0`, and `𝒞 ≥ η/(k-1)` unless `{M x_i}` is a real
progression. -/
def Lemma_8 : Prop :=
  ∀ τ ∈ affineTests, ∀ (x : ℕ → ℝ) (η : ℝ), CircleDegLE τ.k 1 x →
    (∀ i < τ.k, 0 ≤ x i ∧ x i < (τ.a : ℝ) / τ.B) → 0 < η →
    (∀ i < τ.k, η ≤ circNorm ((τ.B : ℝ) * x i)) →
    0 ≤ τ.cost x ∧ (¬ DegLE τ.k 1 (fun i => Int.fract ((τ.M : ℝ) * x i)) → η / ((τ.k : ℝ) - 1) ≤ τ.cost x)

/-! ### Section 7: sparse sets at the last degree -/

/-- The extension by zero of a sequence on `Fin k` to `ℕ`. -/
def extend {k : ℕ} (y : Fin k → ℚ) : ℕ → ℚ := fun i => if h : i < k then y ⟨i, h⟩ else 0

/-- The space of rational sequences of length `k` of degree at most `D` that are constant on each block of the
partition `π` of the positions (page 11). -/
def blockSpace (k D : ℕ) (π : Finpartition (Finset.univ : Finset (Fin k))) : Submodule ℚ (Fin k → ℚ) where
  carrier := {y | DegLE k D (extend y) ∧ ∀ i j, π.part i = π.part j → y i = y j}
  add_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨?_, fun i j h => by simp [hy' i j h, hz' i j h]⟩
    have : extend (y + z) = extend y + extend z := by
      funext i; unfold extend; by_cases h : i < k <;> simp [h]
    rw [this]; exact hy.add hz
  zero_mem' := by
    refine ⟨?_, fun _ _ _ => rfl⟩
    have : extend (0 : Fin k → ℚ) = fun _ => 0 := by funext i; unfold extend; by_cases h : i < k <;> simp [h]
    rw [this]; exact degLE_const k D 0
  smul_mem' := by
    rintro c y ⟨hy, hy'⟩
    refine ⟨?_, fun i j h => by simp [hy' i j h]⟩
    have : extend (c • y) = c • extend y := by
      funext i; unfold extend; by_cases h : i < k <;> simp [h]
    rw [this]; exact hy.smul c

/-- The hypothesis of Lemma 9: `(s-1)/(r-1) ≤ γ` for every partition of the `k` positions into `r ≥ 2` blocks
whose space `blockSpace` has dimension `s ≥ 2`. -/
def ThinHyp (k D : ℕ) (γ : ℝ) : Prop :=
  ∀ π : Finpartition (Finset.univ : Finset (Fin k)), 2 ≤ π.parts.card →
    2 ≤ Module.finrank ℚ (blockSpace k D π) →
    ((Module.finrank ℚ (blockSpace k D π) : ℝ) - 1) / ((π.parts.card : ℝ) - 1) ≤ γ


def Lemma_9 : Prop :=
  ∀ (k D : ℕ) (γ : ℝ), 1 ≤ D → 2 ≤ k → ThinHyp k D γ →
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, 1 ≤ H → c * (H : ℝ) ^ (1 - γ) ≤ (rkD k D H : ℝ)

/-- Proposition 10 (prop:thin, page 11): the exponents `γ = 2/3, 4/5, 2/3, 4/7` may be taken in Lemma 9 at
`(k,D) = (7,4), (11,8), (13,8), (15,8)`. -/
def Proposition_10 : Prop :=
  ThinHyp 7 4 (2 / 3) ∧ ThinHyp 11 8 (4 / 5) ∧ ThinHyp 13 8 (2 / 3) ∧ ThinHyp 15 8 (4 / 7)

/-- Proposition 11 (prop:graph, page 11). For even `D ≥ 4`, `r_{2D,D}(H) ≥ H^{1/2-o(1)}`; in particular
`γ = 1/2` at `(8,4)` and `(16,8)`. -/
def Proposition_11 : Prop :=
  ∀ D : ℕ, 4 ≤ D → Even D → TerminalBound (2 * D) D (1 / 2)

end LeanProofs.E142.PeriodicLifts
