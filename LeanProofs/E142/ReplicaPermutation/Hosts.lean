import LeanProofs.Common.Entropy
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Finset.Basic


open Finset
open scoped BigOperators Pointwise ComplexConjugate

namespace LeanProofs.E142.ReplicaPermutation

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The phase distance `‖γ(x)‖ ∈ [0, 1/2]` in turns. -/
noncomputable def phaseDist (γ : AddChar G ℂ) (x : G) : ℝ := |Complex.arg (γ x)| / (2 * Real.pi)

/-- An angular Bohr host: `d` axes `γ_i ∈ Ĝ` with radii `r_i` (Definition 2.18(a)). Empty lists, repeated axes
and trivial axes are allowed, as in the paper. -/
structure AngularHost (G : Type*) [AddCommGroup G] where
  /-- the rank `d(H)` -/
  d : ℕ
  /-- the axes `γ_1, …, γ_d` -/
  axis : Fin d → AddChar G ℂ
  /-- the radii `r_1, …, r_d` -/
  radius : Fin d → ℝ

namespace AngularHost

/-- Definition 2.18(a): `d ≤ M^4` and `0 < r_i ≤ 1/10`. -/
def IsValid (M : ℝ) (H : AngularHost G) : Prop :=
  (H.d : ℝ) ≤ M ^ 4 ∧ ∀ i, 0 < H.radius i ∧ H.radius i ≤ 1 / 10

open Classical in
/-- `H_u = {x ∈ G : ‖γ_i(x)‖ ≤ u r_i for all i}` (equal to `G` when `d = 0`). -/
noncomputable def dilate (H : AngularHost G) (u : ℝ) : Finset G :=
  univ.filter fun x => ∀ i, phaseDist (H.axis i) x ≤ u * H.radius i

/-- The volume `b_H = |H|/|G|`, `H = H_1`. -/
noncomputable def volume (H : AngularHost G) : ℝ := ((H.dilate 1).card : ℝ) / (Fintype.card G : ℝ)

open Classical in
/-- The normalized indicator `v_H = 1_H / b_H`. -/
noncomputable def normInd (H : AngularHost G) : G → ℝ := fun x => if x ∈ H.dilate 1 then (H.volume)⁻¹ else 0

/-- The absolute log radius cost `v(H) = max_i log(1/r_i)`, and `0` when `d = 0` (`iSup` over the empty
index is `0` in `ℝ`). -/
noncomputable def logRadiusCost (H : AngularHost G) : ℝ := ⨆ i : Fin H.d, Real.log (1 / H.radius i)

/-- Regularity in the angular convention, eq. (sec2-ang-reg): `|H_{1+4τ}| ≤ (1 + M^{-20}) |H|`, `τ = M^{-30}`. -/
def IsRegular (M : ℝ) (H : AngularHost G) : Prop :=
  ((H.dilate (1 + 4 * M ^ (-30 : ℝ))).card : ℝ) ≤ (1 + M ^ (-20 : ℝ)) * ((H.dilate 1).card : ℝ)

end AngularHost

/-- The dual box `{∑ k_i γ_i : k_i ∈ ℤ, |k_i| ≤ W_i}` on axes `γ_i` with half-widths `W_i` (Definition
2.18(c)). For `W_i < 0` no integer qualifies and the box is empty, as the formula says. -/
noncomputable def dualBox {d : ℕ} (axis : Fin d → AddChar G ℂ) (W : Fin d → ℝ) : Finset (AddChar G ℂ) :=
  open Classical in
  (Fintype.piFinset fun i => Finset.Icc (-⌊W i⌋) ⌊W i⌋).image fun k => ∑ i, k i • axis i

namespace AngularHost

/-- `S_H`: the dual box on the axes of `H` of half-widths `M^35 / r_i` (Definition 2.18(d)). -/
noncomputable def sBox (M : ℝ) (H : AngularHost G) : Finset (AddChar G ℂ) :=
  dualBox H.axis fun i => M ^ (35 : ℝ) / H.radius i

/-- `Ω_H` at scaling `c`: the distinct elements of the dual box on the axes of `H` of half-widths `c M^70 / r_i`
(Definition 2.18(d)). -/
noncomputable def omegaSet (M c : ℝ) (H : AngularHost G) : Finset (AddChar G ℂ) :=
  dualBox H.axis fun i => c * M ^ (70 : ℝ) / H.radius i

open Classical in
/-- The scaling `c` is admissible for `H` (Definition 2.18(d)): `c ∈ [1,2]` and
`|Ω_H + S_H| ≤ (1 + M^{-10}) |Ω_H|`. -/
def IsAdmissibleScaling (M c : ℝ) (H : AngularHost G) : Prop :=
  1 ≤ c ∧ c ≤ 2 ∧
    ((H.omegaSet M c + H.sBox M).card : ℝ) ≤ (1 + M ^ (-10 : ℝ)) * ((H.omegaSet M c).card : ℝ)

/-- The attached noise `N_H`: the uniform law on `Ω_H` (at scaling `c`). -/
noncomputable def noise (M c : ℝ) (H : AngularHost G) : AddChar G ℂ → ℝ :=
  LeanProofs.Entropy.uniformOn (H.omegaSet M c)

/-- A set `D ⊆ Ĝ` is `H`-separated: the translates `a + Ω_H`, `a ∈ D`, are pairwise disjoint (l.6207-6209). -/
def IsSeparated (M c : ℝ) (H : AngularHost G) (D : Set (AddChar G ℂ)) : Prop :=
  D.Pairwise fun a a' => Disjoint (a +ᵥ H.omegaSet M c) (a' +ᵥ H.omegaSet M c)

end AngularHost

/-- The Fourier transform of a complex function, `F̂(γ) = ∫_G F(x) conj(χ_γ(x)) dx` with Haar probability
measure (l.1712-1713). -/
noncomputable def ftC (F : G → ℂ) (γ : AddChar G ℂ) : ℂ := 𝔼 x, F x * conj (γ x)

/-- An axis list with nominal radii: axes `γ_i` and radii `r_i`. -/
structure AxisList (G : Type*) [AddCommGroup G] where
  /-- number of axes -/
  n : ℕ
  /-- the axes -/
  axis : Fin n → AddChar G ℂ
  /-- the nominal radii -/
  radius : Fin n → ℝ

/-- `𝒜[v]`: the centered dual box of integer combinations with coefficient bounds `e^v / r_i` (l.6202-6204). -/
noncomputable def AxisList.box (𝒜 : AxisList G) (v : ℝ) : Finset (AddChar G ℂ) :=
  dualBox 𝒜.axis fun i => Real.exp v / 𝒜.radius i

end LeanProofs.E142.ReplicaPermutation
