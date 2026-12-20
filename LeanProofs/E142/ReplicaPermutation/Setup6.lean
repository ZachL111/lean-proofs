import LeanProofs.E142.ReplicaPermutation.Hosts
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base


open Finset Filter
open scoped BigOperators Topology

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

section Prices

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `ν_{H,y}(s) = μ(y+s) v_H(s)` (l.1729). -/
noncomputable def nuLoc (μ : G → ℝ) (H : AngularHost G) (y : G) : G → ℝ :=
  fun s => μ (y + s) * H.normInd s

open Classical in
/-- The objective of eq. (sec3-square-score) at a law `p` on `Ĝ` and a helper `f`, with the paper's convention
that it is `-∞` when `p` charges a zero of `(ν f)^`. The noise is `N_H` at scaling `c`. -/
noncomputable def squareObjective (M c β : ℝ) (H : AngularHost G) (ν : G → ℝ)
    (p : AddChar G ℂ → ℝ) (f : G → ℂ) : EReal :=
  if ∃ a, p a ≠ 0 ∧ ftC (fun s => (ν s : ℂ) * f s) a = 0 then ⊥
  else ((∑ a, p a * Real.log ‖ftC (fun s => (ν s : ℂ) * f s) a‖ +
      β * noiseScore (H.noise M c) p : ℝ) : EReal)

/-- The exact local square score `K_β(H,y)` (eq. (sec3-square-score)): the supremum over laws `p` on `Ĝ` and
square helpers `f` with `∫ ν_{H,y} |f|^2 = 1`. It is `-∞` (the empty supremum) when no helper exists, i.e. when
`∫ ν_{H,y} = 0`, as the paper stipulates. -/
noncomputable def squareScore (μ : G → ℝ) (M c β : ℝ) (H : AngularHost G) (y : G) : EReal :=
  ⨆ (p : AddChar G ℂ → ℝ) (_ : IsLaw p) (f : G → ℂ) (_ : 𝔼 s, nuLoc μ H y s * ‖f s‖ ^ 2 = 1),
    squareObjective M c β H (nuLoc μ H y) p f

/-- The host price `c(H) = d(H)/m + v(H)/W` with `m = L^A`, `W = L^ω` (l.2087). -/
noncomputable def hostPrice (L A ω : ℝ) (H : AngularHost G) : ℝ :=
  (H.d : ℝ) / L ^ A + H.logRadiusCost / L ^ ω

/-- The local mass `s(H,y) = ∫ μ(y+x) v_H(x) dx` (l.2088). -/
noncomputable def localMass (μ : G → ℝ) (H : AngularHost G) (y : G) : ℝ := 𝔼 x, nuLoc μ H y x

open Classical in
/-- The log-root mass `k(H,y) = (1/2) log s(H,y)`, `-∞` when `s = 0` (l.2089-2090). -/
noncomputable def logRootMass (μ : G → ℝ) (H : AngularHost G) (y : G) : EReal :=
  if localMass μ H y = 0 then ⊥ else ((Real.log (localMass μ H y) / 2 : ℝ) : EReal)

/-- The hosts over which the global prices are taken: regular angular hosts (valid in the sense of Definition
2.18(a) for `M = L^8`) of rank `d(H) ≤ M^2` (l.2093-2096). -/
def PriceHost (L : ℝ) (H : AngularHost G) : Prop :=
  H.IsValid (L ^ (8 : ℝ)) ∧ H.IsRegular (L ^ (8 : ℝ)) ∧ (H.d : ℝ) ≤ (L ^ (8 : ℝ)) ^ 2

/-- The global mass price `P(0) = sup_{H,y} (k(H,y) - c(H))` (l.2093). -/
noncomputable def priceZero (μ : G → ℝ) (L A ω : ℝ) : ℝ :=
  (⨆ (H : AngularHost G) (_ : PriceHost L H) (y : G),
    logRootMass μ H y - ((hostPrice L A ω H : ℝ) : EReal)).toReal

/-- The global cubic square price `P(1/3) = sup_{H,y} (K_{1/3}(H,y) - c(H))` (l.2095), with `N_H` taken at the
scaling `scaling H`. -/
noncomputable def priceThird (μ : G → ℝ) (scaling : AngularHost G → ℝ) (L A ω : ℝ) : ℝ :=
  (⨆ (H : AngularHost G) (_ : PriceHost L H) (y : G),
    squareScore μ (L ^ (8 : ℝ)) (scaling H) (1 / 3) H y - ((hostPrice L A ω H : ℝ) : EReal)).toReal

/-- The price gap `Δ = P(1/3) - P(0)` (l.2098). -/
noncomputable def priceGap (μ : G → ℝ) (scaling : AngularHost G → ℝ) (L A ω : ℝ) : ℝ :=
  priceThird μ scaling L A ω - priceZero μ L A ω

/-- The host mass scale `S_H = exp(2(P(0) + c(H)))` (l.2098). -/
noncomputable def massScale (μ : G → ℝ) (L A ω : ℝ) (H : AngularHost G) : ℝ :=
  Real.exp (2 * (priceZero μ L A ω + hostPrice L A ω H))

/-- The normalized localized measure `λ_{H,y}(x) = μ(y+x) v_H(x) / S_H` (l.2103). -/
noncomputable def localized (μ : G → ℝ) (L A ω : ℝ) (H : AngularHost G) (y : G) : G → ℝ :=
  fun x => nuLoc μ H y x / massScale μ L A ω H

end Prices

/-- The data of one term of a sequence in the standing setup of Section 6.1. Data only: every condition is in
`PhysInstance.Pointwise` or `StandingSeq`. -/
structure PhysInstance where
  /-- the group `G` -/
  G : Type
  [instG : AddCommGroup G]
  [instF : Fintype G]
  /-- the parameter `L` -/
  L : ℝ
  /-- the integer scale `k` -/
  k : ℕ
  /-- the representation box parameter `w_-` -/
  wMinus : ℝ
  /-- the density `μ` -/
  μ : G → ℝ
  /-- the chosen scaling of `Ω_{H'}` for every host `H'` (Definition 2.18(d)) -/
  scaling : AngularHost G → ℝ
  /-- the host `H` -/
  H : AngularHost G
  /-- the translate `y_0` -/
  y0 : G
  /-- the unit square helper `f_0` -/
  f0 : G → ℂ
  /-- number of additional axes of `𝒜_0` -/
  nExtra : ℕ
  /-- the additional axes of `𝒜_0` -/
  extraAxis : Fin nExtra → AddChar G ℂ
  /-- their nominal radii -/
  extraRadius : Fin nExtra → ℝ
  /-- the alphabet `E_0` -/
  E : Type
  [instE : Fintype E]
  /-- the group map `γ : E_0 → Ĝ` -/
  γ : E → AddChar G ℂ
  /-- the weights `w_x` -/
  wt : E → ℝ
  /-- the constituent sets `D_x` -/
  D : E → Finset (AddChar G ℂ)
  /-- the fixed shift `d_0` -/
  d0 : AddChar G ℂ
  /-- the number of slots `K_0` -/
  K0 : ℕ
  /-- the slot alphabets `𝒱_i` -/
  slot : Fin K0 → Finset (AddChar G ℂ)
  /-- the slot exponents `B_i` -/
  B : Fin K0 → ℝ
  /-- the witness maps, `U i x = v_{i, U_i(x)}` -/
  U : Fin K0 → E → AddChar G ℂ

attribute [instance] PhysInstance.instG PhysInstance.instF PhysInstance.instE

namespace PhysInstance

variable (I : PhysInstance)

/-- `Q = log L`. -/
noncomputable def Q : ℝ := Real.log I.L
/-- `M = L^8`. -/
noncomputable def M : ℝ := I.L ^ (8 : ℝ)

/-- The base axis list `𝒜_0`: the axes of `H` with radii `r_i(H)`, then the additional axes. -/
def baseAxes : AxisList I.G where
  n := I.H.d + I.nExtra
  axis := Fin.append I.H.axis I.extraAxis
  radius := Fin.append I.H.radius I.extraRadius

/-- `λ = λ_{H, y_0}` at exponents `(A, ω)`. -/
noncomputable def lam (A ω : ℝ) : I.G → ℝ := localized I.μ I.L A ω I.H I.y0

/-- `Z = (λ f_0)^`. -/
noncomputable def Z (A ω : ℝ) : AddChar I.G ℂ → ℂ := ftC fun x => (I.lam A ω x : ℂ) * I.f0 x

/-- `w(E_0) = ∑_x w_x`. -/
noncomputable def totalWeight : ℝ := ∑ x, I.wt x

/-- `z_{E_0} = log_L w(E_0)`. -/
noncomputable def zE : ℝ := Real.log I.totalWeight / Real.log I.L

/-- The list price `P^list(u) = ∑_{i ≤ K_0} (B_i - u)_+`. -/
noncomputable def listPrice (u : ℝ) : ℝ := ∑ i, max (I.B i - u) 0

/-- The conditions of the standing setup that hold exactly at each term (no asymptotic symbol). -/
def Pointwise (A ω : ℝ) : Prop :=
  -- `G` finite abelian of odd order with `log_2 |G| ≤ M`
  Odd (Fintype.card I.G) ∧ Real.logb 2 (Fintype.card I.G) ≤ I.M ∧
  -- `μ : G → [0, e^L]` a probability density
  (∀ x, 0 ≤ I.μ x ∧ I.μ x ≤ Real.exp I.L) ∧ 𝔼 x, I.μ x = 1 ∧
  -- the scaling of `Ω_{H'}` is admissible at every valid regular host
  (∀ H' : AngularHost I.G, H'.IsValid I.M → H'.IsRegular I.M →
      H'.IsAdmissibleScaling I.M (I.scaling H')) ∧
  -- `H` is a regular angular host
  I.H.IsValid I.M ∧ I.H.IsRegular I.M ∧
  -- `f_0` is a unit square helper for `λ_{H, y_0}`
  𝔼 x, I.lam A ω x * ‖I.f0 x‖ ^ 2 = 1 ∧
  -- `k` is a positive integer
  1 ≤ I.k ∧
  -- additional axes have nominal radius at most `1`
  (∀ j, 0 < I.extraRadius j ∧ I.extraRadius j ≤ 1) ∧
  -- positive weights; pairwise disjoint constituent sets with `H`-separated union
  (∀ x, 0 < I.wt x) ∧ (∀ x x', x ≠ x' → Disjoint (I.D x) (I.D x')) ∧
  I.H.IsSeparated I.M (I.scaling I.H) (⋃ x, (I.D x : Set (AddChar I.G ℂ))) ∧
  -- the list representation (eq. (sec6-rep))
  (∀ x, I.γ x - I.d0 - ∑ i, I.U i x ∈ I.baseAxes.box I.wMinus) ∧
  (∀ i, 0 ≤ I.B i ∧ ((I.slot i).card : ℝ) ≤ I.L ^ I.B i ∧ ∀ x, I.U i x ∈ I.slot i)

end PhysInstance

/-- The standing physical, constituent and list-representation hypotheses of Section 6.1 (eqs.
(sec6-constituent), (sec6-rep)) along a sequence `I`, at fixed exponents `A, ω, ζ, ν`.

* `L → ∞`; all exact conditions hold for all large `n`.
* `O(·)`: one constant `C` for all large `n`: `d(H) ≤ C m L`, `v(H) ≤ C W L`, `K_0 ≤ C k`, `∑ B_i ≤ C k`.
* `o(·)`: for every `δ > 0`, for all large `n`: at most `δ k m` additional axes, each of log cost
  `log(1/r_j) ≤ δ w_*`; uniformly in `x`, `w_x ≤ e^{δ k Q} ∑_{a ∈ D_x} e^{-2Δ}|Z(a)|^2` and
  `D_x - γ(x) ⊆ 𝒜_0[δ L^ζ]`.
* `k = L^{ν+o(1)}`: `log k / log L → ν`. `w_- = w_* + o(w_*)`: `(w_- - L^ζ)/L^ζ → 0`. -/
def StandingSeq (A ω ζ ν : ℝ) (I : ℕ → PhysInstance) : Prop :=
  Tendsto (fun n => (I n).L) atTop atTop ∧
  (∀ᶠ n in atTop, (I n).Pointwise A ω) ∧
  (∃ C : ℝ, ∀ᶠ n in atTop,
      ((I n).H.d : ℝ) ≤ C * ((I n).L ^ A * (I n).L) ∧
      (I n).H.logRadiusCost ≤ C * ((I n).L ^ ω * (I n).L) ∧
      ((I n).K0 : ℝ) ≤ C * (I n).k ∧
      ∑ i, (I n).B i ≤ C * (I n).k) ∧
  (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ((I n).nExtra : ℝ) ≤ δ * ((I n).k * (I n).L ^ A) ∧
      (∀ j, Real.log (1 / (I n).extraRadius j) ≤ δ * (I n).L ^ ζ) ∧
      (∀ x, (I n).wt x ≤ Real.exp (δ * (I n).k * (I n).Q) *
          ∑ a ∈ (I n).D x, Real.exp (-2 * priceGap (I n).μ (I n).scaling (I n).L A ω) *
            ‖(I n).Z A ω a‖ ^ 2) ∧
      (∀ x, ∀ a ∈ (I n).D x, a - (I n).γ x ∈ (I n).baseAxes.box (δ * (I n).L ^ ζ))) ∧
  Tendsto (fun n => Real.log ((I n).k : ℝ) / Real.log (I n).L) atTop (𝓝 ν) ∧
  Tendsto (fun n => ((I n).wMinus - (I n).L ^ ζ) / (I n).L ^ ζ) atTop (𝓝 0)

/-- The conclusion of Theorems 6.1, 6.2 and Lemma 6.3(b) for one sequence `I`:
`P^list(u) ≥ coef(u) log_L w(E_0) - o(k)` with the `o(k)` uniform in `u ∈ [0,t]`, i.e. for every `ε > 0`, for all
large `n`, for all `u ∈ [0,t]`, `coef(u) z_{E_0} - ε k ≤ P^list(u)`. -/
def ListBoundSeq (I : ℕ → PhysInstance) (t : ℝ) (coef : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (0 : ℝ) t,
    coef u * (I n).zE - ε * (I n).k ≤ (I n).listPrice u

/-- The single-threshold conclusion `P^list(t) ≥ c log_L w(E_0) - o(k)` for one sequence `I` (Proposition 6.15
and the hypothesis of Lemma 6.3(b)). -/
def ListBoundAtSeq (I : ℕ → PhysInstance) (t c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, c * (I n).zE - ε * (I n).k ≤ (I n).listPrice t

/-- The shape of the conclusions of Theorems 6.1 and 6.2: for every `ω ∈ (0,1/4)`, `ζ ∈ (0,ω)` and every sequence
in the standing setup at `(A, ω, ζ, ν)`, `ListBoundSeq I t coef`. -/
def PhysListBound (A ν t : ℝ) (coef : ℝ → ℝ) : Prop :=
  ∀ ω ζ : ℝ, 0 < ω → ω < 1 / 4 → 0 < ζ → ζ < ω →
    ∀ I : ℕ → PhysInstance, StandingSeq A ω ζ ν I → ListBoundSeq I t coef

/-- The shape of the conclusion of Proposition 6.15: `ListBoundAtSeq I t c` for every sequence in the standing
setup at `(A, ω, ζ, ν)`. -/
def PhysListBoundAt (A ν t c : ℝ) : Prop :=
  ∀ ω ζ : ℝ, 0 < ω → ω < 1 / 4 → 0 < ζ → ζ < ω →
    ∀ I : ℕ → PhysInstance, StandingSeq A ω ζ ν I → ListBoundAtSeq I t c

end LeanProofs.E142.ReplicaPermutation
