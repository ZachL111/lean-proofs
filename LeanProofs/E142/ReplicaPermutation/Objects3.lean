import LeanProofs.E142.ReplicaPermutation.Setup
import LeanProofs.E142.ReplicaPermutation.Setup6


open Finset Filter
open scoped BigOperators Topology Pointwise

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

/-! ## Part 1: laws, scores and prices -/

section Laws

variable {E Γ : Type*} [Fintype E] [AddCommGroup Γ] [Fintype Γ]

/-- `F_w(q) = H(q) + E_q log w` (Theorem 3.18(ii), l.3133; `F_a` in Lemma 3.9, l.2420). -/
noncomputable def Fw (w q : E → ℝ) : ℝ := entropy q + ∑ j, q j * Real.log (w j)

open Classical in
/-- The law of `γ(X)` for `X ∼ p`. -/
noncomputable def pushLaw (γ : E → Γ) (p : E → ℝ) : Γ → ℝ := fun a => ∑ x, if γ x = a then p x else 0

/-- `ρ_j = law(T + ∑_{i ≤ j} γ(X_i))` for i.i.d. `X_i ∼ p` and an independent noise `T` (l.2940):
`ρ_0 = T`, `ρ_{j+1} = law(γ(X)) * ρ_j`. -/
noncomputable def rho (γ : E → Γ) (p : E → ℝ) (T : Γ → ℝ) : ℕ → Γ → ℝ
  | 0 => T
  | j + 1 => lawConv (pushLaw γ p) (rho γ p T j)

/-- `g_n(p, T) = (1/n) h_T(∑_{i ≤ n} γ(X_i)) = (H(ρ_n) - H(T))/n` (l.2942). -/
noncomputable def gRate (γ : E → Γ) (p : E → ℝ) (T : Γ → ℝ) (n : ℕ) : ℝ :=
  (entropy (rho γ p T n) - entropy T) / n

/-- The joint law of `(X_1, T + ∑_{i ≤ n} γ(X_i))`, for `n ≥ 1`: `(x, a) ↦ p(x) ρ_{n-1}(a - γ(x))`. -/
noncomputable def firstJoint (γ : E → Γ) (p : E → ℝ) (T : Γ → ℝ) (n : ℕ) : E × Γ → ℝ :=
  fun x => p x.1 * rho γ p T (n - 1) (x.2 - γ x.1)

/-- `b_n(p, T) = I(X_1; T + ∑_{i ≤ n} γ(X_i))` (l.2943), for `n ≥ 1`. -/
noncomputable def bInfo (γ : E → Γ) (p : E → ℝ) (T : Γ → ℝ) (n : ℕ) : ℝ :=
  mutualInfo (firstJoint γ p T n)

/-- A law is supported on a finite set. -/
def SupportedOn {α : Type*} (p : α → ℝ) (S : Finset α) : Prop := ∀ a, p a ≠ 0 → a ∈ S

/-- A law on a group is supported on a translate of `S`. -/
def SupportedOnTranslate (p : Γ → ℝ) (S : Finset Γ) : Prop := ∃ c : Γ, ∀ a, p a ≠ 0 → a - c ∈ S

/-- A symmetric noise: a law with `T(-a) = T(a)`. -/
def IsSymmLaw (T : Γ → ℝ) : Prop := IsLaw T ∧ ∀ a, T (-a) = T a

/-- Definition 2.18(c) (l.1512): the noise `N` absorbs the set `S`, with constant `C`:
`h_N(X) ≤ C M^{-10}` for every law `X` supported on `S`. (The paper writes `O(M^{-10})`; the constant is
quantified where the notion is used.) -/
def Absorbs (C M : ℝ) (N : Γ → ℝ) (S : Finset Γ) : Prop :=
  ∀ X : Γ → ℝ, IsLaw X → SupportedOn X S → noiseScore N X ≤ C * M ^ (-10 : ℝ)

open Classical in
/-- The support of a law, as a finset. -/
noncomputable def lawSupport {α : Type*} [Fintype α] (p : α → ℝ) : Finset α := univ.filter fun a => p a ≠ 0

end Laws

/-! ## Part 2: random variables on a finite probability space -/

section RV

variable {Ω : Type*} [Fintype Ω]

open Classical in
/-- The probability of the fibre of `f` through `ω`. -/
noncomputable def fibreProb {β : Type*} (P : Ω → ℝ) (f : Ω → β) (ω : Ω) : ℝ :=
  ∑ ω', if f ω' = f ω then P ω' else 0

/-- Entropy of the random variable `f` under the law `P`: `H(f) = -∑_ω P(ω) log P(f = f(ω))`. -/
noncomputable def rvH {β : Type*} (P : Ω → ℝ) (f : Ω → β) : ℝ :=
  -∑ ω, P ω * Real.log (fibreProb P f ω)

/-- `H(f | g) = H(f, g) - H(g)`. -/
noncomputable def rvCondH {β β' : Type*} (P : Ω → ℝ) (f : Ω → β) (g : Ω → β') : ℝ :=
  rvH P (fun ω => (f ω, g ω)) - rvH P g

/-- `I(f; g) = H(f) + H(g) - H(f, g)`. -/
noncomputable def rvI {β β' : Type*} (P : Ω → ℝ) (f : Ω → β) (g : Ω → β') : ℝ :=
  rvH P f + rvH P g - rvH P (fun ω => (f ω, g ω))

/-- `I(f; g | k) = H(f, k) + H(g, k) - H(f, g, k) - H(k)`. -/
noncomputable def rvCondI {β β' β'' : Type*} (P : Ω → ℝ) (f : Ω → β) (g : Ω → β') (k : Ω → β'') : ℝ :=
  rvH P (fun ω => (f ω, k ω)) + rvH P (fun ω => (g ω, k ω)) - rvH P (fun ω => (f ω, g ω, k ω)) - rvH P k

/-- Total correlation of a tuple given `k`: `TC((f_i)_i | k) = ∑_i H(f_i | k) - H((f_i)_i | k)`. -/
noncomputable def rvTC {ι : Type*} [Fintype ι] {β : ι → Type*} {β'' : Type*} (P : Ω → ℝ)
    (f : ∀ i, Ω → β i) (k : Ω → β'') : ℝ :=
  ∑ i, rvCondH P (f i) k - rvCondH P (fun ω i => f i ω) k

/-- The product law `p^n` on words `Fin n → E`. -/
noncomputable def wordLaw {E : Type*} (p : E → ℝ) (n : ℕ) : (Fin n → E) → ℝ := fun x => ∏ i, p (x i)

end RV

/-! ## Part 3: axis lists, centered boxes, interval lifts -/

/-- A list of axes in a group with nominal radii (Section 4, l.3291: "a base consists of polynomially many
axes equipped with prescribed nominal radii `r ∈ (0,1]`; any added axis is assigned nominal radius `1`"). -/
structure Axes (Γ : Type*) where
  /-- number of axes -/
  n : ℕ
  /-- the axes -/
  axis : Fin n → Γ
  /-- the nominal radii -/
  radius : Fin n → ℝ

section Boxes

variable {Γ : Type*} [AddCommGroup Γ]

open Classical in
/-- The integer box `{∑ k_i g_i : k_i ∈ ℤ, |k_i| ≤ b_i}` on axes `g_i` with coefficient bounds `b_i`. -/
noncomputable def intBox {n : ℕ} (axis : Fin n → Γ) (b : Fin n → ℕ) : Finset Γ :=
  (Fintype.piFinset fun i => Finset.Icc (-(b i : ℤ)) (b i)).image fun k => ∑ i, k i • axis i

open Classical in
/-- The lifted uniform law (Definition 2.18(c), l.1512): the law of `∑ k_i g_i` for independent uniform integers
`k_i ∈ [-b_i, b_i]`. -/
noncomputable def liftLaw {n : ℕ} (axis : Fin n → Γ) (b : Fin n → ℕ) : Γ → ℝ := fun a =>
  (((Fintype.piFinset fun i => Finset.Icc (-(b i : ℤ)) (b i)).filter fun k => ∑ i, k i • axis i = a).card : ℝ) /
    ∏ i, (2 * (b i : ℝ) + 1)

namespace Axes

/-- Adjoin `r` axes of nominal radius `1`. -/
def adjoin (𝒜 : Axes Γ) {r : ℕ} (ax : Fin r → Γ) : Axes Γ where
  n := 𝒜.n + r
  axis := Fin.append 𝒜.axis ax
  radius := Fin.append 𝒜.radius fun _ => 1

/-- The coefficient bound `⌈e^w / r_i⌉` at log width parameter `w` (l.3292). -/
noncomputable def bound (𝒜 : Axes Γ) (w : ℝ) (i : Fin 𝒜.n) : ℕ := ⌈Real.exp w / 𝒜.radius i⌉₊

/-- The centered box at parameter `w` (l.3292): integer combinations whose coefficient on an axis of nominal
radius `r` has absolute value at most `⌈e^w / r⌉`. -/
noncomputable def cbox (𝒜 : Axes Γ) (w : ℝ) : Finset Γ := intBox 𝒜.axis (𝒜.bound w)

/-- The (full, symmetric) interval lift at parameter `w` (l.3293): the law of the group sum of independent
uniform integers on `[-⌈e^w/r⌉, ⌈e^w/r⌉]`. -/
noncomputable def lift (𝒜 : Axes Γ) (w : ℝ) : Γ → ℝ := liftLaw 𝒜.axis (𝒜.bound w)

/-- "Polynomially many axes with nominal radii in `(0, 1]`", for one term: at most `L^C` axes. -/
def IsBase (𝒜 : Axes Γ) (L C : ℝ) : Prop := (𝒜.n : ℝ) ≤ L ^ C ∧ ∀ i, 0 < 𝒜.radius i ∧ 𝒜.radius i ≤ 1

end Axes

/-- `T` is a full symmetric interval lift on the base `𝒜` plus at most `B` additional axes (nominal radius `1`)
at log width parameter `w` (Lemma 3.17(i), l.3020). -/
def IsLiftAt (𝒜 : Axes Γ) (B : ℕ) (w : ℝ) (T : Γ → ℝ) : Prop :=
  ∃ r : ℕ, r ≤ B ∧ ∃ ax : Fin r → Γ, T = (𝒜.adjoin ax).lift w

/-- `T` is supported on a translate of a centered box on `𝒜` plus at most `B` additional axes at a parameter at
most `w` ("a translate of an admissible box", l.3021). -/
def IsBoxNoiseAt [Fintype Γ] (𝒜 : Axes Γ) (B : ℕ) (w : ℝ) (T : Γ → ℝ) : Prop :=
  IsLaw T ∧ ∃ r : ℕ, r ≤ B ∧ ∃ ax : Fin r → Γ, ∃ w' : ℝ, w' ≤ w ∧ SupportedOnTranslate T ((𝒜.adjoin ax).cbox w')

end Boxes

/-- The axes of an axis list on `Ĝ` (`Hosts.lean`) as an `Axes`. -/
def AxisList.toAxes {G : Type*} [AddCommGroup G] (𝒜 : AxisList G) : Axes (AddChar G ℂ) :=
  ⟨𝒜.n, 𝒜.axis, 𝒜.radius⟩

/-! ## Part 4: cell data and the envelope setting -/

/-- Minus and plus budgets `(B_-, w_-)`, `(B_+, w_+)` (Lemma 3.17, l.3010-3014). -/
structure Budget where
  /-- the minus rank budget `B_-` -/
  Bm : ℕ
  /-- the plus rank budget `B_+` -/
  Bp : ℕ
  /-- the minus log width parameter `w_-` -/
  wm : ℝ
  /-- the plus log width parameter `w_+` -/
  wp : ℝ

/-- One term of the setting of Lemma 3.17 / Lemma 4.14 / Proposition 5.3: a finite abelian group `Γ`, the
parameter `L`, the normalizing scale `s` (`h` in Section 3 and 5, `Q` in Lemma 4.14), an alphabet `E` with a map
`γ : E → Γ`, a base of axes, and the data `v_L`, `g_L` of the objective
`C_L(p) = c_1 H(p) + E_p[v_L(X) + g_L(log p(X))]` (`g_L = 0` in Lemma 3.17). -/
structure EnvInst where
  /-- the ambient group -/
  Γ : Type
  [instΓ : AddCommGroup Γ]
  [instF : Fintype Γ]
  /-- the parameter `L` -/
  L : ℝ
  /-- the normalizing scale -/
  s : ℝ
  /-- the alphabet -/
  E : Type
  [instE : Fintype E]
  /-- the group map -/
  γ : E → Γ
  /-- the base axes with nominal radii -/
  base : Axes Γ
  /-- `v_L` -/
  v : E → ℝ
  /-- `g_L` -/
  g : ℝ → ℝ

attribute [instance] EnvInst.instΓ EnvInst.instF EnvInst.instE

namespace EnvInst

variable (I : EnvInst)

/-- The objective `C_L(p) = c_1 H(p) + E_p[v_L(X) + g_L(log p(X))]`. -/
noncomputable def obj (c₁ : ℝ) (p : I.E → ℝ) : ℝ :=
  c₁ * entropy p + ∑ x, p x * (I.v x + I.g (Real.log (p x)))

/-- `sup_{p, T} (C_L(p) - b_n(p, T))/s` over laws `p` on `E` and full symmetric interval lifts `T` on the base
plus at most `B` additional axes at log width parameter `w` (eq. (sec3-env-limit), l.3018). -/
noncomputable def envSup (c₁ : ℝ) (B : ℕ) (w : ℝ) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ p : I.E → ℝ, IsLaw p ∧ ∃ T : I.Γ → ℝ, IsLiftAt I.base B w T ∧
    x = (I.obj c₁ p - bInfo I.γ p T n) / I.s}

end EnvInst

/-- The data that Theorem 3.18 produces over one term `(G, μ, L)`: host `H`, translate `y`, helper `f`, scale
`h`, the additional axes of `𝒜_0` (nominal radius `1`), the weighted cell alphabet `(E, w, γ)` and its
constituents `(D_j)`. Data only. -/
structure CellData (G : Type) [AddCommGroup G] [Fintype G] where
  /-- the host `H` -/
  H : AngularHost G
  /-- the translate `y` -/
  y : G
  /-- the unit square helper `f` -/
  f : G → ℂ
  /-- the scale `h = H_*` -/
  h : ℝ
  /-- the number `r_0` of additional axes of `𝒜_0` -/
  r0 : ℕ
  /-- the additional axes of `𝒜_0` -/
  extraAxis : Fin r0 → AddChar G ℂ
  /-- the alphabet `E` -/
  E : Type
  [instE : Fintype E]
  /-- the group map `γ : E → Ĝ` -/
  γ : E → AddChar G ℂ
  /-- the weights `w_j` -/
  wt : E → ℝ
  /-- the constituent sets `D_j` -/
  D : E → Finset (AddChar G ℂ)

attribute [instance] CellData.instE

/-- One term of a cell system: the ambient data `(G, μ, L)`, the choice of scalings of `Ω_{H'}` (Definition
2.18(d), as in `PhysInstance`), and the cell data. -/
structure CellInst where
  /-- the group `G` -/
  G : Type
  [instG : AddCommGroup G]
  [instF : Fintype G]
  /-- the parameter `L` -/
  L : ℝ
  /-- the density `μ` -/
  μ : G → ℝ
  /-- the chosen scaling of `Ω_{H'}` for every host `H'` -/
  scaling : AngularHost G → ℝ
  /-- the cell data -/
  cell : CellData G

attribute [instance] CellInst.instG CellInst.instF

namespace CellInst

variable (I : CellInst)

/-- `Q = log L`. -/
noncomputable def Q : ℝ := Real.log I.L
/-- `M = L^8`. -/
noncomputable def M : ℝ := I.L ^ (8 : ℝ)
/-- the scale `h`. -/
def h : ℝ := I.cell.h
/-- `κ = h/Q`. -/
noncomputable def κ : ℝ := I.cell.h / Real.log I.L

/-- The base axis list `𝒜_0`: the axes of `H` with radii `r_i(H)`, then `r_0` axes of nominal radius `1`. -/
def base : AxisList I.G where
  n := I.cell.H.d + I.cell.r0
  axis := Fin.append I.cell.H.axis I.cell.extraAxis
  radius := Fin.append I.cell.H.radius fun _ => 1

/-- `λ = λ_{H,y}` at exponents `(A, ω)`. -/
noncomputable def lam (A ω : ℝ) : I.G → ℝ := localized I.μ I.L A ω I.cell.H I.cell.y

/-- `Z = (λ f)^`. -/
noncomputable def Z (A ω : ℝ) : AddChar I.G ℂ → ℂ := ftC fun x => (I.lam A ω x : ℂ) * I.cell.f x

/-- The separated original weights `a_x = e^{-2Δ} |Z(x)|^2` (l.3118). -/
noncomputable def aWt (A ω : ℝ) (x : AddChar I.G ℂ) : ℝ :=
  Real.exp (-2 * priceGap I.μ I.scaling I.L A ω) * ‖I.Z A ω x‖ ^ 2

/-- `w(E) = ∑_j w_j`. -/
noncomputable def totalWeight : ℝ := ∑ j, I.cell.wt j

/-- The envelope setting of Theorem 3.18(iv): group `Ĝ`, scale `h`, base `𝒜_0`, objective
`C_L(p) = c_1 F_w(p) = c_1 H(p) + c_1 E_p log w` (`v_L = c_1 log w`, `g_L = 0`). -/
noncomputable def env (c₁ : ℝ) : EnvInst where
  Γ := AddChar I.G ℂ
  L := I.L
  s := I.cell.h
  E := I.cell.E
  γ := I.cell.γ
  base := I.base.toAxes
  v := fun j => c₁ * Real.log (I.cell.wt j)
  g := fun _ => 0

end CellInst

/-- `n = L^{t+o(1)}`: positive integers `n_k` with `log n_k / log L_k → t`. -/
def HasExp (L : ℕ → ℝ) (n : ℕ → ℕ) (t : ℝ) : Prop :=
  (∀ᶠ k in atTop, 1 ≤ n k) ∧ Tendsto (fun k => Real.log (n k : ℝ) / Real.log (L k)) atTop (𝓝 t)

end LeanProofs.E142.ReplicaPermutation
