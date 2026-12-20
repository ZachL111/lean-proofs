import LeanProofs.E142.SignedTower.Data
import LeanProofs.E142.SignedTower.PrefixData

/-!
# signed-tower: the integer checker of Lemma 5 (definitions only, core Lean)

The checker mirrors `verify.py` in exact integer arithmetic. Positions are scaled by `M = 600000`: a point
`v ∈ I` is represented by `N = (v + 3/8) n M`, and `phiHat P u M N = 2 n M² ∫_{-3/8}^{v} f` (the paper's
primitive formula, `k = min(n - 1, ⌊N/M⌋)`, `θ M = N - k M`). At a grid point `z_j = -3/8 + j/n` of row `i`
on the inactive side the positions of `A, B, D, E` (5) are affine in `j` on each of the four regions
`z ≤ 0`, `0 ≤ z ≤ 1/(4a_i)`, `1/(4a_i) ≤ z ≤ 1/(4(a_i + g/(2w)))`, beyond (table `coef`, region bounds
`bnd2`, `bnd3`); `testIn` is the inequality `(T f)_i(z) - 5L/n² ≥ λ f_i(z)` multiplied out
(`L = n · maxd0`). `chkAct` is the active test `(3/(4w)) ∫_{-w/3}^{2w/3} f₁ - 5L/n² ≥ λ u_{ij}`.
The meaning of these Booleans is proved in `CertSound.lean`; they are evaluated by the kernel in
`CertIn*.lean`, `CertAct.lean`, `CertData.lean`.
-/

namespace LeanProofs.E142.SignedTower

/-- `allR f j0 m = true` iff `f (j0 + k) = true` for all `k < m`. -/
def allR (f : Nat → Bool) (j0 : Nat) (m : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k acc => f (j0 + k) && acc) m

/-- The scale of positions. -/
def certM : Nat := 600000
/-- `max_j |u_{0,j+1} - u_{0j}|`, so that `L = n · maxd0 = 20688325504000`. -/
def maxd0 : Nat := 646510172

/-- `2 n M² ∫_{-3/8}^{v} f` at the scaled position `N = (v + 3/8) n M`, from the prefix sums `P`. -/
def phiHat (P u : Nat → Nat) (M N : Nat) : Nat :=
  let k := min 31999 (N / M)
  let th := N - k * M
  P k * M ^ 2 + th * (2 * M - th) * u k + th ^ 2 * u (k + 1)

/-- The inactive test at scaled positions `A, B, D, E` (scale `M`) against `λ f`, `f = fnum/fden`. -/
def testIn (M A B D E fnum fden : Nat) : Bool :=
  Nat.ble (10 ^ 8 * fden * (2 * phiHat pre0 wit0 M A + phiHat pre0 wit0 M D) +
      271 * M ^ 2 * (10 ^ 7 * maxd0 * fden + 64000 * 580517 * fnum))
    (10 ^ 8 * fden * (2 * phiHat pre0 wit0 M B + phiHat pre0 wit0 M E))

/-- Scaled positions of `A, B, D, E` at grid index `j`, row `i`, region `k`: `(a₀, a₁, b₀, b₁, d₀, d₁, e₀, e₁)`
with position `x₀ + x₁ j`. -/
def coef : Nat → Nat → Int × Int × Int × Int × Int × Int × Int × Int
  | 0, 1 => (4064000000, -100000, 7316000000, 713000, 13472000000, 200000, 13472000000, 200000)
  | 0, 2 => (4064000000, -100000, 17072000000, -100000, 32984000000, -1426000, 13472000000, 200000)
  | 0, 3 => (-12196000000, 713000, 812000000, 713000, 32984000000, -1426000, 45992000000, -1426000)
  | 1, 1 => (4064000000, -100000, 7579412000, 691049, 13472000000, 200000, 13472000000, 200000)
  | 1, 2 => (4064000000, -100000, 17072000000, -100000, 32457176000, -1382098, 13472000000, 200000)
  | 1, 3 => (-11932588000, 691049, 1075412000, 691049, 32457176000, -1382098, 45465176000, -1382098)
  | _, _ => (2864000000, 0, 15872000000, 0, 2864000000, 0, 15872000000, 0)

/-- Last grid index of region 2 (`z ≤ 1/(4a_i)`). -/
def bnd2 (i : Nat) : Nat := if i = 0 then 20000 else 20221
/-- Last grid index of region 3 (`z ≤ 1/(4(a_i + g/(2w)))`). -/
def bnd3 (i : Nat) : Nat := if i = 0 then 21122 else 21411
/-- The region of grid index `j` in row `i`. -/
def region (i j : Nat) : Nat :=
  if j ≤ 12000 then 1 else if j ≤ bnd2 i then 2 else if j ≤ bnd3 i then 3 else 4

/-- A scaled position inside `I`. -/
def inRange (x : Int) : Bool := decide (0 ≤ x) && decide (x ≤ 19200000000)

/-- Row `i` of the witness, indexed by `Nat`. -/
def witRow (i : Nat) (j : Nat) : Nat := if i = 0 then wit0 j else wit1 j

/-- The inactive test at grid index `j` with position coefficients `c` and witness value `uz`. -/
def chkInC (c : Int × Int × Int × Int × Int × Int × Int × Int) (uz : Nat) (j : Nat) : Bool :=
  match c with
  | (a0, a1, b0, b1, d0, d1, e0, e1) =>
    let A := a0 + a1 * j
    let B := b0 + b1 * j
    let D := d0 + d1 * j
    let E := e0 + e1 * j
    inRange A && inRange B && inRange D && inRange E &&
      testIn certM A.toNat B.toNat D.toNat E.toNat uz 1

/-- The inactive test at the grid point `z_j` of row `i`. -/
def chkIn (i : Nat) (j : Nat) : Bool := chkInC (coef i (region i j)) (witRow i j) j

/-- The active test at the grid point `z_j` of row `i`. -/
def chkAct (i : Nat) (j : Nat) : Bool :=
  Nat.ble (3 * 10 ^ 8 * phiHat pre1 wit1 certM 2864000000 +
      271 * certM ^ 2 * (10 ^ 7 * maxd0 + 64000 * 580517 * witRow i j))
    (3 * 10 ^ 8 * phiHat pre1 wit1 certM 15872000000)

/-- The inactive test at a breakpoint `c` of row `i` inside the cell `k`, with `(c + 3/8) n - k = thn/thd`, scaled
positions `A, B, D, E` (scale `M`), against `λ f_i(c)`, `f_i(c) = ((thd - thn) u_{ik} + thn u_{i,k+1})/thd`. -/
def chkBrk (i k thn thd M A B D E : Nat) : Bool :=
  Nat.ble thn thd && testIn M A B D E ((thd - thn) * witRow i k + thn * witRow i (k + 1)) thd

/-- The prefix sums of row 0 are correct at `k`. -/
def chkPre0 (k : Nat) : Bool := pre0 (k + 1) == pre0 k + wit0 k + wit0 (k + 1)
/-- The prefix sums of row 1 are correct at `k`. -/
def chkPre1 (k : Nat) : Bool := pre1 (k + 1) == pre1 k + wit1 k + wit1 (k + 1)
/-- `|u_{0,k+1} - u_{0k}| ≤ maxd0`. -/
def chkSlope (k : Nat) : Bool := Nat.ble (wit0 (k + 1)) (wit0 k + maxd0) && Nat.ble (wit0 k) (wit0 (k + 1) + maxd0)
/-- Both rows are positive at `k`. -/
def chkPos (k : Nat) : Bool := Nat.blt 0 (wit0 k) && Nat.blt 0 (wit1 k)

end LeanProofs.E142.SignedTower
