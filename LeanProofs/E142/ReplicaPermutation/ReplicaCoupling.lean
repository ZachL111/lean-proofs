import LeanProofs.Common.EntropyRV
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The replica-permutation coupling of `replica-permutation` Section 6.5 (l.7344-7481)

Definitions only. Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`.

The slot set is `J = Fin l` with alphabets `V i` (finite types); a word is `v : ∀ i, V i`. An `n × l` array is
`w : Fin n → ∀ i, V i` with `w a i = w_i^{(a)}` (row `a`, slot `i`); rows are indexed from `0`, so the paper's
row `1` is `0 : Fin n`. A tuple of column permutations is `s : Fin l → Equiv.Perm (Fin n)`.

* `shuffle s w` is the column-shuffled array: `(σ(w))_i^{(a)} = w_i^{(σ_i(a))}` (l.7371).
* `baseLaw q` is the law of `(W, σ)`: `W ∼ q^{⊗n}` with i.i.d. rows, `σ ∼ Unif(S_n^l)` independent (l.7364-7369).
* `coupling q` is the law of `(W, σ, W', σ')`, where conditional on `W̃ = σ(W)` the replica `(W', σ')` is drawn
  from `L(W, σ | W̃)`, conditionally independently of `(W, σ)` (l.7379-7383):
  `P(w, s, w', s') = P(w, s) P(w', s') / P(W̃ = s(w))` if `s(w) = s'(w')`, and `0` otherwise.
* `tau`: `τ_i = σ_i ∘ (σ'_i)^{-1}` (l.7384-7387); `jRow`: `j = τ(1)` (l.7438-7441); `partOf`: `Π = π(j)`, the set
  partition of `J` induced by coordinate equality, as a Mathlib `Finpartition` of `univ`; `Vp`: `V' = W'^{(1)}`.
* `hist w`: the column histograms `Z(w)`, `Z(w) i x = #{a : w_i^{(a)} = x}` (l.7366-7368); `Zc`: `Z = Z(W)`.
* `qZ z`: `q_z(v) = P(V' = v | Z = z)`; `RZ n z`: `R_z(v) = ∏_i c_{i,v_i}/n` (l.7458-7461, 7608-7610);
  `wPi`: `w_π = (n)_{|π|}/n^l` (l.7474-7477); `defect`: `d(π) = l - |π|` (l.7493).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

variable {l : ℕ} (V : Fin l → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Words `v = (v_i)_{i ∈ J}`. -/
abbrev Word := ∀ i, V i

/-- `n × l` arrays: `w a i = w_i^{(a)}`. -/
abbrev Arr (n : ℕ) := Fin n → Word V

/-- Tuples of column permutations `σ = (σ_1, ..., σ_l) ∈ S_n^l`. -/
abbrev Perms (l n : ℕ) := Fin l → Equiv.Perm (Fin n)

variable {V}

/-- The column shuffle `(σ(w))_i^{(a)} = w_i^{(σ_i(a))}`. -/
def shuffle {n : ℕ} (s : Perms l n) (w : Arr V n) : Arr V n := fun a i => w (s i a) i

/-- `q^{⊗n}(w) = ∏_a q(w^{(a)})`. -/
noncomputable def iidLaw {n : ℕ} (q : Word V → ℝ) (w : Arr V n) : ℝ := ∏ a, q (w a)

variable (n : ℕ)

/-- The law of `(W, σ)`: `q^{⊗n}(w) / (n!)^l`. -/
noncomputable def baseLaw (q : Word V → ℝ) : Arr V n × Perms l n → ℝ :=
  fun y => iidLaw q y.1 / ((n.factorial : ℝ) ^ l)

/-- `W̃ = σ(W)` as a function of `(W, σ)`. -/
def shufOf : Arr V n × Perms l n → Arr V n := fun y => shuffle y.2 y.1

/-- The law of `(W, σ, W', σ')` of the replica construction. -/
noncomputable def coupling (q : Word V → ℝ) : (Arr V n × Perms l n) × (Arr V n × Perms l n) → ℝ :=
  fun ω => if shufOf n ω.1 = shufOf n ω.2 then
    baseLaw n q ω.1 * baseLaw n q ω.2 / pr (baseLaw n q) (shufOf n) (shufOf n ω.1) else 0

/-- The outcome space of the coupling. -/
abbrev CΩ := (Arr V n × Perms l n) × (Arr V n × Perms l n)

variable {n}

/-- `W`. -/
def Wc (ω : CΩ (V := V) n) : Arr V n := ω.1.1
/-- `W'`. -/
def Wp (ω : CΩ (V := V) n) : Arr V n := ω.2.1
/-- `τ_i = σ_i ∘ (σ'_i)^{-1}`. -/
def tau (ω : CΩ (V := V) n) : Perms l n := fun i => ω.1.2 i * (ω.2.2 i)⁻¹

/-- `j = τ(1) = (τ_1(1), ..., τ_l(1))` (row `1` of the paper is `0 : Fin n`). -/
def jRow [NeZero n] (ω : CΩ (V := V) n) : Fin l → Fin n := fun i => tau ω i 0

/-- The set partition of `J` induced by coordinate equality of a tuple `j ∈ [n]^l`. -/
def partOfTuple (j : Fin l → Fin n) : Finpartition (univ : Finset (Fin l)) :=
  haveI : DecidableRel (Setoid.ker j).r := fun a b => inferInstanceAs (Decidable (j a = j b))
  Finpartition.ofSetoid (Setoid.ker j)

/-- `Π = π(τ(1))`. -/
def partOf [NeZero n] (ω : CΩ (V := V) n) : Finpartition (univ : Finset (Fin l)) := partOfTuple (jRow ω)

/-- `V' = W'^{(1)}`. -/
def Vp [NeZero n] (ω : CΩ (V := V) n) : Word V := Wp ω 0

/-- The restriction `v_D` of a word to a set of slots `D`. -/
def restrict (D : Finset (Fin l)) (v : Word V) : ∀ i : D, V i := fun i => v i

/-- The column histograms `Z(w) i x = #{a : w_i^{(a)} = x}`. -/
def hist (w : Arr V n) : ∀ i, V i → ℕ := fun i x => (univ.filter fun a => w a i = x).card

/-- `Z = Z(W)` on the coupling space. -/
def Zc (ω : CΩ (V := V) n) : ∀ i, V i → ℕ := hist (Wc ω)

variable (n)

/-- `q_z(v) = P(V' = v | Z = z)`. -/
noncomputable def qZ [NeZero n] (q : Word V → ℝ) (z : ∀ i, V i → ℕ) : Word V → ℝ :=
  pr (condP (coupling n q) Zc z) Vp

/-- `R_z(v) = ∏_i c_{i, v_i}/n`. -/
noncomputable def RZ (z : ∀ i, V i → ℕ) : Word V → ℝ := fun v => ∏ i, ((z i (v i) : ℝ) / n)

/-- The `D`-marginal `q_D` of the word law `q`. -/
noncomputable def margD (q : Word V → ℝ) (D : Finset (Fin l)) : (∀ i : D, V i) → ℝ :=
  fun u => ∑ v with restrict D v = u, q v

/-- `q_{D|π}`: the law of `V'_D` given `Π = π`. -/
noncomputable def qDpi [NeZero n] (q : Word V → ℝ) (π : Finpartition (univ : Finset (Fin l)))
    (D : Finset (Fin l)) : (∀ i : D, V i) → ℝ :=
  pr (condP (coupling n q) partOf π) (fun ω => restrict D (Vp ω))

variable {n}

/-- `|π|`, the number of blocks. -/
def nBlocks (π : Finpartition (univ : Finset (Fin l))) : ℕ := π.parts.card

/-- The defect `d(π) = l - |π|`. -/
def defect (π : Finpartition (univ : Finset (Fin l))) : ℝ := (l : ℝ) - π.parts.card

variable (n)

/-- `w_π = (n)_{|π|} / n^l`. -/
noncomputable def wPi (π : Finpartition (univ : Finset (Fin l))) : ℝ :=
  (n.descFactorial π.parts.card : ℝ) / (n : ℝ) ^ l

end LeanProofs.E142.ReplicaPermutation.Replica
