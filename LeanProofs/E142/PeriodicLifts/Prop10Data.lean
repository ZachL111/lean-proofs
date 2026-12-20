import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Int.Basic

/-!
# periodic-lifts, Proposition 10: the finite check of `verify.py` at length fifteen (kernel computation)

`verify.py` (`rank_test`) forms, for every four-element subset `S` of `{0, …, 14}`, the six integers
`c_i = ∑_{0 ≤ j ≤ 9, i + j ∈ S} (-1)^{9-j} C(9,j)` (`0 ≤ i ≤ 5`), the ninth differences of the indicator of `S`,
and checks that the 1365 normalised vectors are distinct ("never proportional").

Here the same check is done by the Lean kernel (`decide +kernel`, no compiled code):

* `tuples4` lists the 1365 sets as increasing lists `[a, b, c, d]`, `centL t` is the vector `(c_0, …, c_5)`;
* `tuples4_ok`: every vector has a nonzero entry and its first nonzero entry `f` divides `Lc` (the least common
  multiple of the first nonzero entries, computed outside Lean; only the divisibility is used, and it is checked);
* `keyL l = (c_i · (Lc / f))_i` is the projective normalisation `c / f` scaled to integers, `enc` packs it into
  one natural number, and `encs_sorted` checks that the 1365 numbers, sorted by a merge sort with fuel, are
  strictly increasing, hence distinct (`nodup_encs`).

Measured 2026-12-19 (machine shared with four other Lean processes, load average 14): 47.5 s wall, 15 s user CPU,
2.2 GB peak resident memory for the whole file (the import alone: 0.98 GB). An earlier version written with
typeclass-heavy list functions (`List.range`, `∈` decided through instances, `Int` literals) needed 4.5-6.3 GB.
-/

namespace LeanProofs.E142.PeriodicLifts.P10Data

/-- Membership in a list of naturals, as a structurally recursive Boolean test. -/
def memB : List ℕ → ℕ → Bool
  | [], _ => false
  | y :: ys, x => Nat.beq x y || memB ys x

/-- `(-1)^{9-j} C(9,j)` for `j ≤ 9`, written with the constructors of `ℤ`. -/
def coefAt : ℕ → ℤ
  | 0 => Int.negSucc 0 | 1 => Int.ofNat 9 | 2 => Int.negSucc 35 | 3 => Int.ofNat 84 | 4 => Int.negSucc 125
  | 5 => Int.ofNat 126 | 6 => Int.negSucc 83 | 7 => Int.ofNat 36 | 8 => Int.negSucc 8 | 9 => Int.ofNat 1
  | _ => Int.ofNat 0

/-- `∑_{j < n, i + j ∈ t} (-1)^{9-j} C(9,j)`. -/
def centAux (t : List ℕ) (i : ℕ) : ℕ → ℤ
  | 0 => Int.ofNat 0
  | j + 1 => Int.add (cond (memB t (i + j)) (coefAt j) (Int.ofNat 0)) (centAux t i j)

/-- The vector `(c_0, …, c_5)` of `verify.py`. -/
def centL (t : List ℕ) : List ℤ :=
  [centAux t 0 10, centAux t 1 10, centAux t 2 10, centAux t 3 10, centAux t 4 10, centAux t 5 10]

/-- The first nonzero entry of a list (`0` if there is none). -/
def firstNZL : List ℤ → ℤ
  | [] => 0
  | e :: es => if e = 0 then firstNZL es else e

/-- A common multiple of all first nonzero entries (computed outside Lean; `tuples4_ok` checks it). -/
def Lc : ℤ := 174789042730473502675141793701277833654764907536000

def scaleL (q : ℤ) : List ℤ → List ℤ
  | [] => []
  | e :: es => e * q :: scaleL q es

/-- The normalised vector `(c_i · (Lc / f))_i`, `f` the first nonzero entry. -/
def keyL (l : List ℤ) : List ℤ := scaleL (Lc / firstNZL l) l

/-- Any packing of a key into one natural number (only its values on the data matter, and they are checked to be
distinct). -/
def enc : List ℤ → ℕ
  | [] => 0
  | e :: es => (e + 1000000000000000000000000000000000000000000000000000000).toNat +
      2000000000000000000000000000000000000000000000000000000 * enc es

def rangeL (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => a :: rangeL (a + 1) n

/-- The 1365 increasing lists `[a, b, c, d]` with `d < 15`. -/
def tuples4 : List (List ℕ) :=
  (rangeL 0 15).flatMap fun a => (rangeL (a + 1) (14 - a)).flatMap fun b =>
    (rangeL (b + 1) (14 - b)).flatMap fun c => (rangeL (c + 1) (14 - c)).map fun d => [a, b, c, d]

def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
      if Nat.ble x y then x :: mergeF n xs (y :: ys) else y :: mergeF n (x :: xs) ys

def msortF : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | n + 1, xs => if Nat.ble xs.length 1 then xs else
      mergeF xs.length (msortF n (xs.take (xs.length / 2))) (msortF n (xs.drop (xs.length / 2)))

def chainLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: l => Nat.blt x y && chainLt (y :: l)

def ok4 (t : List ℕ) : Bool := firstNZL (centL t) != 0 && Lc % firstNZL (centL t) == 0

def encs : List ℕ := tuples4.map fun t => enc (keyL (centL t))

/-! ### The kernel checks -/

set_option maxRecDepth 100000 in
theorem tuples4_ok : tuples4.all ok4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem encs_sorted : chainLt (msortF 12 encs) = true := by decide +kernel

/-! ### From sortedness to distinctness -/

theorem mergeF_perm : ∀ (n : ℕ) (xs ys : List ℕ), (mergeF n xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [mergeF]
  | _ + 1, [], ys => by simp [mergeF]
  | _ + 1, x :: xs, [] => by simp [mergeF]
  | n + 1, x :: xs, y :: ys => by
    unfold mergeF
    split
    · exact (mergeF_perm n xs (y :: ys)).cons x
    · refine ((mergeF_perm n (x :: xs) ys).cons y).trans ?_
      exact List.perm_middle.symm

theorem msortF_perm : ∀ (n : ℕ) (xs : List ℕ), (msortF n xs).Perm xs
  | 0, xs => by simp [msortF]
  | n + 1, xs => by
    unfold msortF
    split
    · exact List.Perm.refl _
    · refine (mergeF_perm _ _ _).trans ?_
      refine ((msortF_perm n _).append (msortF_perm n _)).trans ?_
      rw [List.take_append_drop]

theorem chainLt_pairwise : ∀ l : List ℕ, chainLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: l, h => by
    simp only [chainLt, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := chainLt_pairwise (y :: l) h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hz)

theorem nodup_encs : encs.Nodup := by
  have h := chainLt_pairwise _ encs_sorted
  exact (msortF_perm 12 encs).nodup_iff.1 (h.imp fun h => ne_of_lt h)

end LeanProofs.E142.PeriodicLifts.P10Data
