import LeanProofs.OCP.GraphHunt2EulerDiameter.Weight
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Layers.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Counts and degree changes for complete chains of layers. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open Finset
noncomputable section

abbrev Profile := ℤ → ℝ

def near (k m : ℤ) := k - 1 ≤ m ∧ m ≤ k+1

instance (k m : ℤ) : Decidable (near k m) := inferInstanceAs (Decidable (_ ∧ _))

theorem near_comm (k m : ℤ) : near k m ↔ near m k := by
  unfold near
  omega

def band (k m : ℤ) : ℝ := if near k m then 1 else 0
def pt (i k : ℤ) : ℝ := if k = i then 1 else 0
def delta (i j k : ℤ) := pt i k - pt j k
def shift (a : Profile) (i j k : ℤ) := a k + delta i j k
def deg (a : Profile) (k : ℤ) := a (k-1) + a k + a (k+1) - 1
def weight (l : ℝ) (a : Profile) (k m : ℤ) := W l (deg a k) (deg a m)
def term (l : ℝ) (a : Profile) (k m : ℤ) :=
  band k m * (a k * (a m - pt k m) * weight l a k m)

/-- Twice the index, since the terms use ordered vertex pairs. -/
def score (l : ℝ) (d : ℤ) (a : Profile) : ℝ :=
  ∑ k ∈ Icc 0 d, ∑ m ∈ Icc 0 d, term l a k m

structure Valid (d : ℤ) (a : Profile) : Prop where
  nonneg : ∀ k, 0 ≤ a k
  filled : ∀ k ∈ Icc 0 d, 1 ≤ a k

structure Pair (d : ℤ) (a : Profile) (i j : ℤ) : Prop where
  valid : Valid d a
  left : 0 < i
  lt : i < j
  right : j < d
  hi : 2 ≤ a i
  hj : 2 ≤ a j

variable {l : ℝ} {a : Profile} {d i j k m : ℤ}

theorem pt_nonneg (k m : ℤ) : 0 ≤ pt k m := by unfold pt; split <;> norm_num
theorem pt_le (k m : ℤ) : pt k m ≤ 1 := by unfold pt; split <;> norm_num
theorem band_nonneg (k m : ℤ) : 0 ≤ band k m := by unfold band; split <;> norm_num
theorem band_le (k m : ℤ) : band k m ≤ 1 := by unfold band; split <;> norm_num

theorem Valid.degree (h : Valid d a) (hk : k ∈ Icc 0 d) : 0 ≤ deg a k := by
  unfold deg
  linarith [h.filled k hk, h.nonneg (k-1), h.nonneg (k+1)]

theorem Valid.moved (h : Valid d a) (i : ℤ) (hj : 2 ≤ a j) :
    Valid d (shift a i j) := by
  constructor
  · intro k
    unfold shift delta pt
    by_cases he : k = j
    · subst k; simp; split <;> linarith
    · simp only [if_neg he, sub_zero]
      split <;> linarith [h.nonneg k]
  · intro k hk
    unfold shift delta pt
    by_cases he : k = j
    · subst k; simp; split <;> linarith
    · simp only [if_neg he, sub_zero]
      split <;> linarith [h.filled k hk]

theorem deg_shift (a : Profile) (i j k : ℤ) :
    deg (shift a i j) k = deg a k + (band k i - band k j) := by
  have r (t : ℤ) : pt t (k-1) + pt t k + pt t (k+1) = band k t := by
    unfold pt band near
    split_ifs <;> first | omega | (norm_num; omega)
  unfold deg shift delta
  linarith [r i,r j]

theorem swap_shift (a : Profile) (i j k : ℤ) :
    shift a j i k = a k - delta i j k := by
  unfold shift delta
  ring

theorem Pair.pos (h : Pair d a i j) : Valid d (shift a i j) :=
  h.valid.moved i h.hj

theorem Pair.neg (h : Pair d a i j) : Valid d (shift a j i) :=
  h.valid.moved j h.hi

theorem average (hl : Range l) (h : Pair d a i j) (hk : k ∈ Icc 0 d) (hm : m ∈ Icc 0 d) :
    2 * weight l a k m ≤ weight l (shift a i j) k m + weight l (shift a j i) k m := by
  exact midpoint hl (h.pos.degree hk) (h.pos.degree hm) (h.neg.degree hk)
    (h.neg.degree hm) (by rw [deg_shift,deg_shift]; ring) (by rw [deg_shift,deg_shift]; ring)

theorem rising (hl : Range l) (h : Pair d a i j) (hk : k ∈ Icc 0 d)
    (hm : m ∈ Icc 0 d) (hn : near k m) (ek : k=i ∨ m=i) :
    weight l (shift a j i) k m ≤ weight l (shift a i j) k m := by
  have hi : near k i ∧ near m i := by
    unfold near at *
    omega
  apply mono hl (h.neg.degree hk) (h.neg.degree hm)
  · rw [deg_shift,deg_shift,show band k i = 1 from if_pos hi.1]
    linarith [band_le k j]
  · rw [deg_shift,deg_shift,show band m i = 1 from if_pos hi.2]
    linarith [band_le m j]

theorem falling (hl : Range l) (h : Pair d a i j) (hk : k ∈ Icc 0 d)
    (hm : m ∈ Icc 0 d) (hn : near k m) (ek : k=j ∨ m=j) :
    weight l (shift a i j) k m ≤ weight l (shift a j i) k m := by
  have hj : near k j ∧ near m j := by
    unfold near at *
    omega
  apply mono hl (h.pos.degree hk) (h.pos.degree hm)
  · rw [deg_shift,deg_shift,show band k j = 1 from if_pos hj.1]
    linarith [band_le k i]
  · rw [deg_shift,deg_shift,show band m j = 1 from if_pos hj.2]
    linarith [band_le m i]

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
