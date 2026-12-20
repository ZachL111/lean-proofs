import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Passage to the interval (node T1h of the lemma graph)

Section 6 of the paper, lines 967-970: "Take a nonempty progression-free `A_init ⊂ [N]` and embed it in the
odd cyclic group of order `M = 2N+1`. For `x, y, z ∈ [N]` we have `|x+z-2y| ≤ 2N-2 < M`. Hence a solution in
the group coming from this interval is an integer solution."

Proved here for `ZMod (2N+1)`: the group has odd order, the embedding of `{1,…,N}` is injective, and the
image of a progression-free subset of `{1,…,N}` is progression-free in the group (Mathlib's `ThreeAPFree`).
-/

namespace LeanProofs.E142.RepeatedSmoothing

theorem odd_card_zmod (N : ℕ) : Odd (Fintype.card (ZMod (2 * N + 1))) := by
  rw [ZMod.card]; exact ⟨N, rfl⟩

/-- The embedding `{1,…,N} → ℤ/(2N+1)` is injective. -/
theorem natCast_injOn_Icc (N : ℕ) :
    Set.InjOn (fun n : ℕ => (n : ZMod (2 * N + 1))) (Finset.Icc 1 N : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
  have h := (ZMod.natCast_eq_natCast_iff x y (2 * N + 1)).1 hxy
  exact Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)

/-- A solution of `x + z = 2y` in `ℤ/(2N+1)` coming from `{1,…,N}` is an integer solution. -/
theorem add_eq_add_of_zmod {N x y z : ℕ} (hx : x ≤ N) (hy : y ≤ N) (hz : z ≤ N)
    (h : (x : ZMod (2 * N + 1)) + z = y + y) : x + z = y + y := by
  have h' : ((x + z : ℕ) : ZMod (2 * N + 1)) = ((y + y : ℕ) : ZMod (2 * N + 1)) := by
    push_cast; exact h
  have h2 := (ZMod.natCast_eq_natCast_iff (x + z) (y + y) (2 * N + 1)).1 h'
  exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)

/-- The image in `ℤ/(2N+1)` of a progression-free subset of `{1,…,N}` is progression-free. -/
theorem threeAPFree_image_zmod {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (h3 : ThreeAPFree (A : Set ℕ)) :
    ThreeAPFree ((fun n : ℕ => (n : ZMod (2 * N + 1))) '' (A : Set ℕ)) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
  have hxN : x ≤ N := (Finset.mem_Icc.1 (hA hx)).2
  have hyN : y ≤ N := (Finset.mem_Icc.1 (hA hy)).2
  have hzN : z ≤ N := (Finset.mem_Icc.1 (hA hz)).2
  have := add_eq_add_of_zmod hxN hyN hzN h
  have hxy : x = y := h3 hx hy hz this
  simp [hxy]

/-- The image has the same number of elements. -/
theorem card_image_zmod {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    (A.image (fun n : ℕ => (n : ZMod (2 * N + 1)))).card = A.card :=
  Finset.card_image_of_injOn fun _ hx _ hy h => natCast_injOn_Icc N (hA hx) (hA hy) h

end LeanProofs.E142.RepeatedSmoothing
