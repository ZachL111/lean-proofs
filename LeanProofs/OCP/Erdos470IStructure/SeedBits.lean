import LeanProofs.Common.OddWeird.Bits
import Mathlib.Data.Nat.Bitwise

/-!
# Kernel computations for Lemma 3 of `erdos470-i/structure`: residues and sorting

* `resBits r l`: the residues modulo `r` of the subset sums of the weights `l`, as an `r`-bit mask (a weight
  `x` rotates the mask by `x mod r` and the rotation is joined to it). `resBits_spec`: bit `i < r` is set iff
  some subset sum is `≡ i (mod r)`. This is the residue test of the proof of Lemma 3 ("`𝒟(ht)` meets every
  residue modulo `r`"); the paper's `check.py` folds a long bit vector instead.
* `sortK`, `chainK`: insertion sort into increasing order and the test that each coin is at most six above
  the running total (`gapAll_of_chainK`), the gap check of the proof of Lemma 3.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

/-- Rotate the low `r` bits of `v` by `c` places towards the high end (for `c < r`, `v < 2^r`). -/
def rotBits (r c v : ℕ) : ℕ := ((v <<< c) ||| (v >>> (r - c))) &&& (2 ^ r - 1)

/-- Residues modulo `r` of the subset sums of `l`, as a mask of `r` bits. -/
def resBits (r : ℕ) : List ℕ → ℕ
  | [] => 1
  | x :: l => resBits r l ||| rotBits r (x % r) (resBits r l)

theorem rotBits_lt (r c v : ℕ) : rotBits r c v < 2 ^ r :=
  Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos r) Nat.one_pos)

theorem testBit_rotBits {r c v i : ℕ} (hv : v < 2 ^ r) (hc : c < r) (hi : i < r) :
    (rotBits r c v).testBit i = v.testBit ((i + r - c) % r) := by
  unfold rotBits
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  simp only [hi, decide_true, Bool.and_true]
  rcases le_or_gt c i with h | h
  · have h1 : (i + r - c) % r = i - c := by
      rw [show i + r - c = (i - c) + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : v.testBit (r - c + i) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]
    simp [h]
  · have h1 : (i + r - c) % r = r - c + i := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1]
    simp [show ¬ (c ≤ i) by omega]

theorem resBits_lt {r : ℕ} (hr : 1 ≤ r) : ∀ l : List ℕ, resBits r l < 2 ^ r
  | [] => by
    show 1 < 2 ^ r
    exact Nat.one_lt_two_pow (by omega)
  | x :: l => Nat.or_lt_two_pow (resBits_lt hr l) (rotBits_lt _ _ _)

/-- `(e + x) ≡ i (mod r)` iff `e ≡ i + r - (x mod r) (mod r)`, for `i < r`. -/
theorem mod_add_eq_iff {r e x i : ℕ} (hi : i < r) : (e + x) % r = i ↔ e % r = (i + r - x % r) % r := by
  have hr : 0 < r := by omega
  rw [Nat.add_mod]
  have he := Nat.mod_lt e hr
  have hx := Nat.mod_lt x hr
  generalize e % r = e' at he ⊢
  generalize x % r = x' at hx ⊢
  rcases lt_or_ge (e' + x') r with h | h
  · rw [Nat.mod_eq_of_lt h]
    rcases lt_or_ge (i + r - x') r with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]; omega
    · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rcases lt_or_ge (i + r - x') r with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]; omega
    · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]; omega

theorem resBits_spec {r : ℕ} (hr : 1 ≤ r) :
    ∀ l : List ℕ, l.Nodup → ∀ i, i < r → ((resBits r l).testBit i = true ↔ ∃ d ∈ sums l.toFinset, d % r = i)
  | [], _, i, hi => by
    show (1 : ℕ).testBit i = true ↔ _
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    simp only [sums, List.toFinset_nil, powerset_empty, image_singleton, sum_empty, mem_singleton,
      exists_eq_left, Nat.zero_mod, decide_eq_true_eq]
  | x :: l, hl, i, hi => by
    have hx : x ∉ l.toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.1 hl).1
    have hl' := (List.nodup_cons.1 hl).2
    have hr0 : 0 < r := by omega
    rw [resBits, Nat.testBit_or, testBit_rotBits (resBits_lt hr l) (Nat.mod_lt x hr0) hi, Bool.or_eq_true,
      resBits_spec hr l hl' i hi, resBits_spec hr l hl' _ (Nat.mod_lt _ hr0)]
    simp only [List.toFinset_cons, mem_sums_insert hx]
    constructor
    · rintro (⟨d, hd, rfl⟩ | ⟨e, he, hem⟩)
      · exact ⟨d, Or.inl hd, rfl⟩
      · refine ⟨e + x, Or.inr ⟨by omega, by simpa using he⟩, ?_⟩
        exact (mod_add_eq_iff hi).2 hem
    · rintro ⟨d, (hd | ⟨hxd, hd⟩), hdi⟩
      · exact Or.inl ⟨d, hd, hdi⟩
      · refine Or.inr ⟨d - x, hd, ?_⟩
        rw [← mod_add_eq_iff hi, Nat.sub_add_cancel hxd, hdi]

/-- A full residue mask: every residue class modulo `r` contains a subset sum of `l`. -/
theorem resBits_full {r : ℕ} (hr : 1 ≤ r) {l : List ℕ} (hl : l.Nodup) (h : resBits r l = 2 ^ r - 1) :
    ∀ y, ∃ d ∈ sums l.toFinset, d % r = y % r := by
  intro y
  have hi : y % r < r := Nat.mod_lt _ (by omega)
  apply (resBits_spec hr l hl _ hi).1
  rw [h, Nat.testBit_two_pow_sub_one]
  simpa using hi

/-! ### Kernel forms

Definitions by the recursor `List.rec` (not by structural recursion through `brecOn`) reduce an order of
magnitude faster in the kernel; each is related to its specification by the lemmas below. -/

/-- `resBits`, written with the recursor. -/
noncomputable def resK (r : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun x _ v => Nat.lor v (rotBits r (x % r) v)) l

theorem resK_eq (r : ℕ) : ∀ l : List ℕ, resK r l = resBits r l
  | [] => rfl
  | x :: l => by
    show Nat.lor (resK r l) (rotBits r (x % r) (resK r l)) = resBits r l ||| rotBits r (x % r) (resBits r l)
    rw [resK_eq r l]; rfl

/-- Multiply every entry by `c`. -/
noncomputable def mulK (c : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => c * x :: ih) l

theorem mulK_eq (c : ℕ) : ∀ l : List ℕ, mulK c l = l.map (c * ·)
  | [] => rfl
  | x :: l => by
    show c * x :: mulK c l = c * x :: l.map (c * ·)
    rw [mulK_eq c l]

/-- Insert into a list sorted in increasing order. -/
noncomputable def insK (x : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [x] (fun y t ih => cond (Nat.ble x y) (x :: y :: t) (y :: ih)) l

/-- Insertion sort into increasing order. -/
noncomputable def sortK (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => insK x ih) l

theorem insK_perm (x : ℕ) : ∀ l : List ℕ, (insK x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: l => by
    show (cond (Nat.ble x y) (x :: y :: l) (y :: insK x l)).Perm (x :: y :: l)
    cases Nat.ble x y
    · exact ((insK_perm x l).cons y).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _

theorem sortK_perm : ∀ l : List ℕ, (sortK l).Perm l
  | [] => List.Perm.refl _
  | x :: l => (insK_perm x (sortK l)).trans ((sortK_perm l).cons x)

/-- The coins in increasing order: strictly increasing, each at most six above the running total. -/
noncomputable def chainK (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun x _ ih prev tot => Nat.blt prev x && Nat.ble x (tot + 6) && ih x (tot + x)) l

theorem chainK_cons (x : ℕ) (l : List ℕ) (prev tot : ℕ) :
    chainK (x :: l) prev tot = (Nat.blt prev x && Nat.ble x (tot + 6) && chainK l x (tot + x)) := rfl

theorem chainK_gt : ∀ (l : List ℕ) (prev tot : ℕ), chainK l prev tot = true → ∀ y ∈ l, prev < y
  | [], _, _, _, y, hy => absurd hy (List.not_mem_nil)
  | x :: l, prev, tot, h, y, hy => by
    rw [chainK_cons, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1.1
    · exact lt_trans h.1.1 (chainK_gt l x (tot + x) h.2 y hy)

theorem chainK_spec : ∀ (l : List ℕ) (prev tot : ℕ) (W : Finset ℕ), chainK l prev tot = true →
    (∀ y ∈ l, y ∉ W) → tot = ∑ i ∈ W, i → GapAll (sums W) tot 6 →
    l.Nodup ∧ GapAll (sums (W ∪ l.toFinset)) (tot + l.sum) 6
  | [], _, tot, W, _, _, _, hg => by simpa using hg
  | x :: l, prev, tot, W, h, hW, htot, hg => by
    have hgt := chainK_gt (x :: l) prev tot h
    rw [chainK_cons, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    have hxl : ∀ y ∈ l, x < y := chainK_gt l x (tot + x) h.2
    have hxW : x ∉ W := hW x (List.mem_cons_self)
    have hW' : ∀ y ∈ l, y ∉ insert x W := by
      intro y hy hyW
      rcases mem_insert.1 hyW with rfl | hyW
      · exact lt_irrefl _ (hxl _ hy)
      · exact hW y (List.mem_cons_of_mem _ hy) hyW
    have htot' : tot + x = ∑ i ∈ insert x W, i := by rw [sum_insert hxW, htot, add_comm]
    have hg' : GapAll (sums (insert x W)) (tot + x) 6 := by
      have := gapAll_insert hxW (htot ▸ hg)
      rw [← htot, sum_insert hxW, ← htot] at this
      rw [add_comm]
      exact this.mono (subset_refl _) (max_le le_rfl (by omega))
    obtain ⟨hnd, hgap⟩ := chainK_spec l x (tot + x) (insert x W) h.2 hW' htot' hg'
    refine ⟨List.nodup_cons.2 ⟨fun hx => lt_irrefl _ (hxl x hx), hnd⟩, ?_⟩
    rw [List.toFinset_cons, List.sum_cons, ← add_assoc, union_insert, ← insert_union]
    exact hgap

/-- The gap bound of the subset sums of `l`, from the kernel test on the sorted list. -/
theorem gapAll_of_chainK {l : List ℕ} (h : chainK (sortK l) 0 0 = true) :
    l.Nodup ∧ GapAll (sums l.toFinset) l.sum 6 := by
  have hp := sortK_perm l
  obtain ⟨hnd, hg⟩ := chainK_spec (sortK l) 0 0 ∅ h (by simp) (by simp)
    (fun y hy => absurd hy (by simp))
  rw [empty_union, zero_add, List.toFinset_eq_of_perm _ _ hp, hp.sum_eq] at hg
  exact ⟨hp.nodup_iff.1 hnd, hg⟩

end LeanProofs.OCP.Erdos470IStructure
