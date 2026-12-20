import LeanProofs.OCP.GraphHunt2EulerDiameter.Layers
import LeanProofs.OCP.GraphHunt2EulerDiameter.Tails

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Value.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Exact value of a path with one layer replaced by a clique. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open Finset
noncomputable section

variable {l s : ℝ} {i d k : ℤ}

def internal (l : ℝ) (a : Profile) (k : ℤ) :=
  a k * (a k - 1) * weight l a k k

def link (l : ℝ) (a : Profile) (k : ℤ) :=
  a k * a (k+1) * weight l a k (k+1)

theorem split_term (l : ℝ) (a : Profile) (k m : ℤ) :
    term l a k m = (if m=k then internal l a k else 0) +
      (if m=k+1 then link l a k else 0) + (if k=m+1 then link l a m else 0) := by
  by_cases e : m=k
  · subst m
    simp [term,band,near,pt,internal]
  by_cases h : m=k+1
  · subst m
    simp [term,band,show near k (k+1) by unfold near; omega,pt,link,show k ≠ k+1+1 by omega]
  by_cases h' : k=m+1
  · subst k
    simp [term,band,show near (m+1) m by unfold near; omega,pt,link,show m ≠ m+1+1 by omega,weight]
    rw [flip l (deg a (m+1)) (deg a m)]
    ring
  · simp [term,band,e,h,h',show ¬near k m by unfold near; omega]

theorem split_score (l : ℝ) (d : ℤ) (a : Profile) :
    score l d a = (∑ k ∈ Icc 0 d, internal l a k) + 2 * ∑ k ∈ Ico 0 d, link l a k := by
  let D := Icc 0 d
  have lower : ∑ k ∈ D, ∑ m ∈ D, (if m=k+1 then link l a k else 0) =
      ∑ k ∈ Ico 0 d, link l a k := by
    have he : D.filter (fun k => k+1 ∈ D) = Ico 0 d := by
      ext i
      simp only [D,mem_filter,mem_Icc,mem_Ico]
      omega
    simp only [Finset.sum_ite_eq']
    rw [← Finset.sum_filter,he]
  have upper : ∑ k ∈ D, ∑ m ∈ D, (if k=m+1 then link l a m else 0) =
      ∑ k ∈ Ico 0 d, link l a k := by
    rw [Finset.sum_comm]
    exact lower
  have int : ∑ k ∈ D, ∑ m ∈ D, (if m=k then internal l a k else 0) =
      ∑ k ∈ D, internal l a k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [hk]
  unfold score
  simp only [split_term,Finset.sum_add_distrib]
  rw [int,lower,upper]
  ring

def blob (d i : ℤ) (s : ℝ) (k : ℤ) : ℝ :=
  if k ∈ Icc 0 d then (if k = i then s else 1) else 0

theorem blob_center (s : ℝ) (hi : 0 < i) (hd : i < d) :
    deg (blob d i s) i = s+1 := by
  unfold deg blob
  simp only [mem_Icc]
  split_ifs <;> first | omega | ring

theorem blob_internal (l s : ℝ) (hi : 0 < i) (hd : i < d) :
    ∑ k ∈ Icc 0 d, internal l (blob d i s) k = s*(s-1)*W l (s+1) (s+1) := by
  have hi' := mem_Icc.mpr (by omega : 0 ≤ i ∧ i ≤ d)
  rw [Finset.sum_eq_single_of_mem i hi']
  · unfold internal weight
    rw [blob_center s hi hd, show blob d i s i=s by simp [blob,hi']]
  · intro k hk ne
    simp [internal,blob,hk,ne]

private theorem cut_sum (f : ℤ → ℝ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ k ∈ Ico a c, f k = ∑ k ∈ Ico a b, f k + ∑ k ∈ Ico b c, f k := by
  have he : Ico a c = Ico a b ∪ Ico b c := by
    ext k
    simp only [mem_Ico,mem_union]
    omega
  rw [he, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun k h g => (mem_Ico.mp h).2.not_ge (mem_Ico.mp g).1

private theorem one_sum (f : ℤ → ℝ) {a b : ℤ} (h : b = a+1) :
    ∑ k ∈ Ico a b, f k = f a := by
  have he : Ico a b = {a} := by ext k; simp only [mem_Ico,mem_singleton]; omega
  rw [he,Finset.sum_singleton]

private theorem before (s : ℝ) (hd : i < d) (hk : 0 ≤ k) (hi : k < i) :
    deg (blob d i s) k = (if k=0 then 0 else 1) + (if k+1=i then s else 1) := by
  unfold deg blob
  simp only [mem_Icc]
  split_ifs <;> first | omega | ring

private theorem prior (s : ℝ) (hd : i < d) (hk : 0 ≤ k) (hi : k < i) :
    blob d i s k = 1 := by
  simp [blob,mem_Icc.mpr (by omega : 0 ≤ k ∧ k ≤ d), hi.ne]

private theorem finalLink (l s : ℝ) (hi : 0 < i) (hd : i < d) :
    link l (blob d i s) (i-1) =
      if i=1 then s * W l (s+1) s else s * W l (s+1) (s+1) := by
  unfold link weight
  rw [show i-1+1=i by omega, prior s hd (by omega) (by omega),
      before s hd (by omega) (by omega), blob_center s hi hd, one_mul,
      show blob d i s i=s by simp [blob,mem_Icc.mpr (by omega : 0 ≤ i ∧ i ≤ d)],
      show i-1+1=i by omega, if_pos rfl]
  by_cases h : i=1
  · rw [if_pos h, if_pos (by omega : i-1=0), zero_add, flip]
  · rw [if_neg h, if_neg (by omega : i-1 ≠ 0),add_comm (1:ℝ)]

private theorem otherLink (l s : ℝ) (hd : i < d) (hk : 0 ≤ k) (hi : k+1 < i) :
    link l (blob d i s) k =
      W l (if k=0 then 1 else 2) (if k+2=i then s+1 else 2) := by
  unfold link weight
  rw [prior s hd hk (by omega), prior s hd (by omega) hi, before s hd hk (by omega),
      before s hd (by omega) hi, if_neg hi.ne, if_neg (by omega : k+1≠0)]
  split_ifs <;> first | omega | (norm_num; try ring_nf)

theorem sum_left (l s : ℝ) (hi : 0 < i) (hd : i < d) :
    ∑ k ∈ Ico 0 i, link l (blob d i s) k = H l s (i-1) := by
  let f := link l (blob d i s)
  by_cases h1 : i=1
  · rw [one_sum _ (by omega : i=0+1)]
    have last := finalLink l s hi hd
    rw [if_pos h1,show i-1=0 by omega] at last
    simpa [H,h1] using last
  rw [cut_sum f (b:=i-1) (by omega) (by omega),one_sum _ (by omega : i=i-1+1)]
  have last := finalLink l s hi hd
  rw [if_neg h1] at last
  rw [show f (i-1) = _ from last]
  by_cases h2 : i=2
  · rw [one_sum _ (by omega : i-1=0+1)]
    have first := otherLink l s hd (k:=0) (by omega) (by omega)
    rw [if_pos rfl, if_pos (by omega : 0+2=i),flip] at first
    rw [show f 0 = _ from first]
    norm_num [H,h2]
    ring
  rw [cut_sum f (b:=i-2) (by omega) (by omega),one_sum _ (by omega : i-1=i-2+1),
      cut_sum f (b:=1) (by omega) (by omega),one_sum _ (by omega : (1:ℤ)=0+1)]
  have first := otherLink l s hd (k:=0) (by omega) (by omega)
  rw [if_pos rfl, if_neg (by omega : (0:ℤ)+2≠i),flip] at first
  have nearEnd := otherLink l s hd (k:=i-2) (by omega) (by omega)
  rw [if_neg (by omega : i-2≠0), if_pos (by omega : i-2+2=i),flip] at nearEnd
  have middle : ∑ k ∈ Ico 1 (i-2), f k = ((i:ℝ)-3)*W l 2 2 := by
    have e : ∑ k ∈ Ico 1 (i-2), f k = ∑ _k ∈ Ico 1 (i-2), W l 2 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hl,hu⟩ := mem_Ico.mp hk
      unfold f
      rw [otherLink l s hd (by omega) (by omega),
          if_neg (by omega : k≠0), if_neg (by omega : k+2≠i)]
    rw [e,Finset.sum_const,Int.card_Ico,nsmul_eq_mul]
    have e' : ((i-2-1).toNat:ℝ) = (i:ℝ)-3 := by
      have v := congrArg (fun x : ℤ => (x:ℝ)) (Int.toNat_of_nonneg (by omega : 0 ≤ i-2-1))
      push_cast at v
      linarith
    rw [e']
  rw [show f 0 = _ from first,middle,show f (i-2) = _ from nearEnd,
      H,if_neg (by omega : i-1≠0),if_neg (by omega : i-1≠1)]
  push_cast
  ring

theorem reflect (d i k : ℤ) (s : ℝ) : blob d i s k = blob d (d-i) s (d-k) := by
  unfold blob
  simp only [mem_Icc]
  split_ifs <;> first | omega | rfl

theorem reflectDegree (d i k : ℤ) (s : ℝ) :
    deg (blob d i s) k = deg (blob d (d-i) s) (d-k) := by
  unfold deg
  rw [reflect d i (k-1), reflect d i k, reflect d i (k+1),
    show d-(k-1)=d-k+1 by omega, show d-(k+1)=d-k-1 by omega]
  ring

theorem sum_right (l s : ℝ) (hi : 0 < i) (hd : i < d) :
    ∑ k ∈ Ico i d, link l (blob d i s) k = H l s (d-i-1) := by
  rw [← sum_left l s (i:=d-i) (d:=d) (by omega) (by omega)]
  refine Finset.sum_bij' (fun k _ => d-k-1) (fun k _ => d-k-1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_Ico] at *; omega
  · intro k hk; rw [mem_Ico] at *; omega
  · intro k _; omega
  · intro k _; omega
  · intro k _
    unfold link weight
    rw [reflect d i k,reflect d i (k+1), reflectDegree d i k,reflectDegree d i (k+1),
      show d-k-1+1=d-k by omega,show d-(k+1)=d-k-1 by omega,flip]
    ring

def value (l s : ℝ) (d i : ℤ) :=
  s*(s-1)/2*W l (s+1) (s+1) + sides l s d i

theorem blob_score (l s : ℝ) (hi : 0 < i) (hd : i < d) :
    score l d (blob d i s) = 2 * value l s d i := by
  rw [split_score,blob_internal l s hi hd,cut_sum _ hi.le hd.le,
    sum_left l s hi hd,sum_right l s hi hd]
  unfold value sides
  ring

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
