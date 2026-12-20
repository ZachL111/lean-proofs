import LeanProofs.OCP.GraphHunt2EulerDiameter.Layers

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Transfer.lean at commit ba5d7c6
(namespace and imports changed only). -/


namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open Finset
noncomputable section

variable {l : ℝ} {a : Profile} {d i j k m : ℤ}

def adjust (l : ℝ) (a : Profile) (i j k m : ℤ) : ℝ :=
  delta i j k * (delta i j m * (2 * band k m * weight l a k m))

private theorem δsign {k i j : ℤ} {x y : ℝ} (hi : k=i → x ≤ y) (hj : k=j → y ≤ x) :
    0 ≤ delta i j k * (y-x) := by
  have h1 : 0 ≤ pt i k * (y-x) := by
    by_cases e : k=i
    · exact mul_nonneg (pt_nonneg i k) (sub_nonneg.mpr (hi e))
    · simp [pt,e]
  have h2 : 0 ≤ pt j k * (x-y) := by
    by_cases e : k=j
    · exact mul_nonneg (pt_nonneg j k) (sub_nonneg.mpr (hj e))
    · simp [pt,e]
  unfold delta
  linarith

private theorem product (x y a b p q z : ℝ)
    (hp : 0 ≤ (x+a)*(y+b)) (hq : 0 ≤ (x-a)*(y-b)) (hav : 2*z ≤ p+q)
    (hs : 0 ≤ x*b*(p-q)+y*a*(p-q)) :
    2*(x*y*z) + a*(b*(2*z)) ≤ (x+a)*(y+b)*p + (x-a)*(y-b)*q := by
  have hc := mul_nonneg (add_nonneg hp hq) (sub_nonneg.mpr hav)
  linarith only [hc,hs]

theorem compare (hl : Range l) (h : Pair d a i j) (hk : k ∈ Icc 0 d) (hm : m ∈ Icc 0 d) :
    2 * term l a k m + adjust l a i j k m ≤
      term l (shift a i j) k m + term l (shift a j i) k m := by
  by_cases hn : near k m
  · have sign1 := δsign (k:=k) (i:=i) (j:=j)
       (fun e => rising hl h hk hm hn (.inl e)) (fun e => falling hl h hk hm hn (.inl e))
    have sign2 := δsign (k:=m) (i:=i) (j:=j)
       (fun e => rising hl h hk hm hn (.inr e)) (fun e => falling hl h hk hm hn (.inr e))
    have hav := average hl h hk hm
    have hp := mul_nonneg (h.pos.nonneg k) (sub_nonneg.mpr ((pt_le k m).trans (h.pos.filled m hm)))
    have hq := mul_nonneg (h.neg.nonneg k) (sub_nonneg.mpr ((pt_le k m).trans (h.neg.filled m hm)))
    have hh := add_nonneg (mul_nonneg (h.valid.nonneg k) sign2)
      (mul_nonneg (sub_nonneg.mpr ((pt_le k m).trans (h.valid.filled m hm))) sign1)
    have eq1 : shift a i j m - pt k m = (a m - pt k m) + delta i j m := by
      unfold shift; ring
    have eq2 : shift a j i m - pt k m = (a m - pt k m) - delta i j m := by
      rw [swap_shift]; ring
    rw [eq1,show shift a i j k = a k + delta i j k by rfl] at hp
    rw [eq2,swap_shift a i j k] at hq
    unfold term adjust
    rw [show band k m = 1 from if_pos hn,eq1,eq2]
    simp only [one_mul,mul_one]
    rw [show shift a i j k = a k + delta i j k by rfl, swap_shift a i j k]
    apply product (a k) (a m - pt k m) (delta i j k) (delta i j m) _ _ _ hp hq hav
    linarith only [hh]
  · simp [term,adjust,band,hn]

private theorem strict_product (x y p q z : ℝ)
    (hp : 0 < x) (hy : 0 ≤ y) (hav : 2*z ≤ p+q) (hs : q < p) :
    2*(x*y*z) < x*(y+1)*p + x*(y-1)*q := by
  have hc := mul_nonneg (mul_nonneg hp.le hy) (sub_nonneg.mpr hav)
  have hh := mul_pos hp (sub_pos.mpr hs)
  linarith only [hc,hh]

theorem compare_strict (hl : Range l) (h : Pair d a i j) :
    2 * term l a (i-1) i + adjust l a i j (i-1) i <
      term l (shift a i j) (i-1) i + term l (shift a j i) (i-1) i := by
  have hi := h.left
  have hj := h.lt
  have hd := h.right
  have hk : i-1 ∈ Icc 0 d := mem_Icc.mpr (by omega)
  have hm : i ∈ Icc 0 d := mem_Icc.mpr (by omega)
  have h1 : band (i-1) i = 1 := if_pos (by unfold near; omega)
  have h2 : band (i-1) j = 0 := if_neg (by unfold near; omega)
  have h3 : band i i = 1 := if_pos (by unfold near; omega)
  have hw : weight l (shift a j i) (i-1) i < weight l (shift a i j) (i-1) i := by
    apply inc hl (h.neg.degree hk) (h.neg.degree hm)
    · rw [deg_shift,deg_shift,h1,h2]
      linarith
    · rw [deg_shift,deg_shift,h3]
      linarith [band_le i j]
  have e1 : delta i j (i-1) = 0 := by
    simp [delta,pt, show i-1 ≠ i by omega, show i-1 ≠ j by omega]
  have e2 : delta i j i = 1 := by simp [delta,pt,h.lt.ne]
  have e3 : pt (i-1) i = 0 := if_neg (by omega)
  have e4 (k : ℤ) : shift a i j k = a k + delta i j k := rfl
  simp only [term,adjust,h1,e3,e4,swap_shift a i j,e1,e2,one_mul,zero_mul,
    add_zero,sub_zero]
  exact strict_product _ _ _ _ _ (by linarith [h.valid.filled _ hk]) (h.valid.nonneg i)
    (average hl h hk hm) hw

private theorem sum_delta (hi : i ∈ Icc 0 d) (hj : j ∈ Icc 0 d) (f : ℤ → ℝ) :
    ∑ k ∈ Icc 0 d, delta i j k * f k = f i - f j := by
  simp [delta,pt,sub_mul,Finset.sum_sub_distrib,ite_mul,hi,hj]

theorem correction (l : ℝ) (h : Pair d a i j) (he : near i j → deg a i = deg a j) :
    0 ≤ ∑ k ∈ Icc 0 d, ∑ m ∈ Icc 0 d, adjust l a i j k m := by
  have h1 := h.left
  have h2 := h.lt
  have h3 := h.right
  have hi : i ∈ Icc 0 d := mem_Icc.mpr (by omega)
  have hj : j ∈ Icc 0 d := mem_Icc.mpr (by omega)
  unfold adjust
  simp only [← Finset.mul_sum, sum_delta hi hj]
  have hi' : near i i := by unfold near; omega
  have hj' : near j j := by unfold near; omega
  by_cases hn : near i j
  · simp only [band, if_pos hi',if_pos hj',if_pos hn,if_pos ((near_comm _ _).mp hn),weight,he hn]
    linarith
  · have hn' : ¬near j i := mt ((near_comm i j).mpr) hn
    simp only [band,if_pos hi',if_pos hj',if_neg hn,if_neg hn',weight]
    linarith [nn l (deg a i) (deg a i),nn l (deg a j) (deg a j)]

theorem improve (hl : Range l) (h : Pair d a i j) (he : near i j → deg a i = deg a j) :
    2 * score l d a < score l d (shift a i j) + score l d (shift a j i) := by
  have h1 := h.left
  have h2 := h.lt
  have h3 := h.right
  have strict :
      ∑ k ∈ Icc 0 d, ∑ m ∈ Icc 0 d, (2 * term l a k m + adjust l a i j k m) <
      ∑ k ∈ Icc 0 d, ∑ m ∈ Icc 0 d, (term l (shift a i j) k m + term l (shift a j i) k m) := by
    apply Finset.sum_lt_sum
    · exact fun _ hk => Finset.sum_le_sum fun _ hm => compare hl h hk hm
    · have hk : i-1 ∈ Icc 0 d := mem_Icc.mpr (by omega)
      refine ⟨i-1,hk,Finset.sum_lt_sum (fun _ hm => compare hl h hk hm) ?_⟩
      exact ⟨i,mem_Icc.mpr (by omega),compare_strict hl h⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at strict
  unfold score
  linarith only [strict,correction l h he]

/-- Every permitted one-vertex transfer gives a weakly smaller score. -/
def Stable (l : ℝ) (d : ℤ) (a : Profile) : Prop :=
  ∀ i j, 0 < i → i < d → 0 < j → j < d → i ≠ j → 2 ≤ a j →
    score l d (shift a i j) ≤ score l d a

structure Admissible (d : ℤ) (a : Profile) : Prop extends Valid d a where
  first : a 0 = 1
  last : a d = 1
  gap : ∀ k ∈ Icc 0 d, a k = 1 ∨ 2 ≤ a k

theorem Stable.close (hl : Range l) (hs : Stable l d a) (h : Pair d a i j) :
    near i j ∧ deg a i ≠ deg a j := by
  have h1 := h.left
  have h2 := h.lt
  have h3 := h.right
  have s₁ := hs i j h1 (by omega) (by omega) h3 h2.ne h.hj
  have s₂ := hs j i (by omega) h3 h1 (by omega) h2.ne' h.hi
  by_contra fail
  have e : near i j → deg a i = deg a j := by
    intro hn; by_contra ne; exact fail ⟨hn,ne⟩
  linarith [improve hl h e]

theorem single (hl : Range l) (hs : Stable l d a) (ha : Admissible d a)
    (h : Pair d a i j) : False := by
  obtain ⟨nearby,ne⟩ := hs.close hl h
  have h1 := h.left
  have h2 := h.lt
  have h3 := h.right
  unfold near at nearby
  have outL : a (i-1) = 1 := by
    rcases ha.gap (i-1) (mem_Icc.mpr (by omega)) with e|big
    · exact e
    have pos : 0 < i-1 := by
      by_contra bad
      rw [show i-1=0 by omega,ha.first] at big
      norm_num at big
    have h' : Pair d a (i-1) j := ⟨ha.toValid,pos,by omega,h3,big,h.hj⟩
    have := (hs.close hl h').1
    unfold near at this
    omega
  have outR : a (j+1) = 1 := by
    rcases ha.gap (j+1) (mem_Icc.mpr (by omega)) with e|big
    · exact e
    have lt : j+1 < d := by
      by_contra bad
      rw [show j+1=d by omega,ha.last] at big
      norm_num at big
    have h' : Pair d a i (j+1) := ⟨ha.toValid,h1,by omega,lt,h.hi,big⟩
    have := (hs.close hl h').1
    unfold near at this
    omega
  apply ne
  unfold deg
  rw [outL,outR,show i+1=j by omega,show j-1=i by omega]
  ring

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
