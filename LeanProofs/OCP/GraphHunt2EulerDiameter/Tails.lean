import LeanProofs.OCP.GraphHunt2EulerDiameter.Weight

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Tails.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! The comparison of possible positions uses only the triangle inequality
and its strict version, without taking derivatives. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
noncomputable section

variable {l D s : ℝ} {d i r : ℤ}

theorem gap12 (h : Range l) (hd : 2 < D) :
    W l 2 1 + W l D 2 < W l 2 2 + W l D 1 := by
  have k : 0 ≤ D-2 := by linarith
  have d0 : 0 ≤ D := by linarith
  have m : 0 < D-1 := by linarith
  have p := triangle_strict h (x:=(D-2)*1) (y:=(D-2)*1)
    (by linarith) (by linarith) d0 (v:=1) (by norm_num)
    (by nlinarith)
  rw [scale _ _ _ k, show (D-2)*1+D=(D-1)*2 by ring,
      show (D-2)*1+1=(D-1)*1 by ring,scale _ _ _ m.le] at p
  have q := triangle h (x:=D*1) (y:=D*1) (by linarith) (by linarith)
    (u:=(D-2)*D) (v:=(D-2)*1) (mul_nonneg k d0) (by linarith)
  rw [scale _ _ _ d0, scale _ _ _ k, show D*1+(D-2)*D=(D-1)*D by ring,
      show D*1+(D-2)*1=(D-1)*2 by ring,scale _ _ _ m.le] at q
  rw [diag _ (by norm_num : (0:ℝ) ≤ 2)]
  apply lt_of_mul_lt_mul_left _ m.le
  linarith only [p,q]

theorem gap20 (h : Range l) (hd : 3 ≤ D) :
    2 * W l 2 2 < W l D 2 + W l 2 1 := by
  have tr := triangle h (x:=D) (y:=2) (u:=2) (v:=1)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have step : W l 5 3 ≤ W l (D+2) (2+1) :=
    mono h (by norm_num) (by norm_num) (by linarith) (by norm_num)
  refine lt_of_lt_of_le ?_ (step.trans tr)
  rw [← scale _ _ _ (by norm_num : (0:ℝ) ≤ 2)]
  unfold W
  apply Real.sqrt_lt_sqrt
  · have := h.lo; positivity
  · linarith [h.hi]

def H (l s : ℝ) (r : ℤ) :=
  if r = 0 then s * W l (s+1) s
  else if r = 1 then s * W l (s+1) (s+1) + W l (s+1) 1
  else s * W l (s+1) (s+1) + W l (s+1) 2 + ((r:ℝ)-2)*W l 2 2 + W l 2 1

def J (l s : ℝ) (r : ℤ) := H l s r - (r:ℝ) * W l 2 2

theorem J12 (hl : Range l) (hs : 2 ≤ s) : J l s 2 < J l s 1 := by
  norm_num [J,H]
  linarith [gap12 (D:=s+1) hl (by linarith)]

theorem J20 (hl : Range l) (hs : 2 ≤ s) : J l s 0 < J l s 2 := by
  have h : W l (s+1) s ≤ W l (s+1) (s+1) :=
    mono hl (by linarith) (by linarith) le_rfl (by linarith)
  have h' := mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ s)
  norm_num [J,H]
  linarith [gap20 (D:=s+1) hl (by linarith)]

theorem Jtail (l s : ℝ) (hr : 2 ≤ r) : J l s r = J l s 2 := by
  unfold J H
  rw [if_neg (by omega : r ≠ 0),if_neg (by omega : r ≠ 1)]
  norm_num
  ring

theorem Joutside (hl : Range l) (hs : 2 ≤ s) (hr : 0 ≤ r) (no : r ≠ 1) :
    J l s r ≤ J l s 2 := by
  by_cases e : r=0
  · exact e ▸ (J20 hl hs).le
  · exact (Jtail l s (by omega : 2 ≤ r)).le

def place (d : ℤ) : ℤ := if d ≤ 3 then 1 else 2
def best (d i : ℤ) := i = place d ∨ d-i = place d
def sides (l s : ℝ) (d i : ℤ) := H l s (i-1) + H l s (d-i-1)

theorem best_same (l s : ℝ) (h : best d i) : sides l s d i = sides l s d (place d) := by
  unfold sides
  rcases h with e|e
  · rw [e]
  · rw [e,show i-1=d-place d-1 by omega, add_comm]

theorem best_strict (hl : Range l) (hs : 2 ≤ s) (hi : 0 < i) (hid : i < d)
    (bad : ¬best d i) : sides l s d i < sides l s d (place d) := by
  unfold best place at bad
  have hd : 4 ≤ d := by split at bad <;> omega
  have p : place d = 2 := if_neg (by omega)
  rw [if_neg (by omega : ¬d ≤ 3)] at bad
  have left := Joutside hl hs (r:=i-1) (by omega) (by omega)
  have right := Joutside hl hs (r:=d-i-1) (by omega) (by omega)
  have fixed : J l s 2 ≤ J l s (d-2-1) := by
    by_cases e : d-2-1=1
    · rw [e]; exact (J12 hl hs).le
    · exact (Jtail l s (by omega : 2 ≤ d-2-1)).symm.le
  have g := J12 hl hs
  rw [p]
  unfold sides
  rw [show (2:ℤ)-1=1 by decide]
  unfold J at left right fixed g
  push_cast at left right fixed g
  linarith

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
