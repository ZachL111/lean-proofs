import LeanProofs.OCP.GraphHunt2EulerDiameter.Graph

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Geometry.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Complete layer graphs have exactly the required diameter.
Every connected graph of that diameter is contained in one on the same vertices. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {f : V → ℤ} {d : ℤ}

theorem intermediate (root : V) {x y : V} (w : G.Walk x y) (k : ℤ)
    (lo : (G.dist root x : ℤ) ≤ k) (hi : k ≤ G.dist root y) :
    ∃ z, (G.dist root z : ℤ) = k := by
  induction w with
  | nil => exact ⟨_, le_antisymm lo hi⟩
  | @cons x z y a w ih =>
    by_cases e : (G.dist root x : ℤ) = k
    · exact ⟨x,e⟩
    · have h := a.diff_dist_adj (u:=root)
      exact ih (by omega) hi

theorem lower {x y : V} (w : (chain f).Walk x y) :
    f y - f x ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x z y a w ih =>
    rw [Walk.length_cons]
    have he : near (f x) (f z) := a.2
    unfold near at he
    omega

variable [Fintype V]

theorem unique_size (f : V → ℤ) (k : ℤ) (x : V) (h : ∀ y, f y = k ↔ y=x) :
    sizes f k = 1 := by
  have he : (univ.filter (fun y => f y=k)) = {x} := by
    ext y
    simp [h]
  simp [sizes,he]

theorem completion (c : G.Connected) (d2 : 2 ≤ G.diam) :
    ∃ f, Layout (G.diam:ℤ) f ∧ G ≤ chain f := by
  have : Nonempty V := c.nonempty
  obtain ⟨u,v,pair⟩ := G.exists_dist_eq_diam
  let d : ℤ := G.diam
  let f : V → ℤ := fun x => if x=v then d else min (G.dist u x : ℤ) (d-1)
  have h0 : ∀ x, f x = 0 ↔ x=u := by
    intro x
    have hu := c.dist_eq_zero_iff (u:=u) (v:=x)
    have huv : u ≠ v := by intro he; rw [he,dist_self] at pair; omega
    by_cases e : x=v
    · subst x; unfold f d; rw [if_pos rfl]; exact iff_of_false (by omega) huv.symm
    · unfold f d
      rw [if_neg e]
      constructor
      · intro h
        exact (hu.mp (by omega)).symm
      · intro h
        have := hu.mpr h.symm
        omega
  have hd : ∀ x, f x=d ↔ x=v := by
    intro x
    by_cases e : x=v <;> simp [f,e]
    omega
  refine ⟨f,⟨?_,?_,unique_size _ _ u h0, unique_size _ _ v hd⟩,?_⟩
  · intro x
    simp only [f,d,mem_Icc]
    split <;> omega
  · intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    by_cases h : k=d
    · exact ⟨v,(hd v).mpr rfl |>.trans h.symm⟩
    obtain ⟨w,_⟩ := c.exists_walk_length_eq_dist u v
    obtain ⟨x,e⟩ := intermediate u w k (by simp [a]) (by omega)
    have hne : x≠v := by intro he; subst x; unfold d at h; omega
    exact ⟨x,by unfold f; rw [if_neg hne,e]; unfold d at *; omega⟩
  · intro x y a
    refine ⟨a.ne,?_⟩
    have h := a.diff_dist_adj (u:=u)
    unfold near f d
    split_ifs <;> subst_vars <;> omega

theorem Layout.upward (h : Layout d f) (n : ℕ) (x y : V)
    (gap : f y - f x = (n:ℤ)+1) :
    ∃ w : (chain f).Walk x y, w.length = n+1 := by
  induction n generalizing x with
  | zero =>
    have a : (chain f).Adj x y :=
      ⟨by intro e; subst x; omega,by unfold near; omega⟩
    exact ⟨a.toWalk,rfl⟩
  | succ n ih =>
    have hx := (mem_Icc.mp (h.bounded x)).1
    have hy := (mem_Icc.mp (h.bounded y)).2
    obtain ⟨z,hz⟩ := h.full (f x+1) (mem_Icc.mpr (by omega))
    have a : (chain f).Adj x z :=
      ⟨by intro e; subst z; omega,by unfold near; omega⟩
    obtain ⟨w,hw⟩ := ih z (by omega)
    exact ⟨.cons a w,by rw [Walk.length_cons,hw]⟩

theorem Layout.walk (h : Layout d f) (hd : 1 ≤ d) (x y : V) :
    ∃ w : (chain f).Walk x y, (w.length:ℤ) ≤ d := by
  obtain ⟨hx,hx'⟩ := mem_Icc.mp (h.bounded x)
  obtain ⟨hy,hy'⟩ := mem_Icc.mp (h.bounded y)
  rcases lt_trichotomy (f x) (f y) with e|e|e
  · obtain ⟨w,hw⟩ := h.upward (f y-f x-1).toNat x y (by omega)
    exact ⟨w,by omega⟩
  · by_cases he : x=y
    · subst x
      exact ⟨.nil,by simp; omega⟩
    · have a : (chain f).Adj x y := ⟨he,by unfold near; omega⟩
      exact ⟨a.toWalk,by simpa using hd⟩
  · obtain ⟨w,hw⟩ := h.upward (f x-f y-1).toNat y x (by omega)
    exact ⟨w.reverse,by rw [Walk.length_reverse]; omega⟩

theorem Layout.diameter (h : Layout d f) (hd : 1 ≤ d) :
    (chain f).Connected ∧ ((chain f).diam:ℤ) = d := by
  obtain ⟨x,hx⟩ := h.full 0 (mem_Icc.mpr (by omega))
  obtain ⟨y,hy⟩ := h.full d (mem_Icc.mpr (by omega))
  have : Nonempty V := ⟨x⟩
  have c : (chain f).Connected := ⟨fun p q => ⟨(h.walk hd p q).choose⟩⟩
  refine ⟨c,?_⟩
  obtain ⟨p,q,hpq⟩ := (chain f).exists_dist_eq_diam
  obtain ⟨w,hw⟩ := h.walk hd p q
  have le := dist_le w
  have ge := dist_le_diam (connected_iff_ediam_ne_top.mp c) (u:=x) (v:=y)
  obtain ⟨z,hz⟩ := c.exists_walk_length_eq_dist x y
  have := lower z
  omega

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
