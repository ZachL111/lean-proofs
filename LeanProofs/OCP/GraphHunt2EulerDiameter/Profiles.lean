import LeanProofs.OCP.GraphHunt2EulerDiameter.Geometry
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Profiles.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Integer profiles are realized by relabeling vertices. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {f : V → ℤ} {d i j k : ℤ} {l : ℝ}

def excess (V : Type*) [Fintype V] (d : ℤ) : ℝ := (Fintype.card V : ℝ) - (d : ℝ)

def Top (l : ℝ) (d : ℤ) (f : V → ℤ) : Prop :=
  ∀ g : V → ℤ, Layout d g → score l d (sizes g) ≤ score l d (sizes f)

theorem choose_top (l : ℝ) (hf : Layout d f) :
    ∃ g : V → ℤ, Layout d g ∧ Top l d g := by
  let A := ↥(Icc 0 d)
  let unpack : (V → A) → (V → ℤ) := fun g x => (g x).val
  let all := univ.filter (fun g : V → A => Layout d (unpack g))
  have h : all.Nonempty := ⟨fun x => ⟨f x,hf.bounded x⟩,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨g,hg,best⟩ := Finset.exists_max_image all (fun u => score l d (sizes (unpack u))) h
  refine ⟨unpack g,(mem_filter.mp hg).2,?_⟩
  intro p hp
  exact best (fun x => ⟨p x,hp.bounded x⟩) (mem_filter.mpr ⟨mem_univ _,hp⟩)

theorem Layout.move (h : Layout d f) (x : V) (hx : f x = j) (hi : 0 < i) (hid : i < d)
    (hj : 0 < j) (hjd : j < d) (big : 2 ≤ sizes f j) :
    ∃ g : V → ℤ, Layout d g ∧ sizes g = shift (sizes f) i j := by
  let g := fun y => if y=x then i else f y
  have eq : sizes g = shift (sizes f) i j := by
    funext k
    rw [shift, sizes_sum,sizes_sum]
    have hh : ∑ y, pt k (g y) = ∑ y, (pt k (f y) + if y=x then delta i j k else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases e : y=x
      · subst y
        simp only [g,if_pos rfl,hx,delta,pt,↓reduceIte]
        simp only [eq_comm (a:=i) (b:=k),eq_comm (a:=j) (b:=k)]
        ring
      · simp [g,e]
    rw [hh,Finset.sum_add_distrib]
    simp
  have surv : ∃ y, y ≠ x ∧ f y = j := by
    by_contra no
    have one : sizes f j = 1 := by
      apply unique_size _ _ x
      intro y
      constructor
      · intro e
        by_contra ne
        exact no ⟨y,ne,e⟩
      · rintro rfl; exact hx
    linarith
  refine ⟨g,⟨?_,?_,?_,?_⟩,eq⟩
  · intro y
    by_cases he : y=x
    · subst y; simp [g,hi.le,hid.le]
    · simpa [g,he] using h.bounded y
  · intro k hk
    by_cases he : k=j
    · obtain ⟨y,hy,e⟩ := surv
      exact ⟨y,by simp [g,hy,e,he]⟩
    · obtain ⟨y,e⟩ := h.full k hk
      have hy : y ≠ x := by intro same; subst y; exact he (e.symm.trans hx)
      exact ⟨y,by simp [g,hy,e]⟩
  · rw [eq]
    simp [shift,delta,pt,h.first,hi.ne,hj.ne]
  · rw [eq]
    simp [shift,delta,pt,h.last,hid.ne',hjd.ne']

theorem Top.stable (hs : Top l d f) (h : Layout d f) : Stable l d (sizes f) := by
  intro i j hi hid hj hjd _ big
  obtain ⟨x,hx⟩ := h.full j (mem_Icc.mpr ⟨hj.le,hjd.le⟩)
  obtain ⟨g,hg,eq⟩ := h.move x hx hi hid hj hjd big
  rw [← eq]
  exact hs g hg

theorem Layout.single_peak (h : Layout d f) (hl : Range l) (hs : Top l d f)
    (hd : 2 ≤ d) :
    ∃ i, 0 < i ∧ i < d ∧ ∀ k ∈ Icc 0 d, k ≠ i → sizes f k = 1 := by
  by_cases ex : ∃ i ∈ Icc 0 d, 2 ≤ sizes f i
  · obtain ⟨i,hi,bi⟩ := ex
    have inside : ∀ k ∈ Icc 0 d, 2 ≤ sizes f k → 0 < k ∧ k < d := by
      intro k hk b
      obtain ⟨u,v⟩ := mem_Icc.mp hk
      have n1 : k ≠ 0 := by intro e; rw [e,h.first] at b; norm_num at b
      have n2 : k ≠ d := by intro e; rw [e,h.last] at b; norm_num at b
      omega
    obtain ⟨il,ir⟩ := inside i hi bi
    refine ⟨i,il,ir,?_⟩
    intro k hk ne
    rcases h.admissible.gap k hk with e|bk
    · exact e
    obtain ⟨kl,kr⟩ := inside k hk bk
    exfalso
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact single hl (hs.stable h) h.admissible
        (i:=k) (j:=i) ⟨h.admissible.toValid,kl,lt,ir,bk,bi⟩
    · exact single hl (hs.stable h) h.admissible
        (i:=i) (j:=k) ⟨h.admissible.toValid,il,gt,kr,bi,bk⟩
  · refine ⟨1,by omega,by omega,?_⟩
    intro k hk _
    exact (h.admissible.gap k hk).resolve_right (fun b => ex ⟨k,hk,b⟩)

theorem Layout.peak (h : Layout d f) (hi : i ∈ Icc 0 d)
    (rest : ∀ k ∈ Icc 0 d, k ≠ i → sizes f k = 1) :
    sizes f i = excess V d ∧ sizes f = blob d i (excess V d) := by
  have byLayer : ∑ k ∈ Icc 0 d, sizes f k = (Fintype.card V : ℝ) := by
    simpa using (h.grouped (fun _ => 1)).symm
  have e : ∑ k ∈ Icc 0 d, sizes f k =
      ∑ k ∈ Icc 0 d, (1 + if k=i then sizes f i-1 else 0) := by
    apply sum_congr rfl
    intro k hk
    by_cases he : k=i
    · subst k; rw [if_pos rfl]; ring
    · simp [he,rest k hk he]
  rw [byLayer,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',if_pos hi,
      Int.card_Icc,nsmul_eq_mul] at e
  have hd : 0 ≤ d := by rw [mem_Icc] at hi; omega
  have hc := congrArg (fun t : ℤ => (t:ℝ)) (Int.toNat_of_nonneg (by omega : 0 ≤ d+1-0))
  push_cast at hc
  have ei : sizes f i = excess V d := by unfold excess; linarith
  refine ⟨ei,?_⟩
  funext k
  by_cases hk : k ∈ Icc 0 d
  · unfold blob
    rw [if_pos hk]
    split
    · subst k; exact ei
    · exact rest k hk ‹_›
  · unfold blob
    rw [if_neg hk]
    have e0 : (univ.filter (fun x => f x = k)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact hk ((mem_filter.mp hx).2 ▸ h.bounded x)
    simp [sizes,e0]

theorem canonical (V : Type*) [Fintype V] (hd : 2 ≤ d) (hn : d < (Fintype.card V:ℤ)) :
    ∃ f : V → ℤ, Layout d f ∧ sizes f = blob d (place d) (excess V d) := by
  let e := Fintype.equivFin V
  let f := fun x => if ((e x).val:ℤ) ≤ d then ((e x).val:ℤ) else place d
  have hi : 0 < place d ∧ place d < d := by unfold place; split <;> omega
  have full : ∀ k ∈ Icc 0 d, ∃ x, f x=k := by
    intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    let t : Fin (Fintype.card V) := ⟨k.toNat,by omega⟩
    refine ⟨e.symm t,?_⟩
    unfold f
    rw [Equiv.apply_symm_apply]
    simp [t,Int.toNat_of_nonneg a,b]
  have ones : ∀ k ∈ Icc 0 d, k ≠ place d → sizes f k = 1 := by
    intro k hk ne
    obtain ⟨x,hx⟩ := full k hk
    refine unique_size _ _ x fun y => ⟨?_,fun h => h ▸ hx⟩
    intro hy
    apply e.injective
    apply Fin.ext
    unfold f at hx hy
    split at hx <;> split at hy <;> omega
  have h : Layout d f := by
    refine ⟨?_, full, ones 0 (mem_Icc.mpr (by omega)) hi.1.ne,
      ones d (mem_Icc.mpr (by omega)) hi.2.ne'⟩
    intro x
    rw [mem_Icc]
    unfold f
    split <;> omega
  exact ⟨f,h,(h.peak (mem_Icc.mpr ⟨hi.1.le,hi.2.le⟩) ones).2⟩

theorem placement (hd : 2 ≤ d) : 0 < place d ∧ place d < d := by
  unfold place
  split <;> omega

theorem Top.maximal_shape (top : Top l d f) (hf : Layout d f) (hl : Range l) (hd : 2 ≤ d) :
    ∃ i, best d i ∧ 0 < i ∧ i < d ∧ sizes f = blob d i (excess V d) := by
  obtain ⟨i,hi,hid,rest⟩ := hf.single_peak hl top hd
  have hit := mem_Icc.mpr ⟨hi.le,hid.le⟩
  obtain ⟨peak,shape⟩ := hf.peak hit rest
  rcases hf.admissible.gap i hit with small|big
  · obtain ⟨p,q⟩ := placement hd
    refine ⟨place d,Or.inl rfl,p,q,?_⟩
    rw [shape,← peak,small]
    funext k
    simp [blob]
  have hn : d < (Fintype.card V:ℤ) := by
    have h : (d:ℝ) < (Fintype.card V:ℝ) := by unfold excess at peak; linarith
    exact_mod_cast h
  obtain ⟨g,hg,eg⟩ := canonical V hd hn
  refine ⟨i,?_,hi,hid,shape⟩
  by_contra bad
  obtain ⟨p,q⟩ := placement hd
  have clash := top g hg
  rw [shape,eg,blob_score l _ hi hid,blob_score l _ p q] at clash
  have lt := best_strict hl (s:=excess V d) (by linarith) hi hid bad
  unfold value at clash
  linarith

theorem Top.value_eq (top : Top l d f) (hf : Layout d f) (hl : Range l) (hd : 2 ≤ d) :
    score l d (sizes f) = 2 * value l (excess V d) d (place d) := by
  obtain ⟨i,bi,hi,hid,shape⟩ := top.maximal_shape hf hl hd
  rw [shape,blob_score l _ hi hid]
  unfold value
  rw [best_same _ _ bi]

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
