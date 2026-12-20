import LeanProofs.OCP.GraphHunt2EulerDiameter.Profiles
import LeanProofs.OCP.GraphHunt2EulerDiameter.Edges

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Sharp maximum of the Euler–Sombor family at fixed order and diameter.
The diameter and the degree counts are taken on the given simple graph. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V U : Type*} [Fintype V] [Fintype U]
  {f : V → ℤ} {g : U → ℤ} {G : SimpleGraph V} {H : SimpleGraph U} {d : ℤ} {l : ℝ}

def Shape (d : ℤ) (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℤ, Layout d f ∧ G = chain f ∧ sizes f = blob d (place d) (excess V d)

def optimum (l : ℝ) (V : Type*) [Fintype V] (d : ℤ) :=
  value l (excess V d) d (place d)

theorem Top.shape (top : Top l d f) (hf : Layout d f) (hl : Range l) (hd : 2 ≤ d) :
    Shape d (chain f) := by
  obtain ⟨i,bi,_,_,shape⟩ := top.maximal_shape hf hl hd
  rcases bi with h|h
  · exact ⟨f,hf,rfl,h ▸ shape⟩
  let u := fun x => d - f x
  have su : ∀ k, sizes u k = sizes f (d-k) := by
    intro k
    unfold sizes
    congr 2
    ext x
    simp only [mem_filter,mem_univ,true_and,u]
    omega
  refine ⟨u,⟨?_,?_,by rw [su,sub_zero,hf.last],by rw [su,sub_self,hf.first]⟩,?_,?_⟩
  · intro x
    have := mem_Icc.mp (hf.bounded x)
    simp only [u,mem_Icc]
    omega
  · intro k hk
    rw [mem_Icc] at hk
    obtain ⟨x,hx⟩ := hf.full (d-k) (mem_Icc.mpr (by omega))
    exact ⟨x,by unfold u; omega⟩
  · ext x y
    simp only [chain,u,near]
    apply and_congr_right
    intro _
    omega
  · funext k
    rw [su,shape]
    simp only [blob,mem_Icc]
    split_ifs <;> first | rfl | omega

theorem Shape.eq (h : Shape d G) (hd : 2 ≤ d) (l : ℝ) :
    index l G = optimum l V d := by
  obtain ⟨f,hf,rfl,e⟩ := h
  obtain ⟨p,q⟩ := placement hd
  rw [hf.exact,e,blob_score l _ p q]
  unfold optimum
  ring

theorem maximum_iff (hl : Range l) (c : G.Connected) (hd : 2 ≤ G.diam) :
    index l G ≤ optimum l V G.diam ∧
      (index l G = optimum l V G.diam ↔ Shape G.diam G) := by
  obtain ⟨f,hf,sub⟩ := completion c hd
  obtain ⟨g,hg,top⟩ := choose_top l hf
  have hd' : 2 ≤ (G.diam:ℤ) := by omega
  have a := index_mono hl sub
  have b := hf.exact l
  have p := top f hf
  have q := top.value_eq hg hl hd'
  change score l G.diam (sizes g) = 2 * optimum l V G.diam at q
  refine ⟨by linarith,fun h => ?_,fun h => h.eq hd' l⟩
  have eq : G = chain f := by
    by_contra ne
    linarith [index_strict hl sub ne]
  have tf : Top l G.diam f := fun u hu => by linarith [top u hu]
  exact (show Shape G.diam (chain f) ↔ Shape G.diam G by rw [eq]).mp (tf.shape hf hl hd')

theorem attained (l : ℝ) (V : Type*) [Fintype V] (hd : 2 ≤ d)
    (hn : d < (Fintype.card V:ℤ)) :
    ∃ G : SimpleGraph V, G.Connected ∧ (G.diam:ℤ) = d ∧ index l G = optimum l V d := by
  obtain ⟨f,hf,s⟩ := canonical V hd hn
  obtain ⟨c,e⟩ := hf.diameter (by omega)
  exact ⟨chain f,c,e,Shape.eq ⟨f,hf,rfl,s⟩ hd l⟩

theorem same_chain (e : sizes f = sizes g) : Nonempty ((chain f).Iso (chain g)) := by
  have same : ∀ i, Fintype.card {x // f x = i} = Fintype.card {x // g x = i} := by
    intro i
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have h := congrFun e i
    unfold sizes at h
    exact_mod_cast h
  let t := fun i => Fintype.equivOfCardEq (same i)
  let E := ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight t)).trans
    (Equiv.sigmaFiberEquiv g)
  have h : ∀ x, g (E x) = f x := fun x => (t (f x) ⟨x,rfl⟩).property
  refine ⟨⟨E,?_⟩⟩
  intro x y
  change (E x ≠ E y ∧ near (g (E x)) (g (E y))) ↔ (x ≠ y ∧ near (f x) (f y))
  simp [h]

theorem Shape.unique (a : Shape d G) (b : Shape d H) (n : Fintype.card V = Fintype.card U) :
    Nonempty (G.Iso H) := by
  obtain ⟨f,_,rfl,hf⟩ := a
  obtain ⟨g,_,rfl,hg⟩ := b
  apply same_chain
  rw [hf,hg]
  simp [excess,n]

def completeValue (l : ℝ) (V : Type*) [Fintype V] :=
  let n : ℝ := Fintype.card V
  n*(n-1)/2*W l (n-1) (n-1)

theorem complete_value (l : ℝ) (V : Type*) [Fintype V] [Nonempty V] :
    index l (⊤ : SimpleGraph V) = completeValue l V := by
  let n : ℝ := Fintype.card V
  generalize he : (⊤ : SimpleGraph V) = K
  have deg : ∀ x : V, degreeR K x = n-1 := by
    intro x
    have h : univ.filter (K.Adj x) = univ.erase x := by
      ext y
      simp [← he,top_adj,ne_comm]
    unfold degreeR
    rw [h,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos]
    simp [n]
  have row (x : V) : ∑ y, edge l K x y = (n-1)*W l (n-1) (n-1) := by
    simp only [edge,deg]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact congrArg (fun r => r * W l (n-1) (n-1)) (deg x)
  unfold index completeValue
  simp only [row,sum_const,nsmul_eq_mul,card_univ,n]
  ring

theorem diameter_one (h : G.diam = 1) (l : ℝ) :
    G = ⊤ ∧ index l G = completeValue l V := by
  have : Nontrivial V := nontrivial_of_diam_ne_zero (G:=G) (by omega)
  have e := diam_eq_one.mp h
  exact ⟨e,by rw [e,complete_value]⟩

theorem diameter_zero (c : G.Connected) (h : G.diam = 0) (l : ℝ) :
    Fintype.card V = 1 ∧ index l G = 0 := by
  have : Nonempty V := c.nonempty
  have : Subsingleton V := (diam_eq_zero.mp h).resolve_left (connected_iff_ediam_ne_top.mp c)
  obtain ⟨x⟩ := c.nonempty
  refine ⟨Fintype.card_eq_one_iff.mpr ⟨x,fun _ => Subsingleton.elim _ _⟩,?_⟩
  have empty : ∀ x y, ¬G.Adj x y := fun _ _ h => h.ne (Subsingleton.elim _ _)
  simp [index,edge,empty]

def sharp (l : ℝ) (V : Type*) [Fintype V] (D : ℕ) : ℝ :=
  if D = 1 then completeValue l V else optimum l V D

def Maximizer (D : ℕ) (G : SimpleGraph V) : Prop :=
  if D = 1 then G = ⊤ else Shape D G

/-- Sharpness, upper bound, all equality cases and uniqueness up to isomorphism,
for the edge sum on connected finite simple graphs of prescribed diameter. -/
theorem maximum (hl : Range l) (V : Type*) [Fintype V] (D : ℕ)
    (hd : 1 ≤ D) (hn : D < Fintype.card V) :
    ∃ G : SimpleGraph V, G.Connected ∧ G.diam = D ∧ sombor l G = sharp l V D ∧
      ∀ H : SimpleGraph V, H.Connected → H.diam = D →
        sombor l H ≤ sharp l V D ∧ (sombor l H = sharp l V D ↔ Maximizer D H) ∧
        (sombor l H = sharp l V D → Nonempty (G.Iso H)) := by
  by_cases one : D = 1
  · subst D
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
    have e : sombor l (⊤ : SimpleGraph V) = sharp l V 1 := by
      rw [← index_agrees,complete_value]
      simp [sharp]
    refine ⟨⊤,connected_top,diam_top,e,?_⟩
    intro H _ h
    rw [diam_eq_one.mp h]
    exact ⟨e.le,iff_of_true e (by simp [Maximizer]),fun _ => ⟨.refl⟩⟩
  have hd' : 2 ≤ D := by omega
  have bound : ∀ K : SimpleGraph V, K.Connected → K.diam = D →
      index l K ≤ optimum l V D ∧ (index l K = optimum l V D ↔ Shape D K) := by
    intro K c h
    rw [← h]
    exact maximum_iff hl c (by omega)
  obtain ⟨G,c,h,e⟩ := attained l V (d:=D) (by omega) (by omega)
  have dg : G.diam = D := by omega
  have a := (bound G c dg).2.mp e
  simp only [sharp,Maximizer,if_neg one,← index_agrees]
  refine ⟨G,c,dg,e,?_⟩
  intro H ch dh
  obtain ⟨b,iff⟩ := bound H ch dh
  exact ⟨b,iff,fun h => a.unique (iff.mp h) rfl⟩

/-- The Euler–Sombor maximum asked for in Problem 3.1.6(i). -/
theorem eulerSombor (V : Type*) [Fintype V] (D : ℕ)
    (hd : 1 ≤ D) (hn : D < Fintype.card V) :
    ∃ G : SimpleGraph V, G.Connected ∧ G.diam = D ∧ sombor 1 G = sharp 1 V D ∧
      ∀ H : SimpleGraph V, H.Connected → H.diam = D →
        sombor 1 H ≤ sharp 1 V D ∧ (sombor 1 H = sharp 1 V D ↔ Maximizer D H) ∧
        (sombor 1 H = sharp 1 V D → Nonempty (G.Iso H)) :=
  maximum ⟨by norm_num,by norm_num⟩ V D hd hn

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
