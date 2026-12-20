import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Copied from open-conjectures-public problems/graph-hunt-2/mostar/lean/Mostar/Projection.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-!
A metric argument for a common center, allowing a midpoint when a bridge
separates the demands. All radii are recorded in half-units.
-/

namespace LeanProofs.OCP.GraphHunt2Mostar

open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}

def Gate (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  u ∈ S ∧ v ∉ S ∧ ∀ x y, x ∈ S → y ∉ S →
    G.dist x y = G.dist x u + 1 + G.dist y v

theorem Gate.flip {S : Set V} {u v : V} (h : Gate G S u v) : Gate G Sᶜ v u := by
  refine ⟨h.2.1, fun hx => hx h.1, ?_⟩
  intro x y hx hy
  have hxy := h.2.2 y x (by simpa using hy) hx
  rw [dist_comm] at hxy
  omega

def Together (G : SimpleGraph V) (p q : V) : Prop :=
  ∀ (S : Set V) (u v : V), Gate G S u v → p ∈ S → q ∈ S

/-- Distinct images occur in order along a shortest path between the inputs. -/
structure Good (G : SimpleGraph V) (b : V → ℕ) (f : V → V) : Prop where
  near : ∀ x, 2 * G.dist x (f x) ≤ b x
  path : ∀ x y, f x ≠ f y →
    G.dist x y = G.dist x (f x) + G.dist (f x) (f y) + G.dist y (f y)

theorem tri (c : G.Connected) (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z :=
  c.dist_triangle

theorem four (c : G.Connected) (x p q y : V) :
    G.dist x y ≤ G.dist x p + G.dist p q + G.dist y q := by
  have h := tri c x q y
  rw [dist_comm (u:=q) (v:=y)] at h
  have := tri c x p q
  omega

open scoped Classical in
noncomputable def foldTo (S : Set V) (u x : V) := if x ∈ S then x else u

variable {S : Set V} {u v : V} {b : V → ℕ} {f : V → V}

theorem Gate.shrink (g : Gate G S u v) (x y : V) (hx : x ∈ S) (hy : y ∉ S) :
    G.dist (foldTo S u x) (foldTo S u y) < G.dist x y := by
  have := g.2.2 x y hx hy
  simp only [foldTo, if_pos hx, if_neg hy]
  omega

theorem Gate.shorter (g : Gate G S u v) (x y : V) :
    G.dist (foldTo S u x) (foldTo S u y) ≤ G.dist x y := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp [foldTo,hx,hy]
  · exact (g.shrink x y hx hy).le
  · rw [dist_comm, dist_comm (u:=x) (v:=y)]
    exact (g.shrink y x hy hx).le
  · simp [foldTo,hx,hy]

theorem Good.cross (c : G.Connected) (h : Good G b f) (g : Gate G S u v)
    (x y : V) (hx : f x ∈ S) (hy : f y ∉ S) :
    G.dist x y = G.dist x (f x) + G.dist (f x) u + G.dist y u := by
  have p := h.path x y (by intro e; exact hy (e ▸ hx))
  have e := g.2.2 (f x) (f y) hx hy
  have eu := g.2.2 u (f y) g.1 hy
  rw [dist_self, ← dist_comm (u:=f y) (v:=u)] at eu
  have t := tri c y (f y) u
  have t' := four c x (f x) u y
  omega

theorem Good.fold (c : G.Connected) (h : Good G b f) (g : Gate G S u v)
    (ok : ∀ y, f y ∉ S → 2 * G.dist y u ≤ b y) :
    Good G b (foldTo S u ∘ f) := by
  constructor
  · intro x
    by_cases hx : f x ∈ S
    · simpa [foldTo, hx] using h.near x
    · simpa [foldTo, hx] using ok x hx
  · intro x y
    by_cases hx : f x ∈ S <;> by_cases hy : f y ∈ S <;>
      simp only [Function.comp_apply, foldTo, hx, hy, ↓reduceIte]
    · exact h.path x y
    · intro _
      exact h.cross c g x y hx hy
    · intro _
      have e := h.cross c g y x hy hx
      rw [dist_comm, dist_comm (u:=f y) (v:=u)] at e
      omega
    · exact fun he => (he rfl).elim

variable [Fintype V]

noncomputable def spread (G : SimpleGraph V) (f : V → V) : ℕ :=
  ∑ x : V, ∑ y : V, G.dist (f x) (f y)

theorem Gate.decrease (g : Gate G S u v)
    (x y : V) (hx : f x ∈ S) (hy : f y ∉ S) :
    spread G (foldTo S u ∘ f) < spread G f := by
  unfold spread
  apply Finset.sum_lt_sum
  · intro i _
    exact Finset.sum_le_sum fun j _ => g.shorter (f i) (f j)
  · refine ⟨x, mem_univ x, Finset.sum_lt_sum (fun j _ => g.shorter (f x) (f j)) ?_⟩
    exact ⟨y, mem_univ y, g.shrink _ _ hx hy⟩

omit [Fintype V] in
theorem Good.half (c : G.Connected) (h : Good G b f) (g : Gate G S u v)
    (weak : ∀ x y, 2 * G.dist x y ≤ b x + b y)
    (x y : V) (hx : f x ∈ S) (hy : f y ∉ S) (bad : ¬ 2 * G.dist y u ≤ b y) :
    G.dist x u + G.dist x v ≤ b x := by
  have ht := h.cross c g x y hx hy
  have e := g.2.2 u v g.1 g.2.1
  rw [dist_self, dist_self] at e
  have t := tri c x (f x) u
  have t' := tri c x u v
  have w := weak x y
  omega

def Optimal (G : SimpleGraph V) (b : V → ℕ) (f : V → V) :=
  ∀ p, Good G b p → spread G f ≤ spread G p

theorem Good.obstruction (c : G.Connected) (h : Good G b f) (o : Optimal G b f)
    (g : Gate G S u v) (x y : V) (hx : f x ∈ S) (hy : f y ∉ S) :
    ∃ z, f z ∉ S ∧ ¬ 2 * G.dist z u ≤ b z := by
  by_contra e
  have ok : ∀ z, f z ∉ S → 2 * G.dist z u ≤ b z := by
    intro z hz
    by_contra he
    exact e ⟨z,hz,he⟩
  exact (g.decrease x y hx hy).not_ge (o _ (h.fold c g ok))

theorem covering (c : G.Connected) (b : V → ℕ)
    (weak : ∀ x y, 2 * G.dist x y ≤ b x + b y)
    (strong : ∀ x y p q, G.dist x y = G.dist x p + G.dist p q + G.dist y q →
      Together G p q → 2 * G.dist x y + 2 * G.dist p q ≤ b x + b y) :
    ∃ u v, (u = v ∨ G.Adj u v) ∧ ∀ x, G.dist x u + G.dist x v ≤ b x := by
  classical
  let _ : Nonempty V := c.nonempty
  have start : Good G b id := by
    constructor
    · intro x; simp
    · intro x y _; simp
  have ex : ∃ k : ℕ, ∃ p, Good G b p ∧ spread G p = k :=
    ⟨_, id, start, rfl⟩
  obtain ⟨f,h,hmin⟩ := Nat.find_spec ex
  have o : Optimal G b f := by
    intro p hp
    rw [hmin]
    exact Nat.find_min' ex ⟨p,hp,rfl⟩
  by_cases block : ∀ x y, Together G (f x) (f y)
  · obtain ⟨y,_,hy⟩ := Finset.exists_min_image univ
      (fun x => b x - 2 * G.dist x (f x)) univ_nonempty
    refine ⟨f y, f y, Or.inl rfl, fun x => ?_⟩
    by_cases e : f x = f y
    · rw [← e]
      have := h.near x
      omega
    · have path := h.path x y e
      have bound := strong x y _ _ path (block x y)
      have comp := hy x (mem_univ _)
      have nx := h.near x
      have ny := h.near y
      have t := tri c x (f x) (f y)
      omega
  · have split : ∃ x y, ∃ S u v, Gate G S u v ∧ f x ∈ S ∧ f y ∉ S := by
      by_contra no
      exact block (fun x y S u v g hx => by
        by_contra hy
        exact no ⟨x,y,S,u,v,g,hx,hy⟩)
    obtain ⟨x,y,S,u,v,g,hx,hy⟩ := split
    obtain ⟨q,hq,bq⟩ := h.obstruction c o g x y hx hy
    obtain ⟨p,hp,bp⟩ := h.obstruction c o g.flip y x hy (fun he => he hx)
    have adj : G.Adj u v := by
      rw [← dist_eq_one_iff_adj]
      simpa using g.2.2 u v g.1 g.2.1
    refine ⟨u, v, Or.inr adj, fun z => ?_⟩
    by_cases hz : f z ∈ S
    · exact h.half c g weak z q hz hq bq
    · rw [Nat.add_comm]
      exact h.half c g.flip weak z p hz hp bp

end LeanProofs.OCP.GraphHunt2Mostar
