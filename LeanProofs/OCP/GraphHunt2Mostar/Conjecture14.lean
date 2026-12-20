import LeanProofs.OCP.GraphHunt2Mostar.Equality

/-! Copied from open-conjectures-public problems/graph-hunt-2/mostar/lean/Mostar.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-!
# Gowda, Conjecture 14 (v2.0, §5, 2026-12-12)

<https://github.com/nathanorlandogowda/mostar-bounded-degree/blob/b762d69879cc07c1e4464c857c3a60f7514e358f/paper/paper.tex#L218-L227>

A separate unit-weight statement in terms of cardinalities. Each edge is
an unordered pair, each vertex is counted once, and ties are excluded.
-/

namespace LeanProofs.OCP.GraphHunt2Mostar
open SimpleGraph Finset
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def closer (G : SimpleGraph V) (u v : V) : ℕ :=
  #(univ.filter fun x => G.dist x u < G.dist x v)

def edgeIndex (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => |(closer G u v : ℝ) - closer G v u|,
    fun _ _ => abs_sub_comm _ _⟩

def index (G : SimpleGraph V) [Fintype G.edgeSet] : ℝ :=
  ∑ e : G.edgeSet, edgeIndex G e.val

def sigma (G : SimpleGraph V) (v : V) : ℝ := ∑ x : V, (G.dist x v : ℝ)

def minSigma (c : G.Connected) : ℝ :=
  univ.inf' (univ_nonempty_iff.mpr c.nonempty) (sigma G)

variable [Fintype G.edgeSet]

theorem unit_index : mostar G (fun _ => 1) = index G := by
  have eq : charge G (fun _ => 1) = edgeIndex G := by
    funext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [charge, edgeIndex, Sym2.lift_mk, Sym2.lift_mk]
      simp [mass,closer]
  simp only [mostar,index,eq]

omit [Fintype G.edgeSet] in
theorem unit_minimum (c : G.Connected) : minimum c (fun _ => 1) = minSigma c := by
  have eq : transmission G (fun _ => 1) = sigma G := by
    funext v
    simp [transmission,sigma]
  rw [minimum,minSigma,eq]

theorem conjecture14 (c : G.Connected) :
    index G ≤ (Fintype.card V : ℝ) * Fintype.card G.edgeSet - 2 * minSigma c ∧
    (index G = (Fintype.card V : ℝ) * Fintype.card G.edgeSet - 2 * minSigma c ↔ G.IsTree) := by
  rw [← unit_index, ← unit_minimum]
  refine ⟨conjecture14_le c,?_⟩
  simpa [mul_comm] using eq_iff c (fun _ => 1) (by simp)


end
end LeanProofs.OCP.GraphHunt2Mostar
