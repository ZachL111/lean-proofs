import LeanProofs.OCP.GraphHunt2ThresholdDistance.Statements
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# King's Conjecture 1 fails at `n = 6`

The tree with degrees `(3,3,1,1,1,1)` (a double star) has the same squared threshold distance `4` as the path
`P_6`, and is not isomorphic to it, so the path is not the unique maximizer (Section 1 of the paper). All values
are computed in the kernel by `decide` over the 32 threshold creation sequences on six vertices.
-/

namespace LeanProofs.OCP.GraphHunt2ThresholdDistance

open SimpleGraph

instance pathGraph_decAdj (n : ℕ) : DecidableRel (pathGraph n).Adj := fun _ _ =>
  decidable_of_iff _ pathGraph_adj.symm

theorem deg_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G v = G.degree v := by
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- Computing `δ²` on six vertices from the 32 creation sequences. -/
theorem delta2_six_eq (d : List ℕ) (k : ℕ)
    (hw : ∃ f : Fin 5 → Bool, sqDist d (sortDesc (creationDegrees (List.ofFn f))) = k)
    (hall : ∀ f : Fin 5 → Bool, k ≤ sqDist d (sortDesc (creationDegrees (List.ofFn f)))) :
    delta2 6 d = k := by
  obtain ⟨f, hf⟩ := hw
  have hT : IsThresholdPartition 6 (sortDesc (creationDegrees (List.ofFn f))) := ⟨List.ofFn f, by simp, rfl⟩
  apply le_antisymm
  · exact Nat.sInf_le (show k ∈ {x | ∃ τ, IsThresholdPartition 6 τ ∧ x = sqDist d τ} from
      ⟨_, hT, hf.symm⟩)
  · apply le_csInf
    · exact ⟨k, _, hT, hf.symm⟩
    rintro x ⟨τ, ⟨s, hs, rfl⟩, rfl⟩
    have hs' : s.length = 5 := by omega
    have hs_eq : s = List.ofFn (fun i : Fin 5 => s[(i : ℕ)]'(by omega)) := by
      exact List.ext_getElem (by simp [hs']) (fun i h1 h2 => by rw [List.getElem_ofFn])
    rw [hs_eq]
    exact hall _

/-- The double star: centers `0, 1`; leaves `2, 3` on `0` and `4, 5` on `1`. -/
def dsAdj (u v : Fin 6) : Prop :=
  (u.val, v.val) ∈ [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0), (1, 4), (4, 1), (1, 5), (5, 1)]

instance : DecidableRel dsAdj := fun u v => by unfold dsAdj; infer_instance

def doubleStar : SimpleGraph (Fin 6) where
  Adj := dsAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel doubleStar.Adj := inferInstanceAs (DecidableRel dsAdj)

theorem degreePartition_doubleStar : degreePartition doubleStar = [3, 3, 1, 1, 1, 1] := by
  simp only [degreePartition, deg_eq_degree]
  decide

theorem degreePartition_path6 : degreePartition (pathGraph 6) = [2, 2, 2, 2, 1, 1] := by
  simp only [degreePartition, deg_eq_degree]
  decide

theorem delta2_path6 : graphDelta2 (pathGraph 6) = 4 := by
  rw [graphDelta2, degreePartition_path6]
  exact delta2_six_eq _ _ ⟨![false, true, true, false, false], by decide⟩ (by decide)

theorem delta2_doubleStar : graphDelta2 doubleStar = 4 := by
  rw [graphDelta2, degreePartition_doubleStar]
  exact delta2_six_eq _ _ ⟨![false, true, false, true, false], by decide⟩ (by decide)

theorem doubleStar_connected : doubleStar.Connected := by
  have h0 : ∀ v, doubleStar.Reachable 0 v := by
    have a01 : doubleStar.Adj 0 1 := by decide
    intro v
    fin_cases v
    · exact Reachable.refl _
    · exact a01.reachable
    · exact (show doubleStar.Adj 0 2 by decide).reachable
    · exact (show doubleStar.Adj 0 3 by decide).reachable
    · exact a01.reachable.trans (show doubleStar.Adj 1 4 by decide).reachable
    · exact a01.reachable.trans (show doubleStar.Adj 1 5 by decide).reachable
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

theorem doubleStar_isTree : doubleStar.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨doubleStar_connected, ?_⟩
  have hsum := doubleStar.sum_degrees_eq_twice_card_edges
  have h10 : ∑ v, doubleStar.degree v = 10 := by decide
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

theorem doubleStar_not_iso_path : IsEmpty (doubleStar ≃g pathGraph 6) := by
  refine ⟨fun e => ?_⟩
  have h := Iso.degree_eq e 0
  have h3 : doubleStar.degree 0 = 3 := by decide
  have hle : ∀ v : Fin 6, (pathGraph 6).degree v ≤ 2 := by decide
  have := hle (e 0)
  omega


theorem kingConjecture1_false : ¬ KingConjecture1 := by
  intro h
  have := h 6 le_rfl doubleStar doubleStar_isTree doubleStar_not_iso_path
  rw [delta2_doubleStar, delta2_path6] at this
  exact lt_irrefl _ this

/-- The tie at `n = 6` in Corollary 4: a tree not isomorphic to the path with the same squared distance. -/
theorem corollary_4_tie_six :
    ∃ T : SimpleGraph (Fin 6), T.IsTree ∧ IsEmpty (T ≃g pathGraph 6) ∧
      graphDelta2 T = graphDelta2 (pathGraph 6) :=
  ⟨doubleStar, doubleStar_isTree, doubleStar_not_iso_path, by rw [delta2_doubleStar, delta2_path6]⟩

end LeanProofs.OCP.GraphHunt2ThresholdDistance
