import LeanProofs.OCP.GraphHunt2TripletSombor.ConjectureTwo
import LeanProofs.OCP.GraphHunt2TripletSombor.Statements

/-! # Theorem 2 of graph-hunt-2/triplet-sombor from the paper's Lean (`bound`, `unique`) -/

namespace LeanProofs.OCP.GraphHunt2TripletSombor

open SimpleGraph Finset Classical

theorem TSO_eq {V : Type} [Fintype V] (G : SimpleGraph V) : Paper.TSO G = index G := rfl

/-- The complete bipartite graph is the cut of its left part. -/
theorem kbip_eq_cut (a b : ℕ) :
    completeBipartiteGraph (Fin a) (Fin b) = cut (univ.filter fun x : Fin a ⊕ Fin b => x.isLeft) := by
  ext x y
  rw [cut_adj]
  rcases x with x | x <;> rcases y with y | y <;> simp

theorem kbip_extremal (n : ℕ) :
    Extremal (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))) := by
  refine ⟨univ.filter fun x : Fin (n / 2) ⊕ Fin ((n + 1) / 2) => x.isLeft, ?_, kbip_eq_cut _ _⟩
  have h1 : (univ.filter fun x : Fin (n / 2) ⊕ Fin ((n + 1) / 2) => x.isLeft) =
      univ.map Function.Embedding.inl := by
    ext x; rcases x with x | x <;> simp
  rw [h1, card_map, card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

theorem kbip_free (a b : ℕ) : (completeBipartiteGraph (Fin a) (Fin b)).CliqueFree 3 := by
  rw [kbip_eq_cut]; exact free_iff.mp (cut_free _)

/-- An isomorphic copy of an extremal graph is extremal. -/
theorem extremal_of_iso {V U : Type} [Fintype V] [Fintype U] {G : SimpleGraph V} {H : SimpleGraph U}
    (e : G ≃g H) (hH : Extremal H) : Extremal G := by
  obtain ⟨s, hs, rfl⟩ := hH
  refine ⟨s.map e.toEquiv.symm.toEmbedding, ?_, ?_⟩
  · rw [card_map, hs, Fintype.card_congr e.toEquiv]
  · ext x y
    rw [cut_adj, ← e.map_adj_iff, cut_adj]
    simp only [mem_map_equiv, Equiv.symm_symm]
    rfl

theorem theorem_2 : Paper.Theorem_2 := by
  intro n hn
  set K := completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))
  have cardK : Fintype.card (Fin (n / 2) ⊕ Fin ((n + 1) / 2)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hK := bound (G := K) (by rw [cardK]; exact hn) (kbip_free _ _)
  have vK : index K = optimum n / 2 := by
    have := hK.2.mpr (kbip_extremal n)
    rwa [cardK] at this
  refine ⟨kbip_free _ _, fun G hG => ?_⟩
  have hG' := bound (G := G) (by rw [Fintype.card_fin]; exact hn) hG
  rw [Fintype.card_fin] at hG'
  rw [TSO_eq, TSO_eq, vK]
  refine ⟨hG'.1, fun h => ?_, fun ⟨e⟩ => hG'.2.mpr (extremal_of_iso e (kbip_extremal n))⟩
  exact unique (hG'.2.mp h) (kbip_extremal n) (by rw [Fintype.card_fin, cardK])

theorem theorem_2_nonvacuous : (⊥ : SimpleGraph (Fin 4)).CliqueFree 3 := by
  intro s hs
  obtain ⟨x, y, -, a, -⟩ := is3Clique_iff.mp hs
  exact a.elim

end LeanProofs.OCP.GraphHunt2TripletSombor
