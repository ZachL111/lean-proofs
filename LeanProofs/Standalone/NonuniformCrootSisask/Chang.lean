import LeanProofs.Standalone.NonuniformCrootSisask.ChangBound

/-!
# Lemma 4.2 of nonuniform-croot-sisask (dissociated Chang lemma): assembly
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

theorem lemma_4_2 : Lemma_4_2 := by
  constructor
  · intro G _ _ T hT ε₂ hε _
    exact ⟨fun Λ hΛ hd => chang_bound hT hε hΛ hd, fun Λ hmax => maxDissociated_span hmax⟩
  · intro p _ hp hp3 np T _ ε₂ _ _
    exact ⟨fun Λ _ hind => fpIndependent_dissociated hp hp3 hind, fun Λ hmax => maxFpIndependent_span hp hmax⟩

end LeanProofs.Standalone.NonuniformCrootSisask
