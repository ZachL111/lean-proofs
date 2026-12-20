import LeanProofs.OCP.DavenportCodes.Statements
import LeanProofs.OCP.DavenportCodes.Sanity
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic


namespace LeanProofs.OCP.DavenportCodes

open Finset

/-- Dissociation for a sequence indexed by a finite type. For `ι = Fin m` this is `Dissociated`. -/
def DissocOn {G ι : Type} [AddCommGroup G] [Fintype ι] (g : ι → G) : Prop :=
  ∀ ε : ι → ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) → ∑ i, ε i • g i = 0 → ε = 0

theorem dissocOn_iff {G : Type} [AddCommGroup G] {m : ℕ} (g : Fin m → G) :
    DissocOn g ↔ Dissociated g := Iff.rfl

theorem DissocOn.reindex {G ι κ : Type} [AddCommGroup G] [Fintype ι] [Fintype κ] {g : ι → G}
    (hg : DissocOn g) (e : κ ≃ ι) : DissocOn (g ∘ e) := by
  intro ε hε hs
  have h1 := hg (ε ∘ e.symm) (fun i => hε _) (by
    rw [← hs, ← e.symm.sum_comp]; simp)
  funext k
  have := congrFun h1 (e k)
  simpa using this

theorem DissocOn.map {G H ι : Type} [AddCommGroup G] [AddCommGroup H] [Fintype ι] {g : ι → G}
    (hg : DissocOn g) (φ : G →+ H) (hφ : Function.Injective φ) : DissocOn (φ ∘ g) := by
  intro ε hε hs
  apply hg ε hε
  apply hφ
  rw [map_sum, map_zero]
  simpa [map_zsmul] using hs

theorem DissocOn.of_map {G H ι : Type} [AddCommGroup G] [AddCommGroup H] [Fintype ι] {g : ι → G}
    (φ : G →+ H) (hg : DissocOn (φ ∘ g)) : DissocOn g := by
  intro ε hε hs
  apply hg ε hε
  have : φ (∑ i, ε i • g i) = 0 := by rw [hs, map_zero]
  simpa [map_sum, map_zsmul] using this

/-- Direct sum of two dissociated sequences. -/
theorem DissocOn.sum {G H ι κ : Type} [AddCommGroup G] [AddCommGroup H] [Fintype ι] [Fintype κ]
    {g : ι → G} {h : κ → H} (hg : DissocOn g) (hh : DissocOn h) :
    DissocOn (Sum.elim (fun i => ((g i, 0) : G × H)) (fun k => (0, h k))) := by
  intro ε hε hs
  rw [Fintype.sum_sum_type] at hs
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  simp only [Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd, smul_zero, sum_const_zero, add_zero, zero_add, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  have e1 := hg (fun i => ε (Sum.inl i)) (fun i => hε _) h1
  have e2 := hh (fun k => ε (Sum.inr k)) (fun k => hε _) h2
  funext x
  cases x with
  | inl i => exact congrFun e1 i
  | inr k => exact congrFun e2 k

/-- Direct sum of a finite family of dissociated sequences. -/
theorem DissocOn.sigma {J : Type} [Fintype J] [DecidableEq J] {G : J → Type} [∀ j, AddCommGroup (G j)]
    {ι : J → Type} [∀ j, Fintype (ι j)] {g : ∀ j, ι j → G j} (hg : ∀ j, DissocOn (g j)) :
    DissocOn (fun x : Σ j, ι j => (Pi.single x.1 (g x.1 x.2) : ∀ j, G j)) := by
  intro ε hε hs
  rw [Fintype.sum_sigma] at hs
  funext ⟨j, i⟩
  have hj := congrFun hs j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hj
  rw [Finset.sum_eq_single j] at hj
  · have := hg j (fun i => ε ⟨j, i⟩) (fun i => hε _) (by simpa using hj)
    exact congrFun this i
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro i _
    simp [Ne.symm hb]
  · simp

/-- A dissociated sequence indexed by a type of size `n` gives `n ≤ d(G)`. -/
theorem le_dissocMax {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] {g : ι → G}
    (hg : DissocOn g) : Fintype.card ι ≤ dissocMax G := by
  classical
  have hbdd : BddAbove {m | ∃ g : Fin m → G, Dissociated g} :=
    ⟨Fintype.card G, fun m ⟨g, hg⟩ => (Nat.lt_two_pow_self).le.trans (two_pow_le_card hg)⟩
  exact le_csSup hbdd ⟨g ∘ (Fintype.equivFin ι).symm, hg.reindex _⟩

theorem dissocMax_le {G : Type} [AddCommGroup G] {N : ℕ}
    (h : ∀ (m : ℕ) (g : Fin m → G), Dissociated g → m ≤ N) : dissocMax G ≤ N := by
  unfold dissocMax
  have hne : ({m | ∃ g : Fin m → G, Dissociated g} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, fun ε _ _ => funext fun i => i.elim0⟩
  apply csSup_le hne
  rintro m ⟨g, hg⟩
  exact h m g hg

/-- `d(G)` is invariant under isomorphism. -/
theorem dissocMax_congr {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (e : G ≃+ H) : dissocMax G = dissocMax H := by
  apply le_antisymm
  · apply dissocMax_le
    intro m g hg
    have := le_dissocMax (DissocOn.map (ι := Fin m) hg e.toAddMonoidHom e.injective)
    simpa using this
  · apply dissocMax_le
    intro m g hg
    have := le_dissocMax (DissocOn.map (ι := Fin m) hg e.symm.toAddMonoidHom e.symm.injective)
    simpa using this

theorem dissocMax_lt {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ} (g : Fin m → G)
    (hg : Dissociated g) : m ≤ dissocMax G := by
  simpa using le_dissocMax (G := G) (ι := Fin m) hg

end LeanProofs.OCP.DavenportCodes
