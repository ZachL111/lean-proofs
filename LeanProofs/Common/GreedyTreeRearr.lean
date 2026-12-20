import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace LeanProofs.GreedyTree

/-- The sum of `f` over a multiset of pairs. -/
noncomputable def pairSum (f : ℕ → ℕ → ℝ) (L : Multiset (ℕ × ℕ)) : ℝ := (L.map fun p => f p.1 p.2).sum

/-- The sum of `f` over the two decreasingly sorted lists, paired in order. -/
noncomputable def sortedPairSum (f : ℕ → ℕ → ℝ) (S C : Multiset ℕ) : ℝ :=
  (List.zipWith f (S.sort (· ≥ ·)) (C.sort (· ≥ ·))).sum

/-- No strict inversion: no two pairs `p, q` with `q.1 < p.1` and `p.2 < q.2`. -/
def NoInv (L : Multiset (ℕ × ℕ)) : Prop := ∀ p ∈ L, ∀ q ∈ L, q.1 < p.1 → q.2 ≤ p.2

/-- Strict submodularity of `f` on the elements of `S` (first argument) and `C` (second argument). -/
def Submod (f : ℕ → ℕ → ℝ) (S C : Multiset ℕ) : Prop :=
  ∀ a ∈ S, ∀ a' ∈ S, ∀ c ∈ C, ∀ c' ∈ C, a' < a → c' < c → f a c + f a' c' < f a c' + f a' c

theorem sort_ge_of_max (S : Multiset ℕ) (a : ℕ) (ha : a ∈ S) (hmax : ∀ b ∈ S, b ≤ a) :
    S.sort (· ≥ ·) = a :: (S.erase a).sort (· ≥ ·) := by
  conv_lhs => rw [← Multiset.cons_erase ha]
  exact Multiset.sort_cons _ _ _ (fun b hb => hmax b (Multiset.mem_of_mem_erase hb))

theorem sortedPairSum_of_max (f : ℕ → ℕ → ℝ) (S C : Multiset ℕ) (a c : ℕ) (ha : a ∈ S)
    (hamax : ∀ b ∈ S, b ≤ a) (hc : c ∈ C) (hcmax : ∀ b ∈ C, b ≤ c) :
    sortedPairSum f S C = f a c + sortedPairSum f (S.erase a) (C.erase c) := by
  unfold sortedPairSum
  rw [sort_ge_of_max S a ha hamax, sort_ge_of_max C c hc hcmax, List.zipWith_cons_cons, List.sum_cons]

theorem exists_max_mem (S : Multiset ℕ) (h : S ≠ 0) : ∃ a ∈ S, ∀ b ∈ S, b ≤ a := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨a, ha, hmax⟩ := S.toFinset.exists_max_image id ⟨x, Multiset.mem_toFinset.mpr hx⟩
  exact ⟨a, Multiset.mem_toFinset.mp ha, fun b hb => hmax b (Multiset.mem_toFinset.mpr hb)⟩

theorem pairSum_cons (f : ℕ → ℕ → ℝ) (p : ℕ × ℕ) (L : Multiset (ℕ × ℕ)) :
    pairSum f (p ::ₘ L) = f p.1 p.2 + pairSum f L := by
  simp [pairSum]

/-- If the maxima `a ∈ S`, `c ∈ C` are not paired in `L`, a strict inversion swap exists. -/
theorem exists_pair_max (L : Multiset (ℕ × ℕ)) (S C : Multiset ℕ) (hS : L.map Prod.fst = S)
    (hC : L.map Prod.snd = C) (a c : ℕ) (ha : a ∈ S) (hc : c ∈ C) :
    ∃ c', (a, c') ∈ L ∧ ∃ a', (a', c) ∈ L := by
  subst hS hC
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hc
  exact ⟨p.2, hp, q.1, hq⟩

/-- Main rearrangement lemma: the sorted pairing is a lower bound, attained by every `L` without strict
inversions. -/
theorem le_pairSum_and_eq (f : ℕ → ℕ → ℝ) :
    ∀ (N : ℕ) (L : Multiset (ℕ × ℕ)) (S C : Multiset ℕ), Multiset.card L = N →
      L.map Prod.fst = S → L.map Prod.snd = C → Submod f S C →
      sortedPairSum f S C ≤ pairSum f L ∧ (NoInv L → pairSum f L = sortedPairSum f S C) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro L S C hN hS hC hsub
  rcases Multiset.empty_or_exists_mem L with h0 | ⟨x, hx⟩
  · subst h0; subst hS; subst hC
    simp [sortedPairSum, pairSum]
  have hSne : S ≠ 0 := by
    rintro rfl
    have := Multiset.mem_map_of_mem Prod.fst hx
    rw [hS] at this; simp at this
  have hCne : C ≠ 0 := by
    rintro rfl
    have := Multiset.mem_map_of_mem Prod.snd hx
    rw [hC] at this; simp at this
  obtain ⟨a, ha, hamax⟩ := exists_max_mem S hSne
  obtain ⟨c, hc, hcmax⟩ := exists_max_mem C hCne
  have hsplit := sortedPairSum_of_max f S C a c ha hamax hc hcmax
  -- the case where `(a, c) ∈ L'`, for any `L'` with the same marginals and card
  have key : ∀ L' : Multiset (ℕ × ℕ), Multiset.card L' = N → L'.map Prod.fst = S →
      L'.map Prod.snd = C → (a, c) ∈ L' →
      sortedPairSum f S C ≤ pairSum f L' ∧ (NoInv L' → pairSum f L' = sortedPairSum f S C) := by
    intro L' hN' hS' hC' hmem
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hmem
    have hRS : R.map Prod.fst = S.erase a := by
      rw [← hS', Multiset.map_cons, Multiset.erase_cons_head]
    have hRC : R.map Prod.snd = C.erase c := by
      rw [← hC', Multiset.map_cons, Multiset.erase_cons_head]
    have hRN : Multiset.card R < N := by rw [← hN', Multiset.card_cons]; omega
    have hsubR : Submod f (S.erase a) (C.erase c) := fun a1 h1 a2 h2 c1 h3 c2 h4 =>
      hsub a1 (Multiset.mem_of_mem_erase h1) a2 (Multiset.mem_of_mem_erase h2) c1
        (Multiset.mem_of_mem_erase h3) c2 (Multiset.mem_of_mem_erase h4)
    obtain ⟨h1, h2⟩ := ih _ hRN R _ _ rfl hRS hRC hsubR
    rw [pairSum_cons, hsplit]
    refine ⟨by linarith, fun hni => ?_⟩
    rw [h2 (fun p hp q hq => hni p (Multiset.mem_cons_of_mem hp) q (Multiset.mem_cons_of_mem hq))]
  by_cases hmem : (a, c) ∈ L
  · exact key L hN hS hC hmem
  · obtain ⟨c', hc', a', ha'⟩ := exists_pair_max L S C hS hC a c ha hc
    have hc'C : c' ∈ C := hC ▸ Multiset.mem_map.mpr ⟨_, hc', rfl⟩
    have ha'S : a' ∈ S := hS ▸ Multiset.mem_map.mpr ⟨_, ha', rfl⟩
    have hcc : c' < c := lt_of_le_of_ne (hcmax c' hc'C) (fun h => hmem (h ▸ hc'))
    have haa : a' < a := lt_of_le_of_ne (hamax a' ha'S) (fun h => hmem (h ▸ ha'))
    have hne : (a, c') ≠ (a', c) := fun h => by simp at h; omega
    obtain ⟨L1, rfl⟩ := Multiset.exists_cons_of_mem hc'
    have ha'1 : (a', c) ∈ L1 := (Multiset.mem_cons.mp ha').resolve_left (fun h => hne h.symm)
    obtain ⟨L0, rfl⟩ := Multiset.exists_cons_of_mem ha'1
    set L' := (a, c) ::ₘ (a', c') ::ₘ L0 with hL'
    have hS' : L'.map Prod.fst = S := by rw [← hS]; simp [hL']
    have hC' : L'.map Prod.snd = C := by rw [← hC]; simp [hL', Multiset.cons_swap]
    have hN' : Multiset.card L' = N := by rw [← hN]; simp [hL']
    obtain ⟨h1, -⟩ := key L' hN' hS' hC' (Multiset.mem_cons_self _ _)
    have hlt : pairSum f L' < pairSum f ((a, c') ::ₘ (a', c) ::ₘ L0) := by
      simp only [hL', pairSum_cons]
      have := hsub a ha a' ha'S c hc c' hc'C haa hcc
      linarith
    refine ⟨by linarith, fun hni => ?_⟩
    exfalso
    have := hni (a, c') (Multiset.mem_cons_self _ _) (a', c) (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_self _ _)) haa
    simp at this; omega

/-- The rearrangement theorem: for `L` with marginals `S, C` and `f` strictly submodular on them, the sorted
pairing is a lower bound, with equality exactly when `L` has no strict inversion. -/
theorem rearrangement (f : ℕ → ℕ → ℝ) (L : Multiset (ℕ × ℕ)) (S C : Multiset ℕ)
    (hS : L.map Prod.fst = S) (hC : L.map Prod.snd = C) (hsub : Submod f S C) :
    sortedPairSum f S C ≤ pairSum f L ∧ (pairSum f L = sortedPairSum f S C ↔ NoInv L) := by
  obtain ⟨h1, h2⟩ := le_pairSum_and_eq f _ L S C rfl hS hC hsub
  refine ⟨h1, fun heq => ?_, h2⟩
  intro p hp q hq hlt
  by_contra hgt
  rw [not_le] at hgt
  have hpq : p ≠ q := fun h => by subst h; omega
  obtain ⟨L1, rfl⟩ := Multiset.exists_cons_of_mem hp
  have hq1 : q ∈ L1 := (Multiset.mem_cons.mp hq).resolve_left (fun h => hpq h.symm)
  obtain ⟨L0, rfl⟩ := Multiset.exists_cons_of_mem hq1
  set L' := (p.1, q.2) ::ₘ (q.1, p.2) ::ₘ L0 with hL'
  have hS' : L'.map Prod.fst = S := by rw [← hS]; simp [hL']
  have hC' : L'.map Prod.snd = C := by rw [← hC]; simp [hL', Multiset.cons_swap]
  obtain ⟨h1', -⟩ := le_pairSum_and_eq f _ L' S C rfl hS' hC' hsub
  have hpS : p.1 ∈ S := hS ▸ Multiset.mem_map.mpr ⟨p, Multiset.mem_cons_self _ _, rfl⟩
  have hqS : q.1 ∈ S := hS ▸ Multiset.mem_map.mpr ⟨q, Multiset.mem_cons_of_mem
    (Multiset.mem_cons_self _ _), rfl⟩
  have hpC : p.2 ∈ C := hC ▸ Multiset.mem_map.mpr ⟨p, Multiset.mem_cons_self _ _, rfl⟩
  have hqC : q.2 ∈ C := hC ▸ Multiset.mem_map.mpr ⟨q, Multiset.mem_cons_of_mem
    (Multiset.mem_cons_self _ _), rfl⟩
  have := hsub p.1 hpS q.1 hqS q.2 hqC p.2 hpC hlt hgt
  have hlt' : pairSum f L' < pairSum f (p ::ₘ q ::ₘ L0) := by
    simp only [hL', pairSum_cons]; linarith
  linarith

end LeanProofs.GreedyTree
