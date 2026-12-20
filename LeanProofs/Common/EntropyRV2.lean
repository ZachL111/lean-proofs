import LeanProofs.Common.EntropyRV

/-!
# Entropy of random variables: submodularity and the counting bound

Continuation of `EntropyRV.lean`: submodularity `ent_submod`, subadditivity `ent_pair_le`, conditioning reduces
entropy `cent_le_cent`, and the counting bound `cent_le_of_count`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Entropy

section RV2

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
variable {β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma pr_pair_swap (X : Ω → β) (Y : Ω → γ) (x : β) (y : γ) :
    pr P (fun ω => (X ω, Y ω)) (x, y) = pr P (fun ω => (Y ω, X ω)) (y, x) := by
  unfold pr
  exact sum_congr (by ext ω; simp [Prod.ext_iff, and_comm]) fun _ _ => rfl

lemma sum_pr_pair' (X : Ω → β) (Y : Ω → γ) (x : β) :
    ∑ y ∈ univ.image Y, pr P (fun ω => (X ω, Y ω)) (x, y) = pr P X x := by
  simp_rw [pr_pair_swap X Y x]
  exact sum_pr_pair Y X x

lemma pos_of_pair_pos (hP : IsLaw P) (X : Ω → β) {ω : Ω} (hω : 0 < P ω) : 0 < pr P X (X ω) :=
  pr_pos hP X hω

/-- Submodularity: `H(X,Y,Z) + H(Y) ≤ H(X,Y) + H(Y,Z)`. -/
theorem ent_submod (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) (Z : Ω → δ) :
    ent P (fun ω => (X ω, Y ω, Z ω)) + ent P Y ≤
      ent P (fun ω => (X ω, Y ω)) + ent P (fun ω => (Y ω, Z ω)) := by
  obtain ⟨g, hgdef⟩ : ∃ g : β × γ × δ → ℝ, g = fun t =>
      pr P (fun ω => (X ω, Y ω)) (t.1, t.2.1) * pr P (fun ω => (Y ω, Z ω)) t.2 / pr P Y t.2.1 :=
    ⟨_, rfl⟩
  have hg : ∀ t, g t =
      pr P (fun ω => (X ω, Y ω)) (t.1, t.2.1) * pr P (fun ω => (Y ω, Z ω)) t.2 / pr P Y t.2.1 :=
    fun t => by rw [hgdef]
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    rw [hg]; exact div_nonneg (mul_nonneg (pr_nonneg hP _ _) (pr_nonneg hP _ _)) (pr_nonneg hP _ _)
  have hgpos : ∀ ω, 0 < P ω → 0 < g (X ω, Y ω, Z ω) := fun ω hω => by
    rw [hg]
    exact div_pos (mul_pos (pr_pos hP (fun ω => (X ω, Y ω)) hω) (pr_pos hP (fun ω => (Y ω, Z ω)) hω))
      (pr_pos hP Y hω)
  have hsum : ∑ t ∈ (univ.image X) ×ˢ ((univ.image Y) ×ˢ (univ.image Z)), g t ≤ 1 := by
    rw [sum_product, sum_comm, sum_product]
    have : ∀ y ∈ univ.image Y, ∑ z ∈ univ.image Z, ∑ x ∈ univ.image X, g (x, y, z) =
        pr P Y y := by
      intro y _
      simp only [hg]
      have h1 : ∀ z, ∑ x ∈ univ.image X, pr P (fun ω => (X ω, Y ω)) (x, y) *
          pr P (fun ω => (Y ω, Z ω)) (y, z) / pr P Y y =
          pr P Y y * pr P (fun ω => (Y ω, Z ω)) (y, z) / pr P Y y := by
        intro z
        rw [← sum_div, ← sum_mul, sum_pr_pair X Y y]
      simp only [h1]
      rcases (pr_nonneg hP Y y).lt_or_eq with hy | hy
      · simp only [mul_div_cancel_left₀ _ hy.ne']
        exact sum_pr_pair' Y Z y
      · rw [← hy]; simp
    rw [sum_congr rfl this, sum_pr hP Y]
  have hmem : ∀ ω, (X ω, Y ω, Z ω) ∈ (univ.image X) ×ˢ ((univ.image Y) ×ˢ (univ.image Z)) := by
    intro ω; simp only [mem_product, mem_image, mem_univ, true_and]; exact ⟨⟨ω, rfl⟩, ⟨ω, rfl⟩, ⟨ω, rfl⟩⟩
  have hle : ent P (fun ω => (X ω, Y ω, Z ω)) ≤ ∑ ω, P ω * -Real.log (g (X ω, Y ω, Z ω)) :=
    ent_le_of_gibbs' hP (fun ω => (X ω, Y ω, Z ω)) g hg0 hgpos _ hmem hsum
  have hrhs : ∑ ω, P ω * -Real.log (g (X ω, Y ω, Z ω)) =
      ent P (fun ω => (X ω, Y ω)) + ent P (fun ω => (Y ω, Z ω)) - ent P Y := by
    unfold ent
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP.1 ω).lt_or_eq with hω | hω
    · rw [hg]
      have h1 := pr_pos hP (fun ω => (X ω, Y ω)) hω
      have h2 := pr_pos hP (fun ω => (Y ω, Z ω)) hω
      have h3 := pr_pos hP Y hω
      simp only at h1 h2 h3 ⊢
      rw [Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
    · rw [← hω]; ring
  linarith

/-- Subadditivity: `H(X,Y) ≤ H(X) + H(Y)`. -/
theorem ent_pair_le (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) :
    ent P (fun ω => (X ω, Y ω)) ≤ ent P X + ent P Y := by
  have h := ent_submod hP X (fun _ => ()) Y
  have e1 : ent P (fun ω => (X ω, (), Y ω)) = ent P (fun ω => (X ω, Y ω)) :=
    ent_congr hP _ _ fun a b => by simp [Prod.ext_iff]
  have e2 : ent P (fun ω => (X ω, ())) = ent P X := ent_congr hP _ _ fun a b => by simp [Prod.ext_iff]
  have e3 : ent P (fun ω => ((), Y ω)) = ent P Y := ent_congr hP _ _ fun a b => by simp [Prod.ext_iff]
  have e4 : ent P (fun _ : Ω => ()) = 0 := by
    unfold ent pr; simp [hP.2]
  rw [e1, e2, e3, e4] at h
  linarith

/-- Conditioning reduces entropy: `H(X | Y,Z) ≤ H(X | Y)`. -/
theorem cent_le_cent (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) (Z : Ω → δ) :
    cent P X (fun ω => (Y ω, Z ω)) ≤ cent P X Y := by
  unfold cent
  have := ent_submod hP X Y Z
  linarith

/-- The counting bound: if, given `Y = y`, `X` takes (with positive probability) only values in a set of at
most `N(y)` elements, then `H(X | Y) ≤ E log N(Y)`. -/
theorem cent_le_of_count (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) (N : γ → ℝ) (S : γ → Finset β)
    (hS : ∀ y, ((S y).card : ℝ) ≤ N y) (hmem : ∀ ω, 0 < P ω → X ω ∈ S (Y ω)) :
    cent P X Y ≤ ∑ ω, P ω * Real.log (N (Y ω)) := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : β × γ → ℝ,
      g = fun t => if t.1 ∈ S t.2 then pr P Y t.2 / N t.2 else 0 := ⟨_, rfl⟩
  have hg : ∀ t, g t = if t.1 ∈ S t.2 then pr P Y t.2 / N t.2 else 0 := fun t => by rw [hgdef]
  have hNpos : ∀ y x, x ∈ S y → 0 < N y := fun y x hx =>
    lt_of_lt_of_le (by exact_mod_cast card_pos.2 ⟨x, hx⟩) (hS y)
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t; rw [hg]; split_ifs with h
    · exact div_nonneg (pr_nonneg hP _ _) (hNpos _ _ h).le
    · exact le_rfl
  have hgpos : ∀ ω, 0 < P ω → 0 < g (X ω, Y ω) := by
    intro ω hω; rw [hg, if_pos (hmem ω hω)]
    exact div_pos (pr_pos hP Y hω) (hNpos _ _ (hmem ω hω))
  have hsum : ∑ t ∈ (univ.image X) ×ˢ (univ.image Y), g t ≤ 1 := by
    rw [sum_product_right]
    refine le_trans (sum_le_sum fun y _ => ?_) (le_of_eq (sum_pr hP Y))
    simp only [hg]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (((univ.image X).filter fun x => x ∈ S y).card) with h0 | hpos
    · rw [h0]; simp [pr_nonneg hP]
    · obtain ⟨x, hx⟩ := card_pos.1 hpos
      have hN := hNpos y x (mem_filter.1 hx).2
      have hc : (((univ.image X).filter fun x => x ∈ S y).card : ℝ) ≤ N y := by
        refine le_trans ?_ (hS y)
        exact_mod_cast card_le_card (fun z hz => (mem_filter.1 hz).2)
      calc _ ≤ N y * (pr P Y y / N y) :=
            mul_le_mul_of_nonneg_right hc (div_nonneg (pr_nonneg hP _ _) hN.le)
        _ = pr P Y y := by field_simp
  have hmem' : ∀ ω, (X ω, Y ω) ∈ (univ.image X) ×ˢ (univ.image Y) := by
    intro ω; simp only [mem_product, mem_image, mem_univ, true_and]; exact ⟨⟨ω, rfl⟩, ⟨ω, rfl⟩⟩
  have hle : ent P (fun ω => (X ω, Y ω)) ≤ ∑ ω, P ω * -Real.log (g (X ω, Y ω)) :=
    ent_le_of_gibbs' hP (fun ω => (X ω, Y ω)) g hg0 hgpos _ hmem' hsum
  have hrhs : ∑ ω, P ω * -Real.log (g (X ω, Y ω)) =
      ent P Y + ∑ ω, P ω * Real.log (N (Y ω)) := by
    unfold ent
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP.1 ω).lt_or_eq with hω | hω
    · rw [hg, if_pos (hmem ω hω)]
      rw [Real.log_div (pr_pos hP Y hω).ne' (hNpos _ _ (hmem ω hω)).ne']
      ring
    · rw [← hω]; ring
  unfold cent
  linarith

end RV2

end LeanProofs.Entropy
