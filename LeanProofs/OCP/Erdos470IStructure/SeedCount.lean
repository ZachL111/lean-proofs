import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The 28-choice count in the proof of Lemma 3 of `erdos470-i/structure`

Proof of Lemma 3, first paragraph after the definition of eligibility: for `B ≤ x ≤ U/2`, write
`x - p b = q a + v` with `0 ≤ v < q` for the `28` values `b ∈ [0, 28] \ {2}`. The remainders `v` are distinct
and each quotient `a` occurs at most twice (`q < 2p`), so at most `9 + 18 = 27` choices meet one of the nine
holes of `𝒟(h)` in `[0, S]`, and one choice puts `b, a, v` all in `𝒟(h)`.

`seed_choice` is this argument for an arbitrary finite set `D` whose elements cover `[0, S]` except a set `H`
of at most nine holes.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset

/-- If `b₁ ≤ b₂` and `x - p b₁ ≡ x - p b₂ (mod q)` with `p` prime to `q` and `b₂ - b₁ < q`, then `b₁ = b₂`. -/
theorem seed_rem_inj {p q x b₁ b₂ : ℕ} (hcop : Nat.Coprime p q) (h12 : b₁ ≤ b₂) (hlt : b₂ - b₁ < q)
    (hx : p * b₂ ≤ x) (heq : (x - p * b₁) % q = (x - p * b₂) % q) : b₁ = b₂ := by
  have hsplit : x - p * b₁ = (x - p * b₂) + p * (b₂ - b₁) := by
    rw [Nat.mul_sub]
    have : p * b₁ ≤ p * b₂ := Nat.mul_le_mul_left p h12
    omega
  rw [hsplit] at heq
  have hmod : (x - p * b₂) + p * (b₂ - b₁) ≡ (x - p * b₂) + 0 [MOD q] := by
    simpa [Nat.ModEq] using heq
  have h0 : p * (b₂ - b₁) ≡ 0 [MOD q] := Nat.ModEq.add_left_cancel' _ hmod
  have hdvd : q ∣ p * (b₂ - b₁) := (Nat.modEq_zero_iff_dvd).1 h0
  have hdvd' : q ∣ b₂ - b₁ := (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd)
  have := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
  omega

/-- A finite set of naturals any two of which differ by at most one has at most two elements. -/
theorem seed_card_le_two {F : Finset ℕ} (h : ∀ b₁ ∈ F, ∀ b₂ ∈ F, b₁ ≤ b₂ → b₂ ≤ b₁ + 1) : F.card ≤ 2 := by
  rcases F.eq_empty_or_nonempty with hF | hF
  · simp [hF]
  · have hsub : F ⊆ {F.min' hF, F.min' hF + 1} := by
      intro b hb
      have h1 := F.min'_le b hb
      have h2 := h _ (F.min'_mem hF) b hb h1
      rw [mem_insert, mem_singleton]
      omega
    calc F.card ≤ ({F.min' hF, F.min' hF + 1} : Finset ℕ).card := card_le_card hsub
      _ ≤ 2 := card_le_two

/-- The 28-choice count. `D` covers `[0, S]` except at most nine holes `H`, and contains every `b ≤ 28`
other than `2`; `p < q < 2p` are coprime, `28 < p`, `q ≤ S`, `28 p ≤ B`. Then every `x` with `B ≤ x` and
`2x ≤ U = S(1 + p + q)` is `v + p b + q a` with `b, a, v ∈ D`. -/
theorem seed_choice {D H : Finset ℕ} {S p q B x : ℕ}
    (hD : ∀ y, y ≤ S → y ∉ H → y ∈ D) (hH : H.card ≤ 9) (hsmall : ∀ b, b ≤ 28 → b ≠ 2 → b ∈ D)
    (hcop : Nat.Coprime p q) (hp : 28 < p) (hpq : p < q) (hq2 : q < 2 * p) (hqS : q ≤ S)
    (hB : 28 * p ≤ B) (hx : B ≤ x) (hxU : 2 * x ≤ S * (1 + p + q)) :
    ∃ b ∈ D, ∃ a ∈ D, ∃ v ∈ D, x = v + p * b + q * a := by
  set T : Finset ℕ := (range 29).erase 2 with hT
  have hTcard : T.card = 28 := by rw [hT]; decide
  have hTle : ∀ b ∈ T, b ≤ 28 ∧ b ≠ 2 := by
    intro b hb
    rw [hT, mem_erase, mem_range] at hb
    exact ⟨by omega, hb.1⟩
  have hq0 : 0 < q := by omega
  have hpb : ∀ b ∈ T, p * b ≤ x := by
    intro b hb
    have := Nat.mul_le_mul_left p (hTle b hb).1
    omega
  have hxq : x ≤ S * q := by
    have : S * (1 + p + q) ≤ S * (2 * q) := Nat.mul_le_mul_left S (by omega)
    nlinarith
  have haS : ∀ b, (x - p * b) / q ≤ S := by
    intro b
    apply Nat.div_le_of_le_mul
    calc x - p * b ≤ x := Nat.sub_le _ _
      _ ≤ S * q := hxq
      _ = q * S := mul_comm _ _
  have hvS : ∀ b, (x - p * b) % q ≤ S := fun b => le_trans (Nat.mod_lt _ hq0).le hqS
  by_contra hall
  push Not at hall
  -- every choice meets a hole
  have hbad : ∀ b ∈ T, (x - p * b) / q ∈ H ∨ (x - p * b) % q ∈ H := by
    intro b hb
    by_contra hc
    push Not at hc
    have hbD := hsmall b (hTle b hb).1 (hTle b hb).2
    have haD := hD _ (haS b) hc.1
    have hvD := hD _ (hvS b) hc.2
    apply hall b hbD _ haD _ hvD
    have h1 := Nat.div_add_mod (x - p * b) q
    have h2 := hpb b hb
    omega
  have hsub : T ⊆ T.filter (fun b => (x - p * b) % q ∈ H) ∪ T.filter (fun b => (x - p * b) / q ∈ H) := by
    intro b hb
    rcases hbad b hb with h | h
    · exact mem_union_right _ (mem_filter.2 ⟨hb, h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hb, h⟩)
  -- the remainders are distinct
  have hV : (T.filter (fun b => (x - p * b) % q ∈ H)).card ≤ H.card := by
    apply card_le_card_of_injOn (fun b => (x - p * b) % q)
    · intro b hb
      exact (mem_filter.1 hb).2
    · intro b₁ hb₁ b₂ hb₂ heq
      have hb₁' := hTle b₁ (mem_filter.1 hb₁).1
      have hb₂' := hTle b₂ (mem_filter.1 hb₂).1
      simp only at heq
      rcases le_total b₁ b₂ with h12 | h21
      · exact seed_rem_inj hcop h12 (by omega) (hpb b₂ (mem_filter.1 hb₂).1) heq
      · exact (seed_rem_inj hcop h21 (by omega) (hpb b₁ (mem_filter.1 hb₁).1) heq.symm).symm
  -- each quotient occurs at most twice
  have hA : (T.filter (fun b => (x - p * b) / q ∈ H)).card ≤ 2 * H.card := by
    apply card_le_mul_card_image_of_maps_to (f := fun b => (x - p * b) / q)
    · intro b hb
      exact (mem_filter.1 hb).2
    · intro η _
      apply seed_card_le_two
      intro b₁ hb₁ b₂ hb₂ h12
      simp only [mem_filter] at hb₁ hb₂
      have e₁ := hb₁.2
      have e₂ := hb₂.2
      have hx₂ := hpb b₂ hb₂.1.1
      by_contra hc
      have h2 : p * 2 ≤ p * (b₂ - b₁) := Nat.mul_le_mul_left p (by omega)
      have hsplit : x - p * b₁ = (x - p * b₂) + p * (b₂ - b₁) := by
        rw [Nat.mul_sub]
        have : p * b₁ ≤ p * b₂ := Nat.mul_le_mul_left p h12
        omega
      have l1 := Nat.div_add_mod (x - p * b₁) q
      have l2 := Nat.div_add_mod (x - p * b₂) q
      have l3 := Nat.mod_lt (x - p * b₁) hq0
      rw [e₁] at l1
      rw [e₂] at l2
      omega
  have := card_le_card hsub
  have := card_union_le (T.filter (fun b => (x - p * b) % q ∈ H)) (T.filter (fun b => (x - p * b) / q ∈ H))
  omega

end LeanProofs.OCP.Erdos470IStructure
