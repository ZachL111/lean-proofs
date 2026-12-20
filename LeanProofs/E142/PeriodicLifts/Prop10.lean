import LeanProofs.E142.PeriodicLifts.Prop10Exc
import Mathlib.Tactic.NormNum.Prime

/-!
# periodic-lifts, Proposition 10 (prop:thin, page 11)

`ThinHyp k D γ` at `(k, D, γ) = (7,4,2/3), (11,8,4/5), (13,8,2/3), (15,8,4/7)`.

The proof is the paper's. For a partition into `r ≥ 2` blocks with `s ≥ 2`:
1. `t = r - s ≥ 1` (`finrank_lt_card`, with the prime `p = 7` or `11`);
2. fewer than `s` blocks have total size `≤ D` (`sum_card_le_of_card_lt`), hence
   `(s-1) ⌈(k-D)/(t+1)⌉ ≤ D` (`ceil_bound`);
3. a finite table (checked by `decide`) shows `(s-1)/(r-1) ≤ γ` for every `r ≤ k`, `2 ≤ s < r` with that bound,
   except `(k, r, s) = (15, 4, 3)`, i.e. `(t, r) = (1, 4)` as in the paper;
4. in the exception two distinct blocks have four elements, and a nonzero element of the space supported on
   them makes their ninth-difference vectors proportional, which the kernel check of `Prop10Data.lean` excludes.

`verify.py` checks the table for `1 ≤ t ≤ k - D - 1` and `r ≤ t + 1 + ⌊D/⌈(k-D)/(t+1)⌉⌋`; the table here covers
all `r ≤ k`, `2 ≤ s < r` (a superset), so the paper's bound `t ≤ k - D - 1` is not needed.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset P10Data

/-! ### Assembly -/

theorem thinHyp_of_table {k D p num den : ℕ} (hp : p.Prime) (hDp : D + 2 ≤ p) (hpk : p ≤ k)
    (hden : 0 < den) (E : ℕ → ℕ → Prop)
    (htab : ∀ r < k + 1, ∀ s < r, 2 ≤ s → (s - 1) * ((k - D + (r - s)) / (r - s + 1)) ≤ D →
      (s - 1) * den ≤ num * (r - 1) ∨ E r s)
    (hE : ∀ π : Finpartition (univ : Finset (Fin k)), Module.finrank ℚ (blockSpace k D π) < π.parts.card →
      E π.parts.card (Module.finrank ℚ (blockSpace k D π)) → False) :
    ThinHyp k D ((num : ℝ) / den) := by
  intro π hr hs
  set r := π.parts.card with hrdef
  set s := Module.finrank ℚ (blockSpace k D π) with hsdef
  have hsr : s < r := finrank_lt_card hp hDp hpk π hr
  have hrk : r ≤ k := by
    have := π.card_parts_le_card; rwa [card_univ, Fintype.card_fin] at this
  have hceil := ceil_bound π.parts Finset.card (k := k) (D := D) (s := s)
    (by rw [π.sum_card_parts, card_univ, Fintype.card_fin]) (by omega) hsr
    (fun Q hQ hQc => sum_card_le_of_card_lt π Q hQ hQc) (by omega)
  rcases htab r (by omega) s hsr hs hceil with h | h
  · have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    rw [div_le_div_iff₀ hr1 (by exact_mod_cast hden)]
    have h' : (((s - 1) * den : ℕ) : ℝ) ≤ ((num * (r - 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [show 1 ≤ s by omega, show 1 ≤ r by omega] at h'
    linarith
  · exact (hE π hsr h).elim

theorem thinHyp_7_4 : ThinHyp 7 4 (2 / 3) := by
  have := thinHyp_of_table (k := 7) (D := 4) (p := 7) (num := 2) (den := 3) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (fun _ _ => False) (by decide) (fun _ _ h => h)
  simpa using this

theorem thinHyp_11_8 : ThinHyp 11 8 (4 / 5) := by
  have := thinHyp_of_table (k := 11) (D := 8) (p := 11) (num := 4) (den := 5) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (fun _ _ => False) (by decide) (fun _ _ h => h)
  simpa using this

theorem thinHyp_13_8 : ThinHyp 13 8 (2 / 3) := by
  have := thinHyp_of_table (k := 13) (D := 8) (p := 11) (num := 2) (den := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ _ => False) (by decide) (fun _ _ h => h)
  simpa using this

/-- The table at `(15, 8)`; the exception `(r, s) = (4, 3)` is written `100 r + s = 403` (a conjunction makes the
instance search for `decide` fail). -/
theorem table_15_8 : ∀ r < 15 + 1, ∀ s < r, 2 ≤ s → (s - 1) * ((15 - 8 + (r - s)) / (r - s + 1)) ≤ 8 →
    (s - 1) * 7 ≤ 4 * (r - 1) ∨ r * 100 + s = 403 := by decide

theorem thinHyp_15_8 : ThinHyp 15 8 (4 / 7) := by
  have := thinHyp_of_table (k := 15) (D := 8) (p := 11) (num := 4) (den := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun r s => r * 100 + s = 403) table_15_8
    (fun π hlt h => no_exception π (by beta_reduce at h; omega) (by beta_reduce at h; omega))
  simpa using this

/-- **Proposition 10** (prop:thin). -/
theorem proposition_10 : Proposition_10 :=
  ⟨thinHyp_7_4, thinHyp_11_8, thinHyp_13_8, thinHyp_15_8⟩

end LeanProofs.E142.PeriodicLifts
