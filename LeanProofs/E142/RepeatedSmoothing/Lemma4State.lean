import LeanProofs.E142.RepeatedSmoothing.Lemma4FineChoice
import LeanProofs.E142.RepeatedSmoothing.Lemma4Energy

/-!
# repeated-smoothing, Lemma 4: the real objects of a state, and the induction along a run

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 383-390 and table (12).

`AState` is a state `(f, q, β, a, V)` of the proof of Lemma 4 together with the budget `m`, the index `ι`
and the number of host changes. All hosts of the proof are dilates of the input host, so the frequency set
`Γ` is a parameter and only the radius is part of the state. `AState.shadow` is the scalar state of
`Lemma4ScalarModel.lean`, with `v = log(β‖f*q‖₂²)`.

`AInv` is what the proof carries: the standing hypotheses of Section 2 at the current state, invariant
(11) (`β‖f*θ‖₂² ≤ β_in‖f_in*θ‖₂²` for every density `θ`; the right side is the functional `E₀`), and the
radius of the current host between `ρ_in (ω/2)^host` and `ρ_in` ("Each change of host costs at most a factor
`2/ω` in inverse radius and no rank", line 562).

`l4_induct` is the induction: given the scalar facts for every run of the model (from `lemma4_scalar`), a
provider of the next real state for both alternatives of table (12) at every moment (the analysis of one
step), and what the two exits give, the conclusion holds. Its proof follows a run of the model with a real
state attached to its last scalar state; the rule of each part picks the moment and the side.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.IterScalar

/-- The real objects of a state of the proof of Lemma 4: scale `β`, cap `a`, function `f`, radius `ρ` of the
current host `V(Γ, ρ)`, density `q`, budget `m`, support index, number of host changes so far. -/
structure AState (G : Type) where
  β : ℝ
  a : ℝ
  f : G → ℝ
  ρ : ℝ
  q : G → ℝ
  m : ℝ
  idx : ℕ
  host : ℕ

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The log energy `v = log(β‖f*q‖₂²)`. -/
noncomputable def AState.v (S : AState G) : ℝ := Real.log (S.β * l2sq (conv S.f S.q))

/-- The scalar shadow of a state. -/
noncomputable def AState.shadow (S : AState G) : L4State := ⟨S.a, S.v, S.m, S.idx, S.host⟩

/-- What the proof of Lemma 4 carries at every state. `E₀ θ` stands for `β_in‖f_in*θ‖₂²`. -/
structure AInv (L : ℝ) (Γ : Finset (AddChar G ℂ)) (E₀ : (G → ℝ) → ℝ) (ρ₀ : ℝ) (S : AState G) : Prop where
  β_pos : 0 < S.β
  β_le : S.β ≤ 1
  subd : IsSubdensity S.f
  cap : ∀ x, S.β * S.f x ≤ Real.exp S.a
  pres : IsBohrPresentation Γ S.ρ
  reg : IsRegular Γ S.ρ
  dens : IsDensity S.q
  cost : HasPointCost S.q Γ S.ρ L S.m S.idx
  inv11 : ∀ θ : G → ℝ, IsDensity θ → S.β * l2sq (conv S.f θ) ≤ E₀ θ
  ρ_le : S.ρ ≤ ρ₀
  ρ_ge : ρ₀ * (omega Γ.card L / 2) ^ S.host ≤ S.ρ

/-- **The induction along a run.** `Inv` is the invariant of the real states, `Good` the scalar facts that
hold at the end of every run of the model, `Kn` a bound for the length of every run, `Q` the conclusion.
* `hsc`: every run from `s0` (Part 1, then Part 2) has at most `Kn` steps, ends in a `Good` state with
  `m ≥ 1`, `a > 0`, and a non-exit state reached in Part 2 (or with `t/a ≤ G/2`) has a `Fine` step for
  every outcome of the sift;
* `hstep`: at a real state with `t > T` the analysis returns the shell and sift data and, for every moment
  and every admissible budget, a real state for each alternative of table (12);
* `hexit1`, `hexit2`: the two exits give `Q`. -/
theorem l4_induct {P : L4Par} (hC : L4Cond P) {Inv : AState G → Prop} {Good : L4State → Prop}
    {Q : Prop} {Kn : ℝ} {s0 : L4State}
    (hsc : ∀ (n1 n2 : ℕ) (s1 s : L4State), Run (Coarse P) n1 s0 s1 →
      (n2 = 0 ∨ s1.t ≤ P.G / 2 * s1.a) → Run (Fine P) n2 s1 s →
      (n1 : ℝ) + n2 ≤ Kn ∧ Good s ∧ 1 ≤ s.m ∧ 0 < s.a ∧
      (P.T < s.t → ¬ (s.a / 2 ≤ s.v ∧ s.m ≤ P.η * s.a / 100) → ∀ _ : SiftData P.C9 P.Cw s,
        (1 ≤ n2 ∨ s.t ≤ P.G / 2 * s.a) → ∃ s', Fine P s s'))
    (hstep : ∀ S : AState G, Inv S → Good S.shadow → P.T < S.shadow.t →
      ∃ d : SiftData P.C9 P.Cw S.shadow, ∀ p : ℕ, 1 ≤ p →
        (∀ m', d.mX p ≤ m' → ∃ S' : AState G, Inv S' ∧ S'.shadow = d.stX p m') ∧
        (∀ m', d.mY p ≤ m' → ∃ S' : AState G, Inv S' ∧ S'.shadow = d.stY p m'))
    (hexit1 : ∀ S : AState G, Inv S → Good S.shadow → S.shadow.t ≤ P.T → Q)
    (hexit2 : ∀ S : AState G, Inv S → Good S.shadow → S.shadow.a / 2 ≤ S.shadow.v →
      S.shadow.m ≤ P.η * S.shadow.a / 100 → Q)
    (S0 : AState G) (h0 : Inv S0) (hs0 : S0.shadow = s0) : Q := by
  have key : ∀ k : ℕ, ∀ (n1 n2 : ℕ) (s1 : L4State) (S : AState G), Inv S →
      Run (Coarse P) n1 s0 s1 → (n2 = 0 ∨ s1.t ≤ P.G / 2 * s1.a) → Run (Fine P) n2 s1 S.shadow →
      Kn < (n1 : ℝ) + n2 + k → Q := by
    intro k
    induction k with
    | zero =>
      intro n1 n2 s1 S _ r1 hsw r2 hk
      have := (hsc n1 n2 s1 S.shadow r1 hsw r2).1
      simp at hk; linarith
    | succ k ih =>
      intro n1 n2 s1 S hS r1 hsw r2 hk
      obtain ⟨_, hgood, hm1, ha0, hprog⟩ := hsc n1 n2 s1 S.shadow r1 hsw r2
      by_cases hT : S.shadow.t ≤ P.T
      · exact hexit1 S hS hgood hT
      rw [not_le] at hT
      by_cases hE2 : S.shadow.a / 2 ≤ S.shadow.v ∧ S.shadow.m ≤ P.η * S.shadow.a / 100
      · exact hexit2 S hS hgood hE2.1 hE2.2
      obtain ⟨d, hd⟩ := hstep S hS hgood hT
      by_cases hpart : n2 = 0 ∧ P.G / 2 * S.shadow.a < S.shadow.t
      · -- Part 1
        obtain ⟨hn2, hG⟩ := hpart
        subst hn2
        have hs1 : S.shadow = s1 := r2.zero_eq
        have ht0 : 0 < S.shadow.t := lt_of_lt_of_le (by linarith [hC.T_ge]) hT.le
        have hp1 : 1 ≤ pCoarse P S.shadow := by
          unfold pCoarse
          rw [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero.symm, Nat.ceil_pos]
          have := hC.ξ_pos
          positivity
        have hk' : Kn < ((n1 + 1 : ℕ) : ℝ) + (0 : ℕ) + k := by push_cast at hk ⊢; linarith
        by_cases hY : S.shadow.a - d.vY (pCoarse P S.shadow) ≤ (1 - P.ξ) * S.shadow.t
        · have hc := Coarse.Y S.shadow d hT hG hY
          obtain ⟨S', hS', hsh⟩ := (hd _ hp1).2 _ (le_max_right S.shadow.m _)
          rw [← hsh, hs1] at hc
          exact ih (n1 + 1) 0 S'.shadow S' hS' (Run.tail r1 hc) (Or.inl rfl) (Run.refl _) hk'
        · have hc := Coarse.X S.shadow d hT hG hY
          obtain ⟨S', hS', hsh⟩ := (hd _ hp1).1 _ (le_max_right S.shadow.m _)
          rw [← hsh, hs1] at hc
          exact ih (n1 + 1) 0 S'.shadow S' hS' (Run.tail r1 hc) (Or.inl rfl) (Run.refl _) hk'
      · -- Part 2
        have hcase : 1 ≤ n2 ∨ S.shadow.t ≤ P.G / 2 * S.shadow.a := by
          by_contra hno
          rw [not_or, not_le, not_le] at hno
          exact hpart ⟨by omega, hno.2⟩
        obtain ⟨s', hfine⟩ := hprog hT hE2 d hcase
        obtain ⟨_, hG, hE⟩ := hfine.source
        obtain ⟨p, hp, hpm, h14⟩ := fine_choice hC ha0 hT hG hE d
        have hsw' : n2 + 1 = 0 ∨ s1.t ≤ P.G / 2 * s1.a := by
          right
          rcases hsw with h | h
          · subst h
            have hs1 : S.shadow = s1 := r2.zero_eq
            rcases hcase with h' | h'
            · omega
            · rw [← hs1]; exact h'
          · exact h
        have hk' : Kn < (n1 : ℝ) + ((n2 + 1 : ℕ) : ℝ) + k := by push_cast at hk ⊢; linarith
        rcases h14 with h14 | h14
        · have hf := Fine.X S.shadow d p hT hG hE hp hpm h14
          obtain ⟨S', hS', hsh⟩ := (hd p hp).1 _ le_rfl
          rw [← hsh] at hf
          exact ih n1 (n2 + 1) s1 S' hS' r1 hsw' (Run.tail r2 hf) hk'
        · have hf := Fine.Y S.shadow d p hT hG hE hp hpm h14
          obtain ⟨S', hS', hsh⟩ := (hd p hp).2 _ le_rfl
          rw [← hsh] at hf
          exact ih n1 (n2 + 1) s1 S' hS' r1 hsw' (Run.tail r2 hf) hk'
  obtain ⟨k, hk⟩ := exists_nat_gt Kn
  refine key k 0 0 s0 S0 h0 (Run.refl _) (Or.inl rfl) ?_ ?_
  · rw [hs0]; exact Run.refl _
  · simpa using hk

end LeanProofs.E142.RepeatedSmoothing
