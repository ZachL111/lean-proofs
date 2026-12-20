import LeanProofs.Common.TowerTorus
import LeanProofs.Common.APFree
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval

/-!
# Torus towers: from a torus set with a height inequality to a progression-free set of integers

The finite part of signed-tower Section 6 (the same argument as premarked-tower, slope-memory-tower and
two-regime-tower Section 5 and tower-interpolation Section 6), for fixed `d, S, F, c` and fixed
`N, B, Q`:

  `N |S|^B ≤ (8 (B M + 1) Q² / c + 2) r₃(N)`

whenever `S ⊆ 𝕋^d` is measurable, `|F| ≤ M` on `S`, `S, F, c` satisfy the height inequality with `K = 2^e`
(signed-tower (9)), `Q` is odd and `N < Q^{Bd}`. Proof as in the paper: the map `m ↦ (m/Q^j + θ_j)_{j ≤ Bd}`
in `B` blocks of `d` coordinates, a translate `θ` that puts `≥ N |S|^B` integers in `S^B`
(`exists_translate_card_ge`), the summed block height in bins of width `c/(4Q²)`, and in one bin a
progression would have height defect `≥ c/Q²` (first `j` with `Q^j ∤ Δ`) and `< c/(2Q²)`.
-/

namespace LeanProofs

open MeasureTheory
open scoped ENNReal

/-- The height inequality of signed-tower (9) (premarked-tower etc. Lemma 3.3):
`F(X₁) + F(X₃) - 2F(X₂) ≥ c ∑_j ‖K (X_{1,j} - X_{3,j})‖²` for all `X₁, X₂, X₃ ∈ S` with `X₁ + X₃ = 2X₂`. -/
def HeightIneq {d : ℕ} (S : Set (Torus d)) (F : Torus d → ℝ) (c : ℝ) (K : ℕ) : Prop :=
  ∀ X₁ ∈ S, ∀ X₂ ∈ S, ∀ X₃ ∈ S, X₁ + X₃ = X₂ + X₂ →
    c * ∑ j : Fin d, ‖K • (X₁ j - X₃ j)‖ ^ 2 ≤ F X₁ + F X₃ - 2 * F X₂

/-- The integer `m` as the point `(m/Q^j)_{1 ≤ j ≤ Bd}` of `(𝕋^d)^B`; coordinate `i` of block `b` is
`j = b d + i + 1`. -/
noncomputable def towerEmb (d Q B m : ℕ) : Fin B → Torus d :=
  fun b i => (((m : ℝ) / (Q : ℝ) ^ (b.val * d + i.val + 1) : ℝ) : UnitAddCircle)

/-- Bin pigeonhole (same statement and proof as `LeanProofs.E142.FiveTerms.exists_bin`). -/
theorem exists_bin_of_bounded {β : Type*} (s : Finset β) (hs : s.Nonempty) (F : β → ℝ) (c ℓ η : ℝ)
    (hη : 0 < η) (hF : ∀ a ∈ s, c - ℓ < F a ∧ F a < c + ℓ) :
    ∃ h : ℤ, (s.card : ℝ) ≤ (2 * ℓ / η + 2) * ((s.filter (fun a => ⌊F a / η⌋ = h)).card : ℝ) := by
  set lo := ⌊(c - ℓ) / η⌋
  set hi := ⌊(c + ℓ) / η⌋
  have maps : ∀ a ∈ s, ⌊F a / η⌋ ∈ Finset.Icc lo hi := by
    intro a ha
    obtain ⟨h1, h2⟩ := hF a ha
    exact Finset.mem_Icc.2 ⟨Int.floor_mono (div_le_div_of_nonneg_right h1.le hη.le),
      Int.floor_mono (div_le_div_of_nonneg_right h2.le hη.le)⟩
  obtain ⟨a0, ha0⟩ := hs
  have tne : (Finset.Icc lo hi).Nonempty := ⟨_, maps a0 ha0⟩
  have hcard : ((Finset.Icc lo hi).card : ℝ) ≤ 2 * ℓ / η + 2 := by
    rw [Int.card_Icc]
    have hle : lo ≤ hi := Finset.mem_Icc.1 (maps a0 ha0) |>.1.trans (Finset.mem_Icc.1 (maps a0 ha0)).2
    rw [show (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
    push_cast
    have e1 := Int.floor_le ((c + ℓ) / η)
    have e2 := Int.lt_floor_add_one ((c - ℓ) / η)
    have : (c + ℓ) / η - (c - ℓ) / η = 2 * ℓ / η := by field_simp; ring
    linarith
  have hpos : 0 < 2 * ℓ / η + 2 := by
    have := hcard; have : (1 : ℝ) ≤ (Finset.Icc lo hi).card := by exact_mod_cast tne.card_pos
    linarith
  have hb : (Finset.Icc lo hi).card • ((s.card : ℝ) / (2 * ℓ / η + 2)) ≤ (s.card : ℝ) := by
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α := ℝ) s.card)
    linarith
  obtain ⟨h, -, hh⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps tne hb
  refine ⟨h, ?_⟩
  rw [div_le_iff₀ hpos] at hh
  linarith

/-- Coordinates of the embedding form a torus progression when the integers do. -/
theorem towerEmb_prog {d Q B m₁ m₂ m₃ : ℕ} (hsum : m₁ + m₃ = m₂ + m₂) (θ : Fin B → Torus d) (b : Fin B) :
    (towerEmb d Q B m₁ + θ) b + (towerEmb d Q B m₃ + θ) b =
      (towerEmb d Q B m₂ + θ) b + (towerEmb d Q B m₂ + θ) b := by
  funext i
  simp only [Pi.add_apply, towerEmb]
  set q : ℝ := (Q : ℝ) ^ (b.val * d + i.val + 1)
  have e : (m₁ : ℝ) / q + (m₃ : ℝ) / q = (m₂ : ℝ) / q + (m₂ : ℝ) / q := by
    rw [← add_div, ← add_div]; congr 1; exact_mod_cast hsum
  have e' : ((((m₁ : ℝ) / q : ℝ) : UnitAddCircle) + (((m₃ : ℝ) / q : ℝ) : UnitAddCircle)) =
      ((((m₂ : ℝ) / q : ℝ) : UnitAddCircle) + (((m₂ : ℝ) / q : ℝ) : UnitAddCircle)) := by
    rw [← AddCircle.coe_add, ← AddCircle.coe_add, e]
  calc _ = ((((m₁ : ℝ) / q : ℝ) : UnitAddCircle) + (((m₃ : ℝ) / q : ℝ) : UnitAddCircle)) +
        (θ b i + θ b i) := by abel
    _ = ((((m₂ : ℝ) / q : ℝ) : UnitAddCircle) + (((m₂ : ℝ) / q : ℝ) : UnitAddCircle)) +
        (θ b i + θ b i) := by rw [e']
    _ = _ := by abel

/-- The distance lemma of the transfer: for distinct `m₁, m₃ ∈ [1, N]` with `N < Q^{Bd}`, `Q` odd, some
coordinate has `‖2^e (X_{1,j} - X_{3,j})‖ ≥ 1/Q`. -/
theorem exists_coord_far {d Q B N m₁ m₃ : ℕ} (e : ℕ) (hQ : Odd Q) (hQ2 : 2 ≤ Q) (hN : N < Q ^ (B * d))
    (h₁ : m₁ ∈ Finset.Icc 1 N) (h₃ : m₃ ∈ Finset.Icc 1 N) (hne : m₁ ≠ m₃) (θ : Fin B → Torus d) :
    ∃ b : Fin B, ∃ i : Fin d,
      1 / (Q : ℝ) ≤ ‖(2 ^ e) • ((towerEmb d Q B m₁ + θ) b i - (towerEmb d Q B m₃ + θ) b i)‖ := by
  rw [Finset.mem_Icc] at h₁ h₃
  set Δ : ℤ := (m₁ : ℤ) - m₃
  have hΔ : Δ ≠ 0 := by simp only [Δ]; omega
  have hlt : |Δ| < (Q : ℤ) ^ (B * d) := by
    have : |Δ| < (N : ℤ) := by rw [abs_lt]; simp only [Δ]; constructor <;> omega
    exact this.trans (by exact_mod_cast hN)
  obtain ⟨j, hj, a, ha, hQa⟩ := exists_first_nondvd hQ2 hΔ hlt
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, mul_zero] at hj; omega
    · exact h0
  have hjB : j / d < B := by
    rw [Nat.div_lt_iff_lt_mul hd]; exact hj
  refine ⟨⟨j / d, hjB⟩, ⟨j % d, Nat.mod_lt _ hd⟩, ?_⟩
  have hidx : (j / d) * d + j % d + 1 = j + 1 := by have := Nat.div_add_mod j d; rw [mul_comm] at this; omega
  simp only [Pi.add_apply, towerEmb, hidx]
  rw [add_sub_add_right_eq_sub, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have key : (2 ^ e) • ((m₁ : ℝ) / (Q : ℝ) ^ (j + 1) - (m₃ : ℝ) / (Q : ℝ) ^ (j + 1)) =
      (((2 ^ e : ℕ) * a : ℤ) : ℝ) / Q := by
    have hΔr : (m₁ : ℝ) - m₃ = (Q : ℝ) ^ j * a := by
      have : ((Δ : ℤ) : ℝ) = (((Q : ℤ) ^ j * a : ℤ) : ℝ) := by rw [ha]
      push_cast [Δ] at this; linarith
    rw [nsmul_eq_mul, ← sub_div, hΔr]
    push_cast
    field_simp
    ring
  rw [key]
  exact one_div_le_norm_coe_div (by omega) (not_dvd_two_pow_mul hQ e hQa)

end LeanProofs
