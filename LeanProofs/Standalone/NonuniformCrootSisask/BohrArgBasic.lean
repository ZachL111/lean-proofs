import LeanProofs.Standalone.NonuniformCrootSisask.StatementsMain
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.Order.Round
import Mathlib.Combinatorics.Pigeonhole

/-!
# Bohr sets defined by the argument: basic facts (Lemma 4.3(1) and the covering bound of 4.3(2))

`phase ξ x = arg(ξ(x))/(2π) ∈ (-1/2, 1/2]`. The key fact is `distZ_phase_sub`:
`‖phase ξ (x - y)‖_{ℝ/ℤ} ≤ |phase ξ x - phase ξ y|`. With it:

* `card_bohrArg_inv_ge` (Lemma 4.3(1), the paper's cube pigeonhole): `N / R^d ≤ |B(Λ, 1/R)|`;
* `card_bohrArg_le_four_pow_mul` (first paragraph of the proof of 4.3(2)):
  `|B(Λ, ρ₀)| ≤ 4^d |B(Λ, ρ₀/2)|` for `0 < ρ₀ < 1/2`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- `phase ξ x = arg(ξ(x))/(2π)`. -/
noncomputable def phase (ξ : AddChar G ℂ) (x : G) : ℝ := Complex.arg (ξ x) / (2 * Real.pi)

theorem mem_bohrArg {Λ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ bohrArg Λ ρ ↔ ∀ ξ ∈ Λ, distZ (phase ξ x) ≤ ρ := by
  unfold bohrArg phase; simp

theorem distZ_le_abs_sub_int (t : ℝ) (m : ℤ) : distZ t ≤ |t - m| := round_le t m

theorem distZ_nonneg (t : ℝ) : 0 ≤ distZ t := abs_nonneg _

theorem distZ_eq_abs_le {t : ℝ} (h : |t| ≤ 1 / 2) : distZ t = |t| := by
  apply le_antisymm
  · simpa using distZ_le_abs_sub_int t 0
  · unfold distZ
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases lt_trichotomy (round t) 0 with hm | hm | hm
    · have : (round t : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      rw [abs_of_nonneg (by linarith : 0 ≤ t - round t)]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith
      · rw [abs_of_nonpos ht]; linarith
    · simp [hm]
    · have : (1 : ℝ) ≤ round t := by exact_mod_cast hm
      rw [abs_of_nonpos (by linarith : t - round t ≤ 0)]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith
      · rw [abs_of_nonpos ht]; linarith

theorem phase_mem (ξ : AddChar G ℂ) (x : G) : -(1 / 2) < phase ξ x ∧ phase ξ x ≤ 1 / 2 := by
  unfold phase
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (ξ x)
  have h2 := Complex.arg_le_pi (ξ x)
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem abs_phase_le (ξ : AddChar G ℂ) (x : G) : |phase ξ x| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := phase_mem ξ x
  exact abs_le.2 ⟨by linarith, h2⟩

/-- The triangle inequality on `ℝ/ℤ` for phases: `‖phase ξ (x - y)‖ ≤ |phase ξ x - phase ξ y|`. -/
theorem distZ_phase_sub (ξ : AddChar G ℂ) (x y : G) :
    distZ (phase ξ (x - y)) ≤ |phase ξ x - phase ξ y| := by
  have hx : ξ x ≠ 0 := fun h => by simpa [h] using AddChar.norm_apply ξ x
  have hy : ξ y ≠ 0 := fun h => by simpa [h] using AddChar.norm_apply ξ y
  have hang := Complex.arg_div_coe_angle hx hy
  rw [← AddChar.map_sub_eq_div] at hang
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
  obtain ⟨k, hk⟩ := hang
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have e : phase ξ (x - y) - k = phase ξ x - phase ξ y := by
    unfold phase
    field_simp
    linarith
  rw [← e]
  exact distZ_le_abs_sub_int _ k

/-- Membership of a difference: if every phase of `x` and `y` differs by at most `ρ`, then `x - y ∈ B(Λ, ρ)`. -/
theorem sub_mem_bohrArg {Λ : Finset (AddChar G ℂ)} {ρ : ℝ} {x y : G}
    (h : ∀ ξ ∈ Λ, |phase ξ x - phase ξ y| ≤ ρ) : x - y ∈ bohrArg Λ ρ :=
  mem_bohrArg.2 fun ξ hξ => (distZ_phase_sub ξ x y).trans (h ξ hξ)

/-! ### Lemma 4.3(1) -/

/-- The cell of a phase: `⌈R(φ + 1/2)⌉ - 1 ∈ {0, ..., R-1}`. -/
noncomputable def cellR (R : ℕ) (φ : ℝ) : ℕ := ⌈(R : ℝ) * (φ + 1 / 2)⌉₊ - 1

theorem cellR_lt {R : ℕ} (hR : 1 ≤ R) {φ : ℝ} (h : φ ≤ 1 / 2) : cellR R φ < R := by
  unfold cellR
  have : ⌈(R : ℝ) * (φ + 1 / 2)⌉₊ ≤ R := by
    rw [Nat.ceil_le]
    have : (R : ℝ) * (φ + 1 / 2) ≤ R * 1 := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    simpa using this
  omega

theorem abs_sub_lt_of_cellR_eq {R : ℕ} (hR : 1 ≤ R) {φ ψ : ℝ} (hφ : -(1 / 2) < φ) (hψ : -(1 / 2) < ψ)
    (h : cellR R φ = cellR R ψ) : |φ - ψ| < 1 / R := by
  unfold cellR at h
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have ha : 0 < (R : ℝ) * (φ + 1 / 2) := mul_pos hRpos (by linarith)
  have hb : 0 < (R : ℝ) * (ψ + 1 / 2) := mul_pos hRpos (by linarith)
  have ca := Nat.ceil_pos.2 ha
  have cb := Nat.ceil_pos.2 hb
  have heq : ⌈(R : ℝ) * (φ + 1 / 2)⌉₊ = ⌈(R : ℝ) * (ψ + 1 / 2)⌉₊ := by omega
  set k := ⌈(R : ℝ) * (φ + 1 / 2)⌉₊ with hk
  have a1 : (R : ℝ) * (φ + 1 / 2) ≤ k := Nat.le_ceil _
  have b1 : (R : ℝ) * (ψ + 1 / 2) ≤ k := by rw [heq]; exact Nat.le_ceil _
  have a2 : (k : ℝ) < (R : ℝ) * (φ + 1 / 2) + 1 := Nat.ceil_lt_add_one ha.le
  have b2 : (k : ℝ) < (R : ℝ) * (ψ + 1 / 2) + 1 := by rw [heq]; exact Nat.ceil_lt_add_one hb.le
  have : |(R : ℝ) * (φ - ψ)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hRpos] at this
  rw [lt_div_iff₀ hRpos]; linarith

/-- Lemma 4.3(1): `|B(Λ, 1/R)| ≥ N / R^d` for every integer `R ≥ 1` (the paper's cube pigeonhole). -/
theorem card_bohrArg_inv_ge (Λ : Finset (AddChar G ℂ)) {R : ℕ} (hR : 1 ≤ R) :
    (Fintype.card G : ℝ) / (R : ℝ) ^ Λ.card ≤ ((bohrArg Λ (1 / (R : ℝ))).card : ℝ) := by
  classical
  let c : G → (Λ → ℕ) := fun x ξ => cellR R (phase (ξ : AddChar G ℂ) x)
  let t : Finset (Λ → ℕ) := Fintype.piFinset fun _ => range R
  have hct : ∀ x ∈ (univ : Finset G), c x ∈ t := by
    intro x _
    rw [Fintype.mem_piFinset]
    intro ξ
    exact mem_range.2 (cellR_lt hR (phase_mem _ x).2)
  have htcard : (t.card : ℝ) = (R : ℝ) ^ Λ.card := by
    simp [t, Fintype.card_coe]
  have hRpos : (0 : ℝ) < (R : ℝ) ^ Λ.card := by positivity
  have ht : t.Nonempty := ⟨c 0, hct 0 (mem_univ _)⟩
  have hb : t.card • ((Fintype.card G : ℝ) / (R : ℝ) ^ Λ.card) ≤ ((univ : Finset G).card : ℝ) := by
    rw [nsmul_eq_mul, htcard, card_univ, mul_div_cancel₀ _ hRpos.ne']
  obtain ⟨y, _, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hct ht hb
  set F := (univ : Finset G).filter (fun x => c x = y) with hF
  rcases F.eq_empty_or_nonempty with hFe | ⟨y₀, hy₀⟩
  · rw [hFe, card_empty, Nat.cast_zero] at hy
    exact hy.trans (Nat.cast_nonneg _)
  refine hy.trans ?_
  have hsub : F.image (fun x => x - y₀) ⊆ bohrArg Λ (1 / (R : ℝ)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    apply sub_mem_bohrArg
    intro ξ hξ
    have hcx := (mem_filter.1 hx).2
    have hcy := (mem_filter.1 hy₀).2
    have : c x ⟨ξ, hξ⟩ = c y₀ ⟨ξ, hξ⟩ := by rw [hcx, hcy]
    exact (abs_sub_lt_of_cellR_eq hR (phase_mem ξ x).1 (phase_mem ξ y₀).1 this).le
  have hinj : (F.image (fun x => x - y₀)).card = F.card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  exact_mod_cast hinj ▸ card_le_card hsub

/-! ### The covering bound `|B(Λ, ρ₀)| ≤ 4^d |B(Λ, ρ₀/2)|` -/

/-- A generic cell count: if `c` maps `S` into `t` and two members of `S` in the same cell differ by an
element of `T`, then `|S| ≤ |t| |T|`. -/
theorem card_le_card_cells_mul_card {ι : Type*} [DecidableEq ι] (S T : Finset G) (t : Finset ι)
    (c : G → ι) (hct : ∀ x ∈ S, c x ∈ t) (hc : ∀ x ∈ S, ∀ y ∈ S, c x = c y → x - y ∈ T) :
    S.card ≤ t.card * T.card := by
  classical
  have h1 := card_le_mul_card_image (f := c) S T.card (by
    intro b _
    rcases (S.filter fun a => c a = b).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · rw [he]; exact Nat.zero_le _
    · have hsub : (S.filter fun a => c a = b).image (fun x => x - x₀) ⊆ T := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        obtain ⟨hxS, hxb⟩ := mem_filter.1 hx
        obtain ⟨hx₀S, hx₀b⟩ := mem_filter.1 hx₀
        exact hc x hxS x₀ hx₀S (hxb.trans hx₀b.symm)
      have := card_le_card hsub
      rwa [card_image_of_injective _ (fun a b h => by simpa using h)] at this)
  have h2 : (S.image c).card ≤ t.card := card_le_card (fun b hb => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb; exact hct x hx)
  calc S.card ≤ T.card * (S.image c).card := h1
    _ ≤ T.card * t.card := Nat.mul_le_mul_left _ h2
    _ = t.card * T.card := Nat.mul_comm _ _

/-- The four cells `[-ρ₀, -ρ₀/2)`, `[-ρ₀/2, 0)`, `[0, ρ₀/2)`, `[ρ₀/2, ρ₀]` of the paper. -/
noncomputable def cell4 (ρ₀ α : ℝ) : ℕ :=
  if α < -(ρ₀ / 2) then 0 else if α < 0 then 1 else if α < ρ₀ / 2 then 2 else 3

theorem cell4_lt (ρ₀ α : ℝ) : cell4 ρ₀ α < 4 := by
  unfold cell4; split_ifs <;> omega

theorem abs_sub_le_of_cell4_eq {ρ₀ α β : ℝ} (hα : |α| ≤ ρ₀) (hβ : |β| ≤ ρ₀)
    (h : cell4 ρ₀ α = cell4 ρ₀ β) : |α - β| ≤ ρ₀ / 2 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hα
  obtain ⟨b1, b2⟩ := abs_le.1 hβ
  rw [abs_le]
  unfold cell4 at h
  split_ifs at h <;> first | omega | (constructor <;> linarith)

/-- First paragraph of the proof of Lemma 4.3(2): `|B(Λ, ρ₀)| ≤ 4^d |B(Λ, ρ₀/2)|` for `0 < ρ₀ < 1/2`. -/
theorem card_bohrArg_le_four_pow_mul (Λ : Finset (AddChar G ℂ)) {ρ₀ : ℝ} (hρ₀ : ρ₀ < 1 / 2) :
    (bohrArg Λ ρ₀).card ≤ 4 ^ Λ.card * (bohrArg Λ (ρ₀ / 2)).card := by
  classical
  let c : G → (Λ → ℕ) := fun x ξ => cell4 ρ₀ (phase (ξ : AddChar G ℂ) x)
  let t : Finset (Λ → ℕ) := Fintype.piFinset fun _ => range 4
  have htcard : t.card = 4 ^ Λ.card := by simp [t, Fintype.card_coe]
  have habs : ∀ x ∈ bohrArg Λ ρ₀, ∀ ξ ∈ Λ, |phase ξ x| ≤ ρ₀ := by
    intro x hx ξ hξ
    rw [← distZ_eq_abs_le (abs_phase_le ξ x)]
    exact mem_bohrArg.1 hx ξ hξ
  rw [← htcard]
  refine card_le_card_cells_mul_card _ _ t c (fun x _ => ?_) ?_
  · rw [Fintype.mem_piFinset]; intro ξ; exact mem_range.2 (cell4_lt _ _)
  · intro x hx y hy hxy
    apply sub_mem_bohrArg
    intro ξ hξ
    have : c x ⟨ξ, hξ⟩ = c y ⟨ξ, hξ⟩ := by rw [hxy]
    exact abs_sub_le_of_cell4_eq (habs x hx ξ hξ) (habs y hy ξ hξ) this

theorem bohrArg_zero_mem (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : G) ∈ bohrArg Λ ρ := by
  rw [mem_bohrArg]
  intro ξ _
  have : phase ξ 0 = 0 := by simp [phase]
  rw [this, distZ_eq_abs_le (by norm_num)]; simpa using hρ

theorem bohrArg_mono (Λ : Finset (AddChar G ℂ)) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : bohrArg Λ ρ ⊆ bohrArg Λ ρ' :=
  fun x hx => mem_bohrArg.2 fun ξ hξ => (mem_bohrArg.1 hx ξ hξ).trans h

end LeanProofs.Standalone.NonuniformCrootSisask
