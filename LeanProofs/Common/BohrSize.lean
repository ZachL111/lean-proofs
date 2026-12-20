import LeanProofs.Common.BohrBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Size of Bohr sets: equation (2) of `repeated-smoothing`

RS lines 168-174, RP Lemma 2.1(a) (`lem:sec2-bohr-prelim`, lines 321-337). For `V = V(Γ, ρ)` of rank
`d = |Γ|`:

* `pow_le_beta_bohr`: `(ρ/8)^d ≤ β_V` for `0 < ρ ≤ 1` (eq. (2a));
* `card_bohr_le_eight_pow_mul`: `|V| ≤ 8^d |V_{1/2}|` for every `ρ > 0` (eq. (2b)).

Both by the paper's argument: cut every circle (for (2a)) or the arc containing the values `χ(x)`, `x ∈ V`
(for (2b)), into equal pieces, count the joint cells of `x ↦ (χ(x))_{χ ∈ Γ}`, and subtract a fixed member of
a cell (`card_le_card_cells_mul`). Chord at most arc is `norm_exp_mul_I_sub_le`. For (2b) the paper uses
`4 arcsin(ρ/2) ≤ πρ`; here the same fact appears as `|arg χ(x)| ≤ πρ/2` (`abs_arg_le_of_mem_bohr`, from
Jordan's inequality `sin t ≥ 2t/π`), and the eight pieces have length `πρ/8 ≤ ρ/2`.
-/

open Finset Complex
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Chord at most arc: `|e^{iθ} - e^{iφ}| ≤ |θ - φ|`. -/
theorem norm_exp_mul_I_sub_le (θ φ : ℝ) :
    ‖Complex.exp (θ * I) - Complex.exp (φ * I)‖ ≤ |θ - φ| := by
  have h1 : Complex.exp (θ * I) - Complex.exp (φ * I) =
      Complex.exp (φ * I) * (Complex.exp (I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

/-- A complex number of norm one is `exp (arg z * I)`. -/
theorem exp_arg_mul_I_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (z.arg * I) = z := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, ofReal_one, one_mul] at this

/-- Chord at most arc for values of a character. -/
theorem norm_char_sub_le_arg (χ : AddChar G ℂ) (x y : G) :
    ‖χ x - χ y‖ ≤ |(χ x).arg - (χ y).arg| := by
  have hx := exp_arg_mul_I_of_norm_one (AddChar.norm_apply χ x)
  have hy := exp_arg_mul_I_of_norm_one (AddChar.norm_apply χ y)
  calc ‖χ x - χ y‖ = ‖Complex.exp ((χ x).arg * I) - Complex.exp ((χ y).arg * I)‖ := by rw [hx, hy]
    _ ≤ _ := norm_exp_mul_I_sub_le _ _

/-- `|1 - χ(y - x)| = |χ x - χ y|`. -/
theorem norm_one_sub_char_sub (χ : AddChar G ℂ) (x y : G) : ‖1 - χ (y - x)‖ = ‖χ x - χ y‖ := by
  have h1 : ‖χ x‖ = 1 := AddChar.norm_apply χ x
  have h2 : χ x * χ (y - x) = χ y := by rw [← AddChar.map_add_eq_mul]; congr 1; abel
  calc ‖1 - χ (y - x)‖ = ‖χ x‖ * ‖1 - χ (y - x)‖ := by rw [h1, one_mul]
    _ = ‖χ x * (1 - χ (y - x))‖ := (norm_mul _ _).symm
    _ = ‖χ x - χ y‖ := by rw [mul_sub, mul_one, h2]

/-! ### Cells -/

/-- The index of the cell of `θ` when `[a, a + k w]` is cut into `k` intervals of length `w`
(the last one closed). -/
noncomputable def bucket (a w : ℝ) (k : ℕ) (hk : 0 < k) (θ : ℝ) : Fin k :=
  ⟨min ⌊(θ - a) / w⌋₊ (k - 1), by omega⟩

theorem bucket_bounds {a w : ℝ} {k : ℕ} (hk : 0 < k) (hw : 0 < w) {θ : ℝ}
    (h1 : a ≤ θ) (h2 : θ ≤ a + k * w) :
    ((bucket a w k hk θ : ℕ) : ℝ) ≤ (θ - a) / w ∧ (θ - a) / w ≤ (bucket a w k hk θ : ℕ) + 1 := by
  have hx0 : 0 ≤ (θ - a) / w := div_nonneg (by linarith) hw.le
  have hxk : (θ - a) / w ≤ k := by rw [div_le_iff₀ hw]; linarith
  simp only [bucket]
  constructor
  · calc ((min ⌊(θ - a) / w⌋₊ (k - 1) : ℕ) : ℝ) ≤ (⌊(θ - a) / w⌋₊ : ℝ) := by
          exact_mod_cast min_le_left _ _
      _ ≤ (θ - a) / w := Nat.floor_le hx0
  · rcases le_total ⌊(θ - a) / w⌋₊ (k - 1) with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h]
      have : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact hxk

theorem abs_sub_le_of_bucket_eq {a w : ℝ} {k : ℕ} (hk : 0 < k) (hw : 0 < w) {θ φ : ℝ}
    (hθ1 : a ≤ θ) (hθ2 : θ ≤ a + k * w) (hφ1 : a ≤ φ) (hφ2 : φ ≤ a + k * w)
    (h : bucket a w k hk θ = bucket a w k hk φ) : |θ - φ| ≤ w := by
  obtain ⟨h1, h2⟩ := bucket_bounds hk hw hθ1 hθ2
  obtain ⟨h3, h4⟩ := bucket_bounds hk hw hφ1 hφ2
  rw [h] at h1 h2
  have : |(θ - a) / w - (φ - a) / w| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e : (θ - a) / w - (φ - a) / w = (θ - φ) / w := by ring
  rw [e, abs_div, abs_of_pos hw, div_le_one hw] at this
  exact this

/-- The counting step of eq. (2): if a map `c` into a finite type of cells sends points of `S` with equal
values to points whose character values are within `ρ'` of each other, then `|S| ≤ #cells · |V(Γ, ρ')|`
(subtract a fixed member of each cell). -/
theorem card_le_card_cells_mul {S : Finset G} {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (c : G → ι)
    (hc : ∀ x ∈ S, ∀ y ∈ S, c x = c y → ∀ χ ∈ Γ, ‖χ x - χ y‖ ≤ ρ') :
    S.card ≤ Fintype.card ι * (bohr Γ ρ').card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ => mem_univ _)]
  have hfib : ∀ i ∈ (univ : Finset ι), (S.filter fun x => c x = i).card ≤ (bohr Γ ρ').card := by
    intro i _
    rcases (S.filter fun x => c x = i).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · rw [he]; exact Nat.zero_le _
    · rw [mem_filter] at hx₀
      refine Finset.card_le_card_of_injOn (fun y => y - x₀) ?_ ?_
      · intro y hy
        rw [mem_coe, mem_filter] at hy
        rw [mem_coe, mem_bohr]
        intro χ hχ
        rw [norm_one_sub_char_sub]
        exact hc x₀ hx₀.1 y hy.1 (hx₀.2.trans hy.2.symm) χ hχ
      · intro y _ z _ hyz
        simpa using hyz
  calc ∑ i, (S.filter fun x => c x = i).card ≤ ∑ _i : ι, (bohr Γ ρ').card := Finset.sum_le_sum hfib
    _ = Fintype.card ι * (bohr Γ ρ').card := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-! ### Equation (2) -/

/-- `⌈2π/ρ⌉ ≤ 8/ρ` for `0 < ρ ≤ 1` (RS line 171; the same fact as
`RepeatedSmoothing.ceil_two_pi_div_le`, restated here so that `Common` does not import a paper). -/
theorem natCeil_two_pi_div_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : (⌈2 * Real.pi / ρ⌉₊ : ℝ) ≤ 8 / ρ := by
  have h1 : (⌈2 * Real.pi / ρ⌉₊ : ℝ) < 2 * Real.pi / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * Real.pi / ρ ≤ 6.3 / ρ := by
    apply div_le_div_of_nonneg_right _ hρ.le
    have := Real.pi_lt_d2
    linarith
  have h3 : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have h4 : 6.3 / ρ + 1 / ρ = 7.3 / ρ := by ring
  have h5 : 7.3 / ρ ≤ 8 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ.le
  linarith

/-- The pigeonhole step of eq. (2a): `|G| ≤ ⌈2π/ρ⌉^d |V(Γ, ρ)|` for every `ρ > 0`. -/
theorem card_le_ceil_pow_mul_card_bohr (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) :
    Fintype.card G ≤ ⌈2 * Real.pi / ρ⌉₊ ^ Γ.card * (bohr Γ ρ).card := by
  classical
  set k := ⌈2 * Real.pi / ρ⌉₊ with hkdef
  have hk : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set w := 2 * Real.pi / (k : ℝ) with hwdef
  have hw : 0 < w := by positivity
  have hwρ : w ≤ ρ := by
    rw [hwdef, div_le_iff₀ hkR]
    have : 2 * Real.pi / ρ ≤ k := Nat.le_ceil _
    rw [div_le_iff₀ hρ] at this
    linarith
  have hkw : -Real.pi + (k : ℝ) * w = Real.pi := by
    rw [hwdef]; field_simp; ring
  let c : G → ({χ // χ ∈ Γ} → Fin k) := fun x χ => bucket (-Real.pi) w k hk (χ.1 x).arg
  have h := card_le_card_cells_mul (S := univ) (Γ := Γ) (ρ' := ρ) c (by
    intro x _ y _ hxy χ hχ
    have hb := congrFun hxy ⟨χ, hχ⟩
    refine (norm_char_sub_le_arg χ x y).trans ((abs_sub_le_of_bucket_eq hk hw ?_ ?_ ?_ ?_ hb).trans hwρ)
    · exact (Complex.neg_pi_lt_arg _).le
    · rw [hkw]; exact Complex.arg_le_pi _
    · exact (Complex.neg_pi_lt_arg _).le
    · rw [hkw]; exact Complex.arg_le_pi _)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
  exact h

/-- Eq. (2a) of RS (RP Lemma 2.1(a), first part): `β_V ≥ (ρ/8)^d` for `V = V(Γ, ρ)`, `0 < ρ ≤ 1`,
`d = |Γ|`. (The paper also assumes `d ≥ 1`; the bound holds without it.) -/
theorem pow_le_beta_bohr (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (ρ / 8) ^ Γ.card ≤ beta (bohr Γ ρ) := by
  have h := card_le_ceil_pow_mul_card_bohr Γ hρ
  have hR : (Fintype.card G : ℝ) ≤ (⌈2 * Real.pi / ρ⌉₊ : ℝ) ^ Γ.card * ((bohr Γ ρ).card : ℝ) := by
    exact_mod_cast h
  have hk : (⌈2 * Real.pi / ρ⌉₊ : ℝ) ^ Γ.card ≤ (8 / ρ) ^ Γ.card :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (natCeil_two_pi_div_le hρ hρ1) _
  have hM : (Fintype.card G : ℝ) ≤ (8 / ρ) ^ Γ.card * ((bohr Γ ρ).card : ℝ) :=
    hR.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  unfold beta
  rw [le_div_iff₀ card_pos_real]
  have hp : (ρ / 8) ^ Γ.card * (8 / ρ) ^ Γ.card = 1 := by
    rw [← mul_pow]; field_simp; simp
  calc (ρ / 8) ^ Γ.card * (Fintype.card G : ℝ)
      ≤ (ρ / 8) ^ Γ.card * ((8 / ρ) ^ Γ.card * ((bohr Γ ρ).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
    _ = ((bohr Γ ρ).card : ℝ) := by rw [← mul_assoc, hp, one_mul]

/-- The same, for a Bohr presentation. -/
theorem IsBohrPresentation.pow_le_beta {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (h : IsBohrPresentation Γ ρ) : (ρ / 8) ^ Γ.card ≤ beta (bohr Γ ρ) :=
  pow_le_beta_bohr Γ h.2.1 h.2.2

/-- For `x ∈ V(Γ, ρ)` and `χ ∈ Γ`, the argument of `χ(x)` is at most `πρ/2` in absolute value (RS line 173:
the angular interval has length `4 arcsin(ρ/2) ≤ πρ`). -/
theorem abs_arg_le_of_mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} (hx : x ∈ bohr Γ ρ)
    {χ : AddChar G ℂ} (hχ : χ ∈ Γ) : |(χ x).arg| ≤ Real.pi * ρ / 2 := by
  rw [mem_bohr] at hx
  have h1 := hx χ hχ
  set θ := (χ x).arg with hθ
  have he : Complex.exp (I * (θ : ℂ)) = χ x := by
    rw [mul_comm]; exact exp_arg_mul_I_of_norm_one (AddChar.norm_apply χ x)
  have h2 : ‖1 - χ x‖ = ‖2 * Real.sin (θ / 2)‖ := by
    rw [norm_sub_rev, ← he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hθπ : |θ| ≤ Real.pi := abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  set t := |θ| / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have htπ : t ≤ Real.pi / 2 := by rw [ht]; linarith
  have hJ := Real.mul_le_sin ht0 htπ
  have hs : |Real.sin (θ / 2)| = Real.sin t := by
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
    rw [← abs_of_nonneg hsin]
    rcases le_total 0 θ with h | h
    · rw [ht, abs_of_nonneg h]
    · rw [ht, abs_of_nonpos h, neg_div, Real.sin_neg, abs_neg]
  rw [h2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hs] at h1
  have hpi := Real.pi_pos
  have : 2 / Real.pi * t * 2 ≤ ρ := by norm_num at h1; linarith
  rw [ht] at this
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpi] at this
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

/-- Eq. (2b) of RS (RP Lemma 2.1(a), second part): `|V(Γ, ρ)| ≤ 8^d |V(Γ, ρ/2)|`, for every `ρ > 0`
(the paper states it for `0 < ρ ≤ 1`). -/
theorem card_bohr_le_eight_pow_mul (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) :
    (bohr Γ ρ).card ≤ 8 ^ Γ.card * (bohr Γ (ρ / 2)).card := by
  classical
  set A := Real.pi * ρ / 2 with hA
  set w := A / 4 with hw
  have hwpos : 0 < w := by positivity
  have hwρ : w ≤ ρ / 2 := by
    rw [hw, hA]; have := Real.pi_le_four; nlinarith
  have h8 : -A + ((8 : ℕ) : ℝ) * w = A := by rw [hw]; push_cast; ring
  let c : G → ({χ // χ ∈ Γ} → Fin 8) := fun x χ => bucket (-A) w 8 (by norm_num) (χ.1 x).arg
  have h := card_le_card_cells_mul (S := bohr Γ ρ) (Γ := Γ) (ρ' := ρ / 2) c (by
    intro x hx y hy hxy χ hχ
    have hb := congrFun hxy ⟨χ, hχ⟩
    have hax := abs_le.1 (abs_arg_le_of_mem_bohr hx hχ)
    have hay := abs_le.1 (abs_arg_le_of_mem_bohr hy hχ)
    refine (norm_char_sub_le_arg χ x y).trans
      ((abs_sub_le_of_bucket_eq (by norm_num) hwpos ?_ ?_ ?_ ?_ hb).trans hwρ)
    · exact hax.1
    · rw [h8]; exact hax.2
    · exact hay.1
    · rw [h8]; exact hay.2)
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
  exact h

end LeanProofs.FinAnalysis
