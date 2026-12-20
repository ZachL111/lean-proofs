import LeanProofs.E142.RepeatedSmoothing.SiftWeight

/-!
# repeated-smoothing, proof of Lemma 3: the shifts, the selection and the reciprocal Jensen step

Lines 289-325 of `main.tex`. `select_three` is node S4 (Markov and the union bound over the tilted law of the
shifts); `one_div_le_sum_mul` is "Jensen for the reciprocal"; `sum_shiftWeight_le` and `sum_shiftWeight_mul`
are the mass computations of lines 291-297 (node S3) over `p` independent uniform shifts `ζ ∈ G^p`;
`expect_conv_mul_conv` is the pair formula of line 323.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- S4, selection, over a finite tilted law (lines 312-313): if three nonnegative functions have tilted
expectations at most `1`, some point of positive tilted mass has all three at most `4` ("Markov and the union
bound"). This is `AbstractSift.select_sift` restated over finite weighted sums. -/
theorem select_three {ι : Type*} [Fintype ι] (w A B C : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    (hsA : ∑ i, w i * A i ≤ 1) (hsB : ∑ i, w i * B i ≤ 1) (hsC : ∑ i, w i * C i ≤ 1) :
    ∃ i, 0 < w i ∧ A i ≤ 4 ∧ B i ≤ 4 ∧ C i ≤ 4 := by
  by_contra hno
  push_neg at hno
  have hpt : ∀ i, w i * 4 ≤ w i * (A i + B i + C i) := by
    intro i
    rcases (hw i).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (hw i)
      by_cases ha : A i ≤ 4
      · by_cases hb : B i ≤ 4
        · have := hno i h0 ha hb; linarith [hA i, hB i]
        · linarith [hA i, hC i]
      · linarith [hB i, hC i]
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset ι), 0 < w j := by
    by_contra hall
    push_neg at hall
    have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i hi => hall i hi
    linarith
  have hlt : ∑ i, w i * 4 < ∑ i, w i * (A i + B i + C i) := by
    refine Finset.sum_lt_sum (fun i _ => hpt i) ⟨j, Finset.mem_univ _, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ hj
    by_cases ha : A j ≤ 4
    · by_cases hb : B j ≤ 4
      · have := hno j hj ha hb; linarith [hA j, hB j]
      · linarith [hA j, hC j]
    · linarith [hB j, hC j]
  rw [← Finset.sum_mul, hw1] at hlt
  have : ∑ i, w i * (A i + B i + C i) = ∑ i, w i * A i + ∑ i, w i * B i + ∑ i, w i * C i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Jensen for the reciprocal (lines 322-323), as a tangent-line bound: for a probability `π` on `s` with
`J > 0` where `π > 0`, `∑ π/J ≤ c` gives `∑ π J ≥ 1/c`. -/
theorem one_div_le_sum_mul {ι : Type*} (s : Finset ι) (π J : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (hπ1 : ∑ i ∈ s, π i = 1) (hJ : ∀ i ∈ s, 0 < π i → 0 < J i) {c : ℝ} (hc : 0 < c)
    (hR : ∑ i ∈ s, π i / J i ≤ c) : 1 / c ≤ ∑ i ∈ s, π i * J i := by
  set l := 1 / c with hl
  have hpt : ∀ i ∈ s, 2 * l * π i - l ^ 2 * (π i / J i) ≤ π i * J i := by
    intro i hi
    rcases (hπ i hi).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have hJi := hJ i hi h0
      have : π i * J i - (2 * l * π i - l ^ 2 * (π i / J i)) = π i * (J i - l) ^ 2 / J i := by
        field_simp; ring
      have : 0 ≤ π i * (J i - l) ^ 2 / J i := by positivity
      linarith
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ1] at h1
  have h2 : l ^ 2 * ∑ i ∈ s, π i / J i ≤ l ^ 2 * c := mul_le_mul_of_nonneg_left hR (sq_nonneg l)
  have h3 : l ^ 2 * c = l := by rw [hl]; field_simp
  linarith

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- `∑_{ζ ∈ G^p} ∏_i φ(ζ_i) = (∑_z φ(z))^p` (independence of the `p` shifts). -/
theorem sum_pi_prod (p : ℕ) (φ : G → ℝ) : ∑ ζ : Fin p → G, ∏ i, φ (ζ i) = (∑ z, φ z) ^ p := by
  classical
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The weight `∏_i β f(x + ζ_i) e^{-a}` of the point `x` under the shifts `ζ` (line 291). -/
noncomputable def shiftWeight (β a : ℝ) (f : G → ℝ) {p : ℕ} (ζ : Fin p → G) (x : G) : ℝ :=
  ∏ i, (β * f (x + ζ i) * Real.exp (-a))

theorem shiftWeight_nonneg {β a : ℝ} {f : G → ℝ} (hβ : 0 ≤ β) (hf : ∀ x, 0 ≤ f x) {p : ℕ}
    (ζ : Fin p → G) (x : G) : 0 ≤ shiftWeight β a f ζ x :=
  Finset.prod_nonneg fun i _ => mul_nonneg (mul_nonneg hβ (hf _)) (Real.exp_pos _).le

/-- "The unnormalized weights are at most one" (line 316). -/
theorem shiftWeight_le_one {β a : ℝ} {f : G → ℝ} (hβ : 0 ≤ β) (hf : ∀ x, 0 ≤ f x)
    (hfa : ∀ x, β * f x ≤ Real.exp a) {p : ℕ} (ζ : Fin p → G) (x : G) : shiftWeight β a f ζ x ≤ 1 := by
  refine Finset.prod_le_one (fun i _ => mul_nonneg (mul_nonneg hβ (hf _)) (Real.exp_pos _).le)
    fun i _ => ?_
  calc β * f (x + ζ i) * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right (hfa _) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- `∑_ζ ∏_i β f(x+ζ_i) e^{-a} ≤ (M β e^{-a})^p` (the bound `𝔼 u_1 ≤ (βe^{-a})^p`, line 296). -/
theorem sum_shiftWeight_le {β a : ℝ} {f : G → ℝ} (hβ : 0 ≤ β) (hf : IsSubdensity f) (p : ℕ) (x : G) :
    ∑ ζ : Fin p → G, shiftWeight β a f ζ x ≤ ((Fintype.card G : ℝ) * β * Real.exp (-a)) ^ p := by
  unfold shiftWeight
  rw [sum_pi_prod p (fun z => β * f (x + z) * Real.exp (-a))]
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg hβ (hf.1 _)) (Real.exp_pos _).le) ?_ p
  have h1 : ∑ z, β * f (x + z) * Real.exp (-a) = β * Real.exp (-a) * ∑ z, f z := by
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun z => β * Real.exp (-a) * f (x + z))
      (fun z => β * Real.exp (-a) * f z) (fun z => rfl)]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h2 : ∑ z, f z ≤ (Fintype.card G : ℝ) := by
    have := hf.2
    rw [Fintype.expect_eq_sum_div_card, div_le_one card_pos_real] at this
    exact this
  rw [h1]
  calc β * Real.exp (-a) * ∑ z, f z ≤ β * Real.exp (-a) * (Fintype.card G : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ (Real.exp_pos _).le)
    _ = (Fintype.card G : ℝ) * β * Real.exp (-a) := by ring

/-- For a single shift the mean product at `x, y` is `β J(y - x) e^{-a-a_h}` (line 292); over `p`
independent shifts: `∑_ζ W_1(x) W_2(y) = (M β e^{-a} e^{-a_h} J(y-x))^p`. -/
theorem sum_shiftWeight_mul (β a aₕ : ℝ) (f h : G → ℝ) (p : ℕ) (x y : G) :
    ∑ ζ : Fin p → G, shiftWeight β a f ζ x * shiftWeight β aₕ h ζ y =
      ((Fintype.card G : ℝ) * β * Real.exp (-a) * Real.exp (-aₕ) * siftJ β f h (y - x)) ^ p := by
  unfold shiftWeight
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_pi_prod p (fun z => β * f (x + z) * Real.exp (-a) * (β * h (y + z) * Real.exp (-aₕ)))]
  congr 1
  unfold siftJ corr
  rw [Fintype.expect_eq_sum_div_card]
  have h1 : ∑ z, β * f (x + z) * Real.exp (-a) * (β * h (y + z) * Real.exp (-aₕ)) =
      β * β * Real.exp (-a) * Real.exp (-aₕ) * ∑ u, f u * h (u + (y - x)) := by
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun z => β * β * Real.exp (-a) * Real.exp (-aₕ) * (f (x + z) * h (x + z + (y - x))))
      (fun u => β * β * Real.exp (-a) * Real.exp (-aₕ) * (f u * h (u + (y - x)))) (fun z => rfl)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show x + z + (y - x) = y + z by abel]
    ring
  rw [h1]
  field_simp

/-- The pair formula (line 323): `β 𝔼 (f*Y)(h*X) = 𝔼_x 𝔼_y X(x) Y(y) J(y - x)`, using
`(z - x) - (z - y) = y - x`. -/
theorem expect_conv_mul_conv (β : ℝ) (f h X Y : G → ℝ) :
    β * 𝔼 z, conv f Y z * conv h X z = 𝔼 x, 𝔼 y, X x * Y y * siftJ β f h (y - x) := by
  have e1 : ∀ z, conv f Y z * conv h X z = 𝔼 x, 𝔼 y, X x * Y y * (f (z - y) * h (z - x)) := by
    intro z
    rw [conv_comm f Y, conv_comm h X]
    unfold conv
    rw [mul_comm, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => by ring
  simp_rw [e1]
  have e3 : ∀ x y : G, 𝔼 z, f (z - y) * h (z - x) = 𝔼 u, f u * h (u + (y - x)) := fun x y =>
    Fintype.expect_equiv (Equiv.addRight (-y)) _ _ fun z => by
      simp only [Equiv.coe_addRight]
      rw [show z + -y + (y - x) = z - x by abel, sub_eq_add_neg]
  have e2 : 𝔼 z, 𝔼 x, 𝔼 y, X x * Y y * (f (z - y) * h (z - x)) =
      𝔼 x, 𝔼 y, X x * Y y * 𝔼 z, f (z - y) * h (z - x) := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [Finset.mul_expect]
  rw [e2, Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  unfold siftJ corr
  rw [e3 x y]; ring

end LeanProofs.E142.RepeatedSmoothing
