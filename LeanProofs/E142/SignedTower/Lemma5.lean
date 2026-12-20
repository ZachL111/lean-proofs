import LeanProofs.E142.SignedTower.CertSound2

/-!
# signed-tower: Lemma 5 (`T f ≥ λ f` on `I`), from the kernel-checked certificate

The extension from the test points to all of `I` follows the paper: between consecutive test points of the
inactive part, `A, B, D, E` are affine (`Regions.lean`) and `f₀` is `L`-Lipschitz (`L = n · maxd0`), so the
inactive expression `G` satisfies `G(z') ≤ G(z) + γ(z' - z) + K(z' - z)²` with `K ≤ 20 L` (`tangent_bound`,
`psi_incr`); averaging the two tangent inequalities gives `G(z) ≥ chord - K h²/4 ≥ chord - 5L/n²`
(`chord_step`), and `f_i` is affine between consecutive test points. (The paper's constant: the derivative of
`G` is `H`-Lipschitz with `H < 40L` and the chord error is `H h²/8`; the derivative-free tangent bound used
here costs a factor 2 in each tangent error, and the actual slopes give `K ≤ 6.3 L`, well inside `20 L`.)
The active expression is constant, and `f_i` is affine on each cell.
-/

namespace LeanProofs.E142.SignedTower

open MeasureTheory

/-- The tangent error of a primitive of an `L`-Lipschitz function. -/
theorem tangent_bound {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y|)
    (hc : ContinuousOn f I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    |(∫ x in a..b, f x) - f a * (b - a)| ≤ L * (b - a) ^ 2 := by
  have hint : IntervalIntegrable f volume a b := (hc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have e : (∫ x in a..b, f x) - f a * (b - a) = ∫ x in a..b, (f x - f a) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]; ring
  rw [e]
  have hb' : ∀ x ∈ Set.uIoc a b, ‖f x - f a‖ ≤ L * |b - a| := by
    intro x hx
    have hx' : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
    have hxI : x ∈ I := Set.uIcc_subset_Icc ha hb hx'
    rw [Real.norm_eq_abs]
    calc |f x - f a| ≤ L * |x - a| := hf x hxI a ha
      _ ≤ L * |b - a| := mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hx') hL
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb'
  rw [Real.norm_eq_abs] at this
  calc _ ≤ L * |b - a| * |b - a| := this
    _ = L * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- The increment of `∫_{α(z)}^{β(z)} f` for affine `α, β`. -/
theorem psi_incr {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y|)
    (hc : ContinuousOn f I) {a a' b b' α1 β1 dz : ℝ} (ha : a ∈ I) (ha' : a' ∈ I) (hb : b ∈ I) (hb' : b' ∈ I)
    (hα : a' = a + α1 * dz) (hβ : b' = b + β1 * dz) :
    (∫ x in a'..b', f x) ≤ (∫ x in a..b, f x) + (f b * β1 - f a * α1) * dz + L * (α1 ^ 2 + β1 ^ 2) * dz ^ 2 := by
  have hint : ∀ x y, x ∈ I → y ∈ I → IntervalIntegrable f volume x y := fun x y hx hy =>
    (hc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have e : (∫ x in a'..b', f x) = (∫ x in a..b, f x) + (∫ x in b..b', f x) - ∫ x in a..a', f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a' a ha' ha) (hint a b' ha hb'),
      ← intervalIntegral.integral_add_adjacent_intervals (hint a b ha hb) (hint b b' hb hb'),
      intervalIntegral.integral_symm a a']
    ring
  have t1 := tangent_bound hL hf hc hb hb'
  have t2 := tangent_bound hL hf hc ha ha'
  rw [abs_le] at t1 t2
  rw [e]
  rw [hβ] at t1; rw [hα] at t2
  rw [hβ, hα]
  nlinarith [t1.2, t2.1]

/-- "good" at `z`: the test inequality `5L/n² + λ f_i(z) ≤ G_i(z)`. -/
def good (i : Fin 2) (z : ℝ) : Prop := allow + lam * fW i z ≤ Tin i z

theorem allow_pos : 0 ≤ allow := by unfold allow; positivity

/-- The chord step on `[za, zb]` inside a cell and a region. -/
theorem chord_step (i : Fin 2) {za zb z : ℝ} (hza : za ≤ z) (hzb : z ≤ zb) (hh : zb - za ≤ 1 / n)
    {A1 B1 D1 E1 m : ℝ}
    (hκ : 1 / (2 * w) * (A1 ^ 2 + B1 ^ 2) + 1 / (4 * w) * (D1 ^ 2 + E1 ^ 2) ≤ 20)
    (haff : ∀ x ∈ Set.Icc za zb, ∀ x' ∈ Set.Icc za zb,
      eA i x' = eA i x + A1 * (x' - x) ∧ eB i x' = eB i x + B1 * (x' - x) ∧
      eD i x' = eD i x + D1 * (x' - x) ∧ eE i x' = eE i x + E1 * (x' - x))
    (hI : ∀ x ∈ Set.Icc za zb, eA i x ∈ I ∧ eB i x ∈ I ∧ eD i x ∈ I ∧ eE i x ∈ I)
    (hf : ∀ x ∈ Set.Icc za zb, ∀ x' ∈ Set.Icc za zb, fW i x' = fW i x + m * (x' - x))
    (ga : good i za) (gb : good i zb) : lam * fW i z ≤ Tin i z := by
  set L : ℝ := n * (maxd0 : ℝ) with hLdef
  have hL : 0 ≤ L := by positivity
  have hz : z ∈ Set.Icc za zb := ⟨hza, hzb⟩
  have hwp := w_pos
  -- the tangent inequalities at `za` and `zb`
  have key : ∀ x' ∈ Set.Icc za zb, Tin i x' ≤ Tin i z +
      (1 / (2 * w) * (fW 0 (eB i z) * B1 - fW 0 (eA i z) * A1) +
        1 / (4 * w) * (fW 0 (eE i z) * E1 - fW 0 (eD i z) * D1)) * (x' - z) +
      L * (1 / (2 * w) * (A1 ^ 2 + B1 ^ 2) + 1 / (4 * w) * (D1 ^ 2 + E1 ^ 2)) * (x' - z) ^ 2 := by
    intro x' hx'
    obtain ⟨hA, hB, hD, hE⟩ := haff z hz x' hx'
    obtain ⟨iA, iB, iD, iE⟩ := hI z hz
    obtain ⟨iA', iB', iD', iE'⟩ := hI x' hx'
    have p1 := psi_incr hL fW0_lip (fW_continuousOn 0) iA iA' iB iB' hA hB
    have p2 := psi_incr hL fW0_lip (fW_continuousOn 0) iD iD' iE iE' hD hE
    unfold Tin
    have c1 : 0 < 1 / (2 * w) := by positivity
    have c2 : 0 < 1 / (4 * w) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left p1 c1.le, mul_le_mul_of_nonneg_left p2 c2.le]
  set γ := 1 / (2 * w) * (fW 0 (eB i z) * B1 - fW 0 (eA i z) * A1) +
        1 / (4 * w) * (fW 0 (eE i z) * E1 - fW 0 (eD i z) * D1)
  set κ := 1 / (2 * w) * (A1 ^ 2 + B1 ^ 2) + 1 / (4 * w) * (D1 ^ 2 + E1 ^ 2)
  have hκ0 : 0 ≤ κ := by positivity
  have ka := key za ⟨le_rfl, hza.trans hzb⟩
  have kb := key zb ⟨hza.trans hzb, le_rfl⟩
  have fa := hf z hz za ⟨le_rfl, hza.trans hzb⟩
  have fb := hf z hz zb ⟨hza.trans hzb, le_rfl⟩
  unfold good at ga gb
  set s := z - za
  set s' := zb - z
  have hs : 0 ≤ s := by simp only [s]; linarith
  have hs' : 0 ≤ s' := by simp only [s']; linarith
  -- `K s s' ≤ allow`
  have hK : L * κ * (s * s') ≤ allow := by
    have h1 : s * s' ≤ (1 / (n : ℝ)) ^ 2 / 4 := by
      have : s + s' ≤ 1 / n := by simp only [s, s']; linarith
      nlinarith [sq_nonneg (s - s')]
    have h2 : L * κ * (s * s') ≤ L * 20 * ((1 / (n : ℝ)) ^ 2 / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hκ hL) h1 (by positivity) (by positivity)
    calc L * κ * (s * s') ≤ L * 20 * ((1 / (n : ℝ)) ^ 2 / 4) := h2
      _ = allow := by simp only [hLdef, allow, n_real]; ring
  rcases eq_or_lt_of_le (add_nonneg hs hs') with h0 | h0
  · have : za = z := by simp only [s, s'] at h0; linarith
    rw [← this]; linarith [allow_pos]
  · -- `s' G(za) + s G(zb) ≤ (s + s') G(z) + K s s' (s + s')`
    have hza' : za - z = -s := by simp only [s]; ring
    rw [hza'] at ka fa
    have comb : s' * Tin i za + s * Tin i zb ≤ (s + s') * Tin i z + L * κ * (s * s') * (s + s') := by
      have := add_le_add (mul_le_mul_of_nonneg_left ka hs') (mul_le_mul_of_nonneg_left kb hs)
      linarith
    have comb2 : (s + s') * (allow + lam * fW i z) ≤ s' * Tin i za + s * Tin i zb := by
      rw [fa] at ga; rw [fb] at gb
      have := add_le_add (mul_le_mul_of_nonneg_left ga hs') (mul_le_mul_of_nonneg_left gb hs)
      linarith
    have : (s + s') * (allow + lam * fW i z) ≤ (s + s') * (Tin i z + allow) := by
      have := mul_le_mul_of_nonneg_left hK h0.le
      linarith
    have := le_of_mul_le_mul_left this h0
    linarith

end LeanProofs.E142.SignedTower
