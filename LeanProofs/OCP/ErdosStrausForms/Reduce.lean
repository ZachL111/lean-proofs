import LeanProofs.OCP.ErdosStrausForms.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas

/-! Lemmas for Lemma 3 of erdos-straus-forms (positive binary forms). The two identities (I1) determinant and
(I2) change of basis; the bound `3A² ≤ 4D`; validity of returned pairs; the rectangle bound; reduction of the
form `R = [[e, h], [h, (h² + D)/e]]` by a shortest vector; the shortest vectors of a loop form. -/

namespace LeanProofs.OCP.ErdosStrausForms


/-- (I1) the determinant identity. -/
theorem D7_det_id (A B C a b c d : ℤ) :
    bil A B C a b a b * bil A B C c d c d - bil A B C a b c d ^ 2 = (A * C - B ^ 2) * (a * d - b * c) ^ 2 := by
  unfold bil; ring

/-- (I2) change of basis. -/
theorem D7_change (A B C p q r s x y x' y' : ℤ) :
    bil (bil A B C p q p q) (bil A B C p q r s) (bil A B C r s r s) x y x' y' =
      bil A B C (x * p + y * r) (x * q + y * s) (x' * p + y' * r) (x' * q + y' * s) := by
  unfold bil; ring

theorem D7_part1 (D A B C : ℤ) (h : IsLoopForm D A B C) : 3 * A ^ 2 ≤ 4 * D := by
  obtain ⟨hD, h2B, hAC, hA⟩ := h
  have h1 : (2 * B) ^ 2 ≤ A ^ 2 := by
    have := sq_le_sq' (abs_le.mp h2B).1 (abs_le.mp h2B).2
    simpa using this
  nlinarith

theorem D7_part2 (D L A B C a b e h : ℤ) (hQ : IsLoopForm D A B C) (hR : Returns D L A B C a b e h) :
    Valid D L e h := by
  obtain ⟨hD, -, -, -⟩ := hQ
  obtain ⟨he, he2, heL, hg, c, d, hdet, hh⟩ := hR
  have epos : 0 < e := by omega
  refine ⟨he2, heL, ?_, ?_, hg, ?_⟩
  · rw [hh]; exact Int.emod_nonneg _ epos.ne'
  · rw [hh]; exact Int.emod_lt_of_pos _ epos
  · have key := D7_det_id A B C a b c d
    rw [hdet, hD, ← he] at key
    have hk := Int.emod_add_mul_ediv (bil A B C a b c d) e
    rw [← hh] at hk
    refine ⟨bil A B C c d c d - 2 * bil A B C a b c d * (bil A B C a b c d / e) +
      e * (bil A B C a b c d / e) ^ 2, ?_⟩
    linear_combination (h + bil A B C a b c d - e * (bil A B C a b c d / e)) * hk - key

/-- On a loop form, `2 Q(a, b) ≥ A a² + C b²`. -/
theorem D7_rect (D A B C a b : ℤ) (hQ : IsLoopForm D A B C) :
    A * a ^ 2 + C * b ^ 2 ≤ 2 * bil A B C a b a b := by
  obtain ⟨-, h2B, hAC, hA⟩ := hQ
  unfold bil
  have hab := abs_nonneg (a * b)
  have h1 : -(A * |a * b|) ≤ 2 * B * (a * b) := by
    have := abs_le.mp h2B
    rcases abs_cases (a * b) with ⟨h, hn⟩ | ⟨h, hn⟩ <;> rw [h] <;> nlinarith
  have h2 : 0 ≤ A * (|a| - |b|) ^ 2 := by positivity
  have h3 : |a * b| = |a| * |b| := abs_mul a b
  have h4 : |a| ^ 2 = a ^ 2 := sq_abs a
  have h5 : |b| ^ 2 = b ^ 2 := sq_abs b
  nlinarith [sq_nonneg b]

/-- A reduced form takes values at least `A (a² - |ab| + b²)`. -/
theorem D7_lower (D A B C a b : ℤ) (hQ : IsLoopForm D A B C) :
    A * (a ^ 2 - |a * b| + b ^ 2) ≤ bil A B C a b a b := by
  obtain ⟨-, h2B, hAC, hA⟩ := hQ
  unfold bil
  have h1 : -(A * |a * b|) ≤ 2 * B * (a * b) := by
    have := abs_le.mp h2B
    rcases abs_cases (a * b) with ⟨h, hn⟩ | ⟨h, hn⟩ <;> rw [h] <;> nlinarith
  nlinarith [sq_nonneg b]

/-- `e R(x, y) = (e x + h y)² + D y²` when `e c₀ = h² + D`. -/
theorem D7_pos (D e h c0 x y : ℤ) (hD : 1 ≤ D) (he : 0 < e) (hc : e * c0 = h ^ 2 + D)
    (hxy : ¬ (x = 0 ∧ y = 0)) : 0 < bil e h c0 x y x y := by
  have key : e * bil e h c0 x y x y = (e * x + h * y) ^ 2 + D * y ^ 2 := by
    unfold bil; linear_combination y ^ 2 * hc
  apply pos_of_mul_pos_right _ he.le
  rw [key]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hx => hxy ⟨hx, hy⟩
    subst hy
    have hex : e * x ≠ 0 := mul_ne_zero he.ne' hx
    have := lt_of_le_of_ne (sq_nonneg (e * x)) (Ne.symm (pow_ne_zero 2 hex))
    simpa using this
  · have h1 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
    nlinarith [sq_nonneg (e * x + h * y)]

/-- Reduction of the positive form `R = [[e, h], [h, c₀]]`: a basis `(p, q), (r, s)` of determinant one in
which `R` is a loop form, whose first vector has the least value of `R` on nonzero vectors. -/
theorem D7_reduce (D e h c0 : ℤ) (hD : 1 ≤ D) (he : 0 < e) (hc : e * c0 = h ^ 2 + D) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧
      IsLoopForm D (bil e h c0 p q p q) (bil e h c0 p q r s) (bil e h c0 r s r s) ∧
      ∀ x y : ℤ, ¬ (x = 0 ∧ y = 0) → bil e h c0 p q p q ≤ bil e h c0 x y x y := by
  classical
  have hP : ∃ n : ℕ, ∃ x y : ℤ, ¬ (x = 0 ∧ y = 0) ∧ bil e h c0 x y x y = n := by
    refine ⟨e.toNat, 1, 0, by simp, ?_⟩
    rw [Int.toNat_of_nonneg he.le]; unfold bil; ring
  obtain ⟨p, q, hpq, hval⟩ := Nat.find_spec hP
  have hmin : ∀ x y : ℤ, ¬ (x = 0 ∧ y = 0) → bil e h c0 p q p q ≤ bil e h c0 x y x y := by
    intro x y hxy
    have hpos := D7_pos D e h c0 x y hD he hc hxy
    have := Nat.find_min' hP ⟨x, y, hxy, (Int.toNat_of_nonneg hpos.le).symm⟩
    rw [hval]; omega
  have hA0 : 0 < bil e h c0 p q p q := D7_pos D e h c0 p q hD he hc hpq
  -- the minimizer is primitive
  have hg : Int.gcd p q = 1 := by
    by_contra hne
    have hg0 : Int.gcd p q ≠ 0 := by
      intro h0; exact hpq ⟨Int.eq_zero_of_gcd_eq_zero_left h0, Int.eq_zero_of_gcd_eq_zero_right h0⟩
    obtain ⟨G, hG⟩ : ∃ G : ℤ, G = (Int.gcd p q : ℤ) := ⟨_, rfl⟩
    have hg2 : (2 : ℤ) ≤ G := by omega
    obtain ⟨p', hp'⟩ := (Int.gcd_dvd_left (a := p) (b := q))
    obtain ⟨q', hq'⟩ := (Int.gcd_dvd_right (a := p) (b := q))
    rw [← hG] at hp' hq'
    have hpq' : ¬ (p' = 0 ∧ q' = 0) := by
      rintro ⟨h1, h2⟩; apply hpq; rw [hp', hq', h1, h2]; simp
    have h1 := hmin p' q' hpq'
    have h2 : bil e h c0 p q p q = G ^ 2 * bil e h c0 p' q' p' q' := by
      rw [hp', hq']; unfold bil; ring
    have h3 : 0 < bil e h c0 p' q' p' q' := D7_pos D e h c0 p' q' hD he hc hpq'
    have h4 : (4 : ℤ) ≤ G ^ 2 := by nlinarith
    nlinarith
  -- Bézout
  have hbez := Int.gcd_eq_gcd_ab p q
  rw [hg] at hbez
  push_cast at hbez
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℤ, r0 = -Int.gcdB p q := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℤ, s0 = Int.gcdA p q := ⟨_, rfl⟩
  have hdet0 : p * s0 - q * r0 = 1 := by rw [hr0, hs0]; linear_combination -hbez
  -- shift
  obtain ⟨A0, hA0d⟩ : ∃ A0 : ℤ, A0 = bil e h c0 p q p q := ⟨_, rfl⟩
  obtain ⟨B0, hB0d⟩ : ∃ B0 : ℤ, B0 = bil e h c0 p q r0 s0 := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ qq : ℤ, qq = (2 * B0 + A0) / (2 * A0) := ⟨_, rfl⟩
  have hrem := Int.emod_add_mul_ediv (2 * B0 + A0) (2 * A0)
  have hr0' := Int.emod_nonneg (2 * B0 + A0) (show (2 * A0) ≠ 0 by omega)
  have hr1' := Int.emod_lt_of_pos (2 * B0 + A0) (show 0 < 2 * A0 by omega)
  rw [← hqq] at hrem
  obtain ⟨r1, hr1⟩ : ∃ r1 : ℤ, r1 = r0 - qq * p := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℤ, s1 = s0 - qq * q := ⟨_, rfl⟩
  have hdet : p * s1 - q * r1 = 1 := by rw [hr1, hs1]; linear_combination hdet0
  have hB1 : bil e h c0 p q r1 s1 = B0 - qq * A0 := by
    rw [hr1, hs1, hB0d, hA0d]; unfold bil; ring
  refine ⟨p, q, r1, s1, hdet, ⟨?_, ?_, ?_, hA0⟩, hmin⟩
  · have := D7_det_id e h c0 p q r1 s1
    rw [hdet] at this
    linear_combination this + hc
  · rw [hB1, abs_le]; constructor <;> linarith
  · apply hmin
    rintro ⟨h1, h2⟩
    rw [h1, h2] at hdet; simp at hdet


theorem D7_one_le (a b : ℤ) (hab : ¬ (a = 0 ∧ b = 0)) : 1 ≤ a ^ 2 - |a * b| + b ^ 2 := by
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hne : 1 ≤ |a| ∨ 1 ≤ |b| := by
    by_contra hc; push_neg at hc; apply hab; constructor
    · exact abs_eq_zero.mp (by omega)
    · exact abs_eq_zero.mp (by omega)
  rcases le_total |a| |b| with h | h <;> rcases hne with h1 | h1 <;> nlinarith

/-- The shortest vectors of a loop form. -/
def D7_six (B : ℤ) : Finset (ℤ × ℤ) :=
  if B < 0 then {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
  else {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

theorem D7_six_card (B : ℤ) : (D7_six B).card = 6 := by
  unfold D7_six; split_ifs <;> decide

theorem D7_short (D A B C x y : ℤ) (hQ : IsLoopForm D A B C) (hxy : ¬ (x = 0 ∧ y = 0))
    (hv : bil A B C x y x y = A) : (x, y) ∈ D7_six B := by
  have hlow := D7_lower D A B C x y hQ
  obtain ⟨hD, h2B, hAC, hA⟩ := hQ
  have h1 : x ^ 2 - |x * y| + y ^ 2 ≤ 1 := by
    rw [hv] at hlow
    by_contra hc; push_neg at hc; nlinarith
  have hx : |x| ≤ 1 := by
    rw [abs_mul, ← sq_abs x, ← sq_abs y] at h1
    nlinarith [sq_nonneg (2 * |y| - |x|), abs_nonneg x, abs_nonneg y]
  have hy : |y| ≤ 1 := by
    rw [abs_mul, ← sq_abs x, ← sq_abs y] at h1
    nlinarith [sq_nonneg (2 * |x| - |y|), abs_nonneg x, abs_nonneg y]
  rw [abs_le] at hx hy h2B
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  unfold D7_six
  interval_cases x <;> interval_cases y <;> simp [bil] at hv hxy ⊢ <;> split_ifs <;> simp <;> omega

/-- For the step at `(A, B, C, a, b)` with `det[(a,b),(c,d)] = 1`, the pulled-back form
`R = [[Q(a,b), bil], [bil, Q(c,d)]]` gives back `A, B, C` on the columns of the inverse basis. -/
theorem D7_inv (A B C a b c d : ℤ) (hdet : a * d - b * c = 1) :
    bil (bil A B C a b a b) (bil A B C a b c d) (bil A B C c d c d) d (-b) d (-b) = A ∧
    bil (bil A B C a b a b) (bil A B C a b c d) (bil A B C c d c d) d (-b) (-c) a = B ∧
    bil (bil A B C a b a b) (bil A B C a b c d) (bil A B C c d c d) (-c) a (-c) a = C := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold bil
  · linear_combination A * (a * d - b * c + 1) * hdet
  · linear_combination B * (a * d - b * c + 1) * hdet
  · linear_combination C * (a * d - b * c + 1) * hdet

end LeanProofs.OCP.ErdosStrausForms
