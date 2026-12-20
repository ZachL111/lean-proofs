import LeanProofs.OCP.ErdosStrausForms.Reduce

/-! Lemma 3 of erdos-straus-forms (page 2): the enumeration by reduced positive binary forms generates exactly the
valid pairs `(e, h)`, each between one and twelve times. Route of the paper: completeness by reducing
`R = [[e, h], [h, (h² + D)/e]]` with a shortest vector; the multiplicity by normalizing `v` so that `wᵀQv = h`,
which makes `[w, v]⁻¹` a reducing basis of `R`, whose first column is one of at most six shortest vectors and
whose second column is one of at most two shifts. -/

namespace LeanProofs.OCP.ErdosStrausForms

/-- The step determined by a shortest vector `m = (m₁, m₂)` of `R = [[e, h], [h, c₀]]` and an index `k`: the
second vector is the Bézout complement of `m` shifted by `k - ⌊(2β + A₀)/(2A₀)⌋` times `m`. -/
def D7_out (e h c0 A0 m1 m2 k : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let ux := -Int.gcdB m1 m2
  let uy := Int.gcdA m1 m2
  let t := k - (2 * bil e h c0 m1 m2 ux uy + A0) / (2 * A0)
  (bil e h c0 m1 m2 m1 m2, bil e h c0 m1 m2 (ux + t * m1) (uy + t * m2),
    bil e h c0 (ux + t * m1) (uy + t * m2) (ux + t * m1) (uy + t * m2), uy + t * m2, -m2)

/-- The same, with the shortest vector given by its coordinates `z.1` in the reduced basis `(p, q), (r, s)`. -/
def D7_phi (e h c0 p q r s : ℤ) (z : (ℤ × ℤ) × ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  D7_out e h c0 (bil e h c0 p q p q) (p * z.1.1 + r * z.1.2) (q * z.1.1 + s * z.1.2) z.2

theorem D7_complete (D L e h : ℤ) (hD : 1 ≤ D) (hv : Valid D L e h) : (steps D L e h).Nonempty := by
  obtain ⟨he2, heL, h0, hlt, hg, hdvd⟩ := hv
  have he : 0 < e := by omega
  obtain ⟨c0, hc0⟩ := hdvd
  have hc : e * c0 = h ^ 2 + D := hc0.symm
  obtain ⟨p, q, r, s, hdet, hQ, -⟩ := D7_reduce D e h c0 hD he hc
  have hQ' := hQ
  obtain ⟨-, -, hAC, hA⟩ := hQ'
  -- `w = (s, -q)`, `v = (-r, p)`
  have hw : bil (bil e h c0 p q p q) (bil e h c0 p q r s) (bil e h c0 r s r s) s (-q) s (-q) = e := by
    rw [D7_change]
    have h1 : s * p + -q * r = 1 := by linear_combination hdet
    have h2 : s * q + -q * s = 0 := by ring
    rw [h1, h2]; unfold bil; ring
  have hwv : bil (bil e h c0 p q p q) (bil e h c0 p q r s) (bil e h c0 r s r s) s (-q) (-r) p = h := by
    rw [D7_change]
    have h1 : s * p + -q * r = 1 := by linear_combination hdet
    have h2 : s * q + -q * s = 0 := by ring
    have h3 : -r * p + p * r = 0 := by ring
    have h4 : -r * q + p * s = 1 := by linear_combination hdet
    rw [h1, h2, h3, h4]; unfold bil; ring
  refine ⟨(bil e h c0 p q p q, bil e h c0 p q r s, bil e h c0 r s r s, s, -q), hQ, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Int.isCoprime_iff_gcd_eq_one.mp
    exact ⟨p, r, by linear_combination hdet⟩
  · have := D7_rect D _ _ _ s (-q) hQ
    rw [hw] at this
    nlinarith [sq_nonneg q]
  · have := D7_rect D _ _ _ s (-q) hQ
    rw [hw] at this
    nlinarith [sq_nonneg s]
  · refine ⟨hw.symm, he2, heL, hg, -r, p, by linear_combination hdet, ?_⟩
    rw [hwv, Int.emod_eq_of_lt h0 hlt]

theorem D7_mult (D L e h : ℤ) (hD : 1 ≤ D) (hv : Valid D L e h) :
    ∃ F : Finset (ℤ × ℤ × ℤ × ℤ × ℤ), steps D L e h ⊆ ↑F ∧ F.card ≤ 12 := by
  obtain ⟨he2, heL, h0, hlt, hg, hdvd⟩ := hv
  have he : 0 < e := by omega
  obtain ⟨c0, hc0⟩ := hdvd
  have hc : e * c0 = h ^ 2 + D := hc0.symm
  obtain ⟨p, q, r, s, hdet, hQ0, hmin⟩ := D7_reduce D e h c0 hD he hc
  have hQ0' := hQ0
  obtain ⟨-, -, -, hA0pos⟩ := hQ0'
  refine ⟨(D7_six (bil e h c0 p q r s) ×ˢ ({0, 1} : Finset ℤ)).image (D7_phi e h c0 p q r s), ?_, ?_⟩
  swap
  · refine (Finset.card_image_le).trans ?_
    rw [Finset.card_product, D7_six_card, Finset.card_pair (by norm_num : (0:ℤ) ≠ 1)]
  rintro ⟨A, B, C, a, b⟩ ⟨hQ, -, hret⟩
  obtain ⟨hee, -, -, -, c, d, hdet1, hh⟩ := hret
  simp only at hQ hee hh hdet1
  -- normalize `v`
  obtain ⟨kk, hkk⟩ : ∃ kk : ℤ, kk = bil A B C a b c d / e := ⟨_, rfl⟩
  have hdm := Int.emod_add_mul_ediv (bil A B C a b c d) e
  rw [← hh, ← hkk] at hdm
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = c - kk * a := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : ℤ, d' = d - kk * b := ⟨_, rfl⟩
  have hdet2 : a * d' - b * c' = 1 := by rw [hc', hd']; linear_combination hdet1
  have hbil : bil A B C a b c' d' = h := by
    rw [hc', hd']
    have : bil A B C a b (c - kk * a) (d - kk * b) = bil A B C a b c d - kk * bil A B C a b a b := by
      unfold bil; ring
    rw [this, ← hee]; linear_combination -hdm
  have hQc : bil A B C c' d' c' d' = c0 := by
    have key := D7_det_id A B C a b c' d'
    rw [hdet2, hQ.1, ← hee, hbil] at key
    have : e * bil A B C c' d' c' d' = e * c0 := by linear_combination key - hc
    exact mul_left_cancel₀ he.ne' this
  obtain ⟨hRA, hRB, hRC⟩ := D7_inv A B C a b c' d' hdet2
  rw [← hee, hbil, hQc] at hRA hRB hRC
  have hm1 : ¬ (d' = 0 ∧ -b = 0) := by
    rintro ⟨h1, h2⟩; have : b = 0 := by omega
    rw [h1, this] at hdet2; simp at hdet2
  -- `A` is the least value `A₀ = R(p, q)`
  have hAA0 : A = bil e h c0 p q p q := by
    apply le_antisymm
    · have hch := D7_change A B C a b c' d' p q p q
      rw [← hee, hbil, hQc] at hch
      rw [hch]
      have hnz : ¬ (p * a + q * c' = 0 ∧ p * b + q * d' = 0) := by
        rintro ⟨h1, h2⟩
        have hp : p = 0 := by linear_combination d' * h1 - c' * h2 - p * hdet2
        have hq : q = 0 := by linear_combination -b * h1 + a * h2 - q * hdet2
        rw [hp, hq] at hdet; simp at hdet
      have h1 := D7_lower D A B C (p * a + q * c') (p * b + q * d') hQ
      have h2 := D7_one_le (p * a + q * c') (p * b + q * d') hnz
      have hA : 0 < A := hQ.2.2.2
      nlinarith
    · rw [← hRA]; exact hmin d' (-b) hm1
  -- coordinates of the shortest vector `(d', -b)` in the reduced basis
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℤ, x1 = s * d' - r * (-b) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℤ, x2 = -q * d' + p * (-b) := ⟨_, rfl⟩
  have hm1x : p * x1 + r * x2 = d' := by rw [hx1, hx2]; linear_combination d' * hdet
  have hm1y : q * x1 + s * x2 = -b := by rw [hx1, hx2]; linear_combination (-b) * hdet
  have hx : (x1, x2) ∈ D7_six (bil e h c0 p q r s) := by
    apply D7_short D _ _ _ x1 x2 hQ0
    · rintro ⟨h1, h2⟩; apply hm1; rw [← hm1x, ← hm1y, h1, h2]; simp
    · rw [D7_change, mul_comm x1 p, mul_comm x2 r, mul_comm x1 q, mul_comm x2 s, hm1x, hm1y, hRA, hAA0]
  -- the Bézout complement and the shift index
  have hcop : Int.gcd d' (-b) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    exact ⟨a, c', by linear_combination hdet2⟩
  have hbez := Int.gcd_eq_gcd_ab d' (-b)
  rw [hcop] at hbez; push_cast at hbez
  set ux := -Int.gcdB d' (-b) with hux
  set uy := Int.gcdA d' (-b) with huy
  set A0 := bil e h c0 p q p q with hA0
  set β := bil e h c0 d' (-b) ux uy with hβ
  set qq := (2 * β + A0) / (2 * A0) with hqq
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (-c') * uy - a * ux := ⟨_, rfl⟩
  have hc'' : -c' = ux + t * d' := by
    rw [ht, hux, huy]; linear_combination (-c') * hbez - (Int.gcdB d' (-b)) * hdet2
  have ha'' : a = uy + t * (-b) := by
    rw [ht, hux, huy]; linear_combination a * hbez + (Int.gcdA d' (-b)) * hdet2
  have hBt : B = β + t * A0 := by
    rw [← hRB, hc'', ha'', hβ, ← hAA0, ← hRA]; unfold bil; ring
  have hrem := Int.emod_add_mul_ediv (2 * β + A0) (2 * A0)
  have hr0 := Int.emod_nonneg (2 * β + A0) (show (2 * A0) ≠ 0 by omega)
  have hr1 := Int.emod_lt_of_pos (2 * β + A0) (show 0 < 2 * A0 by omega)
  rw [← hqq] at hrem
  have h2B := abs_le.mp hQ.2.1
  rw [hBt, hAA0] at h2B
  have hA0p : 0 < A0 := hA0pos
  have hk0 : 0 ≤ t + qq := by
    by_contra hk; push_neg at hk
    have : A0 * (t + qq) ≤ A0 * (-1) := mul_le_mul_of_nonneg_left (by omega) hA0p.le
    linarith
  have hk1 : t + qq ≤ 1 := by
    by_contra hk; push_neg at hk
    have : A0 * 2 ≤ A0 * (t + qq) := mul_le_mul_of_nonneg_left (by omega) hA0p.le
    linarith
  refine Finset.mem_image.mpr ⟨((x1, x2), t + qq), Finset.mem_product.mpr ⟨hx, ?_⟩, ?_⟩
  · have : t + qq = 0 ∨ t + qq = 1 := by omega
    rcases this with h | h <;> simp [h]
  · simp only [D7_phi, D7_out]
    rw [hm1x, hm1y]
    have htt : t + qq - (2 * bil e h c0 d' (-b) (-Int.gcdB d' (-b)) (Int.gcdA d' (-b)) +
        bil e h c0 p q p q) / (2 * bil e h c0 p q p q) = t := by
      rw [← hux, ← huy, ← hβ, ← hA0, ← hqq]; ring
    rw [htt, ← hux, ← huy, ← hc'', ← ha'', hRA, hRB, hRC]
    simp

theorem lemma_3 : Lemma_3 := by
  intro D L hD _hL
  refine ⟨fun A B C h => D7_part1 D A B C h, fun A B C a b e h hQ _ hR => D7_part2 D L A B C a b e h hQ hR, ?_⟩
  intro e h hv
  obtain ⟨F, hF, hcard⟩ := D7_mult D L e h hD hv
  have hfin : (steps D L e h).Finite := F.finite_toSet.subset hF
  refine ⟨?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos hfin |>.mpr (D7_complete D L e h hD hv)).ne'
  · calc (steps D L e h).ncard ≤ (↑F : Set _).ncard := Set.ncard_le_ncard hF F.finite_toSet
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ 12 := hcard

end LeanProofs.OCP.ErdosStrausForms
