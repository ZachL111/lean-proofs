import LeanProofs.OCP.Erdos470ISquares.WeirdSquares


namespace LeanProofs.OCP.Erdos470ISquares


/-!
# Prime powers and one bounded divisor-sum test

A general descent in base q, including Proposition 3 of the paper and
a two-target test for extensions of odd weird numbers of excess 7 or 11.
-/

namespace WeirdSquares

open Finset

/-- Subset sum of all positive divisors, with the number itself now allowed. -/
def AllRep (c t : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ c.divisors ∧ ∑ d ∈ s, d = t

variable {q c m a j K t : ℕ}

lemma allRep_le (h : AllRep c t) : t ≤ σ c := by
  obtain ⟨s, hs, rfl⟩ := h
  exact sum_le_sum_of_subset hs

lemma rep_le (h : Rep c t) : t + c ≤ σ c := by
  obtain ⟨s, hs, rfl⟩ := h
  unfold σ
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact Nat.add_le_add_right (sum_le_sum_of_subset hs) _

lemma lift_rep (h : Rep c c) (hm : 0 < m) : Rep (m*c) (m*c) := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨s.image (fun d => m*d), ?_, (scale_sum s hm).trans (congrArg (m * ·) he)⟩
  intro d hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
  obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hs hx)
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left m h1, Nat.mul_lt_mul_of_pos_left h2 hm⟩

lemma lift_abundant (hc : 0 < c) (h : 2*c < σ c) (hm : 0 < m) :
    2*(m*c) < σ (m*c) := by
  calc
    _ = m*(2*c) := mul_left_comm _ _ _
    _ < m * σ c := Nat.mul_lt_mul_of_pos_left h hm
    _ = ∑ d ∈ c.divisors.image (fun x => m*x), d := (scale_sum _ hm).symm
    _ ≤ _ := sum_le_sum_of_subset (scale_divisors (Nat.mul_pos hm hc).ne' rfl)

/-- The digits with q absent lie among divisors of c. -/
lemma digit_dvd (hq : q.Prime) {d : ℕ} (hd : d ∣ q^a*c) (hqd : ¬q ∣ d) : d ∣ c :=
  ((hq.coprime_iff_not_dvd.mpr hqd).symm.pow_right a).dvd_of_dvd_mul_left hd

/-- Divide a whole block of divisors by q when every summand permits it. -/
lemma divide_block (hq : 0 < q) {s : Finset ℕ} (hs : s ⊆ (q*m).properDivisors)
    (hd : ∀ d ∈ s, q ∣ d) (he : ∑ d ∈ s, d = q*m) : Rep m m := by
  let u := s.image (fun x => x/q)
  have hu : u ⊆ m.properDivisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨h₁, h₂⟩ := Nat.mem_properDivisors.mp (hs hx)
    apply Nat.mem_properDivisors.mpr
    constructor
    · apply Nat.dvd_of_mul_dvd_mul_left hq
      rw [Nat.mul_div_cancel' (hd x hx)]
      exact h₁
    · apply Nat.lt_of_mul_lt_mul_left (a := q)
      rw [Nat.mul_div_cancel' (hd x hx)]
      exact h₂
  have hu' : u.image (fun y => q*y) = s := by
    unfold u
    rw [image_image]
    calc
      _ = s.image id := image_congr (fun x hx => Nat.mul_div_cancel' (hd x hx))
      _ = s := image_id
  refine ⟨u, hu, Nat.eq_of_mul_eq_mul_left hq ?_⟩
  rw [← scale_sum u hq, hu', he]

/-- In any representation, either division by q gives the previous power,
or the sum of the q-free terms is a nonzero multiple of q. -/
theorem digit_descent (hc : 0 < c) (hq : q.Prime)
    (hr : Rep (q^(a+1)*c) (q^(a+1)*c)) :
    Rep (q^a*c) (q^a*c) ∨ ∃ j, 0 < j ∧ AllRep c (q*j) := by
  obtain ⟨s, hs, he⟩ := hr
  let f := fun d : ℕ => q ∣ d
  let _ : DecidablePred f := fun d => inferInstanceAs (Decidable (q ∣ d))
  let u := s.filter f
  let v := s.filter (fun d => ¬f d)
  have hv : v ⊆ c.divisors := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hd
    have hd' := (Nat.mem_properDivisors.mp (hs h₁)).1
    exact Nat.mem_divisors.mpr ⟨digit_dvd hq hd' h₂, hc.ne'⟩
  have hsplit : (∑ d ∈ u, d) + (∑ d ∈ v, d) = q*(q^a*c) := by
    unfold u v
    rw [sum_filter_add_sum_filter_not, he, pow_succ', mul_assoc]
  have hu : ∀ d ∈ u, q ∣ d := fun _ hd => (mem_filter.mp hd).2
  by_cases hz : (∑ d ∈ v, d) = 0
  · left
    apply divide_block hq.pos _ hu
    · omega
    · rw [pow_succ', mul_assoc] at hs
      exact Subset.trans (filter_subset _ _) hs
  · right
    have hud : q ∣ ∑ d ∈ u, d := dvd_sum hu
    have hvd : q ∣ ∑ d ∈ v, d := by
      rw [← Nat.dvd_add_right hud, hsplit]
      exact dvd_mul_right _ _
    obtain ⟨j, hj⟩ := hvd
    refine ⟨j, ?_, v, hv, hj⟩
    apply Nat.pos_of_ne_zero
    intro hj0
    rw [hj0, mul_zero] at hj
    contradiction

lemma unscaled_disjoint (hqc : ¬q ∣ c) {s t : Finset ℕ} (hs : s ⊆ c.divisors) :
    Disjoint s (t.image (fun d => q*d)) := by
  apply disjoint_left.mpr
  intro d hd hmem
  obtain ⟨x, _, rfl⟩ := mem_image.mp hmem
  exact hqc (dvd_trans (dvd_mul_right _ _) (Nat.dvd_of_mem_divisors (hs hd)))

/-- A digit summing to jq, together with proper digits summing to c−j,
gives a representation at the first power. -/
lemma assemble (hq : q.Prime) (hqc : ¬q ∣ c) (hj : j ≤ c)
    (hs : AllRep c (q*j)) (ht : Rep c (c-j)) : Rep (q*c) (q*c) := by
  obtain ⟨s, hs, hes⟩ := hs
  obtain ⟨t, ht, het⟩ := ht
  refine ⟨s ∪ t.image (fun d => q*d), ?_, ?_⟩
  · intro d hd
    rcases mem_union.mp hd with h | h
    · have hdvd := Nat.dvd_of_mem_divisors (hs h)
      have hc : 0 < c := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors (hs h))
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans hdvd (dvd_mul_left _ _), lt_of_le_of_lt (Nat.le_of_dvd hc hdvd)
          (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hc)⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      obtain ⟨h₁, h₂⟩ := Nat.mem_properDivisors.mp (ht hx)
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left _ h₁, Nat.mul_lt_mul_of_pos_left h₂ hq.pos⟩
  · rw [sum_union (unscaled_disjoint hqc hs), hes, scale_sum t hq.pos, het,
      ← mul_add, Nat.add_sub_of_le hj]

/-- Exact test for every positive exponent. All target sums use divisors of
the original number c. No bound on the exponent or size of c is used. -/
theorem extension_criterion (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (ha : 0 < a) (hbase : ¬Rep c c) (hab : 2*(q*c) < σ (q*c))
    (hK : K ≤ c) (hsize : σ c < q*(K+1)) (hfill : ∀ j, 1 ≤ j → j ≤ K → Rep c (c-j)) :
    Weird (q^a*c) ↔ ∀ j, 1 ≤ j → j ≤ K → ¬AllRep c (q*j) := by
  constructor
  · intro hw j hj hjK hjrep
    have hr := assemble hq hqc (hjK.trans hK) hjrep (hfill j hj hjK)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    apply hw.2
    rw [pow_succ, mul_assoc]
    exact lift_rep hr (Nat.pow_pos hq.pos)
  · intro hmiss
    constructor
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [pow_succ, mul_assoc]
      exact lift_abundant (Nat.mul_pos hq.pos hc) hab (Nat.pow_pos hq.pos)
    · clear ha
      induction a with
      | zero => simpa using hbase
      | succ a ih =>
        intro h
        rcases digit_descent hc hq h with hprev | ⟨j, hj, hy⟩
        · exact ih hprev
        · have hlt := Nat.lt_of_mul_lt_mul_left ((allRep_le hy).trans_lt hsize)
          exact hmiss j hj (Nat.le_of_lt_succ hlt) hy

lemma sigma_lower (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c) :
    σ c + q * σ c ≤ σ (q*c) := by
  have hne := (Nat.mul_pos hq.pos hc).ne'
  have hsub : c.divisors ∪ c.divisors.image (fun d => q*d) ⊆ (q*c).divisors :=
    union_subset (Nat.divisors_subset_of_dvd hne (dvd_mul_left _ _)) (scale_divisors hne rfl)
  have hs := sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [sum_union (unscaled_disjoint hqc (Subset.refl _)), scale_sum c.divisors hq.pos] at hs
  exact hs

lemma allRep_add_iff (hc : 0 < c) (hs : σ c + 1 = 2*c) :
    AllRep c (c+t) ↔ Rep c t := by
  constructor
  · rintro ⟨s, hsub, he⟩
    have he_sub : s.erase c ⊆ c.properDivisors := by
      intro d hd
      obtain ⟨hne, hd⟩ := mem_erase.mp hd
      have hdvd := Nat.dvd_of_mem_divisors (hsub hd)
      exact Nat.mem_properDivisors.mpr ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd hc hdvd) hne⟩
    have hmem : c ∈ s := by
      by_contra h
      rw [erase_eq_of_notMem h] at he_sub
      have hle := rep_le (show Rep c (c+t) from ⟨s, he_sub, he⟩)
      omega
    refine ⟨s.erase c, he_sub, ?_⟩
    have := add_sum_erase s (fun d : ℕ => d) hmem
    omega
  · rintro ⟨s, hsub, he⟩
    have hnc : c ∉ s := fun h => Nat.self_notMem_properDivisors (hsub h)
    refine ⟨insert c s, ?_, ?_⟩
    · rw [← Nat.insert_self_properDivisors hc.ne']
      exact insert_subset_insert _ hsub
    · rw [sum_insert hnc, he]

/-- Proposition 3. The linear and all positive-power cases are equivalent
to the same missing-sum condition. -/
theorem deficiency_one (hc : 1 < c) (hs : σ c + 1 = 2*c)
    (ht : 0 < t) (htc : t + 1 < c) (he : q = c+t) (hq : q.Prime) (ha : 0 < a) :
    Weird (q^a*c) ↔ ¬Rep c t := by
  have hc0 : 0 < c := by omega
  have hqc : ¬q ∣ c := fun h => (show ¬q ≤ c by omega) (Nat.le_of_dvd hc0 h)
  have hbase : ¬Rep c c := by intro h; have := rep_le h; omega
  have hab : 2*(q*c) < σ (q*c) := by
    have hl := sigma_lower hc0 hq hqc
    have hmul := congrArg (fun x => q*x) hs
    change q*(σ c + 1) = q*(2*c) at hmul
    rw [mul_add, mul_one, mul_left_comm q 2] at hmul
    omega
  have hfill : ∀ j, 1 ≤ j → j ≤ 1 → Rep c (c-j) := by
    intro j hlo hhi
    refine ⟨c.properDivisors, Subset.refl _, ?_⟩
    unfold σ at hs
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
    omega
  rw [extension_criterion hc0 hq hqc ha hbase hab (show 1 ≤ c by omega) (by omega) hfill,
    ← allRep_add_iff hc0 hs]
  constructor
  · intro h
    simpa only [mul_one, he] using h 1 (by decide) (by decide)
  · intro h j hj hj'
    have : j = 1 := by omega
    simpa only [this, mul_one, he] using h

/-- Potential infinite family. This does not exhibit an odd almost-perfect c. -/
theorem almost_perfect_plus_two (hc : 1 < c) (ho : Odd c) (hs : σ c + 1 = 2*c)
    (hq : (c+2).Prime) (ha : 0 < a) : Weird ((c+2)^a*c) := by
  have hco := Nat.odd_iff.mp ho
  have hc3 : c ≠ 3 := by
    rintro rfl
    unfold σ at hs
    rw [(by decide : Nat.Prime 3).divisors, sum_insert (by decide), sum_singleton] at hs
    omega
  exact (deficiency_one hc hs (by decide : 0 < 2) (by omega) rfl hq ha).mpr (two_missing ho)

/-- A pair of proper divisors with sum E+1 yields the last two target sums
c−1 and c−2 by complementation, since 1 is free to use as well. -/
lemma fill_two {d f : ℕ} (hd : d ∈ c.properDivisors) (hf : f ∈ c.properDivisors)
    (h₁ : 1 < d) (h₂ : d < f) (he : σ c + 1 = 2*c + (d+f)) :
    ∀ j, 1 ≤ j → j ≤ 2 → Rep c (c-j) := by
  have hc := (Nat.mem_properDivisors.mp hf).2
  unfold σ at he
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  intro j hj hj'
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · apply complement (a := d+f) (by omega)
    refine ⟨{d,f}, ?_, ?_⟩
    · exact insert_subset_iff.mpr ⟨hd, singleton_subset_iff.mpr hf⟩
    · rw [sum_insert (by simp; omega), sum_singleton]
  · apply complement (a := 1 + (d+f)) (by omega)
    refine ⟨{1,d,f}, ?_, ?_⟩
    · exact insert_subset_iff.mpr ⟨Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega),
        insert_subset_iff.mpr ⟨hd, singleton_subset_iff.mpr hf⟩⟩
    · rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]

/-- Three small-excess patterns among possible odd weird numbers. -/
def ThreePatterns (c : ℕ) : Prop :=
  (3 ∣ c ∧ 5 ∣ c ∧ (σ c = 2*c + 7 ∨ σ c = 2*c + 11)) ∨
  (3 ∣ c ∧ 7 ∣ c ∧ σ c = 2*c + 15)

lemma patterns_fill (ho : Odd c) (h : ThreePatterns c) :
    2 ≤ c ∧ ∀ j, 1 ≤ j → j ≤ 2 → Rep c (c-j) := by
  have hodd := Nat.odd_iff.mp ho
  have hsq : IsSquare c := by
    apply square_of_odd_sigma ho
    apply Nat.odd_iff.mpr
    rcases h with ⟨_, _, he | he⟩ | ⟨_, _, he⟩ <;> omega
  have h₉ : 3 ∣ c → 9 ∣ c := by
    obtain ⟨w, hw⟩ := hsq
    rw [hw]
    intro h₃
    have hw3 : 3 ∣ w := or_self_iff.mp ((by decide : Nat.Prime 3).dvd_mul.mp h₃)
    exact Nat.mul_dvd_mul hw3 hw3
  rcases h with ⟨h3, h5, he | he⟩ | ⟨h3, h7, he⟩
  · exact ⟨by omega, fill_two (Nat.mem_properDivisors.mpr ⟨h3, by omega⟩)
      (Nat.mem_properDivisors.mpr ⟨h5, by omega⟩) (by decide) (by decide) (by omega)⟩
  · exact ⟨by omega, fill_two (Nat.mem_properDivisors.mpr ⟨h3, by omega⟩)
      (Nat.mem_properDivisors.mpr ⟨h₉ h3, by omega⟩) (by decide) (by decide) (by omega)⟩
  · exact ⟨by omega, fill_two (Nat.mem_properDivisors.mpr ⟨h7, by omega⟩)
      (Nat.mem_properDivisors.mpr ⟨h₉ h3, by omega⟩) (by decide) (by decide) (by omega)⟩

/-- For these odd weird bases every sufficiently large fresh prime has a
single two-target criterion independent of its positive exponent. -/
theorem two_target_test (ho : Odd c) (hw : Weird c) (h : ThreePatterns c)
    (hq : q.Prime) (hqc : ¬q ∣ c) (hsize : σ c < 3*q) (ha : 0 < a) :
    Weird (q^a*c) ↔ ¬AllRep c q ∧ ¬AllRep c (2*q) := by
  obtain ⟨hc, hfill⟩ := patterns_fill ho h
  have hc0 : 0 < c := by omega
  rw [extension_criterion hc0 hq hqc ha hw.2 (lift_abundant hc0 hw.1 hq.pos)
    hc (by omega) hfill]
  constructor
  · intro hmiss
    exact ⟨by simpa using hmiss 1 (by decide) (by decide),
      by simpa only [mul_comm q] using hmiss 2 (by decide) (by decide)⟩
  · rintro ⟨h₁, h₂⟩ j hj hj'
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · simpa using h₁
    · simpa only [mul_comm q] using h₂

end WeirdSquares


end LeanProofs.OCP.Erdos470ISquares
