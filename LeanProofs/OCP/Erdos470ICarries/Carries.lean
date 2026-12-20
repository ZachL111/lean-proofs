import LeanProofs.OCP.Erdos470ISquares.PrimePowers


namespace LeanProofs.OCP.Erdos470ICarries

open LeanProofs.OCP.Erdos470ISquares.WeirdSquares

/-!
# Finite stabilization of proper divisor representations along prime powers

Theorem names, mathematical scope and reproduction commands appear in README.md.
-/
namespace WeirdSquares

open Finset

/-- At exponent a, j is the incoming carry. -/
def Residual (q c a j : ℕ) : Prop :=
  ∃ t, Rep (q^a*c) t ∧ t + j = q^a*c

/-- A carry transition uses a subset of all divisors of c. -/
def Step (q c j k : ℕ) : Prop := ∃ y, AllRep c y ∧ y + j = q*k

variable {q c a b i j k K t m : ℕ}

lemma residual_zero : Residual q c a 0 ↔ Rep (q^a*c) (q^a*c) := by
  simp [Residual]

lemma residual_base : Residual q c 0 j ↔ ∃ t, Rep c t ∧ t+j = c := by
  simp [Residual]

lemma divide_digits (hq : 0 < q) {s : Finset ℕ} (hs : s ⊆ (q*m).properDivisors)
    (hd : ∀ d ∈ s, q ∣ d) :
    ∃ b, Rep m b ∧ q*b = ∑ d ∈ s, d := by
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
  refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
  rw [← scale_sum u hq, hu']

/-- Splitting off the q-free divisors is reversible. -/
theorem residual_succ (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c) :
    Residual q c (a+1) j ↔ ∃ k, Step q c j k ∧ Residual q c a k := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, he⟩
    let f := fun d : ℕ => q ∣ d
    let _ : DecidablePred f := fun d => inferInstanceAs (Decidable (q ∣ d))
    let u := s.filter f
    let v := s.filter (fun d => ¬f d)
    have hv : v ⊆ c.divisors := by
      intro d hd
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hd
      exact Nat.mem_divisors.mpr
        ⟨digit_dvd hq (Nat.mem_properDivisors.mp (hs h₁)).1 h₂, hc.ne'⟩
    have hsplit : (∑ d ∈ u, d) + ((∑ d ∈ v, d) + j) = q*(q^a*c) := by
      unfold u v
      rw [← add_assoc, sum_filter_add_sum_filter_not, he, pow_succ', mul_assoc]
    rw [pow_succ', mul_assoc] at hs
    have hu : ∀ d ∈ u, q ∣ d := fun _ hd => (mem_filter.mp hd).2
    obtain ⟨t, ht, heq⟩ := divide_digits hq.pos (Subset.trans (filter_subset _ _) hs) hu
    rw [← heq] at hsplit
    have htle : t ≤ q^a*c := (Nat.mul_le_mul_left_iff hq.pos).mp (by omega)
    refine ⟨q^a*c-t, ⟨_, ⟨v, hv, rfl⟩, ?_⟩, ⟨t, ht, by omega⟩⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · rintro ⟨k, ⟨_, ⟨s, hs, rfl⟩, hy⟩, _, ⟨t, ht, rfl⟩, he⟩
    refine ⟨_, ⟨s ∪ t.image (fun d => q*d), ?_, rfl⟩, ?_⟩
    · intro d hd
      rcases mem_union.mp hd with h | h
      · have hdvd := Nat.dvd_of_mem_divisors (hs h)
        have hp : 1 < q^(a+1) := by
          rw [pow_succ]
          exact lt_of_lt_of_le hq.one_lt (by
            simpa using Nat.mul_le_mul_right q (show 1 ≤ q^a from Nat.pow_pos hq.pos))
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans hdvd (dvd_mul_left _ _), lt_of_le_of_lt (Nat.le_of_dvd hc hdvd)
            (by simpa using Nat.mul_lt_mul_of_pos_right hp hc)⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        obtain ⟨h₁, h₂⟩ := Nat.mem_properDivisors.mp (ht hx)
        rw [pow_succ', mul_assoc]
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_left _ h₁, Nat.mul_lt_mul_of_pos_left h₂ hq.pos⟩
    · rw [sum_union (unscaled_disjoint hqc hs), scale_sum t hq.pos, pow_succ', mul_assoc,
        ← he, mul_add]
      omega

/-- A carry cap. The strict geometric-series bound permits subtracting one. -/
def Cap (q c : ℕ) : ℕ := (σ c - 1) / (q - 1)

lemma cap_closed (hq : q.Prime) (hj : j ≤ Cap q c) (h : Step q c j k) : k ≤ Cap q c := by
  obtain ⟨y, hy, he⟩ := h
  have hle := allRep_le hy
  have hp : 0 < q-1 := by have := hq.one_lt; omega
  have hcap : σ c - 1 < (Cap q c + 1)*(q-1) := (Nat.div_lt_iff_lt_mul hp).mp
    (show Cap q c < Cap q c + 1 by omega)
  rw [Nat.mul_sub_left_distrib, mul_one, mul_comm _ q] at hcap
  have : q*k < q*(Cap q c+1) := by omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)

/-- Minimal number of further positions needed from carry j. -/
def First (q c a j : ℕ) : Prop := Residual q c a j ∧ ∀ b, b < a → ¬Residual q c b j

lemma first_step (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (h : First q c (a+1) j) : ∃ k, Step q c j k ∧ First q c a k := by
  obtain ⟨k, hs, hr⟩ := (residual_succ hc hq hqc).mp h.1
  refine ⟨k, hs, hr, ?_⟩
  intro b hb hres
  exact h.2 (b+1) (by omega) ((residual_succ hc hq hqc).mpr ⟨k, hs, hres⟩)

lemma first_suffix (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (hj : j ≤ Cap q c) (h : First q c a j) (hb : b ≤ a) :
    ∃ k, k ≤ Cap q c ∧ First q c b k := by
  induction a generalizing j with
  | zero =>
    have : b = 0 := by omega
    exact ⟨j, hj, this ▸ h⟩
  | succ a ih =>
    by_cases heq : b = a+1
    · exact ⟨j, hj, heq ▸ h⟩
    obtain ⟨k, hs, hk⟩ := first_step hc hq hqc h
    exact ih (cap_closed hq hj hs) hk (by omega)

/-- Different suffix lengths on a shortest walk require distinct carries. -/
theorem first_le_cap (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (hj : j ≤ Cap q c) (h : First q c a j) : a ≤ Cap q c := by
  classical
  have hchoose : ∀ b, ∃ k, k ≤ Cap q c ∧ (b ≤ a → First q c b k) := by
    intro b
    by_cases hb : b ≤ a
    · obtain ⟨k, hk, hf⟩ := first_suffix hc hq hqc hj h hb
      exact ⟨k, hk, fun _ => hf⟩
    · exact ⟨0, Nat.zero_le _, fun hba => (hb hba).elim⟩
  choose f hf hfirst using hchoose
  have hinj : Set.InjOn f ↑(range (a+1)) := by
    intro x hx y hy hxy
    have hfx := hfirst x (Nat.le_of_lt_succ (mem_range.mp hx))
    have hfy := hfirst y (Nat.le_of_lt_succ (mem_range.mp hy))
    rw [hxy] at hfx
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact (hfy.2 x hlt hfx.1).elim
    · exact heq
    · exact (hfx.2 y hgt hfy.1).elim
  have hsub : (range (a+1)).image f ⊆ range (Cap q c + 1) := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (hf b))
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range, card_range] at hle
  omega

lemma lift_rep_pow (hq : q.Prime) (hab : a ≤ b) (hr : Rep (q^a*c) (q^a*c)) :
    Rep (q^b*c) (q^b*c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hab
  rw [pow_add, mul_assoc]
  exact lift_rep hr (Nat.pow_pos hq.pos)

/-- A proper divisor representation at any exponent implies one at the cap. -/
theorem rep_at_cap (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (hr : Rep (q^a*c) (q^a*c)) : Rep (q^(Cap q c)*c) (q^(Cap q c)*c) := by
  classical
  have hex : ∃ b, Residual q c b 0 := ⟨a, residual_zero.mpr hr⟩
  have hf : First q c (Nat.find hex) 0 :=
    ⟨Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  exact lift_rep_pow hq (first_le_cap hc hq hqc (Nat.zero_le _) hf)
    (residual_zero.mp hf.1)

/-- The divisor sum obeys a simple recurrence for a fresh prime. -/
lemma sigma_step (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c) :
    σ (q^(a+1)*c) = σ c + q * σ (q^a*c) := by
  have hne := (Nat.mul_pos (Nat.pow_pos (n := a+1) hq.pos) hc).ne'
  have hdiv : (q^(a+1)*c).divisors =
      c.divisors ∪ (q^a*c).divisors.image (fun x => q*x) := by
    apply Subset.antisymm
    · intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      rw [mem_union]
      by_cases h : q ∣ d
      · right
        obtain ⟨x, rfl⟩ := h
        rw [pow_succ', mul_assoc] at hdvd
        exact mem_image.mpr ⟨x, Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left hq.pos hdvd, (Nat.mul_pos (Nat.pow_pos hq.pos) hc).ne'⟩,
          rfl⟩
      · left
        exact Nat.mem_divisors.mpr ⟨digit_dvd hq hdvd h, hc.ne'⟩
    · exact union_subset (Nat.divisors_subset_of_dvd hne (dvd_mul_left _ _))
        (scale_divisors hne (by rw [pow_succ', mul_assoc]))
  unfold σ
  rw [hdiv, sum_union (unscaled_disjoint hqc (Subset.refl _)), scale_sum _ hq.pos]

/-- The initial deficiency cannot decay if its geometric threshold fails. -/
lemma no_abundance (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (h : σ c ≤ (2*c-σ c)*(q-1)) (a : ℕ) :
    σ (q^a*c) + (2*c-σ c) ≤ 2*(q^a*c) := by
  have hs : 0 < σ c := by
    exact lt_of_lt_of_le hc
      (single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self c hc.ne'))
  have hd : σ c < 2*c := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn, zero_mul] at h
    omega
  rw [Nat.mul_sub_left_distrib, mul_one, mul_comm _ q] at h
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [sigma_step hc hq hqc, pow_succ', mul_assoc, mul_left_comm 2 q]
    have hmul := Nat.mul_le_mul_left q ih
    rw [mul_add] at hmul
    omega

/-- In the opposite regime the deficiency decreases by at least one
per step until it is exhausted. -/
lemma deficiency_decay (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (h : (2*c-σ c)*(q-1) < σ c) (a : ℕ) :
    2*(q^a*c) + a ≤ σ (q^a*c) + (2*c-σ c) := by
  have hq1 : 1 ≤ q := hq.pos
  rw [Nat.mul_sub_left_distrib, mul_one, mul_comm _ q] at h
  have haux : q*(2*c-σ c) ≤ σ c + (2*c-σ c) - 1 := by
    have hmul := Nat.mul_le_mul_right (2*c-σ c) hq1
    rw [one_mul] at hmul
    omega
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [sigma_step hc hq hqc, pow_succ', mul_assoc, mul_left_comm 2 q]
    have hmul := Nat.mul_le_mul_left q ih
    rw [mul_add, mul_add] at hmul
    have hle := Nat.mul_le_mul_right a hq1
    rw [one_mul] at hle
    omega

/-- Every abundant member of a ray forces nondeficiency at the cap. -/
theorem nondeficient_at_cap (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c)
    (ha : 2*(q^a*c) < σ (q^a*c)) :
    2*(q^(Cap q c)*c) ≤ σ (q^(Cap q c)*c) := by
  have h : (2*c-σ c)*(q-1) < σ c := by
    by_contra! h
    have := no_abundance hc hq hqc h a
    omega
  have hdc : 2*c-σ c ≤ Cap q c :=
    (Nat.le_div_iff_mul_le (show 0 < q-1 by have := hq.one_lt; omega)).mpr (by omega)
  have := deficiency_decay hc hq hqc h (Cap q c)
  omega

lemma perfect_rep {n : ℕ} (h : σ n = 2*n) : Rep n n := by
  refine ⟨n.properDivisors, Subset.refl _, ?_⟩
  unfold σ at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  omega

/-- Stabilization for every positive c, including deficient bases. -/
theorem stabilization (hc : 0 < c) (hq : q.Prime) (hqc : ¬q ∣ c) (ha : Cap q c ≤ a) :
    Weird (q^a*c) ↔ Weird (q^(Cap q c)*c) := by
  constructor
  · intro hw
    have hnr : ¬Rep (q^(Cap q c)*c) (q^(Cap q c)*c) :=
      fun h => hw.2 (lift_rep_pow hq ha h)
    exact ⟨lt_of_le_of_ne (nondeficient_at_cap hc hq hqc hw.1)
      (fun h => hnr (perfect_rep h.symm)), hnr⟩
  · intro hw
    refine ⟨?_, fun h => hw.2 (rep_at_cap hc hq hqc h)⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
    rw [pow_add, mul_assoc]
    exact lift_abundant (Nat.mul_pos (Nat.pow_pos hq.pos) hc) hw.1 (Nat.pow_pos hq.pos)
end WeirdSquares


end LeanProofs.OCP.Erdos470ICarries
