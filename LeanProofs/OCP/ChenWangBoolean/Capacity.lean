import LeanProofs.OCP.ChenWangBoolean.QFactorial
import LeanProofs.OCP.ChenWangBoolean.Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-!
# Proposition 4 of chen-wang-boolean (new in this library)

The paper's proof: by the cyclotomic reduction (`qfactorial_products`) it suffices to compare floors;
reduce to `0 ≤ b_j < δ`; for a non-unit row, `t_i < B_i + w_i` with both sides in `(1/D_i)ℤ`, so
`B_i ≥ t_i - 1 + η_i ≥ η_i t_i`; summing with (6) gives `Σ t_i ≤ Σ r_j`.
-/

namespace LeanProofs.OCP.ChenWangBoolean

open Finset

section
variable {r c : ℕ} (A : Fin r → Fin c → ℕ)

/-- `D_i A_ij` is an integer multiple of `d_j` when `d_j / gcd(d_j, A_ij)` divides `D_i`. -/
theorem mult_of_dvd {D a d : ℕ} (hd : 0 < d) (h : d / Nat.gcd d a ∣ D) :
    ∃ z : ℕ, (D : ℚ) * a = z * d := by
  obtain ⟨k, hk⟩ := h
  set g := Nat.gcd d a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hd
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_right d a
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left d a
  have hmd : d / g = m := by rw [hm, Nat.mul_div_cancel_left _ hg]
  refine ⟨k * a', ?_⟩
  rw [hk, hmd]
  have e1 : (d : ℚ) = g * m := by exact_mod_cast hm
  have e2 : (a : ℚ) = g * a' := by exact_mod_cast ha'
  push_cast
  rw [e1, e2]; ring

end

theorem proposition_4 : Paper.Proposition_4 := by
  intro r c A hrow hcol d R w D η hη hcap b
  refine qfactorial_products univ univ _ _ fun δ hδ => ?_
  -- columns are nonzero
  have hdpos : ∀ j, 0 < d j := fun j => by
    obtain ⟨i, hi⟩ := hcol j
    exact lt_of_lt_of_le hi (single_le_sum (f := fun i => A i j) (fun _ _ => Nat.zero_le _) (mem_univ i))
  set q : Fin c → ℕ := fun j => b j / δ
  set s : Fin c → ℕ := fun j => b j % δ
  have hb : ∀ j, b j = δ * q j + s j := fun j => (Nat.div_add_mod (b j) δ).symm
  have hs : ∀ j, s j < δ := fun j => Nat.mod_lt _ hδ
  set t : Fin r → ℕ := fun i => (∑ j, A i j * s j) / δ
  set rr : Fin c → ℕ := fun j => (d j * s j) / δ
  have hrow' : ∀ i, (∑ j, A i j * b j) / δ = (∑ j, A i j * q j) + t i := by
    intro i
    have : ∑ j, A i j * b j = δ * (∑ j, A i j * q j) + ∑ j, A i j * s j := by
      simp only [hb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, Nat.mul_add_div hδ]
  have hcol' : ∀ j, (d j * b j) / δ = d j * q j + rr j := by
    intro j
    rw [hb, show d j * (δ * q j + s j) = δ * (d j * q j) + d j * s j by ring, Nat.mul_add_div hδ]
  simp only [hrow', hcol', Finset.sum_add_distrib]
  have hswap : ∑ i, ∑ j, A i j * q j = ∑ j, d j * q j := by
    rw [Finset.sum_comm]; simp only [d, Finset.sum_mul]
  rw [hswap]
  refine Nat.add_le_add_left ?_ _
  -- unit rows contribute nothing
  have hunit : ∀ i ∉ R, t i = 0 := by
    intro i hi
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    obtain ⟨j₀, hj₀⟩ := hi
    have : ∑ j, A i j * s j = s j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj; simp [hj₀, hj]
      · simp
    simp only [t, this]
    exact Nat.div_eq_of_lt (hs j₀)
  have hsplit : ∑ i, t i = ∑ i ∈ R, t i := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ R)]
    simp only [Finset.filter_mem_eq_inter, univ_inter]
    rw [Finset.sum_eq_zero (s := univ.filter fun i => i ∉ R) (fun i hi => hunit i (by simpa using hi)),
      add_zero]
  rw [hsplit]
  -- the key bound for a non-unit row, over `ℚ`
  have hkey : ∀ i ∈ R, (t i : ℚ) ≤ (∑ j, (A i j : ℚ) * rr j / d j) / η i := by
    intro i hi
    have hηi := hη i hi
    -- `D_i > 0`
    have hDpos : 0 < D i := by
      obtain ⟨j₀, hj₀⟩ := hrow i
      apply Nat.pos_of_ne_zero
      intro h0
      rw [show D i = _ from rfl, Finset.lcm_eq_zero_iff] at h0
      obtain ⟨j, hj, hz⟩ := h0
      have hpos : 0 < A i j := by simpa using hj
      have hle : A i j ≤ d j :=
        single_le_sum (f := fun i' => A i' j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have := Nat.div_pos (Nat.gcd_le_left (A i j) (hdpos j)) (Nat.gcd_pos_of_pos_left _ (hdpos j))
      have hz' : d j / Nat.gcd (d j) (A i j) = 0 := hz
      omega
    -- integrality: `D_i A_ij = z_ij d_j`
    have hz : ∀ j, ∃ z : ℕ, (D i : ℚ) * A i j = z * d j := by
      intro j
      by_cases hA : A i j = 0
      · exact ⟨0, by simp [hA]⟩
      · exact mult_of_dvd (hdpos j) (Finset.dvd_lcm (by simpa using Nat.pos_of_ne_zero hA))
    choose z hz using hz
    have hdQ : ∀ j, (0 : ℚ) < d j := fun j => by exact_mod_cast hdpos j
    -- `t_i < B_i + w_i`
    have hrr : ∀ j, (s j : ℚ) / δ < ((rr j : ℚ) + 1) / d j := by
      intro j
      have h1 : d j * s j < δ * (rr j + 1) := by
        calc d j * s j < (d j * s j) / δ * δ + δ := Nat.lt_div_mul_add hδ
          _ = δ * (rr j + 1) := by simp only [rr]; ring
      rw [div_lt_div_iff₀ (by exact_mod_cast hδ) (hdQ j)]
      exact_mod_cast (by nlinarith : s j * d j < (rr j + 1) * δ)
    have htlt : (t i : ℚ) < ∑ j, (A i j : ℚ) * ((rr j + 1) / d j) := by
      have h1 : (t i : ℚ) ≤ (∑ j, (A i j : ℚ) * s j) / δ := by
        rw [le_div_iff₀ (by exact_mod_cast hδ)]
        exact_mod_cast Nat.div_mul_le_self _ _
      refine lt_of_le_of_lt h1 ?_
      rw [Finset.sum_div]
      obtain ⟨j₀, hj₀⟩ := hrow i
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, mem_univ _, ?_⟩
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hrr j).le (Nat.cast_nonneg _)
      · rw [mul_div_assoc]
        exact mul_lt_mul_of_pos_left (hrr j₀) (by exact_mod_cast hj₀)
    -- both sides times `D_i` are integers
    have hint : (D i : ℚ) * ∑ j, (A i j : ℚ) * ((rr j + 1) / d j) = ((∑ j, z j * (rr j + 1) : ℕ) : ℚ) := by
      rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdj := (hdQ j).ne'
      rw [show (D i : ℚ) * ((A i j : ℚ) * (((rr j : ℚ) + 1) / d j)) = ((D i : ℚ) * A i j) * (rr j + 1) / d j by ring,
        hz j]
      field_simp
    have hDQ : (0 : ℚ) < D i := by exact_mod_cast hDpos
    have hstep : (D i : ℚ) * t i + 1 ≤ (D i : ℚ) * ∑ j, (A i j : ℚ) * ((rr j + 1) / d j) := by
      rw [hint]
      have : (D i : ℚ) * t i < ((∑ j, z j * (rr j + 1) : ℕ) : ℚ) := by
        rw [← hint]; exact mul_lt_mul_of_pos_left htlt hDQ
      have h' : D i * t i < ∑ j, z j * (rr j + 1) := by exact_mod_cast this
      exact_mod_cast (show D i * t i + 1 ≤ ∑ j, z j * (rr j + 1) by omega)
    -- `B_i ≥ t_i - 1 + η_i`
    have hB : (t i : ℚ) - 1 + η i ≤ ∑ j, (A i j : ℚ) * rr j / d j := by
      have e : ∑ j, (A i j : ℚ) * ((rr j + 1) / d j) = (∑ j, (A i j : ℚ) * rr j / d j) + w i := by
        simp only [w, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by field_simp
      have : (t i : ℚ) + 1 / D i ≤ ∑ j, (A i j : ℚ) * ((rr j + 1) / d j) := by
        have := hstep
        rw [show (D i : ℚ) * t i + 1 = D i * (t i + 1 / D i) by field_simp] at this
        exact le_of_mul_le_mul_left this hDQ
      simp only [η]; linarith
    -- `η_i ≤ 1`, since `D_i w_i` is a positive integer
    have hη1 : η i ≤ 1 := by
      have hw : (D i : ℚ) * w i = ((∑ j, z j : ℕ) : ℚ) := by
        simp only [w, Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdj := (hdQ j).ne'
        rw [show (D i : ℚ) * ((A i j : ℚ) / d j) = ((D i : ℚ) * A i j) / d j by ring, hz j]
        field_simp
      have hzpos : 0 < ∑ j, z j := by
        obtain ⟨j₀, hj₀⟩ := hrow i
        refine lt_of_lt_of_le ?_ (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ j₀))
        have h1 := hz j₀
        by_contra h0
        push Not at h0
        have : z j₀ = 0 := by omega
        rw [this] at h1
        have : (A i j₀ : ℚ) = 0 := by
          have := mul_eq_zero.mp (by simpa using h1 : (D i : ℚ) * A i j₀ = 0)
          rcases this with h | h
          · exact absurd h hDQ.ne'
          · exact h
        have : A i j₀ = 0 := by exact_mod_cast this
        omega
      have : 1 ≤ (D i : ℚ) * w i := by rw [hw]; exact_mod_cast hzpos
      have : 1 / (D i : ℚ) ≤ w i := by
        rw [div_le_iff₀ hDQ]; linarith
      simp only [η]; linarith
    rw [le_div_iff₀ hηi]
    rcases Nat.eq_zero_or_pos (t i) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun j _ => by positivity
    · have : (1 : ℚ) ≤ t i := by exact_mod_cast hpos
      nlinarith
  -- summing over the non-unit rows
  have hsum : (∑ i ∈ R, (t i : ℚ)) ≤ ∑ j, (rr j : ℚ) := by
    calc (∑ i ∈ R, (t i : ℚ)) ≤ ∑ i ∈ R, (∑ j, (A i j : ℚ) * rr j / d j) / η i :=
          Finset.sum_le_sum hkey
      _ = ∑ i ∈ R, ∑ j, (rr j : ℚ) / d j * ((A i j : ℚ) / η i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, (rr j : ℚ) / d j * ∑ i ∈ R, (A i j : ℚ) / η i := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ j, (rr j : ℚ) / d j * d j := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcap j) (by positivity)
      _ = ∑ j, (rr j : ℚ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have := (show (0 : ℚ) < d j from by exact_mod_cast hdpos j).ne'
          field_simp
  exact_mod_cast hsum

end LeanProofs.OCP.ChenWangBoolean

namespace LeanProofs.OCP.ChenWangBoolean


theorem proposition_4_nonvacuous :
    ∃ A : Fin 1 → Fin 1 → ℕ, (∀ i, ∃ j, 0 < A i j) ∧ (∀ j, ∃ i, 0 < A i j) ∧
      ({i | ¬ ∃ j₀, ∀ j, A i j = if j = j₀ then 1 else 0} : Finset (Fin 1)) = ∅ := by
  refine ⟨fun _ _ => 1, fun _ => ⟨0, one_pos⟩, fun _ => ⟨0, one_pos⟩, ?_⟩
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
  exact ⟨0, fun j => by simp [Subsingleton.elim j 0]⟩

end LeanProofs.OCP.ChenWangBoolean
