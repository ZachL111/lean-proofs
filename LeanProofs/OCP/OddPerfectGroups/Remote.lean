import LeanProofs.OCP.OddPerfectGroups.Statements
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Proof of Lemma 2 (remote groups are light), following the paper: the members other than the label lie in
the two root classes `c` and `q - 1 - c` of `Φ` modulo `q`; both classes start at `315` or later
(`Φ(314) < K < q`), one starts at `(q-1)/2` or later, and a class starting at `c` contributes at most
`1/(c-1) + (1 + log X)/q` because `w(z) ≤ 1/(z-1)`. -/

namespace LeanProofs.OCP.OddPerfectGroups

open Finset

lemma w_le {x : ℕ} (hx : 2 ≤ x) : w x ≤ 1 / ((x : ℝ) - 1) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (0 : ℝ) < (x : ℝ) - 1 := by linarith
  unfold w
  have hpos : (0 : ℝ) < (x : ℝ) / ((x : ℝ) - 1) := div_pos (by linarith) h1
  have := Real.log_le_sub_one_of_pos hpos
  have he : (x : ℝ) / ((x : ℝ) - 1) - 1 = 1 / ((x : ℝ) - 1) := by field_simp; ring
  linarith

/-- A class `x ≡ c (mod q)` with `2 ≤ c < q` of numbers below `X` carries `∑ 1/(x-1) ≤ 1/(c-1) + (1 + log X)/q`. -/
lemma class_sum_le {q c : ℕ} (hq : 0 < q) (hc : 2 ≤ c) (C : Finset ℕ)
    (hC : ∀ x ∈ C, x % q = c ∧ x < X) :
    ∑ x ∈ C, 1 / ((x : ℝ) - 1) ≤ 1 / ((c : ℝ) - 1) + (1 + Real.log X) / q := by
  set g : ℕ → ℝ := fun j => 1 / (((c + q * j : ℕ) : ℝ) - 1) with hg
  have hrepr : ∀ x ∈ C, x = c + q * (x / q) := by
    intro x hx; have := (hC x hx).1; have := Nat.mod_add_div x q; omega
  have hinj : Set.InjOn (fun x => x / q) C := by
    intro x hx y hy hxy; simp only at hxy
    rw [hrepr x hx, hrepr y hy, hxy]
  have hgpos : ∀ j, 0 ≤ g j := by
    intro j; simp only [hg]; apply div_nonneg zero_le_one
    have : (2 : ℝ) ≤ ((c + q * j : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 2 ≤ c + q * j)
    linarith
  have h1 : ∑ x ∈ C, 1 / ((x : ℝ) - 1) = ∑ j ∈ C.image (fun x => x / q), g j := by
    rw [sum_image hinj]
    apply sum_congr rfl; intro x hx; simp only [hg]; rw [← hrepr x hx]
  have hsub : C.image (fun x => x / q) ⊆ range X := by
    intro j hj; obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
    exact mem_range.2 (lt_of_le_of_lt (Nat.div_le_self x q) (hC x hx).2)
  have h2 : ∑ j ∈ C.image (fun x => x / q), g j ≤ ∑ j ∈ range X, g j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hgpos j)
  have hX : X = (X - 1) + 1 := by unfold X; norm_num
  have h3 : ∑ j ∈ range X, g j = ∑ j ∈ range (X - 1), g (j + 1) + g 0 := by
    rw [hX, sum_range_succ']; simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h4 : ∀ j, g (j + 1) ≤ (1 / q) * (((j + 1 : ℕ) : ℝ))⁻¹ := by
    intro j; simp only [hg]
    have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hle : (q : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((c + q * (j + 1) : ℕ) : ℝ) - 1 := by
      push_cast
      have : (2 : ℝ) ≤ c := by exact_mod_cast hc
      nlinarith
    have hpos : 0 < (q : ℝ) * ((j + 1 : ℕ) : ℝ) := mul_pos hq' hj
    calc 1 / (((c + q * (j + 1) : ℕ) : ℝ) - 1) ≤ 1 / ((q : ℝ) * ((j + 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le hpos hle
      _ = (1 / q) * (((j + 1 : ℕ) : ℝ))⁻¹ := by field_simp
  have h5 : ∑ j ∈ range (X - 1), g (j + 1) ≤ (1 / q) * (harmonic (X - 1) : ℝ) := by
    calc ∑ j ∈ range (X - 1), g (j + 1) ≤ ∑ j ∈ range (X - 1), (1 / q) * (((j + 1 : ℕ) : ℝ))⁻¹ :=
          sum_le_sum fun j _ => h4 j
      _ = (1 / q) * (harmonic (X - 1) : ℝ) := by
          rw [← mul_sum]; simp [harmonic]
  have h6 : (harmonic (X - 1) : ℝ) ≤ 1 + Real.log X := by
    have := harmonic_le_one_add_log (X - 1)
    have hl : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log X := by
      apply Real.log_le_log
      · unfold X; norm_num
      · exact_mod_cast Nat.sub_le X 1
    linarith
  have h7 : g 0 = 1 / ((c : ℝ) - 1) := by simp [hg]
  have h8 : (1 / (q : ℝ)) * (harmonic (X - 1) : ℝ) ≤ (1 + Real.log X) / q := by
    rw [div_eq_mul_one_div (1 + Real.log X), mul_comm (1 + Real.log X)]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  rw [h1]; linarith [h2, h3, h5, h7, h8]

lemma phi_zmod (q x : ℕ) : ((Phi x : ℕ) : ZMod q) = (x : ZMod q) ^ 2 + x + 1 := by
  simp [Phi]

/-- If `q > K` divides `Φ(c)` then `c ≥ 315`. -/
lemma ge_315 {q c : ℕ} (hq : K < q) (hd : q ∣ Phi c) : 315 ≤ c := by
  by_contra h; push Not at h
  have hpos : 0 < Phi c := by unfold Phi; omega
  have hle := Nat.le_of_dvd hpos hd
  have : Phi c ≤ 98911 := by unfold Phi; nlinarith
  unfold K at hq; omega

lemma log_X_lt : Real.log X < 21 := by
  have h : Real.log (X : ℝ) = 30 * Real.log 2 := by
    unfold X; rw [Nat.cast_pow, Real.log_pow]; norm_num
  rw [h]; have := Real.log_two_lt_d9; linarith

/-- The final numerical inequality of the paper. -/
lemma final_ineq {q r s : ℝ} (hq : 100001 ≤ q) (hr : 315 ≤ r) (hs : (q - 1) / 2 ≤ s) (L : ℝ) (hL : L < 21) :
    1 / (q - 1) + (1 / (r - 1) + (1 + L) / q) + (1 / (s - 1) + (1 + L) / q) < 1 / 250 := by
  have a1 : 1 / (q - 1) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a2 : 1 / (r - 1) ≤ 1 / 314 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a3 : 1 / (s - 1) ≤ 2 / 99998 := by
    rw [show (2 : ℝ) / 99998 = 1 / 49999 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a4 : (1 + L) / q ≤ 22 / 100001 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  linarith

/-- The weight bound for a label `q > K` and any finite set `S` of further members, each below `X`, prime
and with `q ∣ Φ(x)`. -/
lemma weight_bound {q : ℕ} (hqp : q.Prime) (hKq : K < q) (S : Finset ℕ)
    (hSm : ∀ x ∈ S, x < X ∧ x.Prime ∧ q ∣ Phi x) : w q + ∑ x ∈ S, w x < 1 / 250 := by
    have := Fact.mk hqp
    have hK' : 100001 ≤ q := by unfold K at hKq; omega
    have hdvd : ∀ x ∈ S, q ∣ Phi x := fun x hx => (hSm x hx).2.2
    have hwq : w q ≤ 1 / ((q : ℝ) - 1) := w_le hqp.two_le
    have hq1 : (100001 : ℝ) ≤ q := by exact_mod_cast hK'
    rcases S.eq_empty_or_nonempty with hSe | ⟨x0, hx0⟩
    · rw [hSe, sum_empty, add_zero]
      have : 1 / ((q : ℝ) - 1) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · set r := x0 % q with hr
      set r' := q - 1 - r with hr'
      have hrq : r < q := Nat.mod_lt _ hqp.pos
      have hsum : r + r' = q - 1 := by omega
      have hx0z : ((x0 : ℕ) : ZMod q) ^ 2 + x0 + 1 = 0 := by
        rw [← phi_zmod, ZMod.natCast_eq_zero_iff]; exact hdvd x0 hx0
      have hrz : (r : ZMod q) = x0 := by rw [hr, ZMod.natCast_mod]
      have hr'z : (r' : ZMod q) = -1 - x0 := by
        have h' : ((r' + r + 1 : ℕ) : ZMod q) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; rw [show r' + r + 1 = q by omega]
        push_cast at h'; rw [hrz] at h'; linear_combination h'
      have hdr : q ∣ Phi r := by
        rw [← ZMod.natCast_eq_zero_iff, phi_zmod, hrz]; exact hx0z
      have hdr' : q ∣ Phi r' := by
        rw [← ZMod.natCast_eq_zero_iff, phi_zmod, hr'z]; linear_combination hx0z
      have h315 := ge_315 hKq hdr
      have h315' := ge_315 hKq hdr'
      -- every member is in one of the two classes
      have hcls : ∀ x ∈ S, x % q = r ∨ x % q = r' := by
        intro x hx
        have hxz : ((x : ℕ) : ZMod q) ^ 2 + x + 1 = 0 := by
          rw [← phi_zmod, ZMod.natCast_eq_zero_iff]; exact hdvd x hx
        have hprod : ((x : ZMod q) - x0) * ((x : ZMod q) - (-1 - x0)) = 0 := by
          linear_combination hxz - hx0z
        rcases mul_eq_zero.1 hprod with h | h
        · left
          have : (x : ZMod q) = (r : ZMod q) := by rw [hrz]; linear_combination h
          rw [ZMod.natCast_eq_natCast_iff'] at this; rw [this]; exact Nat.mod_eq_of_lt hrq
        · right
          have : (x : ZMod q) = (r' : ZMod q) := by rw [hr'z]; linear_combination h
          rw [ZMod.natCast_eq_natCast_iff'] at this; rw [this]; exact Nat.mod_eq_of_lt (by omega)
      set A := S.filter fun x => x % q = r
      set B := S.filter fun x => x % q = r'
      have hSAB : S ⊆ A ∪ B := by
        intro x hx; rcases hcls x hx with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      have hmem : ∀ x ∈ S, 2 ≤ x ∧ x < X := fun x hx => ⟨(hSm x hx).2.1.two_le, (hSm x hx).1⟩
      have hle1 : ∑ x ∈ S, w x ≤ ∑ x ∈ S, 1 / ((x : ℝ) - 1) :=
        sum_le_sum fun x hx => w_le (hmem x hx).1
      have hnn : ∀ x ∈ S, 0 ≤ 1 / ((x : ℝ) - 1) := by
        intro x hx; have : (2 : ℝ) ≤ x := by exact_mod_cast (hmem x hx).1
        apply div_nonneg zero_le_one; linarith
      have hle2 : ∑ x ∈ S, 1 / ((x : ℝ) - 1) ≤ ∑ x ∈ A, 1 / ((x : ℝ) - 1) + ∑ x ∈ B, 1 / ((x : ℝ) - 1) := by
        calc ∑ x ∈ S, 1 / ((x : ℝ) - 1) ≤ ∑ x ∈ A ∪ B, 1 / ((x : ℝ) - 1) := by
              apply sum_le_sum_of_subset_of_nonneg hSAB
              intro x hx _
              rcases mem_union.1 hx with h | h
              · exact hnn x (mem_filter.1 h).1
              · exact hnn x (mem_filter.1 h).1
          _ ≤ ∑ x ∈ A ∪ B, 1 / ((x : ℝ) - 1) + ∑ x ∈ A ∩ B, 1 / ((x : ℝ) - 1) := by
              have : 0 ≤ ∑ x ∈ A ∩ B, 1 / ((x : ℝ) - 1) :=
                sum_nonneg fun x hx => hnn x (mem_filter.1 (mem_inter.1 hx).1).1
              linarith
          _ = _ := sum_union_inter
      have hA := class_sum_le hqp.pos (by omega) A
        (fun x hx => ⟨(mem_filter.1 hx).2, (hmem x (mem_filter.1 hx).1).2⟩)
      have hB := class_sum_le hqp.pos (by omega) B
        (fun x hx => ⟨(mem_filter.1 hx).2, (hmem x (mem_filter.1 hx).1).2⟩)
      have hL := log_X_lt
      have hsumR : ((r : ℕ) : ℝ) + ((r' : ℕ) : ℝ) = (q : ℝ) - 1 := by
        have : ((r + r' : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by rw [hsum]
        push_cast at this; rw [this, Nat.cast_sub hqp.one_le]; simp
      have h315r : (315 : ℝ) ≤ r := by exact_mod_cast h315
      have h315r' : (315 : ℝ) ≤ r' := by exact_mod_cast h315'
      rcases le_total r r' with hrr | hrr
      · have hs : ((q : ℝ) - 1) / 2 ≤ r' := by
          have : (r : ℝ) ≤ r' := by exact_mod_cast hrr
          linarith
        have := final_ineq hq1 h315r hs (Real.log X) hL
        linarith
      · have hs : ((q : ℝ) - 1) / 2 ≤ r := by
          have : (r' : ℝ) ≤ r := by exact_mod_cast hrr
          linarith
        have := final_ineq hq1 h315r' hs (Real.log X) hL
        linarith

theorem lemma_2 : Lemma_2 := by
  classical
  intro PH _
  refine ⟨fun q hq hKq => ?_, fun p hp hKp => ?_⟩
  · obtain ⟨hqp, _, hq3⟩ := hq
    unfold groupWeight groupMembers
    rw [sum_insert (by
      intro h; have := ((mem_filter.1 h).2.1).2.2.1; omega)]
    apply weight_bound hqp hKq
    intro x hx
    obtain ⟨hxr, hg, hlpf⟩ := mem_filter.1 hx
    refine ⟨mem_range.1 hxr, hg.1, ?_⟩
    have hne : (Phi x).primeFactors.Nonempty := by
      apply Nat.nonempty_primeFactors.2; unfold Phi; nlinarith [hg.1.two_le]
    obtain ⟨r, hr, hre⟩ := exists_mem_eq_sup _ hne id
    unfold largestPrimeFactor at hlpf
    rw [hre] at hlpf; simp only [id] at hlpf; subst hlpf
    exact Nat.dvd_of_mem_primeFactors hr
  · have h2 := w_le hp.1.two_le
    have : (100001 : ℝ) ≤ p := by unfold K at hKp; exact_mod_cast hKp
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

end LeanProofs.OCP.OddPerfectGroups
