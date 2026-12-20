import LeanProofs.Common.OddWeird.Basic

/-!
# Lemma 2 of `erdos470-i/arithmetic` (the transfer of the interval from `m` to `mp`)

`transfer`: if `m` satisfies the interval condition (1), `m = p^a A` with `p` prime, `p ∤ A`, `A > 1`, and
`p^{a+1} G(A) ≤ T(m)`, `2 p L(A) ≥ A`, then `mp` satisfies (1) and `G(mp) ≤ G(m)`.

The proof follows the paper: the proper divisors of `mp` are those of `m`, `p^{a+1}` times the proper divisors
of `A`, and `m`; translates of the old interval by `p^{a+1} 𝒫(A)` touch; then `m` is adjoined. For the gap
bound, sums below `B` come from `𝒫(m)`, the central interval is full, and complementation treats the top end
(`gapAll_of_interval_symm`).
-/

namespace LeanProofs.OddWeird

open Finset

/-- A gap bound from a smaller set `S` near `0`, a full central interval `[B, top' - B]`, and symmetry. -/
theorem gapAll_of_interval_symm {S S' : Finset ℕ} {top top' g B : ℕ} (hS : S ⊆ S') (h0 : 0 ∈ S)
    (hgap : GapAll S top g) (hBtop : B ≤ top) (hg : 1 ≤ g) (hint : IntervalIn S' B top')
    (hsymm : ∀ y ∈ S', y ≤ top' → top' - y ∈ S') : GapAll S' top' g := by
  intro y hy
  by_cases h1 : y < B
  · obtain ⟨z, hz, h2, h3⟩ := hgap y (by omega)
    exact ⟨z, hS hz, h2, h3⟩
  by_cases h2 : y + 1 + B ≤ top'
  · exact ⟨y + 1, hint _ (by omega) (by omega), by omega, by omega⟩

  have hne : (S.filter (· < top' - y)).Nonempty := ⟨0, mem_filter.2 ⟨h0, by omega⟩⟩
  obtain ⟨w, hwS, hwy, hwmax⟩ : ∃ w ∈ S, w < top' - y ∧ ∀ z ∈ S, z < top' - y → z ≤ w :=
    ⟨_, (mem_filter.1 (max'_mem _ hne)).1, (mem_filter.1 (max'_mem _ hne)).2,
      fun z hz hzy => le_max' _ z (mem_filter.2 ⟨hz, hzy⟩)⟩
  obtain ⟨z, hzS, hwz, hzg⟩ := hgap w (by omega)
  have hz : top' - y ≤ z := by
    by_contra h
    have := hwmax z hzS (by omega)
    omega
  exact ⟨top' - w, hsymm w (hS hwS) (by omega), by omega, by omega⟩

theorem one_le_gapP {n : ℕ} (hn : 0 < properSum n) : 1 ≤ gapP n := by
  obtain ⟨z, _, h1, h2⟩ := gapAll_ppSums n 0 hn
  omega

theorem two_mul_le_properSum_of_intervalCond {B m : ℕ} (h : IntervalCond B m) (hm : 0 < m) :
    2 * B ≤ properSum m := by
  have h2 := h.2
  unfold marginT at h2
  have : (0 : ℤ) < m := by exact_mod_cast hm
  have : (2 * B : ℤ) ≤ properSum m := by linarith
  exact_mod_cast this

/-- **Lemma 2 of `erdos470-i/arithmetic`** (the transfer), in the core's notation. -/
theorem transfer {B m p a A : ℕ} (hB : 1 ≤ B) (hm : IntervalCond B m) (hp : p.Prime) (hmA : m = p ^ a * A)
    (hpA : ¬ p ∣ A) (hA : 1 < A) (h1 : ((p ^ (a + 1) * gapP A : ℕ) : ℤ) ≤ marginT B m)
    (h2 : A ≤ 2 * p * properSum A) : IntervalCond B (m * p) ∧ gapP (m * p) ≤ gapP m := by
  have hA0 : 0 < A := by omega
  have hp0 : 0 < p := hp.pos
  set c := p ^ (a + 1) with hc
  have hc0 : 0 < c := pow_pos hp0 _
  have hm0 : 0 < m := by rw [hmA]; positivity
  have hmp : m * p = c * A := by rw [hmA, hc, pow_succ]; ring
  -- the decomposition of the proper divisors of `mp`
  set W2 := A.properDivisors.image (c * ·) with hW2
  have hdecomp : (m * p).properDivisors = insert m (m.properDivisors ∪ W2) := by
    rw [hmp, hc, properDivisors_pow_succ_mul hp hpA hA0, ← hmA,
      ← Nat.insert_self_properDivisors hm0.ne', insert_union]
  have hdis : Disjoint m.properDivisors W2 :=
    (disjoint_properDivisors_pow_succ_mul hp hpA (a := a)).mono_left
      (by rw [← hmA]; exact Nat.properDivisors_subset_divisors)
  have hmnot : m ∉ m.properDivisors ∪ W2 := by
    rw [mem_union]; rintro (h | h)
    · exact Nat.self_notMem_properDivisors h
    · have := disjoint_left.1 (disjoint_properDivisors_pow_succ_mul hp hpA (a := a))
        (Nat.mem_divisors_self _ (by rw [← hmA]; exact hm0.ne')) (by rw [← hmA]; exact h)
      exact this
  have hsumW2 : ∑ i ∈ W2, i = c * properSum A := sum_image_mul hc0
  have hsumU : ∑ i ∈ m.properDivisors ∪ W2, i = properSum m + c * properSum A := by
    rw [sum_union hdis, hsumW2]; rfl
  have hLmp : properSum (m * p) = m + (properSum m + c * properSum A) := by
    unfold properSum
    rw [hdecomp, sum_insert hmnot, hsumU]; rfl
  -- integer facts
  have hT := hm.2
  unfold marginT at hT h1
  have h1' : c * gapP A + 2 * B ≤ properSum m + 1 := by
    have : ((c * gapP A : ℕ) : ℤ) + 2 * B ≤ properSum m + 1 := by linarith
    exact_mod_cast this
  have hmle : m ≤ 2 * c * properSum A := by
    rw [hmA, hc, pow_succ]
    calc p ^ a * A ≤ p ^ a * (2 * p * properSum A) := Nat.mul_le_mul_left _ h2
      _ = 2 * (p ^ a * p) * properSum A := by ring
  have hmfit : m + 2 * B ≤ (properSum m + c * properSum A) + 1 := by
    have : (m : ℤ) ≤ 2 * c * properSum A := by exact_mod_cast hmle
    have : ((m + 2 * B : ℕ) : ℤ) ≤ ((properSum m + c * properSum A + 1 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  -- the interval at `mp`
  have hU : IntervalIn (sums (m.properDivisors ∪ W2)) B (properSum m + c * properSum A) := by
    intro y hy1 hy2
    obtain ⟨u, hu, v, hv, rfl⟩ := interval_translates hm.1 (zero_mem_sums A.properDivisors)
      (gapAll_ppSums A) h1' y hy1 hy2
    refine add_mem_sums_union hdis hu ?_
    rw [hW2, sums_image_mul hc0]
    exact mem_image.2 ⟨v, hv, rfl⟩
  have hint : IntervalIn (ppSums (m * p)) B (properSum (m * p)) := by
    have := interval_insert hmnot (by rwa [hsumU]) (by rwa [hsumU])
    unfold ppSums; rw [hdecomp]
    rw [sum_insert hmnot, hsumU] at this
    rw [hLmp]; exact this
  refine ⟨⟨hint, ?_⟩, ?_⟩
  · -- `mp ≤ 2 T(mp)`
    have := mul_marginT_le hB hm0 hp0
    rw [mul_comm p m] at this
    have hT' : (m : ℤ) ≤ 2 * marginT B m := hm.2
    push_cast
    have hp1 : (0 : ℤ) ≤ p := by positivity
    nlinarith
  · -- `G(mp) ≤ G(m)`
    have hL2 := two_mul_le_properSum_of_intervalCond hm hm0
    rw [gapP_le_iff]
    refine gapAll_of_interval_symm (S := ppSums m) (top := properSum m) (B := B) ?_
      (zero_mem_sums _) (gapAll_ppSums m) (by omega) (one_le_gapP (by omega)) hint
      (fun y hy _ => ppSums_compl hy)
    unfold ppSums; rw [hdecomp]
    exact sums_mono (subset_union_left.trans (subset_insert _ _))

end LeanProofs.OddWeird
