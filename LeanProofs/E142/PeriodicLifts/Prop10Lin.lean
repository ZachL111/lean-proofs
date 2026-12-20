import LeanProofs.E142.PeriodicLifts.Thin
import Mathlib.Data.Nat.Choose.Dvd

/-!
# periodic-lifts, Proposition 10: the combinatorial argument

Notation of the paper: `π` has `r` blocks, `s = dim blockSpace k D π`, `t = r - s`.

* `exists_vanishing`: for fewer than `s` blocks there is a nonzero element of the space vanishing on them.
* `indicator_trivial` ("First `t ≥ 1`"): if `D + 2 ≤ p ≤ k` with `p` prime, no proper nonempty set of positions
  has an indicator of degree `≤ D`. The paper reduces the indicator modulo `p` and sums monomials over `𝔽_p`;
  here the same fact is the Newton expansion `x_n = ∑_{j ≤ D} C(n,j) Δ^j x_0` with integral `Δ^j x_0`, summed
  over `n < p` with `∑_{n<p} C(n,j) = C(p,j+1) ≡ 0 mod p` for `j ≤ D < p - 1`.
* `finrank_lt_card`: hence `s ≤ r - 1`, i.e. `t ≥ 1`.
* `ceil_bound`: "the `t+1` smallest blocks have size at least `k - D`; each remaining block has size at least
  `⌈(k-D)/(t+1)⌉` and their total is at most `D`", in the form `(s-1) ⌈(k-D)/(t+1)⌉ ≤ D`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset

theorem exists_vanishing {k D : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (Q : Finset (Finset (Fin k))) (hQ : Q ⊆ π.parts)
    (hcard : Q.card < Module.finrank ℚ (blockSpace k D π)) :
    ∃ y ∈ blockSpace k D π, y ≠ 0 ∧ ∀ P ∈ Q, ∀ i ∈ P, y i = 0 := by
  classical
  have hrep : ∀ P ∈ Q, ∃ i, i ∈ P := fun P hP => π.nonempty_of_mem_parts (hQ hP)
  choose rep hrep using hrep
  let ev : blockSpace k D π →ₗ[ℚ] (Q → ℚ) :=
    { toFun := fun y P => (y : Fin k → ℚ) (rep P.1 P.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin : Module.finrank ℚ (Q → ℚ) < Module.finrank ℚ (blockSpace k D π) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hcard
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) hfin)
  refine ⟨y, y.2, fun h => hy0 (Subtype.ext h), fun P hP i hi => ?_⟩
  have h1 : (y : Fin k → ℚ) (rep P hP) = 0 := congrFun (LinearMap.mem_ker.1 hy) ⟨P, hP⟩
  have hpart : π.part i = π.part (rep P hP) := by
    rw [π.part_eq_of_mem (hQ hP) hi, π.part_eq_of_mem (hQ hP) (hrep P hP)]
  rw [(mem_blockSpace.1 y.2).2 i (rep P hP) hpart, h1]

theorem sum_range_choose_eq (j : ℕ) : ∀ n : ℕ, ∑ m ∈ range n, m.choose j = n.choose (j + 1)
  | 0 => by simp
  | n + 1 => by rw [sum_range_succ, sum_range_choose_eq j n, Nat.choose_succ_succ', add_comm]

/-- Newton's formula over `ℤ` for an integer sequence of degree `≤ D`, at positions `< k`. -/
theorem int_newton {k D : ℕ} {w : ℕ → ℤ} (hw : DegLE k D w) {n : ℕ} (hn : n < k) :
    w n = ∑ j ∈ range (D + 1), (n.choose j : ℤ) * (fwdDiff 1)^[j] w 0 := by
  have hR : DegLE k D (fun m => (w m : ℝ)) := degLE_intCast_iff.2 hw
  have h := eq_newton_of_degLE hR hn
  simp only [fwdDiff_iter_intCast] at h
  exact_mod_cast h

/-- The mod-`p` step ("First `t ≥ 1`"): a set of positions whose indicator has degree `≤ D` is empty or
everything, when a prime `p` satisfies `D + 2 ≤ p ≤ k`. -/
theorem indicator_trivial {k D p : ℕ} (hp : p.Prime) (hDp : D + 2 ≤ p) (hpk : p ≤ k) (P0 : Finset (Fin k))
    (hdeg : DegLE k D (extend (fun i => if i ∈ P0 then (1 : ℚ) else 0))) : P0 = ∅ ∨ P0 = univ := by
  classical
  set z : Fin k → ℚ := fun i => if i ∈ P0 then (1 : ℚ) else 0 with hz
  set w : ℕ → ℤ := fun n => if h : n < k then (if (⟨n, h⟩ : Fin k) ∈ P0 then 1 else 0) else 0 with hwdef
  have hzw : ∀ n, extend z n = ((w n : ℤ) : ℚ) := by
    intro n; simp only [extend, hwdef, hz]; split_ifs <;> simp
  have hw : DegLE k D w := by
    intro i hi
    have h1 := hdeg i hi
    rw [show extend z = fun n => ((w n : ℤ) : ℚ) from funext hzw] at h1
    have h2 := fwdDiff_iter_map (Int.castAddHom ℚ) w (D + 1) i
    simp only [Int.coe_castAddHom] at h2
    rw [h2] at h1
    exact_mod_cast h1
  have hw01 : ∀ n, w n = 0 ∨ w n = 1 := by
    intro n; simp only [hwdef]; split_ifs <;> simp
  -- the sum over the first `p` positions is divisible by `p`
  have hsum : ∑ n ∈ range p, w n = ∑ j ∈ range (D + 1), (fwdDiff 1)^[j] w 0 * (p.choose (j + 1) : ℤ) := by
    calc ∑ n ∈ range p, w n = ∑ n ∈ range p, ∑ j ∈ range (D + 1), (n.choose j : ℤ) * (fwdDiff 1)^[j] w 0 :=
          sum_congr rfl fun n hn => int_newton hw (by have := mem_range.1 hn; omega)
      _ = ∑ j ∈ range (D + 1), ∑ n ∈ range p, (n.choose j : ℤ) * (fwdDiff 1)^[j] w 0 := sum_comm
      _ = _ := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_mul, mul_comm]
          congr 1
          exact_mod_cast sum_range_choose_eq j p
  have hdvd : (p : ℤ) ∣ ∑ n ∈ range p, w n := by
    rw [hsum]
    refine dvd_sum fun j hj => Dvd.dvd.mul_left ?_ _
    have hj' := mem_range.1 hj
    exact_mod_cast Nat.Prime.dvd_choose_self hp (by omega) (by omega)
  have hlo : 0 ≤ ∑ n ∈ range p, w n := sum_nonneg fun n _ => by rcases hw01 n with h | h <;> rw [h] <;> norm_num
  have hhi : ∑ n ∈ range p, w n ≤ p := by
    calc ∑ n ∈ range p, w n ≤ ∑ n ∈ range p, (1 : ℤ) :=
          sum_le_sum fun n _ => by rcases hw01 n with h | h <;> rw [h] <;> norm_num
      _ = p := by simp
  obtain ⟨m, hm⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hm01 : m = 0 ∨ m = 1 := by
    have h1 : 0 ≤ m := by
      by_contra h; push Not at h; nlinarith
    have h2 : m ≤ 1 := by
      by_contra h; push Not at h; nlinarith
    omega
  -- the first `p` positions form more than `D` zeros of `z` or of `z - 1`
  set F : Finset (Fin k) := (univ : Finset (Fin p)).map ⟨Fin.castLE hpk, Fin.castLE_injective hpk⟩ with hF
  have hFcard : F.card = p := by simp [hF]
  have hFlt : ∀ i ∈ F, (i : ℕ) < p := by
    intro i hi; simp only [hF, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk] at hi
    obtain ⟨a, rfl⟩ := hi; simp
  have hwz : ∀ i : Fin k, ((w i : ℤ) : ℚ) = z i := by
    intro i; rw [← hzw]; simp [extend]
  rcases hm01 with rfl | rfl
  · -- all zero on the first `p` positions: `z = 0`
    left
    have hall : ∀ n ∈ range p, w n = 0 :=
      (sum_eq_zero_iff_of_nonneg fun n _ => by rcases hw01 n with h | h <;> rw [h] <;> norm_num).1
        (by rw [hm]; ring)
    by_contra hne
    have hz0 : z ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
      have := congrFun h0 i
      simp [hz, hi] at this
    have hcard := card_zeros_le ((show extend z = extend z from rfl) ▸ hdeg) hz0
    have : F ⊆ univ.filter (fun i => z i = 0) := by
      intro i hi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← hwz, hall i (mem_range.2 (hFlt i hi)), Int.cast_zero]
    have := card_le_card this
    omega
  · -- all one on the first `p` positions: `z = 1`
    right
    have hall : ∀ n ∈ range p, w n = 1 := by
      have h1 : ∑ n ∈ range p, (1 - w n) = 0 := by
        rw [sum_sub_distrib, hm]; simp
      intro n hn
      have := (sum_eq_zero_iff_of_nonneg fun n _ => by
        rcases hw01 n with h | h <;> rw [h] <;> norm_num).1 h1 n hn
      linarith
    by_contra hne
    set z' : Fin k → ℚ := fun i => z i - 1 with hz'
    have hdeg' : DegLE k D (extend z') := by
      have h1 : DegLE k D (extend z - fun _ => (1 : ℚ)) := hdeg.sub (degLE_const k D 1)
      refine (degLE_congr fun n hn => ?_).1 h1
      simp [extend, hz', hn]
    have hz0 : z' ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ : ∃ i, i ∉ P0 := by
        by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
      have := congrFun h0 i
      simp [hz', hz, hi] at this
    have hcard := card_zeros_le hdeg' hz0
    have : F ⊆ univ.filter (fun i => z' i = 0) := by
      intro i hi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [hz']
      rw [← hwz, hall i (mem_range.2 (hFlt i hi))]; simp
    have := card_le_card this
    omega

/-- `t ≥ 1`: the space has dimension less than the number of blocks, when `r ≥ 2` and a prime `p` satisfies
`D + 2 ≤ p ≤ k`. -/
theorem finrank_lt_card {k D p : ℕ} (hp : p.Prime) (hDp : D + 2 ≤ p) (hpk : p ≤ k)
    (π : Finpartition (univ : Finset (Fin k))) (hr : 2 ≤ π.parts.card) :
    Module.finrank ℚ (blockSpace k D π) < π.parts.card := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨P0, hP0⟩ := Finset.card_pos.1 (by omega : 0 < π.parts.card)
  have hQ : (π.parts.erase P0).card < Module.finrank ℚ (blockSpace k D π) := by
    rw [card_erase_of_mem hP0]; omega
  obtain ⟨y, hyW, hy0, hyv⟩ := exists_vanishing π _ (erase_subset _ _) hQ
  have hyW' := mem_blockSpace.1 hyW
  -- `y` vanishes off `P0`
  have hoff : ∀ i, i ∉ P0 → y i = 0 := by
    intro i hi
    exact hyv (π.part i) (mem_erase.2 ⟨fun h => hi (h ▸ π.mem_part (mem_univ i)),
      π.part_mem.2 (mem_univ i)⟩) i (π.mem_part (mem_univ i))
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy0 (funext h)
  have hi₀P : i₀ ∈ P0 := by by_contra h; exact hi₀ (hoff i₀ h)
  have hconst : ∀ i ∈ P0, y i = y i₀ := fun i hi =>
    hyW'.2 i i₀ (by rw [π.part_eq_of_mem hP0 hi, π.part_eq_of_mem hP0 hi₀P])
  have hzW : (y i₀)⁻¹ • y ∈ blockSpace k D π := Submodule.smul_mem _ _ hyW
  have hzeq : (y i₀)⁻¹ • y = fun i => if i ∈ P0 then (1 : ℚ) else 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [hconst i h, inv_mul_cancel₀ hi₀]
    · rw [hoff i h, mul_zero]
  rw [hzeq] at hzW
  rcases indicator_trivial hp hDp hpk P0 (mem_blockSpace.1 hzW).1 with h | h
  · rw [h] at hP0; exact π.empty_notMem_parts hP0
  · -- another block is disjoint from `P0 = univ`
    obtain ⟨P1, hP1, hne⟩ := exists_mem_ne (by omega : 1 < π.parts.card) P0
    obtain ⟨j, hj⟩ := π.nonempty_of_mem_parts hP1
    have hdisj := π.disjoint hP1 hP0 hne
    rw [h] at hdisj
    exact disjoint_left.1 hdisj hj (mem_univ j)

/-- The size argument: if fewer than `s` blocks always have total size at most `D`, and `s < r`, then
`(s-1) ⌈(k-D)/(t+1)⌉ ≤ D` with `t = r - s`. -/
theorem ceil_bound {β : Type*} [DecidableEq β] (parts : Finset β) (c : β → ℕ) {k D s : ℕ}
    (hsum : ∑ P ∈ parts, c P = k) (hDk : D < k) (hsr : s < parts.card)
    (hQ : ∀ Q ⊆ parts, Q.card < s → ∑ P ∈ Q, c P ≤ D) (hs1 : 1 ≤ s) :
    (s - 1) * ((k - D + (parts.card - s)) / (parts.card - s + 1)) ≤ D := by
  set t := parts.card - s with ht
  set cc := (k - D + t) / (t + 1) with hcc
  set Big := parts.filter (fun P => cc ≤ c P) with hBig
  by_cases hB : s - 1 ≤ Big.card
  · obtain ⟨Q, hQB, hQc⟩ := exists_subset_card_eq hB
    have h1 : Q.card • cc ≤ ∑ P ∈ Q, c P :=
      card_nsmul_le_sum Q c cc fun P hP => (mem_filter.1 (hQB hP)).2
    have h2 := hQ Q (hQB.trans (filter_subset _ _)) (by omega)
    rw [hQc, smul_eq_mul] at h1
    omega
  · push Not at hB
    obtain ⟨Q, hBQ, hQp, hQc⟩ := exists_subsuperset_card_eq (filter_subset _ parts) hB.le (by omega)
    set L := parts \ Q with hL
    have hLc : L.card = t + 1 := by rw [hL, card_sdiff_of_subset hQp, hQc]; omega
    have hLsmall : ∀ P ∈ L, c P ≤ cc - 1 := by
      intro P hP
      have hPp := (mem_sdiff.1 hP).1
      have hPQ := (mem_sdiff.1 hP).2
      have : ¬ cc ≤ c P := fun h => hPQ (hBQ (mem_filter.2 ⟨hPp, h⟩))
      omega
    have h1 : ∑ P ∈ L, c P ≤ L.card • (cc - 1) := sum_le_card_nsmul L c (cc - 1) hLsmall
    rw [hLc, smul_eq_mul] at h1
    have h2 : ∑ P ∈ L, c P + ∑ P ∈ Q, c P = k := by rw [hL, sum_sdiff hQp, hsum]
    have h3 := hQ Q hQp (by omega)
    have h4 : (t + 1) * cc ≤ k - D + t := by rw [hcc, mul_comm]; exact Nat.div_mul_le_self _ _
    have h5 : (t + 1) * (cc - 1) = (t + 1) * cc - (t + 1) := Nat.mul_sub_one _ _
    omega

end LeanProofs.E142.PeriodicLifts
