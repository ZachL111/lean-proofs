import LeanProofs.E142.PeriodicLifts.L5Ext
import LeanProofs.E142.PeriodicLifts.L5Asymp
import LeanProofs.E142.PeriodicLifts.Decomp
import LeanProofs.E142.PeriodicLifts.Thin

/-!
# periodic-lifts, Lemma 5 (lem:bin, page 4, "A common sum of squares")

The paper's proof, step by step:
1. `W_i = ∑_j x_{j,i}²` extends to `W̃_i = ∑_j (P_j(i) + u_{j,i})² = Q(i) + R_i`, where
   `Q = ∑_j (P_j² + mean(u_j²))` (the paper's `C`) and `R` collects the cross terms and the mean-zero periodic
   terms; `G(E) R = 0` (`L5Rec.lean`), so `Φ(E)(W̃ - W_0) = 0`.
2. Bezout `a (X-1)^{2D+1} + b G = 1` gives `Q(i) - W_0 = (bG)(E)(W̃ - W_0)(i)`, a fixed linear function of the
   first `K(D,r)` values of `W̃ - W_0`, all of size `≤ d^{-3D}` (`op_bound`): `|Q(i) - W_0| ≤ B d^{-3D}` for
   `i ≤ 2D`, hence every Newton coefficient of `Q - W_0` is `O(d^{-3D})` and `Q(v) ≤ d + O((Dh)^{2D} d^{-3D})` for
   integers `0 ≤ v ≤ Dh`.
3. `P_j(v)² ≤ Q(v)`; Lagrange interpolation of `t ↦ P_j(th)` at `t = 0, …, D` bounds its coefficients, so
   `|P_j(i) - P_j(0)| ≤ (D+1) Λ √(max Q) · k/h` for `i < k`; with `h = ⌈d^{3/2+1/(4D)}⌉` this is `o(1/d)`
   (`exists_scale`).
4. Lemma 4(b) (`M_r (u_i - u_0) ∈ ℤ`) and `‖M_r x_{j,0}‖ ≥ 1/d` give
   `{M_r x_{j,i}} = {M_r x_{j,0}} + M_r (P_j(i) - P_j(0))`, a polynomial of degree `≤ D`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem KDr_ge {D r : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r) : D + r + 1 ≤ KDr D r := by
  have hA : r ≤ Ar r := by
    unfold Ar
    calc r = ∑ _p ∈ Icc 1 r, 1 := by simp
      _ ≤ ∑ p ∈ Icc 1 r, p.totient :=
          sum_le_sum fun p hp => Nat.totient_pos.2 (by rw [mem_Icc] at hp; omega)
  have : Ar r - 1 ≤ (D + 1) * (Ar r - 1) := Nat.le_mul_of_pos_left _ (by omega)
  unfold KDr; omega

theorem fract_bounds_of_circNorm {y d : ℝ} (h : 1 / d ≤ circNorm y) :
    1 / d ≤ Int.fract y ∧ Int.fract y ≤ 1 - 1 / d := by
  unfold circNorm at h
  have h1 := round_le y ⌊y⌋
  have h2 := round_le y (⌊y⌋ + 1)
  rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg y)] at h1
  have e : y - ((⌊y⌋ + 1 : ℤ) : ℝ) = Int.fract y - 1 := by rw [← Int.self_sub_floor]; push_cast; ring
  rw [e] at h2
  have h2' : |Int.fract y - 1| = 1 - Int.fract y := by
    rw [abs_of_neg (by linarith [Int.fract_lt_one y])]; ring
  rw [h2'] at h2
  constructor <;> linarith

theorem op_sub (f g : ℝ[X]) (s : ℕ → ℝ) : op (f - g) s = op f s - op g s := by
  simp [op, map_sub]

theorem fwdDiff_iter_sub_const (f : ℕ → ℝ) (c : ℝ) (n i : ℕ) :
    (fwdDiff 1)^[n + 1] (fun j => f j - c) i = (fwdDiff 1)^[n + 1] f i := by
  rw [show (fun j => f j - c) = f + fun _ => -c by funext j; simp [sub_eq_add_neg], fwdDiff_iter_add,
    Pi.add_apply, fwdDiff_iter_const, add_zero]

/-- **Lemma 5** (lem:bin). -/
theorem lemma_5 : Lemma_5 := by
  intro D r k hD hr hk
  classical
  set K := KDr D r with hKdef
  have hKk : D + r + 1 ≤ k := (KDr_ge hD hr).trans hk
  obtain ⟨a, b, hab⟩ := isCoprime_G D r
  set G := Gpoly D r with hGdef
  obtain ⟨B, hB0, hB⟩ := op_bound (Phi_monic D r) (b * G) (2 * D)
  rw [natDegree_Phi hr] at hB
  obtain ⟨Λ, hΛ0, hΛ⟩ := lagrange_coeff_bound D
  set M : ℝ := (Mr D r : ℝ) with hMdef
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set c : ℝ := B * (1 + 2 * D * 4 ^ D) with hcdef
  obtain ⟨d₀, hd₀⟩ := exists_scale D hD (M * (D + 1) * Λ) c (by positivity) (by positivity) k
  refine ⟨max d₀ 1, fun d hd x hx01 hcirc hdec hsep hbin j₀ => ?_⟩
  have hd1 : 1 ≤ d := le_of_max_le_right hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨h, hhk, hh1, hfin⟩ := hd₀ d (le_of_max_le_left hd)
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh1
  have hdec' : ∀ j, ∃ P : ℝ[X], P.natDegree ≤ D ∧ ∃ p : ℕ, ∃ u : ℕ → ℝ, IsPeriodicPart r p u ∧
      ∀ i < k, x i j = P.eval (i : ℝ) + u i := hdec
  choose P hPdeg p u hu hxu using hdec'
  obtain ⟨β, hβ⟩ := hbin
  set δ : ℝ := (d : ℝ) ^ (-(3 * D : ℝ)) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  set cbar : Fin d → ℝ := fun j => (1 / (p j : ℝ)) * ∑ l ∈ range (p j), u j l ^ 2 with hcbar
  have hcbar0 : ∀ j, 0 ≤ cbar j := fun j => by
    simp only [hcbar]; exact mul_nonneg (by positivity) (sum_nonneg fun l _ => sq_nonneg _)
  set Q : ℝ[X] := ∑ j, (P j ^ 2 + C (cbar j)) with hQdef
  set Qs : ℕ → ℝ := fun i => Q.eval (i : ℝ) with hQs
  have hQeval : ∀ y : ℝ, Q.eval y = ∑ j, ((P j).eval y ^ 2 + cbar j) := by
    intro y; simp [hQdef, eval_finsetSum]
  have hQdeg : Q.natDegree ≤ 2 * D := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_pow_le.trans (by nlinarith [hPdeg j])
  have hQpoly : PolySeq (2 * D) Qs := fun i => fwdDiff_iter_poly_eval (by omega) i
  set Wt : ℕ → ℝ := fun i => ∑ j, ((P j).eval (i : ℝ) + u j i) ^ 2 with hWt
  have hWx : ∀ i < k, Wt i = ∑ j, x i j ^ 2 := fun i hi =>
    sum_congr rfl fun j _ => by rw [hxu j i hi]
  set W0 : ℝ := Wt 0 with hW0
  set R : ℕ → ℝ := fun i => ∑ j, (2 * ((P j).eval (i : ℝ) * u j i) + (u j i ^ 2 - cbar j)) with hR
  have hWQR : ∀ i, Wt i = Qs i + R i := by
    intro i
    simp only [hWt, hQs, hR, hQeval, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  -- `G(E)` kills `R`
  have hGR : op G R = 0 := by
    have hR' : R = ∑ j, ((2 : ℝ) • (fun i : ℕ => (P j).eval (i : ℝ) * u j i) +
        fun i : ℕ => u j i ^ 2 - cbar j) := by
      funext i; simp [hR, Finset.sum_apply]
    rw [hR', map_sum]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨hp1, hpr, hper, hmean⟩ := hu j
    rw [map_add, map_smul]
    have h1 : op G (fun i : ℕ => (P j).eval (i : ℝ) * u j i) = 0 := by
      obtain ⟨g', hg'⟩ := geom_pow_dvd_G (D := D) hp1 hpr
      rw [hGdef, hg', op_mul, op_comm, op_geom_pow_kill D _ (u j) hper hmean
        (fun i => fwdDiff_iter_poly_eval (by have := hPdeg j; omega) i), map_zero]
    have h2 : op G (fun i : ℕ => u j i ^ 2 - cbar j) = 0 := by
      obtain ⟨g', hg'⟩ := geom_dvd_G (D := D) hp1 hpr
      have hper2 : Periodic (p j) (fun i => u j i ^ 2 - cbar j) := fun i => by simp only [hper i]
      have hmean2 : ∑ i ∈ range (p j), (u j i ^ 2 - cbar j) = 0 := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hcbar]
        have : (p j : ℝ) ≠ 0 := by exact_mod_cast (show p j ≠ 0 by omega)
        field_simp; ring
      rw [hGdef, hg', op_mul, op_comm, op_geom_kill_periodic hper2 hmean2, map_zero]
    rw [h1, h2, smul_zero, add_zero]
  -- `Φ(E)` kills `W̃ - W_0`, and `(bG)(E)` maps it to `Q - W_0`
  set Qc : ℕ → ℝ := fun i => Qs i - W0 with hQc
  have hQcpoly : (fwdDiff 1)^[2 * D + 1] Qc = 0 := by
    funext i; rw [hQc, fwdDiff_iter_sub_const]; exact hQpoly i
  set s : ℕ → ℝ := fun i => Wt i - W0 with hs
  have hsQR : s = Qc + R := by funext i; simp only [hs, hQc, Pi.add_apply, hWQR]; ring
  have hGs : op G s = op G Qc := by rw [hsQR, map_add, hGR, add_zero]
  have hPhi : op (Phi D r) s = 0 := by
    rw [Phi, ← hGdef, op_mul, hGs, op_comm, op_pow_X_sub_one, hQcpoly, map_zero]
  have hproj : op (b * G) s = Qc := by
    have h1 : b * G = 1 - a * (X - 1) ^ (2 * D + 1) := by linear_combination hab
    rw [op_mul, hGs, ← op_mul, h1, op_sub, op_one, op_mul, op_pow_X_sub_one, hQcpoly, map_zero, sub_zero]
  -- the first `K` values of `s` are at most `d^{-3D}`
  have hsK : ∀ l < K, |s l| ≤ δ := by
    intro l hl
    have h1 := hβ l (by omega)
    have h2 := hβ 0 (by omega)
    rw [← hWx l (by omega)] at h1
    rw [← hWx 0 (by omega)] at h2
    simp only [hs, hW0]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hQ2D : ∀ i ≤ 2 * D, |Qs i - W0| ≤ B * δ := by
    intro i hi
    have := hB s hPhi δ hsK i hi
    rwa [hproj] at this
  -- `Q(v) ≤ d + c (Dh)^{2D} d^{-3D}` for `v ≤ Dh`
  have hW0d : W0 ≤ d := by
    rw [hW0, hWx 0 (by omega)]
    calc ∑ j, x 0 j ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := sum_le_sum fun j _ => by
          have := hx01 0 (by omega) j
          nlinarith [this.1, this.2]
      _ = d := by simp
  set Smax : ℝ := d + c * ((D * h : ℕ) : ℝ) ^ (2 * D) * δ with hSmax
  have hQv : ∀ v : ℕ, v ≤ D * h → Qs v ≤ Smax := by
    intro v hv
    have hdeg : DegLE (v + 1) (2 * D) Qs := degLE_of_poly hQdeg fun i _ => rfl
    have hnew := eq_newton_of_degLE hdeg (Nat.lt_succ_self v)
    have hDh1 : (1 : ℝ) ≤ ((D * h : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    have hterm : ∀ m ∈ range (2 * D), |(v.choose (m + 1) : ℝ) * (fwdDiff 1)^[m + 1] Qs 0| ≤
        ((D * h : ℕ) : ℝ) ^ (2 * D) * (4 ^ D * (B * δ)) := by
      intro m hm
      have hm' := mem_range.1 hm
      have hΔ : (fwdDiff 1)^[m + 1] Qs 0 = (fwdDiff 1)^[m + 1] Qc 0 := by
        rw [hQc, fwdDiff_iter_sub_const]
      rw [hΔ, abs_mul, Nat.abs_cast]
      have h1 : |(fwdDiff 1)^[m + 1] Qc 0| ≤ 2 ^ (m + 1) * (B * δ) :=
        abs_fwdDiff_iter_zero_le Qc (m + 1) fun l hl => hQ2D l (by omega)
      have h2 : (2 : ℝ) ^ (m + 1) ≤ 4 ^ D := by
        calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * D) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4 ^ D := by rw [pow_mul]; norm_num
      have h3 : (v.choose (m + 1) : ℝ) ≤ ((D * h : ℕ) : ℝ) ^ (2 * D) := by
        calc (v.choose (m + 1) : ℝ) ≤ (v : ℝ) ^ (m + 1) := by exact_mod_cast Nat.choose_le_pow v (m + 1)
          _ ≤ ((D * h : ℕ) : ℝ) ^ (m + 1) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hv) _
          _ ≤ ((D * h : ℕ) : ℝ) ^ (2 * D) := pow_le_pow_right₀ hDh1 (by omega)
      calc (v.choose (m + 1) : ℝ) * |(fwdDiff 1)^[m + 1] Qc 0|
          ≤ ((D * h : ℕ) : ℝ) ^ (2 * D) * (2 ^ (m + 1) * (B * δ)) :=
            mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
        _ ≤ ((D * h : ℕ) : ℝ) ^ (2 * D) * (4 ^ D * (B * δ)) := by gcongr
    have hsum : ∑ m ∈ range (2 * D), (v.choose (m + 1) : ℝ) * (fwdDiff 1)^[m + 1] Qs 0 ≤
        2 * D * (((D * h : ℕ) : ℝ) ^ (2 * D) * (4 ^ D * (B * δ))) := by
      calc ∑ m ∈ range (2 * D), (v.choose (m + 1) : ℝ) * (fwdDiff 1)^[m + 1] Qs 0
          ≤ ∑ _m ∈ range (2 * D), ((D * h : ℕ) : ℝ) ^ (2 * D) * (4 ^ D * (B * δ)) :=
            sum_le_sum fun m hm => (le_abs_self _).trans (hterm m hm)
        _ = 2 * D * (((D * h : ℕ) : ℝ) ^ (2 * D) * (4 ^ D * (B * δ))) := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have h0 : Qs 0 ≤ W0 + B * δ := by
      have := hQ2D 0 (Nat.zero_le _); rw [abs_le] at this; linarith
    have hnew' : Qs v = (∑ m ∈ range (2 * D), (v.choose (m + 1) : ℝ) * (fwdDiff 1)^[m + 1] Qs 0) + Qs 0 := by
      rw [hnew, sum_range_succ']; simp
    have hBd : B * δ ≤ ((D * h : ℕ) : ℝ) ^ (2 * D) * (B * δ) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hDh1)
    rw [hnew', hSmax, hcdef]
    nlinarith
  -- `|P_j(v)| ≤ √Smax` for `v ≤ Dh`
  have hPv : ∀ j, ∀ v : ℕ, v ≤ D * h → |(P j).eval (v : ℝ)| ≤ Real.sqrt Smax := by
    intro j v hv
    refine Real.abs_le_sqrt ?_
    have h1 : (P j).eval (v : ℝ) ^ 2 ≤ Qs v := by
      simp only [hQs, hQeval]
      calc (P j).eval (v : ℝ) ^ 2 ≤ (P j).eval (v : ℝ) ^ 2 + cbar j := le_add_of_nonneg_right (hcbar0 j)
        _ ≤ ∑ j', ((P j').eval (v : ℝ) ^ 2 + cbar j') :=
            single_le_sum (f := fun j' => (P j').eval (v : ℝ) ^ 2 + cbar j')
              (fun j' _ => add_nonneg (sq_nonneg _) (hcbar0 j')) (mem_univ j)
    exact h1.trans (hQv v hv)
  -- interpolation on the nodes `0, h, …, Dh`
  have hPdiff : ∀ j, ∀ i < k, |(P j).eval (i : ℝ) - (P j).eval 0| ≤ (D + 1) * Λ * Real.sqrt Smax * (k / h) := by
    intro j i hi
    set q := (P j).comp (C (h : ℝ) * X) with hq
    have hqdeg : q.natDegree ≤ D := by
      refine natDegree_comp_le.trans ?_
      have : (C (h : ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      nlinarith [hPdeg j]
    have hqeval : ∀ y : ℝ, q.eval y = (P j).eval (h * y) := by intro y; simp [hq, eval_comp]
    have hqnodes : ∀ t ≤ D, |q.eval (t : ℝ)| ≤ Real.sqrt Smax := by
      intro t ht
      rw [hqeval, show (h : ℝ) * (t : ℝ) = ((h * t : ℕ) : ℝ) by push_cast; ring]
      exact hPv j _ (by nlinarith)
    have hcoef : ∀ m, |q.coeff m| ≤ Λ * Real.sqrt Smax := hΛ q hqdeg _ hqnodes
    set y : ℝ := (i : ℝ) / h with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ k / h := by
      rw [hy]; exact div_le_div_of_nonneg_right (by exact_mod_cast hi.le) hhr.le
    have hyle1 : y ≤ 1 := by
      refine hy1.trans ?_
      rw [div_le_one hhr]; exact_mod_cast hhk
    have hPi : (P j).eval (i : ℝ) = q.eval y := by rw [hqeval, hy]; field_simp
    have hP0 : (P j).eval 0 = q.eval 0 := by rw [hqeval, mul_zero]
    rw [hPi, hP0, eval_eq_sum_range' (n := D + 1) (by omega), eval_eq_sum_range' (n := D + 1) (by omega),
      ← sum_sub_distrib]
    calc |∑ m ∈ range (D + 1), (q.coeff m * y ^ m - q.coeff m * 0 ^ m)|
        ≤ ∑ m ∈ range (D + 1), |q.coeff m * y ^ m - q.coeff m * 0 ^ m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range (D + 1), Λ * Real.sqrt Smax * y := by
          refine sum_le_sum fun m _ => ?_
          rw [← mul_sub, abs_mul]
          have hym : |y ^ m - 0 ^ m| ≤ y := by
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp [hy0]
            · rw [zero_pow (by omega), sub_zero, abs_of_nonneg (by positivity)]
              exact pow_le_of_le_one hy0 hyle1 (by omega)
          exact mul_le_mul (hcoef m) hym (abs_nonneg _) (by positivity)
      _ = (D + 1) * (Λ * Real.sqrt Smax * y) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (D + 1) * (Λ * Real.sqrt Smax * (k / h)) := by gcongr
      _ = (D + 1) * Λ * Real.sqrt Smax * (k / h) := by ring
  -- the row `j₀`
  have hsmall : ∀ i < k, |M * ((P j₀).eval (i : ℝ) - (P j₀).eval 0)| < 1 / d := by
    intro i hi
    rw [abs_mul, abs_of_nonneg hM0]
    calc M * |(P j₀).eval (i : ℝ) - (P j₀).eval 0| ≤ M * ((D + 1) * Λ * Real.sqrt Smax * (k / h)) :=
          mul_le_mul_of_nonneg_left (hPdiff j₀ i hi) hM0
      _ = M * (D + 1) * Λ * Real.sqrt Smax * k / h := by ring
      _ < 1 / d := hfin
  obtain ⟨hf1, hf2⟩ := fract_bounds_of_circNorm (hsep j₀)
  have hint : ∀ i, ∃ z : ℤ, M * (u j₀ i - u j₀ 0) = z :=
    lemma_4b hKk (hcirc j₀) (hPdeg j₀) (hu j₀) (hxu j₀)
  set φ := Int.fract (M * x 0 j₀) with hφ
  have hrow : ∀ i < k, Int.fract (M * x i j₀) = φ + M * ((P j₀).eval (i : ℝ) - (P j₀).eval 0) := by
    intro i hi
    obtain ⟨z, hz⟩ := hint i
    have hx0 := hxu j₀ 0 (by omega)
    have hxi := hxu j₀ i hi
    have hsm := hsmall i hi
    rw [abs_lt] at hsm
    have hd' : (0 : ℝ) < 1 / d := by positivity
    have e : M * x i j₀ = ((⌊M * x 0 j₀⌋ + z : ℤ) : ℝ) + (φ + M * ((P j₀).eval (i : ℝ) - (P j₀).eval 0)) := by
      simp only [Nat.cast_zero] at hx0
      rw [show φ = M * x 0 j₀ - ⌊M * x 0 j₀⌋ from (Int.self_sub_floor _).symm]
      push_cast
      rw [hxi, hx0]
      linear_combination hz
    rw [e, Int.fract_intCast_add, Int.fract_eq_self]
    constructor <;> linarith
  refine (degLE_congr (y := fun i => (C (φ - M * (P j₀).eval 0) + C M * P j₀).eval (i : ℝ))
    fun i hi => ?_).2 (degLE_of_poly ?_ fun _ _ => rfl)
  · rw [hrow i hi]; simp only [eval_add, eval_C, eval_mul]; ring
  · refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
    exact (natDegree_C_mul_le _ _).trans (hPdeg j₀)

end LeanProofs.E142.PeriodicLifts
