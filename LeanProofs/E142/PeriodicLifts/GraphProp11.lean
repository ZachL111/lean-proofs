import LeanProofs.E142.PeriodicLifts.GraphMain
import LeanProofs.E142.PeriodicLifts.GraphRolle
import LeanProofs.E142.PeriodicLifts.Statements

/-!
# periodic-lifts, Proposition 11 (prop:graph, page 11), all even `D ≥ 4`

* `exists_graphS`: an integer multiple of the paper's `S`: `S ∈ ℤ[X]` of degree `D`, leading coefficient `L ≠ 0`,
  `deg(S² - L² G) ≤ D`. The paper determines the coefficients of a monic rational `S` "from highest to lowest,
  matching at degrees `2D-1, …, D+1`; each new coefficient enters linearly with multiplier two"; to stay in `ℤ` each
  step here replaces `S` by `2L S - c X^{k-D}` (`c` the coefficient of `X^k` in `S² - L² G`, `k = 2D-1-m`), which
  kills that coefficient and doubles-and-squares the leading coefficient.
* `three_values` (in `GraphRolle.lean`), applied to `S/L` over `ℝ`, gives `u, v, w` with `S(u), S(v), S(w)`
  distinct; ordered, `a = S(w) - S(v)`, `b = S(v) - S(u)` (in the orientation where both are positive) give
  `a S(u) + b S(w) = (a+b) S(v)`, the paper's `(eq:triple)`.
* `proposition_11 : Proposition_11` by `terminal_of_graph`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem exists_graphS_aux (D : ℕ) (hD : 1 ≤ D) : ∀ m, m + 1 ≤ D → ∃ (S : ℤ[X]) (L : ℤ), L ≠ 0 ∧
    S.natDegree = D ∧ S.leadingCoeff = L ∧
    (S ^ 2 - C (L ^ 2) * ∏ i ∈ range (2 * D), (X - C (i : ℤ))).natDegree ≤ 2 * D - 1 - m := by
  set G : ℤ[X] := ∏ i ∈ range (2 * D), (X - C (i : ℤ)) with hG
  have hGm : G.Monic := monic_prod_X_sub_C _ _
  have hGd : G.natDegree = 2 * D := by rw [hG, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨X ^ D, 1, one_ne_zero, natDegree_X_pow D, leadingCoeff_X_pow D, ?_⟩
    rw [Nat.sub_zero]
    refine natDegree_le_pred ?_ ?_
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [← pow_mul, natDegree_X_pow]; omega
      · exact (natDegree_C_mul_le _ _).trans hGd.le
    · rw [coeff_sub, ← pow_mul, coeff_X_pow, if_pos (by ring), coeff_C_mul, one_pow, one_mul, ← hGd]
      rw [show G.coeff G.natDegree = 1 from hGm]; simp
  | succ m ih =>
    intro hm
    obtain ⟨S, L, hL, hSd, hSl, hS2⟩ := ih (by omega)
    set k := 2 * D - 1 - m with hk
    set c := (S ^ 2 - C (L ^ 2) * G).coeff k with hc
    set j := D - 1 - m with hj
    have hjk : j + D = k := by omega
    refine ⟨C (2 * L) * S - C c * X ^ j, 2 * L ^ 2, by positivity, ?_, ?_, ?_⟩
    · have hle : (C (2 * L) * S - C c * X ^ j).natDegree ≤ D :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hSd.le)
          ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)))
      refine natDegree_eq_of_le_of_coeff_ne_zero hle ?_
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero, ← hSd]
      show 2 * L * S.leadingCoeff ≠ 0
      rw [hSl]; positivity
    · have hle : (C (2 * L) * S - C c * X ^ j).natDegree ≤ D :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hSd.le)
          ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)))
      have hco : (C (2 * L) * S - C c * X ^ j).coeff D = 2 * L ^ 2 := by
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero, ← hSd]
        show 2 * L * S.leadingCoeff = _
        rw [hSl]; ring
      rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hco]; positivity), hco]
    · have hid : (C (2 * L) * S - C c * X ^ j) ^ 2 - C ((2 * L ^ 2) ^ 2) * G =
          C (4 * L ^ 2) * (S ^ 2 - C (L ^ 2) * G) - C (4 * L * c) * (X ^ j * S) + C (c ^ 2) * X ^ (2 * j) := by
        simp only [C_mul, C_pow, map_ofNat]; ring
      rw [hid, show 2 * D - 1 - (m + 1) = k - 1 by omega]
      refine natDegree_le_pred ?_ ?_
      · refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
        · exact (natDegree_C_mul_le _ _).trans hS2
        · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
          rw [natDegree_X_pow, hSd]; omega
        · refine (natDegree_C_mul_le _ _).trans ?_
          rw [natDegree_X_pow]; omega
      · rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow, if_neg (by omega),
          ← hc, ← hjk, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left, ← hSd]
        show 4 * L ^ 2 * c - 4 * L * c * S.leadingCoeff + c ^ 2 * 0 = 0
        rw [hSl]; ring

theorem exists_graphS (D : ℕ) (hD : 1 ≤ D) : ∃ (S : ℤ[X]) (L : ℤ), L ≠ 0 ∧ S.natDegree = D ∧
    S.leadingCoeff = L ∧ (S ^ 2 - C (L ^ 2) * ∏ i ∈ range (2 * D), (X - C (i : ℤ))).natDegree ≤ D := by
  obtain ⟨S, L, h1, h2, h3, h4⟩ := exists_graphS_aux D hD (D - 1) (by omega)
  exact ⟨S, L, h1, h2, h3, h4.trans (by omega)⟩

/-- **Proposition 11.** -/
theorem proposition_11 : Proposition_11 := by
  intro D hD hEven
  obtain ⟨e, he⟩ := hEven
  have hDe : D = 2 * e := by omega
  obtain ⟨S, L, hL, hSd, hSl, hsq⟩ := exists_graphS D (by omega)
  -- `S / L` over `ℝ`
  set SR : ℝ[X] := C ((L : ℝ)⁻¹) * S.map (Int.castRingHom ℝ) with hSR
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hmapd : (S.map (Int.castRingHom ℝ)).natDegree = D := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hSd]
  have hSRd : SR.natDegree = D := by rw [hSR, natDegree_C_mul (inv_ne_zero hLR), hmapd]
  have hSRl : SR.leadingCoeff = 1 := by
    rw [hSR, leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 (inv_ne_zero hLR)), leadingCoeff_map_of_injective
      (RingHom.injective_int _), hSl]
    simp [hLR]
  have hSRsq : (SR ^ 2 - ∏ j ∈ range (2 * D), (X - C (j : ℝ))).natDegree ≤ D := by
    have : SR ^ 2 - ∏ j ∈ range (2 * D), (X - C (j : ℝ)) =
        C ((L : ℝ)⁻¹ ^ 2) * (S ^ 2 - C (L ^ 2) * ∏ i ∈ range (2 * D), (X - C (i : ℤ))).map (Int.castRingHom ℝ) := by
      have hprod : (∏ i ∈ range (2 * D), (X - C (i : ℤ))).map (Int.castRingHom ℝ) =
          ∏ j ∈ range (2 * D), (X - C (j : ℝ)) := by rw [Polynomial.map_prod]; simp
      have hc : C ((L : ℝ)⁻¹) * C (L : ℝ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hLR, C_1]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, hprod, hSR]
      simp only [eq_intCast, Int.cast_pow, C_pow]
      linear_combination ((∏ j ∈ range (2 * D), (X - C (j : ℝ))) * (C ((L : ℝ)⁻¹) * C (L : ℝ) + 1)) * hc
    rw [this]
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hsq)
  obtain ⟨u, v, w, hu, hv, hw, h1, h2⟩ := three_values (by omega) SR hSRd hSRl hSRsq
  have hval : ∀ i : ℕ, SR.eval (i : ℝ) = (L : ℝ)⁻¹ * ((S.eval (i : ℤ) : ℤ) : ℝ) := by
    intro i
    rw [hSR, eval_mul, eval_C, eval_map, show (i : ℝ) = Int.castRingHom ℝ (i : ℤ) by simp, eval₂_at_apply]
    rfl
  rw [hval, hval] at h1 h2
  -- orient by the sign of `L`
  rcases lt_or_gt_of_ne hL with hneg | hpos
  · have hLi : (L : ℝ)⁻¹ < 0 := inv_lt_zero.2 (by exact_mod_cast hneg)
    have e1 : S.eval (v : ℤ) < S.eval (u : ℤ) := by
      have := (mul_lt_mul_left_of_neg hLi).1 h1; exact_mod_cast this
    have e2 : S.eval (w : ℤ) < S.eval (v : ℤ) := by
      have := (mul_lt_mul_left_of_neg hLi).1 h2; exact_mod_cast this
    -- roles swapped: `w` is the smallest
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = S.eval (u : ℤ) - S.eval (v : ℤ) := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = S.eval (v : ℤ) - S.eval (w : ℤ) := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    exact terminal_of_graph hDe (by omega) S L hL hSd hSl hsq hw hv hu (a := a) (b := b) (by omega) (by omega)
      (by rw [ha, hb]; ring) (by omega)
  · have hLi : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hpos)
    have e1 : S.eval (u : ℤ) < S.eval (v : ℤ) := by
      have := (mul_lt_mul_iff_right₀ hLi).1 h1; exact_mod_cast this
    have e2 : S.eval (v : ℤ) < S.eval (w : ℤ) := by
      have := (mul_lt_mul_iff_right₀ hLi).1 h2; exact_mod_cast this
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = S.eval (w : ℤ) - S.eval (v : ℤ) := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = S.eval (v : ℤ) - S.eval (u : ℤ) := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    exact terminal_of_graph hDe (by omega) S L hL hSd hSl hsq hu hv hw (a := a) (b := b) (by omega) (by omega)
      (by rw [ha, hb]; ring) (by omega)

end LeanProofs.E142.PeriodicLifts

namespace LeanProofs.E142.PeriodicLifts

/-- The hypotheses of Proposition 11 can be met (`D = 4`, used for `γ` at `(8, 4)`). -/
theorem proposition_11_hypotheses : 4 ≤ (4 : ℕ) ∧ Even (4 : ℕ) := ⟨le_rfl, ⟨2, rfl⟩⟩

end LeanProofs.E142.PeriodicLifts
