import LeanProofs.E142.PeriodicLifts.GraphPoly
import LeanProofs.E142.PeriodicLifts.GraphSet

/-!
# periodic-lifts, Proposition 11: encoding the graph ("Encoding the graph", page 12)

`graph_degFree`: for a prime `p`, a set `T ⊆ [0,h)` free of weighted triples `a x + b z = (a+b) y` and of
nonconstant length-`2D` sequences of degree `≤ D/2`, with `2^{D+1}(a+b) h ≤ p`, the set
`A = {x + p (x² mod p) : x ∈ T}` contains no nonconstant length-`2D` sequence of degree `≤ D`. The polynomial `S`
of the paper enters through its integer multiple: `S ∈ ℤ[X]` of degree `D` with leading coefficient `L`,
`deg(S² - L² G) ≤ D` (`G = ∏_{i<2D}(z - i)`), with `a S(u) + b S(w) = (a+b) S(v)` and `p ∤ L`, `p ∤ S(u) - S(v)`.

Route = the paper's. (1) The `(D+1)`-st differences of the integers `x_i` vanish mod `p` and are `< p` in
absolute value, so vanish; hence also those of `y_i = x_i² mod p`. (2) Over `𝔽_p` both are values of polynomials
`X, Y` of degree `≤ D` with `X(i)² = Y(i)` at the `2D` positions. (3) If `deg X < D` then `X² = Y`, so
`deg X ≤ D/2`, and the `(D/2+1)`-st differences of `x_i` vanish (mod `p`, then by size), so `x` is constant by the
choice of `T`. (4) If `deg X = D` with leading coefficient `c`, then `X² - Y = c² G`, `(X - c'S)(X + c'S)` has
degree `≤ D` (`c' = c/L`), `X + c'S` has degree `D`, so `X = c'S + e`; the relation then holds mod `p` for
`x_u, x_v, x_w`, hence over `ℤ`, so `x_u = x_v` by the choice of `T`, while `x_u - x_v = c'(S(u) - S(v)) ≠ 0`
mod `p`. Referee: every step recomputed; no gap.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

/-- An integer of absolute value `< p` divisible by `p` is zero, stated for casts to `ZMod p`. -/
theorem eq_zero_of_zmod {p : ℕ} {z : ℤ} (hz : (z : ZMod p) = 0) (hb : |z| < p) : z = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 hz) hb

theorem degLE_zmod {p k D : ℕ} {f : ℕ → ℤ} (hf : DegLE k D f) : DegLE k D (fun j => (f j : ZMod p)) := by
  intro i hi
  exact (fwdDiff_iter_map (Int.castAddHom (ZMod p)) f (D + 1) i).trans (by simp [hf i hi])

theorem graph_degFree {D e : ℕ} (hDe : D = 2 * e) (he : 1 ≤ e) (S : ℤ[X]) (L : ℤ)
    (hSdeg : S.natDegree = D) (hlead : S.leadingCoeff = L)
    (hsq : (S ^ 2 - C (L ^ 2) * ∏ i ∈ range (2 * D), (X - C (i : ℤ))).natDegree ≤ D)
    {u v w a b : ℕ} (hu : u < 2 * D) (hv : v < 2 * D) (hw : w < 2 * D) (ha : 0 < a) (hb : 0 < b)
    (hrel : (a : ℤ) * S.eval (u : ℤ) + b * S.eval (w : ℤ) = (a + b) * S.eval (v : ℤ))
    {p h : ℕ} (hp : p.Prime) (hp2D : 2 * D < p) (hpL : ¬ (p : ℤ) ∣ L)
    (hpuv : ¬ (p : ℤ) ∣ (S.eval (u : ℤ) - S.eval (v : ℤ))) (hph : 2 ^ (D + 1) * (a + b) * h ≤ p)
    {T : Finset ℕ} (hT : T ⊆ range h)
    (htri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, a * x + b * z = (a + b) * y → x = y)
    (hfree : DegFree (2 * D) e (T : Set ℕ)) :
    DegFree (2 * D) D ((T.image fun x => x + p * (x ^ 2 % p) : Finset ℕ) : Set ℕ) := by
  have := Fact.mk hp
  intro s hs hdeg
  have hD2 : 2 ≤ D := by omega
  have hab1 : 1 ≤ a + b := by omega
  -- choose the `x_j`
  have hx : ∀ j, ∃ x : ℕ, j < 2 * D → x ∈ T ∧ s j = x + p * (x ^ 2 % p) := by
    intro j
    by_cases hj : j < 2 * D
    · obtain ⟨x, hxT, hxs⟩ := mem_image.1 (hs j hj)
      exact ⟨x, fun _ => ⟨hxT, hxs.symm⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose x hx using hx
  have hxh : ∀ j < 2 * D, x j < h := fun j hj => mem_range.1 (hT (hx j hj).1)
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- a bound for differences of `x`
  have hbound : ∀ r ≤ D + 1, ∀ i, i + r < 2 * D → |(fwdDiff 1)^[r] (fun j => (x j : ℤ)) i| < p := by
    intro r hr i hi
    have h1 := abs_fwdDiff_iter_le (fun j => (x j : ℤ)) r i ((h : ℤ) - 1) fun j hj => by
      have := hxh (i + j) (by omega)
      exact ⟨by positivity, by have : ((x (i + j) : ℕ) : ℤ) < h := by exact_mod_cast this
                               linarith⟩
    have h2 : (2 : ℤ) ^ r ≤ 2 ^ (D + 1) := pow_le_pow_right₀ (by norm_num) hr
    have h3 : ((2 ^ (D + 1) * (a + b) * h : ℕ) : ℤ) ≤ p := by exact_mod_cast hph
    push_cast at h3
    have hh : (0 : ℤ) ≤ h := by positivity
    have hab' : (1 : ℤ) ≤ a + b := by exact_mod_cast hab1
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · exfalso; have := hxh 0 (by omega); omega
    have hh1 : (1 : ℤ) ≤ h := by exact_mod_cast h0
    calc |(fwdDiff 1)^[r] (fun j => (x j : ℤ)) i| ≤ 2 ^ r * ((h : ℤ) - 1) := h1
      _ ≤ 2 ^ (D + 1) * ((h : ℤ) - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ < 2 ^ (D + 1) * h := by have : (0 : ℤ) < 2 ^ (D + 1) := by positivity
                                nlinarith
      _ ≤ 2 ^ (D + 1) * (a + b) * h := by
          have h4 : (0 : ℤ) ≤ 2 ^ (D + 1) * h := by positivity
          calc (2 : ℤ) ^ (D + 1) * h = 2 ^ (D + 1) * h * 1 := by ring
            _ ≤ 2 ^ (D + 1) * h * (a + b) := mul_le_mul_of_nonneg_left hab' h4
            _ = 2 ^ (D + 1) * (a + b) * h := by ring
      _ ≤ p := h3
  -- (1) `x` and `y` have degree `≤ D` over `ℤ`
  set y : ℕ → ℕ := fun j => x j ^ 2 % p with hy
  have hsplit : ∀ i, i + D + 1 < 2 * D →
      (fwdDiff 1)^[D + 1] (fun j => (x j : ℤ)) i + p * (fwdDiff 1)^[D + 1] (fun j => (y j : ℤ)) i = 0 := by
    intro i hi
    have h0 := hdeg i hi
    rw [fwdDiff_iter_congr (y := fun j => (x j : ℤ) + p * (y j : ℤ)) fun j hj => by
      rw [(hx (i + j) (by omega)).2]; push_cast; rfl] at h0
    rw [← h0]
    have : (fun j => (x j : ℤ) + p * (y j : ℤ)) = (fun j => (x j : ℤ)) + (p : ℤ) • (fun j => (y j : ℤ)) := by
      funext j; simp
    rw [this, fwdDiff_iter_add, fwdDiff_iter_const_smul]
    simp
  have hxdeg : DegLE (2 * D) D (fun j => (x j : ℤ)) := by
    intro i hi
    have h1 := hsplit i hi
    refine Int.eq_zero_of_abs_lt_dvd ⟨-(fwdDiff 1)^[D + 1] (fun j => (y j : ℤ)) i, by linarith⟩
      (hbound (D + 1) le_rfl i (by omega))
  have hydeg : DegLE (2 * D) D (fun j => (y j : ℤ)) := by
    intro i hi
    have h1 := hsplit i hi
    rw [hxdeg i hi, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left hp'.ne'
  -- (2) polynomials over `𝔽_p`
  obtain ⟨PX, hPXd, hPX⟩ := exists_poly_zmod (by omega : D < p) (degLE_zmod (p := p) hxdeg)
  obtain ⟨PY, hPYd, hPY⟩ := exists_poly_zmod (by omega : D < p) (degLE_zmod (p := p) hydeg)
  have hsqv : ∀ j < 2 * D, (PX ^ 2 - PY).eval (j : ZMod p) = 0 := by
    intro j hj
    rw [eval_sub, eval_pow, hPX j hj, hPY j hj]
    simp only [hy, Int.cast_natCast, ZMod.natCast_mod]
    push_cast; ring
  have hinj : Function.Injective (fun j : Fin (2 * D) => ((j : ℕ) : ZMod p)) := by
    intro j j' hjj
    simp only at hjj
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hjj
    exact Fin.ext hjj
  have h2D0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  rcases lt_or_eq_of_le hPXd with hlt | heq
  · -- (3) `deg X < D`
    have hR : PX ^ 2 - PY = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun j => hsqv j j.2) ?_
      rw [Fintype.card_fin]
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by omega))
      exact natDegree_pow_le.trans_lt (by omega)
    have hXe : PX.natDegree ≤ e := by
      have h1 : (PX ^ 2).natDegree ≤ D := by rw [sub_eq_zero.1 hR]; exact hPYd
      rw [natDegree_pow] at h1; omega
    have hxe : DegLE (2 * D) e (fun j => (x j : ℤ)) := by
      intro i hi
      have h0 := degLE_eval hXe (2 * D) i hi
      rw [fwdDiff_iter_congr (y := fun j => ((x j : ℤ) : ZMod p)) fun j hj => by
        rw [hPX (i + j) (by omega)]] at h0
      have h1 : ((((fwdDiff 1)^[e + 1] (fun j => (x j : ℤ)) i : ℤ)) : ZMod p) = 0 :=
        (fwdDiff_iter_map (Int.castAddHom (ZMod p)) (fun j => (x j : ℤ)) (e + 1) i).symm.trans h0
      exact eq_zero_of_zmod h1 (hbound (e + 1) (by omega) i (by omega))
    have hxc := hfree (fun j => x j) (fun j hj => (hx j hj).1) hxe
    intro i hi
    rw [(hx i hi).2, (hx 0 (by omega)).2, hxc i hi]
  · -- (4) `deg X = D`: impossible
    exfalso
    set c := PX.leadingCoeff with hc
    have hX0 : PX ≠ 0 := by intro h0; rw [h0, natDegree_zero] at heq; omega
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 hX0
    set G : (ZMod p)[X] := ∏ i ∈ range (2 * D), (X - C (i : ZMod p)) with hG
    have hGm : G.Monic := monic_prod_X_sub_C _ _
    have hGd : G.natDegree = 2 * D := by rw [hG, natDegree_finsetProd_X_sub_C_eq_card, card_range]
    have hR : PX ^ 2 - PY - C (c ^ 2) * G = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun j => ?_) ?_
      · have : G.eval ((j : ℕ) : ZMod p) = 0 := by
          rw [hG, eval_prod]
          exact prod_eq_zero (mem_range.2 j.2) (by simp)
        simp only [eval_sub, eval_mul, eval_C, this, mul_zero, sub_zero]
        rw [← eval_sub]; exact hsqv j j.2
      · rw [Fintype.card_fin]
        by_contra hge
        push Not at hge
        have hle : (PX ^ 2 - PY - C (c ^ 2) * G).natDegree ≤ 2 * D := by
          refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
          · exact natDegree_pow_le.trans (by omega)
          · omega
          · exact (natDegree_C_mul_le _ _).trans hGd.le
        have hcoef : (PX ^ 2 - PY - C (c ^ 2) * G).coeff (2 * D) = 0 := by
          rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : PY.natDegree < 2 * D),
            show 2 * D = 2 * PX.natDegree by omega, coeff_pow_of_natDegree_le le_rfl,
            ← hGd.trans (show 2 * D = 2 * PX.natDegree by omega)]
          rw [show G.coeff G.natDegree = 1 from hGm, mul_one, sub_zero]
          exact sub_eq_zero.2 rfl
        have heq2 : (PX ^ 2 - PY - C (c ^ 2) * G).natDegree = 2 * D := le_antisymm hle hge
        have hne : PX ^ 2 - PY - C (c ^ 2) * G ≠ 0 := by
          intro h0; rw [h0, natDegree_zero] at heq2; omega
        have := leadingCoeff_ne_zero.2 hne
        rw [leadingCoeff, heq2, hcoef] at this
        exact this rfl
    -- the polynomial `S` over `𝔽_p`
    set Sp : (ZMod p)[X] := S.map (Int.castRingHom (ZMod p)) with hSp
    have hL0 : ((L : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpL
    have hSpD : Sp.coeff D = (L : ZMod p) := by
      rw [hSp, coeff_map, ← hSdeg]
      show (Int.castRingHom (ZMod p)) S.leadingCoeff = _
      rw [hlead]; simp
    have hSpd : Sp.natDegree ≤ D := (natDegree_map_le).trans hSdeg.le
    have hGmap : (∏ i ∈ range (2 * D), (X - C (i : ℤ))).map (Int.castRingHom (ZMod p)) = G := by
      rw [Polynomial.map_prod]; simp [hG]
    have hsqp : (Sp ^ 2 - C ((L : ZMod p) ^ 2) * G).natDegree ≤ D := by
      have : Sp ^ 2 - C ((L : ZMod p) ^ 2) * G =
          (S ^ 2 - C (L ^ 2) * ∏ i ∈ range (2 * D), (X - C (i : ℤ))).map (Int.castRingHom (ZMod p)) := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, hGmap]; simp [hSp]
      rw [this]; exact natDegree_map_le.trans hsq
    set c' := c * ((L : ℤ) : ZMod p)⁻¹ with hc'
    have hcL : c' * (L : ZMod p) = c := by rw [hc', mul_assoc, inv_mul_cancel₀ hL0, mul_one]
    have hprod : (PX - C c' * Sp) * (PX + C c' * Sp) = PY - C (c' ^ 2) * (Sp ^ 2 - C ((L : ZMod p) ^ 2) * G) := by
      have hPXsq : PX ^ 2 = PY + C (c ^ 2) * G := by linear_combination hR
      have : C (c' ^ 2) * C ((L : ZMod p) ^ 2) = C (c ^ 2) := by
        rw [← C_mul, ← mul_pow, hcL]
      have e1 : C (c' ^ 2) = C c' ^ 2 := C_pow
      linear_combination hPXsq - G * this + Sp ^ 2 * e1
    have hplus : (PX + C c' * Sp).natDegree = D := by
      refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · exact (natDegree_add_le _ _).trans (max_le hPXd ((natDegree_C_mul_le _ _).trans hSpd))
      · rw [coeff_add, coeff_C_mul, hSpD, hcL, ← heq]
        show PX.leadingCoeff + c ≠ 0
        rw [← hc, ← two_mul]; exact mul_ne_zero h2D0 hc0
    have hminus : ∃ e0 : ZMod p, PX - C c' * Sp = C e0 := by
      by_cases hz : PX - C c' * Sp = 0
      · exact ⟨0, by rw [hz, C_0]⟩
      · have hpz : PX + C c' * Sp ≠ 0 := by
          intro h0; rw [h0, natDegree_zero] at hplus; omega
        have h1 := natDegree_mul hz hpz
        rw [hprod, hplus] at h1
        have h2 : (PY - C (c' ^ 2) * (Sp ^ 2 - C ((L : ZMod p) ^ 2) * G)).natDegree ≤ D :=
          (natDegree_sub_le _ _).trans (max_le hPYd ((natDegree_C_mul_le _ _).trans hsqp))
        have h3 : (PX - C c' * Sp).natDegree = 0 := by omega
        exact ⟨_, eq_C_of_natDegree_eq_zero h3⟩
    obtain ⟨e0, he0⟩ := hminus
    have hval : ∀ j < 2 * D, ((x j : ℤ) : ZMod p) = c' * ((S.eval (j : ℤ) : ℤ) : ZMod p) + e0 := by
      intro j hj
      have h1 := congrArg (eval ((j : ℕ) : ZMod p)) he0
      rw [eval_sub, eval_mul, eval_C, eval_C, hPX j hj] at h1
      have h2 : Sp.eval ((j : ℕ) : ZMod p) = ((S.eval (j : ℤ) : ℤ) : ZMod p) := by
        rw [hSp, eval_map, show ((j : ℕ) : ZMod p) = Int.castRingHom (ZMod p) (j : ℤ) by simp,
          eval₂_at_apply]
        rfl
      rw [h2] at h1; linear_combination h1
    -- the weighted relation mod `p`, then over `ℤ`
    have hrelp : (((a : ℤ) * x u + b * x w - (a + b) * x v : ℤ) : ZMod p) = 0 := by
      push_cast
      have hu' := hval u hu; have hv' := hval v hv; have hw' := hval w hw
      push_cast at hu' hv' hw'
      rw [hu', hv', hw']
      have := congrArg (fun z : ℤ => (z : ZMod p)) hrel
      push_cast at this
      linear_combination c' * this
    have habs : |(a : ℤ) * x u + b * x w - (a + b) * x v| < p := by
      have h1 := hxh u hu; have h2 := hxh v hv; have h3 := hxh w hw
      have h3' : ((2 ^ (D + 1) * (a + b) * h : ℕ) : ℤ) ≤ p := by exact_mod_cast hph
      push_cast at h3'
      have hx1 : ((x u : ℕ) : ℤ) < h := by exact_mod_cast h1
      have hx2 : ((x v : ℕ) : ℤ) < h := by exact_mod_cast h2
      have hx3 : ((x w : ℕ) : ℤ) < h := by exact_mod_cast h3
      have hA : (0 : ℤ) ≤ a := by positivity
      have hB : (0 : ℤ) ≤ b := by positivity
      have hx1' : ((x u : ℕ) : ℤ) ≤ h - 1 := by linarith
      have hx2' : ((x v : ℕ) : ℤ) ≤ h - 1 := by linarith
      have hx3' : ((x w : ℕ) : ℤ) ≤ h - 1 := by linarith
      have p1 := mul_le_mul_of_nonneg_left hx1' hA
      have p2 := mul_le_mul_of_nonneg_left hx3' hB
      have p3 := mul_le_mul_of_nonneg_left hx2' (add_nonneg hA hB)
      have q1 : (0 : ℤ) ≤ a * x u := by positivity
      have q2 : (0 : ℤ) ≤ b * x w := by positivity
      have q3 : (0 : ℤ) ≤ (a + b) * x v := by positivity
      have h2D : (1 : ℤ) ≤ 2 ^ (D + 1) := one_le_pow₀ (by norm_num)
      have hhab : ((a : ℤ) + b) * h ≤ 2 ^ (D + 1) * (a + b) * h := by
        have h5 : (0 : ℤ) ≤ (a + b) * h := by positivity
        calc ((a : ℤ) + b) * h = 1 * ((a + b) * h) := by ring
          _ ≤ 2 ^ (D + 1) * ((a + b) * h) := mul_le_mul_of_nonneg_right h2D h5
          _ = 2 ^ (D + 1) * (a + b) * h := by ring
      have hab1' : (1 : ℤ) ≤ a + b := by exact_mod_cast hab1
      rw [abs_lt]; constructor <;> linarith
    have hz := eq_zero_of_zmod hrelp habs
    have huv : x u = x v := htri _ (hx u hu).1 _ (hx v hv).1 _ (hx w hw).1 (by
      have : ((a * x u + b * x w : ℕ) : ℤ) = (((a + b) * x v : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this)
    have hdiff : c' * (((S.eval (u : ℤ) - S.eval (v : ℤ) : ℤ)) : ZMod p) = 0 := by
      have := (hval u hu).symm.trans ((congrArg (fun n : ℕ => ((n : ℤ) : ZMod p)) huv).trans (hval v hv))
      push_cast; linear_combination this
    have hc'0 : c' ≠ 0 := mul_ne_zero hc0 (inv_ne_zero hL0)
    have := (mul_eq_zero.1 hdiff).resolve_left hc'0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact hpuv this

end LeanProofs.E142.PeriodicLifts
