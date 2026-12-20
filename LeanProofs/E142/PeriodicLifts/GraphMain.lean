import LeanProofs.E142.PeriodicLifts.GraphEncode
import LeanProofs.E142.PeriodicLifts.GraphAsymp
import Mathlib.NumberTheory.Bertrand

/-!
# periodic-lifts, Proposition 11: `r_{2D,D}(H) ≥ H^{1/2-o(1)}` from a polynomial `S`

`terminal_of_graph`: given `S ∈ ℤ[X]` of degree `D = 2e` with leading coefficient `L ≠ 0`,
`deg(S² - L² G) ≤ D`, and positions `u, v, w < 2D` with `a S(u) + b S(w) = (a+b) S(v)`, `a, b ≥ 1`,
`S(u) ≠ S(v)`, the terminal bound `TerminalBound (2D) D (1/2)` holds.

Assembly as in the paper: a Bertrand prime `p` with `p² ≤ H`, `p ≥ √H/4`; `h = ⌊p/K⌋`, `K = 2^{D+1}(a+b)`
(the paper's `C' > max(2^D, a+b)`); the digit set `T ⊆ [0,h)` with `C = 2^{e+1}(a+b)` (`graphT_large`, `n` digits
with `2/n ≤ ε/2`); `A = {x + p(x² mod p)} ⊆ [0, p²)` is free (`graph_degFree`) and has `|T|` elements.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem graph_final {H h K c ε n rt : ℝ} (hε : 0 < ε) (hc : 0 < c) (hK' : 1 ≤ K) (hn3 : 3 ≤ n)
    (h2n : 2 / n ≤ ε / 2) (hH1' : 1 ≤ H) (hrt : rt = Real.sqrt H) (hh_low : rt / (8 * K) ≤ h)
    (hHH1 : (8 * K / c) ^ (4 / (3 * ε)) ≤ H) : H ^ (1 / 2 - ε) ≤ c * h ^ (1 - 2 / n) := by
  have hn' : 0 < n := by linarith
  have hHpos : 0 < H := by linarith
  have hrt0 : 0 ≤ rt := by rw [hrt]; exact Real.sqrt_nonneg _
  set β := 1 - 2 / n with hβ
  have hβ0 : 0 ≤ β := by
    rw [hβ, sub_nonneg, div_le_one hn']; linarith
  have hβ1 : β ≤ 1 := by rw [hβ]; have : 0 ≤ 2 / n := by positivity
                         linarith
  have hhpos : 0 < rt / (8 * K) ∨ rt / (8 * K) = 0 := by
    rcases eq_or_lt_of_le (show 0 ≤ rt / (8 * K) by positivity) with h0 | h0
    · exact Or.inr h0.symm
    · exact Or.inl h0
  have e1 : (rt / (8 * K)) ^ β ≤ h ^ β := Real.rpow_le_rpow (by positivity) hh_low hβ0
  have e2 : (rt / (8 * K)) ^ β = H ^ (β / 2) / (8 * K) ^ β := by
    rw [Real.div_rpow hrt0 (by positivity), hrt, Real.sqrt_eq_rpow, ← Real.rpow_mul hHpos.le]
    ring_nf
  have e3 : (8 * K) ^ β ≤ 8 * K := by
    have h8 : (1 : ℝ) ≤ 8 * K := by linarith
    have := Real.rpow_le_rpow_of_exponent_le h8 hβ1
    rwa [Real.rpow_one] at this
  have e4 : H ^ (1 / 2 - ε / 4) ≤ H ^ (β / 2) :=
    Real.rpow_le_rpow_of_exponent_le hH1' (by rw [hβ]; linarith)
  have e5 : 8 * K / c ≤ H ^ (3 * ε / 4) := by
    have h1 : ((8 * K / c) ^ (4 / (3 * ε))) ^ (3 * ε / 4) ≤ H ^ (3 * ε / 4) :=
      Real.rpow_le_rpow (by positivity) hHH1 (by positivity)
    rw [← Real.rpow_mul (by positivity), show 4 / (3 * ε) * (3 * ε / 4) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have e6 : H ^ (1 / 2 - ε) * H ^ (3 * ε / 4) = H ^ (1 / 2 - ε / 4) := by
    rw [← Real.rpow_add hHpos]; ring_nf
  have hKpos : 0 < 8 * K := by linarith
  have hpowpos : 0 < H ^ (1 / 2 - ε) := by positivity
  have hb8 : 0 < (8 * K) ^ β := by positivity
  have hone : 1 ≤ H ^ (3 * ε / 4) * c / (8 * K) := by
    rw [le_div_iff₀ hKpos, one_mul]
    have := (div_le_iff₀ hc).1 e5; linarith
  calc H ^ (1 / 2 - ε) ≤ H ^ (1 / 2 - ε) * (H ^ (3 * ε / 4) * c / (8 * K)) := le_mul_of_one_le_right hpowpos.le hone
    _ = c * (H ^ (1 / 2 - ε / 4) / (8 * K)) := by rw [← e6]; ring
    _ ≤ c * (H ^ (β / 2) / (8 * K) ^ β) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        calc H ^ (1 / 2 - ε / 4) / (8 * K) ≤ H ^ (β / 2) / (8 * K) :=
              div_le_div_of_nonneg_right e4 hKpos.le
          _ ≤ H ^ (β / 2) / (8 * K) ^ β := div_le_div_of_nonneg_left (by positivity) hb8 e3
    _ = c * (rt / (8 * K)) ^ β := by rw [e2]
    _ ≤ c * h ^ β := mul_le_mul_of_nonneg_left e1 hc.le

theorem terminal_of_graph {D e : ℕ} (hDe : D = 2 * e) (he : 1 ≤ e) (S : ℤ[X]) (L : ℤ) (hL : L ≠ 0)
    (hSdeg : S.natDegree = D) (hlead : S.leadingCoeff = L)
    (hsq : (S ^ 2 - C (L ^ 2) * ∏ i ∈ range (2 * D), (X - C (i : ℤ))).natDegree ≤ D)
    {u v w a b : ℕ} (hu : u < 2 * D) (hv : v < 2 * D) (hw : w < 2 * D) (ha : 0 < a) (hb : 0 < b)
    (hrel : (a : ℤ) * S.eval (u : ℤ) + b * S.eval (w : ℤ) = (a + b) * S.eval (v : ℤ))
    (huv : S.eval (u : ℤ) ≠ S.eval (v : ℤ)) : TerminalBound (2 * D) D (1 / 2) := by
  intro ε hε
  set K := 2 ^ (D + 1) * (a + b) with hK
  set Cd := 2 ^ (e + 1) * (a + b) with hCd
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hCd1 : 1 ≤ Cd := Nat.one_le_iff_ne_zero.2 (by positivity)
  set n := ⌈4 / ε⌉₊ + 3 with hn
  have hn3 : 3 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by positivity
  have h2n : 2 / (n : ℝ) ≤ ε / 2 := by
    have : 4 / ε ≤ (n : ℝ) := by
      have := Nat.le_ceil (4 / ε); rw [hn]; push_cast; linarith
    rw [div_le_iff₀ hn']
    have := (div_le_iff₀ hε).1 this
    nlinarith
  obtain ⟨c, hc, h₀, hT⟩ := graphT_large Cd n hCd1 hn3
  set P0 := 2 * D + L.natAbs + (S.eval (u : ℤ) - S.eval (v : ℤ)).natAbs with hP0
  set M0 : ℕ := P0 + 2 * K + h₀ + 2 with hM0
  set H1 : ℝ := (8 * K / c) ^ (4 / (3 * ε)) with hH1
  refine ⟨(8 * K * M0) ^ 2 + ⌈H1⌉₊, fun H hH => ?_⟩
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hHge : ((8 * K * M0) ^ 2 : ℕ) ≤ H := by omega
  have hHpos : (0 : ℝ) < H := by
    have : (1 : ℝ) ≤ ((8 * K * M0) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : (((8 * K * M0) ^ 2 : ℕ) : ℝ) ≤ H := by exact_mod_cast hHge
    linarith
  -- the square root and the prime
  set rt := Real.sqrt H with hrt
  have hrt2 : rt ^ 2 = H := Real.sq_sqrt hHpos.le
  have hrt0 : 0 ≤ rt := Real.sqrt_nonneg _
  have hrtM : (8 * K * M0 : ℝ) ≤ rt := by
    rw [hrt]; apply Real.le_sqrt_of_sq_le
    have : (((8 * K * M0) ^ 2 : ℕ) : ℝ) ≤ H := by exact_mod_cast hHge
    push_cast at this; exact this
  have hM0' : (2 : ℝ) ≤ M0 := by
    have : 2 ≤ M0 := by omega
    exact_mod_cast this
  set r := ⌊rt⌋₊ with hr
  have hr1 : (r : ℝ) ≤ rt := Nat.floor_le hrt0
  have hr2 : rt < r + 1 := Nat.lt_floor_add_one rt
  have hr_ge : 4 ≤ r := by
    have : (4 : ℝ) ≤ rt := by nlinarith
    have : ((4 : ℕ) : ℝ) ≤ rt := by exact_mod_cast this
    exact Nat.le_floor this
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (r / 2) (by omega)
  have hpr : p ≤ r := by omega
  have hpH : p * p ≤ H := by
    have h1 : ((p * p : ℕ) : ℝ) ≤ H := by
      push_cast
      have : (p : ℝ) ≤ rt := le_trans (by exact_mod_cast hpr) hr1
      nlinarith
    exact_mod_cast h1
  have hp_low : rt / 4 ≤ p := by
    have : r ≤ 2 * p := by omega
    have : (r : ℝ) ≤ 2 * p := by exact_mod_cast this
    nlinarith
  -- `h = ⌊p / K⌋`
  set h := p / K with hh
  have hKh : K * h ≤ p := Nat.mul_div_le p K
  have hh_low : rt / (8 * K) ≤ h := by
    have h1 : (p : ℝ) < K * (h + 1) := by
      have : p < K * (h + 1) := by rw [hh]; exact Nat.lt_mul_div_succ p (by omega)
      exact_mod_cast this
    have h2 : rt / 4 ≥ 2 * K := by
      have : (2 * K : ℝ) ≤ M0 * K := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hhM : (M0 : ℝ) ≤ h := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hh_low
  have hhM' : M0 ≤ h := by exact_mod_cast hhM
  have hph : P0 < p := by
    have : h ≤ p := Nat.div_le_self _ _
    omega
  -- the digit set
  obtain ⟨m, s, hm1, hmh, hcard⟩ := hT h (by omega)
  set T := graphT n m Cd s with hTdef
  have hTsub : T ⊆ range h := (graphT_subset hCd1).trans (range_subset_range.2 hmh)
  have htri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, a * x + b * z = (a + b) * y → x = y := fun x hx y hy z hz hxyz =>
    (graphT_triple (by omega) ha hb (by rw [hCd]; exact Nat.le_mul_of_pos_left _ (by positivity)) hx hy hz
      hxyz).1
  have hfree : DegFree (2 * D) e (T : Set ℕ) :=
    graphT_degFree (by omega) (by rw [hCd]; exact Nat.le_mul_of_pos_right _ (by omega)) (by omega)
  have hnd : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ¬ (p : ℤ) ∣ z := by
    intro z hz hlt hd
    have := Int.natAbs_dvd_natAbs.2 hd
    simp only [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hz) this
    omega
  have hA := graph_degFree hDe he S L hSdeg hlead hsq hu hv hw ha hb hrel hp (by omega)
    (hnd L hL (by omega)) (hnd _ (sub_ne_zero.2 huv) (by omega))
    (by rw [show 2 ^ (D + 1) * (a + b) = K from rfl]; exact hKh) hTsub htri hfree
  -- the set `A` in `[0, H)`
  have hAsub : (T.image fun x => x + p * (x ^ 2 % p)) ⊆ range H := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have hx1 : x < p := lt_of_lt_of_le (mem_range.1 (hTsub hx)) (Nat.div_le_self _ _)
    have hx2 : x ^ 2 % p < p := Nat.mod_lt _ hp.pos
    rw [mem_range]
    have : x + p * (x ^ 2 % p) < p * p :=
      calc x + p * (x ^ 2 % p) < p + p * (x ^ 2 % p) := by omega
        _ = p * (x ^ 2 % p + 1) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left _ (by omega)
    exact lt_of_lt_of_le this hpH
  have hAcard : (T.image fun x => x + p * (x ^ 2 % p)).card = T.card := by
    refine card_image_of_injOn fun x hx x' hx' hxx => ?_
    have h1 : x < p := lt_of_lt_of_le (mem_range.1 (hTsub hx)) (Nat.div_le_self _ _)
    have h2 : x' < p := lt_of_lt_of_le (mem_range.1 (hTsub hx')) (Nat.div_le_self _ _)
    have := congrArg (· % p) hxx
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have hrk : ((T.image fun x => x + p * (x ^ 2 % p)).card : ℝ) ≤ rkD (2 * D) D H := by exact_mod_cast card_le_rkD hAsub hA
  -- the final inequality
  rw [hAcard] at hrk
  refine le_trans ?_ (hcard.trans hrk)
  have hHH1 : (8 * K / c) ^ (4 / (3 * ε)) ≤ (H : ℝ) :=
    le_trans (Nat.le_ceil H1) (by exact_mod_cast (show ⌈H1⌉₊ ≤ H by omega))
  have hH1' : (1 : ℝ) ≤ H := by
    have : (1 : ℝ) ≤ ((8 * K * M0) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : (((8 * K * M0) ^ 2 : ℕ) : ℝ) ≤ H := by exact_mod_cast hHge
    linarith
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  clear_value K Cd n P0 M0 H1 rt r h
  rw [show (1 : ℝ) - 1 / 2 - ε = 1 / 2 - ε by ring]
  exact graph_final hε hc hK' hn3' h2n hH1' hrt hh_low hHH1

end LeanProofs.E142.PeriodicLifts
