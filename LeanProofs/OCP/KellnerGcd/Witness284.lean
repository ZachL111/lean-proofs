import LeanProofs.OCP.KellnerGcd.Statements
import LeanProofs.OCP.KellnerGcd.Family

/-! The non-vacuity witness `Exceptional 284 37 1` for Proposition 4 of kellner-gcd.

`scaled_A` is the ported `KellnerScale.scaled` (open-conjectures-public ba5d7c6, kellner-gcd/lean/Scale.lean)
with one more conclusion: the quadratic coefficient `b` is `d · 37² · A_k`, `A_k = k(k-1)/6 · B_{k-2}`
(the proof is the ported one, plus that clause). With the ported seed computation at `k = 284`
(`KellnerPeriodic.residues 0`, `scale_seed`, `Seed37.extract`, `Seed37.seed`) this gives
`B_284 = 37² (26d + 37A')/d`, `A_284 = (30d + 37B')/d` with `37 ∤ d`, hence `v_37(B_284) = 2`,
`v_37(A_284) = 0` and `-B_284/(37² A_284) ≡ -26/30 ≡ 9 = 3² (mod 37)`. -/

namespace LeanProofs.OCP.KellnerGcd

open Polynomial Finset
open KellnerScale

private theorem choose_eq (t : ℕ) : (((t + 4 + 1).choose (t + 2) : ℕ) : ℚ) * 6 =
    ((t : ℚ) + 5) * ((t : ℚ) + 4) * ((t : ℚ) + 3) := by
  rw [Nat.cast_choose ℚ (by omega), show t + 4 + 1 - (t + 2) = 3 by omega,
    show t + 4 + 1 = (t + 2) + 3 by omega]
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring


theorem scaled_A (t : ℕ) (hp : 0 < t) (ht : Even t) (h36 : ¬36 ∣ t+4) (h36' : ¬36 ∣ t+2)
    (hu : Nat.Coprime 37 (t+4+1)) :
    ∃ (d : ℕ) (a b : ℤ) (G : ℤ[X]), Nat.Coprime 37 d ∧
      (a : ℚ) = d * bernoulli (t+4) ∧ G.eval 0 = 0 ∧
      (∀ x : ℕ, (d : ℤ) * S (t+4) (37*x) =
        (37*x : ℤ) * (a + b*(x : ℤ)^2 + 37^3 * G.eval (x : ℤ))) ∧
      (b : ℚ) = d * 37^2 * A (t+4) := by
  let k := t+4
  let D := L k
  let d := (k+1)*D
  obtain ⟨a₀,ha⟩ := integer (k:=k) (i:=k) (c:=1) le_rfl (fun h => (h36 h).elim)
  obtain ⟨b₀,hb⟩ := integer (k:=k) (i:=t+2) (c:=1) (by unfold k; omega)
    (fun h => (h36' h).elim)
  have hlow : ∀ i : ℕ, ∃ z : ℤ, i ≤ t → (z : ℚ) = (D:ℚ) * 37 * bernoulli i := by
    intro i
    by_cases hi : i ≤ t
    · obtain ⟨z,hz⟩ := integer (k:=k) (i:=i) (c:=37) (by unfold k; omega) (fun _ => dvd_refl _)
      exact ⟨z, fun _ => by simpa only [D,Nat.cast_ofNat] using hz⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose z hz using hlow
  let a : ℤ := a₀*(k+1 : ℕ)
  let b : ℤ := b₀*((k+1).choose (t+2))*37^2
  let G : ℤ[X] := ∑ i ∈ range (t+1),
    C (z i * ((k+1).choose i : ℤ) * 37^(t-i)) * X^(k-i)
  have e₁ : bernoulli (t+1) = 0 := bernoulli_eq_zero_of_odd (by
    obtain ⟨j,hj⟩ := ht; exact ⟨j, by omega⟩) (by omega)
  have e₃ : bernoulli (t+3) = 0 := bernoulli_eq_zero_of_odd (by
    obtain ⟨j,hj⟩ := ht; exact ⟨j+1, by omega⟩) (by omega)
  refine ⟨d,a,b,G,hu.mul_right (unit k), ?_, ?_, ?_, ?_⟩
  · unfold a d
    push_cast
    rw [ha]
    change _ = ((k:ℚ)+1)*L k*bernoulli k
    ring
  · unfold G
    rw [eval_finsetSum]
    apply sum_eq_zero
    intro i hi
    have hne : k-i ≠ 0 := by have := mem_range.mp hi; unfold k; omega
    simp [zero_pow hne]
  · intro x
    have H : (∑ i ∈ range (t+1),
        ((L k : ℚ) * bernoulli i * (k+1).choose i * 37^(k-i)) * (x:ℚ)^(k-i)) =
        37^3 * ((G.eval (x:ℤ) : ℤ) : ℚ) := by
      unfold G
      rw [eval_finsetSum, Int.cast_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      have ii : i ≤ t := by have := mem_range.mp hi; omega
      rw [eval_mul, eval_C, eval_pow, eval_X]
      push_cast
      rw [hz i ii, show k-i=t-i+4 by unfold k; omega, pow_add]
      unfold D
      ring
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat]
    change (d:ℚ) * (S k (37*x) : ℚ) = _
    rw [show d = (k+1)*L k from rfl, faul k x]
    rw [show range (k+1) = range (t+1+1+1+1+1) from rfl,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, H]
    rw [e₁,e₃,show t+1+1+1+1 = k from rfl,Nat.choose_succ_self_right,
      Nat.sub_self,show k-(t+1+1) = 2 by unfold k; omega]
    unfold a b
    push_cast
    rw [ha,hb]
    ring
  · have hc := choose_eq t
    simp only [A, show t + 4 - 2 = t + 2 by omega]
    unfold b
    push_cast
    rw [hb]
    simp only [d, D, k]
    push_cast
    linear_combination (L (t+4) : ℚ) * bernoulli (t+2) * 37^2 / 6 * hc


private theorem p37 : Nat.Prime 37 := by decide +kernel
private theorem z3 : (3 : ZMod 37) ≠ 0 := by decide
private theorem z37 : (37 : ZMod 37) = 0 := by decide
private theorem z9 : (-26 : ZMod 37) * (30 : ZMod 37)⁻¹ = 3 ^ 2 := by
  rw [ZMod.inv_eq_of_mul_eq_one 37 30 21 (by decide)]; decide

/-- `ratMod p (N / D) = N · D⁻¹` for integers `N`, `D` with `p ∤ D`. -/
theorem ratMod_div {p : ℕ} [hp : Fact p.Prime] (N D : ℤ) (hD : ¬ (p : ℤ) ∣ D) :
    ratMod p ((N : ℚ) / D) = (N : ZMod p) * (D : ZMod p)⁻¹ := by
  set x : ℚ := (N : ℚ) / D with hx
  have hD0 : D ≠ 0 := by rintro rfl; exact hD (dvd_zero _)
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have key : N * (x.den : ℤ) = x.num * D := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num x, hx]
    field_simp
  have hDz : (D : ZMod p) ≠ 0 := by
    intro h; exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  have hden : ((x.den : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have h1 : p ∣ x.den := (ZMod.natCast_eq_zero_iff _ p).mp h
    have h2 : (p : ℤ) ∣ x.num * D := by
      rw [← key]; exact (Int.natCast_dvd_natCast.mpr h1).mul_left N
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rcases hpr.dvd_or_dvd h2 with h3 | h3
    · have h4 : p ∣ x.num.natAbs := Int.natCast_dvd.mp h3
      have h5 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h4 h1
      rw [x.reduced] at h5
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp h5)
    · exact hD h3
  have key' : (N : ZMod p) * ((x.den : ℕ) : ZMod p) = (x.num : ZMod p) * (D : ZMod p) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) key
    push_cast at this; exact this
  unfold ratMod
  field_simp
  linear_combination key'.symm

/-- Non-vacuity of Proposition 4: `k = 284`, `p = 37`, `e = 1` is an exceptional case. -/
theorem exceptional_284 : Exceptional 284 37 1 := by
  have : Fact (Nat.Prime 37) := ⟨p37⟩
  obtain ⟨d, a, b, G, hd, ha, hG, hs, hb⟩ := scaled_A 280 (by norm_num) ⟨140, rfl⟩ (by decide) (by decide)
    (by norm_num)
  rw [show (280 : ℕ) + 4 = 284 from rfl] at ha hb hs
  let f : ℤ → ℤ := fun z => a + b * z ^ 2 + 37 ^ 3 * G.eval z
  obtain ⟨hU, hV⟩ := KellnerPeriodic.residues 0
  simp only [mul_zero, add_zero] at hU hV
  obtain ⟨h₁, h₃⟩ := scale_seed 284 d f hU hV hs
  obtain ⟨A', B', hA', hB'⟩ := Seed37.extract f (fun z => G.eval z) a b d (fun _ => rfl) h₁ h₃
  have hd₀ : ¬ (37 : ℤ) ∣ d := by
    exact_mod_cast (Nat.Prime.coprime_iff_not_dvd p37).mp hd
  have hdpos : d ≠ 0 := fun h => hd₀ (by rw [h]; simp)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos
  set w : ℤ := 26 * d + 37 * A' with hw
  set v : ℤ := 30 * d + 37 * B' with hv
  have h37 : Prime (37 : ℤ) := Nat.prime_iff_prime_int.mp p37
  have hw37 : ¬ (37 : ℤ) ∣ w := by
    intro h
    have : (37 : ℤ) ∣ 26 * d := by
      have := dvd_sub h (dvd_mul_right 37 A'); simpa [hw] using this
    rcases h37.dvd_or_dvd this with h | h
    · norm_num at h
    · exact hd₀ h
  have hv37 : ¬ (37 : ℤ) ∣ v := by
    intro h
    have : (37 : ℤ) ∣ 30 * d := by
      have := dvd_sub h (dvd_mul_right 37 B'); simpa [hv] using this
    rcases h37.dvd_or_dvd this with h | h
    · norm_num at h
    · exact hd₀ h
  have hw0 : (w : ℚ) ≠ 0 := by
    have : w ≠ 0 := by rintro h; exact hw37 (by rw [h]; exact dvd_zero _)
    exact_mod_cast this
  have hv0 : (v : ℚ) ≠ 0 := by
    have : v ≠ 0 := by rintro h; exact hv37 (by rw [h]; exact dvd_zero _)
    exact_mod_cast this
  have hBk : bernoulli 284 = 37 ^ 2 * w / d := by
    have : (a : ℚ) = 37 ^ 2 * w := by rw [hA']; push_cast; ring
    rw [eq_div_iff hdq, mul_comm, ← ha, this]
  have hAk : A 284 = v / d := by
    have hb' : (b : ℚ) = 37 ^ 2 * v := by rw [hB']; push_cast; ring
    rw [hb'] at hb
    rw [eq_div_iff hdq]
    have : (37 : ℚ) ^ 2 ≠ 0 := by norm_num
    apply mul_left_cancel₀ this
    linear_combination -hb
  have vw : padicValRat 37 (w : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hw37)]; norm_num
  have vv : padicValRat 37 (v : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hv37)]; norm_num
  have vd : padicValRat 37 (d : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by exact_mod_cast hd₀)]; rfl
  refine ⟨by norm_num, ⟨142, rfl⟩, p37, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩
  · have hself : padicValRat 37 (37 : ℚ) = 1 := by
      have := padicValRat.self (p := 37) (by norm_num); simpa using this
    rw [hBk, padicValRat.div (by positivity) hdq, padicValRat.mul (by norm_num) hw0, padicValRat.pow,
      hself, vw, vd]
    norm_num
  · rw [hAk]; exact div_ne_zero hv0 hdq
  · rw [hAk, padicValRat.div hv0 hdq, vv, vd]; rfl
  · refine ⟨3, z3, ?_⟩
    have hx : -bernoulli 284 / (((37 : ℕ) : ℚ) ^ (2 * 1) * A 284) = ((-w : ℤ) : ℚ) / (v : ℤ) := by
      rw [hBk, hAk]; push_cast; field_simp
    rw [hx, ratMod_div (-w) v hv37]
    have hwz : ((-w : ℤ) : ZMod 37) = -26 * (d : ZMod 37) := by
      rw [hw]; push_cast
      rw [z37]; ring
    have hvz : ((v : ℤ) : ZMod 37) = 30 * (d : ZMod 37) := by
      rw [hv]; push_cast
      rw [z37]; ring
    have hdz : (d : ZMod 37) ≠ 0 := by
      intro h; exact hd₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) 37).mp (by exact_mod_cast h))
    rw [hwz, hvz, mul_inv, show (-26 : ZMod 37) * (d : ZMod 37) * ((30 : ZMod 37)⁻¹ * (d : ZMod 37)⁻¹) =
      (-26 * (30 : ZMod 37)⁻¹) * ((d : ZMod 37) * (d : ZMod 37)⁻¹) by ring, mul_inv_cancel₀ hdz, mul_one]
    exact z9

end LeanProofs.OCP.KellnerGcd


