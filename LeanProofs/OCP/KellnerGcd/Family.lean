import LeanProofs.OCP.KellnerGcd.ScaleSeed
import LeanProofs.OCP.KellnerGcd.Transport
import LeanProofs.OCP.KellnerGcd.Growth
import LeanProofs.OCP.KellnerGcd.Scale
import LeanProofs.OCP.KellnerGcd.Seed
import LeanProofs.OCP.KellnerGcd.Num
import LeanProofs.OCP.KellnerGcd.Split
import LeanProofs.OCP.KellnerGcd.Periodic
import LeanProofs.OCP.KellnerGcd.CRT
import LeanProofs.OCP.KellnerGcd.Lift
import LeanProofs.OCP.KellnerGcd.Assemble


namespace LeanProofs.OCP.KellnerGcd


open Polynomial Finset
namespace KellnerFamily
open KellnerScale

/-- The integer polynomial at multiples of 37, for this progression. -/
lemma data (n : ℕ) :
    let k := 284 + 36 * 37^3 * n
    ∃ (d : ℕ) (a b : ℤ) (G : ℤ[X]), Nat.Coprime 37 d ∧
      (a : ℚ) = d * bernoulli k ∧ G.eval 0 = 0 ∧
      ∀ x : ℕ, (d : ℤ) * S k (37*x) =
        (37*x : ℤ) * (a + b*(x : ℤ)^2 + 37^3 * G.eval (x : ℤ)) := by
  let t := 280 + 36 * 37^3 * n
  have he : 284 + 36 * 37^3 * n = t+4 := by unfold t; omega
  dsimp only
  rw [he]
  apply scaled
  · unfold t; omega
  · exact ⟨140 + 18 * 37^3 * n, by unfold t; omega⟩
  · unfold t; omega
  · unfold t; omega
  · apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 37)).mpr
    unfold t
    omega

/-- Every exponent in this progression has a large normalized gcd. -/
theorem divisible (n : ℕ) :
    let k := 284 + 36 * 37^3 * n
    ∃ m : ℕ, 0 < m ∧ m*(bernoulli k).num.natAbs*37^(k-3) ∣
      Nat.gcd (S k m) (S k (m+1)) := by
  let k := 284 + 36 * 37^3 * n
  have hk : 4 ≤ k := by unfold k; omega
  obtain ⟨d,a,b,G,hd,ha,hG,hs⟩ := data n
  let f : ℤ → ℤ := fun z => a + b*z^2 + 37^3 * G.eval z
  have hd₀ : ¬ (37:ℤ) ∣ d := by
    exact_mod_cast (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 37)).mp hd
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => hd₀ (by rw [h]; simp)
  obtain ⟨hU,hV⟩ := KellnerPeriodic.residues n
  obtain ⟨h₁,h₃⟩ := scale_seed k d f hU hV hs
  obtain ⟨A,B,hA,hB⟩ := Seed37.extract f (fun z => G.eval z) a b d (fun _ => rfl) h₁ h₃
  obtain ⟨_,_,h₂,h₃'⟩ := Seed37.seed f (fun z => G.eval z) a b d hd₀ (fun _ => rfl) h₁ h₃
  obtain ⟨R,hR,hr,hnum,hDR,_,habs⟩ := numerator_split (bernoulli k) d a hd ha h₂ h₃'
  obtain ⟨g,h,hg,_,he,hhR,hhg,hgD⟩ := split_coprime d R hdpos
  have hp : Nat.Coprime 37 g := Nat.Coprime.of_dvd_right (by rw [he]; exact dvd_mul_right _ _) hd
  obtain ⟨u,hu,hdu,t,hF,hlift⟩ := KellnerTransport.witness d R g (k-2) hd hr hp a b A B hA hB G hG
  rw [show k-2+1 = k-1 by omega] at hlift
  let m := 37*(R*g*u)
  refine ⟨m, by unfold m; positivity, ?_⟩
  change m*(bernoulli k).num.natAbs*37^(k-3) ∣ Nat.gcd (S k m) (S k (m+1))
  have step (j : ℕ) : S k (j+1) = S k j + j^k := sum_range_succ (fun i : ℕ => i^k) j
  rw [hnum, step m]
  refine Kellner.assemble hg he hhR hhg hdu hd hr (hgD _ hDR) hDR rfl hk habs hF hlift ?_
  simpa only [m, k, Nat.cast_mul,Nat.cast_ofNat] using hs (R*g*u)

/-- Positive-integer power sum with the upper endpoint excluded. -/
def powerSum (k m : ℕ) := ∑ i ∈ Ico 1 m, i^k

lemma positive_range (k : ℕ) (hk : k ≠ 0) (m : ℕ) : powerSum k m = S k m := by
  cases m with
  | zero => simp [powerSum,S]
  | succ m => simp [powerSum,S,Finset.sum_range_eq_add_Ico,hk]

noncomputable def normalized (k m : ℕ) : ℝ :=
  (Nat.gcd (powerSum k m) (powerSum k (m+1)) : ℝ) / (m : ℝ)

/-- For each fixed logarithmic exponent and each proposed threshold, a larger
even exponent and a positive argument violate Kellner's proposed bound. -/
theorem counterexamples (r C : ℕ) :
    ∃ k m : ℕ, 10 ≤ k ∧ C < k ∧ Even k ∧ 0 < m ∧
      (bernoulli k).num.natAbs * (Real.log (bernoulli k).num.natAbs)^r < normalized k m := by
  obtain ⟨n,hC,hlog⟩ := KellnerGrowth.bernoulli_progression r (C+1)
  let k := 284 + 36 * 37^3 * n
  have hk : 10 ≤ k := by unfold k; omega
  obtain ⟨m,hm,hdiv⟩ := divisible n
  have hp : 0 < (bernoulli k).num.natAbs := KellnerGrowth.progression_positive n
  refine ⟨k,m,hk,hC,⟨142+18*37^3*n,by unfold k; omega⟩,hm,?_⟩
  have hp' : (0:ℝ) < (bernoulli k).num.natAbs := by exact_mod_cast hp
  have hplus : 0 < S k (m+1) := by
    unfold S
    rw [sum_range_succ]
    exact Nat.add_pos_right _ (pow_pos hm _)
  have hle : m*(bernoulli k).num.natAbs*37^(k-3) ≤ Nat.gcd (S k m) (S k (m+1)) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hplus) hdiv
  unfold normalized
  rw [positive_range k (by omega),positive_range k (by omega)]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hlog hp')
  apply (le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)).mpr
  rw [mul_comm _ (m:ℝ), ← mul_assoc]
  exact_mod_cast hle

/-- The negation of the upper bound in Section 4 of arXiv:1003.1646v2.
Even replacing the strict upper bound by a weak one does not work. -/
theorem no_eventual_bound :
    ¬ ∃ r C : ℕ, 0 < r ∧ ∀ k : ℕ, 10 ≤ k → C ≤ k → Even k →
      ∀ m : ℕ, 0 < m →
        normalized k m ≤ (bernoulli k).num.natAbs * (Real.log (bernoulli k).num.natAbs)^r := by
  rintro ⟨r,C,_,h⟩
  obtain ⟨k,m,hk,hC,he,hm,hbad⟩ := counterexamples r C
  exact hbad.not_ge (h k hk hC.le he m hm)

/-- For all sufficiently large exponents on the progression the bound
still fails with any fixed positive prefactor and an extra exponential
of base strictly between zero and 37. -/
theorem exponential_failure (r : ℕ) (A b : ℝ) (hA : 0 < A) (hb : 0 < b) (hlt : b < 37) :
    ∃ K : ℕ, ∀ n : ℕ, let k := 284 + 36 * 37^3 * n;
                       K ≤ k → ∃ m : ℕ, 0 < m ∧
                         (bernoulli k).num.natAbs *
                           (A * b^k * (Real.log (bernoulli k).num.natAbs)^r) < normalized k m := by
  obtain ⟨K,hK⟩ := KellnerGrowth.bernoulli_eventual r 0 (a := A * 37^3) (b := 37/b)
    (by positivity) ((one_lt_div hb).mpr hlt)
  refine ⟨K, fun n => ?_⟩
  let k := 284 + 36 * 37^3 * n
  change K ≤ k → _
  intro hk
  have h₄ : 4 ≤ k := by unfold k; omega
  have h := hK k hk
  rw [Nat.sub_zero, div_pow, lt_div_iff₀ (by positivity)] at h
  have hlog : A * b^k * (Real.log (bernoulli k).num.natAbs)^r < (37:ℝ)^(k-3) := by
    apply lt_of_mul_lt_mul_right _ (by norm_num : 0 ≤ (37 : ℝ)^3)
    rw [← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ k)]
    convert h using 1
    ring
  obtain ⟨m,hm,hdiv⟩ := divisible n
  refine ⟨m,hm,?_⟩
  have hp : 0 < (bernoulli k).num.natAbs := KellnerGrowth.progression_positive n
  have hp' : (0:ℝ) < (bernoulli k).num.natAbs := by exact_mod_cast hp
  have hplus : 0 < S k (m+1) := by
    unfold S
    rw [sum_range_succ]
    exact Nat.add_pos_right _ (pow_pos hm _)
  have hle : m*(bernoulli k).num.natAbs*37^(k-3) ≤ Nat.gcd (S k m) (S k (m+1)) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hplus) hdiv
  unfold normalized
  rw [positive_range k (by omega),positive_range k (by omega)]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hlog hp')
  apply (le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)).mpr
  rw [mul_comm _ (m:ℝ), ← mul_assoc]
  exact_mod_cast hle

end KellnerFamily


end LeanProofs.OCP.KellnerGcd
