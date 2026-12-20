import LeanProofs.Common.LiftsPoly
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# The digit lift (core of periodic-lifts, Lemma 2)

Base-`q` encoding of integers `x < q^d`: prefixes `x_j = (x mod q^{j+1}) / q^{j+1}`, residues
`R_j = M x mod q^j`, digits `V_j = (R_{j+1} - R_j)/q^j` and the energy `G = ∑_{j<d} V_j²`
(periodic-lifts, proof of Lemma 2, lines 192-217).

Main result `lift_core`: if every element of `A ⊆ [0, q^d)` has its prefix column in a class `C` satisfying the
lifting criterion `Lifts k D M C`, `k > 2D` and `gcd(M, q) = 1`, then
`|A| · r_{k,2D}(d q²) ≤ 2 d q² · r_{k,D}(q^d)`. This is the paper's argument: the energy has degree `≤ 2D` along
a degree-`≤ D` sequence and is nonconstant if the sequence is; fix a most frequent value of `G(x) - b`.
It does not depend on how the class was produced, so it serves the block versions as well.
-/

namespace LeanProofs

open Finset Polynomial

/-! ### Two auxiliary facts -/

/-- The most frequent difference class (also in five-terms): for `E : A → [0, M)` and `Y ⊆ [0, M)` some `c` has
`|A| |Y| ≤ 2M |{n ∈ A : E n - c ∈ Y}|`. -/
theorem energy_class (A Y : Finset ℕ) (E : ℕ → ℕ) (M : ℕ) (hE : ∀ n ∈ A, E n < M)
    (hY : ∀ m ∈ Y, m < M) (hA : A.Nonempty) (hYne : Y.Nonempty) :
    ∃ c : ℤ, ((A.card * Y.card : ℕ) : ℝ) ≤
      2 * M * ((A.filter (fun n => ∃ m ∈ Y, (E n : ℤ) - c = m)).card : ℝ) := by
  set s := A ×ˢ Y
  set f : ℕ × ℕ → ℤ := fun p => (E p.1 : ℤ) - p.2
  have hM : 0 < M := by obtain ⟨n, hn⟩ := hA; exact lt_of_le_of_lt (Nat.zero_le _) (hE n hn)
  have maps : ∀ p ∈ s, f p ∈ Finset.Ioo (-(M : ℤ)) M := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have a := hE _ h1; have b := hY _ h2
    simp only [Finset.mem_Ioo, f]; constructor <;> omega
  have tne : (Finset.Ioo (-(M : ℤ)) M).Nonempty := ⟨0, by simp [hM]⟩
  have tcard : ((Finset.Ioo (-(M : ℤ)) M).card : ℝ) ≤ 2 * M := by
    rw [Int.card_Ioo]
    have : ((M : ℤ) - -(M : ℤ) - 1).toNat ≤ 2 * M := by omega
    exact_mod_cast this
  have hb : (Finset.Ioo (-(M : ℤ)) M).card • ((s.card : ℝ) / (2 * M)) ≤ (s.card : ℝ) := by
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left tcard (Nat.cast_nonneg (α := ℝ) s.card)
    linarith
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps tne hb
  refine ⟨c, ?_⟩
  have hinj : ((s.filter (fun p => f p = c)).card) ≤
      (A.filter (fun n => ∃ m ∈ Y, (E n : ℤ) - c = m)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · obtain ⟨hps, hpc⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hps
      refine Finset.mem_filter.2 ⟨h1, p.2, h2, ?_⟩
      simp only [f] at hpc; omega
    · obtain ⟨-, hpc⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, hpc'⟩ := Finset.mem_filter.1 hp'
      simp only [f] at hpc hpc'
      have : p.2 = p'.2 := by rw [h] at hpc; omega
      exact Prod.ext h this
  have hc' : ((A.card * Y.card : ℕ) : ℝ) / (2 * M) ≤ ((s.filter (fun p => f p = c)).card : ℝ) := by
    have hs : s.card = A.card * Y.card := Finset.card_product _ _
    rw [← hs]; exact hc
  rw [div_le_iff₀ (by positivity)] at hc'
  have : ((s.filter (fun p => f p = c)).card : ℝ) ≤
      (A.filter (fun n => ∃ m ∈ Y, (E n : ℤ) - c = m)).card := by exact_mod_cast hinj
  nlinarith

/-- A real polynomial of degree `< k` taking the value `c` at `0, …, k-1` is the constant `c`. -/
theorem poly_eq_C_of_eval_range {P : ℝ[X]} {k : ℕ} {c : ℝ} (hP : P.natDegree < k)
    (h : ∀ i < k, P.eval (i : ℝ) = c) : P = Polynomial.C c := by
  have hs : ((range k).image (fun i : ℕ => (i : ℝ))).card = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq ((range k).image (fun i : ℕ => (i : ℝ)))
  · rw [hs]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hP)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (Nat.zero_le _).trans_lt hP)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [h i (Finset.mem_range.1 hi), Polynomial.eval_C]

/-- If a finite sum of squares of real polynomials is constant, each polynomial is constant. -/
theorem natDegree_eq_zero_of_sum_sq {d : ℕ} (P : Fin d → ℝ[X]) {c : ℝ}
    (h : ∑ j, P j ^ 2 = Polynomial.C c) (j : Fin d) : (P j).degree ≤ 0 := by
  rw [← Polynomial.isBoundedUnder_abs_atTop_iff]
  refine ⟨Real.sqrt c, Filter.eventually_map.2 (Filter.Eventually.of_forall fun x => ?_)⟩
  have hx := congrArg (Polynomial.eval x) h
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_pow, Polynomial.eval_C] at hx
  have hle : (P j).eval x ^ 2 ≤ c := by
    rw [← hx]
    exact Finset.single_le_sum (f := fun j => (P j).eval x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  show |(P j).eval x| ≤ Real.sqrt c
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-! ### Digits -/

/-- The prefix `x_j = (x mod q^{j+1}) / q^{j+1}`. -/
noncomputable def prefixDigit (q j x : ℕ) : ℝ := ((x % q ^ (j + 1) : ℕ) : ℝ) / ((q ^ (j + 1) : ℕ) : ℝ)

/-- The prefix column `(x_j)_{j<d}`. -/
noncomputable def prefixCol (q d x : ℕ) : Fin d → ℝ := fun j => prefixDigit q j x

/-- `R_j = M x mod q^j`. -/
def resid (M q j x : ℕ) : ℕ := M * x % q ^ j

/-- `V_j = ⌊M x / q^j⌋ mod q`, the `j`-th base-`q` digit of `M x`; `q^j V_j = R_{j+1} - R_j`. -/
def digitV (M q j x : ℕ) : ℕ := M * x / q ^ j % q

/-- The energy `G(x) = ∑_{j<d} V_j(x)²`. -/
def energy (M q d x : ℕ) : ℕ := ∑ j ∈ range d, digitV M q j x ^ 2

theorem resid_succ (M q j x : ℕ) : resid M q (j + 1) x = resid M q j x + q ^ j * digitV M q j x := by
  unfold resid digitV; exact Nat.mod_pow_succ

theorem fract_mul_prefixDigit (M q j x : ℕ) :
    Int.fract ((M : ℝ) * prefixDigit q j x) = (resid M q (j + 1) x : ℝ) / ((q ^ (j + 1) : ℕ) : ℝ) := by
  unfold prefixDigit resid
  rw [← mul_div_assoc, show (M : ℝ) * ((x % q ^ (j + 1) : ℕ) : ℝ) = ((M * (x % q ^ (j + 1)) : ℕ) : ℝ) by
    push_cast; ring, Int.fract_div_natCast_eq_div_natCast_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem prefixDigit_eq (q j x : ℕ) (hq : 0 < q) :
    prefixDigit q j x = (x : ℝ) / ((q ^ (j + 1) : ℕ) : ℝ) - ((x / q ^ (j + 1) : ℕ) : ℝ) := by
  unfold prefixDigit
  have hQ : ((q ^ (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have h := Nat.mod_add_div x (q ^ (j + 1))
  have h' : ((x % q ^ (j + 1) : ℕ) : ℝ) =
      (x : ℝ) - ((q ^ (j + 1) : ℕ) : ℝ) * ((x / q ^ (j + 1) : ℕ) : ℝ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  rw [h']
  field_simp

theorem sum_digitV (M q x : ℕ) :
    ∀ d : ℕ, ∑ j ∈ range d, q ^ j * digitV M q j x = resid M q d x
  | 0 => by simp [resid, Nat.mod_one]
  | d + 1 => by rw [Finset.sum_range_succ, sum_digitV M q x d, resid_succ]

theorem digitV_lt (M q j x : ℕ) (hq : 0 < q) : digitV M q j x < q := Nat.mod_lt _ hq

theorem digitV_injective {M q d x x' : ℕ} (hcop : Nat.Coprime M q) (hx : x < q ^ d) (hx' : x' < q ^ d)
    (h : ∀ j < d, digitV M q j x = digitV M q j x') : x = x' := by
  have hR : resid M q d x = resid M q d x' := by
    rw [← sum_digitV, ← sum_digitV]
    exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.1 hj)])
  unfold resid at hR
  have hc : Nat.Coprime (q ^ d) M := Nat.Coprime.pow_left _ hcop.symm
  have := Nat.ModEq.cancel_left_of_coprime (c := M) hc hR
  exact Nat.ModEq.eq_of_lt_of_lt this hx hx'

theorem energy_lt (M q d x : ℕ) (hq : 0 < q) (hd : 1 ≤ d) : energy M q d x < d * q ^ 2 := by
  unfold energy
  calc ∑ j ∈ range d, digitV M q j x ^ 2 < ∑ _j ∈ range d, q ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty (by simp; omega)
        intro j _
        exact Nat.pow_lt_pow_left (digitV_lt M q j x hq) (by norm_num)
    _ = d * q ^ 2 := by simp

/-! ### Degrees along a sequence -/

theorem fwdDiff_iter_sub_apply {G : Type*} [AddCommGroup G] (x y : ℕ → G) (n i : ℕ) :
    (fwdDiff 1)^[n] (x - y) i = (fwdDiff 1)^[n] x i - (fwdDiff 1)^[n] y i := by
  rw [fwdDiff_iter_apply_eq_sum, fwdDiff_iter_apply_eq_sum, fwdDiff_iter_apply_eq_sum,
    ← Finset.sum_sub_distrib]
  simp [smul_sub]

/-- Along an integer sequence of degree `≤ D`, each row of prefixes has circle degree `≤ D`. -/
theorem circleDegLE_prefix {k D q : ℕ} (hq : 0 < q) (j : ℕ) {a : ℕ → ℕ}
    (ha : DegLE k D (fun i => (a i : ℤ))) : CircleDegLE k D (fun i => prefixDigit q j (a i)) := by
  intro i hi
  set Q : ℝ := ((q ^ (j + 1) : ℕ) : ℝ)
  have h1 : (fun i => prefixDigit q j (a i)) =
      (fun i => Q⁻¹ * (((a i : ℕ) : ℤ) : ℝ)) - (fun i => (((a i / q ^ (j + 1) : ℕ) : ℤ) : ℝ)) := by
    funext i
    simp only [Pi.sub_apply, prefixDigit_eq _ _ _ hq, Int.cast_natCast, Q]
    ring
  rw [h1, fwdDiff_iter_sub_apply]
  have h2 := fwdDiff_iter_map (AddMonoidHom.mulLeft Q⁻¹) (fun i => (((a i : ℕ) : ℤ) : ℝ)) (D + 1) i
  simp only [AddMonoidHom.coe_mulLeft] at h2
  rw [h2, fwdDiff_iter_intCast, ha i hi, fwdDiff_iter_intCast]
  exact ⟨-((fwdDiff 1)^[D + 1] (fun i => ((a i / q ^ (j + 1) : ℕ) : ℤ)) i), by push_cast; ring⟩

/-- **The lift.** Let `k > 2D`, `gcd(M, q) = 1`, `d ≥ 1`. If every `x ∈ A ⊆ [0, q^d)` has its prefix column in a
class `C` with the lifting criterion `Lifts k D M C`, then `|A| · r_{k,2D}(d q²) ≤ 2 d q² · r_{k,D}(q^d)`. -/
theorem lift_core {k D M q d : ℕ} (hk : 2 * D < k) (hq : 0 < q) (hd : 1 ≤ d) (hcop : Nat.Coprime M q)
    (A : Finset ℕ) (hA : A ⊆ range (q ^ d)) {C : Set (Fin d → ℝ)} (hC : Lifts k D M C)
    (hAC : ∀ x ∈ A, prefixCol q d x ∈ C) :
    A.card * rkD k (2 * D) (d * q ^ 2) ≤ 2 * (d * q ^ 2) * rkD k D (q ^ d) := by
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := exists_card_eq_rkD k (2 * D) (d * q ^ 2)
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · simp [hAe]
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · rw [← hBcard, hBe]; simp
  obtain ⟨c, hc⟩ := energy_class A B (energy M q d) (d * q ^ 2)
    (fun n _ => energy_lt M q d n hq hd) (fun m hm => Finset.mem_range.1 (hBsub hm)) hAne hBne
  set A' := A.filter (fun n => ∃ m ∈ B, (energy M q d n : ℤ) - c = m) with hA'
  -- `A'` is free of nonconstant degree-`≤ D` sequences
  have hfree : DegFree k D (A' : Set ℕ) := by
    intro a ha hdeg
    have haA : ∀ i < k, a i ∈ A := fun i hi => (Finset.mem_filter.1 (ha i hi)).1
    -- lifted rows: residues have degree `≤ D`
    have hres : ∀ j : Fin d, DegLE k D (fun i => (resid M q (j + 1) (a i) : ℝ)) := by
      intro j
      have hl := hC (fun i => prefixCol q d (a i)) (fun i hi => hAC _ (haA i hi))
        (fun j' => circleDegLE_prefix hq j' hdeg) j
      have : (fun i => (resid M q (j + 1) (a i) : ℝ)) =
          fun i => ((q ^ ((j : ℕ) + 1) : ℕ) : ℝ) * Int.fract ((M : ℝ) * prefixCol q d (a i) j) := by
        funext i
        simp only [prefixCol, fract_mul_prefixDigit]
        field_simp
      rw [this]; exact hl.const_mul _
    have hres' : ∀ j ≤ d, DegLE k D (fun i => (resid M q j (a i) : ℝ)) := by
      intro j hj
      rcases j with _ | j
      · simp only [resid, pow_zero, Nat.mod_one, Nat.cast_zero]; exact degLE_const k D 0
      · exact hres ⟨j, by omega⟩
    have hdig : ∀ j : Fin d, DegLE k D (fun i => (digitV M q j (a i) : ℝ)) := by
      intro j
      have h := ((hres' (j + 1) j.2).sub (hres' j j.2.le)).const_mul (((q ^ (j : ℕ) : ℕ) : ℝ)⁻¹)
      convert h using 1
      funext i
      simp only [Pi.sub_apply, resid_succ]
      have : ((q ^ (j : ℕ) : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    choose P hPdeg hPeq using fun j : Fin d => degLE_iff_exists_poly.1 (hdig j)
    set Q : ℝ[X] := ∑ j, P j ^ 2 with hQ
    have hQdeg : Q.natDegree ≤ 2 * D := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_pow_le).trans (by have := hPdeg j; omega)
    have hEQ : ∀ i < k, (energy M q d (a i) : ℝ) = Q.eval (i : ℝ) := by
      intro i hi
      simp only [energy, hQ, Polynomial.eval_finset_sum, Polynomial.eval_pow]
      push_cast
      rw [Finset.sum_range (fun j => (digitV M q j (a i) : ℝ) ^ 2)]
      exact Finset.sum_congr rfl fun j _ => by rw [hPeq j i hi]
    -- the energy has degree `≤ 2D`, so the shifted energy (in `B`) is constant
    have hEdeg : DegLE k (2 * D) (fun i => ((energy M q d (a i) : ℤ) : ℝ)) := by
      simp only [Int.cast_natCast]; exact degLE_of_poly hQdeg hEQ
    rw [degLE_intCast_iff] at hEdeg
    set b : ℕ → ℕ := fun i => ((energy M q d (a i) : ℤ) - c).toNat
    have hbval : ∀ i < k, (b i : ℤ) = (energy M q d (a i) : ℤ) - c ∧ b i ∈ B := by
      intro i hi
      obtain ⟨m, hm, hme⟩ := (Finset.mem_filter.1 (ha i hi)).2
      refine ⟨by simp only [b]; omega, ?_⟩
      have : b i = m := by simp only [b]; omega
      rw [this]; exact hm
    have hbdeg : DegLE k (2 * D) (fun i => (b i : ℤ)) := by
      intro i hi
      rw [fwdDiff_iter_congr (y := (fun i => (energy M q d (a i) : ℤ)) - fun _ => c)
        (fun j hj => by rw [(hbval _ (by omega)).1]; rfl)]
      exact (hEdeg.sub (degLE_const k (2 * D) c)) i hi
    have hbconst := hBfree b (fun i hi => (hbval i hi).2) hbdeg
    have hEconst : ∀ i < k, Q.eval (i : ℝ) = Q.eval 0 := by
      intro i hi
      rw [← hEQ i hi, ← Nat.cast_zero, ← hEQ 0 (by omega)]
      have h1 := (hbval i hi).1; have h2 := (hbval 0 (by omega)).1
      have h3 := hbconst i hi
      have : (energy M q d (a i) : ℤ) = energy M q d (a 0) := by rw [h3] at h1; omega
      exact_mod_cast this
    have hQC := poly_eq_C_of_eval_range (by omega) hEconst
    have hPconst : ∀ j : Fin d, ∀ i < k, digitV M q j (a i) = digitV M q j (a 0) := by
      intro j i hi
      have h0 := natDegree_eq_zero_of_sum_sq P hQC j
      have e1 := hPeq j i hi; have e2 := hPeq j 0 (by omega)
      rw [Polynomial.eq_C_of_degree_le_zero h0] at e1 e2
      simp only [Polynomial.eval_C] at e1 e2
      exact_mod_cast e1.trans e2.symm
    intro i hi
    exact digitV_injective hcop (Finset.mem_range.1 (hA (haA i hi))) (Finset.mem_range.1 (hA (haA 0 (by omega))))
      (fun j hj => hPconst ⟨j, hj⟩ i hi)
  have hA'sub : A' ⊆ range (q ^ d) := (Finset.filter_subset _ _).trans hA
  have hcard := card_le_rkD hA'sub hfree
  have : ((A.card * B.card : ℕ) : ℝ) ≤ 2 * (d * q ^ 2 : ℕ) * (rkD k D (q ^ d) : ℝ) := by
    refine hc.trans ?_
    push_cast
    have : (A'.card : ℝ) ≤ rkD k D (q ^ d) := by exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ 2 * (d * q ^ 2) := by positivity
    nlinarith
  rw [← hBcard]
  exact_mod_cast this

end LeanProofs
