import LeanProofs.OCP.ChenWangBoolean.Statements
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Infinite


namespace LeanProofs.OCP.ChenWangBoolean.Prop3
open Finset LeanProofs.OCP.ChenWangBoolean.Paper

lemma val_factorial_small (p m : ℕ) [hp : Fact p.Prime] (hm : m < p ^ 2) : padicValNat p m.factorial = m / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rw [padicValNat_factorial (b := 2) (Nat.log_lt_of_lt_pow (by omega) hm)]
  simp

lemma val_prod {ι : Type} (p : ℕ) [hp : Fact p.Prime] (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, padicValNat.mul (hf j (mem_insert_self j s))
      (prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)), ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma arith (d0 p : ℕ) (hd2 : 2 ≤ d0) (hpd : d0 ^ 2 < p) :
    p < d0 * (p / d0 + 1) ∧ (d0 - 1) * (p / d0 + 1) < p ∧ p / d0 + 1 < p ∧
      d0 * (p - (p / d0 + 1)) / p ≤ d0 - 2 := by
  have hmod := Nat.div_add_mod p d0
  have hlt := Nat.mod_lt p (show 0 < d0 by omega)
  have h2 : d0 ≤ p / d0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  generalize hq : p / d0 = q at *
  generalize hr : p % d0 = r at *
  obtain ⟨e, rfl⟩ : ∃ e, d0 = e + 2 := ⟨d0 - 2, by omega⟩
  have hp : p = (e + 2) * q + r := by linarith
  subst hp
  refine ⟨by nlinarith, ?_, by nlinarith, ?_⟩
  · simp only [show e + 2 - 1 = e + 1 by omega]; nlinarith
  · simp only [show e + 2 - 2 = e by omega]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by nlinarith)]
    have : q + 1 ≤ (e + 2) * q + r := by nlinarith
    zify [this]
    push_cast
    nlinarith

/-- The core: for a large prime `p` the vector `(p - h, h, …, h)` with `h = ⌊p/d₁⌋ + 1` gives a
nonintegral ratio. -/
lemma not_dvd_at (n : ℕ) (hn : 2 ≤ n) (c : Finset (Fin n) → ℕ) (hc : ∀ S, c S ≤ 1)
    (hdeg : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → deg c i < deg c ⟨0, by omega⟩) (hd2 : 2 ≤ deg c ⟨0, by omega⟩)
    (p : ℕ) (hp : p.Prime) (hpd : (deg c ⟨0, by omega⟩) ^ 2 < p) (hpn : n + 1 < p) :
    ¬ (∏ S ∈ nonempties n, (∑ i ∈ S, (fun i : Fin n => if i = ⟨0, by omega⟩ then p - (p / deg c ⟨0, by omega⟩ + 1)
        else p / deg c ⟨0, by omega⟩ + 1) i).factorial ^ c S) ∣
      ∏ i, (deg c i * (fun i : Fin n => if i = ⟨0, by omega⟩ then p - (p / deg c ⟨0, by omega⟩ + 1)
        else p / deg c ⟨0, by omega⟩ + 1) i).factorial := by
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set d0 := deg c i0 with hd0
  set h := p / d0 + 1 with hh
  set a : Fin n → ℕ := fun i => if i = i0 then p - h else h with ha
  intro hdvd
  have hai : ∀ i, a i = if i = i0 then p - h else h := fun i => rfl
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hdh, hdh', hhp, hnum0⟩ := arith d0 p hd2 hpd
  rw [← hh] at hdh hdh' hhp hnum0
  have hd0p : d0 < p := by nlinarith
  have hp2 : p ≤ p * p := Nat.le_mul_of_pos_left _ hp.pos
  -- valuation of the numerator
  have hnum : padicValNat p (∏ i, (deg c i * a i).factorial) ≤ d0 - 2 := by
    rw [val_prod p _ _ (fun i _ => Nat.factorial_ne_zero _)]
    rw [← sum_erase_add _ _ (mem_univ i0)]
    have h0 : padicValNat p (deg c i0 * a i0).factorial ≤ d0 - 2 := by
      have ha0 : a i0 = p - h := by rw [hai, if_pos rfl]
      rw [ha0, val_factorial_small]
      · exact hnum0
      · calc d0 * (p - h) ≤ d0 * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hd0p hp.pos
    have hrest : ∑ i ∈ univ.erase i0, padicValNat p (deg c i * a i).factorial = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi0 : i ≠ i0 := ne_of_mem_erase hi
      have hai : a i = h := by rw [hai, if_neg hi0]
      have hlt : deg c i * h < p := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hdeg i hi0))) hdh'
      rw [hai, val_factorial_small _ _ (by nlinarith), Nat.div_eq_of_lt hlt]
    omega
  -- valuation of the denominator
  have hden : d0 - 1 ≤ padicValNat p (∏ S ∈ nonempties n, (∑ i ∈ S, a i).factorial ^ c S) := by
    rw [val_prod p _ _ (fun S _ => pow_ne_zero _ (Nat.factorial_ne_zero _))]
    simp only [padicValNat.pow]
    -- the sets containing `i0` other than `{i0}` each contribute at least `c S`
    have hSc : ∀ S ∈ nonempties n, i0 ∈ S → S ≠ {i0} → c S ≤ c S * padicValNat p (∑ i ∈ S, a i).factorial := by
      intro S _ h0 h1
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ S, j ≠ i0 := by
        by_contra hno; push Not at hno
        exact h1 (eq_singleton_iff_unique_mem.mpr ⟨h0, hno⟩)
      have hsum : p ≤ ∑ i ∈ S, a i := by
        have := sum_le_sum_of_subset (f := a) (show ({i0, j} : Finset (Fin n)) ⊆ S from insert_subset h0 (singleton_subset_iff.mpr hj))
        rw [sum_pair (Ne.symm hji), hai i0, hai j, if_pos rfl, if_neg hji] at this
        omega
      have hbig : ∑ i ∈ S, a i < p ^ 2 := by
        calc ∑ i ∈ S, a i ≤ ∑ i, a i := sum_le_sum_of_subset (subset_univ _)
          _ ≤ ∑ _i : Fin n, p := sum_le_sum fun i _ => by
            rw [hai i]; split
            · exact Nat.sub_le _ _
            · exact hhp.le
          _ = n * p := by simp
          _ < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
      rw [val_factorial_small _ _ hbig]
      exact Nat.le_mul_of_pos_right _ ((Nat.one_le_div_iff hp.pos).mpr hsum)
    have hdeg0 : d0 = ∑ S ∈ nonempties n with i0 ∈ S, c S := rfl
    have hsplit : ∑ S ∈ nonempties n with i0 ∈ S, c S ≤ 1 + ∑ S ∈ nonempties n with i0 ∈ S, c S * padicValNat p (∑ i ∈ S, a i).factorial := by
      rw [← sum_erase_add _ _ (show ({i0} : Finset (Fin n)) ∈ (nonempties n).filter (i0 ∈ ·) by simp [nonempties])]
      have : ∑ S ∈ ((nonempties n).filter (i0 ∈ ·)).erase {i0}, c S ≤
          ∑ S ∈ (nonempties n).filter (i0 ∈ ·), c S * padicValNat p (∑ i ∈ S, a i).factorial := by
        calc _ ≤ ∑ S ∈ ((nonempties n).filter (i0 ∈ ·)).erase {i0}, c S * padicValNat p (∑ i ∈ S, a i).factorial :=
              sum_le_sum fun S hS => by
                simp only [mem_erase, mem_filter] at hS
                exact hSc S hS.2.1 hS.2.2 hS.1
          _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
      have := hc {i0}
      omega
    have hsub : ∑ S ∈ nonempties n with i0 ∈ S, c S * padicValNat p (∑ i ∈ S, a i).factorial ≤
        ∑ S ∈ nonempties n, c S * padicValNat p (∑ i ∈ S, a i).factorial :=
      sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hnz : (∏ i, (deg c i * a i).factorial) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
  have hle : padicValNat p (∏ S ∈ nonempties n, (∑ i ∈ S, a i).factorial ^ c S) ≤
      padicValNat p (∏ i, (deg c i * a i).factorial) :=
    (padicValNat_dvd_iff_le (p := p) hnz).mp ((pow_padicValNat_dvd (p := p)).trans hdvd)
  omega

/-- Proposition 3 (obstruct). -/
theorem proposition_3 : Proposition_3 := by
  intro n hn c hc hdeg hd2
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  set d0 := deg c i0
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image fun a : Fin n → ℕ => a i0 + a i1).bddAbove
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (B + d0 ^ 2 + n + 2)
  have hpd : d0 ^ 2 < p := by omega
  have hpn : n + 1 < p := by omega
  obtain ⟨_, _, hhp, _⟩ := Prop3.arith d0 p hd2 hpd
  set h := p / d0 + 1
  set a : Fin n → ℕ := fun i => if i = i0 then p - h else h
  have hmem : a ∈ {a : Fin n → ℕ | (∀ i, 0 < a i) ∧
      ¬ (∏ S ∈ nonempties n, (∑ i ∈ S, a i).factorial ^ c S) ∣ ∏ i, (deg c i * a i).factorial} := by
    refine ⟨fun i => ?_, not_dvd_at n hn c hc hdeg hd2 p hp hpd hpn⟩
    show 0 < (if i = i0 then p - h else h)
    split
    · exact Nat.sub_pos_of_lt hhp
    · exact Nat.succ_pos _
  have hle : a i0 + a i1 ≤ B := hB ⟨a, hmem, rfl⟩
  have e : a i0 + a i1 = p := by
    show (if i0 = i0 then p - h else h) + (if i1 = i0 then p - h else h) = p
    rw [if_pos rfl, if_neg h01]; exact Nat.sub_add_cancel hhp.le
  omega

/-- Non-vacuity of Proposition 3: on two vertices the simple family `{1}, {1,2}` has
`d₁ = 2 > d₂ = 1`. -/
theorem nonvacuity_proposition_3 :
    ∃ c : Finset (Fin 2) → ℕ, (∀ S, c S ≤ 1) ∧ (∀ i : Fin 2, i ≠ ⟨0, by omega⟩ → deg c i < deg c ⟨0, by omega⟩) ∧
      2 ≤ deg c ⟨0, by omega⟩ :=
  ⟨fun S => if S = {0} ∨ S = {0, 1} then 1 else 0, fun S => by dsimp only; split <;> omega, by decide, by decide⟩

end LeanProofs.OCP.ChenWangBoolean.Prop3
