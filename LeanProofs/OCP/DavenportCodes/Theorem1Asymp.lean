import LeanProofs.OCP.DavenportCodes.Theorem1
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds


namespace LeanProofs.OCP.DavenportCodes

open Finset Real

/-- `C_2^q ⊕ C_3^r`. -/
abbrev GB (q r : ℕ) := (Fin q → ZMod 2) × (Fin r → ZMod 3)

theorem card_GB (q r : ℕ) : Fintype.card (GB q r) = 2 ^ q * 3 ^ r := by
  simp [GB, Fintype.card_prod, Fintype.card_fun, ZMod.card]

/-- `d(C_2^q ⊕ C_3^r) ≤ q + 2r`. -/
theorem length_le {q r m : ℕ} {g : Fin m → GB q r} (hg : Dissociated g) : m ≤ q + 2 * r := by
  have h := two_pow_le_card hg
  rw [card_GB] at h
  have h2 : 2 ^ q * 3 ^ r ≤ 2 ^ (q + 2 * r) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) r)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h.trans h2)

theorem sum_choose_le (q m : ℕ) :
    ((∑ j ∈ range (min q m + 1), 2 ^ j * m.choose j : ℕ) : ℝ) ≤
      ∑ j ∈ range (q + 1), (2 * m : ℝ) ^ j / j.factorial := by
  push_cast
  calc ∑ j ∈ range (min q m + 1), (2 : ℝ) ^ j * (m.choose j : ℝ)
      ≤ ∑ j ∈ range (min q m + 1), (2 * m : ℝ) ^ j / j.factorial := by
        refine sum_le_sum fun j _ => ?_
        rw [mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div j m) (by positivity)
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j; simp only [mem_range]; omega
        · intros; positivity

theorem sum_exp_le {q m : ℕ} {x : ℝ} (hx : 1 ≤ x) (hxm : 2 * (m : ℝ) ≤ x * q) :
    ∑ j ∈ range (q + 1), (2 * m : ℝ) ^ j / j.factorial ≤ x ^ q * Real.exp q := by
  calc ∑ j ∈ range (q + 1), (2 * m : ℝ) ^ j / j.factorial
      ≤ ∑ j ∈ range (q + 1), x ^ q * ((q : ℝ) ^ j / j.factorial) := by
        refine sum_le_sum fun j hj => ?_
        have hjq : j ≤ q := by simpa [Nat.lt_succ_iff] using hj
        calc (2 * m : ℝ) ^ j / j.factorial ≤ (x * q) ^ j / j.factorial := by
              gcongr
          _ = x ^ j * ((q : ℝ) ^ j / j.factorial) := by rw [mul_pow, mul_div_assoc]
          _ ≤ x ^ q * ((q : ℝ) ^ j / j.factorial) := by
              gcongr
    _ = x ^ q * ∑ j ∈ range (q + 1), (q : ℝ) ^ j / j.factorial := by rw [mul_sum]
    _ ≤ x ^ q * Real.exp q := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _

/-- The upper bound: `m ≤ r + q log₃(r/q) + 3q` for a dissociated sequence of length `m`. -/
theorem upper_asymp {q r m : ℕ} (hq : 1 ≤ q) (hqr : q ≤ r) {g : Fin m → GB q r}
    (hg : Dissociated g) : (m : ℝ) ≤ r + q * Real.logb 3 (r / q) + 3 * q := by
  have hm := length_le hg
  have hrank := (rank_bound_of_dissoc hg).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le hq hqr)
  set x : ℝ := 6 * r / q
  have hx : 1 ≤ x := by
    rw [le_div_iff₀ hqpos]
    have : (q : ℝ) ≤ r := by exact_mod_cast hqr
    linarith
  have hxm : 2 * (m : ℝ) ≤ x * q := by
    have : (m : ℝ) ≤ q + 2 * r := by exact_mod_cast hm
    have : x * q = 6 * r := by simp only [x]; field_simp
    rw [this]
    have : (q : ℝ) ≤ r := by exact_mod_cast hqr
    linarith
  have h1 : (3 : ℝ) ^ m ≤ 3 ^ r * (x ^ q * Real.exp q) := by
    have := (Nat.cast_le (α := ℝ)).mpr hrank
    push_cast at this
    refine this.trans ?_
    gcongr
    have h := (sum_choose_le q m).trans (sum_exp_le hx hxm)
    push_cast at h
    exact h
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : x ^ q * Real.exp q ≤ (3 : ℝ) ^ (3 * q) * ((r : ℝ) / q) ^ q := by
    have : Real.exp q = Real.exp 1 ^ q := by rw [← Real.exp_nat_mul, mul_one]
    rw [this, ← mul_pow, pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    simp only [x]
    rw [show (6 : ℝ) * r / q * Real.exp 1 = 6 * Real.exp 1 * (r / q) by ring]
    have : 0 ≤ (r : ℝ) / q := by positivity
    nlinarith
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ (r + 3 * q) * ((r : ℝ) / q) ^ q := by
    calc (3 : ℝ) ^ m ≤ 3 ^ r * (x ^ q * Real.exp q) := h1
      _ ≤ 3 ^ r * (3 ^ (3 * q) * ((r : ℝ) / q) ^ q) := by gcongr
      _ = _ := by rw [pow_add, mul_assoc]
  have hl := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have : (m : ℝ) ≤ (r + 3 * q : ℕ) + q * (Real.log ((r : ℝ) / q) / Real.log 3) := by
    rw [← sub_nonneg]
    have e : ((r + 3 * q : ℕ) : ℝ) + q * (Real.log ((r : ℝ) / q) / Real.log 3) - m =
        (((r + 3 * q : ℕ) : ℝ) * Real.log 3 + q * Real.log ((r : ℝ) / q) - m * Real.log 3) /
          Real.log 3 := by field_simp
    rw [e]
    exact div_nonneg (by linarith) hl3.le
  rw [Real.logb]
  push_cast at this
  linarith

/-! The lower bound construction. -/

/-- `T(k) + 1` is not admissible. -/
theorem T_succ_gt (k : ℕ) : 2 * (k + (T k + 1)) + 1 < 3 ^ (T k + 1) := by
  by_contra h
  push Not at h
  have := le_T h
  omega

theorem lt_mul_three_pow {q r : ℕ} (hq : 1 ≤ q) : r < q * 3 ^ (T (r / q) + 1) := by
  have h1 := T_succ_gt (r / q)
  have h2 : r < q * (r / q + 1) := by
    rw [mul_comm]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
  calc r < q * (r / q + 1) := h2
    _ ≤ q * 3 ^ (T (r / q) + 1) := Nat.mul_le_mul_left _ (by omega)

noncomputable def blockEquiv (q k r : ℕ) (h : q * k ≤ r) : Fin r ≃ (Fin q × Fin k) ⊕ Fin (r - q * k) :=
  Fintype.equivOfCardEq (by simp; omega)

/-- The block embedding `(C_2 ⊕ C_3^k)^q ⊕ C_3^{r - qk} → C_2^q ⊕ C_3^r`. -/
noncomputable def embed (q k r : ℕ) (h : q * k ≤ r) :
    (Fin q → ZMod 2 × (Fin k → ZMod 3)) × (Fin (r - q * k) → ZMod 3) →+ GB q r where
  toFun p := (fun j => (p.1 j).1,
    fun i => Sum.elim (fun jl : Fin q × Fin k => (p.1 jl.1).2 jl.2) p.2 (blockEquiv q k r h i))
  map_zero' := by
    refine Prod.ext (funext fun j => rfl) (funext fun i => ?_)
    simp only [Prod.snd_zero, Pi.zero_apply, Prod.fst_zero]
    cases blockEquiv q k r h i <;> simp
  map_add' p p' := by
    refine Prod.ext (funext fun j => rfl) (funext fun i => ?_)
    simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add]
    cases blockEquiv q k r h i <;> simp

theorem embed_injective (q k r : ℕ) (h : q * k ≤ r) : Function.Injective (embed q k r h) := by
  rintro ⟨p1, p2⟩ ⟨p1', p2'⟩ he
  have hA := congrArg Prod.fst he
  have hB := congrArg Prod.snd he
  simp only [embed, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hA hB
  refine Prod.ext (funext fun j => Prod.ext (congrFun hA j) (funext fun l => ?_)) (funext fun u => ?_)
  · have := congrFun hB ((blockEquiv q k r h).symm (Sum.inl (j, l)))
    simpa using this
  · have := congrFun hB ((blockEquiv q k r h).symm (Sum.inr u))
    simpa using this

theorem dissocOn_units (n : ℕ) : DissocOn (fun u : Fin n => (Pi.single u (1 : ZMod 3) : Fin n → ZMod 3)) := by
  intro ε hε hs
  funext u
  have := congrFun hs u
  exact Simplex.signed_eq_zero_of_cast (hε u) (by simpa [Finset.sum_apply, Pi.single_apply] using this)

/-- `r + q T(⌊r/q⌋) ≤ d(C_2^q ⊕ C_3^r)`. -/
theorem lower_asymp {q r : ℕ} (hq : 1 ≤ q) : r + q * T (r / q) ≤ dissocMax (GB q r) := by
  classical
  set k := r / q
  have hk : q * k ≤ r := Nat.mul_div_le r q
  obtain ⟨a, ha⟩ := Simplex.exists_dissociated k
  have hA : DissocOn (fun x : Σ _ : Fin q, Fin (k + T k) =>
      (Pi.single x.1 ((1 : ZMod 2), a x.2) : Fin q → ZMod 2 × (Fin k → ZMod 3))) :=
    DissocOn.sigma (G := fun _ => ZMod 2 × (Fin k → ZMod 3)) (fun _ => ha)
  have hS := (hA.sum (dissocOn_units (r - q * k))).map (embed q k r hk) (embed_injective q k r hk)
  have := le_dissocMax hS
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ,
    smul_eq_mul] at this
  have e : q * (k + T k) + (r - q * k) = r + q * T k := by
    rw [Nat.mul_add]; omega
  omega

/-- The third assertion of Theorem 1, with constant `C = 4`. -/
theorem theorem_1_asymp : ∀ q r : ℕ, 1 ≤ q → q ≤ r →
    |(davenportPM ((Fin q → ZMod 2) × (Fin r → ZMod 3)) : ℝ) - (r + q * Real.logb 3 (r / q))| ≤ 4 * q := by
  intro q r hq hqr
  have hD : davenportPM ((Fin q → ZMod 2) × (Fin r → ZMod 3)) = dissocMax (GB q r) + 1 :=
    davenportPM_eq
  rw [hD]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le hq hqr)
  -- upper
  have hup : (dissocMax (GB q r) : ℝ) ≤ r + q * Real.logb 3 (r / q) + 3 * q := by
    have hbdd : BddAbove {m | ∃ g : Fin m → GB q r, Dissociated g} :=
      ⟨Fintype.card (GB q r), fun m ⟨g, hg⟩ => (Nat.lt_two_pow_self).le.trans (two_pow_le_card hg)⟩
    have hne : ({m | ∃ g : Fin m → GB q r, Dissociated g} : Set ℕ).Nonempty :=
      ⟨0, fun i => i.elim0, fun ε _ _ => funext fun i => i.elim0⟩
    obtain ⟨g, hg⟩ := Nat.sSup_mem hne hbdd
    exact upper_asymp hq hqr hg
  -- lower
  have hlow := lower_asymp (r := r) hq
  have hT : Real.logb 3 (r / q) < (T (r / q) : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), div_lt_iff₀ hqpos]
    have := lt_mul_three_pow (r := r) hq
    have h' : (r : ℝ) < q * (3 : ℝ) ^ (T (r / q) + 1) := by exact_mod_cast this
    rw [show ((T (r / q) : ℝ) + 1) = ((T (r / q) + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    linarith
  have hlow' : (r : ℝ) + q * T (r / q) ≤ dissocMax (GB q r) := by exact_mod_cast hlow
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [abs_le]
  push_cast
  constructor
  · nlinarith
  · linarith

theorem theorem_1 : Theorem_1 :=
  ⟨theorem_1_exact.1, theorem_1_exact.2, ⟨4, theorem_1_asymp⟩⟩

end LeanProofs.OCP.DavenportCodes
