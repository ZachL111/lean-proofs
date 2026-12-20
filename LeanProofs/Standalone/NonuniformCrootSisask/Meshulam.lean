import LeanProofs.Standalone.NonuniformCrootSisask.MeshulamFiber

/-!
# Lemma 5.1 of nonuniform-croot-sisask: `|A|/p^d ≤ 2/(d+1)` for 3-AP-free `A ⊆ F_p^d`

The paper's induction on `d` (source lines 948-1013), run over every finite abelian group of exponent `p` and
order `p^d` (a hyperplane `{ξ·x = c}` of `F_p^d` is a coset of the kernel of a nontrivial character, which is
again such a group, of order `p^{d-1}`). Lemma 5.1 is the case `V = F_p^d`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset ComplexConjugate

section

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

lemma charSum_one (A : Finset V) : charSum A 1 = A.card := by
  simp [charSum]

/-- The Fourier step: `|A|² - N ≤ |S(χ₀)| (N - |A|)` for a nontrivial `χ₀` maximizing `|S|`. -/
theorem fourier_bound {p : ℕ} (hp : Odd p) (hV : ∀ x : V, p • x = 0) {A : Finset V}
    (hA : ThreeAPFree (A : Set V)) (hAne : A.Nonempty) {χ₀ : AddChar V ℂ}
    (hmax : ∀ χ : AddChar V ℂ, χ ≠ 1 → ‖charSum A χ‖ ≤ ‖charSum A χ₀‖) :
    (A.card : ℝ) ^ 2 - Fintype.card V ≤ ‖charSum A χ₀‖ * ((Fintype.card V : ℝ) - A.card) := by
  set a : ℝ := (A.card : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set m := ‖charSum A χ₀‖
  have ha : 0 < a := by simp only [a]; exact_mod_cast hAne.card_pos
  have hm : 0 ≤ m := norm_nonneg _
  have hid := count_identity hA
  rw [← Finset.add_sum_erase _ _ (mem_univ (1 : AddChar V ℂ)), one_mul, charSum_one] at hid
  set T := ∑ χ ∈ univ.erase (1 : AddChar V ℂ), charSum A χ ^ 2 * conj (charSum A (χ * χ))
  have hT : T = ((n * a - a ^ 3 : ℝ) : ℂ) := by
    have : T = (Fintype.card V : ℂ) * A.card - (A.card : ℂ) ^ 2 * conj (A.card : ℂ) := by
      rw [hid]; ring
    rw [this, Complex.conj_natCast]; simp only [n, a]; push_cast; ring
  -- upper bound on `‖T‖`
  have hpars := sum_normSq_charSum A
  rw [← Finset.add_sum_erase _ _ (mem_univ (1 : AddChar V ℂ)), charSum_one] at hpars
  have hpars' : ∑ χ ∈ univ.erase (1 : AddChar V ℂ), ‖charSum A χ‖ ^ 2 = n * a - a ^ 2 := by
    have e : ∀ χ, ‖charSum A χ‖ ^ 2 = Complex.normSq (charSum A χ) := fun χ => (Complex.normSq_eq_norm_sq _).symm
    simp_rw [e]
    have : Complex.normSq (A.card : ℂ) = a ^ 2 := by rw [Complex.normSq_natCast]; ring
    linarith
  have hTle : ‖T‖ ≤ m * (n * a - a ^ 2) := by
    calc ‖T‖ ≤ ∑ χ ∈ univ.erase (1 : AddChar V ℂ), ‖charSum A χ ^ 2 * conj (charSum A (χ * χ))‖ :=
          norm_sum_le _ _
      _ = ∑ χ ∈ univ.erase (1 : AddChar V ℂ), ‖charSum A χ‖ ^ 2 * ‖charSum A (χ * χ)‖ := by
          refine sum_congr rfl fun χ _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_conj]
      _ ≤ ∑ χ ∈ univ.erase (1 : AddChar V ℂ), ‖charSum A χ‖ ^ 2 * m := by
          refine sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := ne_of_mem_erase hχ
          exact mul_le_mul_of_nonneg_left (hmax _ (sq_char_ne_one hp hV hχ1)) (sq_nonneg _)
      _ = m * (n * a - a ^ 2) := by rw [← sum_mul, hpars', mul_comm]
  have hTge : a ^ 3 - n * a ≤ ‖T‖ := by
    rw [hT, Complex.norm_real, Real.norm_eq_abs]
    have := neg_abs_le (n * a - a ^ 3)
    linarith
  have h3 : a * (a ^ 2 - n) ≤ a * (m * (n - a)) := by nlinarith
  exact le_of_mul_le_mul_left h3 ha

/-- The kernel of a character as an additive subgroup. -/
def charKer (χ : AddChar V ℂ) : AddSubgroup V where
  carrier := {x | χ x = 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [AddChar.map_add_eq_mul, ha, hb, one_mul]
  zero_mem' := AddChar.map_zero_eq_one χ
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [AddChar.map_neg_eq_inv, ha, inv_one]

end

lemma nat_bound (p : ℕ) (hp : 2 ≤ p) (d : ℕ) : d * (d + 1) ≤ 2 * p ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have h1 : n + 1 ≤ p ^ n := Nat.lt_pow_self (by omega)
    have h2 : 4 * p ^ n ≤ 2 * p ^ (n + 1) := by rw [pow_succ]; nlinarith
    nlinarith

/-- Lemma 5.1 for every finite abelian group of exponent `p` and order `p^d`. -/
theorem meshulam_general (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ d : ℕ, ∀ (V : Type) [AddCommGroup V] [Fintype V], (∀ x : V, p • x = 0) → Fintype.card V = p ^ d →
      ∀ A : Finset V, ThreeAPFree (A : Set V) → (A.card : ℝ) * ((d : ℝ) + 1) ≤ 2 * (p : ℝ) ^ d := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ hcard A _
    have : A.card ≤ 1 := by
      have := card_le_univ A
      rw [hcard, pow_zero] at this
      exact this
    have : (A.card : ℝ) ≤ 1 := by exact_mod_cast this
    simp only [CharP.cast_eq_zero, zero_add, mul_one, pow_zero]
    linarith
  | succ d ih =>
    intro V _ _ hV hcard A hA
    classical
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · subst hAe; simp
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    -- a nontrivial character maximizing `|S|`
    have hne : (univ.filter (fun χ : AddChar V ℂ => χ ≠ 1)).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
      have hall : ∀ χ : AddChar V ℂ, χ = 1 := fun χ => by simpa using hcon (mem_univ χ)
      have hc1 : Fintype.card (AddChar V ℂ) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => by rw [hall a, hall b]
      rw [AddChar.card_eq, hcard] at hc1
      have : p ≤ p ^ (d + 1) := Nat.le_self_pow (by omega) p
      omega
    obtain ⟨χ₀, hχ₀mem, hχ₀max⟩ := exists_max_image _ (fun χ : AddChar V ℂ => ‖charSum A χ‖) hne
    have hχ₀ : χ₀ ≠ 1 := (mem_filter.1 hχ₀mem).2
    have hmax : ∀ χ : AddChar V ℂ, χ ≠ 1 → ‖charSum A χ‖ ≤ ‖charSum A χ₀‖ :=
      fun χ hχ => hχ₀max χ (mem_filter.2 ⟨mem_univ _, hχ⟩)
    have hF := fourier_bound hpodd hV hA hAne hmax
    obtain ⟨hker, x₀, hx₀⟩ := exists_rich_coset hp hV hcard hχ₀ A
    -- the subgroup `K = ker χ₀`, of order `p^d`
    set K := charKer χ₀
    have hKcard : Fintype.card K = p ^ d := by
      have h1 : Fintype.card K = (kerSet χ₀).card := by
        rw [kerSet, ← Fintype.card_subtype]
        rfl
      have h2 : (kerSet χ₀).card * p = p ^ d * p := by rw [hker, hcard, pow_succ]
      rw [h1]
      exact Nat.eq_of_mul_eq_mul_right hp.pos h2
    have hKexp : ∀ k : K, p • k = 0 := fun k => Subtype.ext (by simpa using hV k)
    -- the translated slice `B ⊆ K`
    set B : Finset K := univ.filter (fun k => x₀ + (k : V) ∈ A)
    have hBfree : ThreeAPFree (B : Set K) := by
      intro k₁ hk₁ k₂ hk₂ k₃ hk₃ hsum
      simp only [B, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk₁ hk₂ hk₃
      have hs : (x₀ + (k₁ : V)) + (x₀ + (k₃ : V)) = (x₀ + (k₂ : V)) + (x₀ + (k₂ : V)) := by
        have := congrArg Subtype.val hsum
        simp only [AddSubgroup.coe_add] at this
        rw [add_add_add_comm, this, add_add_add_comm]
      have := hA hk₁ hk₂ hk₃ hs
      exact Subtype.ext (add_left_cancel this)
    have hBcard : B.card = (A.filter (fun x => χ₀ x = χ₀ x₀)).card := by
      refine Finset.card_nbij' (fun k => x₀ + (k : V)) (fun x => if hx : x - x₀ ∈ K then ⟨x - x₀, hx⟩ else 0)
        ?_ ?_ ?_ ?_
      · intro k hk
        simp only [B, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk
        simp only [coe_filter, Set.mem_ofPred_eq]
        refine ⟨hk, ?_⟩
        rw [AddChar.map_add_eq_mul]
        have : χ₀ k = 1 := k.2
        rw [this, mul_one]
      · intro x hx
        simp only [coe_filter, Set.mem_ofPred_eq] at hx
        have hmem : x - x₀ ∈ K := by
          show χ₀ (x - x₀) = 1
          rw [AddChar.map_sub_eq_div, hx.2, div_self (AddChar.val_isUnit χ₀ x₀).ne_zero]
        simp only [B, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, dif_pos hmem]
        simpa using hx.1
      · intro k _
        have hmem : x₀ + (k : V) - x₀ ∈ K := by simpa using k.2
        simp only [dif_pos hmem]
        exact Subtype.ext (by simp)
      · intro x hx
        simp only [coe_filter, Set.mem_ofPred_eq] at hx
        have hmem : x - x₀ ∈ K := by
          show χ₀ (x - x₀) = 1
          rw [AddChar.map_sub_eq_div, hx.2, div_self (AddChar.val_isUnit χ₀ x₀).ne_zero]
        simp [dif_pos hmem]
    have hIH := ih K hKexp hKcard B hBfree
    rw [hBcard] at hIH
    -- algebra
    set a : ℝ := (A.card : ℝ)
    set n : ℝ := (Fintype.card V : ℝ)
    set m := ‖charSum A χ₀‖
    set b : ℝ := ((A.filter (fun x => χ₀ x = χ₀ x₀)).card : ℝ)
    set D : ℝ := (d : ℝ) + 1
    have hn : n = (p : ℝ) * (p : ℝ) ^ d := by simp only [n]; rw [hcard]; push_cast; ring
    have hD : 1 ≤ D := by simp only [D]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have hm : 0 ≤ m := norm_nonneg _
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpd : (0 : ℝ) < (p : ℝ) ^ d := by positivity
    have hnpos : 0 < n := by rw [hn]; positivity
    have han : a ≤ n := by simp only [a, n]; exact_mod_cast card_le_univ A
    have h1 : (a + m) * D ≤ 2 * n := by
      calc (a + m) * D ≤ (p * b) * D := mul_le_mul_of_nonneg_right hx₀ (by linarith)
        _ = p * (b * D) := by ring
        _ ≤ p * (2 * (p : ℝ) ^ d) := mul_le_mul_of_nonneg_left hIH hpR.le
        _ = 2 * n := by rw [hn]; ring
    have h2 : D * (a ^ 2 - n) ≤ (2 * n - a * D) * (n - a) := by
      calc D * (a ^ 2 - n) ≤ D * (m * (n - a)) := mul_le_mul_of_nonneg_left hF (by linarith)
        _ = (D * m) * (n - a) := by ring
        _ ≤ (2 * n - a * D) * (n - a) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : a * (D + 2) ≤ 2 * n + D := by
      have : n * (a * (D + 2)) ≤ n * (2 * n + D) := by nlinarith
      exact le_of_mul_le_mul_left this hnpos
    have h4 : D * (D + 1) ≤ 2 * n := by
      have := nat_bound p (by omega) (d + 1)
      have hcast : ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((p : ℝ) ^ (d + 1)) := by exact_mod_cast this
      simp only [D, n]; rw [hcard]; push_cast at hcast ⊢; linarith
    have h5 : a * (D + 1) * (D + 2) ≤ 2 * n * (D + 2) := by nlinarith
    have h6 : a * (D + 1) ≤ 2 * n := le_of_mul_le_mul_right h5 (by linarith)
    have e : (((d + 1 : ℕ) : ℝ) + 1) = D + 1 := by simp only [D]; push_cast; ring
    rw [e, show (2 : ℝ) * (p : ℝ) ^ (d + 1) = 2 * n by rw [hn]; ring]
    exact h6

/-- **Lemma 5.1** of nonuniform-croot-sisask (Meshulam's bound with constant `2/(d+1)`). -/
theorem lemma_5_1 : Lemma_5_1 := by
  intro p _ hp hp3 d A hA
  have hV : ∀ x : Fin d → ZMod p, p • x = 0 := fun x => by
    ext i; simp
  have hcard : Fintype.card (Fin d → ZMod p) = p ^ d := by simp [ZMod.card]
  have h := meshulam_general p hp hp3 d (Fin d → ZMod p) hV hcard A hA
  have hpd : (0 : ℝ) < (p : ℝ) ^ d := by have := hp.pos; positivity
  rw [div_le_div_iff₀ hpd (by positivity)]
  linarith

end LeanProofs.Standalone.NonuniformCrootSisask
