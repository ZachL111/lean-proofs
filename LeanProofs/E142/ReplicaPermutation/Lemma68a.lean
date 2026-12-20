import LeanProofs.E142.ReplicaPermutation.ReplicaLaw
import LeanProofs.E142.ReplicaPermutation.Statements6d
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.BigOperators


open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

section Count

variable {l n : ℕ}

lemma partOfTuple_apply_eq (j : Fin l → Fin n) {i k : Fin l} (h : k ∈ (partOfTuple j).part i) :
    j i = j k := by
  haveI : DecidableRel (Setoid.ker j) := fun a b => inferInstanceAs (Decidable (j a = j b))
  unfold partOfTuple at h
  exact (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker j) (a := i) (b := k)).1 (by convert h)

/-- The counting bound behind `H(τ(a) | τ(<a), Π_a)`: tuples inducing the partition `π` and avoiding, in each
coordinate `i`, a set of at least `a` values, number at most `(n - a)^{|π|}`. -/
theorem card_tuples_le (π : Finpartition (univ : Finset (Fin l))) (a : ℕ) (F : Fin l → Finset (Fin n))
    (hF : ∀ i, a ≤ (F i).card) :
    ((univ.filter fun j : Fin l → Fin n => partOfTuple j = π ∧ ∀ i, j i ∉ F i).card : ℝ) ≤
      ((n - a : ℕ) : ℝ) ^ π.parts.card := by
  classical
  set M : Finset (Fin l) := univ.image (blockMin π) with hM
  set T : Finset (M → Fin n) := Fintype.piFinset (fun m : M => (F m.1)ᶜ) with hT
  have h1 : (univ.filter fun j : Fin l → Fin n => partOfTuple j = π ∧ ∀ i, j i ∉ F i).card ≤ T.card := by
    refine card_le_card_of_injOn (fun j m => j m.1) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, mem_filter] at hj
      rw [Finset.mem_coe, hT, Fintype.mem_piFinset]
      intro m
      exact mem_compl.2 (hj.2.2 m.1)
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, mem_filter] at hj1 hj2
      funext i
      have hmem : blockMin π i ∈ M := mem_image_of_mem _ (mem_univ i)
      have e := congrFun heq ⟨blockMin π i, hmem⟩
      simp only at e
      have m1 : blockMin π i ∈ (partOfTuple j1).part i := by rw [hj1.2.1]; exact blockMin_mem π i
      have m2 : blockMin π i ∈ (partOfTuple j2).part i := by rw [hj2.2.1]; exact blockMin_mem π i
      rw [partOfTuple_apply_eq j1 m1, partOfTuple_apply_eq j2 m2, e]
  have h2 : T.card ≤ (n - a) ^ π.parts.card := by
    rw [hT, Fintype.card_piFinset]
    calc ∏ m : M, ((F m.1)ᶜ).card ≤ ∏ _m : M, (n - a) := by
          refine prod_le_prod' fun m _ => ?_
          rw [Finset.card_compl, Fintype.card_fin]
          exact Nat.sub_le_sub_left (hF m.1) n
      _ = (n - a) ^ π.parts.card := by
          rw [prod_const, card_univ, Fintype.card_coe, hM, card_image_blockMin]
  exact_mod_cast h1.trans h2

lemma sum_log_sub (n : ℕ) : ∑ a : Fin n, Real.log ((n - a.val : ℕ) : ℝ) = Real.log (n.factorial : ℝ) := by
  have hprod : ∏ a : Fin n, (n - a.val) = n.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun k => n - k) n, ← prod_range_add_one_eq_factorial,
      ← prod_range_reflect (fun k => k + 1) n]
    refine prod_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    omega
  rw [← Real.log_prod]
  · congr 1
    rw [← hprod]; push_cast; rfl
  · intro a _
    have : a.val < n := a.isLt
    have : (0 : ℝ) < ((n - a.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt this
    exact this.ne'

end Count

section Main

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {n : ℕ} {q : Word V → ℝ}

/-- The rows of `τ`: `tauRow ω b = τ(b) = (τ_1(b), ..., τ_l(b))`. -/
def tauRow (ω : CΩ (V := V) n) : Fin n → Fin l → Fin n := fun b i => tau ω i b

/-- `Π_b = π(τ(b))`. -/
def piRow (ω : CΩ (V := V) n) (b : Fin n) : Finpartition (univ : Finset (Fin l)) := partOfTuple (tauRow ω b)

lemma coupling_pos_snd (hq : IsLaw q) {ω : CΩ (V := V) n} (h : 0 < coupling n q ω) :
    0 < baseLaw n q ω.2 := by
  have hb := isLaw_baseLaw n hq
  unfold coupling at h
  split_ifs at h with hs
  · have hp : 0 < pr (baseLaw n q) (shufOf n) (shufOf n ω.1) := by
      rcases (pr_nonneg hb (shufOf n) (shufOf n ω.1)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', div_zero] at h; exact absurd h (lt_irrefl 0)
    have hm : 0 < baseLaw n q ω.1 * baseLaw n q ω.2 := (div_pos_iff_of_pos_right hp).1 h
    rcases (hb.1 ω.2).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hm; exact absurd hm (lt_irrefl 0)
  · exact absurd h (lt_irrefl 0)

lemma q_pos_of_coupling_pos (hq : IsLaw q) {ω : CΩ (V := V) n} (h : 0 < coupling n q ω) (b : Fin n) :
    0 < q (Wp ω b) := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) ^ l := by positivity
  have h2 := coupling_pos_snd hq h
  have hi : 0 < iidLaw q ω.2.1 := (div_pos_iff_of_pos_right hf).1 h2
  rcases (hq.1 (Wp ω b)).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have : iidLaw q ω.2.1 = 0 := prod_eq_zero (mem_univ b) h'.symm
    rw [this] at hi; exact lt_irrefl 0 hi

lemma pr_coupling_Wp (hq : IsLaw q) (w : Arr V n) : pr (coupling n q) Wp w = iidLaw q w := by
  have := pr_coupling_snd hq (fun y : Arr V n × Perms l n => y.1) w
  rw [pr_baseLaw_fst] at this
  exact this

lemma ent_unit {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsLaw P) : ent P (fun _ : Ω => ()) = 0 := by
  unfold ent pr; simp [hP.2]

lemma ent_eq_cent_unit {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsLaw P) {β : Type*} [DecidableEq β]
    (X : Ω → β) : ent P X = cent P X (fun _ => ()) := by
  unfold cent
  rw [ent_unit hP, sub_zero]
  exact ent_congr hP _ _ fun ω₁ ω₂ => by simp [Prod.ext_iff]

lemma expect_const_sub {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsLaw P) (c : ℝ) (f : Ω → ℝ) :
    Entropy.expect P (fun ω => c - f ω) = c - Entropy.expect P f := by
  unfold Entropy.expect
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP.2, one_mul]

variable [NeZero n]

lemma tauRow_rowEquiv (a : Fin n) (ω : CΩ (V := V) n) :
    tauRow (rowEquiv (Equiv.swap 0 a) ω) 0 = tauRow ω a := by
  funext i
  show tau (rowMap (Equiv.swap 0 a) ω) i 0 = tau ω i a
  rw [tau_rowMap, Equiv.swap_apply_left]

lemma Wp_rowEquiv (a : Fin n) (ω : CΩ (V := V) n) :
    Wp (rowEquiv (Equiv.swap 0 a) ω) 0 = Wp ω a := by
  show Wp (rowMap (Equiv.swap 0 a) ω) 0 = Wp ω a
  rw [Wp_rowMap, Equiv.swap_apply_left]

lemma piRow_eq (a : Fin n) (ω : CΩ (V := V) n) : piRow ω a = partOf (rowEquiv (Equiv.swap 0 a) ω) := by
  show partOfTuple (tauRow ω a) = partOfTuple (tauRow (rowEquiv (Equiv.swap 0 a) ω) 0)
  rw [tauRow_rowEquiv]

lemma ent_piRow (hq : IsLaw q) (a : Fin n) :
    ent (coupling n q) (fun ω => piRow ω a) = ent (coupling n q) partOf := by
  simp_rw [piRow_eq a]
  exact ent_comp_equiv (rowEquiv (Equiv.swap 0 a)) (coupling_rowEquiv _) partOf

lemma expect_card_piRow (hq : IsLaw q) (a : Fin n) :
    Entropy.expect (coupling n q) (fun ω => ((piRow ω a).parts.card : ℝ)) =
      Entropy.expect (coupling n q) (fun ω => ((partOf ω).parts.card : ℝ)) := by
  simp_rw [piRow_eq a]
  exact expect_comp_equiv (rowEquiv (Equiv.swap 0 a)) (coupling_rowEquiv _)
    (fun ω => ((partOf ω).parts.card : ℝ))

lemma cent_Wp_piRow (hq : IsLaw q) (a : Fin n) :
    cent (coupling n q) (fun ω => Wp ω a) (fun ω => piRow ω a) = cent (coupling n q) Vp partOf := by
  unfold cent
  beta_reduce
  have e1 : (fun ω : CΩ (V := V) n => (Wp ω a, piRow ω a)) =
      fun ω => (Vp (rowEquiv (Equiv.swap 0 a) ω), partOf (rowEquiv (Equiv.swap 0 a) ω)) := by
    funext ω; simp only [piRow_eq a]; rw [show Vp (rowEquiv (Equiv.swap 0 a) ω) = Wp ω a from Wp_rowEquiv a ω]
  have e2 := ent_comp_equiv (rowEquiv (Equiv.swap 0 a)) (coupling_rowEquiv (q := q) (Equiv.swap 0 a))
    (fun ω' : CΩ (V := V) n => (Vp ω', partOf ω'))
  rw [e1, e2, ent_piRow hq a]

lemma ent_Wp_row (hq : IsLaw q) (a : Fin n) :
    ent (coupling n q) (fun ω => Wp ω a) = ent (coupling n q) Vp := by
  have e1 : (fun ω : CΩ (V := V) n => Wp ω a) = fun ω => Vp (rowEquiv (Equiv.swap 0 a) ω) := by
    funext ω; exact (Wp_rowEquiv a ω).symm
  rw [e1]
  exact ent_comp_equiv (rowEquiv (Equiv.swap 0 a)) (coupling_rowEquiv _) Vp

/-- `H(W') ≥ n H(V')`. -/
lemma ent_Wp_ge (hq : IsLaw q) :
    (n : ℝ) * ent (coupling n q) Vp ≤ ent (coupling n q) Wp := by
  have hc := isLaw_coupling n hq
  have e : ent (coupling n q) Wp = ∑ a : Fin n, ∑ ω, coupling n q ω * -Real.log (q (Wp ω a)) := by
    unfold ent
    simp_rw [pr_coupling_Wp hq]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum]
    rcases (hc.1 ω).lt_or_eq with h | h
    · congr 1
      unfold iidLaw
      rw [Real.log_prod fun b _ => (q_pos_of_coupling_pos hq h b).ne', ← sum_neg_distrib]
    · rw [← h]; ring
  rw [e]
  have : ∀ a : Fin n, ent (coupling n q) Vp ≤ ∑ ω, coupling n q ω * -Real.log (q (Wp ω a)) := by
    intro a
    rw [← ent_Wp_row hq a]
    exact ent_le_cross hc (fun ω => Wp ω a) q hq fun ω hω => q_pos_of_coupling_pos hq hω a
  calc (n : ℝ) * ent (coupling n q) Vp = ∑ _a : Fin n, ent (coupling n q) Vp := by simp
    _ ≤ _ := sum_le_sum fun a _ => this a

/-- `H(W' | τ) ≤ n H(V' | Π)`. -/
lemma cent_Wp_tau_le (hq : IsLaw q) :
    cent (coupling n q) Wp tau ≤ (n : ℝ) * cent (coupling n q) Vp partOf := by
  have hc := isLaw_coupling n hq
  rw [cent_chain hc Wp tau]
  calc ∑ a : Fin n, cent (coupling n q) (fun ω => Wp ω a) (fun ω => (tau ω, preRV Wp a.val ω))
      ≤ ∑ a : Fin n, cent (coupling n q) (fun ω => Wp ω a) (fun ω => piRow ω a) := by
        refine sum_le_sum fun a _ => ?_
        refine (cent_le_cent hc _ tau _).trans ?_
        exact cent_le_cent_fun hc (fun ω => Wp ω a) tau (fun t => partOfTuple (fun i => t i a))
    _ = ∑ _a : Fin n, cent (coupling n q) Vp partOf := sum_congr rfl fun a _ => cent_Wp_piRow hq a
    _ = _ := by simp

/-- `H(τ) ≤ n H(Π) + E|Π| log n!`. -/
lemma ent_tau_le (hq : IsLaw q) :
    ent (coupling n q) tau ≤ (n : ℝ) * ent (coupling n q) partOf +
      Entropy.expect (coupling n q) (fun ω => ((partOf ω).parts.card : ℝ)) * Real.log (n.factorial : ℝ) := by
  have hc := isLaw_coupling n hq
  have e0 : ent (coupling n q) tau = ent (coupling n q) tauRow :=
    ent_congr hc _ _ fun ω₁ ω₂ => by
      constructor
      · intro h; unfold tauRow; rw [h]
      · intro h; funext i; exact Equiv.ext fun b => congrFun (congrFun h b) i
  rw [e0, ent_eq_cent_unit hc, cent_chain hc tauRow (fun _ => ())]
  have key : ∀ a : Fin n, cent (coupling n q) (fun ω => tauRow ω a) (fun ω => ((), preRV tauRow a.val ω)) ≤
      ent (coupling n q) partOf +
        Entropy.expect (coupling n q) (fun ω => ((partOf ω).parts.card : ℝ)) * Real.log ((n - a.val : ℕ) : ℝ) := by
    intro a
    refine (cent_le_add_ent_fun hc _ _ partOfTuple).trans ?_
    have hent : ent (coupling n q) (fun ω => partOfTuple (tauRow ω a)) = ent (coupling n q) partOf :=
      ent_piRow hq a
    rw [hent, add_comm]
    refine add_le_add le_rfl ?_
    -- the counting bound
    let S : (Unit × ({b : Fin n // b.val < a.val} → Fin l → Fin n)) × Finpartition (univ : Finset (Fin l)) →
        Finset (Fin l → Fin n) := fun y =>
      if ∀ i, Function.Injective (fun b : {b : Fin n // b.val < a.val} => y.1.2 b i) then
        univ.filter fun j => partOfTuple j = y.2 ∧ ∀ i, j i ∉ univ.image (fun b => y.1.2 b i)
      else ∅
    have hS : ∀ y, ((S y).card : ℝ) ≤ ((n - a.val : ℕ) : ℝ) ^ y.2.parts.card := by
      intro y
      by_cases hy : ∀ i, Function.Injective (fun b : {b : Fin n // b.val < a.val} => y.1.2 b i)
      · simp only [S, if_pos hy]
        refine card_tuples_le y.2 a.val (fun i => univ.image (fun b => y.1.2 b i)) fun i => ?_
        rw [card_image_of_injective _ (hy i), card_univ, Fintype.card_fin_lt_of_le a.isLt.le]
      · simp only [S, if_neg hy, card_empty, Nat.cast_zero]; positivity
    have hmem : ∀ ω, 0 < coupling n q ω →
        tauRow ω a ∈ S (((), preRV tauRow a.val ω), partOfTuple (tauRow ω a)) := by
      intro ω _
      have hinj : ∀ i, Function.Injective
          (fun b : {b : Fin n // b.val < a.val} => preRV tauRow a.val ω b i) := by
        intro i b₁ b₂ h
        exact Subtype.ext ((tau ω i).injective h)
      simp only [S, if_pos hinj, mem_filter, mem_univ, true_and, mem_image, not_exists]
      intro i b hb
      have := (tau ω i).injective (show tau ω i b.1 = tau ω i a from hb)
      have h2 := b.2
      rw [this] at h2
      exact lt_irrefl _ h2
    refine (cent_le_of_count hc (fun ω => tauRow ω a)
      (fun ω => (((), preRV tauRow a.val ω), partOfTuple (tauRow ω a)))
      (fun y => ((n - a.val : ℕ) : ℝ) ^ y.2.parts.card) S hS hmem).trans (le_of_eq ?_)
    simp_rw [Real.log_pow]
    rw [← expect_card_piRow hq a]
    unfold Entropy.expect
    rw [sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    simp only [piRow]; ring
  calc ∑ a : Fin n, cent (coupling n q) (fun ω => tauRow ω a) (fun ω => ((), preRV tauRow a.val ω))
      ≤ ∑ a : Fin n, (ent (coupling n q) partOf +
        Entropy.expect (coupling n q) (fun ω => ((partOf ω).parts.card : ℝ)) * Real.log ((n - a.val : ℕ) : ℝ)) :=
        sum_le_sum fun a _ => key a
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_log_sub]
        simp

/-- The core inequality: `H(W̃) - H(W) ≥ log(n!) E d(Π) - n H(Π | V')`. -/
theorem shuffle_gain_ge (hq : IsLaw q) :
    Real.log (n.factorial : ℝ) * expDefect n q - (n : ℝ) * cent (coupling n q) partOf Vp ≤
      ent (baseLaw n q) (shufOf n) - ent (baseLaw n q) (fun y => y.1) := by
  have hc := isLaw_coupling n hq
  have hA : ent (baseLaw n q) (fun y => y.1) =
      ent (coupling n q) (fun ω => ω.1) - l * Real.log (n.factorial : ℝ) := by
    have h1 := ent_coupling_fst hq (fun y : Arr V n × Perms l n => y)
    rw [h1]; linarith [ent_baseLaw_id hq (n := n)]
  have hS : ent (baseLaw n q) (shufOf n) = ent (coupling n q) (fun ω => shufOf n ω.1) :=
    (ent_coupling_fst hq (shufOf n)).symm
  have hid := ent_coupling_id hq (n := n)
  have hτ := ent_coupling_id_eq_tau hq (n := n)
  have hc1 : cent (coupling n q) tau (fun ω => ω.2) ≤ cent (coupling n q) tau Wp :=
    cent_le_cent_fun hc tau (fun ω => ω.2) (fun y => y.1)
  have hc2 : cent (coupling n q) tau Wp =
      ent (coupling n q) tau + cent (coupling n q) Wp tau - ent (coupling n q) Wp := by
    unfold cent
    have : ent (coupling n q) (fun ω => (tau ω, Wp ω)) = ent (coupling n q) (fun ω => (Wp ω, tau ω)) :=
      ent_congr hc _ _ fun ω₁ ω₂ => by simp only [Prod.mk.injEq]; exact and_comm
    rw [this]; ring
  have hct : cent (coupling n q) tau (fun ω => ω.2) =
      ent (coupling n q) (fun ω => (tau ω, ω.2)) - ent (coupling n q) (fun ω => ω.2) := rfl
  have hT := ent_tau_le hq (n := n)
  have hW := cent_Wp_tau_le hq (n := n)
  have hWp := ent_Wp_ge hq (n := n)
  have hPV : cent (coupling n q) partOf Vp =
      ent (coupling n q) partOf + cent (coupling n q) Vp partOf - ent (coupling n q) Vp := by
    unfold cent
    have : ent (coupling n q) (fun ω => (partOf ω, Vp ω)) = ent (coupling n q) (fun ω => (Vp ω, partOf ω)) :=
      ent_congr hc _ _ fun ω₁ ω₂ => by simp only [Prod.mk.injEq]; exact and_comm
    rw [this]; ring
  have hd : expDefect n q = l - Entropy.expect (coupling n q) (fun ω => ((partOf ω).parts.card : ℝ)) := by
    unfold expDefect defect
    exact expect_const_sub hc _ _
  rw [hA, hS, hd, hPV]
  nlinarith [hid, hτ, hc1, hc2, hct, hT, hW, hWp]

lemma card_parts_le (π : Finpartition (univ : Finset (Fin l))) : (π.parts.card : ℝ) ≤ l := by
  have := π.card_parts_le_card
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this

lemma expDefect_nonneg (hq : IsLaw q) : 0 ≤ expDefect n q := by
  unfold expDefect Entropy.expect defect
  exact sum_nonneg fun ω _ => mul_nonneg ((isLaw_coupling n hq).1 ω)
    (sub_nonneg.2 (card_parts_le _))

lemma expDefect_le (hq : IsLaw q) : expDefect n q ≤ l := by
  have hc := isLaw_coupling n hq
  unfold expDefect Entropy.expect defect
  calc ∑ ω, coupling n q ω * ((l : ℝ) - (partOf ω).parts.card) ≤ ∑ ω, coupling n q ω * (l : ℝ) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg
          ((partOf ω).parts.card) : (0 : ℝ) ≤ _)]) (hc.1 ω)
    _ = l := by rw [← sum_mul, hc.2, one_mul]

/-- `n log n - n ≤ log n!` (from `n^n/n! ≤ e^n`). -/
lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ n := by
    have := Real.log_le_log (div_pos (pow_pos hnpos n) hf) h
    rwa [Real.log_exp] at this
  rw [Real.log_div (pow_pos hnpos n).ne' hf.ne', Real.log_pow] at h2
  linarith

end Main

end LeanProofs.E142.ReplicaPermutation.Replica

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy Replica


theorem lemma_6_8_a : Lemma_6_8_a := by
  intro l V _ _ n _ hl q hq L hL
  have hQ : 0 < Real.log L := Real.log_pos hL
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hnpos : (0 : ℝ) < n := by linarith
  have core := shuffle_gain_ge hq (n := n)
  have main : Real.log (n.factorial : ℝ) / Real.log L / n * expDefect n q -
      cent (coupling n q) partOf Vp / Real.log L ≤ gShuf n q L := by
    unfold gShuf
    have e : Real.log (n.factorial : ℝ) / Real.log L / n * expDefect n q -
        cent (coupling n q) partOf Vp / Real.log L =
        (Real.log (n.factorial : ℝ) * expDefect n q - (n : ℝ) * cent (coupling n q) partOf Vp) / n /
          Real.log L := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right core hnpos.le) hQ.le
  refine ⟨main, fun s hs => ?_⟩
  have hd0 := expDefect_nonneg hq (n := n)
  have hdl := expDefect_le hq (n := n)
  have hlogn : s * Real.log L ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) s) hs
    rwa [Real.log_rpow (by linarith)] at this
  have hfac := log_factorial_ge n (by exact_mod_cast hn)
  have h1 : s - 1 / Real.log L ≤ Real.log (n.factorial : ℝ) / Real.log L / n := by
    rw [div_div, le_div_iff₀ (mul_pos hQ hnpos)]
    have : (s - 1 / Real.log L) * (Real.log L * n) = (s * Real.log L) * n - n := by field_simp
    rw [this]
    nlinarith
  have h2 : s * expDefect n q - l / Real.log L ≤
      Real.log (n.factorial : ℝ) / Real.log L / n * expDefect n q := by
    have := mul_le_mul_of_nonneg_right h1 hd0
    have h3 : expDefect n q / Real.log L ≤ l / Real.log L := div_le_div_of_nonneg_right hdl hQ.le
    have : (s - 1 / Real.log L) * expDefect n q = s * expDefect n q - expDefect n q / Real.log L := by ring
    linarith
  linarith

end LeanProofs.E142.ReplicaPermutation
