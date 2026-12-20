import LeanProofs.E142.ReplicaPermutation.Lemma68b4

/-!
# Lemma 6.8(b) complete, and Lemma 6.8

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.7484-7720.

* `cTC_nonneg`: `C_TC ≥ 0` (subadditivity of entropy over the blocks of `π`, `ent_restrict_le`);
* `nKL_nonneg`: `N_KL ≥ 0` (`klReal_nonneg`, Gibbs);
* `eZ_eq_chainMI`: `E_Z D(q_Z ‖ R_Z) = ∑_i I(V_i^{(1)}; V_{<i}^{(1)} | Z)` (row exchangeability
  `P(W_i^{(1)} = x | Z = z) = c_{i,x}/n`, `pr_row_mul`, and the chain rule for words, `cent_chain_word`);
* `lemma_6_8_b : Lemma_6_8_b`, `lemma_6_8 : Lemma_6_8`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

section Subadd

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ}
variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Subadditivity over a cover: if every element of `T` lies in a member of `S`, then
`H(X_T) ≤ ∑_{D ∈ S} H(X_D)`. -/
theorem ent_restrict_le (hQ : IsLaw Q) (X : Ω → Word V) (S : Finset (Finset (Fin l))) :
    ∀ T : Finset (Fin l), (∀ i ∈ T, ∃ D ∈ S, i ∈ D) →
      ent Q (fun ω => restrict T (X ω)) ≤ ∑ D ∈ S, ent Q (fun ω => restrict D (X ω)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T hT
    rw [sum_empty]
    have h1 : ent Q (fun ω => restrict T (X ω)) ≤ ent Q (fun _ : Ω => ()) := by
      refine ent_le_of_det hQ _ _ fun ω₁ ω₂ _ => funext fun i => ?_
      obtain ⟨D, hD, -⟩ := hT i.1 i.2
      simp at hD
    rw [ent_unit hQ] at h1
    exact h1
  | insert D S hDS ih =>
    intro T hT
    set U : Finset (Fin l) := T.filter fun i => ∃ D' ∈ S, i ∈ D' with hU
    have hUc : ∀ i ∈ U, ∃ D' ∈ S, i ∈ D' := fun i hi => (mem_filter.1 hi).2
    have h1 : ent Q (fun ω => restrict T (X ω)) ≤
        ent Q (fun ω => (restrict D (X ω), restrict U (X ω))) := by
      refine ent_le_of_det hQ _ _ fun ω₁ ω₂ h => funext fun i => ?_
      simp only [Prod.mk.injEq] at h
      obtain ⟨D', hD', hiD'⟩ := hT i.1 i.2
      rcases mem_insert.1 hD' with rfl | hD'S
      · exact congrFun h.1 ⟨i.1, hiD'⟩
      · exact congrFun h.2 ⟨i.1, mem_filter.2 ⟨i.2, D', hD'S, hiD'⟩⟩
    have h2 := ent_pair_le hQ (fun ω => restrict D (X ω)) (fun ω => restrict U (X ω))
    have h3 := ih U hUc
    rw [sum_insert hDS]
    linarith

lemma ent_le_sum_parts (hQ : IsLaw Q) (X : Ω → Word V) (π : Finpartition (univ : Finset (Fin l))) :
    ent Q X ≤ ∑ D ∈ π.parts, ent Q (fun ω => restrict D (X ω)) := by
  have e : ent Q X = ent Q (fun ω => restrict univ (X ω)) :=
    ent_congr hQ _ _ fun ω₁ ω₂ => ⟨fun h => by rw [h], fun h => funext fun i => congrFun h ⟨i, mem_univ i⟩⟩
  rw [e]
  exact ent_restrict_le hQ X π.parts univ fun i _ => ⟨π.part i, part_mem' π i, π.mem_part_self.2 (mem_univ i)⟩

end Subadd

section KL

set_option linter.unusedSectionVars false

variable {β : Type*} [Fintype β]

/-- `D(p ‖ m) ≥ 0` for a law `p`, a sub-probability `m`, and `p ≪ m`. -/
theorem klReal_nonneg (p m : β → ℝ) (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) (hm0 : ∀ b, 0 ≤ m b)
    (hm1 : ∑ b, m b ≤ 1) (h : AbsCont p m) : 0 ≤ klReal p m := by
  have hterm : ∀ b, p b - m b ≤ p b * Real.log (p b / m b) := by
    intro b
    rcases (hp0 b).lt_or_eq with hp | hp
    · have hm : 0 < m b := lt_of_le_of_ne (hm0 b) (fun e => hp.ne' (h b e.symm))
      have := Real.one_sub_inv_le_log_of_pos (div_pos hp hm)
      rw [inv_div] at this
      have e : p b * (1 - m b / p b) = p b - m b := by field_simp
      nlinarith
    · rw [← hp]; simp [hm0 b]
  have := sum_le_sum fun b (_ : b ∈ univ) => hterm b
  rw [sum_sub_distrib, hp1] at this
  unfold klReal
  linarith

end KL

section Main

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {n : ℕ} [NeZero n] {q : Word V → ℝ}

lemma exists_pos_of_pr_pos (hq : IsLaw q) {π : Finpartition (univ : Finset (Fin l))}
    (h : 0 < pr (coupling n q) partOf π) : ∃ ω, 0 < coupling n q ω ∧ partOf ω = π := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have : pr (coupling n q) partOf π = 0 := by
    unfold pr
    refine sum_eq_zero fun ω hω => ?_
    rcases ((isLaw_coupling n hq).1 ω).lt_or_eq with hp | hp
    · exact absurd (mem_filter.1 hω).2 (hne ω hp)
    · exact hp.symm
  linarith

lemma sum_pr_eq_one {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] {Q : Ω → ℝ} (hQ : IsLaw Q)
    (X : Ω → β) : ∑ b, pr Q X b = 1 := by
  have := sum_pr_mul_eq (P := Q) X (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [this, hQ.2]

lemma sum_margD (hq : IsLaw q) (D : Finset (Fin l)) : ∑ u, margD q D u = 1 := by
  unfold margD
  rw [sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := restrict D) (fun _ _ => mem_univ _) (f := q)]
  exact hq.2

/-- `C_TC ≥ 0`. -/
theorem cTC_nonneg (hq : IsLaw q) (L : ℝ) (hL : 1 < L) : 0 ≤ cTC n q L := by
  have hc := isLaw_coupling n hq
  unfold cTC
  refine div_nonneg (sum_nonneg fun π _ => ?_) (Real.log_pos hL).le
  rcases (pr_nonneg hc partOf π).lt_or_eq with hp | hp
  · obtain ⟨ω₀, hω₀, rfl⟩ := exists_pos_of_pr_pos hq hp
    have hQ := isLaw_condP hc partOf hω₀
    exact mul_nonneg hp.le (sub_nonneg.2 (ent_le_sum_parts hQ Vp _))
  · rw [← hp, zero_mul]

/-- `N_KL ≥ 0`. -/
theorem nKL_nonneg (hq : IsLaw q) (L : ℝ) (hL : 1 < L) : 0 ≤ nKL n q L := by
  have hc := isLaw_coupling n hq
  unfold nKL
  refine div_nonneg (sum_nonneg fun π _ => ?_) (Real.log_pos hL).le
  rcases (pr_nonneg hc partOf π).lt_or_eq with hp | hp
  · obtain ⟨ω₀, hω₀, rfl⟩ := exists_pos_of_pr_pos hq hp
    have hQ := isLaw_condP hc partOf hω₀
    refine mul_nonneg hp.le (sum_nonneg fun D _ => ?_)
    exact klReal_nonneg _ _ (fun u => pr_nonneg hQ _ u) (sum_pr_eq_one hQ _) (fun u => margD_nonneg hq D u)
      (le_of_eq (sum_margD hq D)) (absCont_qDpi hq _ D)
  · rw [← hp, zero_mul]

/-- `P(X = b)` as an expectation of an indicator. -/
lemma pr_eq_expect {Ω β : Type*} [Fintype Ω] [DecidableEq β] (Q : Ω → ℝ) (X : Ω → β) (b : β) :
    pr Q X b = ∑ ω, Q ω * (if X ω = b then 1 else 0) := by
  unfold pr; rw [sum_filter]; simp only [mul_ite, mul_one, mul_zero]

/-- Row exchangeability: `n P(W_i^{(1)} = x, Z = z) = P(Z = z) c_{i,x}(z)`. -/
theorem pr_row_mul (hq : IsLaw q) (i : Fin l) (x : V i) (z : ∀ i, V i → ℕ) :
    pr (coupling n q) (fun ω => (Wc ω 0 i, Zc ω)) (x, z) * n = pr (coupling n q) Zc z * z i x := by
  have hrow : ∀ a : Fin n, pr (coupling n q) (fun ω => (Wc ω a i, Zc ω)) (x, z) =
      pr (coupling n q) (fun ω => (Wc ω 0 i, Zc ω)) (x, z) := by
    intro a
    rw [pr_eq_expect, pr_eq_expect]
    exact expect_row hq a (fun v z' => if (v i, z') = (x, z) then 1 else 0)
  have hsum : ∑ a : Fin n, pr (coupling n q) (fun ω => (Wc ω a i, Zc ω)) (x, z) =
      pr (coupling n q) Zc z * z i x := by
    simp_rw [pr_eq_expect]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum]
    by_cases hz : Zc ω = z
    · rw [if_pos hz, mul_one]
      congr 1
      have : ∑ a : Fin n, (if (Wc ω a i, Zc ω) = (x, z) then (1 : ℝ) else 0) = (hist (Wc ω) i x : ℝ) := by
        simp only [Prod.mk.injEq, hz, and_true]
        rw [sum_boole]; rfl
      rw [this, ← hz]; rfl
    · rw [if_neg hz]
      simp [Prod.mk.injEq, hz]
  rw [sum_congr rfl fun a _ => hrow a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- `H(W_i^{(1)} | Z) = E[-log(c_{i, W_i^{(1)}}/n)]`. -/
theorem cent_row_Zc (hq : IsLaw q) (i : Fin l) :
    cent (coupling n q) (fun ω => Wc ω 0 i) Zc =
      ∑ ω, coupling n q ω * -Real.log ((Zc ω i (Wc ω 0 i) : ℝ) / n) := by
  have hc := isLaw_coupling n hq
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold cent ent
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine sum_congr_supp hc _ _ fun ω hω => ?_
  have h1 := pr_pos hc (fun ω => (Wc ω 0 i, Zc ω)) hω
  have h2 := pr_pos hc Zc hω
  have hrm := pr_row_mul hq (n := n) i (Wc ω 0 i) (Zc ω)
  have e : pr (coupling n q) (fun ω => (Wc ω 0 i, Zc ω)) (Wc ω 0 i, Zc ω) =
      pr (coupling n q) Zc (Zc ω) * ((Zc ω i (Wc ω 0 i) : ℝ) / n) := by
    field_simp; linarith
  have hcpos : (0 : ℝ) < (Zc ω i (Wc ω 0 i) : ℝ) / n := by
    rw [e] at h1; exact pos_of_mul_pos_right h1 h2.le
  rw [e, Real.log_mul h2.ne' hcpos.ne']
  ring

/-- The chain rule for words: `H(X | C) = ∑_i H(X_i | X_{<i}, C)`. -/
theorem cent_chain_word {Ω γ : Type*} [Fintype Ω] [DecidableEq γ] {P : Ω → ℝ} (hP : IsLaw P)
    (X : Ω → Word V) (C : Ω → γ) :
    cent P X C = ∑ i : Fin l, cent P (fun ω => X ω i)
      (fun ω => ((fun i' : {i' : Fin l // i' < i} => X ω i'.1), C ω)) := by
  set f : ℕ → ℝ := fun k => ent P (fun ω => ((fun i' : {i' : Fin l // i'.val < k} => X ω i'.1), C ω)) with hf
  have hterm : ∀ i : Fin l, cent P (fun ω => X ω i)
      (fun ω => ((fun i' : {i' : Fin l // i' < i} => X ω i'.1), C ω)) = f (i.val + 1) - f i.val := by
    intro i
    unfold cent
    have e1 : ent P (fun ω => (X ω i, ((fun i' : {i' : Fin l // i' < i} => X ω i'.1), C ω))) = f (i.val + 1) := by
      refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨funext fun ⟨b, hb2⟩ => ?_, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb2 with hb | hb
        · exact congrFun h2 ⟨b, hb⟩
        · have : b = i := Fin.ext hb
          subst this
          exact h1
      · rintro ⟨h1, h3⟩
        refine ⟨congrFun h1 ⟨i, Nat.lt_succ_self _⟩, funext fun b => ?_, h3⟩
        exact congrFun h1 ⟨b.1, Nat.lt_succ_of_lt b.2⟩
    have e2 : ent P (fun ω => ((fun i' : {i' : Fin l // i' < i} => X ω i'.1), C ω)) = f i.val := by
      refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h3⟩
        exact ⟨funext fun b => congrFun h1 ⟨b.1, b.2⟩, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨funext fun b => congrFun h1 ⟨b.1, b.2⟩, h3⟩
    rw [e1, e2]
  rw [sum_congr rfl fun i _ => hterm i]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) l, sum_range_sub]
  have hl : f l = ent P (fun ω => (X ω, C ω)) := by
    refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext fun b => congrFun h1 ⟨b, b.2⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨funext fun b => by simp only [h1], h2⟩
  have h0 : f 0 = ent P C := by
    refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2; exact ⟨funext fun b => absurd b.2 (Nat.not_lt_zero _), h2⟩
  rw [hl, h0]; rfl

/-- `E_Z D(q_Z ‖ R_Z) = ∑_i I(V_i^{(1)}; V_{<i}^{(1)} | Z)` (l.7626-7630). -/
theorem eZ_eq_chainMI (hq : IsLaw q) (L : ℝ) : eZ n q L = chainMI n q L := by
  have hc := isLaw_coupling n hq
  unfold eZ chainMI Entropy.expect
  congr 1
  rw [expect_kl_eq hq, cent_Vp_Zc hq,
    sum_congr rfl fun i _ => expect_Vp_Zc hq (fun v z => -Real.log ((z i (v i) : ℝ) / n)),
    cent_chain_word hc (fun ω => Wc ω 0) Zc]
  unfold cminf
  rw [sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => (cent_row_Zc hq i).symm

end Main

end LeanProofs.E142.ReplicaPermutation.Replica

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy Replica


theorem lemma_6_8_b : Lemma_6_8_b := by
  intro l V _ _ n _ hl q hq L hL
  have hc := isLaw_coupling n hq
  have hQ : 0 < Real.log L := Real.log_pos hL
  have h2 : eLogW n q L - ent (coupling n q) partOf / Real.log L + cTC n q L + nKL n q L ≤ eZ n q L := by
    have := second_ineq_nats hq (n := n)
    unfold eLogW cTC nKL eZ
    unfold Entropy.expect at this ⊢
    have e : ∀ a b c d : ℝ, a / Real.log L - b / Real.log L + c / Real.log L + d / Real.log L =
        (a - b + c + d) / Real.log L := by intros; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  refine ⟨fun ω _ => absCont_qZ hq _, fun ω _ D _ => absCont_qDpi hq _ D, cTC_nonneg hq L hL,
    nKL_nonneg hq L hL, lemma_6_8_b_first l V n hl q hq L hL, by linarith, eZ_eq_chainMI hq L,
    fun s hs => ⟨fun π => wPi_bound n L s hL hs π, ?_⟩⟩
  -- `s E d(Π) ≤ E log_L (1/w_Π)`
  have hsd : s * expDefect n q ≤ eLogW n q L := by
    unfold expDefect eLogW Entropy.expect
    rw [le_div_iff₀ hQ, mul_sum, sum_mul]
    refine sum_le_sum fun ω _ => ?_
    rcases (hc.1 ω).lt_or_eq with hω | hω
    · show s * (coupling n q ω * defect (partOf ω)) * Real.log L ≤
        coupling n q ω * Real.log (1 / wPi n (partOf ω))
      have hw := wPi_pos hq hω
      have hb := (wPi_bound n L s hL hs (partOf ω))
      have hle : wPi n (partOf ω) ≤ L ^ (-(s * defect (partOf ω))) := hb.1.trans hb.2
      have hlog := Real.log_le_log hw hle
      rw [Real.log_rpow (by linarith)] at hlog
      rw [one_div, Real.log_inv]
      nlinarith [hc.1 ω]
    · rw [← hω]; simp
  have h1 := lemma_6_8_b_first l V n hl q hq L hL
  linarith

/-- **Lemma 6.8** (`lem:sec6-replica-shuffle`, l.7484-7520): (a), (b) and (c), as stated in `Lemma_6_8`. -/
theorem lemma_6_8 : Lemma_6_8 := by
  intro l V _ _ n _ hl q hq L hL
  exact ⟨lemma_6_8_a l V n hl q hq L hL, lemma_6_8_b l V n hl q hq L hL, lemma_6_8_c l V n hl q hq L hL⟩

end LeanProofs.E142.ReplicaPermutation
