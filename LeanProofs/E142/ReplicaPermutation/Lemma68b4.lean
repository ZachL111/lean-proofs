import LeanProofs.E142.ReplicaPermutation.Lemma68b3


open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {n : ℕ} [NeZero n] {q : Word V → ℝ}

section AbsCont

/-- `q_{D|π} ≪ q_D` for every partition `π` and every set `D` (l.7517). -/
lemma absCont_qDpi (hq : IsLaw q) (π : Finpartition (univ : Finset (Fin l))) (D : Finset (Fin l)) :
    AbsCont (qDpi n q π D) (margD q D) := by
  intro u hu
  have hc := isLaw_coupling n hq
  unfold qDpi pr
  refine sum_eq_zero fun ω hω => ?_
  unfold condP
  split_ifs with h
  · rcases (hc.1 ω).lt_or_eq with hpos | h0
    · exfalso
      have h1 := le_margD hq D (Vp ω)
      have hX : restrict D (Vp ω) = u := (mem_filter.1 hω).2
      rw [hX, hu] at h1
      have h2 : 0 < q (Vp ω) := q_pos_of_coupling_pos hq hpos 0
      linarith
    · rw [← h0, zero_div]
  · rfl

/-- `q_z ≪ R_z` for every histogram tuple `z` (l.7445-7449). -/
lemma absCont_qZ (hq : IsLaw q) (z : ∀ i, V i → ℕ) : AbsCont (qZ n q z) (RZ n z) := by
  intro v hv
  have hc := isLaw_coupling n hq
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold RZ at hv
  obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 hv
  have hzi : z i (v i) = 0 := by
    rw [div_eq_zero_iff] at hi
    exact_mod_cast hi.resolve_right hn
  unfold qZ pr
  refine sum_eq_zero fun ω hω => ?_
  unfold condP
  split_ifs with h
  · rcases (hc.1 ω).lt_or_eq with hpos | h0
    · exfalso
      have hV : Vp ω = v := (mem_filter.1 hω).2
      have e : hist (Wp ω) = z := (hist_Wp_eq hpos).trans h
      have hlt : 0 < hist (Wp ω) i (v i) := by
        unfold hist
        exact card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, by rw [← hV]; rfl⟩⟩
      rw [e, hzi] at hlt
      exact lt_irrefl 0 hlt
    · rw [← h0, zero_div]
  · rfl

end AbsCont

section Support

lemma iidLaw_nonneg (hq : IsLaw q) (w : Arr V n) : 0 ≤ iidLaw q w := prod_nonneg fun a _ => hq.1 _

lemma blockProd_nonneg (hq : IsLaw q) (π : Finpartition (univ : Finset (Fin l))) (v : Word V) :
    0 ≤ blockProd q π v := prod_nonneg fun D _ => margD_nonneg hq D _

variable {ω : CΩ (V := V) n}

lemma jRow_mem_jSet (hq : IsLaw q) (h : 0 < coupling n q ω) : jRow ω ∈ jSet (Wc ω) (Vp ω) :=
  mem_jSet.2 fun i => (Vp_eq_jRow h i).symm

lemma iidLaw_pos (hq : IsLaw q) (h : 0 < coupling n q ω) : 0 < iidLaw q (Wc ω) := by
  rw [← pr_coupling_Wc hq]; exact pr_pos (isLaw_coupling n hq) Wc h

lemma cntPi_pos (hq : IsLaw q) (h : 0 < coupling n q ω) : (0 : ℝ) < cntPi (Wc ω) (Vp ω) (partOf ω) := by
  have hpos : 0 < cntPi (Wc ω) (Vp ω) (partOf ω) := by
    unfold cntPi
    exact card_pos.2 ⟨jRow ω, mem_filter.2 ⟨jRow_mem_jSet hq h, rfl⟩⟩
  exact_mod_cast hpos

lemma cProd_pos (hq : IsLaw q) (h : 0 < coupling n q ω) : 0 < cProd (Wc ω) (Vp ω) := by
  unfold cProd
  refine prod_pos fun i _ => ?_
  unfold hist
  exact_mod_cast card_pos.2 ⟨jRow ω i, mem_filter.2 ⟨mem_univ _, (Vp_eq_jRow h i).symm⟩⟩

lemma descFactorial_pos (hq : IsLaw q) (h : 0 < coupling n q ω) :
    (0 : ℝ) < (n.descFactorial (partOf ω).parts.card : ℝ) := by
  have := card_partTuples (n := n) (partOf ω)
  have hpos : 0 < (univ.filter fun J : Fin l → Fin n => partOfTuple J = partOf ω).card :=
    card_pos.2 ⟨jRow ω, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  rw [this] at hpos
  exact_mod_cast hpos

lemma blockProd_pos (hq : IsLaw q) (h : 0 < coupling n q ω) : 0 < blockProd q (partOf ω) (Vp ω) := by
  unfold blockProd
  refine prod_pos fun D _ => lt_of_lt_of_le ?_ (le_margD hq D (Vp ω))
  exact q_pos_of_coupling_pos hq h 0

lemma qZ_pos (hq : IsLaw q) (h : 0 < coupling n q ω) : 0 < qZ n q (Zc ω) (Vp ω) := by
  have hp := pr_pos (isLaw_coupling n hq) (fun ω => (Wc ω, Vp ω)) h
  rw [pr_WV_eq hq h] at hp
  exact pos_of_mul_pos_right hp (iidLaw_nonneg hq _)

lemma wPi_pos (hq : IsLaw q) (h : 0 < coupling n q ω) : 0 < wPi n (partOf ω) := by
  unfold wPi
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact div_pos (descFactorial_pos hq h) (pow_pos hn l)

end Support

/-- `C_TC + N_KL = E[-log R_Π(V')] - H(V' | Π)`, in nats (l.7688-7691). -/
theorem cn_eq (hq : IsLaw q) :
    (∑ π ∈ univ.image (partOf (V := V) (n := n)), pr (coupling n q) partOf π *
        (∑ D ∈ π.parts, ent (condP (coupling n q) partOf π) (fun ω => restrict D (Vp ω)) -
          ent (condP (coupling n q) partOf π) Vp)) +
      (∑ π ∈ univ.image (partOf (V := V) (n := n)), pr (coupling n q) partOf π *
        ∑ D ∈ π.parts, klReal (qDpi n q π D) (margD q D)) =
      ∑ ω, coupling n q ω * ∑ D ∈ (partOf ω).parts, -Real.log (margD q D (restrict D (Vp ω))) -
        cent (coupling n q) Vp partOf := by
  have hc := isLaw_coupling n hq
  rw [← sum_add_distrib]
  have hterm : ∀ π : Finpartition (univ : Finset (Fin l)),
      pr (coupling n q) partOf π *
        (∑ D ∈ π.parts, ent (condP (coupling n q) partOf π) (fun ω => restrict D (Vp ω)) -
          ent (condP (coupling n q) partOf π) Vp) +
      pr (coupling n q) partOf π * ∑ D ∈ π.parts, klReal (qDpi n q π D) (margD q D) =
      pr (coupling n q) partOf π * ∑ ω, condP (coupling n q) partOf π ω *
          (∑ D ∈ π.parts, -Real.log (margD q D (restrict D (Vp ω)))) -
        pr (coupling n q) partOf π * ent (condP (coupling n q) partOf π) Vp := by
    intro π
    have hD : ∀ D ∈ π.parts, ent (condP (coupling n q) partOf π) (fun ω => restrict D (Vp ω)) +
        klReal (qDpi n q π D) (margD q D) =
        ∑ ω, condP (coupling n q) partOf π ω * -Real.log (margD q D (restrict D (Vp ω))) := by
      intro D _
      rw [qDpi, ent_add_klReal _ _ _ (absCont_qDpi hq π D)]
      exact sum_pr_mul_eq _ (fun u => -Real.log (margD q D u))
    have e : ∑ D ∈ π.parts, ent (condP (coupling n q) partOf π) (fun ω => restrict D (Vp ω)) +
        ∑ D ∈ π.parts, klReal (qDpi n q π D) (margD q D) =
        ∑ ω, condP (coupling n q) partOf π ω *
          (∑ D ∈ π.parts, -Real.log (margD q D (restrict D (Vp ω)))) := by
      rw [← sum_add_distrib, sum_congr rfl hD, sum_comm]
      simp_rw [mul_sum]
    rw [← e]; ring
  rw [sum_congr rfl fun π _ => hterm π, sum_sub_distrib,
    sum_pr_mul_condP hc partOf (fun ω π => ∑ D ∈ π.parts, -Real.log (margD q D (restrict D (Vp ω)))),
    sum_pr_ent_condP hc Vp partOf]


theorem second_ineq_nats (hq : IsLaw q) :
    Entropy.expect (coupling n q) (fun ω => Real.log (1 / wPi n (partOf ω))) - ent (coupling n q) partOf +
      ((∑ π ∈ univ.image (partOf (V := V) (n := n)), pr (coupling n q) partOf π *
        (∑ D ∈ π.parts, ent (condP (coupling n q) partOf π) (fun ω => restrict D (Vp ω)) -
          ent (condP (coupling n q) partOf π) Vp)) +
      (∑ π ∈ univ.image (partOf (V := V) (n := n)), pr (coupling n q) partOf π *
        ∑ D ∈ π.parts, klReal (qDpi n q π D) (margD q D))) ≤
      ∑ ω, coupling n q ω * klReal (qZ n q (Zc ω)) (RZ n (Zc ω)) := by
  have hc := isLaw_coupling n hq
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [cn_eq hq]

  have hkl : ∑ ω, coupling n q ω * klReal (qZ n q (Zc ω)) (RZ n (Zc ω)) =
      ∑ ω, coupling n q ω * Real.log (qZ n q (Zc ω) (Vp ω) / RZ n (Zc ω) (Vp ω)) := by
    unfold klReal qZ
    exact tower_condP hc Vp Zc (fun v z => Real.log (pr (condP (coupling n q) Zc z) Vp v / RZ n z v))
  -- entropies
  set X3 : CΩ (V := V) n → (Arr V n × Word V) × Finpartition (univ : Finset (Fin l)) :=
    fun ω => ((Wc ω, Vp ω), partOf ω) with hX3
  set Y : CΩ (V := V) n → Word V × Finpartition (univ : Finset (Fin l)) := fun ω => (Vp ω, partOf ω) with hYdef
  have hY : ent (coupling n q) Y = ent (coupling n q) X3 - cent (coupling n q) Wc Y := by
    unfold cent
    have : ent (coupling n q) (fun ω => (Wc ω, Y ω)) = ent (coupling n q) X3 :=
      ent_congr hc _ _ fun ω₁ ω₂ => by
        simp only [hX3, hYdef, Prod.mk.injEq]; tauto
    rw [this]; ring
  have hcVP : cent (coupling n q) Vp partOf = ent (coupling n q) Y - ent (coupling n q) partOf := rfl
  -- the Gibbs kernel
  set h : Arr V n → Word V × Finpartition (univ : Finset (Fin l)) → ℝ := fun w y =>
    iidLaw q w * (cntPi w y.1 y.2 : ℝ) / ((n.descFactorial y.2.parts.card : ℝ) * blockProd q y.2 y.1) with hh
  have hG : cent (coupling n q) Wc Y ≤ ∑ ω, coupling n q ω * -Real.log (h (Wc ω) (Y ω)) := by
    refine cent_le_cgibbs hc Wc Y h (fun w y => ?_) (fun ω hω => ?_) (fun y => ?_)
    · exact div_nonneg (mul_nonneg (iidLaw_nonneg hq w) (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (blockProd_nonneg hq _ _))
    · exact div_pos (mul_pos (iidLaw_pos hq hω) (cntPi_pos hq hω))
        (mul_pos (descFactorial_pos hq hω) (blockProd_pos hq hω))
    · simp only [hh]
      rw [← sum_div, sum_iid_cntPi hq y.1 y.2]
      exact div_self_le_one _
  -- the pointwise identity
  have hpt : ∀ ω, 0 < coupling n q ω →
      (Real.log (1 / wPi n (partOf ω)) + ∑ D ∈ (partOf ω).parts, -Real.log (margD q D (restrict D (Vp ω)))) -
        -Real.log (pr (coupling n q) X3 (X3 ω)) + -Real.log (h (Wc ω) (Y ω)) =
      Real.log (qZ n q (Zc ω) (Vp ω) / RZ n (Zc ω) (Vp ω)) := by
    intro ω hω
    have ha := iidLaw_pos hq hω
    have hb := qZ_pos hq hω
    have hcnt := cntPi_pos hq hω
    have hC := cProd_pos hq hω
    have hN := descFactorial_pos hq hω
    have hR := blockProd_pos hq hω
    have hX : pr (coupling n q) X3 (X3 ω) =
        iidLaw q (Wc ω) * qZ n q (Zc ω) (Vp ω) * cntPi (Wc ω) (Vp ω) (partOf ω) / cProd (Wc ω) (Vp ω) := by
      have e1 := pr_wvPi_mul hq (Wc ω) (Vp ω) (partOf ω)
      rw [pr_WV_eq hq hω] at e1
      rw [eq_div_iff hC.ne']
      exact e1
    have hRZ : RZ n (Zc ω) (Vp ω) = cProd (Wc ω) (Vp ω) / (n : ℝ) ^ l := by
      unfold RZ cProd
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      rfl
    have hlogR : ∑ D ∈ (partOf ω).parts, -Real.log (margD q D (restrict D (Vp ω))) =
        -Real.log (blockProd q (partOf ω) (Vp ω)) := by
      unfold blockProd
      rw [Real.log_prod fun D _ => (lt_of_lt_of_le (q_pos_of_coupling_pos hq hω 0)
        (le_margD hq D (Vp ω))).ne', sum_neg_distrib]
    rw [hlogR, hX, hRZ]
    simp only [hh, hYdef, wPi]
    have hpow : (0 : ℝ) < (n : ℝ) ^ l := pow_pos hn l
    rw [one_div, Real.log_inv, Real.log_div hN.ne' hpow.ne',
      Real.log_div (mul_pos (mul_pos ha hb) hcnt).ne' hC.ne',
      Real.log_mul (mul_pos ha hb).ne' hcnt.ne', Real.log_mul ha.ne' hb.ne',
      Real.log_div (mul_pos ha hcnt).ne' (mul_pos hN hR).ne', Real.log_mul ha.ne' hcnt.ne',
      Real.log_mul hN.ne' hR.ne', Real.log_div hb.ne' (div_pos hC hpow).ne', Real.log_div hC.ne' hpow.ne']
    ring
  have hsum := sum_congr_supp hc _ _ hpt
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at hsum
  have hentX : ent (coupling n q) X3 = ∑ ω, coupling n q ω * -Real.log (pr (coupling n q) X3 (X3 ω)) := rfl
  unfold Entropy.expect
  rw [hcVP, hkl]
  linarith [hY, hG, hsum, hentX]

end LeanProofs.E142.ReplicaPermutation.Replica
