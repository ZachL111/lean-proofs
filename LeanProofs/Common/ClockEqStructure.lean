import LeanProofs.Common.ClockEqExtract

/-!
# Equality in the first-tick bound (`graph-hunt-2/one-tick`, Theorem 1; `small-state-words`, Lemma 2)

`substochastic_firstTick_eq`: if `Q ≥ 0`, `t ≥ 0`, `Σ_j Q_ij + t_i = 1` for every `i`, `L > d` and
`(Q^{L-1} t)_v = B_d`, then `L = d + 1` and, in the order `σ` of the extremal chain (`σ 0 = v`),
`Q(σ i, σ j) = [j = i]/(d+1) + [j = i+1] d/(d+1)` and `t(σ i) = [i = d-1] d/(d+1)`.

`substochastic_firstTick_eq_law`: the same for an initial law `μ` with `Σ_i μ_i (Q^{L-1} t)_i = B_d`, and then
`μ` is the point mass at `σ 0`.

The steps follow the last paragraph of the paper's proof of Theorem 1: the last state of the extremal chain
returns only by a self-loop, so `L = d + 1`; a transition back along the chain would give a return longer
than one; a transition skipping a state, or an early exit, would give a shorter positive chain.
-/

namespace LeanProofs

open Polynomial Finset Matrix

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

lemma hitCoef_succ_ge (hQ : ∀ i j, 0 ≤ Q i j) {y : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i) (S : Finset (Fin d))
    (a b : Fin d) (n : ℕ) : rMat S Q a b * hitCoef Q S y b n ≤ hitCoef Q S y a (n + 1) := by
  unfold hitCoef
  rw [pow_succ_mulVec_apply]
  exact Finset.single_le_sum (f := fun j => rMat S Q a j * ((rMat S Q) ^ n *ᵥ rVec S y) j)
    (fun j _ => mul_nonneg (rMat_nonneg hQ S a j) (hitCoef_nonneg hQ hy S j n)) (Finset.mem_univ b)

lemma hitCoef_eq_zero_of_closed (hQ : ∀ i j, 0 ≤ Q i j) {y : Fin d → ℝ} (S : Finset (Fin d))
    (U : Set (Fin d)) (hU : ∀ a ∈ U, ∀ b, 0 < Q a b → b ∈ U) (hy : ∀ a ∈ U, y a = 0) :
    ∀ n, ∀ a ∈ U, hitCoef Q S y a n = 0 := by
  intro n
  induction n with
  | zero => intro a ha; simp [hitCoef, rVec, hy a ha]
  | succ n ih =>
    intro a ha
    unfold hitCoef at ih ⊢
    rw [pow_succ_mulVec_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : 0 < Q a b
    · rw [ih b (hU a ha b hb), mul_zero]
    · have : Q a b = 0 := le_antisymm (not_lt.1 hb) (hQ a b)
      simp [rMat, this]

/-- **Equality in the first-tick bound.** -/
theorem substochastic_firstTick_eq (hQ : ∀ i j, 0 ≤ Q i j) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hc : ∀ i, ∑ j, Q i j + t i = 1) (v : Fin d) {L : ℕ} (hL : d < L)
    (heq : (Q ^ (L - 1) *ᵥ t) v = clockBd d) :
    L = d + 1 ∧ ∃ (σ : Equiv.Perm (Fin d)) (h0 : 0 < d), σ ⟨0, h0⟩ = v ∧
      (∀ i j : Fin d, Q (σ i) (σ j) = (if j = i then 1 / ((d : ℝ) + 1) else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then (d : ℝ) / ((d : ℝ) + 1) else 0)) ∧
      (∀ i : Fin d, t (σ i) = if (i : ℕ) = d - 1 then (d : ℝ) / ((d : ℝ) + 1) else 0) := by
  have hd : 0 < d := by have := v.2; omega
  obtain ⟨⟨ch, hhead, hnd, hlen, hpos, hsites⟩, hcompl⟩ :=
    extremal_chain hQ ht (fun i => (hc i).le) v hL heq
  set r : ℝ := 1 / ((d : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- the chain as a map `Fin d → Fin d`
  set e : Fin d → Fin d := fun i => ch[(i : ℕ)]'(by rw [hlen]; exact i.2) with he
  have he_inj : Function.Injective e := by
    intro i j hij
    exact Fin.ext ((hnd.getElem_inj_iff).1 hij)
  have he_surj : Function.Surjective e := Finite.injective_iff_surjective.1 he_inj
  have he0 : e ⟨0, hd⟩ = v := by
    simp only [he]
    cases ch with
    | nil => simp at hlen; omega
    | cons x rest => simpa using hhead
  -- the allowed sets along the chain
  set Sset : Fin d → Finset (Fin d) := fun i => Finset.univ \ (ch.take i).toFinset with hSset
  have hmemS : ∀ i j : Fin d, e j ∈ Sset i ↔ (i : ℕ) ≤ j := by
    intro i j
    simp only [hSset, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_take_iff_getElem, not_exists, not_lt]
    constructor
    · intro h
      by_contra hlt; push Not at hlt
      exact h j (by rw [hlen]; omega) rfl
    · intro h k hk hkj
      have : k = j := (hnd.getElem_inj_iff).1 hkj
      omega
  have hmemS' : ∀ i j : Fin d, e j ∈ (Sset i).erase (e i) ↔ (i : ℕ) < j := by
    intro i j
    rw [Finset.mem_erase, hmemS]
    constructor
    · rintro ⟨hne, hle⟩
      exact lt_of_le_of_ne hle (fun h => hne (congrArg e (Fin.ext h.symm)))
    · intro h; exact ⟨fun h' => by have := he_inj h'; omega, h.le⟩
  have hsiteF : ∀ i : Fin d, firstRet Q (Sset i) (e i) L = C r * X ^ (L - d) := by
    intro i
    have hi : (i : ℕ) < (chainSites Q L Finset.univ ch).length := by rw [chainSites_length, hlen]; exact i.2
    have h1 := hsites _ (List.getElem_mem hi)
    rw [chainSites_getElem_F L Finset.univ ch i (by rw [hlen]; exact i.2)] at h1
    exact h1
  -- the coefficients of a first-return polynomial
  have hfr_coeff : ∀ (S : Finset (Fin d)) (x : Fin d) (K j : ℕ), j ≤ K →
      (firstRet Q S x K).coeff (j + 1) = if j = 0 then Q x x else
        ∑ w ∈ S.erase x, Q x w * hitCoef Q (S.erase x) (colV Q x) w (j - 1) := by
    intro S x K j hj
    exact stepLike_coeff _ _ _ _ K j hj
  -- Step 1: `L = d + 1`
  set ilast : Fin d := ⟨d - 1, by omega⟩ with hilast
  have hlast_empty : (Sset ilast).erase (e ilast) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨j, rfl⟩ := he_surj y
    rw [hmemS'] at hy
    have := j.2; simp only [hilast] at hy; omega
  have hlastF : firstRet Q (Sset ilast) (e ilast) L = C (Q (e ilast) (e ilast)) * X := by
    simp only [firstRet, hlast_empty, Finset.sum_empty, add_zero]
  have hLd : L = d + 1 := by
    have h := hsiteF ilast
    rw [hlastF] at h
    have hc1 := congrArg (fun P : Polynomial ℝ => P.coeff (L - d)) h
    simp only [coeff_C_mul, coeff_X, coeff_X_pow, if_pos rfl, mul_one] at hc1
    by_contra hne
    have : L - d ≠ 1 := by omega
    rw [if_neg (Ne.symm this), mul_zero] at hc1
    simp only [↓reduceIte, mul_one] at hc1
    linarith
  subst hLd
  have hsiteF' : ∀ i : Fin d, firstRet Q (Sset i) (e i) (d + 1) = C r * X := by
    intro i; rw [hsiteF i, show d + 1 - d = 1 by omega, pow_one]
  -- Step 2: the diagonal
  have hdiag : ∀ i : Fin d, Q (e i) (e i) = r := by
    intro i
    have h := hfr_coeff (Sset i) (e i) (d + 1) 0 (by omega)
    rw [hsiteF' i, if_pos rfl] at h
    simpa using h.symm
  have hret0 : ∀ i : Fin d, ∀ j, 1 ≤ j → j ≤ d + 1 →
      ∑ w ∈ (Sset i).erase (e i), Q (e i) w * hitCoef Q ((Sset i).erase (e i)) (colV Q (e i)) w (j - 1) = 0 := by
    intro i j hj1 hjK
    have h := hfr_coeff (Sset i) (e i) (d + 1) j hjK
    rw [hsiteF' i, if_neg (by omega)] at h
    rw [← h, coeff_C_mul, coeff_X, if_neg (by omega), mul_zero]
  -- positivity along the chain
  have hstep : ∀ (l : ℕ) (hl : l + 1 < d), 0 < Q (e ⟨l, by omega⟩) (e ⟨l + 1, hl⟩) := by
    intro l hl
    have := (List.isChain_iff_getElem.1 hpos.1) l (by rw [hlen]; exact hl)
    exact this
  -- Step 3: no transition back along the chain
  have hback : ∀ i k : Fin d, (i : ℕ) < k → Q (e k) (e i) = 0 := by
    intro i k hik
    by_contra hne
    have hQpos : 0 < Q (e k) (e i) := lt_of_le_of_ne (hQ _ _) (Ne.symm hne)
    set S' := (Sset i).erase (e i)
    have hy : ∀ z, 0 ≤ colV Q (e i) z := fun z => hQ z (e i)
    have hclaim : ∀ n, (hn : n ≤ (k : ℕ) - (i + 1)) →
        0 < hitCoef Q S' (colV Q (e i)) (e ⟨(k : ℕ) - n, by omega⟩) n := by
      intro n
      induction n with
      | zero =>
        intro _
        have hk : e ⟨(k : ℕ) - 0, by omega⟩ = e k := congrArg e (Fin.ext (by simp))
        rw [hk]
        have hkS : e k ∈ S' := (hmemS' i k).2 hik
        simp [hitCoef, rVec, hkS, colV, hQpos]
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hge := hitCoef_succ_ge hQ hy S' (e ⟨(k : ℕ) - (n + 1), by omega⟩)
          (e ⟨(k : ℕ) - n, by omega⟩) n
        have hrm : rMat S' Q (e ⟨(k : ℕ) - (n + 1), by omega⟩) (e ⟨(k : ℕ) - n, by omega⟩) =
            Q (e ⟨(k : ℕ) - (n + 1), by omega⟩) (e ⟨(k : ℕ) - n, by omega⟩) := by
          refine rMat_apply_of_mem Q ((hmemS' i _).2 ?_) ((hmemS' i _).2 ?_) <;> simp <;> omega
        have hq := hstep ((k : ℕ) - (n + 1)) (by omega)
        have heq' : (⟨(k : ℕ) - (n + 1) + 1, by omega⟩ : Fin d) = ⟨(k : ℕ) - n, by omega⟩ := by
          ext; simp; omega
        rw [heq'] at hq
        rw [hrm] at hge
        exact lt_of_lt_of_le (mul_pos hq ih') hge
    have h1 := hclaim ((k : ℕ) - (i + 1)) le_rfl
    have hidx : (⟨(k : ℕ) - ((k : ℕ) - (i + 1)), by omega⟩ : Fin d) = ⟨(i : ℕ) + 1, by omega⟩ := by
      ext; simp; omega
    rw [hidx] at h1
    have h0 := hret0 i ((k : ℕ) - i) (by omega) (by omega)
    have hw : e ⟨(i : ℕ) + 1, by omega⟩ ∈ S' := (hmemS' i _).2 (by simp)
    have hpos' : 0 < Q (e i) (e ⟨(i : ℕ) + 1, by omega⟩) *
        hitCoef Q S' (colV Q (e i)) (e ⟨(i : ℕ) + 1, by omega⟩) ((k : ℕ) - i - 1) := by
      have := hstep i (by omega)
      have hii : (⟨(i : ℕ), by omega⟩ : Fin d) = i := Fin.ext rfl
      rw [hii] at this
      rw [show (k : ℕ) - i - 1 = (k : ℕ) - (i + 1) by omega]
      exact mul_pos this h1
    have := Finset.single_le_sum (f := fun w => Q (e i) w * hitCoef Q S' (colV Q (e i)) w ((k : ℕ) - i - 1))
      (fun w _ => mul_nonneg (hQ _ _) (hitCoef_nonneg hQ hy S' w _)) hw
    linarith
  -- Step 4: every site of every chain has return mass `r < 1`
  have hfr_any : ∀ (S : Finset (Fin d)) (x : Fin d), x ∈ S → firstRet Q S x (d + 1) = C (Q x x) * X := by
    intro S x hxS
    obtain ⟨m, rfl⟩ := he_surj x
    unfold firstRet
    rw [Finset.sum_eq_zero, add_zero]
    intro w hw
    by_cases hQw : Q (e m) w = 0
    · simp [hQw]
    obtain ⟨b, rfl⟩ := he_surj w
    have hbm : (m : ℕ) < b := by
      have hne : b ≠ m := fun h => (Finset.mem_erase.1 hw).1 (by rw [h])
      by_contra hle; push Not at hle
      exact hQw (hback b m (lt_of_le_of_ne hle (fun h => hne (Fin.ext h))))
    have hzero : hitPoly Q (S.erase (e m)) (colV Q (e m)) (e b) (d + 1) = 0 := by
      ext n
      rw [hitPoly_coeff, coeff_zero]
      split_ifs
      · refine hitCoef_eq_zero_of_closed hQ _ {z | ∃ b' : Fin d, (m : ℕ) < b' ∧ z = e b'} ?_ ?_ _ _
          ⟨b, hbm, rfl⟩
        · rintro z ⟨b', hb', rfl⟩ w' hw'
          obtain ⟨c, rfl⟩ := he_surj w'
          refine ⟨c, ?_, rfl⟩
          by_contra hle; push Not at hle
          exact absurd (hback c b' (by omega)) hw'.ne'
        · rintro z ⟨b', hb', rfl⟩
          exact hback m b' hb'
      · rfl
    rw [hzero, mul_zero]
  have hdiag_all : ∀ x : Fin d, Q x x = r := fun x => by obtain ⟨m, rfl⟩ := he_surj x; exact hdiag m
  have hsites_lt : ∀ ch' : List (Fin d), ch'.Nodup → ∀ σ ∈ chainSites Q (d + 1) Finset.univ ch', σ.q < 1 := by
    intro ch' hnd' σ hσ
    obtain ⟨S', x, -, hxS, rfl⟩ := chainSites_mem (Q := Q) (d + 1) Finset.univ ch' hnd'
      (fun x _ => Finset.mem_univ x) σ hσ
    show (firstRet Q S' x (d + 1)).eval 1 < 1
    rw [hfr_any S' x hxS]
    simp [hdiag_all x, hr1]
  -- Step 5: no skipping transition and no early exit
  have hskip : ∀ i k : Fin d, (i : ℕ) + 1 < k → Q (e i) (e k) = 0 := by
    intro i k hik
    by_contra hne
    have hQpos : 0 < Q (e i) (e k) := lt_of_le_of_ne (hQ _ _) (Ne.symm hne)
    set ch' := ch.take ((i : ℕ) + 1) ++ ch.drop k with hch'
    have hsub : List.Sublist ch' ch := by
      have := (List.drop_sublist_drop_left ch (show (i : ℕ) + 1 ≤ k by omega)).append_left
        (ch.take ((i : ℕ) + 1))
      rwa [List.take_append_drop] at this
    have hlen' : ch'.length < d := by
      simp only [hch', List.length_append, List.length_take, List.length_drop, hlen]
      have := k.2; omega
    have hhead' : ch'.head? = some v := by
      rw [hch', List.head?_append, List.head?_take, if_neg (by omega), hhead]; rfl
    have hlast_take : (ch.take ((i : ℕ) + 1)).getLast? = some (e i) := by
      rw [List.getLast?_take, if_neg (by omega)]
      simp [List.getElem?_eq_getElem (show (i : ℕ) < ch.length by rw [hlen]; exact i.2), he]
    have hpos' : ChainPos Q t ch' := by
      refine ⟨List.isChain_append.2 ⟨hpos.1.take _, hpos.1.drop _, ?_⟩, ?_⟩
      · intro x hx y hy
        rw [hlast_take] at hx
        rw [List.head?_drop, List.getElem?_eq_getElem (show (k : ℕ) < ch.length by rw [hlen]; exact k.2)] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        subst hx; subst hy
        exact hQpos
      · obtain ⟨x, hx, htx⟩ := hpos.2
        refine ⟨x, ?_, htx⟩
        rw [hch', List.getLast?_append, List.getLast?_drop, if_neg (by rw [hlen]; have := k.2; omega), hx]
        rfl
    have := hcompl ch' hhead' (hnd.sublist hsub) hpos' (hsites_lt ch' (hnd.sublist hsub))
    omega
  have hearly : ∀ i : Fin d, (i : ℕ) + 1 < d → t (e i) = 0 := by
    intro i hi
    by_contra hne
    have htpos : 0 < t (e i) := lt_of_le_of_ne (ht _) (Ne.symm hne)
    set ch' := ch.take ((i : ℕ) + 1) with hch'
    have hsub : List.Sublist ch' ch := List.take_sublist _ _
    have hhead' : ch'.head? = some v := by rw [hch', List.head?_take, if_neg (by omega), hhead]
    have hpos' : ChainPos Q t ch' := by
      refine ⟨hpos.1.take _, e i, ?_, htpos⟩
      rw [hch', List.getLast?_take, if_neg (by omega)]
      simp [List.getElem?_eq_getElem (show (i : ℕ) < ch.length by rw [hlen]; exact i.2), he]
    have := hcompl ch' hhead' (hnd.sublist hsub) hpos' (hsites_lt ch' (hnd.sublist hsub))
    simp only [hch', List.length_take, hlen] at this
    omega
  -- Step 6: the row sums
  set σ : Equiv.Perm (Fin d) := Equiv.ofBijective e ⟨he_inj, he_surj⟩ with hσ
  have hσe : ∀ i, σ i = e i := fun i => rfl
  have hrow : ∀ i : Fin d, ∑ j : Fin d, Q (e i) (e j) + t (e i) = 1 := by
    intro i
    have := hc (e i)
    rwa [← Equiv.sum_comp σ] at this
  have hzero_off : ∀ i j : Fin d, j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → Q (e i) (e j) = 0 := by
    intro i j hji hji'
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · exact hback j i h
    · exact absurd (Fin.ext h) hji
    · exact hskip i j (by omega)
  have hnext : ∀ i : Fin d, ∀ hi : (i : ℕ) + 1 < d, Q (e i) (e ⟨(i : ℕ) + 1, hi⟩) = (d : ℝ) / ((d : ℝ) + 1) := by
    intro i hi
    have h := hrow i
    rw [Finset.sum_eq_add i ⟨(i : ℕ) + 1, hi⟩ (fun h => by
        have := congrArg Fin.val h; simp at this)
      (fun c _ hc => hzero_off i c hc.1 (fun h => hc.2 (Fin.ext h)))
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      hdiag i, hearly i hi] at h
    rw [hr] at h
    field_simp
    have : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp at h
    linarith
  have hlast_t : t (e ilast) = (d : ℝ) / ((d : ℝ) + 1) := by
    have h := hrow ilast
    rw [Finset.sum_eq_single ilast (fun c _ hc => hzero_off ilast c hc (by
        have := c.2; simp only [hilast]; omega)) (fun h => absurd (Finset.mem_univ _) h),
      hdiag ilast] at h
    rw [hr] at h
    have : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    field_simp at h
    linarith
  refine ⟨rfl, σ, hd, he0, ?_, ?_⟩
  · intro i j
    rw [hσe, hσe]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_neg (by omega), add_zero, hdiag]
    · rw [if_neg hji, zero_add]
      by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
      · rw [if_pos hj1]
        have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hj1
        rw [hj]
        exact hnext i (by omega)
      · rw [if_neg hj1]; exact hzero_off i j hji hj1
  · intro i
    rw [hσe]
    by_cases hi : (i : ℕ) = d - 1
    · rw [if_pos hi]
      have : i = ilast := Fin.ext (by simp [hilast, hi])
      subst this; exact hlast_t
    · rw [if_neg hi]; exact hearly i (by have := i.2; omega)

/-- Only one starting state attains the bound. -/
theorem substochastic_firstTick_eq_unique (hQ : ∀ i j, 0 ≤ Q i j) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hc : ∀ i, ∑ j, Q i j + t i = 1) {L : ℕ} (hL : d < L) {u v : Fin d}
    (hu : (Q ^ (L - 1) *ᵥ t) u = clockBd d) (hv : (Q ^ (L - 1) *ᵥ t) v = clockBd d) : u = v := by
  obtain ⟨-, σ, h0, hσ0, hQσ, -⟩ := substochastic_firstTick_eq hQ ht hc v hL hv
  obtain ⟨-, σ', h0', hσ'0, hQσ', -⟩ := substochastic_firstTick_eq hQ ht hc u hL hu
  have hdpos : (0 : ℝ) < (d : ℝ) / ((d : ℝ) + 1) := by
    have : (0 : ℝ) < d := by exact_mod_cast h0
    positivity
  have hmono : ∀ x y : Fin d, 0 < Q x y → ((σ.symm x : Fin d) : ℕ) ≤ (σ.symm y : Fin d) := by
    intro x y hxy
    have h := hQσ (σ.symm x) (σ.symm y)
    simp only [Equiv.apply_symm_apply] at h
    rw [h] at hxy
    by_contra hlt; push Not at hlt
    rw [if_neg (fun h => by rw [h] at hlt; omega), if_neg (by omega), add_zero] at hxy
    exact lt_irrefl _ hxy
  have hchain : ∀ n (hn : n < d), ((σ.symm u : Fin d) : ℕ) ≤ (σ.symm (σ' ⟨n, hn⟩) : Fin d) := by
    intro n
    induction n with
    | zero => intro hn; rw [← hσ'0]
    | succ n ih =>
      intro hn
      refine (ih (by omega)).trans (hmono _ _ ?_)
      have h := hQσ' ⟨n, by omega⟩ ⟨n + 1, hn⟩
      rw [h, if_neg (fun h => by have := congrArg Fin.val h; simp at this), if_pos rfl, zero_add]
      exact hdpos
  obtain ⟨m, hm⟩ := σ'.surjective v
  have h1 := hchain m m.2
  have hm' : σ' ⟨(m : ℕ), m.2⟩ = v := by rw [← hm]
  rw [hm', ← hσ0, Equiv.symm_apply_apply] at h1
  have hu0 : σ.symm u = ⟨0, h0⟩ := Fin.ext (by simp only at h1 ⊢; omega)
  rw [← hσ0, ← hu0, Equiv.apply_symm_apply]

/-- **Equality in the first-tick bound, with an initial law.** -/
theorem substochastic_firstTick_eq_law (hQ : ∀ i j, 0 ≤ Q i j) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hc : ∀ i, ∑ j, Q i j + t i = 1) (μ : Fin d → ℝ) (hμ : μ ∈ stdSimplex ℝ (Fin d)) {L : ℕ} (hL : d < L)
    (heq : ∑ i, μ i * (Q ^ (L - 1) *ᵥ t) i = clockBd d) :
    L = d + 1 ∧ ∃ (σ : Equiv.Perm (Fin d)) (h0 : 0 < d), μ = Pi.single (σ ⟨0, h0⟩) 1 ∧
      (∀ i j : Fin d, Q (σ i) (σ j) = (if j = i then 1 / ((d : ℝ) + 1) else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then (d : ℝ) / ((d : ℝ) + 1) else 0)) ∧
      (∀ i : Fin d, t (σ i) = if (i : ℕ) = d - 1 then (d : ℝ) / ((d : ℝ) + 1) else 0) := by
  have hle : ∀ i, (Q ^ (L - 1) *ᵥ t) i ≤ clockBd d := fun i =>
    substochastic_firstTick_le hQ ht (fun k => (hc k).le) i hL
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), μ i * (clockBd d - (Q ^ (L - 1) *ᵥ t) i) = 0 := by
    have hsum : ∑ i, μ i * (clockBd d - (Q ^ (L - 1) *ᵥ t) i) = 0 := by
      have : ∑ i, μ i * (clockBd d - (Q ^ (L - 1) *ᵥ t) i) =
          (∑ i, μ i) * clockBd d - ∑ i, μ i * (Q ^ (L - 1) *ᵥ t) i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hμ.2, heq]; ring
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hμ.1 i) (by linarith [hle i])).1 hsum
  have hattain : ∀ i, 0 < μ i → (Q ^ (L - 1) *ᵥ t) i = clockBd d := by
    intro i hi
    rcases mul_eq_zero.1 (hterm i (Finset.mem_univ i)) with h | h
    · exact absurd h hi.ne'
    · linarith
  obtain ⟨i0, hi0⟩ : ∃ i0, 0 < μ i0 := by
    by_contra hno; push Not at hno
    have : ∑ i, μ i ≤ 0 := Finset.sum_nonpos fun i _ => hno i
    linarith [hμ.2]
  obtain ⟨hLd, σ, h0, hσ0, hQσ, htσ⟩ := substochastic_firstTick_eq hQ ht hc i0 hL (hattain i0 hi0)
  refine ⟨hLd, σ, h0, ?_, hQσ, htσ⟩
  rw [hσ0]
  have hzero : ∀ i, i ≠ i0 → μ i = 0 := by
    intro i hne
    by_contra hμi
    have hpos : 0 < μ i := lt_of_le_of_ne (hμ.1 i) (Ne.symm hμi)
    exact hne (substochastic_firstTick_eq_unique hQ ht hc hL (hattain i hpos) (hattain i0 hi0))
  funext i
  by_cases hi : i = i0
  · subst hi
    rw [Pi.single_eq_same]
    have := hμ.2
    rw [Finset.sum_eq_single i (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ _) h)] at this
    exact this
  · rw [Pi.single_eq_of_ne hi]; exact hzero i hi

end LeanProofs
