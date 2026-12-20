import LeanProofs.Common.ClockErasureEq
import LeanProofs.Common.ClockLemma2Eq

/-!
# Extremal atoms (equality case of `graph-hunt-2/one-tick`, Theorem 1, first half)

If `(Q^{L-1} t)_v = B_d` for a substochastic pair `(Q, t)` on `d` states and `L > d`, then in the atom
decomposition of `hit_atoms` (allowed set: all states, horizon `K = L`):

* `extremal_chain`: some atom of positive weight has a chain of all `d` states starting at `v`, positive
  along the chain (`ChainPos`), and every site of it has first-return polynomial `(1/(d+1)) X^{L-d}`
  (equality case of Lemma 2, `compound_coeff_eq`);
* every chain from `v` that is positive along itself and whose sites have return mass below one has length
  `d` (completeness plus the strict monotonicity of `B_s`).
-/

namespace LeanProofs

open Polynomial Finset Matrix

/-- Equality case of Lemma 2 for a compound law given as a list of sites. -/
lemma compound_coeff_eq_list (K : ℕ) (l : List Site) (hl : l ≠ []) (hok : ∀ σ ∈ l, σ.Ok) (L : ℕ)
    (hL : l.length < L) (hLK : L ≤ K + l.length) (heq : (compound K l).coeff L = clockBd l.length) :
    ∀ σ ∈ l, σ.F = C (1 / ((l.length : ℝ) + 1)) * X ^ (L - l.length) := by
  rw [compound_eq, coeff_X_pow_mul', if_pos hL.le] at heq
  have hs : 1 ≤ l.length := List.length_pos_iff.2 hl
  have hyp : L2Hyp l.length (fun i => (l[i.1]).F) (fun i => (l[i.1]).q) :=
    ⟨fun i => (hok _ (List.getElem_mem _)).1, fun i => (hok _ (List.getElem_mem _)).2.1,
      fun i => (hok _ (List.getElem_mem _)).2.2.1, fun i => (hok _ (List.getElem_mem _)).2.2.2⟩
  have heq' : (∏ j : Fin l.length, (C (1 - (l[j.1]).q) * ∑ k ∈ range (K + 1), (l[j.1]).F ^ k)).coeff
      (L - l.length) = clockBd l.length := by
    rw [Fin.prod_univ_fun_getElem l (fun σ => C (1 - σ.q) * ∑ k ∈ range (K + 1), σ.F ^ k)]
    simpa [geomSum] using heq
  have h := compound_coeff_eq hs hyp (L - l.length) K (by omega) (by omega) heq'
  intro σ hσ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hσ
  exact (h ⟨i, hi⟩).2

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

/-- A nodup list of states has at most `d` entries. -/
lemma nodup_length_le {l : List (Fin d)} (h : l.Nodup) : l.length ≤ d := by
  have := List.toFinset_card_of_nodup h
  rw [← this]
  simpa using Finset.card_le_univ l.toFinset

/-- The first-return polynomial of the `i`-th site of a chain. -/
lemma chainSites_getElem_F (K : ℕ) :
    ∀ (S : Finset (Fin d)) (l : List (Fin d)) (i : ℕ) (hi : i < l.length),
      ((chainSites Q K S l)[i]'(by rw [chainSites_length]; exact hi)).F =
        firstRet Q (S \ (l.take i).toFinset) l[i] K
  | _, [], i, hi => absurd hi (by simp)
  | S, v :: rest, 0, _ => by simp [chainSites]
  | S, v :: rest, i + 1, hi => by
    simp only [chainSites, List.getElem_cons_succ, List.take_succ_cons, List.toFinset_cons]
    rw [chainSites_getElem_F K (S.erase v) rest i (by simpa using hi)]
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, List.mem_toFinset]
    tauto

/-- Every site of a chain inside `S` is a first-return polynomial at a state of the chain, for an allowed
set containing that state. -/
lemma chainSites_mem (K : ℕ) :
    ∀ (S : Finset (Fin d)) (l : List (Fin d)), l.Nodup → (∀ x ∈ l, x ∈ S) → ∀ σ ∈ chainSites Q K S l,
      ∃ S' : Finset (Fin d), ∃ x ∈ l, x ∈ S' ∧ σ = ⟨firstRet Q S' x K, (firstRet Q S' x K).eval 1⟩
  | _, [], _, _, σ, hσ => by simp [chainSites] at hσ
  | S, v :: rest, hnd, hS, σ, hσ => by
    simp only [chainSites, List.mem_cons] at hσ
    rcases hσ with rfl | hσ
    · exact ⟨S, v, List.mem_cons_self, hS v List.mem_cons_self, rfl⟩
    · have hS' : ∀ x ∈ rest, x ∈ S.erase v := by
        intro x hx
        refine Finset.mem_erase.2 ⟨fun h => ?_, hS x (List.mem_cons_of_mem _ hx)⟩
        subst h; exact (List.nodup_cons.1 hnd).1 hx
      obtain ⟨S', x, hx, hxS, rfl⟩ := chainSites_mem K (S.erase v) rest (List.nodup_cons.1 hnd).2 hS' σ hσ
      exact ⟨S', x, List.mem_cons_of_mem _ hx, hxS, rfl⟩

lemma atomPoly_coeff (K : ℕ) (S : Finset (Fin d)) (A : List (Atom d)) (m : ℕ) :
    (atomPoly Q K S A).coeff m = (A.map fun a => a.c * (compound K (chainSites Q K S a.chain)).coeff m).sum := by
  induction A with
  | nil => simp [atomPoly]
  | cons a A ih =>
    simp only [atomPoly, List.map_cons, List.sum_cons, coeff_add, coeff_C_mul] at ih ⊢
    rw [ih]

/-- **Extremal atoms.** -/
theorem extremal_chain (hQ : ∀ i j, 0 ≤ Q i j) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hc : ∀ i, ∑ j, Q i j + t i ≤ 1) (v : Fin d) {L : ℕ} (hL : d < L)
    (heq : (Q ^ (L - 1) *ᵥ t) v = clockBd d) :
    (∃ ch : List (Fin d), ch.head? = some v ∧ ch.Nodup ∧ ch.length = d ∧ ChainPos Q t ch ∧
      ∀ σ ∈ chainSites Q L univ ch, σ.F = C (1 / ((d : ℝ) + 1)) * X ^ (L - d)) ∧
    (∀ ch : List (Fin d), ch.head? = some v → ch.Nodup → ChainPos Q t ch →
      (∀ σ ∈ chainSites Q L univ ch, σ.q < 1) → ch.length = d) := by
  have hd : 1 ≤ d := by have := v.2; omega
  obtain ⟨A, β, hEq, hW, hok, hcomp, -, hbud⟩ :=
    hit_atoms hQ L Finset.univ t ht (fun i _ => by simpa using hc i) v (Finset.mem_univ v)
  have hβ1 : β ≤ 1 := by
    have := hbud 0 (fun _ => le_rfl) (fun i _ => by simpa using hc i)
    have hr0 : rVec Finset.univ (0 : Fin d → ℝ) = 0 := by funext i; simp [rVec]
    have h0 : (hitPoly Q Finset.univ 0 v L).eval 1 = 0 := by
      simp [hitPoly_eval_one, hitCoef, hr0]
    linarith
  have hrM : rMat Finset.univ Q = Q := by ext i j; simp [rMat]
  have hrV : rVec Finset.univ t = t := by funext i; simp [rVec]
  have hcL : (hitPoly Q Finset.univ t v L).coeff L = (Q ^ (L - 1) *ᵥ t) v := by
    have := hitPoly_coeff_succ Q Finset.univ t v L (L - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
    rw [this]; simp [hitCoef, hrM, hrV]
  have hsum : (A.map fun a => a.c * (compound L (chainSites Q L univ a.chain)).coeff L).sum = clockBd d := by
    rw [← atomPoly_coeff, ← hEq L le_rfl, hcL, heq]
  -- every atom is at most its share
  have hchain_ne : ∀ a ∈ A, a.chain ≠ [] := fun a ha h => by
    have := (hok a ha).2.1; rw [h] at this; simp at this
  have hlen_le : ∀ a ∈ A, a.chain.length ≤ d := fun a ha => nodup_length_le (hok a ha).2.2.1
  have hcoef_le : ∀ a ∈ A, (compound L (chainSites Q L univ a.chain)).coeff L ≤
      clockBd a.chain.length := by
    intro a ha
    have h := compound_coeff_le_list L (chainSites Q L univ a.chain)
      (by intro h; have := congrArg List.length h; rw [chainSites_length] at this
          exact hchain_ne a ha (List.length_eq_zero_iff.1 (by simpa using this)))
      (hok a ha).2.2.2.2.1 L (by rw [chainSites_length]; have := hlen_le a ha; omega) (by omega)
    rwa [chainSites_length] at h
  have hle : ∀ a ∈ A, a.c * (compound L (chainSites Q L univ a.chain)).coeff L ≤ a.c * clockBd d :=
    fun a ha => mul_le_mul_of_nonneg_left ((hcoef_le a ha).trans (clockBd_mono (hlen_le a ha)))
      (hok a ha).1
  have hsumf : (A.map fun a => a.c * clockBd d).sum ≤ clockBd d := by
    rw [List.sum_map_mul_right]
    have : (A.map Atom.c).sum ≤ 1 := hW.trans hβ1
    have := clockBd_nonneg d
    nlinarith
  have heqa : ∀ a ∈ A, a.c * (compound L (chainSites Q L univ a.chain)).coeff L = a.c * clockBd d := by
    by_contra hne
    push Not at hne
    obtain ⟨a, ha, hne⟩ := hne
    have hlt := List.sum_lt_sum _ _ hle ⟨a, ha, lt_of_le_of_ne (hle a ha) hne⟩
    linarith
  have hfull : ∀ a ∈ A, 0 < a.c → a.chain.length = d ∧
      (compound L (chainSites Q L univ a.chain)).coeff L = clockBd d := by
    intro a ha hc0
    have hco := mul_left_cancel₀ hc0.ne' (heqa a ha)
    refine ⟨?_, hco⟩
    by_contra hne
    have hlt : a.chain.length < d := lt_of_le_of_ne (hlen_le a ha) hne
    have := (hcoef_le a ha).trans_lt (clockBd_strictMono hlt)
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, hc0⟩ : ∃ a ∈ A, 0 < a.c := by
      by_contra hno
      push Not at hno
      have : (A.map fun a => a.c * (compound L (chainSites Q L univ a.chain)).coeff L).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        rw [le_antisymm (hno a ha) (hok a ha).1, zero_mul]
      have := clockBd_pos hd
      linarith
    obtain ⟨hlen, hco⟩ := hfull a ha hc0
    obtain ⟨_, hhead, hnd, _, hsites, hpos⟩ := hok a ha
    refine ⟨a.chain, hhead, hnd, hlen, hpos hc0, ?_⟩
    have hne : chainSites Q L univ a.chain ≠ [] := by
      intro h; have := congrArg List.length h; rw [chainSites_length] at this
      exact hchain_ne a ha (List.length_eq_zero_iff.1 (by simpa using this))
    have h := compound_coeff_eq_list L (chainSites Q L univ a.chain) hne hsites L
      (by rw [chainSites_length]; omega) (by omega) (by rw [chainSites_length, hlen]; exact hco)
    rw [chainSites_length, hlen] at h
    exact h
  · intro ch hhead hnd hpos hsites
    obtain ⟨a, ha, hach, hc0⟩ := hcomp ch hhead hnd (fun x _ => Finset.mem_univ x) hpos hsites
    rw [← hach]; exact (hfull a ha hc0).1

end LeanProofs
