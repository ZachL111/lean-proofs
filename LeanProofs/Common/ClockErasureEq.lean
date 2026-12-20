import LeanProofs.Common.ClockErasure
import Mathlib.Data.List.Chain

/-!
# The first-state induction with explicit atoms (for the equality case of `graph-hunt-2/one-tick`)

`hit_inv` (Common/ClockErasure.lean) writes the hitting polynomial as a mixture `IsMix` of compound laws.
Here the same induction keeps the mixture as an explicit list of atoms. An atom is a weight and a chain of
distinct states `v = v₁, v₂, …, v_s` (the paper's loop-erased path); its sites are the first-return
polynomials `firstRet Q S_j v_j K` with `S_j = S \ {v₁, …, v_{j-1}}` (`chainSites`). Besides the bounds of
`hit_inv` we record:

* positivity: an atom of positive weight has positive transitions `Q v_j v_{j+1}` and a positive exit
  `t v_s` (`ChainPos`);
* completeness: every chain from `v` with these positivity properties whose sites all have return mass
  below one occurs with positive weight.
-/

namespace LeanProofs

open Polynomial Finset Matrix

variable {d : ℕ}

/-- The sites of a chain of states, the allowed set shrinking along the chain. -/
noncomputable def chainSites (Q : Matrix (Fin d) (Fin d) ℝ) (K : ℕ) : Finset (Fin d) → List (Fin d) → List Site
  | _, [] => []
  | S, v :: rest => ⟨firstRet Q S v K, (firstRet Q S v K).eval 1⟩ :: chainSites Q K (S.erase v) rest

lemma chainSites_length (Q : Matrix (Fin d) (Fin d) ℝ) (K : ℕ) :
    ∀ (S : Finset (Fin d)) (l : List (Fin d)), (chainSites Q K S l).length = l.length
  | _, [] => rfl
  | S, v :: rest => by simp [chainSites, chainSites_length Q K (S.erase v) rest]

/-- Positive transitions along the chain and a positive exit at its last state. -/
def ChainPos (Q : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ) (l : List (Fin d)) : Prop :=
  l.IsChain (fun a b => 0 < Q a b) ∧ ∃ x, l.getLast? = some x ∧ 0 < t x

/-- An atom of the mixture: a weight and a chain of states. -/
structure Atom (d : ℕ) where
  c : ℝ
  chain : List (Fin d)

/-- The conditions on an atom of the mixture for the start `v` and the allowed set `S`. -/
def AtomOk (Q : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ) (K : ℕ) (S : Finset (Fin d)) (v : Fin d)
    (a : Atom d) : Prop :=
  0 ≤ a.c ∧ a.chain.head? = some v ∧ a.chain.Nodup ∧ (∀ x ∈ a.chain, x ∈ S) ∧
    (∀ σ ∈ chainSites Q K S a.chain, σ.Ok) ∧ (0 < a.c → ChainPos Q t a.chain)

/-- Completeness of a list of atoms. -/
def AtomsComplete (Q : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ) (K : ℕ) (S : Finset (Fin d)) (v : Fin d)
    (A : List (Atom d)) : Prop :=
  ∀ ch : List (Fin d), ch.head? = some v → ch.Nodup → (∀ x ∈ ch, x ∈ S) → ChainPos Q t ch →
    (∀ σ ∈ chainSites Q K S ch, σ.q < 1) → ∃ a ∈ A, a.chain = ch ∧ 0 < a.c

/-- The polynomial of a list of atoms. -/
noncomputable def atomPoly (Q : Matrix (Fin d) (Fin d) ℝ) (K : ℕ) (S : Finset (Fin d)) (A : List (Atom d)) :
    Polynomial ℝ :=
  (A.map fun a => C a.c * compound K (chainSites Q K S a.chain)).sum

/-- The total weight of a list of atoms. -/
def atomWeight (A : List (Atom d)) : ℝ := (A.map Atom.c).sum

/-- Prefix the state `v` to every atom and scale the weights by `k`. -/
def liftAtoms (v : Fin d) (k : ℝ) (A : List (Atom d)) : List (Atom d) :=
  A.map fun a => ⟨k * a.c, v :: a.chain⟩

variable {Q : Matrix (Fin d) (Fin d) ℝ}

lemma atomPoly_append (K : ℕ) (S : Finset (Fin d)) (A B : List (Atom d)) :
    atomPoly Q K S (A ++ B) = atomPoly Q K S A + atomPoly Q K S B := by
  simp [atomPoly]

lemma atomWeight_append (A B : List (Atom d)) : atomWeight (A ++ B) = atomWeight A + atomWeight B := by
  simp [atomWeight]

lemma atomPoly_flatMap (K : ℕ) (S : Finset (Fin d)) (f : Fin d → List (Atom d)) :
    ∀ ws : List (Fin d), atomPoly Q K S (ws.flatMap f) = (ws.map fun w => atomPoly Q K S (f w)).sum
  | [] => by simp [atomPoly]
  | w :: ws => by
    rw [List.flatMap_cons, atomPoly_append, atomPoly_flatMap K S f ws, List.map_cons, List.sum_cons]

lemma atomWeight_flatMap (f : Fin d → List (Atom d)) :
    ∀ ws : List (Fin d), atomWeight (ws.flatMap f) = (ws.map fun w => atomWeight (f w)).sum
  | [] => by simp [atomWeight]
  | w :: ws => by
    rw [List.flatMap_cons, atomWeight_append, atomWeight_flatMap f ws, List.map_cons, List.sum_cons]

lemma atomWeight_lift (v : Fin d) (k : ℝ) (A : List (Atom d)) :
    atomWeight (liftAtoms v k A) = k * atomWeight A := by
  induction A with
  | nil => simp [atomWeight, liftAtoms]
  | cons a A ih =>
    simp only [atomWeight, liftAtoms, List.map_cons, List.map_map, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma atomPoly_lift (K : ℕ) (S : Finset (Fin d)) (v : Fin d) (a : ℝ) {q : ℝ} (hq : 1 - q ≠ 0)
    (hqdef : q = (firstRet Q S v K).eval 1) (A : List (Atom d)) :
    atomPoly Q K S (liftAtoms v (a / (1 - q)) A) =
      C a * (X * geomSum K (firstRet Q S v K) * atomPoly Q K (S.erase v) A) := by
  have hone : ∀ b : Atom d, C (a / (1 - q) * b.c) * compound K (chainSites Q K S (v :: b.chain)) =
      (C a * (X * geomSum K (firstRet Q S v K))) *
        (C b.c * compound K (chainSites Q K (S.erase v) b.chain)) := by
    intro b
    simp only [chainSites, compound]
    rw [← hqdef]
    have : C (a / (1 - q) * b.c) * C (1 - q) = C a * C b.c := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    calc C (a / (1 - q) * b.c) * (X * (C (1 - q) * geomSum K (firstRet Q S v K)) *
          compound K (chainSites Q K (S.erase v) b.chain))
        = (C (a / (1 - q) * b.c) * C (1 - q)) * X * geomSum K (firstRet Q S v K) *
          compound K (chainSites Q K (S.erase v) b.chain) := by ring
      _ = _ := by rw [this]; ring
  unfold atomPoly liftAtoms
  rw [List.map_map]
  have hf : ((fun a => C a.c * compound K (chainSites Q K S a.chain)) ∘
      fun b : Atom d => (⟨a / (1 - q) * b.c, v :: b.chain⟩ : Atom d)) =
      fun b => (C a * (X * geomSum K (firstRet Q S v K))) *
        (C b.c * compound K (chainSites Q K (S.erase v) b.chain)) := by
    funext b; exact hone b
  rw [hf, List.sum_map_mul_left]
  ring

lemma chainPos_singleton (t : Fin d → ℝ) (v : Fin d) : ChainPos Q t [v] ↔ 0 < t v := by
  simp [ChainPos, List.isChain_singleton]

lemma chainPos_cons_cons (t : Fin d → ℝ) (v w : Fin d) (l : List (Fin d)) :
    ChainPos Q t (v :: w :: l) ↔ 0 < Q v w ∧ ChainPos Q t (w :: l) := by
  simp only [ChainPos, List.isChain_cons_cons, List.getLast?_cons_cons]
  tauto

/-- **The first-state induction with explicit atoms.** -/
theorem hit_atoms (hQ : ∀ i j, 0 ≤ Q i j) (K : ℕ) (S : Finset (Fin d)) :
    ∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∀ i ∈ S, ∑ j ∈ S, Q i j + t i ≤ 1) →
    ∀ v ∈ S, ∃ (A : List (Atom d)) (β : ℝ),
      EqTo K (hitPoly Q S t v K) (atomPoly Q K S A) ∧ atomWeight A ≤ β ∧
      (∀ a ∈ A, AtomOk Q t K S v a) ∧ AtomsComplete Q t K S v A ∧
      (hitPoly Q S t v K).eval 1 ≤ β ∧
      ∀ t' : Fin d → ℝ, (∀ i, 0 ≤ t' i) → (∀ i ∈ S, ∑ j ∈ S, Q i j + t i + t' i ≤ 1) →
        β + (hitPoly Q S t' v K).eval 1 ≤ 1 := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro t ht hc v hv
  set S' := S.erase v with hS'
  have hsub : S' ⊂ S := Finset.erase_ssubset hv
  have hcol : ∀ i, 0 ≤ colV Q v i := fun i => hQ i v
  have hsplit : ∀ i, ∑ j ∈ S, Q i j = Q i v + ∑ j ∈ S', Q i j := fun i => sum_erase_add_self' S hv _
  have hcS' : ∀ i ∈ S', ∑ j ∈ S', Q i j + t i ≤ 1 := by
    intro i hi
    have := hc i (Finset.mem_of_mem_erase hi); rw [hsplit i] at this; linarith [hQ i v]
  have IH := ih S' hsub
  have hw : ∀ w ∈ S', ∃ (A : List (Atom d)) (β : ℝ),
      EqTo K (hitPoly Q S' t w K) (atomPoly Q K S' A) ∧ atomWeight A ≤ β ∧
      (∀ a ∈ A, AtomOk Q t K S' w a) ∧ AtomsComplete Q t K S' w A ∧
      (hitPoly Q S' t w K).eval 1 ≤ β ∧
      ∀ t' : Fin d → ℝ, (∀ i, 0 ≤ t' i) → (∀ i ∈ S', ∑ j ∈ S', Q i j + t i + t' i ≤ 1) →
        β + (hitPoly Q S' t' w K).eval 1 ≤ 1 := fun w hw => IH t ht hcS' w hw
  choose! Aw β hAeq hAw hAok hAcomp hβmass hβbud using hw
  set F := firstRet Q S v K with hFdef
  set M : Fin d → ℝ := fun w => (hitPoly Q S' (colV Q v) w K).eval 1 with hMdef
  set q := F.eval 1 with hqdef
  have hq : q = Q v v + ∑ w ∈ S', Q v w * M w := by
    simp only [hqdef, hFdef, firstRet]; rw [eval_one_stepLike]
  have hFnn : NonnegCoeffs F := firstRet_nonneg hQ S v K
  have hF0 : F.coeff 0 = 0 := by simp only [hFdef, firstRet]; exact stepLike_coeff_zero _ _ _ _ K
  have hβM : ∀ w ∈ S', β w + M w ≤ 1 := by
    intro w hwS
    refine hβbud w hwS (colV Q v) hcol fun i hi => ?_
    have := hc i (Finset.mem_of_mem_erase hi); rw [hsplit i] at this; simp only [colV]; linarith
  have hAw0 : ∀ w ∈ S', 0 ≤ atomWeight (Aw w) := by
    intro w hwS
    simp only [atomWeight]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact (hAok w hwS a ha).1
  have hβ0 : ∀ w ∈ S', 0 ≤ β w := fun w hwS => (hAw0 w hwS).trans (hAw w hwS)
  have hgeo : EqTo K (retPoly Q S v K) (geomSum K F) := eqTo_geom hF0 (eqTo_retPoly hv K)
  have hdec : ∀ τ : Fin d → ℝ, EqTo K (hitPoly Q S τ v K) (geomSum K F * stepPoly Q S τ v K) :=
    fun τ => (eqTo_hitPoly_decomp (Q := Q) hv τ K).trans' (hgeo.mul' (EqTo.refl' _))
  have hstep1 : ∀ τ : Fin d → ℝ, (stepPoly Q S τ v K).eval 1 =
      τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1 := fun τ => by
    simp only [stepPoly]; rw [eval_one_stepLike]
  by_cases hq1 : q < 1
  · have h1q : 0 < 1 - q := sub_pos.2 hq1
    have hgeom1 : (geomSum K F).eval 1 ≤ 1 / (1 - q) := by
      simp only [geomSum, eval_finsetSum, eval_pow]
      rw [← hqdef]
      have hq0 : 0 ≤ q := eval_one_nonneg hFnn
      rw [geom_sum_eq hq1.ne]
      have hre : (q ^ (K + 1) - 1) / (q - 1) = (1 - q ^ (K + 1)) / (1 - q) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [hre]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (K + 1)]) h1q.le
    have hmass : ∀ τ : Fin d → ℝ, (∀ i, 0 ≤ τ i) → (hitPoly Q S τ v K).eval 1 ≤
        (τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1) / (1 - q) := by
      intro τ hτ
      have h := hitMass_le_geom hQ hv hτ K
      rw [hstep1] at h
      have hnn : 0 ≤ τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1 :=
        add_nonneg (hτ v) (Finset.sum_nonneg fun w _ =>
          mul_nonneg (hQ v w) (eval_one_nonneg (hitPoly_nonneg hQ hτ _ w K)))
      calc _ ≤ _ := h
        _ ≤ 1 / (1 - q) * (τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1) :=
            mul_le_mul_of_nonneg_right hgeom1 hnn
        _ = _ := by ring
    set σ : Site := ⟨F, q⟩ with hσ
    have hσok : σ.Ok := ⟨hFnn, hF0, le_rfl, hq1⟩
    set A : List (Atom d) := ⟨t v / (1 - q), [v]⟩ ::
      S'.toList.flatMap (fun w => liftAtoms v (Q v w / (1 - q)) (Aw w)) with hAdef
    refine ⟨A, (t v + ∑ w ∈ S', Q v w * β w) / (1 - q), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the polynomial
      have hpoly : atomPoly Q K S A = C (t v / (1 - q)) * compound K [σ] +
          ∑ w ∈ S', C (Q v w) * (X * geomSum K F * atomPoly Q K S' (Aw w)) := by
        rw [hAdef]
        simp only [atomPoly, List.map_cons, List.sum_cons]
        congr 1
        have := atomPoly_flatMap (Q := Q) K S (fun w => liftAtoms v (Q v w / (1 - q)) (Aw w)) S'.toList
        simp only [atomPoly] at this
        rw [this, ← Finset.sum_map_toList]
        congr 1
        refine List.map_congr_left fun w _ => ?_
        have h2 := atomPoly_lift (Q := Q) K S v (Q v w) h1q.ne' hqdef (Aw w)
        simp only [atomPoly] at h2
        exact h2
      rw [hpoly]
      refine (hdec t).trans' ?_
      have : geomSum K F * stepPoly Q S t v K = C (t v / (1 - q)) * compound K [σ] +
          ∑ w ∈ S', C (Q v w) * (X * geomSum K F * hitPoly Q S' t w K) := by
        simp only [stepPoly, compound, mul_one, hσ]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · have : C (t v / (1 - q)) * C (1 - q) = C (t v) := by
            rw [← C_mul, div_mul_cancel₀ _ h1q.ne']
          calc geomSum K F * (C (t v) * X) = (C (t v / (1 - q)) * C (1 - q)) * X * geomSum K F := by
                rw [this]; ring
            _ = _ := by ring
        · exact Finset.sum_congr rfl fun w _ => by ring
      rw [this]
      refine (EqTo.refl' _).add' (EqTo.sum' _ fun w hwS => ?_)
      exact (EqTo.refl' _).mul' ((EqTo.refl' _).mul' (hAeq w hwS))
    · -- the weight
      rw [hAdef]
      simp only [atomWeight, List.map_cons, List.sum_cons]
      have := atomWeight_flatMap (fun w => liftAtoms v (Q v w / (1 - q)) (Aw w)) S'.toList
      simp only [atomWeight] at this
      rw [this, Finset.sum_map_toList]
      have hle : ∑ w ∈ S', (List.map Atom.c (liftAtoms v (Q v w / (1 - q)) (Aw w))).sum ≤
          ∑ w ∈ S', Q v w * β w / (1 - q) := by
        refine Finset.sum_le_sum fun w hwS => ?_
        have h2 := atomWeight_lift v (Q v w / (1 - q)) (Aw w)
        simp only [atomWeight] at h2
        rw [h2, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hAw w hwS) (hQ v w)) h1q.le
      rw [add_div, Finset.sum_div]
      linarith
    · -- the atoms are valid
      intro a ha
      rw [hAdef, List.mem_cons] at ha
      rcases ha with rfl | ha
      · refine ⟨div_nonneg (ht v) h1q.le, rfl, List.nodup_singleton v, by simpa using hv, ?_, ?_⟩
        · intro τ hτ
          simp only [chainSites, List.mem_cons, List.not_mem_nil, or_false] at hτ
          subst hτ; exact hσok
        · intro hc0
          rw [chainPos_singleton]
          by_contra hle; push Not at hle
          have : t v / (1 - q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle h1q.le
          linarith
      · obtain ⟨w, hwL, ha⟩ := List.mem_flatMap.1 ha
        have hwS : w ∈ S' := Finset.mem_toList.1 hwL
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        obtain ⟨hb0, hbhead, hbnd, hbS, hbsites, hbpos⟩ := hAok w hwS b hb
        refine ⟨mul_nonneg (div_nonneg (hQ v w) h1q.le) hb0, rfl, ?_, ?_, ?_, ?_⟩
        · refine List.nodup_cons.2 ⟨fun hvb => ?_, hbnd⟩
          have := hbS v hvb
          simp [hS'] at this
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hv
          · exact Finset.mem_of_mem_erase (hbS x hx)
        · intro τ hτ
          simp only [chainSites, List.mem_cons] at hτ
          rcases hτ with rfl | hτ
          · exact hσok
          · exact hbsites τ hτ
        · intro hc0
          have hQ0 : 0 < Q v w := by
            by_contra hle; push Not at hle
            have : Q v w = 0 := le_antisymm hle (hQ v w)
            simp [this] at hc0
          have hb0' : 0 < b.c := by
            by_contra hle; push Not at hle
            have : Q v w / (1 - q) * b.c ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hQ v w) h1q.le) hle
            linarith
          obtain ⟨rest, hrest⟩ : ∃ rest, b.chain = w :: rest := by
            cases hch : b.chain with
            | nil => rw [hch] at hbhead; simp at hbhead
            | cons x rest => rw [hch] at hbhead; simp at hbhead; exact ⟨rest, by rw [hbhead]⟩
          show ChainPos Q t (v :: b.chain)
          rw [hrest, chainPos_cons_cons]
          exact ⟨hQ0, hrest ▸ hbpos hb0'⟩
    · -- completeness
      intro ch hhead hnd hS hpos hsites
      obtain ⟨rest, rfl⟩ : ∃ rest, ch = v :: rest := by
        cases ch with
        | nil => simp at hhead
        | cons x rest => simp at hhead; exact ⟨rest, by rw [hhead]⟩
      cases rest with
      | nil =>
        refine ⟨⟨t v / (1 - q), [v]⟩, List.mem_cons_self, rfl, ?_⟩
        rw [chainPos_singleton] at hpos
        exact div_pos hpos h1q
      | cons w rest =>
        rw [chainPos_cons_cons] at hpos
        obtain ⟨hQvw, hpos'⟩ := hpos
        have hwv : w ≠ v := by
          intro h; subst h; simp at hnd
        have hwS : w ∈ S' := Finset.mem_erase.2 ⟨hwv, hS w (by simp)⟩
        obtain ⟨b, hb, hbch, hbc⟩ := hAcomp w hwS (w :: rest) rfl (List.nodup_cons.1 hnd).2
          (fun x hx => by
            have hxv : x ≠ v := fun h => by subst h; exact (List.nodup_cons.1 hnd).1 hx
            exact Finset.mem_erase.2 ⟨hxv, hS x (List.mem_cons_of_mem _ hx)⟩)
          hpos' (fun τ hτ => hsites τ (List.mem_cons_of_mem _ hτ))
        refine ⟨⟨Q v w / (1 - q) * b.c, v :: b.chain⟩, ?_, by rw [hbch], ?_⟩
        · rw [hAdef]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨w, Finset.mem_toList.2 hwS, ?_⟩)
          exact List.mem_map.2 ⟨b, hb, rfl⟩
        · exact mul_pos (div_pos hQvw h1q) hbc
    · -- mass ≤ β
      refine (hmass t ht).trans (div_le_div_of_nonneg_right ?_ h1q.le)
      exact add_le_add_right (Finset.sum_le_sum fun w hwS =>
        mul_le_mul_of_nonneg_left (hβmass w hwS) (hQ v w)) _
    · -- the budget
      intro t' ht' hc'
      have hmt' := hmass t' ht'
      have hbud' : ∀ w ∈ S', β w + (hitPoly Q S' t' w K).eval 1 + M w ≤ 1 := by
        intro w hwS
        have h := hβbud w hwS (t' + colV Q v) (fun i => add_nonneg (ht' i) (hcol i)) (fun i hi => by
          have := hc' i (Finset.mem_of_mem_erase hi); rw [hsplit i] at this
          simp only [Pi.add_apply, colV]; linarith)
        rw [hitPoly_add, eval_add] at h
        linarith
      have hrow' : Q v v + ∑ w ∈ S', Q v w + t v + t' v ≤ 1 := by
        have := hc' v hv; rw [hsplit v] at this; linarith
      have key : t v + ∑ w ∈ S', Q v w * β w + (t' v + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1)
          ≤ 1 - q := by
        have : ∑ w ∈ S', Q v w * β w + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1 ≤
            ∑ w ∈ S', Q v w * (1 - M w) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun w hwS => by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [hbud' w hwS]) (hQ v w)
        have h2 : ∑ w ∈ S', Q v w * (1 - M w) = ∑ w ∈ S', Q v w - ∑ w ∈ S', Q v w * M w := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
        rw [hq]; linarith
      calc (t v + ∑ w ∈ S', Q v w * β w) / (1 - q) + (hitPoly Q S t' v K).eval 1
          ≤ (t v + ∑ w ∈ S', Q v w * β w) / (1 - q) +
              (t' v + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1) / (1 - q) := by linarith
        _ = (t v + ∑ w ∈ S', Q v w * β w + (t' v + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1)) /
              (1 - q) := by ring
        _ ≤ (1 - q) / (1 - q) := div_le_div_of_nonneg_right key h1q.le
        _ = 1 := div_self h1q.ne'
  · push Not at hq1
    have hsum0 : t v + ∑ w ∈ S', Q v w * β w ≤ 0 := by
      have h1 : ∑ w ∈ S', Q v w * M w ≤ ∑ w ∈ S', Q v w * (1 - β w) :=
        Finset.sum_le_sum fun w hwS => mul_le_mul_of_nonneg_left (by linarith [hβM w hwS]) (hQ v w)
      have h2 : ∑ w ∈ S', Q v w * (1 - β w) = ∑ w ∈ S', Q v w - ∑ w ∈ S', Q v w * β w := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
      have hrow : Q v v + ∑ w ∈ S', Q v w + t v ≤ 1 := by
        have := hc v hv; rw [hsplit v] at this; exact this
      rw [hq] at hq1; linarith
    have htv : t v = 0 := le_antisymm (by
      have := Finset.sum_nonneg fun w hwS => mul_nonneg (hQ v w) (hβ0 w hwS); linarith) (ht v)
    have hQβ : ∀ w ∈ S', Q v w * β w = 0 := by
      have hs : ∑ w ∈ S', Q v w * β w = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun w hwS =>
        mul_nonneg (hQ v w) (hβ0 w hwS))
      exact (Finset.sum_eq_zero_iff_of_nonneg fun w hwS => mul_nonneg (hQ v w) (hβ0 w hwS)).1 hs
    have hstep0 : stepPoly Q S t v K = 0 := by
      refine eq_zero_of_eval_one_le (stepPoly_nonneg hQ S ht v K) ?_
      rw [hstep1, htv, zero_add]
      refine (Finset.sum_le_sum fun w hwS => mul_le_mul_of_nonneg_left (hβmass w hwS) (hQ v w)).trans ?_
      rw [Finset.sum_eq_zero hQβ]
    have hzero : EqTo K (hitPoly Q S t v K) 0 := by
      have := hdec t; rw [hstep0, mul_zero] at this; exact this
    refine ⟨[], 0, by simpa [atomPoly] using hzero, by simp [atomWeight], by simp, ?_, ?_, ?_⟩
    · intro ch hhead _ _ _ hsites
      exfalso
      obtain ⟨rest, rfl⟩ : ∃ rest, ch = v :: rest := by
        cases ch with
        | nil => simp at hhead
        | cons x rest => simp at hhead; exact ⟨rest, by rw [hhead]⟩
      have := hsites ⟨firstRet Q S v K, (firstRet Q S v K).eval 1⟩ (by simp [chainSites])
      exact absurd this (not_lt.2 hq1)
    · rw [hitPoly_eval_one_eq_sum_coeff]
      exact le_of_eq (Finset.sum_eq_zero fun m hm => by
        rw [hzero m (by have := Finset.mem_range.1 hm; omega), coeff_zero])
    · intro t' ht' hc'
      rw [zero_add]
      exact hitMass_le_one hQ S ht' (fun i hi => by have := hc' i hi; linarith [ht i]) v K

end LeanProofs
