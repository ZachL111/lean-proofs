import LeanProofs.OCP.FranklExtension.Main


namespace LeanProofs.OCP.FranklExtension.Cor3
open Finset LeanProofs.OCP.FranklExtension.Paper

/-- The product of `F` with the power set of a set `P` of new points: rows `A ∪ S`, `A ∈ F`, `S ⊆ P`. -/
def dbl (F : Finset (Finset ℕ)) (P : Finset ℕ) : Finset (Finset ℕ) :=
  (F ×ˢ P.powerset).image fun q => q.1 ∪ q.2

variable {F : Finset (Finset ℕ)} {P : Finset ℕ}

lemma mem_dbl {X : Finset ℕ} : X ∈ dbl F P ↔ ∃ A ∈ F, ∃ S ⊆ P, A ∪ S = X := by
  simp [dbl, and_assoc]

lemma dbl_injOn (hd : ∀ A ∈ F, Disjoint A P) :
    Set.InjOn (fun q : Finset ℕ × Finset ℕ => q.1 ∪ q.2) (F ×ˢ P.powerset : Finset _) := by
  rintro ⟨A, S⟩ hq ⟨A', S'⟩ hq' e
  simp only [coe_product, coe_powerset, Set.mem_prod, mem_coe, Set.mem_preimage, Set.mem_powerset_iff,
    coe_subset] at hq hq'
  simp only at e
  have h1 : A = (A ∪ S) \ P := by
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hq.2, union_empty, (hd A hq.1).sdiff_eq_left]
  have h2 : A' = (A' ∪ S') \ P := by
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hq'.2, union_empty, (hd A' hq'.1).sdiff_eq_left]
  have h3 : S = (A ∪ S) ∩ P := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hd A hq.1), empty_union,
      inter_eq_left.mpr hq.2]
  have h4 : S' = (A' ∪ S') ∩ P := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hd A' hq'.1), empty_union,
      inter_eq_left.mpr hq'.2]
  refine Prod.ext ?_ ?_
  · change A = A'; rw [h1, e, ← h2]
  · change S = S'; rw [h3, e, ← h4]

lemma card_filter_dbl (hd : ∀ A ∈ F, Disjoint A P) (φ : Finset ℕ → Prop) [DecidablePred φ]
    (f g : Finset ℕ → Prop) [DecidablePred f] [DecidablePred g]
    (hφ : ∀ A ∈ F, ∀ S ⊆ P, (φ (A ∪ S) ↔ f A ∧ g S)) :
    #{X ∈ dbl F P | φ X} = #{A ∈ F | f A} * #{S ∈ P.powerset | g S} := by
  unfold dbl
  rw [filter_image, card_image_of_injOn ((dbl_injOn hd).mono (by
    intro q hq; simp only [coe_filter, mem_product, mem_powerset, Set.mem_ofPred_eq] at hq
    simp only [coe_product, coe_powerset, Set.mem_prod, mem_coe, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact hq.1))]
  rw [← card_product, ← filter_product]
  congr 1
  refine filter_congr fun q hq => ?_
  simp only [mem_product, mem_powerset] at hq
  exact hφ q.1 hq.1 q.2 hq.2

lemma a_dbl (hd : ∀ A ∈ F, Disjoint A P) (C : Finset ℕ) :
    a (dbl F P) C = a F (C \ P) * #{S ∈ P.powerset | Disjoint S C} := by
  unfold a
  apply card_filter_dbl hd
  intro A hA S _
  rw [disjoint_union_left]
  have : Disjoint A C ↔ Disjoint A (C \ P) := by
    constructor
    · intro h; exact h.mono_right sdiff_subset
    · intro h; rw [disjoint_left]; intro x hxA hxC
      exact disjoint_left.mp h hxA (mem_sdiff.mpr ⟨hxC, disjoint_left.mp (hd A hA) hxA⟩)
  rw [this]

lemma b_dbl (hd : ∀ A ∈ F, Disjoint A P) (C : Finset ℕ) :
    b (dbl F P) C = b F (C \ P) * #{S ∈ P.powerset | C ∩ P ⊆ S} := by
  unfold b
  apply card_filter_dbl hd
  intro A hA S hS
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [mem_sdiff] at hx
      rcases mem_union.mp (h hx.1) with h1 | h1
      · exact h1
      · exact absurd (hS h1) hx.2
    · rw [mem_inter] at hx
      rcases mem_union.mp (h hx.1) with h1 | h1
      · exact absurd hx.2 (disjoint_left.mp (hd A hA) h1)
      · exact h1
  · rintro ⟨h1, h2⟩ x hx
    by_cases hxP : x ∈ P
    · exact mem_union_right _ (h2 (mem_inter.mpr ⟨hx, hxP⟩))
    · exact mem_union_left _ (h1 (mem_sdiff.mpr ⟨hx, hxP⟩))

lemma count_eq (C : Finset ℕ) :
    #{S ∈ P.powerset | Disjoint S C} = #{S ∈ P.powerset | C ∩ P ⊆ S} := by
  refine card_nbij' (fun S => P \ S) (fun S => P \ S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS ⊢
    refine ⟨sdiff_subset, fun x hx => ?_⟩
    rw [mem_inter] at hx
    exact mem_sdiff.mpr ⟨hx.2, fun h => disjoint_left.mp hS.2 h hx.1⟩
  · intro S hS
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS ⊢
    refine ⟨sdiff_subset, ?_⟩
    rw [disjoint_left]; intro x hx hxC
    rw [mem_sdiff] at hx
    exact hx.2 (hS.2 (mem_inter.mpr ⟨hxC, hx.1⟩))
  · intro S hS
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1
  · intro S hS
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1

lemma count_pos (C : Finset ℕ) : 0 < #{S ∈ P.powerset | Disjoint S C} :=
  card_pos.mpr ⟨∅, by simp⟩

/-- In the product with a power set of new points, a set is a witness iff its old part is one. -/
lemma witness_dbl (hd : ∀ A ∈ F, Disjoint A P) (C : Finset ℕ) :
    Witness (dbl F P) C ↔ Witness F (C \ P) := by
  unfold Witness
  rw [a_dbl hd, b_dbl hd, ← count_eq]
  exact Nat.mul_le_mul_right_iff (count_pos C)

lemma dbl_UC (h : UC F) : UC (dbl F P) := by
  intro X hX Y hY
  obtain ⟨A, hA, S, hS, rfl⟩ := mem_dbl.mp hX
  obtain ⟨A', hA', S', hS', rfl⟩ := mem_dbl.mp hY
  refine mem_dbl.mpr ⟨A ∪ A', h A hA A' hA', S ∪ S', union_subset hS hS', ?_⟩
  ext x; simp only [mem_union]; tauto

lemma mem_U {G : Finset (Finset ℕ)} {x : ℕ} : x ∈ U G ↔ ∃ X ∈ G, x ∈ X := by
  simp [U, mem_sup]

lemma witness_single (G : Finset (Finset ℕ)) (i : ℕ) : Witness G {i} ↔ G.card ≤ 2 * freq G i := by
  unfold Witness a b freq
  have h := card_filter_add_card_filter_not (s := G) (fun A => i ∈ A)
  have e1 : #{A ∈ G | Disjoint A {i}} = #{A ∈ G | ¬ i ∈ A} := by
    congr 1; exact filter_congr fun A _ => by simp
  have e2 : #{A ∈ G | {i} ⊆ A} = #{A ∈ G | i ∈ A} := by
    congr 1; exact filter_congr fun A _ => by simp
  rw [e1, e2]; omega

lemma pair_count (G : Finset (Finset ℕ)) (i j : ℕ) :
    a G {i, j} + freq G i + freq G j = G.card + b G {i, j} := by
  unfold a b freq
  have e1 : #{A ∈ G | Disjoint A {i, j}} = #{A ∈ G | ¬ i ∈ A ∧ ¬ j ∈ A} := by
    congr 1; exact filter_congr fun A _ => by simp [disjoint_insert_right]
  have e2 : #{A ∈ G | {i, j} ⊆ A} = #{A ∈ G | i ∈ A ∧ j ∈ A} := by
    congr 1; exact filter_congr fun A _ => by simp [insert_subset_iff]
  rw [e1, e2]
  have h1 := card_filter_add_card_filter_not (s := G) (fun A => i ∈ A)
  have h2 := card_filter_add_card_filter_not (s := G.filter (fun A => i ∈ A)) (fun A => j ∈ A)
  have h3 := card_filter_add_card_filter_not (s := G.filter (fun A => ¬ i ∈ A)) (fun A => j ∈ A)
  have h4 := card_filter_add_card_filter_not (s := G.filter (fun A => j ∈ A)) (fun A => i ∈ A)
  simp only [filter_filter] at h2 h3 h4
  have c1 : #{A ∈ G | j ∈ A ∧ i ∈ A} = #{A ∈ G | i ∈ A ∧ j ∈ A} := by
    congr 1; exact filter_congr fun A _ => And.comm
  have c2 : #{A ∈ G | j ∈ A ∧ ¬ i ∈ A} = #{A ∈ G | ¬ i ∈ A ∧ j ∈ A} := by
    congr 1; exact filter_congr fun A _ => And.comm
  omega

/-- Frankl's conjecture gives the one-point extension, for any size restriction. -/
lemma frankl_extends (hF : Frankl) (size : Finset ℕ → Prop) : Extends size := by
  intro F hFam B hB hBU _ hW
  by_contra hno
  obtain ⟨_, G, hGF, ⟨hUC, ⟨A, hA, hAne⟩, hhalf⟩, _, _⟩ := theorem_2 ℕ F hFam B hB hBU hW hno
  have hGU : (U G).Nonempty := by
    obtain ⟨x, hx⟩ := hAne; exact ⟨x, mem_U.mpr ⟨A, hA, hx⟩⟩
  obtain ⟨i, hi⟩ := hF G ⟨hUC, hGU⟩
  have := hhalf i; omega

lemma extends_bouchard (h : Extends fun _ => True) : Bouchard := by
  intro F hFam ⟨x, hxU, hxW⟩ k hk hkU
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨{x}, by simpa using hxU, by simp, hxW⟩
    obtain ⟨C, hCU, hCk, hCW⟩ := ih hk0 (by omega)
    have hCne : C.Nonempty := card_pos.mp (by omega)
    have hCss : C ⊂ U F := ssubset_of_subset_of_ne hCU (fun e => by rw [e] at hCk; omega)
    obtain ⟨i, hi, hiW⟩ := h F hFam C hCne hCss trivial hCW
    rw [mem_sdiff] at hi
    exact ⟨insert i C, insert_subset hi.1 hCU, by rw [card_insert_of_notMem hi.2, hCk], hiW⟩

lemma bouchard_twopoint (h : Bouchard) : TwoPoint := fun F hFam hU hx => h F hFam hx 2 (by norm_num) hU

/-- A counterexample, padded with new points: they are disjoint from every row. -/
lemma not_frankl {F : Finset (Finset ℕ)} (hFam : Fam F) (hc : ∀ i, 2 * freq F i < F.card) (s : ℕ) :
    ∃ P : Finset ℕ, P.card = s ∧ (∀ A ∈ F, Disjoint A P) ∧ Fam (dbl F P) ∧
      U (dbl F P) = U F ∪ P := by
  set M := (U F).sup id + 1
  refine ⟨(range s).image (· + M), by rw [card_image_of_injective _ (add_left_injective M), card_range], ?_, ?_, ?_⟩
  · intro A hA
    rw [disjoint_left]; intro x hx hxP
    simp only [mem_image, mem_range] at hxP
    obtain ⟨y, _, rfl⟩ := hxP
    have : y + M ≤ (U F).sup id := le_sup (f := id) (mem_U.mpr ⟨A, hA, hx⟩)
    omega
  · refine ⟨dbl_UC hFam.1, ?_⟩
    obtain ⟨x, hx⟩ := hFam.2
    obtain ⟨A, hA, hxA⟩ := mem_U.mp hx
    exact ⟨x, mem_U.mpr ⟨A ∪ ∅, mem_dbl.mpr ⟨A, hA, ∅, empty_subset _, rfl⟩, by simpa using hxA⟩⟩
  · ext x
    simp only [mem_union, mem_U, mem_dbl]
    constructor
    · rintro ⟨X, ⟨A, hA, S, hS, rfl⟩, hx⟩
      rcases mem_union.mp hx with h | h
      · exact Or.inl ⟨A, hA, h⟩
      · exact Or.inr (hS h)
    · rintro (⟨A, hA, hxA⟩ | hxP)
      · exact ⟨A ∪ ∅, ⟨A, hA, ∅, empty_subset _, rfl⟩, by simpa using hxA⟩
      · obtain ⟨A, hA⟩ : F.Nonempty := by
          obtain ⟨y, hy⟩ := hFam.2; obtain ⟨A, hA, _⟩ := mem_U.mp hy; exact ⟨A, hA⟩
        exact ⟨A ∪ _, ⟨A, hA, _, subset_refl _, rfl⟩, mem_union_right _ hxP⟩

lemma twopoint_frankl (h : TwoPoint) : Frankl := by
  intro F hFam
  by_contra hno
  push Not at hno
  obtain ⟨P, hP1, hd, hFam', hU'⟩ := not_frankl hFam hno 1
  obtain ⟨M, rfl⟩ := card_eq_one.mp hP1
  obtain ⟨x, hx⟩ := hFam.2
  have hxM : x ≠ M := fun e => by
    obtain ⟨A, hA, hxA⟩ := mem_U.mp hx
    exact disjoint_left.mp (hd A hA) hxA (by simp [e])
  have h2 : 2 ≤ (U (dbl F {M})).card := by
    rw [hU']
    exact one_lt_card.mpr ⟨x, mem_union_left _ hx, M, mem_union_right _ (mem_singleton_self M), hxM⟩
  have hMW : Witness (dbl F {M}) {M} := by
    rw [witness_dbl hd, sdiff_self]; unfold Witness a b; simp
  obtain ⟨C, _, hC2, hCW⟩ := h _ hFam' h2 ⟨M, by rw [hU']; simp, hMW⟩
  rw [witness_dbl hd] at hCW
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hC2
  by_cases hu : u = M
  · subst hu
    have : ({u, v} : Finset ℕ) \ {u} = {v} := by ext y; simp; constructor <;> intro h <;> aesop
    rw [this, witness_single] at hCW
    have := hno v; omega
  by_cases hv : v = M
  · subst hv
    have : ({u, v} : Finset ℕ) \ {v} = {u} := by ext y; simp; constructor <;> intro h <;> aesop
    rw [this, witness_single] at hCW
    have := hno u; omega
  · have : ({u, v} : Finset ℕ) \ {M} = {u, v} := by
      ext y; simp; intro h; rcases h with rfl | rfl <;> assumption
    rw [this] at hCW
    have hp := pair_count F u v
    unfold Witness at hCW
    have := hno u; have := hno v; omega

lemma extends_size_frankl (s : ℕ) (hs : 1 ≤ s) (h : Extends fun B => B.card = s) : Frankl := by
  intro F hFam
  by_contra hno
  push Not at hno
  obtain ⟨P, hPs, hd, hFam', hU'⟩ := not_frankl hFam hno s
  have hPne : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hFam.2
  have hxP : x ∉ P := fun hxP => by
    obtain ⟨A, hA, hxA⟩ := mem_U.mp hx
    exact disjoint_left.mp (hd A hA) hxA hxP
  have hPU : P ⊂ U (dbl F P) := by
    rw [hU']
    exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun e => hxP (e ▸ mem_union_left _ hx)⟩
  have hPW : Witness (dbl F P) P := by
    rw [witness_dbl hd, sdiff_self]; unfold Witness a b; simp
  obtain ⟨i, hi, hiW⟩ := h _ hFam' P hPne hPU hPs hPW
  rw [mem_sdiff] at hi
  rw [witness_dbl hd] at hiW
  have : insert i P \ P = {i} := by
    ext y; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, hi.2⟩
  rw [this, witness_single] at hiW
  have := hno i; omega

/-- Corollary 3 (equiv). -/
theorem corollary_3 : Corollary_3 := by
  have h41 := fun h => twopoint_frankl h
  refine ⟨⟨fun h => frankl_extends h _, fun h => h41 (bouchard_twopoint (extends_bouchard h))⟩,
    ⟨extends_bouchard, fun h => frankl_extends (h41 (bouchard_twopoint h)) _⟩,
    ⟨bouchard_twopoint, fun h => extends_bouchard (frankl_extends (h41 h) _)⟩,
    fun s hs => ⟨fun h => frankl_extends h _, extends_size_frankl s hs⟩⟩

end LeanProofs.OCP.FranklExtension.Cor3
