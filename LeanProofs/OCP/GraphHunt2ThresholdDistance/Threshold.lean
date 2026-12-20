import LeanProofs.OCP.GraphHunt2ThresholdDistance.Statements

/-!
# Threshold partitions as graphs with the square identity

Every sorted creation-degree list is the degree sequence, in index order, of a graph on `0, …, n-1`, and it
satisfies `Σ τ_k² = 2 Σ k τ_k` (0-indexed). Used for Theorem 2.
-/

namespace LeanProofs.OCP.GraphHunt2ThresholdDistance

open Finset

/-! ### Sorting lemmas -/

theorem sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (fun a b => b ≤ a) :=
  List.pairwise_insertionSort _ l

theorem sortDesc_perm (l : List ℕ) : List.Perm (sortDesc l) l := List.perm_insertionSort _ l

theorem sortDesc_eq_of {l l' : List ℕ} (hp : List.Perm l' l) (hs : l'.Pairwise (fun a b => b ≤ a)) :
    sortDesc l = l' :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) (sortDesc_pairwise l) hs
    ((sortDesc_perm l).trans hp.symm)

theorem sortDesc_of_pairwise {l : List ℕ} (hs : l.Pairwise (fun a b => b ≤ a)) : sortDesc l = l :=
  sortDesc_eq_of (List.Perm.refl _) hs

theorem sortDesc_append_zero (l : List ℕ) : sortDesc (l ++ [0]) = sortDesc l ++ [0] := by
  apply sortDesc_eq_of
  · exact ((sortDesc_perm l).append_right _)
  · rw [List.pairwise_append]
    exact ⟨sortDesc_pairwise l, by simp, by simp⟩

theorem sortDesc_dom (l : List ℕ) (m : ℕ) (hl : ∀ x ∈ l, x < m) :
    sortDesc (l.map (· + 1) ++ [m]) = m :: (sortDesc l).map (· + 1) := by
  apply sortDesc_eq_of
  · exact (((sortDesc_perm l).map _).cons m).trans (List.perm_append_singleton _ _).symm
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      have := hl a ((sortDesc_perm l).subset ha)
      omega
    · rw [List.pairwise_map]
      exact (sortDesc_pairwise l).imp (fun h => by omega)

/-! ### Creation sequences -/

theorem creationDegrees_append (s : List Bool) (b : Bool) :
    creationDegrees (s ++ [b]) = step (creationDegrees s) b := by
  simp [creationDegrees, List.foldl_append]

theorem creationDegrees_length_lt (s : List Bool) :
    (creationDegrees s).length = s.length + 1 ∧ ∀ x ∈ creationDegrees s, x < s.length + 1 := by
  induction s using List.reverseRecOn with
  | nil => simp [creationDegrees]
  | append_singleton s b ih =>
    rw [creationDegrees_append]
    obtain ⟨h1, h2⟩ := ih
    cases b
    · simp only [step, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
        List.length_nil, h1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨trivial, ?_⟩
      rintro x (hx | rfl)
      · have := h2 x hx; omega
      · omega
    · simp only [step, ↓reduceIte, List.length_append, List.length_map, List.length_cons,
        List.length_nil, h1, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨trivial, ?_⟩
      rintro x (⟨y, hy, rfl⟩ | rfl)
      · have := h2 y hy; omega
      · omega

theorem sortDesc_creation_false (s : List Bool) :
    sortDesc (creationDegrees (s ++ [false])) = sortDesc (creationDegrees s) ++ [0] := by
  rw [creationDegrees_append]
  simp only [step, Bool.false_eq_true, ↓reduceIte]
  exact sortDesc_append_zero _

theorem sortDesc_creation_true (s : List Bool) :
    sortDesc (creationDegrees (s ++ [true])) =
      (s.length + 1) :: (sortDesc (creationDegrees s)).map (· + 1) := by
  rw [creationDegrees_append]
  simp only [step, ↓reduceIte]
  obtain ⟨h1, h2⟩ := creationDegrees_length_lt s
  rw [h1]
  exact sortDesc_dom _ _ h2

/-! ### Graphs on `{0, …, n-1}` as Boolean relations on `ℕ` -/

/-- Number of neighbors of `k` among `0, …, n-1`. -/
def nb (A : ℕ → ℕ → Bool) (n k : ℕ) : ℕ := ((range n).filter fun v => A k v).card

theorem nb_eq_sum (A : ℕ → ℕ → Bool) (n k : ℕ) :
    nb A n k = ∑ v ∈ range n, if A k v then 1 else 0 := by
  rw [nb, card_filter]

theorem nb_le (A : ℕ → ℕ → Bool) (hirr : ∀ i, A i i = false) (n k : ℕ) (hk : k < n) :
    nb A n k ≤ n - 1 := by
  have hsub : (range n).filter (fun v => A k v) ⊆ (range n).erase k := by
    intro v hv
    simp only [mem_filter, mem_range] at hv
    simp only [mem_erase, mem_range]
    refine ⟨?_, hv.1⟩
    rintro rfl
    simp [hirr] at hv
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_range.2 hk), card_range] at this
  exact this

theorem threshold_realized_aux (s : List Bool) : ∀ n, s.length + 1 = n →
    ∃ A : ℕ → ℕ → Bool, (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
      sortDesc (creationDegrees s) = List.ofFn (fun k : Fin n => nb A n k) ∧
      ∑ k ∈ range n, nb A n k ^ 2 = 2 * ∑ k ∈ range n, k * nb A n k := by
  induction s using List.reverseRecOn with
  | nil =>
    rintro n rfl
    refine ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
    · decide
    · simp [nb]
  | append_singleton s b ih =>
    intro n' hn'
    obtain ⟨A, hsym, hirr, hlist, hid⟩ := ih _ rfl
    have hn'' : n' = s.length + 1 + 1 := by simp at hn'; omega
    subst hn''
    have hcf := sortDesc_creation_false s
    have hct := sortDesc_creation_true s
    generalize s.length + 1 = n at *
    cases b
    · -- add an isolated vertex at the end
      let A' : ℕ → ℕ → Bool := fun i j => A i j && decide (i < n) && decide (j < n)
      have hnb : ∀ k, k < n → nb A' (n + 1) k = nb A n k := by
        intro k hk
        rw [nb_eq_sum, nb_eq_sum, sum_range_succ]
        simp only [A', lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          add_zero]
        apply sum_congr rfl
        intro v hv
        rw [mem_range] at hv
        simp [hk, hv]
      have hnbn : nb A' (n + 1) n = 0 := by
        rw [nb_eq_sum]
        apply sum_eq_zero
        intro v _
        simp [A']
      refine ⟨A', fun i j => ?_, fun i => by simp [A', hirr], ?_, ?_⟩
      · simp only [A', hsym i j]
        cases A j i <;> simp [Bool.and_comm]
      · rw [hcf, hlist, List.ofFn_succ_last (f := fun k : Fin (n + 1) => nb A' (n + 1) k)]
        congr 1
        · apply List.ofFn_inj.2
          funext k
          exact (hnb k k.2).symm
        · simp [hnbn]
      · rw [sum_range_succ, sum_range_succ, hnbn]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        have s1 : ∑ k ∈ range n, nb A' (n + 1) k ^ 2 = ∑ k ∈ range n, nb A n k ^ 2 :=
          sum_congr rfl (fun k hk => by rw [hnb k (mem_range.1 hk)])
        have s2 : ∑ k ∈ range n, k * nb A' (n + 1) k = ∑ k ∈ range n, k * nb A n k :=
          sum_congr rfl (fun k hk => by rw [hnb k (mem_range.1 hk)])
        rw [s1, s2]
        simpa using hid
    · -- add a dominating vertex at the front
      let A' : ℕ → ℕ → Bool := fun i j =>
        if i = 0 then decide (j ≠ 0) else if j = 0 then true else A (i - 1) (j - 1)
      have hnb0 : nb A' (n + 1) 0 = n := by
        rw [nb_eq_sum, sum_range_succ']
        simp [A']
      have hnb : ∀ k, k < n → nb A' (n + 1) (k + 1) = nb A n k + 1 := by
        intro k _
        rw [nb_eq_sum, nb_eq_sum, sum_range_succ']
        simp [A']
      refine ⟨A', fun i j => ?_, fun i => ?_, ?_, ?_⟩
      · simp only [A']
        rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · simp [hj.ne']
        · simp [hi.ne']
        · simp [hi.ne', hj.ne', hsym]
      · simp only [A']
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp
        · simp [hi.ne', hirr]
      · rw [hct, hlist, List.ofFn_succ (f := fun k : Fin (n + 1) => nb A' (n + 1) k), List.map_ofFn]
        congr 1
        · simp [hnb0]
        · apply List.ofFn_inj.2
          funext k
          simp only [Function.comp_apply, Fin.val_succ]
          exact (hnb k k.2).symm
      · rw [sum_range_succ' _ n, sum_range_succ' _ n, hnb0]
        have s1 : ∑ k ∈ range n, nb A' (n + 1) (k + 1) ^ 2 = ∑ k ∈ range n, (nb A n k + 1) ^ 2 :=
          sum_congr rfl (fun k hk => by rw [hnb k (mem_range.1 hk)])
        have s2 : ∑ k ∈ range n, (k + 1) * nb A' (n + 1) (k + 1) =
            ∑ k ∈ range n, (k + 1) * (nb A n k + 1) :=
          sum_congr rfl (fun k hk => by rw [hnb k (mem_range.1 hk)])
        rw [s1, s2]
        have h2 := sum_range_id_mul_two n
        have e1 : ∑ k ∈ range n, (nb A n k + 1) ^ 2 =
            ∑ k ∈ range n, nb A n k ^ 2 + 2 * ∑ k ∈ range n, nb A n k + n := by
          simp only [add_sq, sum_add_distrib, mul_one, one_pow, sum_const, card_range, smul_eq_mul,
            mul_sum]
        have e2 : ∑ k ∈ range n, (k + 1) * (nb A n k + 1) =
            ∑ k ∈ range n, k * nb A n k + ∑ k ∈ range n, nb A n k + ∑ k ∈ range n, k + n := by
          simp only [add_mul, mul_add, sum_add_distrib, mul_one, one_mul, sum_const, card_range,
            smul_eq_mul]
          ring
        rw [e1, e2, hid]
        simp only [zero_add, zero_mul, add_zero]
        have : n * n = n * (n - 1) + n := by
          rcases n with _ | n
          · simp
          · simp [Nat.mul_succ]
        nlinarith [this, h2]

theorem threshold_realized (s : List Bool) :
    ∃ A : ℕ → ℕ → Bool, (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
      sortDesc (creationDegrees s) = List.ofFn (fun k : Fin (s.length + 1) => nb A (s.length + 1) k) ∧
      ∑ k ∈ range (s.length + 1), nb A (s.length + 1) k ^ 2 =
        2 * ∑ k ∈ range (s.length + 1), k * nb A (s.length + 1) k :=
  threshold_realized_aux s _ rfl

/-- A graph on `0, …, n-1` whose edge set is closed downwards in the coordinatewise order of pairs. -/
def DownClosed (A : ℕ → ℕ → Bool) (n : ℕ) : Prop :=
  ∀ i j i' j', i < n → j < n → A i j = true → i' ≤ i → j' ≤ j → i' ≠ j' → A i' j' = true

theorem downClosed_threshold (n : ℕ) (hn : 1 ≤ n) : ∀ A : ℕ → ℕ → Bool, (∀ i j, A i j = A j i) →
    (∀ i, A i i = false) → DownClosed A n →
    (∃ s : List Bool, s.length + 1 = n ∧
      sortDesc (creationDegrees s) = List.ofFn (fun k : Fin n => nb A n k)) ∧
    (∀ k, k + 1 < n → nb A n (k + 1) ≤ nb A n k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro A _ hirr _
    refine ⟨⟨[], rfl, ?_⟩, fun k hk => by omega⟩
    have : nb A 1 0 = 0 := by simp [nb, hirr]
    simp [creationDegrees, sortDesc, this]
  | succ m hm ih =>
    intro A hsym hirr hdc
    by_cases h : ∃ i < m, A i m = true
    · -- the last vertex has a neighbor, so vertex 0 dominates
      obtain ⟨i, hi, hA⟩ := h
      have h0m : A 0 m = true := hdc i m 0 m (by omega) (by omega) hA (Nat.zero_le _) le_rfl (by omega)
      have hdom : ∀ j, 1 ≤ j → j ≤ m → A 0 j = true := fun j h1 h2 =>
        hdc 0 m 0 j (by omega) (by omega) h0m le_rfl h2 (by omega)
      let A' : ℕ → ℕ → Bool := fun i j => A (i + 1) (j + 1)
      have hdc' : DownClosed A' m := fun i j i' j' hi hj hA hi' hj' hne =>
        hdc (i + 1) (j + 1) (i' + 1) (j' + 1) (by omega) (by omega) hA (by omega) (by omega) (by omega)
      obtain ⟨⟨s, hs, hlist⟩, hanti⟩ :=
        ih A' (fun i j => hsym _ _) (fun i => hirr _) hdc'
      have hnb0 : nb A (m + 1) 0 = m := by
        rw [nb_eq_sum, sum_range_succ', hirr]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [sum_congr rfl (fun v hv => by rw [hdom (v + 1) (by omega) (by simp at hv; omega)])]
        simp
      have hnb : ∀ k, k < m → nb A (m + 1) (k + 1) = nb A' m k + 1 := by
        intro k hk
        rw [nb_eq_sum, nb_eq_sum, sum_range_succ', hsym (k + 1) 0, hdom (k + 1) (by omega) (by omega)]
        simp [A']
      refine ⟨⟨s ++ [true], by simp [hs], ?_⟩, ?_⟩
      · rw [sortDesc_creation_true, hlist, hs,
          List.ofFn_succ (f := fun k : Fin (m + 1) => nb A (m + 1) k), List.map_ofFn]
        congr 1
        · simp [hnb0]
        · apply List.ofFn_inj.2
          funext k
          simp only [Function.comp_apply, Fin.val_succ]
          exact (hnb k k.2).symm
      · intro k hk
        rcases k with _ | k
        · rw [hnb0]
          have := nb_le A hirr (m + 1) 1 (by omega)
          simp only [zero_add]
          omega
        · rw [hnb (k + 1) (by omega), hnb k (by omega)]
          have := hanti k (by omega)
          omega
    · -- the last vertex is isolated
      push Not at h
      have hiso : ∀ i < m, A i m = false := fun i hi => by
        have := h i hi
        simpa using this
      have hdc' : DownClosed A m := fun i j i' j' hi hj hA hi' hj' hne =>
        hdc i j i' j' (by omega) (by omega) hA hi' hj' hne
      obtain ⟨⟨s, hs, hlist⟩, hanti⟩ := ih A hsym hirr hdc'
      have hnb : ∀ k, k < m → nb A (m + 1) k = nb A m k := by
        intro k hk
        rw [nb_eq_sum, nb_eq_sum, sum_range_succ, hiso k hk]
        simp
      have hnbm : nb A (m + 1) m = 0 := by
        rw [nb_eq_sum]
        apply sum_eq_zero
        intro v hv
        rw [mem_range] at hv
        rcases Nat.lt_or_ge v m with hv' | hv'
        · rw [hsym, hiso v hv']; simp
        · rw [show v = m by omega, hirr]; simp
      refine ⟨⟨s ++ [false], by simp [hs], ?_⟩, ?_⟩
      · rw [sortDesc_creation_false, hlist,
          List.ofFn_succ_last (f := fun k : Fin (m + 1) => nb A (m + 1) k)]
        congr 1
        · apply List.ofFn_inj.2
          funext k
          exact (hnb k k.2).symm
        · simp [hnbm]
      · intro k hk
        rcases Nat.lt_or_ge (k + 1) m with hk' | hk'
        · rw [hnb k (by omega), hnb (k + 1) hk']
          exact hanti k hk'
        · rw [show k + 1 = m by omega, hnbm]
          exact Nat.zero_le _

end LeanProofs.OCP.GraphHunt2ThresholdDistance
