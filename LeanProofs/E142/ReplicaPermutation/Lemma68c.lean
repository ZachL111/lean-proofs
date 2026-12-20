import LeanProofs.E142.ReplicaPermutation.Statements6b
import LeanProofs.Common.EntropyRV2

/-!
# Lemma 6.8(c): the partition-entropy bound; the coupling is a probability law

* `card_partitions_weighted`: `∑_{π ∈ Π(J)} l^{|π|} ≤ 2^l l^l`, i.e. `#{π : d(π) = d} 2^{-l} l^{-d}` sums to at most
  `1` (the counting of l.7700-7710: a partition is determined by its block minima and the map sending each
  element to its block minimum).
* `ent_partition_le`: for every random partition `Π` of `J` (any finite probability space),
  `H(Π) ≤ l log 2 + (log l) E d(Π)`.
* `isLaw_baseLaw`, `isLaw_coupling`: the laws of `(W, σ)` and `(W, σ, W', σ')` are probability laws.
* `lemma_6_8_c : Lemma_6_8_c`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

section Count

variable {l : ℕ}

/-- The block-minimum map of a partition of `Fin l`. -/
noncomputable def blockMin (π : Finpartition (univ : Finset (Fin l))) (i : Fin l) : Fin l :=
  (π.part i).min' (π.part_nonempty.2 (mem_univ i))

lemma blockMin_mem (π : Finpartition (univ : Finset (Fin l))) (i : Fin l) : blockMin π i ∈ π.part i :=
  min'_mem _ _

lemma part_mem' (π : Finpartition (univ : Finset (Fin l))) (i : Fin l) : π.part i ∈ π.parts :=
  π.part_mem.2 (mem_univ i)

lemma part_blockMin (π : Finpartition (univ : Finset (Fin l))) (i : Fin l) :
    π.part (blockMin π i) = π.part i :=
  π.part_eq_of_mem (part_mem' π i) (blockMin_mem π i)

lemma blockMin_eq_of_part_eq (π : Finpartition (univ : Finset (Fin l))) {i j : Fin l}
    (h : π.part i = π.part j) : blockMin π i = blockMin π j := by
  unfold blockMin; simp only [h]

lemma blockMin_eq_iff (π : Finpartition (univ : Finset (Fin l))) (i j : Fin l) :
    blockMin π i = blockMin π j ↔ π.part i = π.part j := by
  refine ⟨fun h => ?_, blockMin_eq_of_part_eq π⟩
  rw [← part_blockMin π i, h, part_blockMin]

lemma mem_part_iff' (π : Finpartition (univ : Finset (Fin l))) (i k : Fin l) :
    k ∈ π.part i ↔ π.part k = π.part i := by
  constructor
  · intro hk; exact π.part_eq_of_mem (part_mem' π i) hk
  · intro hk; rw [← hk]; exact π.mem_part_self.2 (mem_univ k)

lemma blockMin_injective : Function.Injective (blockMin (l := l)) := by
  intro π π' h
  have hpart : ∀ i, π.part i = π'.part i := by
    intro i; ext k
    rw [mem_part_iff', mem_part_iff', ← blockMin_eq_iff, ← blockMin_eq_iff, h]
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 (π.ne_bot hp)
    rw [← π.part_eq_of_mem hp ha, hpart]; exact part_mem' π' a
  · intro hp
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 (π'.ne_bot hp)
    rw [← π'.part_eq_of_mem hp ha, ← hpart]; exact part_mem' π a

lemma blockMin_fix (π : Finpartition (univ : Finset (Fin l))) (i : Fin l)
    (hi : i ∈ univ.image (blockMin π)) : blockMin π i = i := by
  obtain ⟨k, -, rfl⟩ := mem_image.1 hi
  exact blockMin_eq_of_part_eq π (part_blockMin π k)

lemma image_part (π : Finpartition (univ : Finset (Fin l))) : univ.image π.part = π.parts := by
  ext p
  constructor
  · rintro hp; obtain ⟨a, -, rfl⟩ := mem_image.1 hp; exact part_mem' π a
  · intro hp
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 (π.ne_bot hp)
    exact mem_image.2 ⟨a, mem_univ a, π.part_eq_of_mem hp ha⟩

lemma card_image_blockMin (π : Finpartition (univ : Finset (Fin l))) :
    (univ.image (blockMin π)).card = π.parts.card := by
  classical
  set m : Finset (Fin l) → Option (Fin l) := fun p => if h : p.Nonempty then some (p.min' h) else none
    with hm
  have h1 : (univ.image (blockMin π)).image some = (univ.image π.part).image m := by
    rw [image_image, image_image]
    refine image_congr fun i _ => ?_
    simp only [Function.comp, hm, blockMin, dif_pos (π.part_nonempty.2 (mem_univ i))]
  have hinj : Set.InjOn m π.parts := by
    intro p hp p' hp' hpp'
    have hne : p.Nonempty := Finset.nonempty_iff_ne_empty.2 (π.ne_bot hp)
    have hne' : p'.Nonempty := Finset.nonempty_iff_ne_empty.2 (π.ne_bot hp')
    simp only [hm, dif_pos hne, dif_pos hne', Option.some_inj] at hpp'
    have h1 := π.part_eq_of_mem hp (min'_mem p hne)
    have h2 := π.part_eq_of_mem hp' (min'_mem p' hne')
    rw [← h1, ← h2, hpp']
  have h2 := congrArg Finset.card h1
  rw [card_image_of_injective _ (Option.some_injective _)] at h2
  rw [h2, image_part, card_image_of_injOn hinj]

/-- Idempotent-type maps with a prescribed image set `M` are at most `l^{l - |M|}`. -/
lemma card_fix_le (M : Finset (Fin l)) :
    ((univ : Finset (Fin l → Fin l)).filter fun f => ∀ i ∈ M, f i = i).card ≤ l ^ (l - M.card) := by
  classical
  have hsub : ((univ : Finset (Fin l → Fin l)).filter fun f => ∀ i ∈ M, f i = i) ⊆
      Fintype.piFinset fun i => if i ∈ M then {i} else univ := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ M
    · rw [if_pos hi, mem_singleton]; exact (mem_filter.1 hf).2 i hi
    · rw [if_neg hi]; exact mem_univ _
  refine le_trans (card_le_card hsub) (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have : ∀ i, (if i ∈ M then ({i} : Finset (Fin l)) else univ).card = if i ∈ M then 1 else l := by
    intro i; split_ifs <;> simp
  simp only [this]
  rw [prod_ite, prod_const_one, one_mul, prod_const, Finset.filter_not, card_sdiff_of_subset
    (filter_subset _ _), card_univ, Fintype.card_fin]
  congr 2
  simp

/-- `∑_{π ∈ Π(J)} l^{|π|} ≤ 2^l l^l`. -/
theorem card_partitions_weighted :
    ∑ π : Finpartition (univ : Finset (Fin l)), l ^ π.parts.card ≤ 2 ^ l * l ^ l := by
  classical
  set T := (univ : Finset (Fin l → Fin l)).filter fun f => ∀ i ∈ univ.image f, f i = i with hT
  calc ∑ π : Finpartition (univ : Finset (Fin l)), l ^ π.parts.card
      = ∑ π : Finpartition (univ : Finset (Fin l)), l ^ (univ.image (blockMin π)).card := by
        simp only [card_image_blockMin]
    _ = ∑ f ∈ univ.image (blockMin (l := l)), l ^ (univ.image f).card := by
        rw [sum_image fun a _ b _ h => blockMin_injective h]
    _ ≤ ∑ f ∈ T, l ^ (univ.image f).card := by
        refine sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun _ _ _ => Nat.zero_le _
        obtain ⟨π, -, rfl⟩ := mem_image.1 hf
        exact mem_filter.2 ⟨mem_univ _, fun i hi => blockMin_fix π i hi⟩
    _ = ∑ M ∈ (univ : Finset (Fin l)).powerset, ∑ f ∈ T with univ.image f = M, l ^ M.card := by
        rw [← sum_fiberwise_of_maps_to (g := fun f => univ.image f) (t := (univ : Finset (Fin l)).powerset)
          (fun f _ => mem_powerset.2 (subset_univ _))]
        refine sum_congr rfl fun M _ => sum_congr rfl fun f hf => ?_
        rw [(mem_filter.1 hf).2]
    _ ≤ ∑ M ∈ (univ : Finset (Fin l)).powerset, l ^ (l - M.card) * l ^ M.card := by
        refine sum_le_sum fun M _ => ?_
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun f hf => ?_) (card_fix_le M))
        obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
        exact mem_filter.2 ⟨mem_univ _, fun i hi => (mem_filter.1 hf1).2 i (hf2 ▸ hi)⟩
    _ = ∑ M ∈ (univ : Finset (Fin l)).powerset, l ^ l := by
        refine sum_congr rfl fun M _ => ?_
        rw [← pow_add, Nat.sub_add_cancel]
        exact le_trans (card_le_univ M) (le_of_eq (Fintype.card_fin l))
    _ = 2 ^ l * l ^ l := by
        rw [sum_const, card_powerset, card_univ, Fintype.card_fin, smul_eq_mul]

end Count

section Entropy

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} {l : ℕ}

/-- For every random partition `Π` of `J = Fin l` (`l ≥ 1`): `H(Π) ≤ l log 2 + (log l) E d(Π)`. -/
theorem ent_partition_le (hP : IsLaw P) (Pi : Ω → Finpartition (univ : Finset (Fin l))) (hl : 1 ≤ l) :
    ent P Pi ≤ l * Real.log 2 + Real.log l * Entropy.expect P (fun ω => defect (Pi ω)) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hden : (0 : ℝ) < 2 ^ l * (l : ℝ) ^ l := by positivity
  set g : Finpartition (univ : Finset (Fin l)) → ℝ :=
    fun π => (l : ℝ) ^ π.parts.card / (2 ^ l * (l : ℝ) ^ l) with hg
  have hg0 : ∀ π, 0 ≤ g π := fun π => by rw [hg]; positivity
  have hgpos : ∀ π, 0 < g π := fun π => by rw [hg]; positivity
  have hsum : ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin l)))), g π ≤ 1 := by
    rw [hg, ← sum_div, div_le_one hden]
    have := card_partitions_weighted (l := l)
    exact_mod_cast this
  have h := ent_le_of_gibbs' hP Pi g hg0 (fun ω _ => hgpos _) univ (fun ω => mem_univ _) hsum
  have hrhs : ∀ ω, -Real.log (g (Pi ω)) = l * Real.log 2 + Real.log l * defect (Pi ω) := by
    intro ω
    rw [hg]
    simp only
    rw [Real.log_div (by positivity) hden.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, defect]
    ring
  simp only [hrhs] at h
  refine le_trans h (le_of_eq ?_)
  have e : ∑ x, P x * (l * Real.log 2 + Real.log l * defect (Pi x)) =
      l * Real.log 2 * ∑ x, P x + Real.log l * ∑ x, P x * defect (Pi x) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e, hP.2]; unfold Entropy.expect; ring

end Entropy

section Laws

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

lemma isLaw_iidLaw (n : ℕ) {q : Word V → ℝ} (hq : IsLaw q) : IsLaw (iidLaw (n := n) q) := by
  refine ⟨fun w => prod_nonneg fun a _ => hq.1 _, ?_⟩
  unfold iidLaw
  rw [← Fintype.sum_pow, hq.2, one_pow]

lemma isLaw_baseLaw (n : ℕ) {q : Word V → ℝ} (hq : IsLaw q) : IsLaw (baseLaw n q) := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) ^ l := by positivity
  refine ⟨fun y => div_nonneg ((isLaw_iidLaw n hq).1 _) hf.le, ?_⟩
  unfold baseLaw
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin, prod_const, card_univ, Fintype.card_fin]
  rw [← mul_sum, ← sum_div, (isLaw_iidLaw n hq).2]
  push_cast
  field_simp

lemma isLaw_coupling (n : ℕ) {q : Word V → ℝ} (hq : IsLaw q) : IsLaw (coupling n q) := by
  have hb := isLaw_baseLaw n hq
  refine ⟨fun ω => ?_, ?_⟩
  · unfold coupling; split_ifs
    · exact div_nonneg (mul_nonneg (hb.1 _) (hb.1 _)) (pr_nonneg hb _ _)
    · exact le_rfl
  · unfold coupling
    rw [Fintype.sum_prod_type]
    rw [← hb.2]
    refine sum_congr rfl fun y _ => ?_
    have : ∑ y' : Arr V n × Perms l n, (if shufOf n y = shufOf n y' then
        baseLaw n q y * baseLaw n q y' / pr (baseLaw n q) (shufOf n) (shufOf n y) else 0) =
        baseLaw n q y * (pr (baseLaw n q) (shufOf n) (shufOf n y) /
          pr (baseLaw n q) (shufOf n) (shufOf n y)) := by
      rw [mul_div_assoc', ← sum_filter]
      unfold pr
      rw [mul_sum, sum_div]
      refine sum_congr ?_ fun _ _ => rfl
      ext y'; simp [eq_comm]
    rw [this]
    rcases (hb.1 y).lt_or_eq with h | h
    · rw [div_self (pr_pos hb (shufOf n) h).ne', mul_one]
    · rw [← h, zero_mul]

end Laws

open LeanProofs.E142.ReplicaPermutation in
/-- Lemma 6.8(c) (eq. (sec6-pi-entropy)): `H_L(Π) ≤ (log_L l) E d(Π) + l log_L 2 + log_L(l+1)`. -/
theorem lemma_6_8_c : Lemma_6_8_c := by
  intro l V _ _ n _ hl q hq L hL
  have hQ : 0 < Real.log L := Real.log_pos hL
  have h := ent_partition_le (isLaw_coupling n hq) (partOf (V := V) (n := n)) hl
  have h1 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)])
  unfold expDefect
  rw [div_le_iff₀ hQ]
  have e : (Real.log l / Real.log L * Entropy.expect (coupling n q) (fun ω => defect (partOf ω)) +
      l * Real.log 2 / Real.log L + Real.log (l + 1) / Real.log L) * Real.log L =
      Real.log l * Entropy.expect (coupling n q) (fun ω => defect (partOf ω)) + l * Real.log 2 +
        Real.log (l + 1) := by
    field_simp
  rw [e]
  linarith

/-- Non-vacuity for Lemma 6.8: its hypotheses can be met (`l = n = 1`, one-letter alphabet, the point law). -/
theorem lemma_6_8_nonvacuous :
    IsLaw (fun _ : Word (fun _ : Fin 1 => Unit) => (1 : ℝ)) := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  simp

end LeanProofs.E142.ReplicaPermutation.Replica
