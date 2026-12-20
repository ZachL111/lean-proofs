import LeanProofs.OCP.DavenportCodes.Statements
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Proof of Lemma 3 of the davenport-codes paper (both inequalities). New in this library; the ported
`ParityBound.syndrome_bound` gives only the outer inequality.

The argument is the paper's: on a fiber of `f`, the matrix (matrix) is the identity, its rows lie in the span
`W_q` of products of at most `q` point indicators `[y_i = 0]`, `[y_i = 1]` on distinct coordinates, and that span
has dimension at most `∑_{j ≤ min(q,m)} 2^j C(m,j)`. -/

namespace LeanProofs.OCP.DavenportCodes.RankBound

open Finset Module

variable {m : ℕ}

abbrev Fn (m : ℕ) := (Fin m → ZMod 3) → ZMod 2

def pt : Bool → ZMod 3
  | true => 0
  | false => 1

def fac (o : Option Bool) (a : ZMod 3) : ZMod 2 :=
  match o with
  | none => 1
  | some c => if a = pt c then 1 else 0

def mono (g : Fin m → Option Bool) : Fn m := fun y => ∏ i, fac (g i) (y i)

def suppCard (g : Fin m → Option Bool) : ℕ := (univ.filter fun i => (g i).isSome).card

abbrev Idx (m k : ℕ) := {g : Fin m → Option Bool // suppCard g ≤ k}

def Wk (m k : ℕ) : Submodule (ZMod 2) (Fn m) := Submodule.span (ZMod 2) (Set.range fun g : Idx m k => mono g.1)

def ev (i : Fin m) (c : Bool) : Fn m := fun y => if y i = pt c then 1 else 0

theorem Wk_mono {k l : ℕ} (h : k ≤ l) : Wk m k ≤ Wk m l := by
  apply Submodule.span_mono
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g.1, g.2.trans h⟩, rfl⟩

theorem one_mem_W0 : (1 : Fn m) ∈ Wk m 0 := by
  apply Submodule.subset_span
  refine ⟨⟨fun _ => none, by simp [suppCard]⟩, ?_⟩
  funext y; simp [mono, fac]

/-- multiplying a monomial by a point indicator -/
theorem mono_mul_ev (g : Fin m → Option Bool) (i : Fin m) (c : Bool) :
    mono g * ev i c = 0 ∨ ∃ g' : Fin m → Option Bool, suppCard g' ≤ suppCard g + 1 ∧ mono g * ev i c = mono g' := by
  rcases hgi : g i with _ | c'
  · right
    refine ⟨Function.update g i (some c), ?_, ?_⟩
    · unfold suppCard
      calc (univ.filter fun j => (Function.update g i (some c) j).isSome).card
          ≤ (insert i (univ.filter fun j => (g j).isSome)).card := by
            apply card_le_card
            intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj
            by_cases hji : j = i
            · simp [hji]
            · simp [Function.update_of_ne hji] at hj; simp [hj]
        _ ≤ _ := card_insert_le _ _
    · funext y
      simp only [mono, ev, Pi.mul_apply]
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => fac (Function.update g i (some c) j) (y j)) (mem_univ i)]
      have : ∀ j ∈ univ.erase i, fac (Function.update g i (some c) j) (y j) = fac (g j) (y j) := by
        intro j hj
        rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [prod_congr rfl this, hgi]
      simp only [Function.update_self, fac]
      split_ifs <;> ring
  · by_cases hc : c' = c
    · right
      refine ⟨g, by omega, ?_⟩
      funext y
      simp only [mono, ev, Pi.mul_apply]
      rw [← mul_prod_erase univ _ (mem_univ i), hgi, hc]
      simp only [fac]
      split_ifs <;> ring
    · left
      funext y
      simp only [mono, ev, Pi.mul_apply, Pi.zero_apply]
      rw [← mul_prod_erase univ _ (mem_univ i), hgi]
      simp only [fac]
      have hpt : pt c' ≠ pt c := by
        cases c <;> cases c' <;> simp_all [pt]
      split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hpt | ring

theorem mul_ev_mem {k : ℕ} {f : Fn m} (hf : f ∈ Wk m k) (i : Fin m) (c : Bool) :
    f * ev i c ∈ Wk m (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rcases mono_mul_ev g.1 i c with h | ⟨g', hg', h⟩
    · rw [h]; exact Submodule.zero_mem _
    · rw [h]; exact Submodule.subset_span ⟨⟨g', by have := g.2; omega⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

/-- A function of one coordinate, multiplied into `W_k`, lands in `W_{k+1}`. -/
theorem mul_coord_mem {k : ℕ} {f : Fn m} (hf : f ∈ Wk m k) (i : Fin m) (φ : ZMod 3 → ZMod 2) :
    f * (fun y => φ (y i)) ∈ Wk m (k + 1) := by
  have key : (fun y : Fin m → ZMod 3 => φ (y i)) =
      φ 2 • (1 : Fn m) + (φ 0 - φ 2) • ev i true + (φ 1 - φ 2) • ev i false := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, ev]
    have h3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    have e0 : pt true = 0 := rfl
    have e1 : pt false = 1 := rfl
    rw [e0, e1]
    rcases h3 (y i) with h | h | h <;> rw [h]
    · rw [if_pos rfl, if_neg (by decide)]; ring
    · rw [if_neg (by decide), if_pos rfl]; ring
    · rw [if_neg (by decide), if_neg (by decide)]; ring
  rw [key, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Wk_mono (by omega) hf))
    (Submodule.smul_mem _ _ (mul_ev_mem hf i true))) (Submodule.smul_mem _ _ (mul_ev_mem hf i false))


variable {q : ℕ}

def D (x : Fin m → ZMod 3) (i : Fin m) (a : ZMod 3) : ZMod 2 := if x i = a then 0 else 1

def factor (b : Fin m → Fin q → ZMod 2) (x : Fin m → ZMod 3) (h : Fin q) : Fn m :=
  fun y => 1 + ∑ i, b i h * D x i (y i)

theorem prod_factor_mem (b : Fin m → Fin q → ZMod 2) (x : Fin m → ZMod 3) (T : Finset (Fin q)) :
    (fun y => ∏ h ∈ T, factor b x h y) ∈ Wk m T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have : (fun y : Fin m → ZMod 3 => ∏ h ∈ (∅ : Finset (Fin q)), factor b x h y) = 1 := by
      funext y; simp
    rw [this]; exact one_mem_W0
  | @insert h T hT ih =>
    rw [card_insert_of_notMem hT]
    have e : (fun y => ∏ h' ∈ insert h T, factor b x h' y) =
        (fun y => ∏ h' ∈ T, factor b x h' y) +
          ∑ i : Fin m, b i h • (((fun y => ∏ h' ∈ T, factor b x h' y) : Fn m) * fun y => D x i (y i)) := by
      funext y
      simp only [prod_insert hT, factor, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul]
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact Submodule.add_mem _ (Wk_mono (by omega) ih)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mul_coord_mem ih i (D x i)))


def row (b : Fin m → Fin q → ZMod 2) (x : Fin m → ZMod 3) : Fn m := fun y => ∏ h, factor b x h y

theorem row_mem (b : Fin m → Fin q → ZMod 2) (x : Fin m → ZMod 3) : row b x ∈ Wk m q := by
  have := prod_factor_mem b x univ
  rwa [card_univ, Fintype.card_fin] at this

theorem zmod2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

theorem row_apply {r : ℕ} {f : (Fin m → ZMod 3) → (Fin r → ZMod 3)} {b : Fin m → Fin q → ZMod 2}
    (sep : ∀ x y : Fin m → ZMod 3, x ≠ y → f x = f y → ∑ i ∈ univ.filter (fun i => x i ≠ y i), b i ≠ 0)
    {x y : Fin m → ZMod 3} (hxy : f x = f y) : row b x y = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [row, factor, D]
  · obtain ⟨k, hk⟩ : ∃ k, (∑ i ∈ univ.filter (fun i => x i ≠ y i), b i) k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact sep x y h hxy (funext hc)
    rw [Finset.sum_apply] at hk
    have hs : ∑ i, b i k * D x i (y i) = 1 := by
      rw [← zmod2_eq_one hk, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [D]
      split_ifs <;> simp_all
    apply Finset.prod_eq_zero (mem_univ k)
    simp only [factor, hs]
    decide

theorem fiber_le {r : ℕ} (f : (Fin m → ZMod 3) → (Fin r → ZMod 3)) (b : Fin m → Fin q → ZMod 2)
    (sep : ∀ x y : Fin m → ZMod 3, x ≠ y → f x = f y → ∑ i ∈ univ.filter (fun i => x i ≠ y i), b i ≠ 0)
    (z : Fin r → ZMod 3) : (univ.filter fun x => f x = z).card ≤ finrank (ZMod 2) (Wk m q) := by
  let X := {x : Fin m → ZMod 3 // f x = z}
  let res : Fn m →ₗ[ZMod 2] (X → ZMod 2) := LinearMap.pi fun x => LinearMap.proj x.1
  let resW := res.comp (Wk m q).subtype
  have hrange : LinearMap.range resW = ⊤ := by
    rw [eq_top_iff]
    rintro ψ -
    have hδ : ∀ x : X, (Pi.single x 1 : X → ZMod 2) ∈ LinearMap.range resW := by
      intro x
      refine ⟨⟨row b x.1, row_mem b x.1⟩, ?_⟩
      funext y
      simp only [resW, res, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply,
        LinearMap.proj_apply]
      rw [row_apply sep (x.2.trans y.2.symm), Pi.single_apply]
      by_cases hxy : y = x
      · subst hxy; simp
      · rw [if_neg hxy, if_neg (fun e => hxy (Subtype.ext e.symm))]
    have : ψ = ∑ x : X, ψ x • (Pi.single x 1 : X → ZMod 2) := by
      funext y; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hδ x)
  have h1 := LinearMap.finrank_range_le resW
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  calc (univ.filter fun x => f x = z).card = Fintype.card X := by
        rw [Fintype.card_subtype]
    _ ≤ _ := h1


theorem card_supp_eq (S : Finset (Fin m)) :
    (univ.filter fun g : Fin m → Option Bool => univ.filter (fun i => (g i).isSome) = S).card = 2 ^ S.card := by
  have e : (univ.filter fun g : Fin m → Option Bool => univ.filter (fun i => (g i).isSome) = S) =
      univ.filter fun g : Fin m → Option Bool => ∀ i, ((g i).isSome = true ↔ i ∈ S) := by
    ext g; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl i; simp
    · intro h; ext i; simp [h i]
  rw [e, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin m => Option Bool)
    (p := fun i o => (o.isSome = true ↔ i ∈ S))), Fintype.card_pi]
  have : ∀ i, Fintype.card {o : Option Bool // (o.isSome = true ↔ i ∈ S)} = if i ∈ S then 2 else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, iff_true, if_true]; decide
    · simp only [hi, iff_false, if_false]; decide
  simp only [this]
  rw [Finset.prod_ite_mem, univ_inter, Finset.prod_const]

theorem card_Idx (k : ℕ) : Fintype.card (Idx m k) = ∑ j ∈ range (min k m + 1), 2 ^ j * m.choose j := by
  rw [Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun g : Fin m → Option Bool => univ.filter (fun i => (g i).isSome))
    (t := (univ : Finset (Fin m)).powerset) (fun g _ => mem_powerset.mpr (subset_univ _))]
  have : ∀ S ∈ (univ : Finset (Fin m)).powerset,
      ((univ.filter fun g : Fin m → Option Bool => suppCard g ≤ k).filter
        fun g => univ.filter (fun i => (g i).isSome) = S).card = if S.card ≤ k then 2 ^ S.card else 0 := by
    intro S _
    rw [Finset.filter_filter]
    split_ifs with hS
    · rw [← card_supp_eq S]
      apply congrArg
      apply Finset.filter_congr
      intro g _
      simp only [suppCard]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hS, h⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro g - ⟨h1, h2⟩
      exact hS (h2 ▸ h1)
  rw [Finset.sum_congr rfl this, Finset.sum_powerset_apply_card (f := fun j => if j ≤ k then 2 ^ j else 0),
    card_univ, Fintype.card_fin]
  rw [← Finset.sum_filter_add_sum_filter_not (range (m + 1)) (fun j => j ≤ k)]
  have h0 : ∑ j ∈ (range (m + 1)).filter (fun j => ¬ j ≤ k), m.choose j • (if j ≤ k then 2 ^ j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(mem_filter.mp hj).2]
  rw [h0, add_zero]
  have hset : (range (m + 1)).filter (fun j => j ≤ k) = range (min k m + 1) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hset]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : j ≤ k := by simp only [mem_range] at hj; omega
  simp [this, mul_comm]

theorem main_bound {r : ℕ} (f : (Fin m → ZMod 3) → (Fin r → ZMod 3)) (b : Fin m → Fin q → ZMod 2)
    (sep : ∀ x y : Fin m → ZMod 3, x ≠ y → f x = f y → ∑ i ∈ univ.filter (fun i => x i ≠ y i), b i ≠ 0) :
    3 ^ m ≤ 3 ^ r * ∑ j ∈ range (min q m + 1), 2 ^ j * m.choose j := by
  have hW : finrank (ZMod 2) (Wk m q) ≤ Fintype.card (Idx m q) :=
    finrank_range_le_card (R := ZMod 2) (fun g : Idx m q => mono g.1)
  rw [← card_Idx]
  calc 3 ^ m = Fintype.card (Fin m → ZMod 3) := by simp
    _ = ∑ z : Fin r → ZMod 3, (univ.filter fun x => f x = z).card := by
        rw [← Finset.card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    _ ≤ ∑ _z : Fin r → ZMod 3, Fintype.card (Idx m q) :=
        Finset.sum_le_sum fun z _ => (fiber_le f b sep z).trans hW
    _ = 3 ^ r * Fintype.card (Idx m q) := by simp


theorem sum_le_pow (q m : ℕ) : ∑ j ∈ range (min q m + 1), 2 ^ j * m.choose j ≤ (2 * m + 1) ^ q := by
  rw [add_pow]; simp only [one_pow, Nat.cast_id]
  calc ∑ j ∈ range (min q m + 1), 2 ^ j * m.choose j
      ≤ ∑ j ∈ range (min q m + 1), (2 * m) ^ j * 1 * q.choose j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjq : j ≤ q := by simp only [mem_range] at hj; omega
        have h1 : 1 ≤ q.choose j := Nat.choose_pos hjq
        have h2 : m.choose j ≤ m ^ j := Nat.choose_le_pow m j
        calc 2 ^ j * m.choose j ≤ 2 ^ j * m ^ j := Nat.mul_le_mul_left _ h2
          _ = (2 * m) ^ j * 1 * 1 := by rw [mul_pow]; ring
          _ ≤ (2 * m) ^ j * 1 * q.choose j := Nat.mul_le_mul_left _ h1
    _ ≤ ∑ j ∈ range (q + 1), (2 * m) ^ j * 1 * q.choose j :=
        Finset.sum_le_sum_of_subset (by intro j; simp only [mem_range]; omega)

end LeanProofs.OCP.DavenportCodes.RankBound

namespace LeanProofs.OCP.DavenportCodes

open RankBound

theorem lemma_3 : Lemma_3 := by
  intro m r q f b sep
  exact ⟨main_bound f b sep, Nat.mul_le_mul_left _ (sum_le_pow q m)⟩

end LeanProofs.OCP.DavenportCodes
