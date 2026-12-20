import LeanProofs.OCP.DavenportCodes.Simplex
import LeanProofs.OCP.DavenportCodes.RankBound


namespace LeanProofs.OCP.DavenportCodes

open Finset

/-- The balanced lift `{0, 1, 2} → {0, 1, -1}`. -/
def bal (c : ZMod 3) : ℤ := if c = 0 then 0 else if c = 1 then 1 else -1

theorem bal_signed (c : ZMod 3) : bal c = -1 ∨ bal c = 0 ∨ bal c = 1 := by
  unfold bal; split_ifs <;> simp

theorem bal_cast3 (c : ZMod 3) : ((bal c : ℤ) : ZMod 3) = c := by revert c; decide

theorem bal_cast2 (c : ZMod 3) : ((bal c : ℤ) : ZMod 2) = if c = 0 then 0 else 1 := by
  revert c; decide

theorem bal_eq_zero (c : ZMod 3) : bal c = 0 ↔ c = 0 := by revert c; decide

/-- Dissociation of `(b_i, a_i)` gives condition (sep) for `f(x) = ∑ x_i a_i` (paper, Section 2). -/
theorem sep_of_dissoc {m q r : ℕ} (b : Fin m → Fin q → ZMod 2) (a : Fin m → Fin r → ZMod 3)
    (h : Dissociated (fun i => (b i, a i))) : Separating (fun x => ∑ i, x i • a i) b := by
  intro x y hxy hf hsum
  let ε : Fin m → ℤ := fun i => bal (x i - y i)
  have key := h ε (fun i => bal_signed _) ?_
  · apply hxy
    funext i
    have := congrFun key i
    simpa [ε, bal_eq_zero, sub_eq_zero] using this
  · refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
      rw [← hsum, Finset.sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul (ZMod 2), bal_cast2]
      by_cases hi : x i = y i
      · simp [hi]
      · simp [hi, sub_eq_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
      have : ∑ i, ε i • a i = (∑ i, x i • a i) - ∑ i, y i • a i := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul (ZMod 3), bal_cast3, sub_smul]
      rw [this]
      exact sub_eq_zero.mpr hf

/-- The upper bound of Lemma 3 applied to a dissociated sequence of `C_2^q ⊕ C_3^r`. -/
theorem rank_bound_of_dissoc {m q r : ℕ} {g : Fin m → (Fin q → ZMod 2) × (Fin r → ZMod 3)}
    (h : Dissociated g) : 3 ^ m ≤ 3 ^ r * ∑ j ∈ range (min q m + 1), 2 ^ j * m.choose j ∧
      3 ^ m ≤ 3 ^ r * (2 * m + 1) ^ q := by
  have h' : Dissociated (fun i => ((g i).1, (g i).2)) := h
  have := lemma_3 m r q _ _ (sep_of_dissoc _ _ h')
  exact ⟨this.1, this.1.trans this.2⟩

theorem le_r_add_T {m r : ℕ} (h : 3 ^ m ≤ 3 ^ r * (2 * m + 1)) : m ≤ r + T r := by
  by_cases hm : m ≤ r
  · omega
  obtain ⟨t, rfl⟩ : ∃ t, m = r + t := ⟨m - r, by omega⟩
  rw [pow_add] at h
  have := le_T (r := r) (t := t) (Nat.le_of_mul_le_mul_left h (by positivity))
  omega

/-- The embedding `C_2 ⊕ C_3^r → C_2^1 ⊕ C_3^r`. -/
def toFin1 (r : ℕ) : ZMod 2 × (Fin r → ZMod 3) →+ (Fin 1 → ZMod 2) × (Fin r → ZMod 3) where
  toFun p := (fun _ => p.1, p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toFin1_injective (r : ℕ) : Function.Injective (toFin1 r) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toFin1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
  exact Prod.ext (congrFun h.1 0) h.2

theorem upper_one {m r : ℕ} {g : Fin m → ZMod 2 × (Fin r → ZMod 3)} (h : Dissociated g) :
    m ≤ r + T r := by
  have h1 : Dissociated (toFin1 r ∘ g) := DissocOn.map (ι := Fin m) h _ (toFin1_injective r)
  have := (rank_bound_of_dissoc h1).2
  rw [pow_one] at this
  exact le_r_add_T this

theorem dissocMax_binary (r : ℕ) : dissocMax (ZMod 2 × (Fin r → ZMod 3)) = r + T r := by
  apply le_antisymm
  · exact dissocMax_le fun m g hg => upper_one hg
  · obtain ⟨a, ha⟩ := Simplex.exists_dissociated r
    exact dissocMax_lt _ ha

theorem davenportPM_binary (r : ℕ) : davenportPM (ZMod 2 × (Fin r → ZMod 3)) = 1 + r + T r := by
  rw [davenportPM_eq, dissocMax_binary]; ring

theorem sum_signed_smul_one {ℓ : ℕ} {ε : Fin ℓ → ℤ} (hε : IsSigned ε) :
    ∑ i, ε i • (1 : ZMod 2) = ((univ.filter fun j => ε j ≠ 0).card : ZMod 2) := by
  simp only [zsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => Simplex.cast_two_signed (hε i))]
  simp [Finset.sum_ite, Finset.filter_not]

/-- A sequence of `C_3^r` has an even signed zero-sum iff `(1, a_i)` is not dissociated. -/
theorem even_iff_not_dissoc {ℓ r : ℕ} (a : Fin ℓ → Fin r → ZMod 3) :
    (∃ ε : Fin ℓ → ℤ, IsSigned ε ∧ ε ≠ 0 ∧ ∑ i, ε i • a i = 0 ∧
      Even (univ.filter fun i => ε i ≠ 0).card) ↔ ¬ Dissociated (fun i => ((1 : ZMod 2), a i)) := by
  constructor
  · rintro ⟨ε, hε, hne, hs, hev⟩ hd
    apply hne
    apply hd ε hε
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
      rw [sum_signed_smul_one hε, ZMod.natCast_eq_zero_iff_even]
      exact hev
    · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
      exact hs
  · intro hd
    simp only [Dissociated, not_forall] at hd
    obtain ⟨ε, hε, hs, hne⟩ := hd
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Prod.snd_sum, Prod.smul_snd,
      Prod.snd_zero] at h1 h2
    rw [sum_signed_smul_one hε, ZMod.natCast_eq_zero_iff_even] at h1
    exact ⟨ε, hε, hne, h2, h1⟩

theorem davenportEven_ternary (r : ℕ) : davenportEven (Fin r → ZMod 3) = 1 + r + T r := by
  have hS : ∀ ℓ, (∀ g : Fin ℓ → Fin r → ZMod 3, ∃ ε : Fin ℓ → ℤ, IsSigned ε ∧ ε ≠ 0 ∧
      ∑ i, ε i • g i = 0 ∧ Even (univ.filter fun i => ε i ≠ 0).card) ↔ r + T r < ℓ := by
    intro ℓ
    simp only [even_iff_not_dissoc]
    constructor
    · intro h
      by_contra hl
      push Not at hl
      obtain ⟨a, ha⟩ := Simplex.exists_dissociated r
      exact h _ (dissociated_prefix hl ha)
    · intro hl g hg
      have := upper_one hg
      omega
  unfold davenportEven
  apply le_antisymm
  · apply Nat.sInf_le
    exact (hS _).mpr (by omega)
  · refine le_csInf ⟨1 + r + T r, ?_⟩ ?_
    · exact (hS (1 + r + T r)).mpr (by omega)
    intro ℓ hℓ
    have := (hS ℓ).mp hℓ
    omega

/-- The first two assertions of Theorem 1. -/
theorem theorem_1_exact :
    (∀ r : ℕ, davenportPM (ZMod 2 × (Fin r → ZMod 3)) = 1 + r + T r ∧
      davenportEven (Fin r → ZMod 3) = 1 + r + T r) ∧
    (∀ r : ℕ, 1 + r + T r < 1 + Nat.log 2 (2 * 3 ^ r) ↔ 4 ≤ r) :=
  ⟨fun r => ⟨davenportPM_binary r, davenportEven_ternary r⟩, theorem_1_strict⟩

end LeanProofs.OCP.DavenportCodes
