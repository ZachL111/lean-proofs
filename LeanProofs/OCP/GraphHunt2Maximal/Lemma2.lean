import LeanProofs.OCP.GraphHunt2Maximal.Operator
import LeanProofs.OCP.GraphHunt2Maximal.CertCheck

/-!
# Lemma 2 of `graph-hunt-2/maximal`: `(R^256 e_0)_{-40} > 0.3393`

Route (the paper's, made exact): start from `z = 2^{32} e_0`; each pass computes, by a fraction-free sweep,
integers `X` with `A X = Δ · λ z` (checked row by row in the kernel), so `X/Δ = R z` exactly, and replaces `z`
by `⌊X/Δ⌋ ≤ R z`. Since `R` preserves order and is linear, after 256 passes `z_{-40} ≤ 2^{32} (R^{256} e_0)_{-40}`,
and the kernel computation gives `z_{-40} = 1457492055` (the paper's number). The paper rounds the exact
solution in the same way; `exact.py` computes without rounding.
-/

namespace LeanProofs.OCP.GraphHunt2Maximal

open Matrix Finset

lemma rw'_mul_two_pow (i : Fin 44) : rw' i * (2 : ℝ) ^ (i : ℕ) = (2 : ℝ) ^ (80 - (i : ℕ)) := by
  have hi : (i : ℕ) < 44 := i.2
  rw [rw', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, ← zpow_natCast (2 : ℝ) (i : ℕ),
    ← zpow_add₀ (two_ne_zero), ← zpow_natCast (2 : ℝ) (80 - (i : ℕ))]
  congr 1
  simp only [site]; push_cast [show (i : ℕ) ≤ 80 by omega]; ring

lemma cast_aN (i : ℕ) : (aN i : ℝ) = dN i + bN i + (if i = 0 then 0 else (bN (i - 1) : ℝ)) := by
  simp only [aN, bN, dN]; split_ifs with h
  · push_cast; ring
  · push_cast; rw [show 81 - i = 80 - (i - 1) by omega]

/-- Scaling: an accepted pass gives an exact solution of the real system. -/
theorem Amat_of_checkRows (z X : List ℕ) (h : checkRows z X 44 = true) :
    Amat *ᵥ (fun i : Fin 44 => (X.getD i 0 : ℝ) / Δ) = lam • fun i : Fin 44 => (z.getD i 0 : ℝ) := by
  have hrows : ∀ i < 44, rowOk z X i = true := by
    intro i hi
    have key : ∀ n, checkRows z X n = true → ∀ i < n, rowOk z X i = true := by
      intro n
      induction n with
      | zero => intro _ i hi; omega
      | succ n ih =>
        intro hc i hi
        simp only [checkRows, Bool.and_eq_true] at hc
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact ih hc.2 i hlt
        · exact hc.1
    exact key 44 h i hi
  have hΔ : (0 : ℝ) < Δ := by
    have : 0 < Δ := by decide +kernel
    exact_mod_cast this
  funext i
  have hrow := hrows i i.2
  simp only [rowOk, beq_iff_eq] at hrow
  rw [Amat_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hΔ' : (Δ : ℝ) ≠ 0 := hΔ.ne'
  set P : ℝ := (2 : ℝ) ^ (i : ℕ) with hPdef
  have hP : P ≠ 0 := by positivity
  set r := rw' i
  have hbi : (bN i : ℝ) = r * P := by simp only [bN]; push_cast; rw [hPdef, rw'_mul_two_pow]
  have hd : (dN i : ℝ) = lam * P := by simp [dN, lam, hPdef]
  set a : ℝ := (X.getD i 0 : ℝ)
  set zr : ℝ := (z.getD i 0 : ℝ)
  by_cases hi0 : (i : ℕ) = 0
  · have hlt : (i : ℕ) + 1 < 44 := by omega
    have hi43 : (i : ℕ) ≠ 43 := by omega
    rw [if_pos hi0, if_neg hi43, add_zero] at hrow
    rw [dif_pos hlt, dif_neg (by omega), add_zero]
    dsimp only
    set n : ℝ := (X.getD ((i : ℕ) + 1) 0 : ℝ)
    have h := congrArg (fun m : ℕ => (m : ℝ)) hrow
    simp only [Nat.cast_add, Nat.cast_mul] at h
    rw [cast_aN, if_pos hi0, add_zero, hd, hbi] at h
    rw [show lam * (a / Δ) + r * (a / Δ - n / Δ) = (lam * a + r * (a - n)) / Δ by ring, div_eq_iff hΔ']
    apply mul_left_cancel₀ hP
    linear_combination h
  · by_cases hi43 : (i : ℕ) = 43
    · have hpos : 0 < (i : ℕ) := by omega
      rw [if_neg hi0, if_pos hi43, add_zero] at hrow
      rw [dif_neg (by omega), dif_pos hpos, sub_zero]
      dsimp only
      set p : ℝ := (X.getD ((i : ℕ) - 1) 0 : ℝ)
      have hb1 : (bN ((i : ℕ) - 1) : ℝ) = 2 * r * P := by
        simp only [bN]; push_cast
        rw [mul_assoc, hPdef, rw'_mul_two_pow, show 80 - ((i : ℕ) - 1) = (80 - (i : ℕ)) + 1 by omega,
          pow_succ]; ring
      have h := congrArg (fun m : ℕ => (m : ℝ)) hrow
      simp only [Nat.cast_add, Nat.cast_mul] at h
      rw [cast_aN, if_neg hi0, hd, hbi, hb1] at h
      rw [show lam * (a / Δ) + r * (a / Δ) + 2 * r * (a / Δ - p / Δ) =
        (lam * a + r * a + 2 * r * (a - p)) / Δ by ring, div_eq_iff hΔ']
      apply mul_left_cancel₀ hP
      linear_combination h
    · have hpos : 0 < (i : ℕ) := by omega
      have hlt : (i : ℕ) + 1 < 44 := by omega
      rw [if_neg hi0, if_neg hi43] at hrow
      rw [dif_pos hlt, dif_pos hpos]
      dsimp only
      set n : ℝ := (X.getD ((i : ℕ) + 1) 0 : ℝ)
      set p : ℝ := (X.getD ((i : ℕ) - 1) 0 : ℝ)
      have hb1 : (bN ((i : ℕ) - 1) : ℝ) = 2 * r * P := by
        simp only [bN]; push_cast
        rw [mul_assoc, hPdef, rw'_mul_two_pow, show 80 - ((i : ℕ) - 1) = (80 - (i : ℕ)) + 1 by omega,
          pow_succ]; ring
      have h := congrArg (fun m : ℕ => (m : ℝ)) hrow
      simp only [Nat.cast_add, Nat.cast_mul] at h
      rw [cast_aN, if_neg hi0, hd, hbi, hb1] at h
      rw [show lam * (a / Δ) + r * (a / Δ - n / Δ) + 2 * r * (a / Δ - p / Δ) =
        (lam * a + r * (a - n) + 2 * r * (a - p)) / Δ by ring, div_eq_iff hΔ']
      apply mul_left_cancel₀ hP
      linear_combination h

/-- Soundness of the chain of passes. -/
theorem chain_sound : ∀ (n : ℕ) (z z' : List ℕ), chain n z = some z' →
    ∀ i : Fin 44, (z'.getD i 0 : ℝ) ≤ (Rop^[n] fun i : Fin 44 => (z.getD i 0 : ℝ)) i := by
  intro n
  induction n with
  | zero =>
    intro z z' h i
    simp only [chain, Option.some.injEq] at h
    subst h; exact le_rfl
  | succ n ih =>
    intro z z' h i
    simp only [chain] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hcheck, hlen⟩ := hc
    have hsol := eq_Rop_of_Amat _ _ (Amat_of_checkRows z (sweep z) hcheck)
    have hle : ∀ j : Fin 44, (((sweep z).map (· / Δ)).getD j 0 : ℝ) ≤
        (Rop fun i : Fin 44 => (z.getD i 0 : ℝ)) j := by
      intro j
      rw [← hsol]
      have : ((sweep z).map (· / Δ)).getD j 0 = (sweep z).getD j 0 / Δ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
        cases (sweep z)[(j : ℕ)]? <;> simp
      rw [this]
      exact Nat.cast_div_le
    calc (z'.getD i 0 : ℝ) ≤ (Rop^[n] fun j : Fin 44 => (((sweep z).map (· / Δ)).getD j 0 : ℝ)) i :=
          ih _ z' h i
      _ ≤ (Rop^[n] (Rop fun i : Fin 44 => (z.getD i 0 : ℝ))) i := Rop_iterate_mono n hle i
      _ = _ := by rw [Function.iterate_succ_apply]

lemma z0_getD : ∀ i : Fin 44, z0.getD i 0 = if (i : ℕ) = 40 then 2 ^ 32 else 0 := by decide

/-- **Lemma 2.** `(R^{256} e_0)_{-40} > 0.3393`. -/
theorem lemma_2 : Lemma_2 := by
  obtain ⟨zf, hzf, hval⟩ := Option.map_eq_some_iff.1 chain_value
  have hs := chain_sound 256 z0 zf hzf 0
  rw [show ((0 : Fin 44) : ℕ) = 0 from rfl, hval] at hs
  have hz0 : (fun i : Fin 44 => (z0.getD i 0 : ℝ)) = (2 ^ 32 : ℝ) • e0 := by
    funext i
    rw [z0_getD, Pi.smul_apply, e0, smul_eq_mul]
    by_cases h : (i : ℕ) = 40
    · have : i = 40 := Fin.ext h
      subst this; simp; norm_num
    · have : i ≠ 40 := fun h' => h (by rw [h']; rfl)
      simp [h, this]
  rw [hz0, Rop_iterate_smul, Pi.smul_apply, smul_eq_mul] at hs
  unfold Lemma_2
  push_cast at hs
  linarith

end LeanProofs.OCP.GraphHunt2Maximal
