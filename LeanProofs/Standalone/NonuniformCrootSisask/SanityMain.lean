import LeanProofs.Standalone.NonuniformCrootSisask.RmaxFacts
import LeanProofs.Standalone.NonuniformCrootSisask.Sanity
import LeanProofs.Standalone.NonuniformCrootSisask.Sharpness

/-!
# Sanity lemmas for the definitions of `StatementsMain.lean`, and non-vacuity witnesses
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

section General

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Mathlib's `ThreeAPFree` is the paper's 3-AP-freeness: `x + z = 2y` forces `x = y = z`. -/
theorem threeAPFree_iff_paper (A : Finset G) :
    ThreeAPFree (A : Set G) ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z := by
  constructor
  · intro h x hx y hy z hz hs
    rw [two_nsmul] at hs
    have hxy : x = y := h hx hy hz hs
    subst hxy
    exact ⟨rfl, (add_left_cancel hs).symm⟩
  · intro h x hx y hy z hz hs
    exact (h x hx y hy z hz (by rw [two_nsmul]; exact hs)).1

lemma ind_apply_mem {S : Finset G} {x : G} (hx : x ∈ S) : ind S x = 1 := by
  classical
  unfold ind; rw [if_pos hx]

lemma ind_apply_not_mem {S : Finset G} {x : G} (hx : x ∉ S) : ind S x = 0 := by
  classical
  unfold ind; rw [if_neg hx]

/-- `U_S` is a probability distribution for nonempty `S`. -/
theorem unif_isProbDist {S : Finset G} (hS : S.Nonempty) : IsProbDist (unif S) := by
  classical
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine ⟨fun x => by unfold unif; split_ifs <;> positivity, ?_⟩
  unfold unif
  rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']

/-- `h_S` is an `ℓ²`-unit vector for nonempty `S`. -/
theorem hunit_unit {S : Finset G} (hS : S.Nonempty) : ∑ x, hunit S x ^ 2 = 1 := sum_hunit_sq hS

/-- `q = Q * 1_A` takes values in `[0, 1]` (source line 254). -/
theorem qfun_mem_Icc {Q : G → ℝ} (hQ : IsProbDist Q) (A : Finset G) (x : G) :
    0 ≤ qfun Q A x ∧ qfun Q A x ≤ 1 := by
  refine ⟨?_, conv_le_of_le hQ (ind_le_one A) x⟩
  unfold qfun conv
  exact sum_nonneg fun y _ => mul_nonneg (hQ.1 y) (ind_nonneg A _)

/-- The paper's identity `r_1^unif = |A|⁻¹ ∑_{x ∈ A} q(x)` (source line 256). -/
theorem runif_eq_avg_qfun (Q : G → ℝ) {A : Finset G} (hA : A.Nonempty) :
    runif Q A = (∑ x ∈ A, qfun Q A x) / (A.card : ℝ) := by
  classical
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1 : bil Q (ind A) (ind A) = ∑ x ∈ A, qfun Q A x := by
    unfold bil qfun
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
    have : ∑ x ∈ univ.filter (fun x => x ∉ A), ind A x * conv Q (ind A) x = 0 :=
      sum_eq_zero fun x hx => by rw [ind_apply_not_mem (mem_filter.1 hx).2, zero_mul]
    rw [this, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact sum_congr rfl fun x hx => by rw [ind_apply_mem hx, one_mul]
  have h2 := bil_ind_self Q A
  rw [h1] at h2
  field_simp
  linarith

/-- `s_1 = 1` (source line 257: `∑ q = |A|`). -/
theorem smom_one {Q : G → ℝ} (hQ : IsProbDist Q) {A : Finset G} (hA : A.Nonempty) : smom Q A 1 = 1 := by
  classical
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold smom qfun conv
  simp only [pow_one]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ x, Q y * ind A (x - y) = Q y * A.card := by
    intro y
    rw [← mul_sum]
    congr 1
    rw [show (∑ x, ind A (x - y)) = ∑ x, ind A x from
      Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by simp [Equiv.subRight])]
    unfold ind; rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [this]
  rw [← sum_mul, hQ.2, one_mul, div_self hc.ne']

/-- `r_max^unif` is attained: it is the largest `⟨h_{A'}, Q * h_{A'}⟩` over nonempty `A' ⊆ A`. -/
theorem isGreatest_rmax (Q : G → ℝ) {A : Finset G} (hA : A.Nonempty) :
    IsGreatest ((fun S => runif Q S) '' {S : Finset G | S ⊆ A ∧ S.Nonempty}) (rmax A Q) := by
  obtain ⟨S, hSA, hS, hSr⟩ := rmax_mem Q hA
  refine ⟨⟨S, ⟨hSA, hS⟩, hSr⟩, ?_⟩
  rintro _ ⟨T, ⟨hTA, hT⟩, rfl⟩
  exact runif_le_rmax A Q hTA hT

/-- `Q^{⊗k}(G^k) = 1`. -/
theorem prodMass_univ {Q : G → ℝ} (hQ : IsProbDist Q) (k : ℕ) : prodMass Q (univ : Finset (Fin k → G)) = 1 := by
  unfold prodMass prodW
  rw [← Fintype.prod_sum (fun _ : Fin k => Q)]
  simp [hQ.2]

/-- The fiber of `G^k` itself is all of `G`. -/
theorem fiber_univ {k : ℕ} (u : Fin k → G) : fiber (univ : Finset (Fin k → G)) u = univ := by
  classical
  ext z; simp [fiber]

/-- `σ^{*0} * f = f` and `σ^{*1} * f = σ * f`. -/
theorem convPow_zero (σ f : G → ℝ) : convPow σ 0 f = f := rfl
theorem convPow_one (σ f : G → ℝ) : convPow σ 1 f = conv σ f := rfl

/-- `‖f‖_2 = √(∑ f²)`. -/
theorem lpn_two (f : G → ℝ) : lpn 2 f = Real.sqrt (∑ x, f x ^ 2) := by
  unfold lpn
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- The empty set of characters is dissociated; so is every subset of a dissociated set. -/
theorem isDissociated_empty : IsDissociated (∅ : Finset (AddChar G ℂ)) := by
  intro σ _ _ ξ hξ; simp at hξ

theorem IsDissociated.mono {Λ Λ' : Finset (AddChar G ℂ)} (h : IsDissociated Λ') (hsub : Λ ⊆ Λ') :
    IsDissociated Λ := by
  classical
  intro σ hσ hprod ξ hξ
  set σ' : AddChar G ℂ → ℤ := fun η => if η ∈ Λ then σ η else 0
  have hσ' : ∀ η, σ' η = -1 ∨ σ' η = 0 ∨ σ' η = 1 := fun η => by
    simp only [σ']; split_ifs; exacts [hσ η, Or.inr (Or.inl rfl)]
  have hprod' : ∏ η ∈ Λ', η ^ σ' η = 1 := by
    rw [← Finset.prod_subset hsub (fun η _ hη => by simp [σ', hη])]
    rw [← hprod]
    exact prod_congr rfl fun η hη => by simp [σ', hη]
  have := h σ' hσ' hprod' ξ (hsub hξ)
  simpa [σ', hξ] using this

/-- The trivial character is not in any dissociated set (paper: "in particular `0 ∉ Λ`"). -/
theorem one_not_mem_of_isDissociated {Λ : Finset (AddChar G ℂ)} (h : IsDissociated Λ) : (1 : AddChar G ℂ) ∉ Λ := by
  classical
  intro h1
  have := h (fun η => if η = 1 then 1 else 0) (fun η => by split_ifs <;> simp)
    (prod_eq_one fun η _ => by by_cases hη : η = 1 <;> simp [hη]) 1 h1
  simp at this

/-- `‖t‖_{ℝ/ℤ} = |t|` for `|t| < 1/2`. -/
theorem distZ_eq_abs {t : ℝ} (h1 : -(1 / 2) < t) (h2 : t < 1 / 2) : distZ t = |t| := by
  unfold distZ
  have : round t = 0 := by
    rw [round_eq, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [this]; simp

/-- `0 ∈ B(Λ, ρ)` for `ρ ≥ 0`, and `B(∅, ρ) = G`. -/
theorem zero_mem_bohrArg (Λ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : G) ∈ bohrArg Λ ρ := by
  classical
  simp only [bohrArg, mem_filter, mem_univ, true_and]
  intro ξ _
  rw [AddChar.map_zero_eq_one, Complex.arg_one, zero_div]
  simp [distZ, hρ]

theorem bohrArg_empty (ρ : ℝ) : bohrArg (∅ : Finset (AddChar G ℂ)) ρ = univ := by
  classical
  ext x; simp [bohrArg]

end General

/-! ### Non-vacuity witnesses -/

/-- Theorem 1: `G = ZMod 2`, `A = {0}`, `Q = δ₀`, `k = 1`. -/
theorem theorem_1_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (A : Finset G) (Q : G → ℝ) (k : ℕ),
      A.Nonempty ∧ IsProbDist Q ∧ 1 ≤ k :=
  ⟨ZMod 2, inferInstance, inferInstance, {0}, Qeps 1, 1, singleton_nonempty 0,
    qeps_isProbDist le_rfl zero_le_one, le_rfl⟩

/-- Theorem 2: `G = ZMod 2`, `Q = δ₀`, `A = {0}`, `h = 1_{0}`. -/
theorem theorem_2_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Q : G → ℝ) (A : Finset G) (h : G → ℝ),
      IsProbDist Q ∧ IsSymmPSD Q ∧ A.Nonempty ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, x ∉ A → h x = 0) ∧ ∑ x, h x ^ 2 = 1 := by
  refine ⟨ZMod 2, inferInstance, inferInstance, Qeps 1, {0}, hunit {0}, qeps_isProbDist le_rfl zero_le_one,
    qeps_isSymmPSD le_rfl zero_le_one, singleton_nonempty 0, ?_, ?_, hunit_unit (singleton_nonempty 0)⟩
  · intro x
    unfold hunit
    split_ifs <;> positivity
  · intro x hx
    unfold hunit
    rw [if_neg hx]

/-- Lemma 4.1: `G = ZMod 2`, `Q = δ₀`, `k = 1`, `𝒢 = G¹`. -/
theorem lemma_4_1_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Q : G → ℝ) (k : ℕ) (_ : 0 < k)
      (E : Finset (Fin k → G)), IsProbDist Q ∧ 1 / 2 ≤ prodMass Q E :=
  ⟨ZMod 2, inferInstance, inferInstance, Qeps 1, 1, one_pos, univ, qeps_isProbDist le_rfl zero_le_one, by
    rw [prodMass_univ (qeps_isProbDist le_rfl zero_le_one)]; norm_num⟩

/-- Lemma 4.2: `G = ZMod 2`, `T = {0}`, `ε₂ = 1`; for the `F_p` part `p = 3`, `n_p = 0`, `T = {0}`. -/
theorem lemma_4_2_nonvacuous :
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (T : Finset G) (ε₂ : ℝ),
      T.Nonempty ∧ 0 < ε₂ ∧ ε₂ ≤ 1) ∧
    (∃ (p : ℕ) (_ : NeZero p) (np : ℕ) (T : Finset (Fin np → ZMod p)) (ε₂ : ℝ),
      p.Prime ∧ 3 ≤ p ∧ T.Nonempty ∧ 0 < ε₂ ∧ ε₂ ≤ 1) :=
  ⟨⟨ZMod 2, inferInstance, inferInstance, {0}, 1, singleton_nonempty 0, one_pos, le_rfl⟩,
    ⟨3, inferInstance, 0, {0}, 1, Nat.prime_three, le_rfl, singleton_nonempty 0, one_pos, le_rfl⟩⟩

/-- Lemma 4.3: `G = ZMod 2`, `Λ = {1}` (the trivial character), `R = 1`, `ρ₀ = 1/4`. -/
theorem lemma_4_3_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Λ : Finset (AddChar G ℂ)), 1 ≤ Λ.card :=
  ⟨ZMod 2, inferInstance, inferInstance, {1}, by simp⟩

/-- Lemma 5.1: `p = 3`, `d = 0`, `A = ∅`. -/
theorem lemma_5_1_nonvacuous :
    ∃ (p : ℕ) (_ : NeZero p) (d : ℕ) (A : Finset (Fin d → ZMod p)),
      p.Prime ∧ 3 ≤ p ∧ ThreeAPFree (A : Set (Fin d → ZMod p)) :=
  ⟨3, inferInstance, 0, ∅, Nat.prime_three, le_rfl, by simp⟩

end LeanProofs.Standalone.NonuniformCrootSisask
