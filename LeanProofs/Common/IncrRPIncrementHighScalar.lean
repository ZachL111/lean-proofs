import LeanProofs.Common.IncrRSLemma4ScalarInvariants


/-!
# replica-permutation, Lemma 2.4: Step 2 and Step 6 (the accounting) over the real numbers

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, l.465-666.
* Step 2 (l.498-513) is, word for word, Part 1 of Lemma 4 of repeated-smoothing; its model is the relation
  `RepeatedSmoothing.Coarse` and its accounting is `RepeatedSmoothing.coarse_run` (with `Ca = C₁`, because
  here `t ≤ a ≤ C₁U ≤ C₁m`).
* Steps 3 to 5 prove the "local contraction claim" (l.527-535) by analysis; it is not bookkeeping. Here it
  is the transition `Group`: its constructor carries exactly the hypotheses (eq. "local-hyp", at a boundary
  that is not an exit) and the conclusions (eq. "local-conc", budgets `≤ K m`, at most `K` steps) of the claim.
* Step 6 (l.660-665) is `group_run` and `rp_account`.
-/

namespace LeanProofs.IncrRP

open LeanProofs.IterScalar
open LeanProofs.IncrRS

/-- The constants of the local contraction claim (`K, c, G₀, T₀` depend only on `B`) and of Step 6. -/
structure RPPar where
  B : ℝ
  K : ℕ
  c : ℝ
  G0 : ℝ
  T0 : ℝ
  T : ℝ
  η : ℝ
  G : ℝ

structure RPCond (P : RPPar) : Prop where
  B_pos : 0 < P.B
  B_lt : P.B < 1
  K_pos : 1 ≤ P.K
  c_pos : 0 < P.c
  c_lt : P.c < 1
  G_pos : 0 < P.G
  G_le : P.G ≤ P.G0
  KG0 : (P.K : ℝ) * P.G0 < 1 / 10
  T0_gt : 1 < P.T0
  T_ge : P.T0 ≤ P.T
  η_pos : 0 < P.η
  η_le : P.η ≤ 1
  hG : 100 * P.G / P.η ≤ P.G0

/-- The potential `Ψ = m/(λ^{-B} - G^{-B})`, `λ = t/a`, with `Ψ = 0` at `λ = 0` (l.516-519). -/
noncomputable def psiB (B G m a t : ℝ) : ℝ := if t = 0 then 0 else m / ((a / t) ^ B - (1 / G) ^ B)

/-- One group of Step 6: from a boundary state at which neither exit applies (`t > T`, `λ < G`,
`m > ηa/100`), the endpoint given by the local contraction claim. -/
inductive Group (P : RPPar) : L4State → L4State → Prop
  | mk (s s' : L4State) (hT : P.T < s.t) (hG : s.t < P.G * s.a) (hE : P.η * s.a / 100 < s.m)
      (ha : (1 - P.K * P.G) * s.a ≤ s'.a) (ha' : s'.a ≤ s.a) (ht : 0 ≤ s'.t)
      (hlam : s'.t < P.G * s'.a)
      (hΨ : psiB P.B P.G s'.m s'.a s'.t ≤ (1 - P.c) * psiB P.B P.G s.m s.a s.t)
      (hm1 : 1 ≤ s'.m) (hm : s'.m ≤ P.K * s.m) (hidx : s'.idx ≤ s.idx + P.K)
      (hhost : s'.host ≤ s.host + P.K) : Group P s s'

/-- The hypotheses "local-hyp" of the claim hold at every boundary that is not an exit (l.661):
`t > T₀` and `t/m ≤ G₀`. -/
theorem local_hyp {P : RPPar} (hC : RPCond P) {s : L4State} (ha : 0 < s.a) (hT : P.T < s.t)
    (hG : s.t < P.G * s.a) (hE : P.η * s.a / 100 < s.m) : P.T0 < s.t ∧ s.t ≤ P.G0 * s.m := by
  refine ⟨lt_of_le_of_lt hC.T_ge hT, ?_⟩
  have hη := hC.η_pos
  have h1 : 100 * P.G ≤ P.G0 * P.η := by have := hC.hG; rwa [div_le_iff₀ hη] at this
  have h2 : P.G0 * (P.η * s.a / 100) ≤ P.G0 * s.m :=
    mul_le_mul_of_nonneg_left hE.le (by have := hC.G_pos; linarith [hC.G_le])
  have h3 : 100 * P.G * s.a ≤ P.G0 * P.η * s.a := mul_le_mul_of_nonneg_right h1 ha.le
  nlinarith

theorem psiB_nonneg {B G m a t : ℝ} (hB : 0 < B) (hG : 0 < G) (hm : 0 ≤ m) (ht0 : 0 ≤ t)
    (ht : t ≤ G * a) : 0 ≤ psiB B G m a t := by
  unfold psiB
  split_ifs with h
  · exact le_rfl
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have h1 : 1 / G ≤ a / t := by rw [div_le_div_iff₀ hG htp]; linarith
    have h2 : (1 / G) ^ B ≤ (a / t) ^ B := Real.rpow_le_rpow (by positivity) h1 hB.le
    exact div_nonneg hm (by linarith)

/-- At a boundary with `t > T`: `m ≤ Ψ (a₁/T)^B` and `Ψ ≥ (a₁/T)^{-B}` (l.663). -/
theorem psiB_bounds {B G m a t A1 T : ℝ} (hB : 0 < B) (hG : 0 < G) (hT : 0 < T) (hTt : T < t)
    (htG : t < G * a) (haA : a ≤ A1) (hm : 1 ≤ m) :
    m ≤ psiB B G m a t * (A1 / T) ^ B ∧ ((A1 / T) ^ B)⁻¹ ≤ psiB B G m a t := by
  have ht : 0 < t := by linarith
  have ha : 0 < a := by
    by_contra hneg; push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hG.le hneg
    linarith
  have hlt : 1 / G < a / t := by rw [div_lt_div_iff₀ hG ht]; linarith
  have hW : 0 < (a / t) ^ B - (1 / G) ^ B := sub_pos.2 (Real.rpow_lt_rpow (by positivity) hlt hB)
  have h1 : a / t ≤ A1 / T := by
    rw [div_le_div_iff₀ ht hT]
    have e1 := mul_le_mul_of_nonneg_left hTt.le ha.le
    have e2 := mul_le_mul_of_nonneg_right haA ht.le
    linarith
  have hZ : (a / t) ^ B - (1 / G) ^ B ≤ (A1 / T) ^ B := by
    have e1 : (a / t) ^ B ≤ (A1 / T) ^ B := Real.rpow_le_rpow (by positivity) h1 hB.le
    have e2 : 0 ≤ (1 / G) ^ B := Real.rpow_nonneg (by positivity) _
    linarith
  have hP : psiB B G m a t = m / ((a / t) ^ B - (1 / G) ^ B) := by simp [psiB, ht.ne']
  rw [hP]
  constructor
  · calc m = m / ((a / t) ^ B - (1 / G) ^ B) * ((a / t) ^ B - (1 / G) ^ B) :=
        (div_mul_cancel₀ m hW.ne').symm
      _ ≤ m / ((a / t) ^ B - (1 / G) ^ B) * (A1 / T) ^ B :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
  · calc ((A1 / T) ^ B)⁻¹ ≤ ((a / t) ^ B - (1 / G) ^ B)⁻¹ := inv_anti₀ hW hZ
      _ = 1 / ((a / t) ^ B - (1 / G) ^ B) := (one_div _).symm
      _ ≤ m / ((a / t) ^ B - (1 / G) ^ B) := div_le_div_of_nonneg_right hm hW.le

/-- "On entry to the contraction phase `Ψ ≤ m (log U)^{O(1)}`" (l.663): at `λ ≤ G/2`, `Ψ ≤ m/(2^B - 1)`. -/
theorem psiB_entry {B G m a t : ℝ} (hB : 0 < B) (hG0 : 0 < G) (hG1 : G ≤ 1) (hm : 0 ≤ m)
    (ht0 : 0 ≤ t) (ht : t ≤ G / 2 * a) : psiB B G m a t ≤ m / ((2 : ℝ) ^ B - 1) := by
  have h2B : 1 < (2 : ℝ) ^ B := Real.one_lt_rpow (by norm_num) hB
  unfold psiB
  split_ifs with h
  · exact div_nonneg hm (by linarith)
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have h1 : 2 * (1 / G) ≤ a / t := by
      rw [← mul_div_assoc, div_le_div_iff₀ hG0 htp]; linarith
    have h2 : (2 * (1 / G)) ^ B ≤ (a / t) ^ B := Real.rpow_le_rpow (by positivity) h1 hB.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
    have h3 : 1 ≤ (1 / G) ^ B := Real.one_le_rpow (by rw [le_div_iff₀ hG0]; linarith) hB.le
    have h4 : (2 : ℝ) ^ B - 1 ≤ (a / t) ^ B - (1 / G) ^ B := by nlinarith
    exact div_le_div_of_nonneg_left hm (by linarith) h4

/-- The invariant of Step 6 (relative to the entry state `s1`). -/
def InvG (P : RPPar) (s1 s : L4State) : Prop :=
  0 < s.a ∧ s.a ≤ s1.a ∧ 0 ≤ s.t ∧ s.t < P.G * s.a ∧ 1 ≤ s.m ∧
  psiB P.B P.G s.m s.a s.t ≤ psiB P.B P.G s1.m s1.a s1.t ∧
  s.m ≤ max s1.m (P.K * (psiB P.B P.G s1.m s1.a s1.t * (s1.a / P.T) ^ P.B))

/-- **Step 6 along any run of groups** (l.663-664). -/
theorem group_run {P : RPPar} (hC : RPCond P) {s1 : L4State} (ha1 : 0 < s1.a) (ht1 : 0 ≤ s1.t)
    (htG : s1.t < P.G * s1.a) (hm1 : 1 ≤ s1.m) {n : ℕ} {s : L4State} (hrun : Run (Group P) n s1 s) :
    InvG P s1 s ∧
    (1 ≤ n → ((s1.a / P.T) ^ P.B)⁻¹ ≤ (1 - P.c) ^ (n - 1) * psiB P.B P.G s1.m s1.a s1.t) ∧
    (1 - P.K * P.G) ^ n * s1.a ≤ s.a ∧ s.idx ≤ s1.idx + n * P.K ∧ s.host ≤ s1.host + n * P.K := by
  have hB := hC.B_pos
  have hG := hC.G_pos
  have hT0 : 0 < P.T := by linarith [hC.T0_gt, hC.T_ge]
  have hK1 : (1 : ℝ) ≤ P.K := by exact_mod_cast hC.K_pos
  have hKG : (P.K : ℝ) * P.G < 1 / 10 := by
    have := mul_le_mul_of_nonneg_left hC.G_le (by linarith : (0 : ℝ) ≤ P.K)
    linarith [hC.KG0]
  have hI0 : InvG P s1 s1 := ⟨ha1, le_rfl, ht1, htG, hm1, le_rfl, le_max_left _ _⟩
  have key : ∀ s s', InvG P s1 s → Group P s s' →
      InvG P s1 s' ∧
      psiB P.B P.G s'.m s'.a s'.t ≤ (1 - P.c) * psiB P.B P.G s.m s.a s.t ∧
      ((s1.a / P.T) ^ P.B)⁻¹ ≤ psiB P.B P.G s.m s.a s.t ∧
      (1 - P.K * P.G) * s.a ≤ s'.a ∧ s'.idx ≤ s.idx + P.K ∧ s'.host ≤ s.host + P.K := by
    intro s s' hI hR
    obtain ⟨ha, hale, ht, htGs, hm, hΨ, hmax⟩ := hI
    cases hR with
    | mk hT hGa hE f2 f1 f3 f4 f5 f6 f7 f8 f9 =>
      obtain ⟨b1, b2⟩ := psiB_bounds (A1 := s1.a) hB hG hT0 hT hGa hale hm
      have hZ0 : 0 ≤ (s1.a / P.T) ^ P.B := Real.rpow_nonneg (by positivity) _
      have hΨ0 : 0 ≤ psiB P.B P.G s.m s.a s.t := le_trans (inv_nonneg.2 hZ0) b2
      have hΨle : (1 - P.c) * psiB P.B P.G s.m s.a s.t ≤ psiB P.B P.G s.m s.a s.t := by
        nlinarith [hC.c_pos]
      have ha' : 0 < s'.a := lt_of_lt_of_le (mul_pos (by linarith) ha) f2
      refine ⟨⟨ha', f1.trans hale, f3, f4, f6, by linarith, ?_⟩, f5, b2, f2, f8, f9⟩
      apply le_max_of_le_right
      calc s'.m ≤ P.K * s.m := f7
        _ ≤ P.K * (psiB P.B P.G s.m s.a s.t * (s1.a / P.T) ^ P.B) :=
            mul_le_mul_of_nonneg_left b1 (by linarith)
        _ ≤ P.K * (psiB P.B P.G s1.m s1.a s1.t * (s1.a / P.T) ^ P.B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΨ hZ0) (by linarith)
  have g1 := Run.geometric (I := InvG P s1) (Ψ := fun s => psiB P.B P.G s.m s.a s.t)
    (q := 1 - P.c) (Ψmin := ((s1.a / P.T) ^ P.B)⁻¹) (by linarith [hC.c_lt])
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.1, (key s s' hI hR).2.2.1⟩) hrun hI0
  have g2 := Run.geometric (I := InvG P s1) (Ψ := fun s => -s.a) (q := 1 - P.K * P.G)
    (Ψmin := -s1.a) (by linarith)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, by have := (key s s' hI hR).2.2.2.1; linarith,
      by have := hI.2.1; linarith⟩) hrun hI0
  have g3 := Run.nat_le_mul (I := InvG P s1) (f := L4State.idx) (c := P.K)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.2.2.2.1⟩) hrun hI0
  have g4 := Run.nat_le_mul (I := InvG P s1) (f := L4State.host) (c := P.K)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.2.2.2.2⟩) hrun hI0
  refine ⟨g1.1, g1.2.2, ?_, g3.2, g4.2⟩
  have := g2.2.1
  linarith

end LeanProofs.IncrRP
