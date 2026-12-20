import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarAccount

/-!
# repeated-smoothing, Lemma 4: invariants along runs and the accounting (l.447-463, l.547-564)

`coarse_run`: along any run of Part 1 the cap does not increase, `v - μt` does not decrease, the gap decays
geometrically and is bounded below at the source of every step. `fine_run`: along any run of Part 2 the
potential decays geometrically and is bounded below at the source of every step, `a` loses at most a factor
`1 - 2G` per step. `l4_account`: both together, for every run "Part 1, then Part 2".
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.IterScalar

/-- An admissible input of Lemma 4, scalar part: `0 < a`, `κa ≤ v ≤ a`, `m ≥ 1`, and `a ≤ Ca·m`
(in the paper `a ≤ C₁L ≤ L² ≤ m`, so `Ca = 1` once `L ≥ C₁`). -/
structure L4Start (κ Ca : ℝ) (s0 : L4State) : Prop where
  a_pos : 0 < s0.a
  v_le : s0.v ≤ s0.a
  v_ge : κ * s0.a ≤ s0.v
  m_ge : 1 ≤ s0.m
  a_le : s0.a ≤ Ca * s0.m

/-- The invariant of Part 1. -/
def Inv1 (P : L4Par) (s0 s : L4State) : Prop :=
  s.a ≤ s0.a ∧ 0 ≤ s.t ∧ s.t ≤ s0.t ∧ s0.v - muC P.ξ * s0.t ≤ s.v - muC P.ξ * s.t ∧ s0.m ≤ s.m

theorem coarse_run {P : L4Par} (hC : CoarseCond P) {κ Ca : ℝ} (hκ : 0 < κ) {s0 : L4State}
    (h0 : L4Start κ Ca s0) {n : ℕ} {s : L4State} (hrun : Run (Coarse P) n s0 s) :
    Inv1 P s0 s ∧
    (1 ≤ n → P.G / 2 * (s0.v - muC P.ξ * s0.t) ≤ (1 - P.ξ) ^ (n - 1) * s0.t) ∧
    s.m ≤ K1c P Ca ^ n * s0.m ∧ s.idx ≤ s0.idx + n ∧ s.host ≤ s0.host + n := by
  obtain ⟨hμ0, _⟩ := muC_spec hC.ξ_pos hC.ξ_le
  have hm0 : 0 < s0.m := by linarith [h0.m_ge]
  have hCa0 : 0 ≤ Ca := by
    by_contra hneg; push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hm0
    linarith [h0.a_le, h0.a_pos]
  have hv0 : 0 ≤ s0.v := by nlinarith [h0.v_ge, h0.a_pos]
  have hK := K1c_ge hC hCa0
  have hI0 : Inv1 P s0 s0 := ⟨le_rfl, by unfold L4State.t; linarith [h0.v_le], le_rfl, le_rfl, le_rfl⟩
  have key : ∀ s s', Inv1 P s0 s → Coarse P s s' →
      Inv1 P s0 s' ∧ s'.t ≤ (1 - P.ξ) * s.t ∧ P.G / 2 * (s0.v - muC P.ξ * s0.t) ≤ s.t ∧
      s'.m ≤ K1c P Ca * s.m ∧ s'.idx ≤ s.idx + 1 ∧ s'.host ≤ s.host + 1 ∧ 0 ≤ s.m := by
    intro s s' hI hR
    obtain ⟨ha, ht, htt, hQ, hm⟩ := hI
    have hm1 : 1 ≤ s.m := h0.m_ge.trans hm
    have hCa : s.t ≤ Ca * s.m := by
      have h1 := mul_le_mul_of_nonneg_left hm hCa0
      have h2 := h0.a_le
      unfold L4State.t at *; linarith
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hR.facts hC hm1 hCa
    have hξt : (1 - P.ξ) * s.t ≤ s.t := by nlinarith [hC.ξ_pos]
    refine ⟨⟨f1.trans ha, f2, by linarith, by linarith, hm.trans f5⟩, f3, ?_, f6, f7, f8, by linarith⟩
    have hG2 : 0 ≤ P.G / 2 := by have := hC.G_pos; positivity
    have h1 : s0.v - muC P.ξ * s0.t ≤ s.a := by
      have : 0 ≤ muC P.ξ * s.t := mul_nonneg hμ0 ht
      unfold L4State.t at *; linarith
    have := mul_le_mul_of_nonneg_left h1 hG2
    linarith
  have g1 := Run.geometric (I := Inv1 P s0) (Ψ := L4State.t) (q := 1 - P.ξ)
    (Ψmin := P.G / 2 * (s0.v - muC P.ξ * s0.t)) (by linarith [hC.ξ_le])
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.1, (key s s' hI hR).2.2.1⟩) hrun hI0
  have g2 := Run.geometric (I := Inv1 P s0) (Ψ := L4State.m) (q := K1c P Ca) (Ψmin := 0)
    (by linarith)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.2.2.1, (key s s' hI hR).2.2.2.2.2.2⟩)
    hrun hI0
  have g3 := Run.nat_le (I := Inv1 P s0) (f := L4State.idx)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.2.2.2.1⟩) hrun hI0
  have g4 := Run.nat_le (I := Inv1 P s0) (f := L4State.host)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.2.2.2.2.1⟩) hrun hI0
  exact ⟨g1.1, g1.2.2, g2.2.1, g3.2, g4.2⟩

theorem psiPot_nonneg {ϑ G m a t : ℝ} (hG : 0 < G) (hm : 0 ≤ m) (ht0 : 0 ≤ t) (ht : t ≤ G * a) :
    0 ≤ psiPot ϑ G m a t := by
  unfold psiPot
  split_ifs with h
  · exact le_rfl
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have : 0 ≤ a / t - 1 / G := by
      rw [sub_nonneg, div_le_div_iff₀ hG htp]; linarith
    exact div_nonneg hm (Real.rpow_nonneg this _)

/-- At a state of Part 2 with `t > T`: `m ≤ Ψ (a₁/T)^ϑ` and `Ψ ≥ (a₁/T)^{-ϑ}` (l.548-551). -/
theorem psiPot_bounds {ϑ G m a t A1 T : ℝ} (hϑ : 0 < ϑ) (hG : 0 < G) (hT : 0 < T) (hTt : T < t)
    (htG : t < G * a) (haA : a ≤ A1) (hm : 1 ≤ m) :
    m ≤ psiPot ϑ G m a t * (A1 / T) ^ ϑ ∧ ((A1 / T) ^ ϑ)⁻¹ ≤ psiPot ϑ G m a t := by
  have ht : 0 < t := by linarith
  have ha : 0 < a := by
    by_contra hneg; push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hG.le hneg
    linarith
  have hb0 : 0 < a / t - 1 / G := by rw [sub_pos, div_lt_div_iff₀ hG ht]; linarith
  have hb1 : a / t - 1 / G ≤ A1 / T := by
    have h1 : a / t ≤ A1 / T := by
      rw [div_le_div_iff₀ ht hT]
      have e1 := mul_le_mul_of_nonneg_left hTt.le ha.le
      have e2 := mul_le_mul_of_nonneg_right haA ht.le
      linarith
    have : 0 < 1 / G := by positivity
    linarith
  have hW : 0 < (a / t - 1 / G) ^ ϑ := Real.rpow_pos_of_pos hb0 _
  have hZ : (a / t - 1 / G) ^ ϑ ≤ (A1 / T) ^ ϑ := Real.rpow_le_rpow hb0.le hb1 hϑ.le
  have hP : psiPot ϑ G m a t = m / (a / t - 1 / G) ^ ϑ := by simp [psiPot, ht.ne']
  rw [hP]
  constructor
  · calc m = m / (a / t - 1 / G) ^ ϑ * (a / t - 1 / G) ^ ϑ := (div_mul_cancel₀ m hW.ne').symm
      _ ≤ m / (a / t - 1 / G) ^ ϑ * (A1 / T) ^ ϑ := mul_le_mul_of_nonneg_left hZ (by positivity)
  · calc ((A1 / T) ^ ϑ)⁻¹ ≤ ((a / t - 1 / G) ^ ϑ)⁻¹ := inv_anti₀ hW hZ
      _ = 1 / (a / t - 1 / G) ^ ϑ := (one_div _).symm
      _ ≤ m / (a / t - 1 / G) ^ ϑ := div_le_div_of_nonneg_right hm hW.le

/-- "On entry `Ψ ≤ m`" (l.547): at `λ ≤ G/2 ≤ 1/2` the potential is at most the budget. -/
theorem psiPot_entry {ϑ G m a t : ℝ} (hϑ : 0 < ϑ) (hG0 : 0 < G) (hG1 : G ≤ 1) (hm : 0 ≤ m)
    (ht0 : 0 ≤ t) (ht : t ≤ G / 2 * a) : psiPot ϑ G m a t ≤ m := by
  unfold psiPot
  split_ifs with h
  · exact hm
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have h1 : 1 ≤ a / t - 1 / G := by
      have h2 : 2 / G ≤ a / t := by rw [div_le_div_iff₀ hG0 htp]; linarith
      have h3 : 1 ≤ 1 / G := by rw [le_div_iff₀ hG0]; linarith
      have h4 : 2 / G = 1 / G + 1 / G := by ring
      linarith
    exact div_le_self hm (Real.one_le_rpow h1 hϑ.le)

/-- The invariant of Part 2 (relative to its entry state `s1`). -/
def Inv2 (P : L4Par) (s1 s : L4State) : Prop :=
  0 < s.a ∧ s.a ≤ s1.a ∧ 0 ≤ s.t ∧ s.t < P.G * s.a ∧ 1 ≤ s.m ∧
  psiPot P.ϑ P.G s.m s.a s.t ≤ psiPot P.ϑ P.G s1.m s1.a s1.t ∧
  s.m ≤ max s1.m (K2c P * (psiPot P.ϑ P.G s1.m s1.a s1.t * (s1.a / P.T) ^ P.ϑ))

theorem fine_run {P : L4Par} (hC : L4Cond P) {s1 : L4State} (ha1 : 0 < s1.a) (ht1 : 0 ≤ s1.t)
    (htG : s1.t < P.G * s1.a) (hm1 : 1 ≤ s1.m) {n : ℕ} {s : L4State} (hrun : Run (Fine P) n s1 s) :
    Inv2 P s1 s ∧
    (1 ≤ n → ((s1.a / P.T) ^ P.ϑ)⁻¹ ≤ (1 - cStar P.ϑ) ^ (n - 1) * psiPot P.ϑ P.G s1.m s1.a s1.t) ∧
    (1 - 2 * P.G) ^ n * s1.a ≤ s.a ∧ s.idx ≤ s1.idx + n ∧ s.host ≤ s1.host + n := by
  have hϑ := hC.ϑ_gt
  have hϑ0 : 0 < P.ϑ := by linarith
  have hG := hC.G_pos
  have hG1 : P.G < 1 / 48 := lt_of_le_of_lt hC.G_le (GStar_lt hϑ)
  have hc0 := cStar_pos hϑ
  have hc1 := cStar_lt hϑ
  have hT0 : 0 < P.T := by linarith [hC.T_ge]
  have hK2 := K2c_ge hC
  have hI0 : Inv2 P s1 s1 := ⟨ha1, le_rfl, ht1, htG, hm1, le_rfl, le_max_left _ _⟩
  have key : ∀ s s', Inv2 P s1 s → Fine P s s' →
      Inv2 P s1 s' ∧
      psiPot P.ϑ P.G s'.m s'.a s'.t ≤ (1 - cStar P.ϑ) * psiPot P.ϑ P.G s.m s.a s.t ∧
      ((s1.a / P.T) ^ P.ϑ)⁻¹ ≤ psiPot P.ϑ P.G s.m s.a s.t ∧
      (1 - 2 * P.G) * s.a ≤ s'.a ∧ s'.idx ≤ s.idx + 1 ∧ s'.host ≤ s.host + 1 := by
    intro s s' hI hR
    obtain ⟨ha, hale, ht, htGs, hm, hΨ, hmax⟩ := hI
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := hR.facts hC ha hm
    obtain ⟨b1, b2⟩ := psiPot_bounds (A1 := s1.a) hϑ0 hG hT0 f10 f11 hale hm
    have hZ0 : 0 ≤ (s1.a / P.T) ^ P.ϑ := Real.rpow_nonneg (by positivity) _
    have hΨ0 : 0 ≤ psiPot P.ϑ P.G s.m s.a s.t := le_trans (inv_nonneg.2 hZ0) b2
    have hΨle : (1 - cStar P.ϑ) * psiPot P.ϑ P.G s.m s.a s.t ≤ psiPot P.ϑ P.G s.m s.a s.t := by
      nlinarith
    have ha' : 0 < s'.a := lt_of_lt_of_le (mul_pos (by linarith) ha) f2
    refine ⟨⟨ha', f1.trans hale, f3, f4, f6, by linarith, ?_⟩, f5, b2, f2, f8, f9⟩
    apply le_max_of_le_right
    calc s'.m ≤ K2c P * s.m := f7
      _ ≤ K2c P * (psiPot P.ϑ P.G s.m s.a s.t * (s1.a / P.T) ^ P.ϑ) :=
          mul_le_mul_of_nonneg_left b1 (by linarith)
      _ ≤ K2c P * (psiPot P.ϑ P.G s1.m s1.a s1.t * (s1.a / P.T) ^ P.ϑ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΨ hZ0) (by linarith)
  have g1 := Run.geometric (I := Inv2 P s1) (Ψ := fun s => psiPot P.ϑ P.G s.m s.a s.t)
    (q := 1 - cStar P.ϑ) (Ψmin := ((s1.a / P.T) ^ P.ϑ)⁻¹) (by linarith)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.1, (key s s' hI hR).2.2.1⟩) hrun hI0
  have g2 := Run.geometric (I := Inv2 P s1) (Ψ := fun s => -s.a) (q := 1 - 2 * P.G)
    (Ψmin := -s1.a) (by linarith)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, by have := (key s s' hI hR).2.2.2.1; linarith,
      by have := hI.2.1; linarith⟩) hrun hI0
  have g3 := Run.nat_le (I := Inv2 P s1) (f := L4State.idx)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.2.2.2.1⟩) hrun hI0
  have g4 := Run.nat_le (I := Inv2 P s1) (f := L4State.host)
    (fun s s' hI hR => ⟨(key s s' hI hR).1, (key s s' hI hR).2.2.2.2.2⟩) hrun hI0
  refine ⟨g1.1, g1.2.2, ?_, g3.2, g4.2⟩
  have := g2.2.1
  linarith

end LeanProofs.E142.RepeatedSmoothing
