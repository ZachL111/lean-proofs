import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# repeated-smoothing, Lemma 4: the iteration as a state machine over real numbers (definitions)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 362-565.
Only the scalar shadow of the proof is modelled: a state is `(a, v, m, ι)` (cap, log energy, point cost,
support index) together with a counter of host changes. Everything that the group, the functions, the shell
selection (9) and the sift (Lemma 3) decide is packed in `SiftData`, whose fields are exactly the inequalities
that the proof of Lemma 4 quotes from (6), (7), (9), (12) and (13). The proof's own choices (the moment `p`
and the side `X` or `Y`) are the constructors of the step relations in `Lemma4ScalarRun.lean`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

/-- Scalar shadow of a state `(f, q, β, a, V)` of the proof of Lemma 4 (table (12)): the cap `a`, the log
energy `v = log(β‖f*q‖₂²)`, the point cost `m`, the support index `ι` of (5), and the number of changes of
host so far. -/
structure L4State where
  a : ℝ
  v : ℝ
  m : ℝ
  idx : ℕ
  host : ℕ

/-- The gap `t = a - v`. -/
def L4State.t (s : L4State) : ℝ := s.a - s.v

/-- What the shell selection (9) (with `η₀ = 1/2`, `B₀ = 1`) and Lemma 3 give at a state `s`: the shell
height `b`, `U = log H`, `w`, the moment deficits `A_p` and, for each moment `p ≥ 1`, the log energies of the
two outputs. `C9` and `Cw` are the absolute constants in `v ≤ b + O(1)` and `w ≪ log(2 + min(b,t))` of (9).
Fields and their source:
* `one_le_b`, `b_le_a`, `b_le_U`, `shell_lo`, `shell_hi`, `v_le_b`, `w_le`: eq. (9), `b ≥ B₀ = 1`;
* `log16_le_w`: "`w ≥ log 16`" (l.444);
* `A_zero`, `A_concave`, `A_le`: eq. (6);
* `cost_ge`: `M_p ≤ min(e^{pa}, e^{p a_h})`, the reason for "the stated costs are at least `log 4`" (l.319);
* `vX_le`, `vY_le`: the caps `β'h ≤ e^{a_X}`, `βf ≤ e^a` of table (12);
* `pair`: the first inequality of (13). -/
structure SiftData (C9 Cw : ℝ) (s : L4State) where
  b : ℝ
  U : ℝ
  w : ℝ
  A : ℕ → ℝ
  vX : ℕ → ℝ
  vY : ℕ → ℝ
  one_le_b : 1 ≤ b
  b_le_a : b ≤ s.a
  b_le_U : b ≤ U
  shell_lo : s.v - w ≤ 2 * b - U
  shell_hi : 2 * b - U ≤ s.v
  v_le_b : s.v ≤ b + C9
  log16_le_w : Real.log 16 ≤ w
  w_le : w ≤ Cw * Real.log (2 + min b (s.a - s.v))
  A_zero : A 0 = 0
  A_concave : ∀ p, A (p + 2) - A (p + 1) ≤ A (p + 1) - A p
  A_le : ∀ p, 1 ≤ p → A p ≤ s.m + Real.log 2
  cost_ge : ∀ p, 0 ≤ A p + p * (min s.a U - b)
  vX_le : ∀ p, 1 ≤ p → vX p ≤ 2 * b - U
  vY_le : ∀ p, 1 ≤ p → vY p ≤ s.a
  pair : ∀ p, 1 ≤ p → 2 * (2 * b - U) - 2 * (A p - A (p - 1)) - Real.log 16 ≤ vX p + vY p

namespace SiftData

variable {C9 Cw : ℝ} {s : L4State} (d : SiftData C9 Cw s)

/-- The cap of the `X` alternative, `a_X = 2b - log H` (table (12)). -/
def aX : ℝ := 2 * d.b - d.U

/-- `m_X = log 4 + A_p + p(a - b)` (eq. (7)). -/
noncomputable def mX (p : ℕ) : ℝ := Real.log 4 + d.A p + p * (s.a - d.b)

/-- `m_Y = log 4 + A_p + p(log H - b)` (eq. (7) with `a_h = log H`). -/
noncomputable def mY (p : ℕ) : ℝ := Real.log 4 + d.A p + p * (d.U - d.b)

/-- The `X` alternative of table (12) at moment `p` with budget `m'`: cap `a_X`, new host `V_*` (index 0). -/
def stX (p : ℕ) (m' : ℝ) : L4State := ⟨d.aX, d.vX p, m', 0, s.host + 1⟩

/-- The `Y` alternative of table (12) at moment `p` with budget `m'`: same cap and host, index `ι + 1`. -/
def stY (p : ℕ) (m' : ℝ) : L4State := ⟨s.a, d.vY p, m', s.idx + 1, s.host⟩

end SiftData

/-- The potential `Ψ = m/W(λ)`, `W(λ) = (1/λ - 1/G)^ϑ`, `λ = t/a`, with `Ψ = 0` at `t = 0` (l.467-471). -/
noncomputable def psiPot (ϑ G m a t : ℝ) : ℝ := if t = 0 then 0 else m / (a / t - 1 / G) ^ ϑ

/-- Requirement (14) for a successor `s'` of `s`: `λ' < G` and `Ψ' ≤ (1-c)Ψ`. -/
def Good14 (ϑ G c : ℝ) (s s' : L4State) : Prop :=
  s'.t < G * s'.a ∧ psiPot ϑ G s'.m s'.a s'.t ≤ (1 - c) * psiPot ϑ G s.m s.a s.t

/-- The paper's reformulation of (14) (l.479-483): if `λ'/λ ≤ R_ϱ(m'/m)`, where
`R_ϱ(x) = 1/(ϱ + (1-ϱ)(x/(1-c))^{1/ϑ})` and `ϱ = λ/G`, then (14) holds. Written without divisions by `t'`. -/
theorem good_of_ratio {ϑ G c m a t m' a' t' : ℝ} (hϑ : 0 < ϑ) (hG : 0 < G) (hc1 : c < 1)
    (ha : 0 < a) (ht : 0 < t) (hlam : t < G * a) (hm : 0 < m)
    (ha' : 0 < a') (ht' : 0 ≤ t') (hm' : 0 < m')
    (h : t' * a * (t / (G * a) + (1 - t / (G * a)) * (m' / m / (1 - c)) ^ (1 / ϑ)) ≤ t * a') :
    t' < G * a' ∧ psiPot ϑ G m' a' t' ≤ (1 - c) * psiPot ϑ G m a t := by
  have hc' : 0 < 1 - c := by linarith
  have hW0 : 0 < a / t - 1 / G := by
    rw [sub_pos, div_lt_div_iff₀ hG ht]; linarith
  have hWp : 0 < (a / t - 1 / G) ^ ϑ := Real.rpow_pos_of_pos hW0 _
  have hPsi : psiPot ϑ G m a t = m / (a / t - 1 / G) ^ ϑ := by simp [psiPot, ht.ne']
  have hPsi0 : 0 ≤ psiPot ϑ G m a t := by rw [hPsi]; positivity
  set y := (m' / m / (1 - c)) ^ (1 / ϑ) with hy
  have hx : 0 < m' / m / (1 - c) := by positivity
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx _
  have hρ1 : 0 < 1 - t / (G * a) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hlam
  have hφ : 0 < t / (G * a) + (1 - t / (G * a)) * y := by positivity
  rcases ht'.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨by positivity, ?_⟩
    have : psiPot ϑ G m' a' 0 = 0 := by simp [psiPot]
    rw [this]; positivity
  · have hyϑ : y ^ ϑ = m' / m / (1 - c) := by
      rw [hy, ← Real.rpow_mul hx.le, one_div_mul_cancel hϑ.ne', Real.rpow_one]
    have key : (a / t - 1 / G) * y ≤ a' / t' - 1 / G := by
      have e1 : a / t * (t / (G * a) + (1 - t / (G * a)) * y) = 1 / G + (a / t - 1 / G) * y := by
        field_simp
      have e2 : a / t * (t / (G * a) + (1 - t / (G * a)) * y) ≤ a' / t' := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ ht hpos]
        nlinarith
      linarith
    have hW' : 0 < a' / t' - 1 / G := lt_of_lt_of_le (by positivity) key
    have hWp' : 0 < (a' / t' - 1 / G) ^ ϑ := Real.rpow_pos_of_pos hW' _
    constructor
    · rw [sub_pos, div_lt_div_iff₀ hG hpos] at hW'; linarith
    · have hP' : psiPot ϑ G m' a' t' = m' / (a' / t' - 1 / G) ^ ϑ := by simp [psiPot, hpos.ne']
      rw [hP', hPsi]
      have hpow : ((a / t - 1 / G) * y) ^ ϑ ≤ (a' / t' - 1 / G) ^ ϑ :=
        Real.rpow_le_rpow (by positivity) key hϑ.le
      rw [Real.mul_rpow hW0.le hy0.le, hyϑ] at hpow
      rw [div_le_iff₀ hWp']
      have e : (1 - c) * (m / (a / t - 1 / G) ^ ϑ) * ((a / t - 1 / G) ^ ϑ * (m' / m / (1 - c))) = m' := by
        generalize (a / t - 1 / G) ^ ϑ = W at hWp
        field_simp
      calc m' = (1 - c) * (m / (a / t - 1 / G) ^ ϑ) * ((a / t - 1 / G) ^ ϑ * (m' / m / (1 - c))) := e.symm
        _ ≤ (1 - c) * (m / (a / t - 1 / G) ^ ϑ) * (a' / t' - 1 / G) ^ ϑ :=
            mul_le_mul_of_nonneg_left hpow (by positivity)

end LeanProofs.E142.RepeatedSmoothing
