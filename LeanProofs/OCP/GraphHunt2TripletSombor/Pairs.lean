import LeanProofs.OCP.GraphHunt2TripletSombor.Balance

/-! Copied from open-conjectures-public problems/graph-hunt-2/triplet-sombor/lean/Triplet/Pairs.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Sharp scalar bound for the two endpoint degrees of an edge. -/
namespace LeanProofs.OCP.GraphHunt2TripletSombor
noncomputable section

def optimum (n : ℕ) : ℝ := pair (n/2 : ℕ) (n-n/2 : ℕ)

def Balanced (n a b : ℕ) : Prop :=
  (a=n/2 ∧ b=n-n/2) ∨ (b=n/2 ∧ a=n-n/2)

variable {n a b : ℕ}

theorem Balanced.flip (h : Balanced n a b) : Balanced n b a := h.symm

theorem Balanced.total (h : Balanced n a b) : a+b=n := by
  unfold Balanced at h
  omega

theorem opt_pos (h : 4 ≤ n) : 0 < optimum n :=
  pair_pos (by exact_mod_cast (show 1 < n/2 by omega))
    (by exact_mod_cast (show 1 ≤ n-n/2 by omega))

private theorem small :
    pair (1:ℝ) 3 < pair 2 2 := by
  have ht : rad 3 1 < rad 2 2 := by
    apply Real.sqrt_lt_sqrt (by norm_num)
    norm_num
  unfold pair
  nlinarith only [ht,rad_pos (show (0:ℝ)<2 by norm_num) 2]

private theorem left_strict (hn : 4 ≤ n) (ha : 1 ≤ a)
    (sum : a+b=n) (lt : a<n/2) : pair a b < optimum n := by
  by_cases h : n=4
  · subst n
    have aa : a = 1 := by omega
    have bb : b = 3 := by omega
    rw [aa,bb]
    simpa [optimum] using small
  have hp : a*b < (n/2)*(n-n/2) := by
    have H : 0 < (n/2-a)*((n-n/2)-a) := Nat.mul_pos (by omega) (by omega)
    have p : (n/2-a)+a=n/2 := by omega
    have q : ((n-n/2)-a)+a=n-n/2 := by omega
    have s : (n/2-a)+((n-n/2)-a)+a = b := by omega
    calc
      a*b < a*b + (n/2-a)*((n-n/2)-a) := Nat.lt_add_of_pos_right H
      _ = (n/2)*(n-n/2) := by
        rw [← s]
        refine Eq.trans ?_ (congrArg₂ (· * ·) p q)
        ring
  apply pair_inc
  · exact_mod_cast (show 5 ≤ a+b by omega)
  · exact_mod_cast ha
  · exact_mod_cast (show 1 ≤ b by omega)
  · exact_mod_cast (show 1 ≤ n/2 by omega)
  · exact_mod_cast (show 1 ≤ n-n/2 by omega)
  · exact_mod_cast (show a+b=n/2+(n-n/2) by omega)
  · exact_mod_cast hp

theorem pair_best (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (s : a+b=n) :
    pair a b ≤ optimum n ∧ (pair a b = optimum n ↔ Balanced n a b) := by
  by_cases h : Balanced n a b
  · have e : pair a b = optimum n := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact pair_symm _ _
    exact ⟨e.le, iff_of_true e h⟩
  have lt : pair a b < optimum n := by
    unfold Balanced at h
    rcases show a<n/2 ∨ b<n/2 by omega with h|h
    · exact left_strict hn ha s h
    · rw [pair_symm]
      exact left_strict hn hb (by omega) h
  exact ⟨lt.le,iff_of_false lt.ne h⟩

theorem sat {N x y : ℝ} (e : x+y=N) :
    N*x*y*(W N x + W N y) = (x+y)*pair x y := by
  unfold W pair
  rw [← e,add_sub_cancel_left,add_sub_cancel_right]
  ring

theorem unsat {N x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (s : x+y<N) :
    N*x*y*(W N x + W N y) < (x+y)*pair x (N-x) := by
  have hy' : y < N-x := by linarith
  have hn : 1 ≤ N := by linarith
  have w := W_mono hn hy hy'.le
  have pos : 0 < W N x + W N (N-x) :=
    add_pos_of_nonneg_of_pos (W_nonneg hx _)
      (mul_pos (by linarith : 0 < N-x-1) (rad_pos (by linarith : 0 < N-x) _))
  have t : N*x*y < (x+y)*x*(N-x) := by
    have d : 0 < N-x-y := by linarith
    nlinarith only [mul_pos (show 0 < x^2 by positivity) d]
  calc
    _ ≤ N*x*y*(W N x + W N (N-x)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right w _) (by positivity)
    _ < (x+y)*x*(N-x)*(W N x + W N (N-x)) := mul_lt_mul_of_pos_right t pos
    _ = _ := by
      unfold W pair
      rw [sub_sub_cancel]
      ring

def allowance (n d : ℕ) : ℝ := optimum n/n/d

theorem allowance_nonneg (hn : 4 ≤ n) (d : ℕ) : 0 ≤ allowance n d :=
  div_nonneg (div_nonneg (opt_pos hn).le (by positivity)) (by positivity)

theorem edge_bound (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (s : a+b≤n) :
    W n a + W n b ≤ allowance n a + allowance n b ∧
    (W n a + W n b = allowance n a + allowance n b ↔ Balanced n a b) := by
  have x : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have y : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have c : 0 < (n:ℝ)*a*b := by positivity
  have m : (n:ℝ)*a*b*(allowance n a + allowance n b) =
      ((a:ℝ)+b)*optimum n := by
    unfold allowance
    field_simp
    ring
  rw [← mul_le_mul_iff_right₀ c, ← mul_right_inj' c.ne', m]
  rcases s.eq_or_lt with s|s
  · rw [sat (by exact_mod_cast s : (a:ℝ)+b=n)]
    have p := pair_best hn ha hb s
    exact ⟨mul_le_mul_of_nonneg_left p.1 (by positivity),
      (mul_right_inj' (by positivity : (a:ℝ)+b≠0)).trans p.2⟩
  · have l := unsat x y (N := n) (by exact_mod_cast s)
    have bnd := (pair_best hn ha (b := n-a) (by omega) (by omega)).1
    rw [Nat.cast_sub (by omega : a≤n)] at bnd
    have t := lt_of_lt_of_le l (mul_le_mul_of_nonneg_left bnd (by positivity))
    exact ⟨t.le, iff_of_false t.ne (fun h => s.ne h.total)⟩

end
end LeanProofs.OCP.GraphHunt2TripletSombor
