import LeanProofs.OCP.GraphSearch.Pair
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-! Copied from open-conjectures-public problems/graph-search/lean/Ratio/Upper.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! A uniform sharp bound, also for disconnected simple graphs. -/

namespace LeanProofs.OCP.GraphSearch
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [Nonempty V]

def p (n : ℕ) := (n-2)/2
def denom (G : SimpleGraph V) := alpha G + (gamma G)^2
def ratio (G : SimpleGraph V) : ℝ := (i G : ℝ) / (denom G : ℝ)
def cap (n : ℕ) : ℝ := max 1 ((p n : ℝ)/5)

theorem cap_eq (n : ℕ) : cap n = (max 5 (p n) : ℕ) / (5:ℝ) := by
  unfold cap
  rw [Nat.cast_max]
  rcases le_total (p n) 5 with h|h
  · have e : (p n:ℝ) ≤ (5:ℕ) := by exact_mod_cast h
    rw [max_eq_left e,max_eq_left (by push_cast at e; linarith)]
    norm_num
  · have e : ((5:ℕ):ℝ) ≤ p n := by exact_mod_cast h
    rw [max_eq_right e,max_eq_right (by push_cast at e; linarith)]

theorem denom_pos (G : SimpleGraph V) : 0 < denom G := by
  have := alpha_pos G
  unfold denom
  omega

theorem scaled (G : SimpleGraph V) :
    5*i G ≤ max 5 (p (Fintype.card V)) * denom G := by
  let k := p (Fintype.card V)
  let m := max 5 k
  change 5*i G ≤ m * denom G
  have hm : 5 ≤ m := le_max_left _ _
  have hk : k ≤ m := le_max_right _ _
  have a := alpha_pos G
  have simple : i G ≤ denom G → 5*i G ≤ m * denom G :=
    fun h => Nat.mul_le_mul hm h
  obtain ⟨S,s,c,e⟩ := domination G
  by_cases fr : Free G S
  · apply simple
    have b := independent_dom fr c
    have t : gamma G ≤ gamma G ^ 2 := by nlinarith
    unfold denom
    omega
  have high : 3 ≤ Δ G := by
    by_contra no
    exact fr (free_dom (by omega) s c e)
  by_cases big : 3 ≤ gamma G
  · have sq := Nat.pow_le_pow_left big 2
    have ten : 10 ≤ denom G := by unfold denom; norm_num at sq; omega
    have deg := degree_bound G
    have ib : i G ≤ 2*m := by unfold k p at hk; omega
    have q := Nat.mul_le_mul_left m ten
    omega
  have two : #S = 2 := by
    by_contra no
    have b : #S ≤ 1 := by omega
    apply fr
    intro x hx y hy adj
    exact adj.ne (card_le_one.mp b _ hx _ hy)
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp two
  have xy : G.Adj x y := by by_contra no; exact fr (free_two no)
  have d : denom G = alpha G + 4 := by
    unfold denom
    rw [← e,two]
    norm_num
  rcases adjacent_bound (s (mem_insert_self _ _)) (s (by simp : y ∈ ({x,y} : Finset V)))
    xy c with h|h
  · exact simple (by omega)
  · change i G < alpha G + k at h
    rw [d,mul_add]
    have mult := Nat.mul_le_mul_right (alpha G - 1) hm
    rw [Nat.mul_sub,Nat.mul_sub] at mult
    have ma : m ≤ m * alpha G := Nat.le_mul_of_pos_right _ a
    omega

theorem upper (G : SimpleGraph V) : ratio G ≤ cap (Fintype.card V) := by
  unfold ratio
  rw [cap_eq,div_le_div_iff₀ (by exact_mod_cast denom_pos G) (by norm_num),mul_comm]
  exact_mod_cast scaled G

end
end LeanProofs.OCP.GraphSearch
