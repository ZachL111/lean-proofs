import LeanProofs.OCP.ChenWangBoolean.Division
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! Copied from open-conjectures-public problems/chen-wang-boolean/lean/Boolean/QFactorial.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Cyclotomic factorization and the polynomial form of the Boolean ratio. -/

namespace LeanProofs.OCP.ChenWangBoolean
open Finset Polynomial

noncomputable section

/-- [1] [2] ... [n], with [m] the sum of the first m powers of X. -/
def qFac (n : ℕ) : ℤ[X] :=
  ∏ j ∈ range n, ∑ i ∈ range (j+1), X ^ i

lemma qFac_zero : qFac 0 = 1 := by simp [qFac]

private lemma divisor_filter {m b : ℕ} (hm : 0 < m) (hb : m ≤ b) :
    (Icc 2 b).filter (fun d => d ∣ m) = m.divisors.erase 1 := by
  ext d
  rw [mem_filter, mem_Icc, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h, _⟩, hd⟩
    exact ⟨by omega, hd, hm.ne'⟩
  · rintro ⟨h, hd, _⟩
    have := Nat.pos_of_dvd_of_pos hd hm
    exact ⟨⟨by omega, (Nat.le_of_dvd hm hd).trans hb⟩, hd⟩

lemma qFac_eq {n b : ℕ} (hn : n ≤ b) :
    qFac n = ∏ d ∈ Icc 2 b, cyclotomic d ℤ ^ (n / d) := by
  induction n with
  | zero => simp [qFac_zero]
  | succ n ih =>
    have h : qFac (n + 1) = qFac n * ∑ i ∈ range (n+1), X ^ i := by
      unfold qFac
      rw [prod_range_succ]
    rw [h, ih (by omega), ← prod_cyclotomic_eq_geom_sum (Nat.succ_pos n),
        ← divisor_filter (Nat.succ_pos n) hn, prod_filter, ← prod_mul_distrib]
    apply prod_congr rfl
    intro d _
    rw [Nat.succ_div, pow_add]
    split <;> simp

variable {α β : Type*}

private lemma qprod_eq (A : Finset α) (f : α → ℕ) {b : ℕ}
    (hb : (∑ i ∈ A, f i) ≤ b) :
    (∏ i ∈ A, qFac (f i)) =
      ∏ d ∈ Icc 2 b, cyclotomic d ℤ ^ (∑ i ∈ A, f i / d) := by
  simp_rw [← prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro i hi
  exact qFac_eq ((single_le_sum (f := f) (fun j _ => Nat.zero_le _) hi).trans hb)

lemma qfactorial_products (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ d : ℕ, 0 < d → (∑ i ∈ A, f i / d) ≤ ∑ j ∈ B, g j / d) :
    (∏ i ∈ A, qFac (f i)) ∣ ∏ j ∈ B, qFac (g j) := by
  let b := (∑ i ∈ A, f i) + ∑ j ∈ B, g j
  rw [qprod_eq A f (b := b) (by unfold b; omega), qprod_eq B g (b := b) (by unfold b; omega)]
  apply prod_dvd_prod_of_dvd
  intro d hd
  have := (mem_Icc.mp hd).1
  exact pow_dvd_pow _ (hf d (by omega))

/-- Divisibility in the polynomial ring over the integers. -/
theorem chen_wang_q (n : ℕ) (hn : 0 < n) (a : Fin n → ℕ) :
    (∏ S ∈ (univ : Finset (Fin n)).powerset.erase ∅, qFac (∑ i ∈ S, a i)) ∣
      ∏ i : Fin n, qFac (2 ^ (n - 1) * a i) := by
  let I : Finset (Fin n) := univ
  have hI : I.Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have h := qfactorial_products I.powerset I (fun S => ∑ i ∈ S, a i)
    (fun i => 2 ^ (I.card - 1) * a i) fun _ hb => nat_floor_bound hI hb a
  rw [← mul_prod_erase I.powerset (fun S => qFac (∑ i ∈ S, a i))
    (show ∅ ∈ I.powerset by simp)] at h
  simpa only [I, sum_empty, qFac_zero, one_mul, card_univ, Fintype.card_fin] using h

end
end LeanProofs.OCP.ChenWangBoolean
