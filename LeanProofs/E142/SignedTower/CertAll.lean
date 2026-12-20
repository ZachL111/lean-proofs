import LeanProofs.E142.SignedTower.CertSlices
import LeanProofs.E142.SignedTower.CertData
import Mathlib.Tactic.IntervalCases


namespace LeanProofs.E142.SignedTower

theorem allR_spec {f : Nat → Bool} {j0 : Nat} : ∀ {m : Nat}, allR f j0 m = true → ∀ k < m, f (j0 + k) = true := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro h k hk
    have h' : (f (j0 + m) && allR f j0 m) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · exact ih h'.2 k hk
    · rw [hk]; exact h'.1

theorem combine {f : Nat → Bool} {S T : Nat} (hS : 0 < S)
    (h : ∀ k, S * k < T → allR f (S * k) (min S (T - S * k)) = true) : ∀ j < T, f j = true := by
  intro j hj
  have hk : S * (j / S) < T := lt_of_le_of_lt (Nat.mul_div_le j S) hj
  have hm : j % S < min S (T - S * (j / S)) := by
    have := Nat.mod_lt j hS
    have := Nat.div_add_mod j S
    omega
  have := allR_spec (h (j / S) hk) (j % S) hm
  rwa [Nat.div_add_mod] at this

theorem all_in0 : ∀ j < 21312, chkIn 0 j = true :=
  combine (S := 1000) (by norm_num) fun k hk => by
    have : k < 22 := by omega
    interval_cases k
    exacts [cert_in0_0, cert_in0_1, cert_in0_2, cert_in0_3, cert_in0_4, cert_in0_5, cert_in0_6, cert_in0_7, cert_in0_8, cert_in0_9, cert_in0_10, cert_in0_11, cert_in0_12, cert_in0_13, cert_in0_14, cert_in0_15, cert_in0_16, cert_in0_17, cert_in0_18, cert_in0_19, cert_in0_20, cert_in0_21]

theorem all_in1 : ∀ j < 21608, chkIn 1 j = true :=
  combine (S := 1000) (by norm_num) fun k hk => by
    have : k < 22 := by omega
    interval_cases k
    exacts [cert_in1_0, cert_in1_1, cert_in1_2, cert_in1_3, cert_in1_4, cert_in1_5, cert_in1_6, cert_in1_7, cert_in1_8, cert_in1_9, cert_in1_10, cert_in1_11, cert_in1_12, cert_in1_13, cert_in1_14, cert_in1_15, cert_in1_16, cert_in1_17, cert_in1_18, cert_in1_19, cert_in1_20, cert_in1_21]

theorem all_pre0 : ∀ j < 32000, chkPre0 j = true :=
  combine (S := 4000) (by norm_num) fun k hk => by
    have : k < 8 := by omega
    interval_cases k
    exacts [cert_pre0_0, cert_pre0_1, cert_pre0_2, cert_pre0_3, cert_pre0_4, cert_pre0_5, cert_pre0_6, cert_pre0_7]

theorem all_pre1 : ∀ j < 32000, chkPre1 j = true :=
  combine (S := 4000) (by norm_num) fun k hk => by
    have : k < 8 := by omega
    interval_cases k
    exacts [cert_pre1_0, cert_pre1_1, cert_pre1_2, cert_pre1_3, cert_pre1_4, cert_pre1_5, cert_pre1_6, cert_pre1_7]

theorem all_slope : ∀ j < 32000, chkSlope j = true :=
  combine (S := 4000) (by norm_num) fun k hk => by
    have : k < 8 := by omega
    interval_cases k
    exacts [cert_slope_0, cert_slope_1, cert_slope_2, cert_slope_3, cert_slope_4, cert_slope_5, cert_slope_6, cert_slope_7]

theorem all_pos : ∀ j < 32001, chkPos j = true :=
  combine (S := 4000) (by norm_num) fun k hk => by
    have : k < 9 := by omega
    interval_cases k
    exacts [cert_pos_0, cert_pos_1, cert_pos_2, cert_pos_3, cert_pos_4, cert_pos_5, cert_pos_6, cert_pos_7, cert_pos_8]

theorem all_act0 : ∀ j < 10690, (fun k => chkAct 0 (21311 + k)) j = true :=
  combine (S := 3000) (by norm_num) fun k hk => by
    have : k < 4 := by omega
    interval_cases k
    exacts [cert_act0_0, cert_act0_1, cert_act0_2, cert_act0_3]

theorem all_act1 : ∀ j < 10394, (fun k => chkAct 1 (21607 + k)) j = true :=
  combine (S := 3000) (by norm_num) fun k hk => by
    have : k < 4 := by omega
    interval_cases k
    exacts [cert_act1_0, cert_act1_1, cert_act1_2, cert_act1_3]

end LeanProofs.E142.SignedTower
