import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Roots of `c u² + 1` modulo `a`, and residue classes in an interval

Shared by erdos-straus-profile and erdos-straus-packets (Lemma 4 of each). The paper's count: the solutions of
`c u² + 1 ≡ 0 (mod a)` lie in at most `2τ(a)` classes (square roots of a unit reduce to square roots of `1`, and
`t ↦ gcd(t - 1, a)` has fibres of size at most two on the square roots of `1`); a linear congruence has at most
one class.
-/

namespace LeanProofs.DivisorMoment

open Finset

/-- The square roots of `1` modulo `a`, as representatives in `[0, a)`. -/
def sqrtOne (a : ℕ) : Finset ℕ := (range a).filter fun t => t ^ 2 % a = 1 % a

private lemma sq_sub_one (s : ℕ) : (s + 1) ^ 2 - 1 = s * (s + 2) := by
  rw [show (s + 1) ^ 2 = s * (s + 2) + 1 by ring, Nat.add_sub_cancel]

lemma card_sqrtOne_le {a : ℕ} (ha : 0 < a) : (sqrtOne a).card ≤ 2 * a.divisors.card := by
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · have : a = 1 := by omega
    subst this
    have : (sqrtOne 1).card ≤ 1 := by
      calc (sqrtOne 1).card ≤ (range 1).card := card_filter_le _ _
        _ = 1 := card_range 1
    have : 0 < (1 : ℕ).divisors.card := card_pos.2 ⟨1, by simp⟩
    omega
  -- data attached to a square root `t` of one
  have key : ∀ t ∈ sqrtOne a, 1 ≤ t ∧ Nat.gcd (t - 1) a ∣ a ∧ t < a ∧
      a ≤ 2 * Nat.lcm (Nat.gcd (t - 1) a) (a / Nat.gcd (t - 1) a) ∧
      Nat.gcd (t - 1) a ∣ t - 1 ∧ a / Nat.gcd (t - 1) a ∣ t + 1 := by
    intro t ht
    obtain ⟨htr, htm⟩ := mem_filter.1 ht
    have hta : t < a := mem_range.1 htr
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · rw [Nat.mod_eq_of_lt (by omega : 1 < a)] at htm; simp at htm
      · exact h
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hdvd : a ∣ s * (s + 2) := by
      rw [← sq_sub_one]
      exact (Nat.modEq_iff_dvd' (by nlinarith)).1 htm.symm
    set g := Nat.gcd s a with hg
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ ha
    have hga : g ∣ a := Nat.gcd_dvd_right s a
    have hgs : g ∣ s := Nat.gcd_dvd_left s a
    have hcop : Nat.Coprime (s / g) (a / g) := Nat.coprime_div_gcd_div_gcd hgpos
    have hag : a / g ∣ s + 2 := by
      have h1 : g * (a / g) ∣ g * ((s / g) * (s + 2)) := by
        rw [Nat.mul_div_cancel' hga, ← mul_assoc, Nat.mul_div_cancel' hgs]; exact hdvd
      have h2 := Nat.dvd_of_mul_dvd_mul_left hgpos h1
      exact hcop.symm.dvd_of_dvd_mul_left h2
    have hd2 : Nat.gcd g (a / g) ∣ 2 := by
      have h1 : Nat.gcd g (a / g) ∣ s := dvd_trans (Nat.gcd_dvd_left _ _) hgs
      have h2 : Nat.gcd g (a / g) ∣ s + 2 := dvd_trans (Nat.gcd_dvd_right _ _) hag
      have := Nat.dvd_sub h2 h1
      rwa [show s + 2 - s = 2 by omega] at this
    have hgl : Nat.gcd g (a / g) * Nat.lcm g (a / g) = a := by
      rw [Nat.gcd_mul_lcm, Nat.mul_div_cancel' hga]
    have hdle : Nat.gcd g (a / g) ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
    refine ⟨by omega, hga, hta, ?_, hgs, by simpa [add_assoc] using hag⟩
    calc a = Nat.gcd g (a / g) * Nat.lcm g (a / g) := hgl.symm
      _ ≤ 2 * Nat.lcm g (a / g) := Nat.mul_le_mul_right _ hdle
  let φ : ℕ → ℕ × Bool := fun t =>
    (Nat.gcd (t - 1) a, decide (Nat.lcm (Nat.gcd (t - 1) a) (a / Nat.gcd (t - 1) a) ≤ t))
  have hmaps : ∀ t ∈ sqrtOne a, φ t ∈ a.divisors ×ˢ (univ : Finset Bool) := by
    intro t ht
    obtain ⟨-, hga, -⟩ := key t ht
    simp only [φ, mem_product, Nat.mem_divisors, mem_univ, and_true]
    exact ⟨hga, by omega⟩
  have hinj : Set.InjOn φ (sqrtOne a) := by
    intro t ht t' ht' heq
    simp only [φ, Prod.mk.injEq] at heq
    obtain ⟨hg, hb⟩ := heq
    obtain ⟨h1, -, hta, hL, hg1, hg2⟩ := key t ht
    obtain ⟨h1', -, hta', -, hg1', hg2'⟩ := key t' ht'
    rw [← hg] at hg1' hg2' hb
    set g := Nat.gcd (t - 1) a
    set L := Nat.lcm g (a / g)
    have hmodg : t ≡ t' [MOD g] := by
      have e1 : t - 1 ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.2 hg1
      have e2 : t' - 1 ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.2 hg1'
      have := (e1.trans e2.symm).add_right 1
      rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h1'] at this
    have hmodag : t ≡ t' [MOD a / g] := by
      have e1 : t + 1 ≡ 0 [MOD a / g] := Nat.modEq_zero_iff_dvd.2 hg2
      have e2 : t' + 1 ≡ 0 [MOD a / g] := Nat.modEq_zero_iff_dvd.2 hg2'
      exact Nat.ModEq.add_right_cancel' 1 (e1.trans e2.symm)
    have hmod : t ≡ t' [MOD L] := Nat.mod_lcm hmodg hmodag
    by_cases hLt : L ≤ t
    · have hLt' : L ≤ t' := by simpa [hLt] using hb.symm
      have e : t - L ≡ t' - L [MOD L] := by
        apply Nat.ModEq.add_right_cancel' L
        rwa [Nat.sub_add_cancel hLt, Nat.sub_add_cancel hLt']
      have := Nat.ModEq.eq_of_lt_of_lt e (by omega) (by omega)
      omega
    · have hLt' : ¬ L ≤ t' := by simpa [hLt] using hb.symm
      exact Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
  calc (sqrtOne a).card ≤ (a.divisors ×ˢ (univ : Finset Bool)).card :=
        card_le_card_of_injOn φ hmaps hinj
    _ = 2 * a.divisors.card := by rw [card_product]; simp [mul_comm]

/-- The roots of `c u² + 1 ≡ 0 (mod a)` in `[0, a)`. -/
def quadRoots (a c : ℕ) : Finset ℕ := (range a).filter fun u => a ∣ c * u ^ 2 + 1

lemma coprime_of_dvd_add_one {a x : ℕ} (h : a ∣ x + 1) {y : ℕ} (hy : y ∣ x) : Nat.Coprime a y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd a y ∣ x + 1 := dvd_trans (Nat.gcd_dvd_left _ _) h
  have h2 : Nat.gcd a y ∣ x := dvd_trans (Nat.gcd_dvd_right _ _) hy
  have := Nat.dvd_sub h1 h2
  rw [show x + 1 - x = 1 by omega] at this
  exact Nat.dvd_one.1 this

lemma card_quadRoots_le {a : ℕ} (ha : 0 < a) (c : ℕ) : (quadRoots a c).card ≤ 2 * a.divisors.card := by
  rcases (quadRoots a c).eq_empty_or_nonempty with he | ⟨u₀, hu₀⟩
  · rw [he]; simp
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · have : a = 1 := by omega
    subst this
    have : (quadRoots 1 c).card ≤ 1 := by
      calc (quadRoots 1 c).card ≤ (range 1).card := card_filter_le _ _
        _ = 1 := card_range 1
    have : 0 < (1 : ℕ).divisors.card := card_pos.2 ⟨1, by simp⟩
    omega
  obtain ⟨-, hroot⟩ := mem_filter.1 hu₀
  have hcu : Nat.Coprime a u₀ := coprime_of_dvd_add_one hroot (Dvd.intro_left _ (by ring : c * u₀ * u₀ = c * u₀ ^ 2))
  have hcc : Nat.Coprime a c := coprime_of_dvd_add_one hroot (Dvd.intro _ rfl)
  obtain ⟨w, -, hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcu.symm (by omega)
  have hw' : u₀ * w ≡ 1 [MOD a] := by
    show u₀ * w % a = 1 % a; rw [hw, Nat.mod_eq_of_lt (by omega)]
  have hsq : ∀ u ∈ quadRoots a c, u ^ 2 ≡ u₀ ^ 2 [MOD a] := by
    intro u hu
    obtain ⟨-, hr⟩ := mem_filter.1 hu
    have e1 : c * u ^ 2 + 1 ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.2 hr
    have e2 : c * u₀ ^ 2 + 1 ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.2 hroot
    have := Nat.ModEq.add_right_cancel' 1 (e1.trans e2.symm)
    exact Nat.ModEq.cancel_left_of_coprime hcc this
  let φ : ℕ → ℕ := fun u => u * w % a
  have hmaps : ∀ u ∈ quadRoots a c, φ u ∈ sqrtOne a := by
    intro u hu
    simp only [φ, sqrtOne, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ ha, ?_⟩
    rw [← Nat.pow_mod]
    have : (u * w) ^ 2 ≡ 1 [MOD a] := by
      calc (u * w) ^ 2 = u ^ 2 * w ^ 2 := by ring
        _ ≡ u₀ ^ 2 * w ^ 2 [MOD a] := (hsq u hu).mul_right _
        _ = (u₀ * w) ^ 2 := by ring
        _ ≡ 1 ^ 2 [MOD a] := hw'.pow 2
        _ = 1 := by ring
    exact this
  have hinj : Set.InjOn φ (quadRoots a c) := by
    intro u hu u' hu' heq
    simp only [φ] at heq
    have e : u * w ≡ u' * w [MOD a] := heq
    have e2 : u * w * u₀ ≡ u' * w * u₀ [MOD a] := e.mul_right _
    have e3 : u ≡ u' [MOD a] := by
      calc u = u * 1 := by ring
        _ ≡ u * (u₀ * w) [MOD a] := (hw'.symm).mul_left _
        _ = u * w * u₀ := by ring
        _ ≡ u' * w * u₀ [MOD a] := e2
        _ = u' * (u₀ * w) := by ring
        _ ≡ u' * 1 [MOD a] := hw'.mul_left _
        _ = u' := by ring
    exact Nat.ModEq.eq_of_lt_of_lt e3 (mem_range.1 (mem_filter.1 hu).1) (mem_range.1 (mem_filter.1 hu').1)
  calc (quadRoots a c).card ≤ (sqrtOne a).card := card_le_card_of_injOn φ hmaps hinj
    _ ≤ 2 * a.divisors.card := card_sqrtOne_le ha

/-- A linear congruence `c d + 1 ≡ 0 (mod a)` has at most one root in `[0, a)`. -/
lemma card_linRoots_le (a c : ℕ) : ((range a).filter fun d => a ∣ c * d + 1).card ≤ 1 := by
  rw [card_le_one]
  intro d hd d' hd'
  obtain ⟨hdr, h⟩ := mem_filter.1 hd
  obtain ⟨hdr', h'⟩ := mem_filter.1 hd'
  have hcc : Nat.Coprime a c := coprime_of_dvd_add_one h (Dvd.intro _ rfl)
  have e1 : c * d + 1 ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.2 h
  have e2 : c * d' + 1 ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.2 h'
  have := Nat.ModEq.add_right_cancel' 1 (e1.trans e2.symm)
  have := Nat.ModEq.cancel_left_of_coprime hcc this
  exact Nat.ModEq.eq_of_lt_of_lt this (mem_range.1 hdr) (mem_range.1 hdr')

/-- `d + c ≡ 0 (mod a)` has at most one root in `[0, a)`. -/
lemma card_sumRoots_le (a c : ℕ) : ((range a).filter fun d => a ∣ d + c).card ≤ 1 := by
  rw [card_le_one]
  intro d hd d' hd'
  obtain ⟨hdr, h⟩ := mem_filter.1 hd
  obtain ⟨hdr', h'⟩ := mem_filter.1 hd'
  have e1 : d + c ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.2 h
  have e2 : d' + c ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.2 h'
  have := Nat.ModEq.add_right_cancel' c (e1.trans e2.symm)
  exact Nat.ModEq.eq_of_lt_of_lt this (mem_range.1 hdr) (mem_range.1 hdr')

/-- In an interval of length `len`, the integers whose residue mod `a` lies in `R` number at most
`|R| (len/a + 2)`. -/
lemma card_Ico_mod_le (lo len a : ℕ) (ha : 0 < a) (R : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x, P x → x % a ∈ R) : ((Ico lo (lo + len)).filter P).card ≤ R.card * (len / a + 2) := by
  let φ : ℕ → ℕ × ℕ := fun x => (x % a, x / a)
  have hmaps : ∀ x ∈ (Ico lo (lo + len)).filter P, φ x ∈ R ×ˢ Icc (lo / a) ((lo + len) / a) := by
    intro x hx
    obtain ⟨hxI, hPx⟩ := mem_filter.1 hx
    obtain ⟨h1, h2⟩ := mem_Ico.1 hxI
    simp only [φ, mem_product, mem_Icc]
    exact ⟨hP x hPx, Nat.div_le_div_right h1, Nat.div_le_div_right h2.le⟩
  have hinj : Set.InjOn φ ((Ico lo (lo + len)).filter P) := by
    intro x _ y _ h
    simp only [φ, Prod.mk.injEq] at h
    rw [← Nat.mod_add_div x a, ← Nat.mod_add_div y a, h.1, h.2]
  have hIcc : (Icc (lo / a) ((lo + len) / a)).card ≤ len / a + 2 := by
    rw [Nat.card_Icc]
    have : (lo + len) / a < lo / a + len / a + 2 := by
      rw [Nat.div_lt_iff_lt_mul ha]
      have h1 := Nat.mod_add_div lo a
      have h2 := Nat.mod_add_div len a
      have h3 := Nat.mod_lt lo ha
      have h4 := Nat.mod_lt len ha
      nlinarith
    generalize (lo + len) / a = e at this ⊢
    generalize lo / a = c at this ⊢
    generalize len / a = d at this ⊢
    omega
  calc ((Ico lo (lo + len)).filter P).card ≤ (R ×ˢ Icc (lo / a) ((lo + len) / a)).card :=
        card_le_card_of_injOn φ hmaps hinj
    _ = R.card * (Icc (lo / a) ((lo + len) / a)).card := card_product _ _
    _ ≤ R.card * (len / a + 2) := Nat.mul_le_mul_left _ hIcc

end LeanProofs.DivisorMoment
