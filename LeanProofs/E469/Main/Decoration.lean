-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/Decoration.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CandidateGap
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Decorated primitive-nondeficient roots

This module formalizes the arithmetic reduction in Section 8 of the
manuscript. It first selects the numerically least nondeficient proper divisor
of a non-PND primitive semiperfect number. Numerical minimality implies
divisibility minimality and makes this root canonical. The second part gives a
factorization-based powerful and squarefree split for the quotient above the
root, followed by the overlap and decoration factors.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The finite set of nondeficient proper divisors of `N`. -/
def nondeficientProperDivisors (N : ℕ) : Finset ℕ :=
  by
    classical
    exact N.properDivisors.filter Nondeficient

/-- The canonical root is the numerically least nondeficient proper divisor.
It is zero only when no such divisor exists. -/
def canonicalPNDRoot (N : ℕ) : ℕ := by
  classical
  exact if h : (nondeficientProperDivisors N).Nonempty then
    (nondeficientProperDivisors N).min' h
  else 0

/-- Membership characterization for the finite root-candidate set. -/
theorem mem_nondeficientProperDivisors {N d : ℕ} :
    d ∈ nondeficientProperDivisors N ↔
      d ∈ N.properDivisors ∧ Nondeficient d := by
  simp [nondeficientProperDivisors]

/-- The canonical root belongs to the candidate set whenever it is nonempty. -/
theorem canonicalPNDRoot_mem {N : ℕ}
    (h : (nondeficientProperDivisors N).Nonempty) :
    canonicalPNDRoot N ∈ nondeficientProperDivisors N := by
  classical
  rw [canonicalPNDRoot, dif_pos h]
  exact Finset.min'_mem _ h

/-- The canonical root is no larger than any nondeficient proper divisor. -/
theorem canonicalPNDRoot_minimal {N d : ℕ}
    (h : (nondeficientProperDivisors N).Nonempty)
    (hd : d ∈ nondeficientProperDivisors N) :
    canonicalPNDRoot N ≤ d := by
  classical
  rw [canonicalPNDRoot, dif_pos h]
  exact Finset.min'_le _ d hd

/-- Numerical minimality gives divisibility minimality among nondeficient
proper divisors. -/
theorem canonicalPNDRoot_divisibility_minimal {N d : ℕ}
    (h : (nondeficientProperDivisors N).Nonempty)
    (hd : d ∈ nondeficientProperDivisors N)
    (hdvd : d ∣ canonicalPNDRoot N) :
    d = canonicalPNDRoot N := by
  have hwpos : 0 < canonicalPNDRoot N :=
    (mem_nondeficientProperDivisors.mp (canonicalPNDRoot_mem h)).2.1
  exact Nat.le_antisymm (Nat.le_of_dvd hwpos hdvd)
    (canonicalPNDRoot_minimal h hd)

/-- A positive integer that is not deficient is nondeficient. -/
theorem nondeficient_of_pos_not_deficient {n : ℕ} (hpos : 0 < n)
    (hnot : ¬Deficient n) :
    Nondeficient n := by
  refine ⟨hpos, Nat.le_of_not_gt ?_⟩
  intro hlt
  exact hnot ⟨hpos, hlt⟩

/-- A non-PND primitive semiperfect number has a root candidate. -/
theorem nondeficientProperDivisors_nonempty {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    (nondeficientProperDivisors N).Nonempty := by
  have hNnd : Nondeficient N := hN.1.nondeficient
  have hnotall : ¬∀ d ∈ N.properDivisors, Deficient d := by
    intro hall
    exact hnotPND ⟨hNnd, hall⟩
  push Not at hnotall
  obtain ⟨d, hdN, hdnot⟩ := hnotall
  have hdpos : 0 < d :=
    Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hdN).1 hN.1.1
  exact ⟨d, mem_nondeficientProperDivisors.mpr
    ⟨hdN, nondeficient_of_pos_not_deficient hdpos hdnot⟩⟩

/-- The canonical root is a proper divisor of its primitive semiperfect
endpoint. -/
theorem canonicalPNDRoot_mem_properDivisors {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    canonicalPNDRoot N ∈ N.properDivisors := by
  exact (mem_nondeficientProperDivisors.mp
    (canonicalPNDRoot_mem
      (nondeficientProperDivisors_nonempty hN hnotPND))).1

/-- The canonical root is nondeficient. -/
theorem canonicalPNDRoot_nondeficient {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    Nondeficient (canonicalPNDRoot N) := by
  exact (mem_nondeficientProperDivisors.mp
    (canonicalPNDRoot_mem
      (nondeficientProperDivisors_nonempty hN hnotPND))).2

/-- Every proper divisor of the canonical root is deficient, so the root is
primitive nondeficient. -/
theorem canonicalPNDRoot_pnd {N : ℕ} (hN : PrimitiveSemiperfect N)
    (hnotPND : ¬PND N) :
    PND (canonicalPNDRoot N) := by
  let w := canonicalPNDRoot N
  have hnonempty := nondeficientProperDivisors_nonempty hN hnotPND
  have hwN : w ∈ N.properDivisors := canonicalPNDRoot_mem_properDivisors hN hnotPND
  have hwnd : Nondeficient w := canonicalPNDRoot_nondeficient hN hnotPND
  refine ⟨hwnd, ?_⟩
  intro d hdw
  by_contra hdnot
  have hdpos : 0 < d :=
    Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hdw).1 hwnd.1
  have hdnd : Nondeficient d :=
    nondeficient_of_pos_not_deficient hdpos hdnot
  have hdN : d ∈ N.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨(Nat.mem_properDivisors.mp hdw).1.trans
      (Nat.mem_properDivisors.mp hwN).1, ?_⟩
    exact (Nat.mem_properDivisors.mp hdw).2.trans
      (Nat.mem_properDivisors.mp hwN).2
  have hminimal : w ≤ d := canonicalPNDRoot_minimal hnonempty
    (mem_nondeficientProperDivisors.mpr ⟨hdN, hdnd⟩)
  exact (Nat.not_lt_of_ge hminimal) (Nat.mem_properDivisors.mp hdw).2

/-- The canonical root is not semiperfect by primitivity of the endpoint. -/
theorem canonicalPNDRoot_not_semiperfect {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    ¬Semiperfect (canonicalPNDRoot N) :=
  hN.2 _ (canonicalPNDRoot_mem_properDivisors hN hnotPND)

/-- The canonical root is abundant. -/
theorem canonicalPNDRoot_abundant {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    Abundant (canonicalPNDRoot N) :=
  abundant_of_nondeficient_not_semiperfect
    (canonicalPNDRoot_nondeficient hN hnotPND)
    (canonicalPNDRoot_not_semiperfect hN hnotPND)

/-- The canonical root is weird. -/
theorem canonicalPNDRoot_weird {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    Weird (canonicalPNDRoot N) :=
  ⟨canonicalPNDRoot_abundant hN hnotPND,
    canonicalPNDRoot_not_semiperfect hN hnotPND⟩

/-- The project definition of abundance agrees with mathlib's proper-divisor
definition. -/
theorem abundant_iff_natAbundant {n : ℕ} :
    Abundant n ↔ Nat.Abundant n := by
  constructor
  · intro h
    rw [Nat.abundant_iff_sum_divisors]
    simpa [sigma_eq_sum_divisors] using h.2
  · intro h
    have hn0 : n ≠ 0 := by
      intro hn
      subst n
      exact Nat.not_abundant_zero h
    refine ⟨Nat.pos_of_ne_zero hn0, ?_⟩
    rw [Nat.abundant_iff_sum_divisors] at h
    simpa [sigma_eq_sum_divisors] using h

/-- Abundance is inherited by every positive multiple. -/
theorem Abundant.of_dvd {m n : ℕ} (hm : Abundant m) (hmn : m ∣ n)
    (hn : 0 < n) :
    Abundant n := by
  exact abundant_iff_natAbundant.mpr
    ((abundant_iff_natAbundant.mp hm).of_dvd hmn hn.ne')

/-- Multiplying an abundant number on the right by a positive integer
preserves abundance. -/
theorem Abundant.mul_right {m k : ℕ} (hm : Abundant m) (hk : 0 < k) :
    Abundant (m * k) := by
  apply hm.of_dvd (Nat.dvd_mul_right m k)
  exact Nat.mul_pos hm.1 hk

/-- Multiplying an abundant number on the left by a positive integer
preserves abundance. -/
theorem Abundant.mul_left {m k : ℕ} (hm : Abundant m) (hk : 0 < k) :
    Abundant (k * m) := by
  simpa [Nat.mul_comm] using hm.mul_right hk

/-- A non-semiperfect positive multiple of an abundant number is weird. -/
theorem weird_of_abundant_dvd {w m : ℕ} (hw : Abundant w) (hwm : w ∣ m)
    (hmpos : 0 < m) (hmnot : ¬Semiperfect m) :
    Weird m :=
  ⟨hw.of_dvd hwm hmpos, hmnot⟩

/-- Every proper divisor of a primitive semiperfect endpoint that contains an
abundant root is weird. This is the arithmetic prefix invariant used by the
decoration tree. -/
theorem PrimitiveSemiperfect.weird_of_abundant_root {N w m : ℕ}
    (hN : PrimitiveSemiperfect N) (hw : Abundant w) (hwm : w ∣ m)
    (hmN : m ∈ N.properDivisors) :
    Weird m := by
  have hmpos : 0 < m :=
    Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hmN).1 hN.1.1
  exact weird_of_abundant_dvd hw hwm hmpos (hN.2 m hmN)

/-- Every proper prefix containing the canonical root is weird. -/
theorem canonicalPNDRoot_prefix_weird {N m : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N)
    (hroot : canonicalPNDRoot N ∣ m) (hmN : m ∈ N.properDivisors) :
    Weird m :=
  hN.weird_of_abundant_root (canonicalPNDRoot_abundant hN hnotPND)
    hroot hmN

/-- The part of a factorization supported on exponents at least two. -/
def repeatedFactorization (n : ℕ) : ℕ →₀ ℕ := by
  classical
  exact n.factorization.filter (fun p ↦ 2 ≤ n.factorization p)

/-- The complementary part of a factorization, supported on exponents below
two. On the support of a nonzero integer these exponents are exactly one. -/
def singleFactorization (n : ℕ) : ℕ →₀ ℕ := by
  classical
  exact n.factorization.filter (fun p ↦ ¬2 ≤ n.factorization p)

/-- The product of the prime powers whose exponents are at least two. -/
def powerfulPart (n : ℕ) : ℕ :=
  (repeatedFactorization n).prod (fun p e ↦ p ^ e)

/-- The product of the prime factors whose exponents are exactly one. -/
def squarefreePart (n : ℕ) : ℕ :=
  (singleFactorization n).prod (fun p e ↦ p ^ e)

/-- A number is powerful when every exponent in its prime factorization is at
least two. This convention includes one. -/
def Powerful (n : ℕ) : Prop :=
  ∀ p ∈ n.factorization.support, 2 ≤ n.factorization p

/-- The repeated-exponent filter is bounded by the original factorization. -/
theorem repeatedFactorization_le (n : ℕ) :
    repeatedFactorization n ≤ n.factorization := by
  intro p
  simp only [repeatedFactorization, Finsupp.filter_apply]
  split <;> omega

/-- The exponent-one filter is bounded by the original factorization. -/
theorem singleFactorization_le (n : ℕ) :
    singleFactorization n ≤ n.factorization := by
  intro p
  simp only [singleFactorization, Finsupp.filter_apply]
  split <;> omega

/-- The factorization of the powerful part is the repeated-exponent filter. -/
theorem factorization_powerfulPart (n : ℕ) :
    (powerfulPart n).factorization = repeatedFactorization n := by
  exact Nat.factorization_prod_pow_eq_self_of_le_factorization
    (repeatedFactorization_le n)

/-- The factorization of the squarefree part is the exponent-one filter. -/
theorem factorization_squarefreePart (n : ℕ) :
    (squarefreePart n).factorization = singleFactorization n := by
  exact Nat.factorization_prod_pow_eq_self_of_le_factorization
    (singleFactorization_le n)

/-- Equation (8.1): the powerful and squarefree parts multiply to the
original nonzero integer. -/
theorem powerfulPart_mul_squarefreePart {n : ℕ} (hn : n ≠ 0) :
    powerfulPart n * squarefreePart n = n := by
  rw [powerfulPart, squarefreePart, repeatedFactorization,
    singleFactorization,
    Finsupp.prod_filter_mul_prod_filter_not,
    Nat.prod_factorization_pow_eq_self hn]

/-- The repeated-exponent part is powerful. -/
theorem powerfulPart_powerful (n : ℕ) : Powerful (powerfulPart n) := by
  intro p hp
  rw [factorization_powerfulPart] at hp ⊢
  have hpcond : 2 ≤ n.factorization p := by
    rw [repeatedFactorization, Finsupp.support_filter] at hp
    exact (Finset.mem_filter.mp hp).2
  rw [repeatedFactorization, Finsupp.filter_apply, if_pos hpcond]
  exact hpcond

/-- The exponent-one part of a nonzero integer is squarefree. -/
theorem squarefreePart_squarefree {n : ℕ} (hn : n ≠ 0) :
    Squarefree (squarefreePart n) := by
  have hmul := powerfulPart_mul_squarefreePart hn
  have hb0 : squarefreePart n ≠ 0 := by
    intro hb
    rw [hb, Nat.mul_zero] at hmul
    exact hn hmul.symm
  rw [Nat.squarefree_iff_factorization_le_one hb0]
  intro p
  rw [factorization_squarefreePart, singleFactorization,
    Finsupp.filter_apply]
  split <;> omega

/-- The powerful and squarefree parts of a nonzero integer are coprime. -/
theorem powerfulPart_coprime_squarefreePart {n : ℕ} (hn : n ≠ 0) :
    (powerfulPart n).Coprime (squarefreePart n) := by
  have hmul := powerfulPart_mul_squarefreePart hn
  have ha0 : powerfulPart n ≠ 0 := by
    intro ha
    rw [ha, Nat.zero_mul] at hmul
    exact hn hmul.symm
  have hb0 : squarefreePart n ≠ 0 := by
    intro hb
    rw [hb, Nat.mul_zero] at hmul
    exact hn hmul.symm
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hapos : 0 < (powerfulPart n).factorization p :=
    hp.factorization_pos_of_dvd ha0 hpa
  have hbpos : 0 < (squarefreePart n).factorization p :=
    hp.factorization_pos_of_dvd hb0 hpb
  rw [factorization_powerfulPart] at hapos
  rw [factorization_squarefreePart] at hbpos
  have hpTwo : 2 ≤ n.factorization p := by
    by_contra hnot
    have hz : repeatedFactorization n p = 0 := by
      rw [repeatedFactorization, Finsupp.filter_apply, if_neg hnot]
    omega
  have hpNotTwo : ¬2 ≤ n.factorization p := by
    intro htwo
    have hfalse : ¬(¬2 ≤ n.factorization p) := by
      simpa only [not_not] using htwo
    have hz : singleFactorization n p = 0 := by
      rw [singleFactorization, Finsupp.filter_apply, if_neg hfalse]
    omega
  exact hpNotTwo hpTwo

/-- The radical is the product of the distinct prime factors. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The radical is always nonzero. -/
theorem radical_ne_zero (n : ℕ) : radical n ≠ 0 := by
  rw [radical, Finset.prod_ne_zero_iff]
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Every prime divisor of a nonzero integer divides its radical. -/
theorem prime_dvd_radical {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hn : n ≠ 0) :
    p ∣ radical n := by
  apply Finset.dvd_prod_of_mem id
  exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩

/-- The radical divides the original integer. -/
theorem radical_dvd (n : ℕ) : radical n ∣ n := by
  exact Nat.prod_primeFactors_dvd n

/-- The overlap factor `c = gcd(b, radical(w))`. -/
def overlapFactor (w b : ℕ) : ℕ := b.gcd (radical w)

/-- The decorated root `v = w * a * c`. -/
def decoratedRoot (w a b : ℕ) : ℕ := w * a * overlapFactor w b

/-- The remaining decoration `d = b / c`. -/
def decorationFactor (w b : ℕ) : ℕ := b / overlapFactor w b

/-- The overlap factor divides the squarefree factor. -/
theorem overlapFactor_dvd_left (w b : ℕ) : overlapFactor w b ∣ b := by
  exact Nat.gcd_dvd_left b (radical w)

/-- The overlap factor divides the radical of the root. -/
theorem overlapFactor_dvd_radical (w b : ℕ) :
    overlapFactor w b ∣ radical w := by
  exact Nat.gcd_dvd_right b (radical w)

/-- The overlap factor and remaining decoration reconstruct `b`. -/
theorem overlapFactor_mul_decorationFactor (w b : ℕ) :
    overlapFactor w b * decorationFactor w b = b := by
  exact Nat.mul_div_cancel' (overlapFactor_dvd_left w b)

/-- The remaining decoration divides `b`. -/
theorem decorationFactor_dvd (w b : ℕ) : decorationFactor w b ∣ b := by
  exact Nat.div_dvd_of_dvd (overlapFactor_dvd_left w b)

/-- Removing the overlap from a squarefree factor leaves a squarefree
decoration. -/
theorem decorationFactor_squarefree {w b : ℕ} (hb : Squarefree b) :
    Squarefree (decorationFactor w b) :=
  Squarefree.squarefree_of_dvd (decorationFactor_dvd w b) hb

/-- The remaining decoration is coprime to the radical used to define the
overlap. -/
theorem decorationFactor_coprime_radical {w b : ℕ} (hb : Squarefree b) :
    (decorationFactor w b).Coprime (radical w) := by
  simpa [decorationFactor, overlapFactor] using
    (Nat.coprime_div_gcd_of_squarefree hb (radical_ne_zero w))

/-- The remaining decoration is coprime to the original nonzero root. -/
theorem decorationFactor_coprime_root {w b : ℕ} (hw : w ≠ 0)
    (hb : Squarefree b) :
    (decorationFactor w b).Coprime w := by
  have hdrad := decorationFactor_coprime_radical (w := w) hb
  apply Nat.coprime_of_dvd
  intro p hp hpd hpw
  have hpcoprime : p.Coprime (radical w) :=
    hdrad.coprime_dvd_left hpd
  exact (hp.coprime_iff_not_dvd.mp hpcoprime)
    (prime_dvd_radical hp hpw hw)

/-- For the canonical factorization split, the remaining decoration is
coprime to the decorated root. -/
theorem decorationFactor_coprime_decoratedRoot {n w : ℕ}
    (hn : n ≠ 0) (hw : w ≠ 0) :
    (decorationFactor w (squarefreePart n)).Coprime
      (decoratedRoot w (powerfulPart n) (squarefreePart n)) := by
  have hb := squarefreePart_squarefree hn
  have hdRad := decorationFactor_coprime_radical (w := w) hb
  have hdw := decorationFactor_coprime_root hw hb
  have hdb := decorationFactor_dvd w (squarefreePart n)
  have hda : (decorationFactor w (squarefreePart n)).Coprime
      (powerfulPart n) :=
    (powerfulPart_coprime_squarefreePart hn).symm.coprime_dvd_left hdb
  have hdc : (decorationFactor w (squarefreePart n)).Coprime
      (overlapFactor w (squarefreePart n)) :=
    hdRad.coprime_dvd_right
      (overlapFactor_dvd_radical w (squarefreePart n))
  exact (hdw.mul_right hda).mul_right hdc

/-- The quotient by a positive divisor of a nonzero integer is nonzero. -/
theorem quotient_ne_zero_of_dvd {N w : ℕ} (hN : N ≠ 0) (hwN : w ∣ N) :
    N / w ≠ 0 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hwN hNpos
  exact (Nat.div_pos (Nat.le_of_dvd hNpos hwN) hwpos).ne'

/-- Equations (8.1) and (8.2) reconstruct the endpoint as `v * d`. -/
theorem decoratedRoot_mul_decorationFactor {N w : ℕ} (hN : N ≠ 0)
    (hwN : w ∣ N) :
    decoratedRoot w (powerfulPart (N / w)) (squarefreePart (N / w)) *
        decorationFactor w (squarefreePart (N / w)) = N := by
  have hq : N / w ≠ 0 := quotient_ne_zero_of_dvd hN hwN
  have hab := powerfulPart_mul_squarefreePart hq
  have hcd := overlapFactor_mul_decorationFactor w (squarefreePart (N / w))
  calc
    decoratedRoot w (powerfulPart (N / w)) (squarefreePart (N / w)) *
          decorationFactor w (squarefreePart (N / w)) =
        w * powerfulPart (N / w) *
          (overlapFactor w (squarefreePart (N / w)) *
            decorationFactor w (squarefreePart (N / w))) := by
              simp only [decoratedRoot]
              ring
    _ = w * powerfulPart (N / w) * squarefreePart (N / w) := by rw [hcd]
    _ = w * (powerfulPart (N / w) * squarefreePart (N / w)) := by ring
    _ = w * (N / w) := by rw [hab]
    _ = N := Nat.mul_div_cancel' hwN

/-- The six deterministic arithmetic components of a decorated endpoint. -/
structure DecorationData where
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  v : ℕ
  d : ℕ

/-- The canonical decoration data attached to an endpoint. Its theorems are
used only when the endpoint is non-PND primitive semiperfect. -/
def canonicalDecoration (N : ℕ) : DecorationData :=
  let w := canonicalPNDRoot N
  let q := N / w
  let a := powerfulPart q
  let b := squarefreePart q
  let c := overlapFactor w b
  { w := w
    a := a
    b := b
    c := c
    v := w * a * c
    d := b / c }

/-- The canonical quotient splits exactly as `a * b`. -/
theorem canonicalDecoration_quotient_split {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    (canonicalDecoration N).a * (canonicalDecoration N).b =
      N / (canonicalDecoration N).w := by
  have hq := quotient_ne_zero_of_dvd hN.1.1.ne'
    (Nat.mem_properDivisors.mp
      (canonicalPNDRoot_mem_properDivisors hN hnotPND)).1
  simpa [canonicalDecoration] using powerfulPart_mul_squarefreePart hq

/-- The canonical `a` factor is powerful. -/
theorem canonicalDecoration_a_powerful (N : ℕ) :
    Powerful (canonicalDecoration N).a := by
  simpa [canonicalDecoration] using
    powerfulPart_powerful (N / canonicalPNDRoot N)

/-- The canonical `b` factor is squarefree. -/
theorem canonicalDecoration_b_squarefree {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    Squarefree (canonicalDecoration N).b := by
  have hq := quotient_ne_zero_of_dvd hN.1.1.ne'
    (Nat.mem_properDivisors.mp
      (canonicalPNDRoot_mem_properDivisors hN hnotPND)).1
  simpa [canonicalDecoration] using squarefreePart_squarefree hq

/-- The canonical `a` and `b` factors are coprime. -/
theorem canonicalDecoration_a_coprime_b {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    (canonicalDecoration N).a.Coprime (canonicalDecoration N).b := by
  have hq := quotient_ne_zero_of_dvd hN.1.1.ne'
    (Nat.mem_properDivisors.mp
      (canonicalPNDRoot_mem_properDivisors hN hnotPND)).1
  simpa [canonicalDecoration] using powerfulPart_coprime_squarefreePart hq

/-- The canonical `c` is the prescribed radical overlap. -/
theorem canonicalDecoration_c_eq (N : ℕ) :
    (canonicalDecoration N).c =
      overlapFactor (canonicalDecoration N).w (canonicalDecoration N).b := by
  rfl

/-- The canonical `v` has the prescribed product form. -/
theorem canonicalDecoration_v_eq (N : ℕ) :
    (canonicalDecoration N).v =
      (canonicalDecoration N).w * (canonicalDecoration N).a *
        (canonicalDecoration N).c := by
  rfl

/-- The canonical `d` is the quotient of `b` by `c`. -/
theorem canonicalDecoration_d_eq (N : ℕ) :
    (canonicalDecoration N).d =
      (canonicalDecoration N).b / (canonicalDecoration N).c := by
  rfl

/-- The canonical overlap and decoration reconstruct `b`. -/
theorem canonicalDecoration_c_mul_d (N : ℕ) :
    (canonicalDecoration N).c * (canonicalDecoration N).d =
      (canonicalDecoration N).b := by
  simpa [canonicalDecoration, decorationFactor] using
    overlapFactor_mul_decorationFactor (canonicalPNDRoot N)
      (squarefreePart (N / canonicalPNDRoot N))

/-- The canonical decoration `d` is squarefree. -/
theorem canonicalDecoration_d_squarefree {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    Squarefree (canonicalDecoration N).d := by
  exact Squarefree.squarefree_of_dvd
    (by
      rw [canonicalDecoration_d_eq]
      exact Nat.div_dvd_of_dvd (by
        rw [canonicalDecoration_c_eq]
        exact overlapFactor_dvd_left _ _))
    (canonicalDecoration_b_squarefree hN hnotPND)

/-- The canonical decoration is coprime to the canonical decorated root. -/
theorem canonicalDecoration_d_coprime_v {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    (canonicalDecoration N).d.Coprime (canonicalDecoration N).v := by
  have hw0 : canonicalPNDRoot N ≠ 0 :=
    (canonicalPNDRoot_nondeficient hN hnotPND).1.ne'
  have hq := quotient_ne_zero_of_dvd hN.1.1.ne'
    (Nat.mem_properDivisors.mp
      (canonicalPNDRoot_mem_properDivisors hN hnotPND)).1
  simpa [canonicalDecoration, decoratedRoot, decorationFactor] using
    decorationFactor_coprime_decoratedRoot
      (n := N / canonicalPNDRoot N) (w := canonicalPNDRoot N) hq hw0

/-- The canonical decorated root and decoration reconstruct the endpoint. -/
theorem canonicalDecoration_v_mul_d {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    (canonicalDecoration N).v * (canonicalDecoration N).d = N := by
  have hwN := (Nat.mem_properDivisors.mp
    (canonicalPNDRoot_mem_properDivisors hN hnotPND)).1
  simpa [canonicalDecoration, decoratedRoot, decorationFactor] using
    decoratedRoot_mul_decorationFactor hN.1.1.ne' hwN

/-- The canonical overlap divides `b`. -/
theorem canonicalDecoration_c_dvd_b (N : ℕ) :
    (canonicalDecoration N).c ∣ (canonicalDecoration N).b := by
  rw [canonicalDecoration_c_eq]
  exact overlapFactor_dvd_left _ _

/-- The canonical overlap divides the radical of `w`. -/
theorem canonicalDecoration_c_dvd_radical (N : ℕ) :
    (canonicalDecoration N).c ∣ radical (canonicalDecoration N).w := by
  rw [canonicalDecoration_c_eq]
  exact overlapFactor_dvd_radical _ _

/-- The canonical root divides the decorated root. -/
theorem canonicalDecoration_w_dvd_v (N : ℕ) :
    (canonicalDecoration N).w ∣ (canonicalDecoration N).v := by
  refine ⟨(canonicalDecoration N).a * (canonicalDecoration N).c, ?_⟩
  rw [canonicalDecoration_v_eq]
  ring

/-- The decorated root divides its endpoint. -/
theorem canonicalDecoration_v_dvd_endpoint {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    (canonicalDecoration N).v ∣ N := by
  refine ⟨(canonicalDecoration N).d, ?_⟩
  exact (canonicalDecoration_v_mul_d hN hnotPND).symm

/-- The decorated root is positive. -/
theorem canonicalDecoration_v_pos {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N) :
    0 < (canonicalDecoration N).v :=
  Nat.pos_of_dvd_of_pos
    (canonicalDecoration_v_dvd_endpoint hN hnotPND) hN.1.1

/-- Every proper factor prefix `v * k`, with `k` a proper divisor of `d`, is
weird. This statement contains the ordered-prime prefix case used in the
manuscript. -/
theorem canonicalDecoration_prefix_weird {N k : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N)
    (hkd : k ∣ (canonicalDecoration N).d)
    (hklt : k < (canonicalDecoration N).d) :
    Weird ((canonicalDecoration N).v * k) := by
  have hvd := canonicalDecoration_v_mul_d hN hnotPND
  have hvpos := canonicalDecoration_v_pos hN hnotPND
  have hprefixDvd : (canonicalDecoration N).v * k ∣ N := by
    obtain ⟨r, hr⟩ := hkd
    refine ⟨r, ?_⟩
    calc
      N = (canonicalDecoration N).v * (canonicalDecoration N).d := hvd.symm
      _ = ((canonicalDecoration N).v * k) * r := by rw [hr]; ring
  have hprefixLt : (canonicalDecoration N).v * k < N := by
    calc
      (canonicalDecoration N).v * k <
          (canonicalDecoration N).v * (canonicalDecoration N).d :=
        (Nat.mul_lt_mul_left hvpos).mpr hklt
      _ = N := hvd
  have hprefixProper : (canonicalDecoration N).v * k ∈
      N.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hprefixDvd, hprefixLt⟩
  have hrootPrefix : canonicalPNDRoot N ∣ (canonicalDecoration N).v * k :=
    (canonicalDecoration_w_dvd_v N).trans
      (Nat.dvd_mul_right (canonicalDecoration N).v k)
  exact canonicalPNDRoot_prefix_weird hN hnotPND hrootPrefix hprefixProper

/-- If the remaining decoration is nontrivial, the decorated root is the
first weird state in its factor-prefix chain. -/
theorem canonicalDecoration_v_weird_of_one_lt_d {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N)
    (hd : 1 < (canonicalDecoration N).d) :
    Weird (canonicalDecoration N).v := by
  simpa using canonicalDecoration_prefix_weird hN hnotPND
    (one_dvd (canonicalDecoration N).d) hd

/-- If the remaining decoration is one, the decorated root is the endpoint
and is charged directly. -/
theorem canonicalDecoration_v_eq_endpoint_of_d_eq_one {N : ℕ}
    (hN : PrimitiveSemiperfect N) (hnotPND : ¬PND N)
    (hd : (canonicalDecoration N).d = 1) :
    (canonicalDecoration N).v = N := by
  have hvd := canonicalDecoration_v_mul_d hN hnotPND
  simpa [hd] using hvd

end


end LeanProofs.E469.Main
