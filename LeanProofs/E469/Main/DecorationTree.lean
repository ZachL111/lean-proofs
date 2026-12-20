-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/DecorationTree.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.Decoration
import LeanProofs.E469.Main.PrimeWords
import LeanProofs.E469.Main.TreeInstantiation

/-!
# Decoration words and fixed-root terminal families

This module connects the arithmetic decomposition in `Decoration.lean` to the
prime-word prefix tree. It proves the fixed-root antichain property, encodes a
positive squarefree decoration by its increasing prime-factor list, and
packages canonical fixed-root terminal families for `PrefixClosureModel`.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- Primitive semiperfect endpoints over a fixed positive root form an
antichain under divisibility of their decoration factors. -/
theorem fixedRoot_primitive_antichain {v d₁ d₂ : ℕ} (hv : 0 < v)
    (h₁ : PrimitiveSemiperfect (v * d₁))
    (h₂ : PrimitiveSemiperfect (v * d₂)) (hdiv : d₁ ∣ d₂) :
    d₁ = d₂ := by
  have hd₂pos : 0 < d₂ := Nat.pos_of_mul_pos_left h₂.1.1
  have hle : d₁ ≤ d₂ := Nat.le_of_dvd hd₂pos hdiv
  by_contra hne
  have hlt : d₁ < d₂ := lt_of_le_of_ne hle hne
  have hproper : v * d₁ ∈ (v * d₂).properDivisors := by
    apply Nat.mem_properDivisors.mpr
    exact ⟨Nat.mul_dvd_mul_left v hdiv, (Nat.mul_lt_mul_left hv).mpr hlt⟩
  exact (h₂.2 (v * d₁) hproper) h₁.1

/-- A prime-factor-list prefix gives divisibility of the represented positive
integers. -/
theorem dvd_of_primeFactorsList_isPrefix {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (hprefix : d₁.primeFactorsList <+: d₂.primeFactorsList) :
    d₁ ∣ d₂ :=
  Nat.dvd_of_primeFactorsList_subperm hd₁.ne'
    hprefix.sublist.subperm

/-- The prime-factor list of a positive squarefree integer is a strictly
increasing prime word above one. -/
theorem squarefree_primeFactorsList_isPrimeWord {d : ℕ} (_hdpos : 0 < d)
    (hdsq : Squarefree d) :
    IsPrimeWordAbove 1 d.primeFactorsList := by
  constructor
  · exact (Nat.primeFactorsList_sorted d).sortedLT_of_nodup
      hdsq.nodup_primeFactorsList |>.pairwise
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    exact ⟨hprime.one_lt, hprime⟩

/-- A squarefree prime-factor list has no repeated labels. -/
theorem squarefree_primeFactorsList_nodup {d : ℕ} (hdsq : Squarefree d) :
    d.primeFactorsList.Nodup :=
  hdsq.nodup_primeFactorsList

/-- The product of the prime-factor word of a positive integer is the
integer itself. -/
theorem primeFactorsList_prod {d : ℕ} (hdpos : 0 < d) :
    d.primeFactorsList.prod = d :=
  Nat.prod_primeFactorsList hdpos.ne'

/-- Full word specification for a positive squarefree integer. -/
theorem squarefree_primeFactorsList_spec {d : ℕ} (hdpos : 0 < d)
    (hdsq : Squarefree d) :
    IsPrimeWordAbove 1 d.primeFactorsList ∧
      d.primeFactorsList.Nodup ∧ d.primeFactorsList.prod = d :=
  ⟨squarefree_primeFactorsList_isPrimeWord hdpos hdsq,
    squarefree_primeFactorsList_nodup hdsq,
    primeFactorsList_prod hdpos⟩

/-- A terminal decoration over a fixed arithmetic root. -/
structure FixedRootTerminal (v : ℕ) where
  d : ℕ
  d_pos : 0 < d
  d_squarefree : Squarefree d
  primitive : PrimitiveSemiperfect (v * d)

noncomputable instance (v : ℕ) : DecidableEq (FixedRootTerminal v) :=
  Classical.decEq _

/-- The ordered prime word of a fixed-root terminal decoration. -/
def fixedRootTerminalWord {v : ℕ} (terminal : FixedRootTerminal v) : List ℕ :=
  terminal.d.primeFactorsList

/-- Every fixed-root terminal word is a valid increasing prime word. -/
theorem fixedRootTerminalWord_isPrimeWord {v : ℕ}
    (terminal : FixedRootTerminal v) :
    IsPrimeWordAbove 1 (fixedRootTerminalWord terminal) :=
  squarefree_primeFactorsList_isPrimeWord terminal.d_pos terminal.d_squarefree

/-- The word product is the terminal decoration factor. -/
@[simp]
theorem fixedRootTerminalWord_prod {v : ℕ}
    (terminal : FixedRootTerminal v) :
    (fixedRootTerminalWord terminal).prod = terminal.d :=
  primeFactorsList_prod terminal.d_pos

/-- The fixed-root terminal word encoding is injective. -/
theorem fixedRootTerminalWord_injective {v : ℕ} :
    Function.Injective (@fixedRootTerminalWord v) := by
  intro x y hword
  have hprod := congrArg List.prod hword
  have hdeq : x.d = y.d := by simpa using hprod
  cases x with
  | mk xd xpos xsquarefree xprimitive =>
      cases y with
      | mk yd ypos ysquarefree yprimitive =>
          simp only at hdeq
          subst yd
          rfl

/-- Fixed-root terminal words are prefix-free. -/
theorem fixedRootTerminalWord_prefixFree {v : ℕ} (hv : 0 < v)
    (x y : FixedRootTerminal v)
    (hprefix : fixedRootTerminalWord x <+: fixedRootTerminalWord y) :
    fixedRootTerminalWord x = fixedRootTerminalWord y := by
  have hdiv : x.d ∣ y.d :=
    dvd_of_primeFactorsList_isPrefix x.d_pos hprefix
  have hdeq : x.d = y.d :=
    fixedRoot_primitive_antichain hv x.primitive y.primitive hdiv
  exact congrArg Nat.primeFactorsList hdeq

/-- A canonical non-PND primitive semiperfect endpoint whose decorated root
is a prescribed value `v`. -/
structure CanonicalDecorationTerminal (v : ℕ) where
  N : ℕ
  primitive : PrimitiveSemiperfect N
  nonPND : ¬PND N
  root_eq : (canonicalDecoration N).v = v

noncomputable instance (v : ℕ) :
    DecidableEq (CanonicalDecorationTerminal v) :=
  Classical.decEq _

namespace CanonicalDecorationTerminal

/-- The remaining squarefree factor of a canonical terminal. -/
def decoration {v : ℕ} (terminal : CanonicalDecorationTerminal v) : ℕ :=
  (canonicalDecoration terminal.N).d

/-- The canonical arithmetic factorization is `N = v * d`. -/
theorem root_mul_decoration {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) :
    v * terminal.decoration = terminal.N := by
  calc
    v * terminal.decoration =
        (canonicalDecoration terminal.N).v * terminal.decoration := by
      rw [terminal.root_eq]
    _ = terminal.N :=
      canonicalDecoration_v_mul_d terminal.primitive terminal.nonPND

/-- The remaining factor of a canonical terminal is positive. -/
theorem decoration_pos {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) :
    0 < terminal.decoration := by
  apply Nat.pos_of_mul_pos_left
  rw [terminal.root_mul_decoration]
  exact terminal.primitive.1.1

/-- The remaining factor of a canonical terminal is squarefree. -/
theorem decoration_squarefree {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) :
    Squarefree terminal.decoration :=
  canonicalDecoration_d_squarefree terminal.primitive terminal.nonPND

/-- The canonical endpoint is primitive semiperfect in fixed-root product
form. -/
theorem primitive_product {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) :
    PrimitiveSemiperfect (v * terminal.decoration) := by
  rw [terminal.root_mul_decoration]
  exact terminal.primitive

/-- A canonical terminal viewed as a fixed-root arithmetic terminal. -/
def toFixedRootTerminal {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) : FixedRootTerminal v where
  d := terminal.decoration
  d_pos := terminal.decoration_pos
  d_squarefree := terminal.decoration_squarefree
  primitive := terminal.primitive_product

/-- The ordered prime-factor word of a canonical terminal. -/
def word {v : ℕ} (terminal : CanonicalDecorationTerminal v) : List ℕ :=
  terminal.decoration.primeFactorsList

/-- The canonical terminal word is the corresponding fixed-root word. -/
theorem word_eq_fixedRootTerminalWord {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) :
    terminal.word = fixedRootTerminalWord terminal.toFixedRootTerminal :=
  rfl

/-- Every canonical terminal word is a valid increasing prime word. -/
theorem word_isPrimeWord {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) :
    IsPrimeWordAbove 1 terminal.word :=
  squarefree_primeFactorsList_isPrimeWord terminal.decoration_pos
    terminal.decoration_squarefree

/-- The product of a canonical terminal word is its decoration factor. -/
@[simp]
theorem word_prod {v : ℕ} (terminal : CanonicalDecorationTerminal v) :
    terminal.word.prod = terminal.decoration :=
  primeFactorsList_prod terminal.decoration_pos

/-- The canonical fixed-root word encoding is injective. -/
theorem word_injective (v : ℕ) :
    Function.Injective (@word v) := by
  intro x y hword
  have hdecoration : x.decoration = y.decoration := by
    have hprod := congrArg List.prod hword
    simpa using hprod
  have hN : x.N = y.N := by
    calc
      x.N = v * x.decoration := x.root_mul_decoration.symm
      _ = v * y.decoration := by rw [hdecoration]
      _ = y.N := y.root_mul_decoration
  cases x with
  | mk xN xprimitive xnonPND xroot =>
      cases y with
      | mk yN yprimitive ynonPND yroot =>
          simp only at hN
          subst yN
          rfl

/-- Canonical terminal words over a fixed positive decorated root are
prefix-free. -/
theorem word_prefixFree {v : ℕ} (hv : 0 < v)
    (x y : CanonicalDecorationTerminal v)
    (hprefix : x.word <+: y.word) :
    x.word = y.word := by
  have hdiv : x.decoration ∣ y.decoration :=
    dvd_of_primeFactorsList_isPrefix x.decoration_pos hprefix
  have hdeq : x.decoration = y.decoration :=
    fixedRoot_primitive_antichain hv x.primitive_product
      y.primitive_product hdiv
  exact congrArg Nat.primeFactorsList hdeq

end CanonicalDecorationTerminal

/-- Build the prime-word prefix-closure model for canonical terminals over a
fixed decorated root. The finite `Admissible` proof remains an explicit input
from the candidate, forced, and bootstrap estimates. -/
def canonicalDecorationPrefixClosureModel
    (v : ℕ) (hv : 0 < v)
    (terminalCharge budget : List ℕ → ℝ)
    (hadmissible : ∀ terminals : Finset (CanonicalDecorationTerminal v),
      PrefixTree.Admissible reciprocalPrimeEdgeWeight terminalCharge budget []
        (PrefixTree.prefixTrie
          (terminals.image CanonicalDecorationTerminal.word))) :
    PrefixClosureModel (CanonicalDecorationTerminal v) ℕ where
  word := CanonicalDecorationTerminal.word
  word_injective := CanonicalDecorationTerminal.word_injective v
  word_prefixFree := fun i j hprefix ↦
    CanonicalDecorationTerminal.word_prefixFree hv i j hprefix
  edgeWeight := reciprocalPrimeEdgeWeight
  terminalCharge := terminalCharge
  budget := budget
  edgeWeight_nonneg := by
    intro pre p
    exact inv_nonneg.mpr (Nat.cast_nonneg p)
  admissible := hadmissible

/-- Once the finite prefix-closure admissibility estimate is supplied, the
reciprocals of the squarefree decoration factors are summable with the stated
root-budget bound. -/
theorem canonicalDecorationFactor_summable_of_prefixClosure
    (v : ℕ) (hv : 0 < v)
    (terminalCharge budget : List ℕ → ℝ)
    (hadmissible : ∀ terminals : Finset (CanonicalDecorationTerminal v),
      PrefixTree.Admissible reciprocalPrimeEdgeWeight terminalCharge budget []
        (PrefixTree.prefixTrie
          (terminals.image CanonicalDecorationTerminal.word)))
    (terminalLowerBound : ℝ) (hlower_pos : 0 < terminalLowerBound)
    (hcharge : ∀ terminal : CanonicalDecorationTerminal v,
      terminalLowerBound ≤ terminalCharge terminal.word) :
    Summable (fun terminal : CanonicalDecorationTerminal v ↦
      ((terminal.decoration : ℝ)⁻¹)) ∧
      ∑' terminal : CanonicalDecorationTerminal v,
          ((terminal.decoration : ℝ)⁻¹) ≤
        budget [] / terminalLowerBound := by
  let model := canonicalDecorationPrefixClosureModel v hv
    terminalCharge budget hadmissible
  have hresult := reciprocalPrimeProduct_summable_of_prefixClosure
    model rfl terminalLowerBound hlower_pos hcharge
  simpa [model, canonicalDecorationPrefixClosureModel] using hresult

/-- The fixed-root endpoint reciprocal is the root reciprocal times the
decoration reciprocal. -/
theorem CanonicalDecorationTerminal.endpoint_reciprocal {v : ℕ}
    (terminal : CanonicalDecorationTerminal v) :
    ((terminal.N : ℝ)⁻¹) =
      (v : ℝ)⁻¹ * (terminal.decoration : ℝ)⁻¹ := by
  rw [← terminal.root_mul_decoration]
  simp only [Nat.cast_mul, mul_inv_rev]
  ring

/-- The same explicit admissibility input yields reciprocal summability of
the canonical endpoints over a fixed positive decorated root. -/
theorem canonicalDecorationEndpoint_summable_of_prefixClosure
    (v : ℕ) (hv : 0 < v)
    (terminalCharge budget : List ℕ → ℝ)
    (hadmissible : ∀ terminals : Finset (CanonicalDecorationTerminal v),
      PrefixTree.Admissible reciprocalPrimeEdgeWeight terminalCharge budget []
        (PrefixTree.prefixTrie
          (terminals.image CanonicalDecorationTerminal.word)))
    (terminalLowerBound : ℝ) (hlower_pos : 0 < terminalLowerBound)
    (hcharge : ∀ terminal : CanonicalDecorationTerminal v,
      terminalLowerBound ≤ terminalCharge terminal.word) :
    Summable (fun terminal : CanonicalDecorationTerminal v ↦
      ((terminal.N : ℝ)⁻¹)) ∧
      ∑' terminal : CanonicalDecorationTerminal v,
          ((terminal.N : ℝ)⁻¹) ≤
        (v : ℝ)⁻¹ * (budget [] / terminalLowerBound) := by
  obtain ⟨hsumDecoration, hboundDecoration⟩ :=
    canonicalDecorationFactor_summable_of_prefixClosure v hv
      terminalCharge budget hadmissible terminalLowerBound hlower_pos hcharge
  have hsumScaled : Summable (fun terminal : CanonicalDecorationTerminal v ↦
      (v : ℝ)⁻¹ * (terminal.decoration : ℝ)⁻¹) :=
    Summable.mul_left (v : ℝ)⁻¹ hsumDecoration
  refine ⟨hsumScaled.congr (fun terminal ↦ terminal.endpoint_reciprocal.symm), ?_⟩
  calc
    (∑' terminal : CanonicalDecorationTerminal v,
        ((terminal.N : ℝ)⁻¹)) =
        ∑' terminal : CanonicalDecorationTerminal v,
          (v : ℝ)⁻¹ * (terminal.decoration : ℝ)⁻¹ :=
      tsum_congr fun terminal ↦ terminal.endpoint_reciprocal
    _ = (v : ℝ)⁻¹ *
        ∑' terminal : CanonicalDecorationTerminal v,
          (terminal.decoration : ℝ)⁻¹ := tsum_mul_left
    _ ≤ (v : ℝ)⁻¹ * (budget [] / terminalLowerBound) :=
      mul_le_mul_of_nonneg_left hboundDecoration
        (inv_nonneg.mpr (Nat.cast_nonneg v))

end

end LeanProofs.E469.Main
