import LeanProofs.OCP.Erdos470IStructure.SeedPair

/-!
# Tools for the kernel tables of Lemma 3 of `erdos470-i/structure`

* `compositeB`: a trial-division test (`compositeB_spec`: a number it flags is not prime), used to show that a
  list of primes in a range is complete (`mem_of_primesComplete`);
* `pairTable`: `pairOK` for every pair `p < q` from two lists (`pairOK_of_table`), in pieces joined by
  `pairTable_append`.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

/-- `List.all`, written with the recursor for kernel evaluation. -/
noncomputable def allK (f : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => f x && ih) l

theorem allK_spec {f : ℕ → Bool} : ∀ {l : List ℕ}, allK f l = true → ∀ x ∈ l, f x = true
  | [], _, x, hx => absurd hx List.not_mem_nil
  | y :: l, h, x, hx => by
    have h' : (f y && allK f l) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h'.1
    · exact allK_spec h'.2 x hx

/-- The table of pairs: every `p ∈ Pp` and `q ∈ Pq` with `p < q` pass `pairOK`. -/
noncomputable def pairTable (h : ℕ) (ds : List ℕ) (S : ℕ) (Pp Pq : List ℕ) : Bool :=
  allK (fun p => allK (fun q => !(Nat.blt p q) || pairOK h ds S p q) Pq) Pp

/-- `List.any`, written with the recursor. -/
noncomputable def anyK (f : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => f x || ih) l

theorem anyK_spec {f : ℕ → Bool} : ∀ {l : List ℕ}, anyK f l = true → ∃ x ∈ l, f x = true
  | [], h => absurd h (by simp [anyK])
  | y :: l, h => by
    have h' : (f y || anyK f l) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨y, List.mem_cons_self, h'⟩
    · obtain ⟨x, hx, hfx⟩ := anyK_spec h'
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- Trial division by the primes up to `43`: enough to recognize every composite number below `47² = 2209`. -/
noncomputable def compositeB (n : ℕ) : Bool :=
  anyK (fun d => Nat.beq (n % d) 0 && Nat.blt d n) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

theorem compositeB_spec {n : ℕ} (h : compositeB n = true) : ¬ n.Prime := by
  obtain ⟨d, hd, hdn⟩ := anyK_spec h
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hdn
  have hd2 : 2 ≤ d := by simp at hd; omega
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdn.1) with h1 | h1 <;> omega

/-- `f a, f (a + 1), …, f (a + n - 1)` are all `true` (by the recursor on `n`). -/
noncomputable def rangeAllK (f : ℕ → Bool) (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => f (a + i) && ih) n

theorem rangeAllK_spec {f : ℕ → Bool} {a : ℕ} : ∀ {n : ℕ}, rangeAllK f a n = true → ∀ i < n, f (a + i) = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : (f (a + n) && rangeAllK f a n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact rangeAllK_spec h'.2 i hi
    · exact h'.1

/-- The hole test of a base: on `[a, a + n)`, every `y` is a listed hole or a subset sum (bit `y` of `v`). -/
theorem seed_D_of_k {H : List ℕ} {v a n y : ℕ}
    (h : rangeAllK (fun y => anyK (Nat.beq y) H || v.testBit y) a n = true) (h1 : a ≤ y) (h2 : y < a + n) :
    y ∈ H.toFinset ∨ v.testBit y = true := by
  have := rangeAllK_spec h (y - a) (by omega)
  rw [show a + (y - a) = y by omega, Bool.or_eq_true] at this
  rcases this with h | h
  · obtain ⟨x, hx, hxy⟩ := anyK_spec h
    rw [Nat.beq_eq] at hxy
    exact Or.inl (List.mem_toFinset.2 (hxy ▸ hx))
  · exact Or.inr h

/-- The prime list `P` contains every prime of `[a, a + n)`. -/
noncomputable def primesComplete (P : List ℕ) (a n : ℕ) : Bool :=
  rangeAllK (fun x => anyK (Nat.beq x) P || compositeB x) a n

theorem mem_of_primesComplete {P : List ℕ} {a n x : ℕ} (h : primesComplete P a n = true) (hx : x.Prime)
    (h1 : a ≤ x) (h2 : x < a + n) : x ∈ P := by
  have := rangeAllK_spec h (x - a) (by omega)
  rw [show a + (x - a) = x by omega, Bool.or_eq_true] at this
  rcases this with h | h
  · obtain ⟨y, hy, hxy⟩ := anyK_spec h
    rw [Nat.beq_eq] at hxy
    exact hxy ▸ hy
  · exact absurd hx (compositeB_spec h)

theorem allK_append (f : ℕ → Bool) : ∀ l₁ l₂ : List ℕ, allK f (l₁ ++ l₂) = (allK f l₁ && allK f l₂)
  | [], l₂ => by simp [allK]
  | x :: l₁, l₂ => by
    show (f x && allK f (l₁ ++ l₂)) = ((f x && allK f l₁) && allK f l₂)
    rw [allK_append f l₁ l₂, Bool.and_assoc]

theorem pairTable_append {h S : ℕ} {ds Pq : List ℕ} {P₁ P₂ : List ℕ} (h₁ : pairTable h ds S P₁ Pq = true)
    (h₂ : pairTable h ds S P₂ Pq = true) : pairTable h ds S (P₁ ++ P₂) Pq = true := by
  unfold pairTable at *
  rw [allK_append, h₁, h₂]; rfl

theorem pairOK_of_table {h S : ℕ} {ds Pp Pq : List ℕ} (ht : pairTable h ds S Pp Pq = true) {p q : ℕ}
    (hp : p ∈ Pp) (hq : q ∈ Pq) (hpq : p < q) : pairOK h ds S p q = true := by
  have := allK_spec (allK_spec ht p hp) q hq
  have hb : Nat.blt p q = true := by rw [Nat.blt_eq]; exact hpq
  rw [hb] at this
  simpa using this

end LeanProofs.OCP.Erdos470IStructure
