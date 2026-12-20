import LeanProofs.OCP.GraphHunt2EulerDiameter.Maximum
import LeanProofs.OCP.GraphHunt2EulerDiameter.Statements

/-! # Theorem 1 of graph-hunt-2/euler-diameter from the paper's Lean (`maximum`)

New bridge: `Paper.P n d i` is the layered graph `chain f` of the layer function, which is a `Layout`
whose layers other than `i` are singletons; isomorphic copies of a layered graph are layered. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter

open SimpleGraph Finset Classical

/-- The layer function of `P_{n,d}(i)` as an integer function on `Fin n`. -/
def lay (n d i : ℕ) (x : Fin n) : ℤ := (Paper.layer n d i x : ℤ)

theorem P_eq_chain (n d i : ℕ) : Paper.P n d i = chain (lay n d i) := by
  ext x y
  simp only [Paper.P, chain, near, lay]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩

theorem layout_P {n d i : ℕ} (hd : 2 ≤ d) (hn : d < n) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ d) :
    Layout (d : ℤ) (lay n d i) ∧ ∀ k ∈ Icc (0 : ℤ) d, k ≠ i → sizes (lay n d i) k = 1 := by
  have full : ∀ k ∈ Icc (0 : ℤ) d, ∃ x, lay n d i x = k := by
    intro k hk
    obtain ⟨a, b⟩ := mem_Icc.mp hk
    by_cases h1 : k < i
    · refine ⟨⟨k.toNat, by omega⟩, ?_⟩
      simp only [lay, Paper.layer]; split_ifs <;> omega
    by_cases h2 : k = i
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp only [lay, Paper.layer]; split_ifs <;> omega
    · refine ⟨⟨k.toNat + (n - d) - 1, by omega⟩, ?_⟩
      simp only [lay, Paper.layer]; split_ifs <;> omega
  have ones : ∀ k ∈ Icc (0 : ℤ) d, k ≠ i → sizes (lay n d i) k = 1 := by
    intro k hk ne
    obtain ⟨x, hx⟩ := full k hk
    refine unique_size _ _ x fun y => ⟨fun hy => ?_, fun h => h ▸ hx⟩
    apply Fin.ext
    simp only [lay, Paper.layer] at hx hy
    split_ifs at hx hy <;> omega
  refine ⟨⟨fun x => ?_, full, ones 0 (mem_Icc.mpr (by omega)) (by omega),
    ones d (mem_Icc.mpr (by omega)) (by omega)⟩, ones⟩
  rw [mem_Icc]
  have := x.isLt
  simp only [lay, Paper.layer]; split_ifs <;> omega

theorem shape_P {n d : ℕ} (hd : 2 ≤ d) (hn : d < n) :
    Shape (d : ℤ) (Paper.P n d (if d ≤ 3 then 1 else 2)) := by
  set i := if d ≤ 3 then 1 else 2 with hi
  have hpl : place (d : ℤ) = (i : ℤ) := by
    unfold place; rw [hi]; split_ifs <;> simp_all <;> omega
  obtain ⟨hl, ones⟩ := layout_P (n := n) (i := i) hd hn (by rw [hi]; split_ifs <;> omega)
    (by rw [hi]; split_ifs <;> omega)
  refine ⟨lay n d i, hl, P_eq_chain n d i, ?_⟩
  rw [hpl]
  exact (hl.peak (mem_Icc.mpr ⟨by omega, by rw [hi]; split_ifs <;> omega⟩) ones).2

/-- Isomorphic copies of a layered graph are layered. -/
theorem shape_of_iso {V U : Type} [Fintype V] [Fintype U] {d : ℤ} {G : SimpleGraph V}
    {H : SimpleGraph U} (e : G ≃g H) (hH : Shape d H) (hc : Fintype.card V = Fintype.card U) :
    Shape d G := by
  obtain ⟨f, hf, rfl, hs⟩ := hH
  have hsz : sizes (f ∘ e) = sizes f := by
    funext k
    unfold sizes
    congr 1
    exact_mod_cast Finset.card_bij (fun x _ => e x) (by simp) (fun _ _ _ _ h => e.injective h)
      (fun y hy => ⟨e.symm y, by simpa using hy, by simp⟩)
  have hex : excess V d = excess U d := by unfold excess; rw [hc]
  refine ⟨f ∘ e, ⟨fun x => hf.bounded (e x), fun k hk => ?_, by rw [hsz]; exact hf.first,
    by rw [hsz]; exact hf.last⟩, ?_, by rw [hsz, hs, hex]⟩
  · obtain ⟨y, hy⟩ := hf.full k hk
    exact ⟨e.symm y, by simp [hy]⟩
  · ext x y
    rw [← e.map_adj_iff]
    show (e x ≠ e y ∧ _) ↔ (x ≠ y ∧ _)
    rw [e.injective.ne_iff]
    rfl

theorem I_eq (l : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) : Paper.I (Paper.fl l) G = sombor l G := by
  unfold Paper.I sombor
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [unorderedWeight, Sym2.lift_mk, Paper.fl]
    rw [show Real.sqrt ((G.degree y : ℝ) ^ 2 + l * (G.degree y) * (G.degree x) + (G.degree x : ℝ) ^ 2) =
      Real.sqrt ((G.degree x : ℝ) ^ 2 + l * (G.degree x) * (G.degree y) + (G.degree y : ℝ) ^ 2) by
        congr 1; ring]
    unfold W; ring

theorem target_maximizer {n d : ℕ} (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n) :
    Maximizer d (Paper.target n d) ∧ (Paper.target n d).Connected ∧ (Paper.target n d).diam = d := by
  by_cases h1 : d = 1
  · subst h1
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    have ht : Paper.target n 1 = ⊤ := by simp [Paper.target]
    rw [ht]
    exact ⟨by simp [Maximizer], connected_top, diam_top⟩
  · have hd : 2 ≤ d := by omega
    have hs := shape_P hd hdn
    have ht : Paper.target n d = Paper.P n d (if d ≤ 3 then 1 else 2) := by
      simp only [Paper.target, if_neg h1]; split_ifs <;> rfl
    rw [ht]
    obtain ⟨f, hf, he, -⟩ := hs
    obtain ⟨c, dm⟩ := hf.diameter (by omega)
    refine ⟨by simp only [Maximizer, if_neg h1]; exact shape_P hd hdn, he ▸ c, ?_⟩
    rw [he]; exact_mod_cast dm

theorem theorem_1 : Paper.Theorem_1 := by
  intro n d l hn2 hd1 hdn hl0 hl2
  have hn : d < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨G0, -, -, -, all⟩ := maximum ⟨hl0, hl2⟩ (Fin n) d hd1 hn
  obtain ⟨tmax, tc, tdiam⟩ := target_maximizer hn2 hd1 (by omega)
  obtain ⟨tle, tiff, tiso⟩ := all _ tc tdiam
  have tval := tiff.mpr tmax
  refine ⟨⟨tc, tdiam, fun H hc hdm => ?_⟩, fun G => ⟨fun ⟨gc, gdm, gmax⟩ => ?_, fun ⟨e⟩ => ?_⟩⟩
  · rw [I_eq, I_eq, tval]; exact (all H hc hdm).1
  · have hle := (all G gc gdm).1
    have hge := gmax _ tc tdiam
    rw [I_eq, I_eq, tval] at hge
    obtain ⟨e1⟩ := (all G gc gdm).2.2 (le_antisymm hle hge)
    obtain ⟨e2⟩ := tiso tval
    exact ⟨e1.symm.trans e2⟩
  · -- `G` is a maximizer: transport the shape of the target
    have gmax : Maximizer d G ∧ G.Connected ∧ G.diam = d := by
      by_cases h1 : d = 1
      · subst h1
        have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
        have ht : Paper.target n 1 = ⊤ := by simp [Paper.target]
        rw [ht] at e
        have hG : G = ⊤ := by
          ext x y
          rw [← e.map_adj_iff, top_adj, top_adj, e.injective.ne_iff]
        subst hG
        exact ⟨by simp [Maximizer], connected_top, diam_top⟩
      · have ht : Maximizer d (Paper.target n d) := tmax
        simp only [Maximizer, if_neg h1] at ht
        have hs := shape_of_iso e ht rfl
        obtain ⟨f, hf, he, -⟩ := hs
        obtain ⟨c, dm⟩ := hf.diameter (by omega)
        refine ⟨by simp only [Maximizer, if_neg h1]; exact shape_of_iso e ht rfl, he ▸ c, ?_⟩
        rw [he]; exact_mod_cast dm
    obtain ⟨gm, gc, gdm⟩ := gmax
    refine ⟨gc, gdm, fun H hc hdm => ?_⟩
    rw [I_eq, I_eq, (all G gc gdm).2.1.mpr gm]
    exact (all H hc hdm).1

theorem theorem_1_nonvacuous : ∃ n d : ℕ, ∃ l : ℝ, 2 ≤ n ∧ 1 ≤ d ∧ d ≤ n - 1 ∧ 0 ≤ l ∧ l < 2 :=
  ⟨2, 1, 1, by norm_num⟩

end LeanProofs.OCP.GraphHunt2EulerDiameter
