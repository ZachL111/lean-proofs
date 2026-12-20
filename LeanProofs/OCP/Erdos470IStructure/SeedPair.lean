import LeanProofs.OCP.Erdos470IStructure.SeedCount
import LeanProofs.OCP.Erdos470IStructure.SeedBits
import LeanProofs.OCP.Erdos470IStructure.SeedStep

/-!
# Lemma 3 of `erdos470-i/structure` for one pair `p < q`, from a Boolean check

`pairOK h ds p q` is the list of finite checks that the proof of Lemma 3 asks of a pair (the paper's
`pair_checks` in `check.py`): `p < q < 2p`, `q ≤ S`, `28p ≤ B`, `U - 2B + 1 ≥ 2pq`, `p, q ∤ h`, the coins
`d, pd, qd` (`d ∣ h`) distinct and, taken in increasing order, each at most six above the preceding total, the
residues of `𝒟(hq)` modulo `p` and of `𝒟(hp)` modulo `q` complete, and `rB + V ≤ s(hpq) - B + 1` for both
choices. Here `ds` lists the divisors of `h`, `S = σ(h)`, `B = 48h`, `U = S(1 + p + q)`, `V = S(1 + t)`.

`seed_of_pairOK`: for primes `p, q` passing the check (and a base `h` with the properties of `315` and `1155`
listed as hypotheses, verified separately), `h p^a q^b` has the interval at `B` and `G ≤ 6` for all `a, b ≥ 1`.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

/-- The finite checks of the proof of Lemma 3 for the pair `p < q` on the base `h` with divisor list `ds`
and `S = σ(h)`. -/
noncomputable def pairOK (h : ℕ) (ds : List ℕ) (S p q : ℕ) : Bool :=
  Nat.blt p q && Nat.blt q (2 * p) && Nat.ble q S && Nat.ble (28 * p) (48 * h) &&
  Nat.ble (2 * (p * q) + 2 * (48 * h)) (S * (1 + p + q) + 1) &&
  !(Nat.beq (h % p) 0) && !(Nat.beq (h % q) 0) &&
  chainK (sortK (ds ++ mulK p ds ++ mulK q ds)) 0 0 &&
  Nat.beq (resK p (ds ++ mulK q ds)) (2 ^ p - 1) && Nat.beq (resK q (ds ++ mulK p ds)) (2 ^ q - 1) &&
  Nat.ble (p * (48 * h) + S * (1 + q) + 48 * h + h * p * q) (S * (1 + p) * (1 + q) + 1) &&
  Nat.ble (q * (48 * h) + S * (1 + p) + 48 * h + h * p * q) (S * (1 + p) * (1 + q) + 1)

theorem seed_sum_map_mul (c : ℕ) : ∀ l : List ℕ, (l.map (c * ·)).sum = c * l.sum
  | [] => by simp
  | x :: l => by simp [seed_sum_map_mul c l, mul_add]

theorem seed_toFinset_map (c : ℕ) (l : List ℕ) : (l.map (c * ·)).toFinset = l.toFinset.image (c * ·) := by
  ext x; simp

/-- `v + p b ∈ 𝒟(hp)` for `v, b ∈ 𝒟(h)`. -/
theorem seed_mem_Dhp {h p v b : ℕ} (hp : p.Prime) (hph : ¬ p ∣ h) (h0 : 0 < h)
    (hv : v ∈ sums h.divisors) (hb : b ∈ sums h.divisors) : v + p * b ∈ sums (h * p).divisors := by
  have hdh : h.divisors = insert h h.properDivisors := (Nat.insert_self_properDivisors h0.ne').symm
  have hhp0 : h * p ≠ 0 := Nat.mul_ne_zero h0.ne' hp.ne_zero
  have hdhp : (h * p).divisors = insert (h * p) (h * p).properDivisors :=
    (Nat.insert_self_properDivisors hhp0).symm
  have key : ∀ b', b' ∈ ppSums h → v + p * b' ∈ ppSums (h * p) := by
    intro b' hb'
    have := seed_mem_succ (e := 0) hp hph h0 hv (by simpa using hb')
    simpa using this
  rw [hdh, mem_sums_insert Nat.self_notMem_properDivisors] at hb
  rcases hb with hb | ⟨hhb, hb⟩
  · exact sums_mono Nat.properDivisors_subset_divisors (key b hb)
  · have h1 := key (b - h) hb
    rw [hdhp, mem_sums_insert Nat.self_notMem_properDivisors]
    refine Or.inr ⟨?_, ?_⟩
    · have : p * h ≤ p * b := Nat.mul_le_mul_left p hhb
      rw [mul_comm h p]; omega
    · have e : v + p * b - h * p = v + p * (b - h) := by
        rw [Nat.mul_sub, mul_comm h p]
        have : p * h ≤ p * b := Nat.mul_le_mul_left p hhb
        omega
      rw [e]; exact h1

/-- `v + p b + q (a + p c) ∈ 𝒫(hpq)` for `v, b, a ∈ 𝒟(h)`, `c ∈ 𝒫(h)`. -/
theorem seed_mem_hpq {h p q v b a c : ℕ} (hp : p.Prime) (hq : q.Prime) (hph : ¬ p ∣ h) (hqh : ¬ q ∣ h)
    (hpq : p ≠ q) (h0 : 0 < h) (hv : v ∈ sums h.divisors) (hb : b ∈ sums h.divisors)
    (ha : a ∈ sums h.divisors) (hc : c ∈ ppSums h) :
    v + p * b + q * (a + p * c) ∈ ppSums (h * p * q) := by
  have hqhp : ¬ q ∣ h * p := by
    intro hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
    · exact hqh h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h1).symm
  have h1 : a + p * c ∈ ppSums (h * p) := by
    have := seed_mem_succ (e := 0) hp hph h0 ha (by simpa using hc)
    simpa using this
  have h2 := seed_mem_Dhp hp hph h0 hv hb
  have := seed_mem_succ (e := 0) hq hqhp (Nat.mul_pos h0 hp.pos) h2 (by simpa using h1)
  simpa using this

/-- `s(hpq) + hpq = σ(h)(1 + p)(1 + q)`. -/
theorem seed_properSum_hpq {h p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hph : ¬ p ∣ h) (hqh : ¬ q ∣ h)
    (hpq : p ≠ q) (h0 : 0 < h) :
    properSum (h * p * q) + h * p * q = (∑ i ∈ h.divisors, i) * (1 + p) * (1 + q) := by
  have hqhp : ¬ q ∣ h * p := by
    intro hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
    · exact hqh h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h1).symm
  have e1 := seed_properSum_succ (e := 0) hp hph h0
  have e2 := seed_properSum_succ (e := 0) hq hqhp (Nat.mul_pos h0 hp.pos)
  simp only [zero_add, pow_one, pow_zero, mul_one] at e1 e2
  have e3 : ∑ i ∈ (h * p).divisors, i = properSum (h * p) + h * p :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have e4 : ∑ i ∈ h.divisors, i = properSum h + h := Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [e2, e3, e1, e4]
  ring

/-- `σ(b₀) ≤ r (s(m) - 2B) + 1` for `b₀ = hX`, `m = b₀ r^e` (the last inequality of the proof of Lemma 3). -/
theorem seed_h2 {h X r e : ℕ} (hX : 1 ≤ X) (he : 1 ≤ e) (hr : 311 ≤ r) (hh : 315 ≤ h)
    (hsh : properSum h + 6 = h) :
    (∑ i ∈ (h * X).divisors, i) + 2 * (r * (48 * h)) ≤ r * properSum (h * X * r ^ e) + 1 := by
  have hh0 : 0 < h := by omega
  have hX0 : 0 < X := by omega
  have hr0 : 0 < r := by omega
  set Y := properSum (h * X)
  have hY : X * properSum h ≤ Y := by
    have := mul_properSum_le hh0 hX0; rwa [mul_comm X h] at this
  have hσ : ∑ i ∈ (h * X).divisors, i = Y + h * X := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hm : r * Y ≤ properSum (h * X * r ^ e) := by
    have h1 : r ^ e * Y ≤ properSum (h * X * r ^ e) := by
      have := mul_properSum_le (Nat.mul_pos hh0 hX0) (pow_pos hr0 e)
      rwa [mul_comm (r ^ e) (h * X)] at this
    have h2 : r * Y ≤ r ^ e * Y := Nat.mul_le_mul_right Y (by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ e := Nat.pow_le_pow_right hr0 he)
    omega
  rw [hσ]
  have a1 : r * (X * properSum h) ≤ r * Y := Nat.mul_le_mul_left r hY
  have a2 : 311 * (r * Y) ≤ r * (r * Y) := Nat.mul_le_mul_right (r * Y) hr
  have a3 : 97 * h ≤ 310 * properSum h := by omega
  have a3' : r * X * (97 * h) ≤ r * X * (310 * properSum h) := Nat.mul_le_mul_left (r * X) a3
  have a4 : h * X ≤ r * X * h := by
    have := Nat.mul_le_mul_right (h * X) hr0
    calc h * X = 1 * (h * X) := (one_mul _).symm
      _ ≤ r * (h * X) := this
      _ = r * X * h := by ring
  have a5 : r * h ≤ r * X * h := by
    have := Nat.mul_le_mul_left (r * h) hX
    calc r * h = r * h * 1 := (mul_one _).symm
      _ ≤ r * h * X := this
      _ = r * X * h := by ring
  have a6 : Y ≤ r * Y := Nat.le_mul_of_pos_left Y hr0
  have a7 : r * (properSum (h * X * r ^ e)) ≥ r * (r * Y) := Nat.mul_le_mul_left r hm
  nlinarith

/-- Lemma 3 for one pair passing `pairOK`. -/
theorem seed_of_pairOK {h : ℕ} {ds : List ℕ} {H : Finset ℕ} (hh : 315 ≤ h) (hds : ds.toFinset = h.divisors)
    (hnd : ds.Nodup) (hsh : properSum h + 6 = h) (hH : H.card ≤ 9)
    (hD : ∀ y, y ≤ ds.sum → y ∉ H → y ∈ sums h.divisors)
    (hsmall : ∀ b, b ≤ 28 → b ≠ 2 → b ∈ sums h.divisors) (hgap : GapAll (ppSums h) (properSum h) 2)
    {S p q : ℕ} (hSum : ds.sum = S) (hp : p.Prime) (hq : q.Prime) (hp311 : 311 ≤ p)
    (hchk : pairOK h ds S p q = true) :
    ∀ a b, 1 ≤ a → 1 ≤ b →
      HasIntervalAt (48 * h) (h * p ^ a * q ^ b) ∧ gapP (h * p ^ a * q ^ b) ≤ 6 := by
  simp only [pairOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c89⟩, c10⟩, c11⟩, c12⟩, c13⟩ := hchk
  rw [mulK_eq, mulK_eq] at c89
  have c10' := Nat.eq_of_beq_eq_true c10
  have c11' := Nat.eq_of_beq_eq_true c11
  rw [resK_eq, mulK_eq] at c10' c11'
  obtain ⟨c8, hgapL⟩ := gapAll_of_chainK c89
  have hh0 : 0 < h := by omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hph : ¬ p ∣ h := by
    intro hd; rw [Nat.mod_eq_zero_of_dvd hd] at c6; exact absurd c6 (by decide)
  have hqh : ¬ q ∣ h := by
    intro hd; rw [Nat.mod_eq_zero_of_dvd hd] at c7; exact absurd c7 (by decide)
  have hpq : p ≠ q := by omega
  subst hSum
  set S := ds.sum with hSdef
  set B := 48 * h with hBdef
  have hS : ∑ i ∈ h.divisors, i = S := by rw [← hds, List.sum_toFinset _ hnd]; simp [hSdef]
  have hS' : S = properSum h + h := by rw [← hS]; exact Nat.sum_divisors_eq_sum_properDivisors_add_self
  set D := sums h.divisors with hDdef
  have hDS : ∀ v ∈ D, v ≤ S := fun v hv => hS ▸ le_total_of_mem_sums hv
  have hDc : ∀ v ∈ D, S - v ∈ D := fun v hv => hS ▸ sums_compl hv
  set U := S * (1 + p + q) with hUdef
  have hshpq := seed_properSum_hpq hp hq hph hqh hpq hh0
  rw [hS] at hshpq
  have hsU : properSum (h * p * q) = U + p * q * properSum h := by
    apply Nat.add_right_cancel (m := h * p * q)
    rw [hshpq, hS', hUdef, hS']; ring
  -- the set `𝒟(h) + p 𝒟(h) + q 𝒟(h)`
  set S1 := ((D ×ˢ D) ×ˢ D).image (fun x : (ℕ × ℕ) × ℕ => x.1.1 + p * x.1.2 + q * x.2) with hS1def
  have hS1mem : ∀ t ∈ S1, ∀ c ∈ ppSums h, t + p * q * c ∈ ppSums (h * p * q) := by
    intro t ht c hc
    obtain ⟨⟨⟨v, b⟩, a⟩, hx, rfl⟩ := mem_image.1 ht
    simp only [mem_product] at hx
    have := seed_mem_hpq hp hq hph hqh hpq hh0 hx.1.1 hx.1.2 hx.2 hc
    convert this using 1; ring
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hS1int : IntervalIn S1 B U := by
    intro x hx1 hx2
    by_cases hxh : 2 * x ≤ U
    · obtain ⟨b, hb, a, ha, v, hv, rfl⟩ :=
        seed_choice hD hH hsmall hcop (by omega) c1 c2 c3 c4 hx1 hxh
      exact mem_image.2 ⟨((v, b), a), by simp [mem_product, hv, hb, ha], rfl⟩
    · obtain ⟨b, hb, a, ha, v, hv, hx'⟩ :=
        seed_choice (x := U - x) hD hH hsmall hcop (by omega) c1 c2 c3 c4 (by omega) (by omega)
      refine mem_image.2 ⟨((S - v, S - b), S - a), by simp [mem_product, hDc v hv, hDc b hb, hDc a ha], ?_⟩
      have hb' : p * b ≤ p * S := Nat.mul_le_mul_left p (hDS b hb)
      have ha' : q * a ≤ q * S := Nat.mul_le_mul_left q (hDS a ha)
      have hv' := hDS v hv
      have e1 : p * (S - b) = p * S - p * b := Nat.mul_sub _ _ _
      have e2 : q * (S - a) = q * S - q * a := Nat.mul_sub _ _ _
      have e3 : U = S + p * S + q * S := by rw [hUdef]; ring
      simp only
      omega
  have hint1 : HasIntervalAt B (h * p * q) := by
    intro y hy1 hy2
    rw [hsU] at hy2
    obtain ⟨t, ht, c, hc, rfl⟩ := interval_translates hS1int (zero_mem_sums _) hgap
      (by rw [mul_comm (p * q) 2]; omega) y hy1 hy2
    exact hS1mem t ht c hc
  have hS1sub : S1 ⊆ ppSums (h * p * q) := by
    intro t ht
    have := hS1mem t ht 0 (zero_mem_sums _)
    simpa using this
  -- gaps at most six for the three small layers
  set L := ds ++ ds.map (p * ·) ++ ds.map (q * ·) with hLdef
  have hLsum : L.sum = U := by
    rw [hLdef, List.sum_append, List.sum_append, seed_sum_map_mul, seed_sum_map_mul, hUdef]; ring
  have hLS1 : sums L.toFinset ⊆ S1 := by
    have hn := c8
    rw [List.nodup_append] at hn
    obtain ⟨hn12, hn3, hd3⟩ := hn
    rw [List.nodup_append] at hn12
    obtain ⟨_, _, hd12⟩ := hn12
    have dis12 : Disjoint ds.toFinset (ds.map (p * ·)).toFinset := by
      rw [disjoint_left]; intro a ha hb
      exact hd12 a (List.mem_toFinset.1 ha) a (List.mem_toFinset.1 hb) rfl
    have dis3 : Disjoint (ds.toFinset ∪ (ds.map (p * ·)).toFinset) (ds.map (q * ·)).toFinset := by
      rw [disjoint_left]; intro a ha hb
      rw [← List.toFinset_append] at ha
      exact hd3 a (List.mem_toFinset.1 ha) a (List.mem_toFinset.1 hb) rfl
    intro t ht
    rw [hLdef, List.toFinset_append, List.toFinset_append] at ht
    obtain ⟨t12, h12, t3, h3, rfl⟩ := (mem_sums_union dis3).1 ht
    obtain ⟨t1, h1, t2, h2, rfl⟩ := (mem_sums_union dis12).1 h12
    rw [seed_toFinset_map, sums_image_mul hp0, hds] at h2
    rw [seed_toFinset_map, sums_image_mul hq0, hds] at h3
    rw [hds] at h1
    obtain ⟨b, hb, rfl⟩ := mem_image.1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h3
    exact mem_image.2 ⟨((t1, b), a), mem_product.2 ⟨mem_product.2 ⟨h1, hb⟩, ha⟩, rfl⟩
  have hgap1 : GapAll S1 U 6 := by
    have := hgapL
    rw [hLsum] at this
    exact this.mono hLS1 le_rfl
  have hG1 : gapP (h * p * q) ≤ 6 := seed_gapP_le hint1 hS1sub hgap1 (by
    have := Nat.mul_pos hp0 hq0
    omega)
  -- the residue sets and their totals
  have hqhp : ¬ q ∣ h * p := by
    intro hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
    · exact hqh h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h1).symm
  have hnP : (ds ++ ds.map (p * ·)).Nodup := (List.nodup_append.1 c8).1
  have hnQ : (ds ++ ds.map (q * ·)).Nodup :=
    c8.sublist (List.Sublist.append (List.sublist_append_left ds _) (List.Sublist.refl _))
  have hsumP : ∑ i ∈ (ds ++ ds.map (p * ·)).toFinset, i = S * (1 + p) := by
    rw [List.sum_toFinset _ hnP, List.map_id', List.sum_append, seed_sum_map_mul]; ring
  have hsumQ : ∑ i ∈ (ds ++ ds.map (q * ·)).toFinset, i = S * (1 + q) := by
    rw [List.sum_toFinset _ hnQ, List.map_id', List.sum_append, seed_sum_map_mul]; ring
  have hdvdh : ∀ x ∈ ds, x ∣ h := fun x hx =>
    Nat.dvd_of_mem_divisors (hds ▸ List.mem_toFinset.2 hx : x ∈ h.divisors)
  -- increasing the exponent of `q`
  have hQ : ∀ e, 1 ≤ e → HasIntervalAt B (h * p * q ^ e) ∧ gapP (h * p * q ^ e) ≤ 6 := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => simpa using ⟨hint1, hG1⟩
    | succ e he ih =>
      have hmono : properSum (h * p * q) ≤ properSum (h * p * q ^ e) := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        have := seed_properSum_mono (m := h * p * q) (k := q ^ e') (by positivity) (by positivity)
        rwa [show h * p * q * q ^ e' = h * p * q ^ (e' + 1) by ring] at this
      apply seed_step hq hqhp (Nat.mul_pos hh0 hp0) ?_ (resBits_full hq.one_lt.le hnP c11') ih.1 ih.2 ?_ ?_
      · intro x hx
        rw [List.mem_toFinset, List.mem_append, List.mem_map] at hx
        rw [Nat.mem_divisors]
        refine ⟨?_, Nat.mul_ne_zero hh0.ne' hp.ne_zero⟩
        rcases hx with hx | ⟨d, hd, rfl⟩
        · exact Dvd.dvd.mul_right (hdvdh x hx) p
        · rw [mul_comm h p]; exact Nat.mul_dvd_mul_left p (hdvdh d hd)
      · rw [hsumP]; omega
      · exact seed_h2 hp0 he (by omega) hh hsh
  -- increasing the exponent of `p`
  intro a b ha hb
  have hPb : ∀ e, 1 ≤ e → HasIntervalAt B (h * q ^ b * p ^ e) ∧ gapP (h * q ^ b * p ^ e) ≤ 6 := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => rw [show h * q ^ b * p ^ 1 = h * p * q ^ b by ring]; exact hQ b hb
    | succ e he ih =>
      have hphq : ¬ p ∣ h * q ^ b := by
        intro hd
        rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
        · exact hph h1
        · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h1))
      have hmono : properSum (h * p * q) ≤ properSum (h * q ^ b * p ^ e) := by
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        have := seed_properSum_mono (m := h * p * q) (k := q ^ b' * p ^ e') (by positivity) (by positivity)
        rwa [show h * p * q * (q ^ b' * p ^ e') = h * q ^ (b' + 1) * p ^ (e' + 1) by ring] at this
      apply seed_step hp hphq (by positivity) ?_ (resBits_full hp.one_lt.le hnQ c10') ih.1 ih.2 ?_ ?_
      · intro x hx
        rw [List.mem_toFinset, List.mem_append, List.mem_map] at hx
        rw [Nat.mem_divisors]
        refine ⟨?_, by positivity⟩
        rcases hx with hx | ⟨d, hd, rfl⟩
        · exact Dvd.dvd.mul_right (hdvdh x hx) _
        · rw [mul_comm h]
          exact Nat.mul_dvd_mul (dvd_pow_self q (by omega)) (hdvdh d hd)
      · rw [hsumQ]; omega
      · exact seed_h2 (Nat.one_le_pow _ _ hq0) he hp311 hh hsh
  have := hPb a ha
  rwa [show h * q ^ b * p ^ a = h * p ^ a * q ^ b by ring] at this

end LeanProofs.OCP.Erdos470IStructure
