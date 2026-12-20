# Status

Generated on 2026-12-19 from the audit of the private development repository (commit `dc3199a240`).

Each row is a result that one of the papers states as its own. **Full** means: a Lean theorem states the
result as the paper does, its proof depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`,
no file it imports contains `sorry` or an added axiom, and a reviewer who did not write the proof compared the
Lean statement with the paper. **Full, hypotheses open** is the same for a result about an object whose
existence is an open problem (an odd weird number, a solution of the Erdős–Moser equation), so that no
example of the hypotheses can be given. **Conditional** means proved in Lean from the published theorems
listed, which are stated here as hypotheses and have not been formalized. **Verified, not yet published**
means that the result has one of these statuses in the private development, and that its Lean files are
not in this repository yet because they also contain material that the author has not released; nothing
here lets a reader check such a row. Everything else is **not yet verified**, which says nothing about
whether it is true.

The reviewers were AI models working from the papers, with planted mismatches to test them. No human expert
has reviewed the papers or these statements.

## Erdős 469

### [erdos469-preprint](https://github.com/ZachL111/erdos469-preprint)

Every statement of this paper (3, lemmas included) is Full.

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `E469.Main.MainTheorem` | `E469.Main.mainTheorem` | RC-r2-fable |
| Lemma 2.1 | Full | `E469.Main.Lemma_2_1` | `E469.Main.lemma_2_1` | RC-r2-fable |
| Lemma 4.1 | Full | `E469.Main.Lemma_4_1` | `E469.Main.lemma_4_1` | RC-r2-fable |

## Erdős 142 collection

### [_readme](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/_readme)

4 of 10 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Record 1 | not yet verified | | | |
| Record 2 | Full | `E142.Readme.Record_R2` | `E142.Readme.record_R2` | RU-r6-fable |
| Record 3 | Full | `E142.Readme.Record_R3` | `E142.Readme.record_R3` | RU-r6-fable |
| Record 4 | not yet verified | | | |
| Record 5 | not yet verified | | | |
| Record 6 | Full | `E142.Readme.Record_R6` | `E142.Readme.record_R6` | RK-r4-fable |
| Record 7 | not yet verified | | | |
| Record 8 | not yet verified | | | |
| Record 9 | not yet verified | | | |
| Record 10 | Full | `E142.Readme.Record_R10` | `E142.Readme.record_R10` | RE-r3-fable |

### [coupled-skipping](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/coupled-skipping)

6 of 87 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1.1 | not yet verified | | | |
| Lemma 2.1 | Full | `E142.CoupledSkipping.Lemma_2_1` | `E142.CoupledSkipping.lemma_2_1` | RK-r4-fable |
| Lemma 2.2 | Full | `E142.CoupledSkipping.Lemma_2_2` | `E142.CoupledSkipping.lemma_2_2` | RK-r4-fable |
| Lemma 2.3 | Full | `E142.CoupledSkipping.Lemma_2_3` | `E142.CoupledSkipping.lemma_2_3` | RP-r5-fable |
| Lemma 2.4 | Full | `E142.CoupledSkipping.Lemma_2_4` | `E142.CoupledSkipping.lemma_2_4` | RP-r5-fable |
| Lemma 2.5 | Full | `E142.CoupledSkipping.Lemma_2_5` | `E142.CoupledSkipping.lemma_2_5` | RP-r5-fable |
| Theorem 2.6 | Full | `E142.CoupledSkipping.Theorem_2_6` | `E142.CoupledSkipping.theorem_2_6` | RP-r5-fable |
| Proposition 2.8 | not yet verified | | | |
| Theorem 2.11 | not yet verified | | | |
| Theorem 2.12 | not yet verified | | | |
| Theorem 2.16 | not yet verified | | | |
| Theorem 3.3 | not yet verified | | | |
| Theorem 3.8 | not yet verified | | | |
| Proposition 3.15 | not yet verified | | | |
| Theorem 3.18 | not yet verified | | | |
| Proposition 4.2 | not yet verified | | | |
| Proposition 4.3 | not yet verified | | | |
| Proposition 4.5 | not yet verified | | | |
| Proposition 4.6 | not yet verified | | | |
| Proposition 4.7 | not yet verified | | | |
| Proposition 4.8 | not yet verified | | | |
| Proposition 4.9 | not yet verified | | | |
| Proposition 4.10 | not yet verified | | | |
| Proposition 4.11 | not yet verified | | | |
| Theorem 4.13 | not yet verified | | | |
| Proposition 4.15 | not yet verified | | | |
| Theorem 4.16 | not yet verified | | | |
| Proposition 5.3 | not yet verified | | | |
| Theorem 5.5 | not yet verified | | | |
| Proposition 5.6 | not yet verified | | | |
| Proposition 5.10 | not yet verified | | | |
| Theorem 5.11 | not yet verified | | | |
| Theorem 5.16 | not yet verified | | | |
| Theorem 5.18 | not yet verified | | | |
| Theorem 6.1 | not yet verified | | | |
| Theorem 6.2 | not yet verified | | | |
| Proposition 6.5 | not yet verified | | | |
| Proposition 6.10 | not yet verified | | | |
| Proposition 6.14 | not yet verified | | | |

### [five-terms](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/five-terms)

Every statement of this paper (4, lemmas included) is Full.

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `E142.FiveTerms.Theorem_1` | `E142.FiveTerms.theorem_1` | RE-r3-fable |
| Lemma 2 | Full | `E142.FiveTerms.Lemma_2` | `E142.FiveTerms.lemma_2` | RE-r3-fable |
| Lemma 3 | Full | `E142.FiveTerms.Lemma_3` | `E142.FiveTerms.lemma_3` | RE-r3-fable |
| Lemma 4 | Full | `E142.FiveTerms.Lemma_4` | `E142.FiveTerms.lemma_4` | RE-r3-fable |

### [periodic-lifts](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/periodic-lifts)

8 of 11 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 2 | Full | `E142.PeriodicLifts.Lemma_2` | `E142.PeriodicLifts.lemma_2` | RQ-r5-fable |
| Proposition 3 | Full | `E142.PeriodicLifts.Proposition_3` | `E142.PeriodicLifts.proposition_3` | RQ-r5-fable |
| Lemma 4 | Full | `E142.PeriodicLifts.Lemma_4` | `E142.PeriodicLifts.lemma_4` | RQ-r5-fable |
| Lemma 5 | Full | `E142.PeriodicLifts.Lemma_5` | `E142.PeriodicLifts.lemma_5` | RQ-r5-fable |
| Theorem 6 | Full | `E142.PeriodicLifts.Theorem_6` | `E142.PeriodicLifts.theorem_6` | RQ-r5-fable |
| Proposition 7 | not yet verified | | | |
| Lemma 9 | Full | `E142.PeriodicLifts.Lemma_9` | `E142.PeriodicLifts.lemma_9` | RQ-r5-fable |
| Proposition 10 | Full | `E142.PeriodicLifts.Proposition_10` | `E142.PeriodicLifts.proposition_10` | RQ-r5-fable |
| Proposition 11 | Full | `E142.PeriodicLifts.Proposition_11` | `E142.PeriodicLifts.proposition_11` | RQ-r5-fable |

### [rank-saving](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/rank-saving)

2 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem  | not yet verified | | | |
| Theorem A | Full | `E142.RankSaving.Theorem_A` | `E142.RankSaving.theorem_A` | RU-r6-fable |
| Lemma  | Full | `E142.RankSaving.Lemma_A2` | `E142.RankSaving.lemma_A2` | RU-r6-fable |

### [repeated-smoothing](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/repeated-smoothing)

Every statement of this paper (6, lemmas included) is Full.

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `E142.RepeatedSmoothing.Theorem_1` | `E142.RepeatedSmoothing.theorem_1` | RD-r2-fable |
| Lemma 2 | Full | `E142.RepeatedSmoothing.Lemma_2` | `E142.RepeatedSmoothing.lemma_2` | RD-r2-fable |
| Lemma 3 | Full | `E142.RepeatedSmoothing.Lemma_3` | `E142.RepeatedSmoothing.lemma_3` | RK-r4-fable |
| Lemma 4 | Full | `E142.RepeatedSmoothing.Lemma_4` | `E142.RepeatedSmoothing.lemma_4` | RD-r2-fable |
| Lemma 5 | Full | `E142.RepeatedSmoothing.Lemma_5` | `E142.RepeatedSmoothing.lemma_5` | RD-r2-fable |
| Proposition 6 | Full | `E142.RepeatedSmoothing.Proposition_6` | `E142.RepeatedSmoothing.proposition_6` | RD-r2-fable |

### [replica-permutation](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/replica-permutation)

10 of 88 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1.1 | not yet verified | | | |
| Theorem 1.2 | not yet verified | | | |
| Lemma 2.1 | Full | `E142.ReplicaPermutation.Lemma_2_1` | `E142.ReplicaPermutation.lemma_2_1` | RK-r4-fable |
| Lemma 2.2 | Full | `E142.ReplicaPermutation.Lemma_2_2` | `E142.ReplicaPermutation.lemma_2_2` | RK-r4-fable |
| Lemma 2.3 | Full | `E142.ReplicaPermutation.Lemma_2_3` | `E142.ReplicaPermutation.lemma_2_3` | RP-r5-fable |
| Lemma 2.4 | Full | `E142.ReplicaPermutation.Lemma_2_4` | `E142.ReplicaPermutation.lemma_2_4` | RP-r5-fable |
| Lemma 2.5 | Full | `E142.ReplicaPermutation.Lemma_2_5` | `E142.ReplicaPermutation.lemma_2_5` | RP-r5-fable |
| Theorem 2.6 | Full | `E142.ReplicaPermutation.Theorem_2_6` | `E142.ReplicaPermutation.theorem_2_6` | RP-r5-fable |
| Proposition 2.8 | not yet verified | | | |
| Theorem 2.11 | not yet verified | | | |
| Theorem 2.12 | not yet verified | | | |
| Theorem 2.16 | not yet verified | | | |
| Lemma 2.19 | Full | `E142.ReplicaPermutation.Lemma_2_19` | `E142.ReplicaPermutation.lemma_2_19` | RU-r6-fable |
| Lemma 2.20 | Full | `E142.ReplicaPermutation.Lemma_2_20` | `E142.ReplicaPermutation.lemma_2_20` | RU-r6-fable |
| Lemma 2.22 | Full | `E142.ReplicaPermutation.Lemma_2_22` | `E142.ReplicaPermutation.lemma_2_22` | RU-r6-fable |
| Theorem 3.3 | not yet verified | | | |
| Theorem 3.8 | not yet verified | | | |
| Proposition 3.15 | not yet verified | | | |
| Lemma 3.16 | verified, not yet published | | | |
| Theorem 3.18 | not yet verified | | | |
| Proposition 4.2 | not yet verified | | | |
| Proposition 4.3 | not yet verified | | | |
| Proposition 4.5 | not yet verified | | | |
| Proposition 4.6 | not yet verified | | | |
| Proposition 4.7 | not yet verified | | | |
| Proposition 4.8 | not yet verified | | | |
| Proposition 4.9 | not yet verified | | | |
| Proposition 4.10 | not yet verified | | | |
| Proposition 4.11 | not yet verified | | | |
| Theorem 4.13 | not yet verified | | | |
| Proposition 4.15 | not yet verified | | | |
| Theorem 4.16 | not yet verified | | | |
| Lemma 5.1 | verified, not yet published | | | |
| Proposition 5.3 | not yet verified | | | |
| Theorem 5.5 | not yet verified | | | |
| Proposition 5.6 | not yet verified | | | |
| Proposition 5.10 | not yet verified | | | |
| Theorem 5.11 | not yet verified | | | |
| Theorem 5.16 | not yet verified | | | |
| Theorem 5.18 | not yet verified | | | |
| Theorem 6.1 | not yet verified | | | |
| Theorem 6.2 | not yet verified | | | |
| Proposition 6.5 | not yet verified | | | |
| Lemma 6.8 | Full | `E142.ReplicaPermutation.Lemma_6_8` | `E142.ReplicaPermutation.lemma_6_8` | RP-r5-fable |
| Proposition 6.10 | not yet verified | | | |
| Proposition 6.15 | not yet verified | | | |

### [signed-tower](https://github.com/ZachL111/erdos-142/tree/1d7940109b04259f76b624295722de8be02a2913/signed-tower)

3 of 5 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 2 | Full | `E142.SignedTower.Lemma_2` | `E142.SignedTower.lemma_2` | RU-r6-fable |
| Corollary 3 | Full | `E142.SignedTower.Corollary_3` | `E142.SignedTower.corollary_3` | RU-r6-fable |
| Lemma 5 | Full | `E142.SignedTower.Lemma_5` | `E142.SignedTower.lemma_5` | RU-r6-fable |

## Standalone papers

### [nonuniform-croot-sisask](https://github.com/ZachL111/nonuniform-croot-sisask)

7 of 10 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `Standalone.NonuniformCrootSisask.Theorem_1` | `Standalone.NonuniformCrootSisask.theorem_1` | RV-r6-fable |
| Theorem 2 | Full | `Standalone.NonuniformCrootSisask.Theorem_2` | `Standalone.NonuniformCrootSisask.theorem_2` | RV-r6-fable |
| Lemma 4.1 | Full | `Standalone.NonuniformCrootSisask.Lemma_4_1` | `Standalone.NonuniformCrootSisask.lemma_4_1` | RV-r6-fable |
| Lemma 4.2 | Full | `Standalone.NonuniformCrootSisask.Lemma_4_2` | `Standalone.NonuniformCrootSisask.lemma_4_2` | RV-r6-fable |
| Lemma 4.3 | Full | `Standalone.NonuniformCrootSisask.Lemma_4_3` | `Standalone.NonuniformCrootSisask.lemma_4_3` | RV-r6-fable |
| Theorem 3 | not yet verified | | | |
| Lemma 5.1 | Full | `Standalone.NonuniformCrootSisask.Lemma_5_1` | `Standalone.NonuniformCrootSisask.lemma_5_1` | RV-r6-fable |
| Theorem 4 | not yet verified | | | |
| Theorem 5 | Full | `Standalone.NonuniformCrootSisask.Theorem_5` | `Standalone.NonuniformCrootSisask.theorem_5` | RC-r2-fable |

## Open conjectures (public preprints)

### [catalan-triangle-parity](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/catalan-triangle-parity)

7 of 11 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Conditional on `Debts.GuoWangQCatalan.guoWang_theorem_1_3` | `OCP.CatalanTriangleParity.Paper.Theorem_1` | `OCP.CatalanTriangleParity.Thm1.theorem_1` | RG-r3-fable |
| Corollary 2 | Conditional on `Debts.GuoWangQCatalan.guoWang_theorem_1_3` | `OCP.CatalanTriangleParity.Paper.Corollary_2` | `OCP.CatalanTriangleParity.Thm1.corollary_2` | RG-r3-fable |
| Theorem 3 | Full | `OCP.CatalanTriangleParity.Paper.Theorem_3` | `OCP.CatalanTriangleParity.theorem_3` | RG-r3-fable |
| Theorem 7 | Full | `OCP.CatalanTriangleParity.Paper.Theorem_7` | `OCP.CatalanTriangleParity.theorem_7` | RG-r3-fable |
| Proposition 9 | Conditional on `Debts.GuoWangQCatalan.guoWang_theorem_1_3` | `OCP.CatalanTriangleParity.Paper.Proposition_9` | `OCP.CatalanTriangleParity.Prop9.proposition_9` | RG-r3-fable |
| Theorem 10 | Conditional on `Debts.GuoWangQCatalan.guoWang_theorem_1_3` | `OCP.CatalanTriangleParity.Paper.Theorem_10` | `OCP.CatalanTriangleParity.Thm10.theorem_10` | RG-r3-fable |
| Proposition 12 | Conditional on `Debts.GuoWangQCatalan.guoWang_theorem_1_3` | `OCP.CatalanTriangleParity.Paper.Proposition_12` | `OCP.CatalanTriangleParity.Prop12.proposition_12` | RM-r4-fable |

### [chen-wang-boolean](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/chen-wang-boolean)

2 of 4 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Proposition 3 | Full | `OCP.ChenWangBoolean.Paper.Proposition_3` | `OCP.ChenWangBoolean.Prop3.proposition_3` | RG-r3-fable |
| Proposition 4 | Full | `OCP.ChenWangBoolean.Paper.Proposition_4` | `OCP.ChenWangBoolean.proposition_4` | RG-r3-fable |

### [chung-gcd-band](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/chung-gcd-band)

4 of 6 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 2 | Full | `OCP.ChungGcdBand.Theorem_2` | `OCP.ChungGcdBand.theorem_2` | RE-r3-fable |
| Theorem 3 | Full | `OCP.ChungGcdBand.Theorem_3` | `OCP.ChungGcdBand.theorem_3` | RE-r3-fable |
| Theorem 4 | Full | `OCP.ChungGcdBand.Theorem_4` | `OCP.ChungGcdBand.theorem_4` | RE-r3-fable |
| Corollary 5 | Conditional on `Debts.PNTPrimeBetween.prime_between` | `OCP.ChungGcdBand.Corollary_5` | `OCP.ChungGcdBand.corollary_5` | RE-r3-fable |
| Proposition 6 | not yet verified | | | |

### [davenport-codes](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/davenport-codes)

4 of 5 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.DavenportCodes.Theorem_1` | `OCP.DavenportCodes.theorem_1` | RD-r2-fable |
| Theorem 2 | not yet verified | | | |
| Lemma 3 | Full | `OCP.DavenportCodes.Lemma_3` | `OCP.DavenportCodes.lemma_3` | RD-r2-fable |
| Lemma 4 | Full | `OCP.DavenportCodes.Lemma_4` | `OCP.DavenportCodes.L4.lemma_4` | RW-r6-fable |
| Corollary 5 | Full | `OCP.DavenportCodes.Corollary_5` | `OCP.DavenportCodes.corollary_5` | RD-r2-fable |

### [derivative-collisions](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/derivative-collisions)

Every statement of this paper (4, lemmas included) is Full.

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.DerivativeCollisions.Theorem_1` | `OCP.DerivativeCollisions.theorem_1` | RA-r1-fable |
| Lemma 2 | Full | `OCP.DerivativeCollisions.Lemma_2` | `OCP.DerivativeCollisions.lemma_2` | RA-r1-fable |
| Lemma 3 | Full | `OCP.DerivativeCollisions.Lemma_3` | `OCP.DerivativeCollisions.lemma_3` | RA-r1-fable |
| Theorem 4 | Full | `OCP.DerivativeCollisions.Theorem_4` | `OCP.DerivativeCollisions.theorem_4` | RA-r1-fable |

### [derivative-tree](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/derivative-tree)

1 of 6 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Theorem 2 | not yet verified | | | |
| Lemma 3 | Full | `OCP.DerivativeTree.Lemma_3` | `OCP.DerivativeTree.lemma_3` | RC-r2-fable |
| Corollary 4 | not yet verified | | | |
| Corollary 5 | not yet verified | | | |
| Corollary 6 | not yet verified | | | |

### [erdos-moser-denominator](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos-moser-denominator)

0 of 5 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | verified, not yet published | | | |
| Theorem 2 | verified, not yet published | | | |
| Theorem 3 | not yet verified | | | |
| Corollary 4 | not yet verified | | | |

### [erdos-moser-reciprocals](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos-moser-reciprocals)

1 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full, hypotheses open | `OCP.ErdosMoserReciprocals.Theorem_1` | `OCP.ErdosMoserReciprocals.theorem_1` | RB-r1-fable |
| Theorem 2 | not yet verified | | | |

### [erdos-straus-forms](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos-straus-forms)

1 of 5 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 3 | Full | `OCP.ErdosStrausForms.Lemma_3` | `OCP.ErdosStrausForms.lemma_3` | RV-r6-fable |
| Theorem 4 | not yet verified | | | |

### [erdos-straus-packets](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos-straus-packets)

1 of 4 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 4 | Full | `OCP.ErdosStrausPackets.Lemma_4` | `OCP.ErdosStrausPackets.lemma_4` | RV-r6-fable |

### [erdos-straus-profile](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos-straus-profile)

1 of 4 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 4 | Full | `OCP.ErdosStrausProfile.Lemma_4` | `OCP.ErdosStrausProfile.lemma_4` | RV-r6-fable |

### [erdos470-i/arithmetic](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos470-i/arithmetic)

2 of 4 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 2 | Full | `OCP.Erdos470IArithmetic.Lemma_2` | `OCP.Erdos470IArithmetic.lemma_2` | RW-r6-fable |
| Lemma 3 | Full | `OCP.Erdos470IArithmetic.Lemma_3` | `OCP.Erdos470IArithmetic.lemma_3` | RW-r6-fable |
| Proposition 4 | not yet verified | | | |

### [erdos470-i/carries](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos470-i/carries)

2 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.Erdos470ICarries.Theorem_1` | `OCP.Erdos470ICarries.theorem_1` | RF-r3-fable |
| Theorem 3 | Full, hypotheses open | `OCP.Erdos470ICarries.Theorem_3` | `OCP.Erdos470ICarries.theorem_3` | RF-r3-fable |

### [erdos470-i/squares](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos470-i/squares)

1 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Corollary 2 | not yet verified | | | |
| Proposition 3 | Full, hypotheses open | `OCP.Erdos470ISquares.Proposition_3` | `OCP.Erdos470ISquares.proposition_3` | RG-r3-fable |

### [erdos470-i/structure](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/erdos470-i/structure)

2 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 2 | Full | `OCP.Erdos470IStructure.Lemma_2` | `OCP.Erdos470IStructure.lemma_2` | RW-r6-fable |
| Lemma 3 | Full | `OCP.Erdos470IStructure.Lemma_3` | `OCP.Erdos470IStructure.lemma_3` | RW-r6-fable |

### [frankl-extension](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/frankl-extension)

2 of 7 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Theorem 2 | Full, hypotheses open | `OCP.FranklExtension.Paper.Theorem_2` | `OCP.FranklExtension.theorem_2` | RG-r3-fable |
| Corollary 3 | Full | `OCP.FranklExtension.Paper.Corollary_3` | `OCP.FranklExtension.Cor3.corollary_3` | RG-r3-fable |
| Theorem 5 | not yet verified | | | |
| Theorem 6 | not yet verified | | | |
| Corollary 7 | not yet verified | | | |

### [gjz-gcd-equalities](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/gjz-gcd-equalities)

5 of 15 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.GjzGcdEqualities.Theorem_1` | `OCP.GjzGcdEqualities.theorem_1` | RG-r3-fable |
| Theorem 2 | not yet verified | | | |
| Theorem 3 | Full | `OCP.GjzGcdEqualities.Theorem_3` | `OCP.GjzGcdEqualities.Third.theorem_3` | RG-r3-fable |
| Theorem 4 | not yet verified | | | |
| Proposition 7 | Full | `OCP.GjzGcdEqualities.Proposition_7` | `OCP.GjzGcdEqualities.Chain.proposition_7` | RG-r3-fable |
| Proposition 9 | Full | `OCP.GjzGcdEqualities.Proposition_9` | `OCP.GjzGcdEqualities.Digits.proposition_9` | RG-r3-fable |
| Theorem 10 | Full | `OCP.GjzGcdEqualities.Theorem_10` | `OCP.GjzGcdEqualities.Digits.theorem_10` | RG-r3-fable |
| Theorem 16 | not yet verified | | | |

### [graph-hunt-2/euler-diameter](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/euler-diameter)

1 of 5 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.GraphHunt2EulerDiameter.Paper.Theorem_1` | `OCP.GraphHunt2EulerDiameter.theorem_1` | RF-r3-fable |
| Theorem 2 | not yet verified | | | |
| Corollary 5 | not yet verified | | | |

### [graph-hunt-2/euler-leaves](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/euler-leaves)

1 of 7 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 3 | Full | `OCP.GraphHunt2EulerLeaves.Lemma_3` | `OCP.GraphHunt2EulerLeaves.lemma_3` | RW-r6-fable |
| Proposition 5 | not yet verified | | | |
| Corollary 6 | not yet verified | | | |
| Theorem 7 | not yet verified | | | |

### [graph-hunt-2/maximal](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/maximal)

1 of 4 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 2 | Full | `OCP.GraphHunt2Maximal.Lemma_2` | `OCP.GraphHunt2Maximal.lemma_2` | RW-r6-fable |

### [graph-hunt-2/mostar](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/mostar)

2 of 7 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.GraphHunt2Mostar.Paper.Theorem_1` | `OCP.GraphHunt2Mostar.theorem_1` | RF-r3-fable |
| Theorem 2 | not yet verified | | | |
| Proposition 4 | not yet verified | | | |
| Theorem 5 | Full | `OCP.GraphHunt2Mostar.Paper.Theorem_5` | `OCP.GraphHunt2Mostar.theorem_5` | RF-r3-fable |

### [graph-hunt-2/one-tick](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/one-tick)

1 of 2 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.GraphHunt2OneTick.Theorem_1` | `OCP.GraphHunt2OneTick.theorem_1` | RM-r4-fable |

### [graph-hunt-2/threshold-distance](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/threshold-distance)

1 of 5 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Theorem 2 | Full | `OCP.GraphHunt2ThresholdDistance.Theorem_2` | `OCP.GraphHunt2ThresholdDistance.theorem_2` | RF-r3-fable |
| Corollary 4 | not yet verified | | | |
| Theorem 5 | not yet verified | | | |

### [graph-hunt-2/triplet-sombor](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/triplet-sombor)

1 of 4 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Theorem 2 | Full | `OCP.GraphHunt2TripletSombor.Paper.Theorem_2` | `OCP.GraphHunt2TripletSombor.theorem_2` | RF-r3-fable |
| Theorem 3 | not yet verified | | | |

### [graph-hunt-2/weighted-voter](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-hunt-2/weighted-voter)

1 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Proposition 3 | Full | `OCP.GraphHunt2WeightedVoter.Proposition_3` | `OCP.GraphHunt2WeightedVoter.proposition_3` | RF-r3-fable |

### [graph-search](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/graph-search)

2 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.GraphSearch.Paper.Theorem_1` | `OCP.GraphSearch.theorem_1` | RE-r3-fable |
| Corollary 2 | Full | `OCP.GraphSearch.Paper.Corollary_2` | `OCP.GraphSearch.corollary_2` | RE-r3-fable |

### [guo-zeng-parity](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/guo-zeng-parity)

5 of 8 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.GuoZengParity.Paper.Theorem_1` | `OCP.GuoZengParity.theorem_1` | RE-r3-fable |
| Corollary 2 | Full | `OCP.GuoZengParity.Paper.Corollary_2` | `OCP.GuoZengParity.corollary_2` | RE-r3-fable |
| Theorem 4 | Full | `OCP.GuoZengParity.Paper.Theorem_4` | `OCP.GuoZengParity.theorem_4` | RE-r3-fable |
| Lemma 5 | Full | `OCP.GuoZengParity.Paper.Lemma_5` | `OCP.GuoZengParity.lemma_5` | RE-r3-fable |
| Lemma 6 | Full | `OCP.GuoZengParity.Paper.Lemma_6` | `OCP.GuoZengParity.lemma_6` | RE-r3-fable |

### [hypergeometric-coupling](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/hypergeometric-coupling)

Every statement of this paper (3, lemmas included) is Full or Full with open hypotheses.

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full, hypotheses open | `OCP.HypergeometricCoupling.Theorem_1` | `OCP.HypergeometricCoupling.theorem_1` | RQ-r5-fable |
| Lemma 2 | Full | `OCP.HypergeometricCoupling.Lemma_2` | `OCP.HypergeometricCoupling.lemma_2` | RM-r4-fable |
| Lemma 3 | Full | `OCP.HypergeometricCoupling.Lemma_3` | `OCP.HypergeometricCoupling.lemma_3` | RM-r4-fable |

### [kellner-gcd](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/kellner-gcd)

1 of 5 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Proposition 4 | not yet verified | | | |
| Theorem 5 | Full | `OCP.KellnerGcd.Theorem_5` | `OCP.KellnerGcd.theorem_5` | RA-r1-fable |

### [odd-perfect-groups](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/odd-perfect-groups)

2 of 3 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | not yet verified | | | |
| Lemma 2 | Full | `OCP.OddPerfectGroups.Lemma_2` | `OCP.OddPerfectGroups.lemma_2` | RV-r6-fable |
| Lemma 3 | Full | `OCP.OddPerfectGroups.Lemma_3` | `OCP.OddPerfectGroups.lemma_3` | RV-r6-fable |

### [renaud-compact](https://github.com/ZachL111/open-conjectures-public/tree/ba5d7c60ae70fcacc4820546114fc7eae144cffb/problems/renaud-compact)

1 of 4 statements verified (lemmas included).

| Result | Status | Lean statement | Lean proof | Statement review |
|---|---|---|---|---|
| Theorem 1 | Full | `OCP.RenaudCompact.Paper.Theorem_1` | `OCP.RenaudCompact.theorem_1` | RG-r3-fable |
| Theorem 3 | not yet verified | | | |
| Theorem 4 | not yet verified | | | |

## Counts

Theorems, propositions, corollaries and records (lemmas are listed above but not counted here).

| Collection | Full | Full, hypotheses open | Conditional | verified, not yet published | not yet verified |
|---|---:|---:|---:|---:|---:|
| Erdős 469 | 1 | 0 | 0 | 0 | 0 |
| Erdős 142 collection | 15 | 0 | 0 | 0 | 226 |
| Standalone papers | 3 | 0 | 0 | 0 | 16 |
| Open conjectures (public preprints) | 32 | 5 | 6 | 2 | 438 |
