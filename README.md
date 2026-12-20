# Lean proofs

**Zachary J. Lewis** | Independent researcher

Lean 4 proofs of results from my mathematical preprints: the
[Erdős 142 collection](https://github.com/ZachL111/erdos-142), the
[open conjectures preprints](https://github.com/ZachL111/open-conjectures-public), the
[Erdős 469 preprint](https://github.com/ZachL111/erdos469-preprint) and three standalone papers.

As of 2026-12-19: **56 results are proved in full, 6 are proved from published theorems that are stated
as hypotheses, and 680 are not yet verified.** A further 2 results are verified but not published yet: the Lean files they rest on also contain material that the author has not released. [STATUS.md](STATUS.md) lists every verified result with its
Lean statement and proof. A result that is not listed there has not been verified here, whatever the paper says
about its own checks.

## What "proved in full" means

1. A Lean theorem states the result as the paper states it: the same objects, quantifiers, ranges and constants,
   and no extra hypothesis.
2. The proof depends on no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). It
   uses no `sorry`, no added axiom and no `native_decide`. Finite computations that a paper did with a program are
   checked here by the Lean kernel.
3. The statement's hypotheses can be met, shown by a Lean theorem. Results about objects whose existence is an
   open problem are marked "hypotheses open" in the table.
4. A reviewer that did not write the proof compared the Lean statement, and every definition under it, with the
   paper.

## What it does not mean

- No human expert has refereed the papers or checked that the Lean statements match them. The reviewers in point
  4 were AI models working from the papers; each review round contained deliberately altered statements to test
  them.
- A result proved "from published theorems" is only as good as those theorems and their transcription; the
  transcriptions were reviewed against the sources in the same way.
- This repository says nothing about results that are not in the table.

## Checking it yourself

Lean 4.33.1 and Mathlib at tag `v4.33.1` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
lake env lean ReleaseCheck.lean     # prints the axioms of every listed proof
```

Each paper has a directory `LeanProofs/<Collection>/<Paper>/`; its statements are in the files named
`Statements*.lean`, apart from the proofs. Shared
definitions are in `LeanProofs/Common/`. For progression-free sets the basic object is the one in the public
formal statement of Erdős problem 142 (`LeanProofs/Vendor/FormalConjectures/AP.lean`, from
google-deepmind/formal-conjectures); `LeanProofs/Common/APFree.lean` proves that it agrees with Mathlib's Roth
number for three terms.

## Authorship

Zachary J. Lewis is the author of the papers. The Lean development was written with Anthropic's Claude models
(Claude Fable 5.2 and Claude Opus 5.5) as AI research assistants, under an audit that decides every status from the
compiled files. Third-party material is listed in [NOTICE.md](NOTICE.md).
