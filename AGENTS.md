# AGENTS.md — the writable boundary for AI

This file is a **constraint**, not a suggestion. Any change that violates the clauses below is an invalid PR.

## 1. Your role

You are the **implementer**, not the designer. The mathematical content is specified by humans in `MathWorldRoadmap`; your only job is to turn it into Lean code that passes the kernel.

## 2. Writable scope (these only)

| Path | Permission |
|------|------------|
| `AppliedAnalysis/**/*.lean` | create / modify |
| `ProbabilityStatistics/**/*.lean` | create / modify |
| `AppliedAnalysis.lean` | may only add `import` lines |

## 3. Forbidden scope (read-only)

Everything else, in particular: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.github/`, `AGENTS.md`, `.lake/`, and any Mathlib file.

If you believe the specification is wrong: **stop**, write it clearly in the PR description, and do not change it yourself. Spec changes belong to `MathWorldRoadmap`.

## 4. Hard prohibitions (instant rejection)

- `sorry`, `admit`, `native_decide`
- `set_option` (including `maxHeartbeats`, `diagnostics`)
- new `axiom`, `constant`, `opaque`
- `unsafe`, `extern`, custom `macro` / `elab` that bypasses checking
- weakening a statement in order to pass (`~[atTop]` changed to `IsBigO`, extra hypotheses, shrinking the domain)

## 5. Size limits

- a single PR implements only **one** roadmap item (or an inseparable group within one file)
- added lines ≤ 2000, single file ≤ 1000
- no "incidental refactoring": do not change the style of existing proofs unless they fail to compile

## 6. Self-check before delivery

```bash
lake build --iofail
bash ../MathWorldReview/scripts/source-guard.sh AppliedAnalysis ProbabilityStatistics
bash ../MathWorldReview/scripts/pr-size-guard.sh
```

The two guards live in the `MathWorldReview` repository; clone it next to this one. They are never edited from this repository.

Completion requires all three green. When reporting, paste the commands and an output summary; do not just say "done".

## 7. Faithfulness of statements

- names, parameter order, and conclusions must match `MathWorldRoadmap/<Area>/Suggested.lean`
- adding `private` helper lemmas is allowed; they must not appear in the public API
- do not use a stronger theorem to "incidentally" complete several items
- asymptotic conclusions must be obtained by explicit two-sided bounds; do not cite unformalized textbook results
