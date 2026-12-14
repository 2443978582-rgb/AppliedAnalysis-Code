# AppliedAnalysis

Lean 4 formalization code for the AppliedAnalysis project — **the AI-written part** of a spec-driven collaboration workflow.

> GitHub repository: `AppliedAnalysis-Code`. Lean package and namespace: `AppliedAnalysis`.

Humans write only specifications ([AppliedAnalysisRoadmap](https://github.com/2443978582-rgb/AppliedAnalysisRoadmap)) and review rules; AI implements inside a narrow writable boundary; the Lean kernel is the final arbiter of correctness; mechanical guards and CI live in [AppliedAnalysisReview](https://github.com/2443978582-rgb/AppliedAnalysisReview).

## Repository layout

```
AppliedAnalysis/
├── AppliedAnalysis.lean            # library root (imports only)
├── AppliedAnalysis/                # ← the only area AI may write
├── lakefile.toml           # build config (Mathlib pinned)
├── lean-toolchain          # Lean version, must match Mathlib
├── AGENTS.md               # AI behaviour contract
└── .github/                # CI (build + review workflow from AppliedAnalysisReview)
```

## Relationship to the other repositories

| Repository | Content | Owner |
|------------|---------|-------|
| `AppliedAnalysis-Code` (this one) | Lean 4 proof code | AI writes, human reviews |
| `AppliedAnalysisRoadmap` | Markdown roadmap and target signatures | human |
| `AppliedAnalysisReview` | guard scripts, CI configuration, review rubrics | infrastructure |

Dependency direction is one-way: `AppliedAnalysis-Code` reads the roadmap from `AppliedAnalysisRoadmap` (as a copy of the spec text, item by item) and runs checks from `AppliedAnalysisReview`. Neither of those repositories may depend on `AppliedAnalysis-Code`.

## Quick start

```bash
# 1. Lean toolchain (lean-toolchain: v4.33.1; Mathlib pinned to v4.33.1)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y

# 2. Dependencies and cache (several GB on first run, mandatory)
lake exe cache get

# 3. Build
lake build --iofail

# 4. Mechanical guards (from the AppliedAnalysisReview repository, cloned next to this one)
bash ../AppliedAnalysisReview/scripts/source-guard.sh AppliedAnalysis
```

> `lake exe cache get` is the one step that cannot be skipped — without the Mathlib oleans nothing builds.
>
> If the build reports `failed to read file '.../*.olean'`, the machine is short on memory: importing Mathlib needs several GB resident. It is unrelated to the repository configuration.

## Workflow

1. **Human**: pin a deliverable in `AppliedAnalysisRoadmap/<Area>/README.md` and its authoritative signature in `Suggested.lean`.
2. **AI**: implement one roadmap item at a time under `AppliedAnalysis/`, following `AGENTS.md`.
3. **Review**: adversarial review per the rubrics in `AppliedAnalysisRoadmap/rubrics/`, plus the automated guards.

## Status

| Item | Status |
|------|--------|
| Repository skeleton | buildable (Mathlib v4.33.1) |
| Implemented modules | none yet — waiting for the first roadmap item |
