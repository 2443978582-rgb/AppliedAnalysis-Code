# MathWorld

Lean 4 formalization code for the MathWorld project — **the AI-written part** of a spec-driven collaboration workflow.

> GitHub repository: `MathWorld-Code`. Lean library: `AppliedAnalysis`. Namespace: `MathWorld.Laplace`.

Humans write only specifications ([MathWorldRoadmap](https://github.com/2443978582-rgb/MathWorldRoadmap)) and review rules; AI implements inside a narrow writable boundary; the Lean kernel is the final arbiter of correctness; mechanical guards and CI live in [MathWorldReview](https://github.com/2443978582-rgb/MathWorldReview).

## Repository layout

Every subfield is its own directory, nested under exactly one of the five areas; the directory name
is the subfield, and inside it files are split by theorem group. Areas 1–4 live under
`AppliedAnalysis/`, area 5 under `ProbabilityStatistics/`; both trees are writable for AI.

```
MathWorld-Code/
├── AppliedAnalysis.lean              # library root (imports only)
├── AppliedAnalysis/                  # ← areas 1–4
│   ├── LaplaceMethod/                        # area 1 — Laplace-type asymptotics
│   │   ├── ElementaryIntegrals/              # subfield: closed-form integrals
│   │   │   ├── Exponential.lean
│   │   │   ├── ExponentialIntegral.lean
│   │   │   └── Power.lean
│   │   ├── LaplaceAsymptotics/               # subfield: the Laplace method itself
│   │   │   ├── Definition.lean  Linearity.lean  Bound.lean  Convergence.lean
│   │   │   ├── Continuity.lean  Interior.lean   Boundary.lean  HalfLine.lean
│   │   └── LargeDeviations/                  # subfield: Cramér / Chernoff theory
│   │       ├── LaplaceFunctional.lean  Chernoff.lean  RateFunction.lean
│   ├── AsymptoticExpansions/                 # area 2 — general expansion machinery
│   │   ├── TaylorRemainder/                  # TaylorTheorem.lean, BoundaryFirstOrder.lean,
│   │   │                                     # BoundarySecondOrder.lean
│   │   ├── WatsonLemma/                      # FirstOrder.lean, SecondOrder.lean
│   │   ├── StirlingFormula/                  # Stirling.lean, LogFactorial.lean
│   │   └── GammaAsymptotics/                 # LogGamma.lean, Ratio.lean, StirlingGamma.lean
│   ├── DifferentialEquations/                # area 3 — singular perturbations
│   │   ├── ODESolving/                       # Uniqueness.lean
│   │   ├── SingularPerturbation/             # Outer.lean, Inner.lean, Solution.lean
│   │   └── BoundaryLayer/                    # LayerBound.lean, Composite.lean, BlowUp.lean
│   └── SpecialFunctions/                     # area 4 — special functions
│       ├── Bessel/                           # BesselJ.lean
│       ├── Legendre/                         # Rodrigues.lean
│       └── Hypergeometric/                   # RealSeries.lean
├── ProbabilityStatistics/            # ← area 5 — probability & statistics
│   ├── ProbabilitySpace/                     # RandomVariable.lean, DistributionFunction.lean,
│   │                                         # Moment.lean
│   ├── LimitTheorems/                        # StrongLaw.lean, CentralLimit.lean,
│   │                                         # DeMoivreLaplace.lean
│   └── StatisticalInference/                 # Estimation.lean, HypothesisTest.lean,
│                                             # MaximumLikelihood.lean, Bayesian.lean
├── lakefile.toml                     # build config (Mathlib pinned)
├── lean-toolchain                    # Lean version, must match Mathlib
├── AGENTS.md                         # AI behaviour contract
└── .github/                          # CI (build + review workflow from MathWorldReview)
```

Each file discharges one roadmap item; the item ↔ file mapping is recorded per area in
`MathWorldRoadmap/<Area>/README.md`.

The namespace is flat (`MathWorld.Laplace`) regardless of the directory: the directory tree
organises reading, the namespace keeps names short. All modules belong to the single `lean_lib`
`AppliedAnalysis` — its `globs` cover `AppliedAnalysis.+` and `ProbabilityStatistics.+`, so the
directories add no build cost.

## Relationship to the other repositories

| Repository | Content | Owner |
|------------|---------|-------|
| `MathWorld-Code` (this one) | Lean 4 proof code | AI writes, human reviews |
| `MathWorldRoadmap` | Markdown roadmap and target signatures | human |
| `MathWorldReview` | guard scripts, CI configuration, review rubrics | infrastructure |

Dependency direction is one-way: `MathWorld-Code` reads the roadmap from `MathWorldRoadmap` (as a copy of the spec text, item by item) and runs checks from `MathWorldReview`. Neither of those repositories may depend on `MathWorld-Code`.

## Quick start

```bash
# 1. Lean toolchain (lean-toolchain: v4.33.1; Mathlib pinned to v4.33.1)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y

# 2. Dependencies and cache (several GB on first run, mandatory)
lake exe cache get

# 3. Build
lake build --iofail

# 4. Mechanical guards (from the MathWorldReview repository, cloned next to this one)
bash ../MathWorldReview/scripts/source-guard.sh AppliedAnalysis ProbabilityStatistics
bash ../MathWorldReview/scripts/pr-size-guard.sh
```

> `lake exe cache get` is the one step that cannot be skipped — without the Mathlib oleans nothing builds.
>
> If the build reports `failed to read file '.../*.olean'`, the machine is short on memory: importing Mathlib needs several GB resident. It is unrelated to the repository configuration.

## Workflow

1. **Human**: pin a deliverable in `MathWorldRoadmap/<Area>/README.md` and its authoritative signature in `Suggested.lean`.
2. **AI**: implement one roadmap item at a time under `AppliedAnalysis/` or `ProbabilityStatistics/`, following `AGENTS.md`.
3. **Review**: adversarial review per the rubrics in `MathWorldRoadmap/rubrics/`, plus the automated guards.

## Status

| Item | Status |
|------|--------|
| Repository skeleton | buildable (Mathlib v4.33.1) |
| Implemented modules | 44 files: 34 under `AppliedAnalysis/`, 10 under `ProbabilityStatistics/` |
| Areas with code | all 5 (`LaplaceMethod`, `AsymptoticExpansions`, `DifferentialEquations`, `SpecialFunctions`, `ProbabilityStatistics`) |
| Item-level status | tracked per area in `MathWorldRoadmap/<Area>/README.md` |
