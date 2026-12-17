/-
# MathWorld

Lean 4 formalization library for the MathWorld project.

Humans write the specifications in the `MathWorldRoadmap` repository; AI implements them here
inside the boundary described by `AGENTS.md`.

This file is the library root. As roadmap modules are implemented, add the corresponding
`import` statements here. Only `import` lines may be added to this file.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathWorld.LaplaceMethod.LaplaceAsymptotics.Definition
import MathWorld.LaplaceMethod.LaplaceAsymptotics.Linearity
import MathWorld.LaplaceMethod.LaplaceAsymptotics.Bound
import MathWorld.LaplaceMethod.LaplaceAsymptotics.Convergence
import MathWorld.LaplaceMethod.LaplaceAsymptotics.Continuity
import MathWorld.LaplaceMethod.ElementaryIntegrals.Exponential
import MathWorld.LaplaceMethod.ElementaryIntegrals.Power
import MathWorld.LaplaceMethod.ElementaryIntegrals.ExponentialIntegral
import MathWorld.DifferentialEquations.ODESolving.Uniqueness
import MathWorld.AsymptoticExpansions.WatsonLemma.FirstOrder
import MathWorld.AsymptoticExpansions.WatsonLemma.SecondOrder
import MathWorld.LaplaceMethod.LaplaceAsymptotics.Interior
import MathWorld.LaplaceMethod.LaplaceAsymptotics.Boundary
import MathWorld.LaplaceMethod.LaplaceAsymptotics.HalfLine
import MathWorld.AsymptoticExpansions.TaylorRemainder.BoundaryFirstOrder
import MathWorld.AsymptoticExpansions.TaylorRemainder.BoundarySecondOrder
import MathWorld.AsymptoticExpansions.TaylorRemainder.TaylorTheorem
import MathWorld.AsymptoticExpansions.StirlingFormula.Stirling
import MathWorld.AsymptoticExpansions.StirlingFormula.LogFactorial
import MathWorld.SpecialFunctions.Legendre.Rodrigues
import MathWorld.SpecialFunctions.Bessel.BesselJ
import MathWorld.SpecialFunctions.Hypergeometric.RealSeries
import MathWorld.DifferentialEquations.SingularPerturbation.Solution
import MathWorld.DifferentialEquations.SingularPerturbation.Outer
import MathWorld.DifferentialEquations.SingularPerturbation.Inner
import MathWorld.DifferentialEquations.BoundaryLayer.LayerBound
import MathWorld.DifferentialEquations.BoundaryLayer.BlowUp
import MathWorld.DifferentialEquations.BoundaryLayer.Composite
import MathWorld.LaplaceMethod.LargeDeviations.LaplaceFunctional
import MathWorld.LaplaceMethod.LargeDeviations.Chernoff
import MathWorld.LaplaceMethod.LargeDeviations.RateFunction
import MathWorld.AsymptoticExpansions.GammaAsymptotics.LogGamma
import MathWorld.AsymptoticExpansions.GammaAsymptotics.StirlingGamma
import MathWorld.AsymptoticExpansions.GammaAsymptotics.Ratio
