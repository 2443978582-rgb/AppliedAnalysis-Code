import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Asymptotics Topology Interval

/-! ## A8 Gaussian integral asymptotics -/

/-- Gaussian integral asymptotics: `∫₀^∞ e^{-λ t²} ~ √(π/λ) / 2`.
Obtained directly from Mathlib's exact half-line Gaussian integral formula `integral_gaussian_Ioi`. -/
theorem integral_exp_neg_mul_sq :
    (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t ^ 2)))
      ~[atTop] (fun lam : ℝ => Real.sqrt (Real.pi / lam) / 2) := by
  have h : (fun lam : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t ^ 2)))
      = fun lam : ℝ => Real.sqrt (Real.pi / lam) / 2 := by
    funext lam
    simpa using integral_gaussian_Ioi lam
  rw [h]

end AppliedAnalysis.Laplace
