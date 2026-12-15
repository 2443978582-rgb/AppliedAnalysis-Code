import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import AppliedAnalysis.LaplaceMethod.LaplaceAsymptotics.Definition

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Topology

/-- For a fixed truncation upper bound `R`, the truncated Laplace transform is continuous in the parameter `s`. -/
theorem laplaceTrunc_continuousOn {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    ContinuousOn (fun s : ℝ => laplaceTrunc f s R) Set.univ := by
  have hcont : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-(s * t)) * f t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t : ℝ => Real.exp (-(s * t)) * f t) (μ := volume) (by fun_prop) 0 R
  simpa only [laplaceTrunc] using hcont.continuousOn

end AppliedAnalysis.Laplace
