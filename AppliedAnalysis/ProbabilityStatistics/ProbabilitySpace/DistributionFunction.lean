import Mathlib.Probability.CDF

noncomputable section

namespace MathWorld.Laplace

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

/-! ## PS2 Distribution function -/

/-- The distribution function of a finite measure on `ℝ` is monotone. -/
theorem cdf_monotone (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Monotone fun x : ℝ => cdf μ x :=
  monotone_cdf μ

/-- The distribution function of a probability measure tends to `0` at `-∞`. -/
theorem tendsto_cdf_atBot (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun x : ℝ => cdf μ x) atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot μ

/-- The distribution function of a probability measure tends to `1` at `+∞`. -/
theorem tendsto_cdf_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun x : ℝ => cdf μ x) atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop μ

/-- Two probability measures on `ℝ` with the same distribution function coincide. -/
theorem measure_eq_of_cdf {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x : ℝ, cdf μ x = cdf ν x) : μ = ν :=
  Measure.eq_of_cdf μ ν (StieltjesFunction.ext h)

end MathWorld.Laplace
