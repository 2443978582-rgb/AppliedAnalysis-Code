import Mathlib.Probability.Moments.Variance

noncomputable section

namespace MathWorld.Laplace

open MeasureTheory ProbabilityTheory

/-! ## PS3 Expectation and variance -/

/-- The variance is the second centred moment of `X`. -/
theorem variance_eq_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    variance X μ = ∫ ω, (X ω - ∫ ω, X ω ∂μ) ^ 2 ∂μ :=
  ProbabilityTheory.variance_eq_integral hX.aemeasurable

/-- The variance in terms of the first two moments: `Var X = E[X²] - (E X)²`. -/
theorem variance_eq_integral_sq_sub_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    variance X μ = (∫ ω, (X ω) ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 :=
  ProbabilityTheory.variance_eq_sub hX

/-- The variance is nonnegative. -/
theorem variance_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : 0 ≤ variance X μ := by
  rw [variance_eq_integral_sub_sq μ hX]
  exact integral_nonneg fun ω => sq_nonneg _

end MathWorld.Laplace
