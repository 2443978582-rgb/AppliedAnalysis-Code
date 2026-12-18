import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace MathWorld.Laplace

/-! ## SI1 Parameter estimation: bias and consistency -/

/-- The bias of the estimator `T` for the parameter `θ` under the sample law `μ`. -/
def bias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → ℝ) (θ : ℝ) : ℝ :=
  (∫ ω, T ω ∂μ) - θ

/-- An estimator is unbiased exactly when its expectation is the true parameter. -/
theorem unbiased_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {T : Ω → ℝ} {θ : ℝ}
    (_hT : Integrable T μ) : bias μ T θ = 0 ↔ ∫ ω, T ω ∂μ = θ := by
  rw [bias, sub_eq_zero]

/-- Consistency of a sequence of estimators is convergence in measure to the parameter. -/
theorem consistent_iff_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ → Ω → ℝ) (θ : ℝ) :
    TendstoInMeasure μ T atTop (fun _ => θ) ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε ≤ |T n ω - θ|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  simp only [Real.dist_eq]

end MathWorld.Laplace
