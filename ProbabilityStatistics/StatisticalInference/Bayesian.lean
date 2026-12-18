import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathWorld.Laplace

/-! ## SI4 Bayesian statistics: the posterior -/

/-- The posterior obtained by tilting the prior `π` with the likelihood `f (·) x` and normalising. -/
def posterior {Θ 𝓧 : Type*} [MeasurableSpace Θ] (π : Measure Θ) (f : Θ → 𝓧 → ℝ≥0∞)
    (x : 𝓧) : Measure Θ :=
  π.withDensity fun θ => f θ x / ∫⁻ θ', f θ' x ∂π

/-- The posterior is normalised: its total mass is `1`. -/
theorem posterior_apply_univ {Θ 𝓧 : Type*} [MeasurableSpace Θ] (π : Measure Θ)
    [IsProbabilityMeasure π] {f : Θ → 𝓧 → ℝ≥0∞} (x : 𝓧)
    (hZ : 0 < ∫⁻ θ, f θ x ∂π) (hZt : ∫⁻ θ, f θ x ∂π ≠ ∞) :
    posterior π f x Set.univ = 1 := by
  have hZ0 : (∫⁻ θ, f θ x ∂π) ≠ 0 := hZ.ne'
  have hZinv : (∫⁻ θ, f θ x ∂π)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hZ0
  have hdensity : (fun θ => f θ x / ∫⁻ θ', f θ' x ∂π) =
      fun θ => f θ x * (∫⁻ θ', f θ' x ∂π)⁻¹ := by
    funext θ
    exact ENNReal.div_eq_inv_mul.trans (mul_comm _ _)
  rw [posterior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hdensity,
    lintegral_mul_const' _ _ hZinv]
  exact ENNReal.mul_inv_cancel hZ0 hZt

/-- The normalised tilted prior is a probability measure. -/
theorem isProbabilityMeasure_posterior {Θ 𝓧 : Type*} [MeasurableSpace Θ] (π : Measure Θ)
    [IsProbabilityMeasure π] {f : Θ → 𝓧 → ℝ≥0∞} (x : 𝓧)
    (hZ : 0 < ∫⁻ θ, f θ x ∂π) (hZt : ∫⁻ θ, f θ x ∂π ≠ ∞) :
    IsProbabilityMeasure (posterior π f x) :=
  ⟨posterior_apply_univ π x hZ hZt⟩

end MathWorld.Laplace
