import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Function ProbabilityTheory

namespace MathWorld.Laplace

/-! ## LT1 Strong law of large numbers -/

/-- The strong law of large numbers (Etemadi): for an independent, identically distributed and
integrable sequence of real random variables, the empirical means converge almost surely to the
common expectation. -/
theorem strong_law_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (_hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hint : Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop
      (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  have hpw : Pairwise ((· ⟂ᵢ[μ] ·) on X) := fun i j hij => hindep.indepFun hij
  simpa only using strong_law_ae_real X hint hpw hident

end MathWorld.Laplace
