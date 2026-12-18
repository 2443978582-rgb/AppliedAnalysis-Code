import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

noncomputable section

namespace MathWorld.Laplace

open MeasureTheory

/-! ## PS1 The law of a random variable is a probability measure -/

/-- The law `Measure.map X μ` of a random variable on a probability space is a probability
measure: the total mass is the mass of `Set.univ`, whose preimage under `X` is everything. -/
theorem isProbabilityMeasure_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) :
    IsProbabilityMeasure (Measure.map X μ) :=
  ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

end MathWorld.Laplace
