import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathWorld.Laplace

/-! ## SI2 Hypothesis testing: size and power -/

/-- A randomized test: a `[0, 1]`-valued rejection probability. -/
def IsTest {Ω : Type*} (φ : Ω → ℝ) : Prop := ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1

/-- The size of a test: its rejection probability under the null hypothesis. -/
def testSize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (φ : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (φ ω) ∂μ

/-- The power of a test: its rejection probability under the alternative. -/
def testPower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (φ : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (φ ω) ∂μ

/-- The power is monotone in the test function. -/
theorem testPower_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {φ ψ : Ω → ℝ}
    (h : ∀ ω, φ ω ≤ ψ ω) : testPower μ φ ≤ testPower μ ψ :=
  lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (h ω)

end MathWorld.Laplace
