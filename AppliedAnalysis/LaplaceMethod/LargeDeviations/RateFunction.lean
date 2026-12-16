import AppliedAnalysis.LaplaceMethod.LargeDeviations.LaplaceFunctional
import Mathlib.Data.ENNReal.Real

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory
open scoped ENNReal

/-- The Cramér rate function associated with a measure on `ℝ`, valued in `ℝ≥0∞`.

The extended nonnegative codomain is essential: outside the support of `μ` the supremum
`⨆ θ, (θ * a - log (laplaceFunctional μ θ))` is `+∞`, while a real-valued definition would have to
fall back on the junk value `0` of `sSup` for an unbounded set of reals, which destroys convexity. -/
noncomputable def rateFunction (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨆ θ : ℝ, ENNReal.ofReal (θ * a - Real.log (laplaceFunctional μ θ))

theorem rateFunction_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    0 ≤ rateFunction μ a :=
  zero_le

/-- Convexity of the rate function: it is a supremum of affine functions of `a`, and a supremum of
affine functions is subadditive along convex combinations. The statement is the `ℝ≥0∞`-valued form of
`ConvexOn ℝ Set.univ (rateFunction μ)`, which is the appropriate notion here because `ℝ≥0∞` is not a
module over `ℝ`. -/
theorem rateFunction_convex (μ : Measure ℝ) [IsFiniteMeasure μ]
    (_hint : ∀ θ : ℝ, Integrable (fun x : ℝ => Real.exp (θ * x)) μ) {a b t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rateFunction μ (t * a + (1 - t) * b) ≤
      ENNReal.ofReal t * rateFunction μ a + ENNReal.ofReal (1 - t) * rateFunction μ b := by
  have ht1' : 0 ≤ 1 - t := by linarith
  simp only [rateFunction]
  refine iSup_le fun θ => ?_
  have hsplit : θ * (t * a + (1 - t) * b) - Real.log (laplaceFunctional μ θ)
      = t * (θ * a - Real.log (laplaceFunctional μ θ))
        + (1 - t) * (θ * b - Real.log (laplaceFunctional μ θ)) := by
    ring
  have h1 : ENNReal.ofReal (t * (θ * a - Real.log (laplaceFunctional μ θ)))
      = ENNReal.ofReal t * ENNReal.ofReal (θ * a - Real.log (laplaceFunctional μ θ)) :=
    ENNReal.ofReal_mul ht0
  have h2 : ENNReal.ofReal ((1 - t) * (θ * b - Real.log (laplaceFunctional μ θ)))
      = ENNReal.ofReal (1 - t) * ENNReal.ofReal (θ * b - Real.log (laplaceFunctional μ θ)) :=
    ENNReal.ofReal_mul ht1'
  calc ENNReal.ofReal (θ * (t * a + (1 - t) * b) - Real.log (laplaceFunctional μ θ))
      = ENNReal.ofReal (t * (θ * a - Real.log (laplaceFunctional μ θ))
          + (1 - t) * (θ * b - Real.log (laplaceFunctional μ θ))) := by rw [hsplit]
    _ ≤ ENNReal.ofReal (t * (θ * a - Real.log (laplaceFunctional μ θ)))
          + ENNReal.ofReal ((1 - t) * (θ * b - Real.log (laplaceFunctional μ θ))) :=
        ENNReal.ofReal_add_le
    _ = ENNReal.ofReal t * ENNReal.ofReal (θ * a - Real.log (laplaceFunctional μ θ))
          + ENNReal.ofReal (1 - t) *
              ENNReal.ofReal (θ * b - Real.log (laplaceFunctional μ θ)) := by
        rw [h1, h2]
    _ ≤ ENNReal.ofReal t *
            (⨆ η : ℝ, ENNReal.ofReal (η * a - Real.log (laplaceFunctional μ η)))
          + ENNReal.ofReal (1 - t) *
              (⨆ η : ℝ, ENNReal.ofReal (η * b - Real.log (laplaceFunctional μ η))) := by
        refine add_le_add ?_ ?_
        · gcongr
          exact le_iSup (fun η : ℝ =>
            ENNReal.ofReal (η * a - Real.log (laplaceFunctional μ η))) θ
        · gcongr
          exact le_iSup (fun η : ℝ =>
            ENNReal.ofReal (η * b - Real.log (laplaceFunctional μ η))) θ

end AppliedAnalysis.Laplace
