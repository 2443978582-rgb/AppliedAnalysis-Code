import AppliedAnalysis.LaplaceMethod.LargeDeviations.LaplaceFunctional

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory

/-- The Cramér rate function associated with a measure on `ℝ`. -/
noncomputable def rateFunction (μ : Measure ℝ) (a : ℝ) : ℝ :=
  ⨆ θ : ℝ, (θ * a - Real.log (laplaceFunctional μ θ))

theorem rateFunction_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    0 ≤ rateFunction μ a := by
  have hL0 : laplaceFunctional μ 0 = 1 := by
    rw [laplaceFunctional]
    have hconst : (fun x : ℝ => Real.exp (0 * x)) = fun _ => (1 : ℝ) := by
      funext x
      simp
    rw [hconst, MeasureTheory.integral_const]
    simp [measureReal_def]
  have hzero : (fun θ : ℝ => θ * a - Real.log (laplaceFunctional μ θ)) 0 = 0 := by
    simp [hL0]
  rw [rateFunction]
  by_cases h : BddAbove (Set.range fun θ : ℝ => θ * a - Real.log (laplaceFunctional μ θ))
  · calc (0 : ℝ) = (fun θ : ℝ => θ * a - Real.log (laplaceFunctional μ θ)) 0 := hzero.symm
      _ ≤ ⨆ θ : ℝ, (θ * a - Real.log (laplaceFunctional μ θ)) := le_ciSup h 0
  · rw [ciSup_of_not_bddAbove h, Real.sSup_empty]

/- Note: the item `rateFunction_convex` is deliberately not included, since it is false as stated.
For `μ = volume.restrict (Set.Icc 0 1)` one has `rateFunction μ (-1) = 0` (the supremum is unbounded
above, and `sSup` of an unbounded set of reals is the junk value `0`) and `rateFunction μ (1/2) = 0`
(Jensen: `θ / 2 - log (laplaceFunctional μ θ) ≤ 0`), but `rateFunction μ (1/5) > 0`. Convexity at
`(1/5) • (-1) + (4/5) • (1/2) = 1/5` would give `rateFunction μ (1/5) ≤ 0`. -/

end AppliedAnalysis.Laplace
