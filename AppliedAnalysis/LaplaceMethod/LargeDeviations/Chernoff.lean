import AppliedAnalysis.LaplaceMethod.LargeDeviations.LaplaceFunctional
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory

open scoped ENNReal

theorem chernoff_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {a θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : ℝ => Real.exp (θ * x)) μ) :
    μ (Set.Ici a) ≤ ENNReal.ofReal (Real.exp (-(θ * a)) * laplaceFunctional μ θ) := by
  have hfact : (fun x : ℝ => Real.exp (θ * (x - a))) =
      fun x => Real.exp (-(θ * a)) * Real.exp (θ * x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  have hint' : Integrable (fun x : ℝ => Real.exp (θ * (x - a))) μ := by
    rw [hfact]
    exact hint.const_mul _
  have hmeas : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (θ * (x - a)))) μ :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).aemeasurable
  -- Markov's inequality with threshold `1`
  have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := μ)
    (f := fun x : ℝ => ENNReal.ofReal (Real.exp (θ * (x - a)))) hmeas 1
  have hsub : Set.Ici a ⊆ {x : ℝ | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (θ * (x - a)))} := by
    intro x hx
    simp only [Set.mem_Ici] at hx
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.one_le_exp_iff]
    exact mul_nonneg hθ.le (by linarith)
  have h1 : μ (Set.Ici a) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x - a))) ∂μ :=
    (measure_mono hsub).trans (by simpa using hmarkov)
  have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x - a))) ∂μ =
      ENNReal.ofReal (Real.exp (-(θ * a)) * laplaceFunctional μ θ) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint'
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    congr 1
    rw [laplaceFunctional, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show Real.exp (θ * (x - a)) = Real.exp (-(θ * a)) * Real.exp (θ * x)
    rw [← Real.exp_add]
    congr 1
    ring
  exact h1.trans_eq h2

end AppliedAnalysis.Laplace
