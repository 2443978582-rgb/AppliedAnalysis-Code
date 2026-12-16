import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory

/-- The Laplace functional (moment generating function) of a measure on `ℝ`. -/
noncomputable def laplaceFunctional (μ : Measure ℝ) (θ : ℝ) : ℝ :=
  ∫ x, Real.exp (θ * x) ∂μ

theorem laplaceFunctional_pos (μ : Measure ℝ) [IsFiniteMeasure μ] [NeZero μ] {θ : ℝ}
    (hint : Integrable (fun x : ℝ => Real.exp (θ * x)) μ) :
    0 < laplaceFunctional μ θ := by
  simpa [laplaceFunctional] using
    (MeasureTheory.integral_exp_pos (μ := μ) (f := fun x : ℝ => θ * x) hint)

theorem laplaceFunctional_log_convex (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : ∀ θ : ℝ, Integrable (fun x : ℝ => Real.exp (θ * x)) μ) :
    ConvexOn ℝ Set.univ (fun θ : ℝ => Real.log (laplaceFunctional μ θ)) := by
  by_cases hμ : μ = 0
  · subst hμ
    have hzero : (fun θ : ℝ => Real.log (laplaceFunctional (0 : Measure ℝ) θ)) =
        fun _ => 0 := by
      funext θ
      simp [laplaceFunctional]
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · have : NeZero μ := ⟨hμ⟩
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb hab
    simp only [smul_eq_mul]
    have hp : 0 < laplaceFunctional μ p := laplaceFunctional_pos μ (hint p)
    have hq : 0 < laplaceFunctional μ q := laplaceFunctional_pos μ (hint q)
    have hpq : 0 < laplaceFunctional μ (a * p + b * q) := laplaceFunctional_pos μ (hint _)
    -- The value of the Laplace functional at the convex combination, as a Lebesgue integral.
    have hLc : ∫⁻ t, ENNReal.ofReal (Real.exp ((a * p + b * q) * t)) ∂μ =
        ENNReal.ofReal (laplaceFunctional μ (a * p + b * q)) := by
      rw [laplaceFunctional,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint (a * p + b * q))
          (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    have hLp : ∫⁻ t, ENNReal.ofReal (Real.exp (p * t)) ∂μ =
        ENNReal.ofReal (laplaceFunctional μ p) := by
      rw [laplaceFunctional,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint p)
          (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    have hLq : ∫⁻ t, ENNReal.ofReal (Real.exp (q * t)) ∂μ =
        ENNReal.ofReal (laplaceFunctional μ q) := by
      rw [laplaceFunctional,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint q)
          (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    -- Measurability of the two Hölder factors.
    have hmeas_p : AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (p * t))) μ :=
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal).aemeasurable
    have hmeas_q : AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (q * t))) μ :=
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal).aemeasurable
    -- Pointwise identification of the integrand of Hölder's inequality.
    have hpt : ∀ t : ℝ, ENNReal.ofReal (Real.exp (p * t)) ^ a *
          ENNReal.ofReal (Real.exp (q * t)) ^ b =
        ENNReal.ofReal (Real.exp ((a * p + b * q) * t)) := by
      intro t
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le a),
        ← Real.exp_mul (p * t) a, ← Real.exp_mul (q * t) b, ← Real.exp_add]
      congr 1
      ring_nf
    have hHolder := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
      (f := fun t : ℝ => ENNReal.ofReal (Real.exp (p * t)))
      (g := fun t : ℝ => ENNReal.ofReal (Real.exp (q * t))) hmeas_p hmeas_q ha hb hab
    -- The right-hand side of Hölder is the Laplace functional at `p` and `q`.
    have hright : (∫⁻ t, ENNReal.ofReal (Real.exp (p * t)) ∂μ) ^ a *
        (∫⁻ t, ENNReal.ofReal (Real.exp (q * t)) ∂μ) ^ b =
        ENNReal.ofReal (laplaceFunctional μ p ^ a * laplaceFunctional μ q ^ b) := by
      rw [hLp, hLq, ENNReal.ofReal_rpow_of_nonneg hp.le ha,
        ENNReal.ofReal_rpow_of_nonneg hq.le hb,
        ENNReal.ofReal_mul (Real.rpow_nonneg hp.le a)]
    have hleft : ∫⁻ t, ENNReal.ofReal (Real.exp (p * t)) ^ a *
        ENNReal.ofReal (Real.exp (q * t)) ^ b ∂μ =
        ENNReal.ofReal (laplaceFunctional μ (a * p + b * q)) := by
      rw [show (fun t : ℝ => ENNReal.ofReal (Real.exp (p * t)) ^ a *
            ENNReal.ofReal (Real.exp (q * t)) ^ b) =
          (fun t : ℝ => ENNReal.ofReal (Real.exp ((a * p + b * q) * t))) from funext hpt]
      exact hLc
    -- Hölder's inequality in terms of the Laplace functional.
    have hkey : laplaceFunctional μ (a * p + b * q) ≤
        laplaceFunctional μ p ^ a * laplaceFunctional μ q ^ b := by
      have h := hHolder
      rw [hleft, hright] at h
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.rpow_nonneg hp.le a) (Real.rpow_nonneg hq.le b))).1 h
    calc Real.log (laplaceFunctional μ (a * p + b * q))
        ≤ Real.log (laplaceFunctional μ p ^ a * laplaceFunctional μ q ^ b) :=
          Real.log_le_log hpq hkey
      _ = a * Real.log (laplaceFunctional μ p) + b * Real.log (laplaceFunctional μ q) := by
          rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hp a))
            (ne_of_gt (Real.rpow_pos_of_pos hq b)),
            Real.log_rpow hp a, Real.log_rpow hq b]

end AppliedAnalysis.Laplace
