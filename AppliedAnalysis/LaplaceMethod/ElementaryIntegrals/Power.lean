import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import AppliedAnalysis.LaplaceMethod.LaplaceAsymptotics.Definition

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter
open scoped Topology

theorem integral_pow_mul_exp (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, t ^ n * Real.exp (-(s * t))) atTop
      (𝓝 ((n.factorial : ℝ) / s ^ (n + 1))) := by
  have hInt : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(s * t))) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := s)
      (by
        have h0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith)
      (by norm_num) hs
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, Real.rpow_natCast, neg_mul]
  have hIoi : ∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-(s * t))
      = (n.factorial : ℝ) / s ^ (n + 1) := by
    have hcongr : ∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-(s * t))
        = ∫ t : ℝ in Set.Ioi 0, t ^ (n : ℝ) * Real.exp (-(s * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      rw [Real.rpow_natCast]
    rw [hcongr]
    have hmain := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := s)
      (by positivity) hs
    have hexp : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
    rw [hexp, Real.Gamma_nat_eq_factorial] at hmain
    rw [hmain]
    have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast, one_div_pow]
    ring
  have hT := intervalIntegral_tendsto_integral_Ioi
    (f := fun t : ℝ => t ^ n * Real.exp (-(s * t))) (μ := volume) 0 hInt tendsto_id
  simpa [hIoi] using hT

end AppliedAnalysis.Laplace
