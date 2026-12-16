/-
  GA1: Stirling's formula for the Gamma function.

  The proof exponentiates the logarithmic form `log_gamma_asymptotic` (GA2): the error is
  `O(1/x)`, hence its exponential tends to `1`, and the exponential of the main term is
  elementary.  All auxiliary lemmas are `private`; the only public declaration is
  `gamma_stirling_equivalent`.
-/
import AppliedAnalysis.AsymptoticExpansions.GammaAsymptotics.LogGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter Asymptotics
open scoped Asymptotics Topology Real

/-- The main term of the logarithmic Stirling formula. -/
private noncomputable def logMain (x : ℝ) : ℝ :=
  (x - 1 / 2) * Real.log x - x + Real.log (Real.sqrt (2 * Real.pi))

/-- The logarithmic error vanishes at infinity. -/
private lemma tendsto_log_error :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma x) - logMain x) atTop (𝓝 0) := by
  refine log_gamma_asymptotic.trans_tendsto ?_
  simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))

/-- Exponentiating a vanishing error does not change the asymptotic class. -/
private lemma gamma_equiv_exp_logMain :
    (fun x : ℝ => Real.Gamma x) ~[atTop] (fun x : ℝ => Real.exp (logMain x)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (logMain x)).ne')]
  have hfirst : Tendsto (fun x : ℝ => Real.exp (Real.log (Real.Gamma x) - logMain x)) atTop
      (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp tendsto_log_error
    rw [Real.exp_zero] at h
    exact h
  refine hfirst.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  show Real.exp (Real.log (Real.Gamma x) - logMain x) = Real.Gamma x / Real.exp (logMain x)
  rw [Real.exp_sub, Real.exp_log hpos]

/-- The exponential of the main term is the classical Stirling approximation. -/
private lemma exp_logMain_eq {x : ℝ} (hx : 0 < x) :
    Real.exp (logMain x) = Real.sqrt (2 * Real.pi / x) * (x / Real.exp 1) ^ x := by
  have hxe : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hquot : 0 < x / Real.exp 1 := div_pos hx hxe
  have hsqrt : 0 < Real.sqrt (2 * Real.pi / x) := Real.sqrt_pos.mpr (by positivity)
  have hpow : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos hquot x
  have hpos : 0 < Real.sqrt (2 * Real.pi / x) * (x / Real.exp 1) ^ x := mul_pos hsqrt hpow
  rw [← Real.exp_log hpos]
  congr 1
  rw [Real.log_mul hsqrt.ne' hpow.ne', Real.log_sqrt (by positivity),
    Real.log_rpow hquot, Real.log_div hx.ne' hxe.ne', Real.log_exp,
    Real.log_div (by positivity : (2 * Real.pi) ≠ 0) hx.ne']
  rw [logMain, Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  ring

theorem gamma_stirling_equivalent :
    (fun x : ℝ => Real.Gamma x) ~[atTop]
      (fun x : ℝ => Real.sqrt (2 * Real.pi / x) * (x / Real.exp 1) ^ x) := by
  refine gamma_equiv_exp_logMain.trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact exp_logMain_eq hx

end AppliedAnalysis.Laplace
