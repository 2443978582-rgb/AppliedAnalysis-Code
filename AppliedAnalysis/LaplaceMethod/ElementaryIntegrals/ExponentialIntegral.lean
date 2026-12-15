import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter
open scoped Topology

/-! ## EI1 The exponential integral `E₁` -/

/-- Exponential integral `E₁ x = ∫_t^∞ e^{-t} / t dt`, as a Lebesgue integral over `Set.Ioi x`. -/
noncomputable def expIntegralE1 (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, Real.exp (-t) / t

theorem expIntegralE1_integrableOn {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi x) volume := by
  have hbase : IntegrableOn (fun t : ℝ => Real.exp (-t) / x) (Set.Ioi x) volume :=
    (integrableOn_exp_neg_Ioi x).div_const x
  refine hbase.mono' ?_ ?_
  · exact (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) / t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hx.trans ht
    have hpos : 0 < Real.exp (-t) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_of_pos ht0]
    exact div_le_div_of_nonneg_left hpos.le hx (le_of_lt ht)

end AppliedAnalysis.Laplace