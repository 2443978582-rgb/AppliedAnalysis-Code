import AppliedAnalysis.DifferentialEquations.SingularPerturbation.Solution

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter
open scoped Topology

/-! ## BL1 Pointwise layer bound -/

theorem singularPerturbationSolution_layer_bound {eps : ℝ} (heps : 0 < eps) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |singularPerturbationSolution eps t - (t - 1)|
        ≤ Real.exp (-(t / eps)) / (1 - Real.exp (-(1 / eps))) := by
  intro t ht
  obtain ⟨-, ht1⟩ := ht
  have heps0 : eps ≠ 0 := ne_of_gt heps
  have hexp_lt : Real.exp (-(1 / eps)) < 1 := by
    have h3 : 0 < 1 / eps := one_div_pos.mpr heps
    have h2 : Real.exp (-(1 / eps)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa using h2
  have hDpos : 0 < 1 - Real.exp (-(1 / eps)) := by linarith
  have hDne : (1 - Real.exp (-(1 / eps))) ≠ 0 := ne_of_gt hDpos
  have hid : singularPerturbationSolution eps t - (t - 1)
      = (Real.exp (-(t / eps)) - Real.exp (-(1 / eps))) / (1 - Real.exp (-(1 / eps))) := by
    simp only [singularPerturbationSolution]
    field_simp
    ring
  have hnum_nonneg : 0 ≤ Real.exp (-(t / eps)) - Real.exp (-(1 / eps)) := by
    have hle : Real.exp (-(1 / eps)) ≤ Real.exp (-(t / eps)) := by
      refine Real.exp_le_exp.mpr ?_
      have h2 : t / eps ≤ 1 / eps := div_le_div_of_nonneg_right ht1 (le_of_lt heps)
      linarith
    linarith
  have hnum_le : Real.exp (-(t / eps)) - Real.exp (-(1 / eps)) ≤ Real.exp (-(t / eps)) := by
    have h2 : 0 ≤ Real.exp (-(1 / eps)) := le_of_lt (Real.exp_pos _)
    linarith
  calc |singularPerturbationSolution eps t - (t - 1)|
      = (Real.exp (-(t / eps)) - Real.exp (-(1 / eps))) / (1 - Real.exp (-(1 / eps))) := by
        rw [hid, abs_of_nonneg (div_nonneg hnum_nonneg (le_of_lt hDpos))]
    _ ≤ Real.exp (-(t / eps)) / (1 - Real.exp (-(1 / eps))) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hDpos)

end AppliedAnalysis.Laplace
