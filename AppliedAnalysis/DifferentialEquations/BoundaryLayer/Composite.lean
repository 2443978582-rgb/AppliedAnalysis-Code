import AppliedAnalysis.DifferentialEquations.SingularPerturbation.Solution

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter
open scoped Topology

/-! ## BL3 Composite (matched) expansion error -/

theorem singularPerturbationSolution_composite {eps : ℝ} (heps : 0 < eps) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |singularPerturbationSolution eps t - (t - 1 + Real.exp (-(t / eps)))|
        ≤ Real.exp (-(1 / eps)) / (1 - Real.exp (-(1 / eps))) := by
  intro t ht
  obtain ⟨ht0, -⟩ := ht
  have heps0 : eps ≠ 0 := ne_of_gt heps
  have hexp_lt : Real.exp (-(1 / eps)) < 1 := by
    have h3 : 0 < 1 / eps := one_div_pos.mpr heps
    have h2 : Real.exp (-(1 / eps)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa using h2
  have hDpos : 0 < 1 - Real.exp (-(1 / eps)) := by linarith
  have hDne : (1 - Real.exp (-(1 / eps))) ≠ 0 := ne_of_gt hDpos
  have hid : singularPerturbationSolution eps t - (t - 1 + Real.exp (-(t / eps)))
      = -(Real.exp (-(1 / eps)) * (1 - Real.exp (-(t / eps)))
          / (1 - Real.exp (-(1 / eps)))) := by
    simp only [singularPerturbationSolution]
    field_simp
    ring
  have he1 : 0 ≤ Real.exp (-(1 / eps)) := le_of_lt (Real.exp_pos _)
  have ht_nonneg : 0 ≤ t / eps := div_nonneg ht0 (le_of_lt heps)
  have h1t_nonneg : 0 ≤ 1 - Real.exp (-(t / eps)) := by
    have hle : Real.exp (-(t / eps)) ≤ 1 := by
      have h2 : Real.exp (-(t / eps)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by linarith : -(t / eps) ≤ 0)
      simpa using h2
    linarith
  have h1t_le : 1 - Real.exp (-(t / eps)) ≤ 1 := by
    have h2 : 0 < Real.exp (-(t / eps)) := Real.exp_pos _
    linarith
  calc |singularPerturbationSolution eps t - (t - 1 + Real.exp (-(t / eps)))|
      = Real.exp (-(1 / eps)) * (1 - Real.exp (-(t / eps))) / (1 - Real.exp (-(1 / eps))) := by
        rw [hid, abs_neg,
          abs_of_nonneg (div_nonneg (mul_nonneg he1 h1t_nonneg) (le_of_lt hDpos))]
    _ ≤ Real.exp (-(1 / eps)) * 1 / (1 - Real.exp (-(1 / eps))) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hDpos)
        exact mul_le_mul_of_nonneg_left h1t_le he1
    _ = Real.exp (-(1 / eps)) / (1 - Real.exp (-(1 / eps))) := by ring

end AppliedAnalysis.Laplace
