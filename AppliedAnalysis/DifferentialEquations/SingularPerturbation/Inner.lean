import AppliedAnalysis.DifferentialEquations.SingularPerturbation.Solution

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter
open scoped Topology

/-! ## SP3 Inner limit in the stretched variable -/

theorem singularPerturbationSolution_inner {s : ℝ} (_hs : 0 ≤ s) :
    Tendsto (fun eps : ℝ => singularPerturbationSolution eps (eps * s)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-s) - 1)) := by
  have hexp_tendsto : Tendsto (fun eps : ℝ => Real.exp (-(1 / eps))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun eps : ℝ => Real.exp (-eps⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
    simpa [one_div] using h
  have hD_tendsto : Tendsto (fun eps : ℝ => 1 - Real.exp (-(1 / eps))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h := h1.sub hexp_tendsto
    simpa using h
  have hinv : Tendsto (fun eps : ℝ => (1 - Real.exp (-(1 / eps)))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hD_tendsto.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa using h
  have hlim : Tendsto (fun eps : ℝ => eps * s - (1 - Real.exp (-s)) * (1 - Real.exp (-(1 / eps)))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-s) - 1)) := by
    have hid : Tendsto (fun eps : ℝ => eps) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_id
    have hid' : Tendsto (fun eps : ℝ => eps) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      hid.mono_right nhdsWithin_le_nhds
    have h1 : Tendsto (fun eps : ℝ => eps * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun eps : ℝ => eps * s) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) * s)) :=
        hid'.mul tendsto_const_nhds
      simpa using h
    have h2 : Tendsto (fun eps : ℝ => (1 - Real.exp (-s)) * (1 - Real.exp (-(1 / eps)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - Real.exp (-s)) * 1)) :=
      tendsto_const_nhds.mul hinv
    have h := h1.sub h2
    have heq : (0 : ℝ) - (1 - Real.exp (-s)) * 1 = Real.exp (-s) - 1 := by ring
    rw [heq] at h
    exact h
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have heps0 : eps ≠ 0 := ne_of_gt heps
  have harg : eps * s / eps = s := by field_simp
  have hDne : (1 - Real.exp (-(1 / eps))) ≠ 0 := by
    have h3 : 0 < 1 / eps := one_div_pos.mpr heps
    have h2 : Real.exp (-(1 / eps)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    have h : Real.exp (-(1 / eps)) < 1 := by simpa using h2
    linarith
  simp only [singularPerturbationSolution]
  rw [harg]
  field_simp

end AppliedAnalysis.Laplace
