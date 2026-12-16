import AppliedAnalysis.DifferentialEquations.SingularPerturbation.Solution

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter
open scoped Topology

/-! ## BL2 Derivative blow-up at the layer -/

theorem singularPerturbationSolution_deriv_zero_tendsto :
    Tendsto (fun eps : ℝ => deriv (singularPerturbationSolution eps) 0) (𝓝[>] (0 : ℝ)) atBot := by
  have hexp_tendsto : Tendsto (fun eps : ℝ => Real.exp (-(1 / eps))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun eps : ℝ => Real.exp (-eps⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
    simpa [one_div] using h
  have hD_tendsto : Tendsto (fun eps : ℝ => 1 - Real.exp (-(1 / eps))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h := h1.sub hexp_tendsto
    simpa using h
  have hsep : ∀ eps : ℝ, eps ≠ 0 → deriv (singularPerturbationSolution eps) 0
      = 1 - (1 / eps) / (1 - Real.exp (-(1 / eps))) := by
    intro eps heps0
    have hexp_has : HasDerivAt (fun s : ℝ => Real.exp (-(s / eps))) (1 * (-(1 / eps))) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s / eps) (1 / eps) 0 := (hasDerivAt_id 0).div_const eps
      have h2 := h1.neg.exp
      simpa using h2
    have hbase : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(s / eps))) (0 - 1 * (-(1 / eps))) 0 :=
      (hasDerivAt_const (x := 0) (c := (1 : ℝ))).sub hexp_has
    have hnum : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(s / eps))) (-(1 * (-(1 / eps)))) 0 :=
      hbase.congr_deriv (by ring)
    have hq : HasDerivAt
        (fun s : ℝ => (1 - Real.exp (-(s / eps))) / (1 - Real.exp (-(1 / eps))))
        (-(1 * (-(1 / eps))) / (1 - Real.exp (-(1 / eps)))) 0 := hnum.div_const _
    have h := (hasDerivAt_id (0 : ℝ)).sub hq
    have hd : deriv (fun s : ℝ => s - (1 - Real.exp (-(s / eps))) / (1 - Real.exp (-(1 / eps)))) 0
        = 1 - (1 / eps) / (1 - Real.exp (-(1 / eps))) := by
      have hd' : HasDerivAt
          (fun s : ℝ => s - (1 - Real.exp (-(s / eps))) / (1 - Real.exp (-(1 / eps))))
          (1 - (1 / eps) / (1 - Real.exp (-(1 / eps)))) 0 :=
        h.congr_deriv (by field_simp)
      exact hd'.deriv
    have hfun : singularPerturbationSolution eps
        = fun s : ℝ => s - (1 - Real.exp (-(s / eps))) / (1 - Real.exp (-(1 / eps))) := rfl
    rw [hfun]
    exact hd
  have hid : Tendsto (fun eps : ℝ => eps) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_id
  have hid' : Tendsto (fun eps : ℝ => eps) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hid.mono_right nhdsWithin_le_nhds
  have hG : Tendsto (fun eps : ℝ => eps * (1 - Real.exp (-(1 / eps))))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := hid'.mul hD_tendsto
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with eps heps
      have h3 : 0 < 1 / eps := one_div_pos.mpr heps
      have h2 : Real.exp (-(1 / eps)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      have h4 : Real.exp (-(1 / eps)) < 1 := by simpa using h2
      have h5 : 0 < eps := heps
      exact mul_pos h5 (by linarith)
  have hInv : Tendsto (fun eps : ℝ => (eps * (1 - Real.exp (-(1 / eps))))⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hG
  have hK : Tendsto (fun eps : ℝ => (eps * (1 - Real.exp (-(1 / eps))))⁻¹ - 1)
      (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hInv.eventually_ge_atTop (b + 1)] with eps hb
    linarith
  have hbot : Tendsto (fun eps : ℝ => 1 - (eps * (1 - Real.exp (-(1 / eps))))⁻¹)
      (𝓝[>] (0 : ℝ)) atBot := by
    have h := tendsto_neg_atTop_atBot.comp hK
    have heq : (fun eps : ℝ => 1 - (eps * (1 - Real.exp (-(1 / eps))))⁻¹)
        = fun eps : ℝ => -((eps * (1 - Real.exp (-(1 / eps))))⁻¹ - 1) := by
      funext eps
      ring
    rw [heq]
    exact h
  refine Tendsto.congr' ?_ hbot
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have heps0 : eps ≠ 0 := ne_of_gt heps
  have h3 : 0 < 1 / eps := one_div_pos.mpr heps
  have h2 : Real.exp (-(1 / eps)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
  have h4 : Real.exp (-(1 / eps)) < 1 := by simpa using h2
  have hDne : (1 - Real.exp (-(1 / eps))) ≠ 0 := by linarith
  rw [hsep eps heps0]
  field_simp

end AppliedAnalysis.Laplace
