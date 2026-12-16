import AppliedAnalysis.DifferentialEquations.SingularPerturbation.Solution

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter
open scoped Topology

/-! ## SP2 Outer limit away from the layer -/

theorem singularPerturbationSolution_outer {δ : ℝ} (_hδ : 0 < δ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc δ 1,
      |singularPerturbationSolution eps t - (t - 1)| ≤ 2 * Real.exp (-(δ / eps)) := by
  have hexp_tendsto : Tendsto (fun eps : ℝ => Real.exp (-(1 / eps))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun eps : ℝ => Real.exp (-eps⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
    simpa [one_div] using h
  have hD_tendsto : Tendsto (fun eps : ℝ => 1 - Real.exp (-(1 / eps))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h := h1.sub hexp_tendsto
    simpa using h
  have hhalf : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), (1 : ℝ) / 2 ≤ 1 - Real.exp (-(1 / eps)) :=
    hD_tendsto.eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  filter_upwards [self_mem_nhdsWithin, hhalf] with eps heps hD
  intro t ht
  obtain ⟨hδt, ht1⟩ := ht
  have heps0 : 0 < eps := heps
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
      have h2 : t / eps ≤ 1 / eps := div_le_div_of_nonneg_right ht1 (le_of_lt heps0)
      linarith
    linarith
  have hnum_le : Real.exp (-(t / eps)) - Real.exp (-(1 / eps)) ≤ Real.exp (-(δ / eps)) := by
    have hle : Real.exp (-(t / eps)) ≤ Real.exp (-(δ / eps)) := by
      refine Real.exp_le_exp.mpr ?_
      have h2 : δ / eps ≤ t / eps := div_le_div_of_nonneg_right hδt (le_of_lt heps0)
      linarith
    have h2 : 0 ≤ Real.exp (-(1 / eps)) := le_of_lt (Real.exp_pos _)
    linarith
  have habs : |singularPerturbationSolution eps t - (t - 1)|
      = (Real.exp (-(t / eps)) - Real.exp (-(1 / eps))) / (1 - Real.exp (-(1 / eps))) := by
    rw [hid, abs_of_nonneg (div_nonneg hnum_nonneg (le_of_lt hDpos))]
  rw [habs]
  have hstep1 : (Real.exp (-(t / eps)) - Real.exp (-(1 / eps))) / (1 - Real.exp (-(1 / eps)))
      ≤ Real.exp (-(δ / eps)) / (1 - Real.exp (-(1 / eps))) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt hDpos)
  have hstep2 : Real.exp (-(δ / eps)) / (1 - Real.exp (-(1 / eps)))
      ≤ Real.exp (-(δ / eps)) / ((1 : ℝ) / 2) :=
    div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by norm_num) hD
  have hstep3 : Real.exp (-(δ / eps)) / ((1 : ℝ) / 2) = 2 * Real.exp (-(δ / eps)) := by
    ring
  linarith

end AppliedAnalysis.Laplace
