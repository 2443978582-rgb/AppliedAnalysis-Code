import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Function ProbabilityTheory

namespace MathWorld.Laplace

/-! ## LT2 Central limit theorem -/

/-- Weak convergence of probability measures on `ℝ` gives convergence of the distribution
functions at every point that is not an atom of the limit law. -/
private lemma tendsto_cdf_of_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (h : Tendsto νs L (𝓝 ν))
    {x : ℝ} (hx : (ν : Measure ℝ) {x} = 0) :
    Tendsto (fun i => cdf (νs i : Measure ℝ) x) L (𝓝 (cdf (ν : Measure ℝ) x)) := by
  have hmeas : Tendsto (fun i => (νs i : Measure ℝ) (Set.Iic x)) L
      (𝓝 ((ν : Measure ℝ) (Set.Iic x))) := by
    refine ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h ?_
    rw [frontier_Iic]
    exact hx
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) (Set.Iic x))).comp hmeas
  convert hreal using 1
  · funext i
    rw [cdf_eq_real, measureReal_def]
    rfl
  · rw [cdf_eq_real, measureReal_def]

/-- The classical central limit theorem: for an independent, identically distributed and square
integrable sequence of real random variables with positive variance, the standardised partial sums
converge in distribution to the standard normal law. -/
theorem central_limit_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (_hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hvar : 0 < variance (X 0) μ) :
    ∀ x : ℝ, Tendsto (fun n : ℕ =>
      cdf (Measure.map (fun ω => ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * ∫ ω, X 0 ω ∂μ)
        / Real.sqrt ((n : ℝ) * variance (X 0) μ)) μ) x) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  intro x
  set m : ℝ := ∫ ω, X 0 ω ∂μ with hm
  set v : ℝ := variance (X 0) μ with hv
  have hvpos : 0 < v := hvar
  have hvsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hvpos.le
  have hm_int : Integrable (X 0) μ := hL2.integrable (by norm_num)
  -- the standardised sequence
  let Z : ℕ → Ω → ℝ := fun n ω => (X n ω - m) / Real.sqrt v
  have hZindep : iIndepFun Z μ := by
    have h := hindep.comp (fun _ : ℕ => fun y : ℝ => (y - m) / Real.sqrt v)
      (fun _ => by fun_prop)
    simpa only [Z, Function.comp_def] using h
  have hZident : ∀ n, IdentDistrib (Z n) (Z 0) μ μ := by
    intro n
    have h := (hident n).comp (u := fun y : ℝ => (y - m) / Real.sqrt v) (by fun_prop)
    simpa only [Z, Function.comp_def] using h
  have hZmem : MemLp (Z 0) 2 μ := by
    have h := (hL2.sub (memLp_const m)).const_mul ((Real.sqrt v)⁻¹)
    have hfun : Z 0 = fun ω => (Real.sqrt v)⁻¹ * (X 0 ω - m) := by
      funext ω
      simp only [Z, div_eq_mul_inv]
      exact mul_comm _ _
    rw [hfun]
    exact h
  -- the standardised sequence is centred
  have hmZ : ∫ ω, Z 0 ω ∂μ = 0 := by
    have h1 : ∫ ω, Z 0 ω ∂μ = (∫ ω, X 0 ω ∂μ - m) / Real.sqrt v := by
      simp only [Z]
      rw [integral_div, integral_sub hm_int (integrable_const m), integral_const, probReal_univ,
        one_smul]
    rw [h1]
    simp [hm]
  -- and has variance one
  have hvZ : variance (Z 0) μ = 1 := by
    have hZeq : Z 0 = fun ω => (Real.sqrt v)⁻¹ * (X 0 ω - m) := by
      funext ω
      simp only [Z, div_eq_mul_inv]
      exact mul_comm _ _
    rw [hZeq, variance_const_mul, variance_sub_const hL2.aestronglyMeasurable, inv_pow, hvsq]
    exact inv_mul_cancel₀ hvpos.ne'
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (Var[Z 0; μ]).toNNReal) (gaussianReal 0 1) := by
    rw [hvZ, Real.toNNReal_one]
    exact HasLaw.id
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ) (X := Z) (Y := id)
    (P' := gaussianReal 0 1) hY hZmem hZindep hZident
  -- rewrite the standardised sums in terms of the original ones
  have hEq : ∀ (n : ℕ) (ω : Ω),
      (Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Z k ω - (n : ℝ) * μ[Z 0])
        = ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * m)
          / Real.sqrt ((n : ℝ) * v) := by
    intro n ω
    have hsum : (∑ k ∈ Finset.range n, Z k ω)
        = ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * m) / Real.sqrt v := by
      simp only [Z]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hsum, hmZ, mul_zero, sub_zero, div_eq_mul_inv, div_eq_mul_inv,
      Real.sqrt_mul (by positivity), mul_inv]
    ring
  have hCLT' : TendstoInDistribution
      (fun n ω => ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * m) / Real.sqrt ((n : ℝ) * v))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
    simpa only [hEq] using hCLT
  -- the standard normal law has no atoms
  have hx0 : (gaussianReal 0 1 : Measure ℝ) {x} = 0 :=
    (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton x
  let νs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨Measure.map (fun ω => ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * m)
        / Real.sqrt ((n : ℝ) * v)) μ,
      Measure.isProbabilityMeasure_map (hCLT'.forall_aemeasurable n)⟩
  have hlim : (⟨Measure.map (id : ℝ → ℝ) (gaussianReal 0 1),
      Measure.isProbabilityMeasure_map measurable_id.aemeasurable⟩ : ProbabilityMeasure ℝ)
      = ⟨gaussianReal 0 1, inferInstance⟩ :=
    Subtype.ext Measure.map_id
  have hweak : Tendsto νs atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
    have h := hCLT'.tendsto
    rw [hlim] at h
    exact h
  exact tendsto_cdf_of_tendsto_probabilityMeasure hweak hx0

end MathWorld.Laplace
