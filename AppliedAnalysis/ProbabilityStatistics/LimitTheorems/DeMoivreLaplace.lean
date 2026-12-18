import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Function ProbabilityTheory unitInterval

namespace MathWorld.Laplace

/-! ## LT3 de Moivre--Laplace: binomial approximation -/

/-- Weak convergence of probability measures on `ℝ` gives convergence of the distribution
functions at every point that is not an atom of the limit law. -/
private lemma tendsto_cdf_of_tendsto_probabilityMeasure' {ι : Type*} {L : Filter ι}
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

/-- The de Moivre--Laplace theorem: the standardised binomial distribution converges to the
standard normal distribution. -/
theorem binomial_cdf_tendsto_gaussian (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∀ x : ℝ, Tendsto (fun n : ℕ =>
      cdf ((binomial n p).map (fun k : ℕ => ((k : ℝ) - (n : ℝ) * ((p : ℝ)))
        / Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))) x) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  intro x
  set P : ℝ := (p : ℝ) with hP
  set Q : ℝ := 1 - P with hQ
  have hP0 : 0 < P := by
    rw [hP]
    exact lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp0 (Subtype.ext h))
  have hP1 : P < 1 := by
    rw [hP]
    exact lt_of_le_of_ne p.2.2 fun h => hp1 (Subtype.ext h)
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  set S : ℝ := Real.sqrt (P * Q) with hS
  have hSpos : 0 < S := by
    rw [hS]
    exact Real.sqrt_pos.2 (mul_pos hP0 hQ0)
  have hSsq : S ^ 2 = P * Q := by
    rw [hS]
    exact Real.sq_sqrt (mul_nonneg hP0.le hQ0.le)
  -- the law of a standardised Bernoulli variable
  set ν : Measure ℝ :=
    ENNReal.ofReal Q • Measure.dirac (-(P / S)) + ENNReal.ofReal P • Measure.dirac (Q / S) with hν
  have hνprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hA : ((ENNReal.ofReal Q • Measure.dirac (-(P / S))) : Measure ℝ) Set.univ
        = ENNReal.ofReal Q := by
      simp
    have hB : ((ENNReal.ofReal P • Measure.dirac (Q / S)) : Measure ℝ) Set.univ
        = ENNReal.ofReal P := by
      simp
    rw [hν, Measure.add_apply, hA, hB, ← ENNReal.ofReal_add hQ0.le hP0.le,
      show Q + P = 1 by linarith, ENNReal.ofReal_one]
  have hcharν : ∀ u : ℝ, charFun ν u
      = (Q : ℂ) * Complex.exp (↑u * ↑(-(P / S)) * Complex.I)
        + (P : ℂ) * Complex.exp (↑u * ↑(Q / S) * Complex.I) := by
    intro u
    have h1 : Integrable (fun y : ℝ => Complex.exp (↑u * ↑y * Complex.I))
        (ENNReal.ofReal Q • Measure.dirac (-(P / S))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun y : ℝ => Complex.exp (↑u * ↑y * Complex.I))
        (ENNReal.ofReal P • Measure.dirac (Q / S)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [charFun_apply_real, hν, integral_add_measure h1 h2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_ofReal hP0.le, ENNReal.toReal_ofReal hQ0.le,
      RCLike.real_smul_eq_coe_mul]
    ac_rfl
  have hmean : ∫ y, y ∂ν = 0 := by
    have h1 : Integrable (fun y : ℝ => y) (ENNReal.ofReal Q • Measure.dirac (-(P / S))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun y : ℝ => y) (ENNReal.ofReal P • Measure.dirac (Q / S)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [hν, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_ofReal hP0.le, ENNReal.toReal_ofReal hQ0.le]
    field_simp
    ring
  have hsecond : ∫ y, y ^ 2 ∂ν = 1 := by
    have h1 : Integrable (fun y : ℝ => y ^ 2) (ENNReal.ofReal Q • Measure.dirac (-(P / S))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun y : ℝ => y ^ 2) (ENNReal.ofReal P • Measure.dirac (Q / S)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [hν, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_ofReal hP0.le, ENNReal.toReal_ofReal hQ0.le, smul_eq_mul]
    have hkey : Q * (-(P / S)) ^ 2 + P * (Q / S) ^ 2 = (Q * P ^ 2 + P * Q ^ 2) / S ^ 2 := by
      field_simp
    rw [hkey, hSsq, show Q * P ^ 2 + P * Q ^ 2 = P * Q by rw [hQ]; ring,
      div_self (mul_ne_zero hP0.ne' hQ0.ne')]
  -- the characteristic function of the standardised binomial law
  have hformula : ∀ (n : ℕ) (t : ℝ),
      charFun ((binomial n p).map (fun k : ℕ => ((k : ℝ) - (n : ℝ) * P)
        / Real.sqrt ((n : ℝ) * P * Q))) t
        = (charFun ν ((Real.sqrt (n : ℝ))⁻¹ * t)) ^ n := by
    intro n t
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      rw [pow_zero]
      have hmap : (binomial 0 p).map
          (fun k : ℕ => ((k : ℝ) - ((0 : ℕ) : ℝ) * P) / Real.sqrt (((0 : ℕ) : ℝ) * P * Q))
          = Measure.dirac 0 := by
        simp [binomial_zero]
      rw [hmap, charFun_dirac]
      simp
    · set c : ℝ := (n : ℝ) with hc
      have hcpos : 0 < c := by rw [hc]; exact_mod_cast hn
      set Sn : ℝ := Real.sqrt (c * P * Q) with hSn
      have hSnpos : 0 < Sn := by
        rw [hSn]
        exact Real.sqrt_pos.2 (mul_pos (mul_pos hcpos hP0) hQ0)
      have hSnS : Sn = Real.sqrt c * S := by
        rw [hSn, hS, show c * P * Q = c * (P * Q) by ring, Real.sqrt_mul hcpos.le]
      have hSnC : (↑Sn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSnpos.ne'
      have hcC : (↑c : ℂ) = (↑n : ℂ) := by rw [hc]; norm_num
      have hIic : Finset.Iic n = Finset.range (n + 1) := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_range]
        omega
      -- rewrite the characteristic function as a finite sum
      have hsum : charFun ((binomial n p).map (fun k : ℕ => ((k : ℝ) - c * P) / Sn)) t
          = ∑ k ∈ Finset.Iic n, (↑(n.choose k : ℝ) : ℂ) * (P : ℂ) ^ k * (Q : ℂ) ^ (n - k)
              * Complex.exp (↑t * ↑(((k : ℝ) - c * P) / Sn) * Complex.I) := by
        rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
          integral_binomial]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.real_smul]
        push_cast
        rw [← hP, hQ]
        push_cast
        ring
      -- the summands factor through a `k`-th power
      have hterm : ∀ k : ℕ,
          Complex.exp (↑t * ↑(((k : ℝ) - c * P) / Sn) * Complex.I)
            = Complex.exp (-(↑t * ↑c * ↑P / ↑Sn) * Complex.I)
              * Complex.exp ((↑t / ↑Sn) * Complex.I) ^ k := by
        intro k
        have hreal : (↑t : ℂ) * ↑(((k : ℝ) - c * P) / Sn)
            = -(↑t * ↑c * ↑P / ↑Sn) + ↑k * (↑t / ↑Sn) := by
          push_cast
          rw [hcC]
          field_simp
          ring
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        rw [hreal, add_mul]
        ring
      -- the binomial theorem
      have hbinomial : ∑ k ∈ Finset.range (n + 1),
            (↑(n.choose k : ℝ) : ℂ) * (P : ℂ) ^ k * (Q : ℂ) ^ (n - k)
              * Complex.exp (↑t * ↑(((k : ℝ) - c * P) / Sn) * Complex.I)
          = Complex.exp (-(↑t * ↑c * ↑P / ↑Sn) * Complex.I)
            * ((P : ℂ) * Complex.exp ((↑t / ↑Sn) * Complex.I) + (Q : ℂ)) ^ n := by
        have hstep : ∀ k ∈ Finset.range (n + 1),
            (↑(n.choose k : ℝ) : ℂ) * (P : ℂ) ^ k * (Q : ℂ) ^ (n - k)
                * Complex.exp (↑t * ↑(((k : ℝ) - c * P) / Sn) * Complex.I)
              = Complex.exp (-(↑t * ↑c * ↑P / ↑Sn) * Complex.I)
                * ((↑(n.choose k : ℝ) : ℂ) * (P : ℂ) ^ k * (Q : ℂ) ^ (n - k)
                    * Complex.exp ((↑t / ↑Sn) * Complex.I) ^ k) := by
          intro k _
          rw [hterm k]
          ring
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, add_pow]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow]
        push_cast
        ring
      -- identify the limit expression with the characteristic function of `ν`
      have hpow : Complex.exp (-(↑t * ↑c * ↑P / ↑Sn) * Complex.I)
            * ((P : ℂ) * Complex.exp ((↑t / ↑Sn) * Complex.I) + (Q : ℂ)) ^ n
          = (charFun ν ((Real.sqrt c)⁻¹ * t)) ^ n := by
        have hu1r : ((Real.sqrt c)⁻¹ * t) * (-(P / S)) = -(t * P / Sn) := by
          rw [hSnS]
          field_simp
        have hu2r : ((Real.sqrt c)⁻¹ * t) * (Q / S) = t * Q / Sn := by
          rw [hSnS]
          field_simp
        have hu1 : (↑((Real.sqrt c)⁻¹ * t) : ℂ) * ↑(-(P / S)) = -(↑t * ↑P / ↑Sn) := by
          rw [← Complex.ofReal_mul, hu1r]
          push_cast
          ring
        have hu2 : (↑((Real.sqrt c)⁻¹ * t) : ℂ) * ↑(Q / S) = ↑t * ↑Q / ↑Sn := by
          rw [← Complex.ofReal_mul, hu2r]
          push_cast
          ring
        have hAc : Complex.exp (-(↑t * ↑c * ↑P / ↑Sn) * Complex.I)
            = Complex.exp (-(↑t * ↑P / ↑Sn) * Complex.I) ^ n := by
          rw [← Complex.exp_nat_mul]
          congr 1
          rw [hcC]
          field_simp
        have hEA : Complex.exp ((↑t / ↑Sn) * Complex.I)
              * Complex.exp (-(↑t * ↑P / ↑Sn) * Complex.I)
            = Complex.exp ((↑t * ↑Q / ↑Sn) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          field_simp
          rw [hQ]
          push_cast
          ring
        rw [hcharν ((Real.sqrt c)⁻¹ * t), hu1, hu2, hAc, ← mul_pow]
        congr 1
        calc Complex.exp (-(↑t * ↑P / ↑Sn) * Complex.I)
              * ((P : ℂ) * Complex.exp ((↑t / ↑Sn) * Complex.I) + (Q : ℂ))
            = (P : ℂ) * (Complex.exp ((↑t / ↑Sn) * Complex.I)
                * Complex.exp (-(↑t * ↑P / ↑Sn) * Complex.I))
                + (Q : ℂ) * Complex.exp (-(↑t * ↑P / ↑Sn) * Complex.I) := by ring
          _ = (P : ℂ) * Complex.exp ((↑t * ↑Q / ↑Sn) * Complex.I)
                + (Q : ℂ) * Complex.exp (-(↑t * ↑P / ↑Sn) * Complex.I) := by rw [hEA]
          _ = (Q : ℂ) * Complex.exp (-(↑t * ↑P / ↑Sn) * Complex.I)
                + (P : ℂ) * Complex.exp ((↑t * ↑Q / ↑Sn) * Complex.I) := by ring
      rw [hsum, hIic, hbinomial, hpow]
  -- convergence of the characteristic functions
  have hconv : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((binomial n p).map (fun k : ℕ => ((k : ℝ) - (n : ℝ) * P)
        / Real.sqrt ((n : ℝ) * P * Q))) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
    intro t
    have hmain := @tendsto_charFun_inv_sqrt_mul_pow ℝ _ ν hνprob (id : ℝ → ℝ)
      aemeasurable_id hmean hsecond t
    rw [Measure.map_id] at hmain
    have hff : (fun n : ℕ => (charFun ν ((Real.sqrt (n : ℝ))⁻¹ * t)) ^ n) =ᶠ[atTop]
        (fun n : ℕ => charFun ((binomial n p).map (fun k : ℕ => ((k : ℝ) - (n : ℝ) * P)
          / Real.sqrt ((n : ℝ) * P * Q))) t) :=
      Filter.Eventually.of_forall fun n => (hformula n t).symm
    have h3 := hmain.congr' hff
    have h4 : Complex.exp (-(↑t : ℂ) ^ 2 / 2) = charFun (gaussianReal 0 1) t := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rwa [h4] at h3
  let μn : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(binomial n p).map (fun k : ℕ => ((k : ℝ) - (n : ℝ) * P) / Real.sqrt ((n : ℝ) * P * Q)),
      Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩
  have hweak : Tendsto μn atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => by
      have hspec : Tendsto (fun n : ℕ => charFun ((binomial n p).map
          (fun k : ℕ => ((k : ℝ) - (n : ℝ) * P) / Real.sqrt ((n : ℝ) * P * Q))) t) atTop
          (𝓝 (charFun (gaussianReal 0 1) t)) := hconv t
      exact hspec
  have hx0 : ((gaussianReal 0 1) : Measure ℝ) {x} = 0 :=
    (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton x
  exact tendsto_cdf_of_tendsto_probabilityMeasure' hweak hx0

end MathWorld.Laplace
