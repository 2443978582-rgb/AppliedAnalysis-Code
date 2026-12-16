/-
  GA2: the logarithmic form of Stirling's formula with an `O(1/x)` error.

  The proof uses a Euler--Maclaurin summation with remainder for `log`, applied to the
  Euler limit formula of `Real.Gamma`.  All auxiliary lemmas are `private`; the only
  public declaration is `log_gamma_asymptotic`.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Factorial.BigOperators

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter Asymptotics MeasureTheory
open scoped Asymptotics Topology Real Nat Interval

/-- The remainder of the trapezoidal rule for `log` on the unit interval, shifted by `a + k`. -/
private noncomputable def rem (a : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (u - 1 / 2) / (a + (k : ℝ) + u)

private lemma rem_eq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    rem a k = 1 - (a + (k : ℝ) + 1 / 2) *
      (Real.log (a + (k : ℝ) + 1) - Real.log (a + (k : ℝ))) := by
  have hpos : ∀ u ∈ [[(0 : ℝ), 1]], (0 : ℝ) < a + (k : ℝ) + u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hu.1]
  have hderiv : ∀ u ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun v : ℝ => v - (a + (k : ℝ) + 1 / 2) * Real.log (a + (k : ℝ) + v))
        ((u - 1 / 2) / (a + (k : ℝ) + u)) u := by
    intro u hu
    have hne : a + (k : ℝ) + u ≠ 0 := ne_of_gt (hpos u hu)
    have hlin : HasDerivAt (fun v : ℝ => a + (k : ℝ) + v) 1 u := by
      simpa using ((hasDerivAt_id u).const_add (a + (k : ℝ)))
    have hlog : HasDerivAt (fun v : ℝ => Real.log (a + (k : ℝ) + v))
        (1 / (a + (k : ℝ) + u)) u := by
      have h := hlin.log hne
      simpa [one_div] using h
    have hsub : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
    have hmul := hlog.const_mul (a + (k : ℝ) + 1 / 2)
    have h := hsub.sub hmul
    have hderiv_eq : 1 - (a + (k : ℝ) + 1 / 2) * (1 / (a + (k : ℝ) + u)) =
        (u - 1 / 2) / (a + (k : ℝ) + u) := by
      field_simp [hne]
      ring
    rw [hderiv_eq] at h
    exact h
  have hcont : ContinuousOn (fun u : ℝ => (u - 1 / 2) / (a + (k : ℝ) + u)) [[(0 : ℝ), 1]] := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      exact ne_of_gt (hpos u hu)
  have hint : IntervalIntegrable (fun u : ℝ => (u - 1 / 2) / (a + (k : ℝ) + u))
      volume 0 1 := hcont.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => v - (a + (k : ℝ) + 1 / 2) * Real.log (a + (k : ℝ) + v))
    (f' := fun u : ℝ => (u - 1 / 2) / (a + (k : ℝ) + u)) hderiv hint
  rw [rem, h]
  norm_num
  ring

/-- The exact trapezoid identity for `log` on the unit interval. -/
private lemma trapezoid_eq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (Real.log (a + (k : ℝ)) + Real.log (a + (k : ℝ) + 1)) / 2 =
      ((a + (k : ℝ) + 1) * Real.log (a + (k : ℝ) + 1)
        - (a + (k : ℝ)) * Real.log (a + (k : ℝ)) - 1) + rem a k := by
  rw [rem_eq ha k]
  ring

/-- Summing the trapezoid identity over `k < n`. -/
private lemma sum_log_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.log (a + (k : ℝ)) =
      (a + (n : ℝ)) * Real.log (a + (n : ℝ)) - a * Real.log a - (n : ℝ)
        + (Real.log a - Real.log (a + (n : ℝ))) / 2
        + ∑ k ∈ Finset.range n, rem a k := by
  have htel : ∑ k ∈ Finset.range n,
      ((a + (k : ℝ) + 1) * Real.log (a + (k : ℝ) + 1)
        - (a + (k : ℝ)) * Real.log (a + (k : ℝ)) - 1) =
      (a + (n : ℝ)) * Real.log (a + (n : ℝ)) - a * Real.log a - (n : ℝ) := by
    have h := Finset.sum_range_sub
      (fun k : ℕ => (a + (k : ℝ)) * Real.log (a + (k : ℝ))) n
    simp only [Nat.cast_zero, add_zero] at h
    rw [← h]
    rw [show (n : ℝ) = ∑ k ∈ Finset.range n, (1 : ℝ) by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring_nf
  have hshift : ∑ k ∈ Finset.range n, Real.log (a + (k : ℝ) + 1) =
      (∑ k ∈ Finset.range n, Real.log (a + (k : ℝ))) - Real.log a
        + Real.log (a + (n : ℝ)) := by
    have h1 := Finset.sum_range_succ' (fun k : ℕ => Real.log (a + (k : ℝ))) n
    have h2 := Finset.sum_range_succ (fun k : ℕ => Real.log (a + (k : ℝ))) n
    simp only [Nat.cast_zero, add_zero] at h1 h2
    have h3 : ∑ k ∈ Finset.range n, Real.log (a + (k : ℝ) + 1) =
        ∑ k ∈ Finset.range n, Real.log (a + ((k + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring_nf
    rw [h3]
    linarith [h1, h2]
  have hmain : ∑ k ∈ Finset.range n,
      (Real.log (a + (k : ℝ)) + Real.log (a + (k : ℝ) + 1)) / 2 =
      (a + (n : ℝ)) * Real.log (a + (n : ℝ)) - a * Real.log a - (n : ℝ)
        + ∑ k ∈ Finset.range n, rem a k := by
    rw [Finset.sum_congr rfl (fun k _ => trapezoid_eq ha k)]
    rw [Finset.sum_add_distrib, htel]
  have hleft : ∑ k ∈ Finset.range n,
      (Real.log (a + (k : ℝ)) + Real.log (a + (k : ℝ) + 1)) / 2 =
      (∑ k ∈ Finset.range n, Real.log (a + (k : ℝ)))
        + (Real.log (a + (n : ℝ)) - Real.log a) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
    ring
  rw [hleft] at hmain
  linarith

/-- The EM identity for the factorial: `log n!` in terms of `log (n+1)` and the remainder. -/
private lemma sum_log_one_eq_factorial (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.log (1 + (k : ℝ)) = Real.log (n.factorial : ℝ) := by
  have hfac : ((n.factorial : ℕ) : ℝ) = ∏ k ∈ Finset.range n, ((k : ℝ) + 1) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [hfac, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    ring
  · intro k _
    positivity

private lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - (n : ℝ)
        + ∑ k ∈ Finset.range n, rem 1 k := by
  rw [← sum_log_one_eq_factorial]
  rw [sum_log_eq (a := 1) (by norm_num) n]
  simp only [Real.log_one, mul_zero, zero_sub]
  ring_nf

/-- The EM identity for the shifted log-sum `∑_{m ≤ n} log (x + m)`. -/
private lemma sum_log_gamma_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Real.log (x + (m : ℝ)) =
      (x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - x * Real.log x - (n : ℝ)
        + Real.log x / 2 + ∑ k ∈ Finset.range n, rem x k := by
  rw [Finset.sum_range_succ]
  rw [sum_log_eq hx n]
  ring

/-- The Euler limit sequence rewritten in terms of the remainders. -/
private lemma logGammaSeq_eq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    Real.BohrMollerup.logGammaSeq x n =
      (x - 1 / 2) * Real.log x
        + ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ))
        - (x + (n : ℝ) + 1 / 2) * Real.log (1 + x / (n : ℝ))
        + (∑ k ∈ Finset.range n, rem 1 k) - (∑ k ∈ Finset.range n, rem x k) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn' : (n : ℝ) ≠ 0 := hn0.ne'
  have h1 : Real.log ((n : ℝ) + 1) = Real.log (n : ℝ) + Real.log (1 + 1 / (n : ℝ)) := by
    rw [show (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) by
      field_simp,
      Real.log_mul hn' (by positivity)]
  have h2 : Real.log (x + (n : ℝ)) = Real.log (n : ℝ) + Real.log (1 + x / (n : ℝ)) := by
    rw [show x + (n : ℝ) = (n : ℝ) * (1 + x / (n : ℝ)) by
      field_simp
      ring,
      Real.log_mul hn' (by positivity)]
  rw [Real.BohrMollerup.logGammaSeq, log_factorial_eq, sum_log_gamma_eq hx n]
  rw [h1, h2]
  try ring

/-- Integrating against a vanishing mean: the remainder can be recentred at `x + k + 1/2`. -/
private lemma rem_shift_eq {x : ℝ} (hx : 0 < x) (k : ℕ) :
    rem x k = ∫ u in (0 : ℝ)..1,
      (u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2)) := by
  have hzero : ∫ u in (0 : ℝ)..1, (u - 1 / 2) = 0 := by
    have hid : IntervalIntegrable (fun u : ℝ => u) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      fun_prop
    change ∫ u in (0 : ℝ)..1, (fun u : ℝ => u) u - (fun _ : ℝ => (1 / 2 : ℝ)) u = 0
    rw [intervalIntegral.integral_sub hid intervalIntegrable_const]
    norm_num
  have hf : IntervalIntegrable (fun u : ℝ => (u - 1 / 2) / (x + (k : ℝ) + u))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu0 : 0 ≤ u := hu.1
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact (by linarith : (0 : ℝ) < x + (k : ℝ) + u).ne'
  have hg : IntervalIntegrable (fun u : ℝ => (u - 1 / 2) / (x + (k : ℝ) + 1 / 2))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      positivity
  have hgval : ∫ u in (0 : ℝ)..1, (u - 1 / 2) / (x + (k : ℝ) + 1 / 2) = 0 := by
    rw [show (fun u : ℝ => (u - 1 / 2) / (x + (k : ℝ) + 1 / 2)) =
        fun u => (1 / (x + (k : ℝ) + 1 / 2)) * (u - 1 / 2) by
      funext u
      ring]
    rw [intervalIntegral.integral_const_mul, hzero, mul_zero]
  have hsub := intervalIntegral.integral_sub hf hg
  rw [hgval, sub_zero] at hsub
  rw [rem, ← hsub]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hden1 : x + (k : ℝ) + u ≠ 0 := by
    have hu0 : 0 ≤ u := hu.1
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact (by linarith : (0 : ℝ) < x + (k : ℝ) + u).ne'
  have hden2 : x + (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp

/-- A uniform bound for the remainder. -/
private lemma abs_rem_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    |rem x k| ≤ (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) := by
  rw [rem_shift_eq hx k]
  have hden : 0 < (x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2) := by positivity
  have hpoint : ∀ u ∈ [[(0 : ℝ), 1]],
      |(u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2))|
        ≤ (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hden1 : 0 < x + (k : ℝ) + u := by positivity
    have hden2 : 0 < x + (k : ℝ) + 1 / 2 := by positivity
    have hdiff : 1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2) =
        (1 / 2 - u) / ((x + (k : ℝ) + u) * (x + (k : ℝ) + 1 / 2)) := by
      field_simp
      ring
    rw [hdiff]
    rw [show (u - 1 / 2) * ((1 / 2 - u) / ((x + (k : ℝ) + u) * (x + (k : ℝ) + 1 / 2)))
        = -((u - 1 / 2) ^ 2) / ((x + (k : ℝ) + u) * (x + (k : ℝ) + 1 / 2)) by ring]
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (mul_pos hden1 hden2)]
    have hsq : (u - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2), hu0, hu1]
    have hden_le : (x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)
        ≤ (x + (k : ℝ) + u) * (x + (k : ℝ) + 1 / 2) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc
      (u - 1 / 2) ^ 2 / ((x + (k : ℝ) + u) * (x + (k : ℝ) + 1 / 2))
          ≤ (1 / 4) / ((x + (k : ℝ) + u) * (x + (k : ℝ) + 1 / 2)) := by
            apply div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) := by
            apply div_le_div_of_nonneg_left (by norm_num) hden hden_le
  have hcont1 : ContinuousOn (fun u : ℝ =>
      |(u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2))|)
      [[(0 : ℝ), 1]] := by
    apply ContinuousOn.abs
    apply ContinuousOn.mul
    · fun_prop
    · apply ContinuousOn.sub
      · apply ContinuousOn.div
        · fun_prop
        · fun_prop
        · intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hu0 : 0 ≤ u := hu.1
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          exact (by linarith : (0 : ℝ) < x + (k : ℝ) + u).ne'
      · fun_prop
  have hInt1 : IntervalIntegrable (fun u : ℝ =>
      |(u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2))|)
      volume 0 1 := hcont1.intervalIntegrable
  have hInt2 : IntervalIntegrable
      (fun _ : ℝ => (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2))) volume 0 1 :=
    intervalIntegrable_const
  have hpointIcc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2))|
        ≤ (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) := by
    intro u hu
    exact hpoint u (by rwa [Set.uIcc_of_le zero_le_one])
  have hInt : |∫ u in (0 : ℝ)..1,
      (u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2))|
      ≤ (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) := by
    calc
      |∫ u in (0 : ℝ)..1,
          (u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2))|
          ≤ ∫ u in (0 : ℝ)..1,
              |(u - 1 / 2) * (1 / (x + (k : ℝ) + u) - 1 / (x + (k : ℝ) + 1 / 2))| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ u in (0 : ℝ)..1,
            (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) :=
            intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
              (by norm_num) hInt1 hInt2 hpointIcc
      _ = (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) := by
            simp
  exact hInt

/-- The factorial remainder converges to `log √(2 * π)`. -/
private lemma tendsto_factorial_rem :
    Tendsto (fun n : ℕ =>
      Real.log (n.factorial : ℝ) - (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ)))
      atTop (𝓝 (Real.log (Real.sqrt (2 * Real.pi)))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have hconst : Tendsto
      (fun n : ℕ => Real.log (Stirling.stirlingSeq n) + 1 / 2 * Real.log 2) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi) + 1 / 2 * Real.log 2)) :=
    hlog.add tendsto_const_nhds
  have hval : Real.log (Real.sqrt Real.pi) + 1 / 2 * Real.log 2 =
      Real.log (Real.sqrt (2 * Real.pi)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_sqrt (by norm_num)]
    ring
  rw [hval] at hconst
  refine hconst.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num) hn0,
    Real.log_div hn0 (Real.exp_ne_zero 1), Real.log_exp]
  ring

/-- The first correction term tends to `1`. -/
private lemma tendsto_shift_one :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 1) :=
    (Real.tendsto_mul_log_one_add_div_atTop 1).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa only [Real.log_one] using harg.log one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (1 / 2) * Real.log (1 + 1 / (n : ℝ))) atTop
      (𝓝 ((1 / 2) * 0)) :=
    Tendsto.const_mul (1 / 2) hzero
  have h3 := h1.add h2
  have hval : (1 : ℝ) + 1 / 2 * 0 = 1 := by norm_num
  rw [hval] at h3
  refine h3.congr' (Filter.Eventually.of_forall fun n => ?_)
  ring

/-- The second correction term tends to `x`. -/
private lemma tendsto_shift_x (x : ℝ) :
    Tendsto (fun n : ℕ => (x + (n : ℝ) + 1 / 2) * Real.log (1 + x / (n : ℝ))) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + x / (n : ℝ))) atTop (𝓝 x) :=
    (Real.tendsto_mul_log_one_add_div_atTop x).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ => Real.log (1 + x / (n : ℝ))) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => (1 : ℝ) + x / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat x)
    simpa only [Real.log_one] using harg.log one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (x + 1 / 2) * Real.log (1 + x / (n : ℝ))) atTop
      (𝓝 ((x + 1 / 2) * 0)) :=
    Tendsto.const_mul (x + 1 / 2) hzero
  have h3 : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.log (1 + x / (n : ℝ))
        + (x + 1 / 2) * Real.log (1 + x / (n : ℝ))) atTop (𝓝 (x + (x + 1 / 2) * 0)) :=
    h1.add h2
  have hval : x + (x + 1 / 2) * 0 = x := by ring
  rw [hval] at h3
  refine h3.congr' (Filter.Eventually.of_forall fun n => ?_)
  ring

/-- The remainders at `a = 1` sum to `log √(2 * π) - 1`. -/
private lemma tendsto_rem_one :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, rem 1 k) atTop
      (𝓝 (Real.log (Real.sqrt (2 * Real.pi)) - 1)) := by
  have hlim : Tendsto (fun n : ℕ =>
      (Real.log (n.factorial : ℝ) - (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ)))
        - ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ))) atTop
      (𝓝 (Real.log (Real.sqrt (2 * Real.pi)) - 1)) :=
    tendsto_factorial_rem.sub tendsto_shift_one
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hlog : Real.log ((n : ℝ) + 1) = Real.log (n : ℝ) + Real.log (1 + 1 / (n : ℝ)) := by
    rw [show (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) by
      field_simp, Real.log_mul hn0 (by positivity)]
  rw [log_factorial_eq, hlog]
  ring

/-- The partial sums of the remainder form a convergent series. -/
private lemma summable_rem {x : ℝ} (hx : 0 < x) : Summable (fun k : ℕ => rem x k) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have hg : Summable (fun k : ℕ => (1 / 4) * (1 / (k : ℝ) ^ 2)) := hbase.mul_left (1 / 4)
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  rw [Real.norm_eq_abs]
  have hkey : ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2))⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)
      (by nlinarith [sq_nonneg (x + (k : ℝ)), hx, hk1])
  calc |rem x k| ≤ (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) := abs_rem_le hx k
    _ = (1 / 4) * ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2))⁻¹ := rfl
    _ ≤ (1 / 4) * ((k : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hkey (by norm_num)
    _ = (1 / 4) * (1 / (k : ℝ) ^ 2) := by simp

/-- The series of remainders converges to its sum. -/
private lemma tendsto_rem_sum {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, rem x k) atTop (𝓝 (∑' k, rem x k)) :=
  (summable_rem hx).hasSum.tendsto_sum_nat

/-- The partial sums are uniformly bounded by `1/(2x)`. -/
private lemma abs_sum_rem_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |∑ k ∈ Finset.range n, rem x k| ≤ 1 / (2 * x) := by
  have hterm : ∀ k : ℕ, (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2))
      ≤ (1 / 2) * (1 / (x + (k : ℝ)) - 1 / (x + (k : ℝ) + 1)) := by
    intro k
    have hy : 0 < x + (k : ℝ) := by positivity
    have hB : 0 < (x + (k : ℝ)) * (x + (k : ℝ) + 1) := by positivity
    have hA : 0 < (x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2) := by positivity
    have hsplit : (1 : ℝ) / (x + (k : ℝ)) - 1 / (x + (k : ℝ) + 1)
        = 1 / ((x + (k : ℝ)) * (x + (k : ℝ) + 1)) := by
      field_simp
      ring
    have hhalf : (1 / 2) * (1 / ((x + (k : ℝ)) * (x + (k : ℝ) + 1)))
        = (1 / 2) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1)) := by
      rw [mul_one_div]
    rw [hsplit, hhalf]
    rw [div_le_div_iff₀ hA hB]
    nlinarith [sq_nonneg (x + (k : ℝ)), hy]
  have htel : ∑ k ∈ Finset.range n, (1 / 2) * (1 / (x + (k : ℝ)) - 1 / (x + (k : ℝ) + 1))
      = (1 / 2) * (1 / x - 1 / (x + (n : ℝ))) := by
    rw [← Finset.mul_sum]
    congr 1
    have h := Finset.sum_range_sub (fun k : ℕ => -(1 / (x + (k : ℝ)))) n
    simp only [Nat.cast_zero, add_zero] at h
    have h' : ∑ i ∈ Finset.range n,
        (-(1 / (x + ((i + 1 : ℕ) : ℝ))) - -(1 / (x + (i : ℝ))))
          = ∑ i ∈ Finset.range n, (1 / (x + (i : ℝ)) - 1 / (x + (i : ℝ) + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    rw [← h', h]
    ring
  calc |∑ k ∈ Finset.range n, rem x k| ≤ ∑ k ∈ Finset.range n, |rem x k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (1 / 4) / ((x + (k : ℝ)) * (x + (k : ℝ) + 1 / 2)) :=
        Finset.sum_le_sum fun k _ => abs_rem_le hx k
    _ ≤ ∑ k ∈ Finset.range n,
          (1 / 2) * (1 / (x + (k : ℝ)) - 1 / (x + (k : ℝ) + 1)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (1 / 2) * (1 / x - 1 / (x + (n : ℝ))) := htel
    _ ≤ 1 / (2 * x) := by
        have hpos : 0 < 1 / (x + (n : ℝ)) := by positivity
        calc (1 / 2) * (1 / x - 1 / (x + (n : ℝ))) ≤ (1 / 2) * (1 / x) :=
              mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
          _ = 1 / (2 * x) := by field_simp

/-- The full series of remainders is bounded by `1/(2x)`. -/
private lemma abs_tsum_rem_le {x : ℝ} (hx : 0 < x) : |∑' k, rem x k| ≤ 1 / (2 * x) := by
  have hlim : Tendsto (fun n : ℕ => |∑ k ∈ Finset.range n, rem x k|) atTop
      (𝓝 |∑' k, rem x k|) := (tendsto_rem_sum hx).abs
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (Filter.Eventually.of_forall fun n => abs_sum_rem_le hx n)

/-- The logarithmic Stirling formula, with the remainder series. -/
private lemma log_gamma_eq {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma x) =
      (x - 1 / 2) * Real.log x - x + Real.log (Real.sqrt (2 * Real.pi)) - ∑' k, rem x k := by
  have hlim : Tendsto (fun n : ℕ =>
      (x - 1 / 2) * Real.log x + ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ))
        - (x + (n : ℝ) + 1 / 2) * Real.log (1 + x / (n : ℝ))
        + (∑ k ∈ Finset.range n, rem 1 k) - (∑ k ∈ Finset.range n, rem x k)) atTop
      (𝓝 (((x - 1 / 2) * Real.log x + 1 - x
        + (Real.log (Real.sqrt (2 * Real.pi)) - 1)) - ∑' k, rem x k)) := by
    have h0 : Tendsto (fun n : ℕ =>
        (x - 1 / 2) * Real.log x + ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ))
          - (x + (n : ℝ) + 1 / 2) * Real.log (1 + x / (n : ℝ))) atTop
        (𝓝 ((x - 1 / 2) * Real.log x + 1 - x)) := by
      have hc : Tendsto (fun _ : ℕ => (x - 1 / 2) * Real.log x) atTop
          (𝓝 ((x - 1 / 2) * Real.log x)) := tendsto_const_nhds
      have := (hc.add tendsto_shift_one).sub (tendsto_shift_x x)
      simpa using this
    have := (h0.add tendsto_rem_one).sub (tendsto_rem_sum hx)
    simpa using this
  have hlim1 : Tendsto (fun n : ℕ =>
      (x - 1 / 2) * Real.log x + ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ))
        - (x + (n : ℝ) + 1 / 2) * Real.log (1 + x / (n : ℝ))
        + (∑ k ∈ Finset.range n, rem 1 k) - (∑ k ∈ Finset.range n, rem x k)) atTop
      (𝓝 (Real.log (Real.Gamma x))) := by
    refine (Real.BohrMollerup.tendsto_log_gamma hx).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact logGammaSeq_eq hx hn
  have hkey := tendsto_nhds_unique hlim1 hlim
  rw [hkey]
  ring

theorem log_gamma_asymptotic :
    (fun x : ℝ =>
      Real.log (Real.Gamma x) -
        ((x - 1 / 2) * Real.log x - x + Real.log (Real.sqrt (2 * Real.pi))))
      =O[atTop] (fun x : ℝ => 1 / x) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hval : Real.log (Real.Gamma x) -
      ((x - 1 / 2) * Real.log x - x + Real.log (Real.sqrt (2 * Real.pi)))
      = -(∑' k, rem x k) := by
    rw [log_gamma_eq hx]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hval, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / x), one_mul]
  calc |∑' k, rem x k| ≤ 1 / (2 * x) := abs_tsum_rem_le hx
    _ ≤ 1 / x := by
        apply one_div_le_one_div_of_le hx
        linarith

end AppliedAnalysis.Laplace
