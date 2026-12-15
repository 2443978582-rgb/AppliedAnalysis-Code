import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic

noncomputable section

namespace AppliedAnalysis.Laplace

open scoped Topology
open Filter

/-! ## BES1 Series definition and convergence -/

/-- Integer-order Bessel function of the first kind:
`J_n(x) = ∑_k (-1)^k / (k! (k+n)!) (x/2)^(2k+n)`. -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + n).factorial : ℝ))) *
    (x / 2) ^ (2 * k + n)

/-- The defining series of `besselJ n` converges for every real `x`. -/
theorem besselJ_summable (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ =>
      ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + n).factorial : ℝ))) *
        (x / 2) ^ (2 * k + n)) := by
  have hg : Summable
      (fun k : ℕ => (|x| / 2) ^ n * ((x ^ 2 / 4) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (x ^ 2 / 4)).mul_left ((|x| / 2) ^ n)
  refine Summable.of_norm_bounded
    (g := fun k : ℕ => (|x| / 2) ^ n * ((x ^ 2 / 4) ^ k / (k.factorial : ℝ))) hg ?_
  intro k
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (k.factorial : ℝ) * ((k + n).factorial : ℝ) := by positivity
  have hnorm_coeff :
      ‖((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + n).factorial : ℝ)))‖
        = 1 / ((k.factorial : ℝ) * ((k + n).factorial : ℝ)) := by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos]
  have hnorm_pow : ‖(x / 2 : ℝ) ^ (2 * k + n)‖ = (|x| / 2) ^ (2 * k + n) := by
    rw [Real.norm_eq_abs, abs_pow, abs_div, abs_two]
  have hpow_split : (|x| / 2 : ℝ) ^ (2 * k + n) = (|x| / 2) ^ n * (x ^ 2 / 4) ^ k := by
    rw [pow_add, pow_mul]
    have hsq : (|x| / 2) ^ 2 = x ^ 2 / 4 := by
      rw [div_pow, sq_abs]
      norm_num
    rw [hsq, mul_comm]
  have hcoeff_le :
      1 / ((k.factorial : ℝ) * ((k + n).factorial : ℝ)) ≤ 1 / (k.factorial : ℝ) := by
    refine one_div_le_one_div_of_le hk_pos ?_
    have hge : (1 : ℝ) ≤ ((k + n).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + n))
    nlinarith [hk_pos.le]
  rw [norm_mul, hnorm_coeff, hnorm_pow, hpow_split]
  have hnonneg : (0 : ℝ) ≤ (|x| / 2) ^ n * (x ^ 2 / 4) ^ k := by positivity
  calc
    1 / ((k.factorial : ℝ) * ((k + n).factorial : ℝ)) * ((|x| / 2) ^ n * (x ^ 2 / 4) ^ k)
        ≤ 1 / (k.factorial : ℝ) * ((|x| / 2) ^ n * (x ^ 2 / 4) ^ k) := by
          exact mul_le_mul_of_nonneg_right hcoeff_le hnonneg
    _ = (|x| / 2) ^ n * ((x ^ 2 / 4) ^ k / (k.factorial : ℝ)) := by
          field_simp

end AppliedAnalysis.Laplace