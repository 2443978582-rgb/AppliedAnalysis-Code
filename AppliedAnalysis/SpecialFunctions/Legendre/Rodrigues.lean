import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

namespace AppliedAnalysis.Laplace

open Polynomial

/-! ## LEG1 Rodrigues definition and degree -/

/-- Legendre polynomial of order `n`, in Rodrigues form:
`P_n = (2^n n!)⁻¹ · (d/dx)^n (x² - 1)^n`. -/
noncomputable def legendrePoly (n : ℕ) : ℝ[X] :=
  Polynomial.C ((2 ^ n * n.factorial : ℝ)⁻¹) *
    (Polynomial.derivative^[n]) ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)

/-- The `m`-th coefficient of the `k`-th iterated derivative, in closed form. -/
theorem coeff_iterate_derivative (q : ℝ[X]) (k m : ℕ) :
    (Polynomial.derivative^[k] q).coeff m =
      ((m + k).factorial : ℝ) / (m.factorial : ℝ) * q.coeff (m + k) := by
  induction k generalizing m with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (m + 1)]
    have hidx : m + 1 + k = m + (k + 1) := by omega
    rw [hidx]
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmm : (m.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp

/-- The degree of `P_n` is `n`. -/
theorem legendrePoly_natDegree (n : ℕ) : (legendrePoly n).natDegree = n := by
  rw [legendrePoly]
  have hmono : ((Polynomial.X ^ 2 - 1 : ℝ[X])).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℝ) (by norm_num : (2 : ℕ) ≠ 0)
  have hp : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).Monic := hmono.pow n
  have hdeg : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).natDegree = 2 * n := by
    rw [hmono.natDegree_pow]
    have h2 : ((Polynomial.X ^ 2 - 1 : ℝ[X])).natDegree = 2 := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (r := (1 : ℝ))
    rw [h2]
    ring
  have htop : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n).coeff (2 * n) = 1 := by
    have h := hp.coeff_natDegree
    rwa [hdeg] at h
  have hq_ne : (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).coeff n ≠ 0 := by
    rw [coeff_iterate_derivative]
    have hidx : n + n = 2 * n := by omega
    rw [hidx, htop, mul_one]
    refine div_ne_zero ?_ ?_
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdeg_q : (Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).natDegree = n := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hq_ne)
    have h := Polynomial.natDegree_iterate_derivative ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) n
    rw [hdeg] at h
    have hsub : 2 * n - n = n := by omega
    rwa [hsub] at h
  refine (Polynomial.natDegree_C_mul
    (p := Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)) ?_).trans hdeg_q
  exact inv_ne_zero <| mul_ne_zero (pow_ne_zero n (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

end AppliedAnalysis.Laplace