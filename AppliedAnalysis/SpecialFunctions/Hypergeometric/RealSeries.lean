import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace AppliedAnalysis.Laplace

open scoped Topology Nat

/-- On the real line, Mathlib's `₂F₁` is the usual power series
`∑ (a)_n (b)_n / ((c)_n n!) x^n`.  The disc condition `|x| < 1` is stated for parity with the
classical formulation; the identity itself holds for every real `x` because Mathlib's
`ordinaryHypergeometric` is defined as the sum of its (formal) Taylor series. -/
theorem real_ordinaryHypergeometric_eq_tsum (a b c x : ℝ) (_hx : |x| < 1) :
    ordinaryHypergeometric (𝔸 := ℝ) a b c x =
      ∑' n : ℕ,
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          ((ascPochhammer ℝ n).eval c)⁻¹) * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]

end AppliedAnalysis.Laplace
