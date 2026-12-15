import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Asymptotics Topology Interval BigOperators

/-! ## TR1 Taylor's theorem with Lagrange remainder -/

/-- Taylor's theorem with the Lagrange form of the remainder, written with the explicit Taylor
sum `∑_{k ≤ n} f^{(k)}(x₀) (x - x₀)^k / k!`. -/
theorem taylor_remainder_lagrange {f : ℝ → ℝ} {n : ℕ} {x₀ x : ℝ} (hx : x₀ < x)
    (hf : ContDiff ℝ (n + 1) f) :
    ∃ ξ ∈ Set.Ioo x₀ x,
      f x = (∑ k ∈ Finset.range (n + 1),
          iteratedDeriv k f x₀ * (x - x₀) ^ k / (k.factorial : ℝ))
        + iteratedDeriv (n + 1) f ξ * (x - x₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hne : x₀ ≠ x := ne_of_lt hx
  obtain ⟨ξ, hξmem, hξ⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hne hf.contDiffOn
  have hξIoo : ξ ∈ Set.Ioo x₀ x := by
    simpa only [Set.uIoo_of_le hx.le] using hξmem
  refine ⟨ξ, hξIoo, ?_⟩
  have hsum : taylorWithinEval f n (Set.uIcc x₀ x) x₀ x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f x₀ * (x - x₀) ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hf.contDiffAt.of_le ?_) Set.left_mem_uIcc]
    · simp only [smul_eq_mul]
      ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast Nat.le_trans hk' (Nat.le_succ n)
  rw [hsum] at hξ
  linarith

end AppliedAnalysis.Laplace