import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter
open scoped Topology

/-! ## SP1 The explicit solution of the model problem -/

/-- Explicit solution of `ε y'' + y' = 1` on `(0,1)` with `y 0 = y 1 = 0`. -/
noncomputable def singularPerturbationSolution (eps : ℝ) (t : ℝ) : ℝ :=
  t - (1 - Real.exp (-(t / eps))) / (1 - Real.exp (-(1 / eps)))

theorem singularPerturbationSolution_solves {eps : ℝ} (heps : 0 < eps) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        eps * iteratedDeriv 2 (singularPerturbationSolution eps) t
          + deriv (singularPerturbationSolution eps) t = 1) ∧
      singularPerturbationSolution eps 0 = 0 ∧
      singularPerturbationSolution eps 1 = 0 := by
  have heps0 : eps ≠ 0 := ne_of_gt heps
  set D : ℝ := 1 - Real.exp (-(1 / eps)) with hDdef
  have harg : (0 : ℝ) < 1 / eps := by positivity
  have hexp_lt : Real.exp (-(1 / eps)) < 1 := by
    have h : Real.exp (-(1 / eps)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa using h
  have hDpos : 0 < D := by rw [hDdef]; linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hfun : singularPerturbationSolution eps
      = fun s : ℝ => s - (1 - Real.exp (-(s / eps))) / D := by
    funext s
    simp only [singularPerturbationSolution, hDdef]
  have hexp_has : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(s / eps)))
      (Real.exp (-(t / eps)) * (-(1 / eps))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s / eps) (1 / eps) t := (hasDerivAt_id t).div_const eps
    exact h1.neg.exp
  have hy_has : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s - (1 - Real.exp (-(s / eps))) / D)
      (1 - (Real.exp (-(t / eps)) / eps) / D) t := by
    intro t
    have hbase : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(s / eps)))
        (0 - Real.exp (-(t / eps)) * (-(1 / eps))) t :=
      (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub (hexp_has t)
    have hnum : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(s / eps)))
        (-(Real.exp (-(t / eps)) * (-(1 / eps)))) t :=
      hbase.congr_deriv (by ring)
    have hq : HasDerivAt (fun s : ℝ => (1 - Real.exp (-(s / eps))) / D)
        (-(Real.exp (-(t / eps)) * (-(1 / eps))) / D) t := hnum.div_const D
    have h := (hasDerivAt_id t).sub hq
    exact h.congr_deriv (by field_simp)
  have hderiv_eq : ∀ t : ℝ, deriv (singularPerturbationSolution eps) t
      = 1 - (Real.exp (-(t / eps)) / eps) / D := by
    intro t
    rw [hfun]
    exact (hy_has t).deriv
  have hsecond_has : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - (Real.exp (-(s / eps)) / eps) / D)
      (-((Real.exp (-(t / eps)) * (-(1 / eps))) / eps) / D) t := by
    intro t
    have hg0 : HasDerivAt (fun s : ℝ => Real.exp (-(s / eps)) / eps)
        (Real.exp (-(t / eps)) * (-(1 / eps)) / eps) t := (hexp_has t).div_const eps
    have hq : HasDerivAt (fun s : ℝ => (Real.exp (-(s / eps)) / eps) / D)
        ((Real.exp (-(t / eps)) * (-(1 / eps)) / eps) / D) t := hg0.div_const D
    have hbase : HasDerivAt (fun s : ℝ => 1 - (Real.exp (-(s / eps)) / eps) / D)
        (0 - (Real.exp (-(t / eps)) * (-(1 / eps)) / eps) / D) t :=
      (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub hq
    exact hbase.congr_deriv (by ring)
  have hsecond : ∀ t : ℝ, deriv (deriv (singularPerturbationSolution eps)) t
      = Real.exp (-(t / eps)) / (eps ^ 2 * D) := by
    intro t
    have hev : deriv (singularPerturbationSolution eps)
        =ᶠ[𝓝 t] fun s : ℝ => 1 - (Real.exp (-(s / eps)) / eps) / D := by
      filter_upwards with s
      exact hderiv_eq s
    have hd := (hsecond_has t).congr_of_eventuallyEq hev
    rw [hd.deriv]
    field_simp
  have hiter : ∀ t : ℝ, iteratedDeriv 2 (singularPerturbationSolution eps) t
      = Real.exp (-(t / eps)) / (eps ^ 2 * D) := by
    intro t
    have h : iteratedDeriv 2 (singularPerturbationSolution eps)
        = deriv (deriv (singularPerturbationSolution eps)) := by
      have h1 := iteratedDeriv_succ (f := singularPerturbationSolution eps) (n := 1)
      rw [iteratedDeriv_one] at h1
      simpa using h1
    rw [h, hsecond t]
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    rw [hiter t, hderiv_eq t]
    field_simp
    ring
  · change (0 : ℝ) - (1 - Real.exp (-((0 : ℝ) / eps))) / D = 0
    simp
  · change (1 : ℝ) - (1 - Real.exp (-((1 : ℝ) / eps))) / D = 0
    rw [← hDdef, div_self hDne]
    ring

end AppliedAnalysis.Laplace
