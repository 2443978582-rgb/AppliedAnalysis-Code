import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Order.Interval.Set.OrdConnected

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter
open scoped Topology

/-! ## ODE1 Uniqueness for the linear first-order IVP -/

/-- Uniqueness for `y' = a y + b` on a connected open set: the Wronskian
`t ↦ (y - z) t · exp (-∫_{t₀}^{t} a)` is constant and vanishes at `t₀`. -/
theorem linear_ode_unique {a b : ℝ → ℝ} {I : Set ℝ} {t₀ y₀ : ℝ}
    (hI : IsOpen I) (hIconn : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (ha : ContinuousOn a I) (_hb : ContinuousOn b I)
    {y z : ℝ → ℝ}
    (hy : ∀ t ∈ I, HasDerivAt y (a t * y t + b t) t) (hy₀ : y t₀ = y₀)
    (hz : ∀ t ∈ I, HasDerivAt z (a t * z t + b t) t) (hz₀ : z t₀ = y₀) :
    ∀ t ∈ I, y t = z t := by
  intro t ht
  set w : ℝ → ℝ := y - z with hw
  set A : ℝ → ℝ := fun u => ∫ v in t₀..u, a v with hA
  set F : ℝ → ℝ := w * fun u => Real.exp (-(A u)) with hF
  have hseg : Set.uIcc t₀ t ⊆ I := hIconn.uIcc_subset ht₀ ht
  have hAderiv : ∀ s ∈ I, HasDerivAt A (a s) s := by
    intro s hs
    have hsI : I ∈ 𝓝 s := hI.mem_nhds hs
    have hca : ContinuousAt a s := ha.continuousAt hsI
    have hint : IntervalIntegrable a volume t₀ s :=
      (ha.mono (hIconn.uIcc_subset ht₀ hs)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter a (𝓝 s) volume :=
      (ContinuousOn.stronglyMeasurableAtFilter (s := I) hI ha) s hs
    simp only [hA]
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  have hFderiv : ∀ s ∈ I, HasDerivAt F 0 s := by
    intro s hs
    have hw' : HasDerivAt w (a s * w s) s := by
      have h := (hy s hs).sub (hz s hs)
      have hderiv : a s * y s + b s - (a s * z s + b s) = a s * w s := by
        simp only [hw, Pi.sub_apply]
        ring
      rw [hderiv] at h
      simpa only [hw] using h
    have hexp' : HasDerivAt (fun u => Real.exp (-(A u))) (Real.exp (-(A s)) * -(a s)) s :=
      (hAderiv s hs).neg.exp
    have h := hw'.mul hexp'
    have hderiv : a s * w s * Real.exp (-(A s)) + w s * (Real.exp (-(A s)) * -(a s)) = 0 := by
      ring
    rw [hderiv] at h
    simpa only [hF] using h
  have hzero : F t = F t₀ := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun _ => (0 : ℝ))
      (fun s hs => hFderiv s (hseg hs)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hsub
    exact sub_eq_zero.mp hsub.symm
  have hFt₀ : F t₀ = 0 := by
    simp only [hF, hw, hA, Pi.mul_apply, Pi.sub_apply]
    simp [hy₀, hz₀]
  have hwt : w t = 0 := by
    have hFt : F t = 0 := hzero.trans hFt₀
    simp only [hF, Pi.mul_apply] at hFt
    exact (mul_eq_zero.mp hFt).resolve_right (Real.exp_ne_zero _)
  have hfin : y t = z t := by
    rw [hw] at hwt
    simpa only [Pi.sub_apply, sub_eq_zero] using hwt
  exact hfin

end AppliedAnalysis.Laplace