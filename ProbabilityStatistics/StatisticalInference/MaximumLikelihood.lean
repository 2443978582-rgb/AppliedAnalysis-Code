import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

noncomputable section

open Filter

namespace MathWorld.Laplace

/-! ## SI3 Maximum likelihood -/

/-- The log-likelihood of the parameter `θ` at the observation `x`. -/
def logLikelihood {Θ 𝓧 : Type*} (f : Θ → 𝓧 → ℝ) (x : 𝓧) (θ : Θ) : ℝ :=
  Real.log (f θ x)

/-- `θ` maximises the criterion `L` on the constraint set `K`. -/
def IsMLEOn {Θ : Type*} (L : Θ → ℝ) (K : Set Θ) (θ : Θ) : Prop :=
  θ ∈ K ∧ ∀ θ' ∈ K, L θ' ≤ L θ

/-- On a nonempty compact constraint set a continuous criterion attains its maximum. -/
theorem exists_mle {Θ : Type*} [TopologicalSpace Θ] (L : Θ → ℝ) {K : Set Θ}
    (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K) :
    ∃ θ ∈ K, IsMLEOn L K θ := by
  obtain ⟨θ, hθK, hmax⟩ := hK.exists_isMaxOn hne hL
  refine ⟨θ, hθK, hθK, ?_⟩
  intro θ' hθ'
  exact (eventually_principal.1 hmax) θ' hθ'

end MathWorld.Laplace
