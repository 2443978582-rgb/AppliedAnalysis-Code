/-
  GA3: the asymptotic behaviour of quotients of Gamma values.

  The proof divides the Stirling approximation `gamma_stirling_equivalent` (GA1) at `x + a`
  and `x + b`, and compares the quotient of the main terms with `x ^ (a - b)` using the
  logarithmic form of the error estimate `log_gamma_asymptotic` (GA2).  All auxiliary lemmas
  are `private`; the only public declaration is `gamma_ratio_asymptotic`.
-/
import AppliedAnalysis.AsymptoticExpansions.GammaAsymptotics.StirlingGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

noncomputable section

namespace AppliedAnalysis.Laplace

open Filter Asymptotics
open scoped Asymptotics Topology Real

/-- The main term of the logarithmic Stirling formula. -/
private noncomputable def logMain (x : ℝ) : ℝ :=
  (x - 1 / 2) * Real.log x - x + Real.log (Real.sqrt (2 * Real.pi))

/-- The algebraic part of the logarithmic quotient. -/
private noncomputable def ratioMain (a b x : ℝ) : ℝ :=
  (x + a - 1 / 2) * Real.log (x + a) - (x + b - 1 / 2) * Real.log (x + b)
    - (a - b) * Real.log x - (a - b)

private lemma tendsto_const_div_atTop_zero (c : ℝ) :
    Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c
  simpa [div_eq_mul_inv] using h

/-- `(x + c) * log (1 + c/x)` tends to `c`. -/
private lemma tendsto_shift_mul_log (c : ℝ) :
    Tendsto (fun x : ℝ => (x + c) * Real.log (1 + c / x)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.log (1 + c / x)) atTop (𝓝 c) :=
    Real.tendsto_mul_log_one_add_div_atTop c
  have hzero : Tendsto (fun x : ℝ => Real.log (1 + c / x)) atTop (𝓝 0) := by
    have harg : Tendsto (fun x : ℝ => (1 : ℝ) + c / x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_zero c)
    simpa only [Real.log_one] using harg.log one_ne_zero
  have h2 : Tendsto (fun x : ℝ => c * Real.log (1 + c / x)) atTop (𝓝 (c * 0)) :=
    Tendsto.const_mul c hzero
  have h3 := h1.add h2
  have hval : c + c * 0 = c := by ring
  rw [hval] at h3
  refine h3.congr' (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- The difference of the shifted logarithms vanishes. -/
private lemma tendsto_log_shift_diff (a b : ℝ) :
    Tendsto (fun x : ℝ => Real.log (x + a) - Real.log (x + b)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => (a - b) / (x + b)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_zero (a - b)).comp
      (tendsto_atTop_add_const_right atTop b tendsto_id)
  have harg : Tendsto (fun x : ℝ => (1 : ℝ) + (a - b) / (x + b)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hlim : Tendsto (fun x : ℝ => Real.log (1 + (a - b) / (x + b))) atTop (𝓝 0) := by
    simpa only [Real.log_one] using harg.log one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max (-a) (-b))] with x hx
  have hxa : 0 < x + a := by
    have h1 : -a < x := lt_of_le_of_lt (le_max_left _ _) hx
    linarith
  have hxb : 0 < x + b := by
    have h1 : -b < x := lt_of_le_of_lt (le_max_right _ _) hx
    linarith
  have hdiv : (1 : ℝ) + (a - b) / (x + b) = (x + a) / (x + b) := by
    field_simp
    ring
  rw [hdiv, Real.log_div hxa.ne' hxb.ne']

/-- The leading part of the quotient tends to `a - b`. -/
private lemma tendsto_main_diff (a b : ℝ) :
    Tendsto (fun x : ℝ => (x + a) * Real.log (x + a) - (x + b) * Real.log (x + b)
      - (a - b) * Real.log x) atTop (𝓝 (a - b)) := by
  have h := (tendsto_shift_mul_log a).sub (tendsto_shift_mul_log b)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (max (-a) (-b)))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left 0 (max (-a) (-b))) hx
  have hxa : 0 < x + a := by
    have h1 : -a ≤ max 0 (max (-a) (-b)) :=
      le_trans (le_max_left (-a) (-b)) (le_max_right 0 (max (-a) (-b)))
    linarith
  have hxb : 0 < x + b := by
    have h1 : -b ≤ max 0 (max (-a) (-b)) :=
      le_trans (le_max_right (-a) (-b)) (le_max_right 0 (max (-a) (-b)))
    linarith
  have hpa : 0 < 1 + a / x := by
    have h' : (1 : ℝ) + a / x = (x + a) / x := by
      field_simp
    rw [h']
    positivity
  have hpb : 0 < 1 + b / x := by
    have h' : (1 : ℝ) + b / x = (x + b) / x := by
      field_simp
    rw [h']
    positivity
  have h1 : Real.log (x + a) = Real.log x + Real.log (1 + a / x) := by
    rw [show x + a = x * (1 + a / x) by field_simp, Real.log_mul hx0.ne' hpa.ne']
  have h2 : Real.log (x + b) = Real.log x + Real.log (1 + b / x) := by
    rw [show x + b = x * (1 + b / x) by field_simp, Real.log_mul hx0.ne' hpb.ne']
  rw [h1, h2]
  ring

/-- The algebraic part of the logarithmic quotient vanishes. -/
private lemma tendsto_ratioMain (a b : ℝ) :
    Tendsto (fun x : ℝ => ratioMain a b x) atTop (𝓝 0) := by
  have hA := tendsto_main_diff a b
  have hl : Tendsto (fun x : ℝ => (1 / 2) * (Real.log (x + a) - Real.log (x + b)))
      atTop (𝓝 ((1 / 2) * 0)) :=
    (tendsto_log_shift_diff a b).const_mul (1 / 2)
  have h1 : Tendsto (fun x : ℝ =>
      ((x + a) * Real.log (x + a) - (x + b) * Real.log (x + b) - (a - b) * Real.log x)
        - (1 / 2) * (Real.log (x + a) - Real.log (x + b))) atTop
      (𝓝 ((a - b) - (1 / 2) * 0)) := hA.sub hl
  have hc : Tendsto (fun _ : ℝ => (a - b)) atTop (𝓝 (a - b)) := tendsto_const_nhds
  have h2 := h1.sub hc
  have hval : ((a - b) - 1 / 2 * 0) - (a - b) = 0 := by ring
  rw [hval] at h2
  refine h2.congr' (Filter.Eventually.of_forall fun x => ?_)
  simp only [ratioMain]
  ring

/-- The logarithmic Gamma error vanishes. -/
private lemma tendsto_log_error :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma x) - logMain x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log (Real.Gamma x) -
      ((x - 1 / 2) * Real.log x - x + Real.log (Real.sqrt (2 * Real.pi)))) atTop (𝓝 0) := by
    refine log_gamma_asymptotic.trans_tendsto ?_
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa [logMain] using h

/-- The shifted logarithmic Gamma error vanishes. -/
private lemma tendsto_log_error_shift (c : ℝ) :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma (x + c)) - logMain (x + c)) atTop (𝓝 0) :=
  tendsto_log_error.comp (tendsto_atTop_add_const_right atTop c tendsto_id)

theorem gamma_ratio_asymptotic (a b : ℝ) :
    (fun x : ℝ => Real.Gamma (x + a) / Real.Gamma (x + b)) ~[atTop]
      (fun x : ℝ => x ^ (a - b)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (Real.rpow_pos_of_pos hx _).ne')]
  have hera := tendsto_log_error_shift a
  have herb := tendsto_log_error_shift b
  have hsum : Tendsto (fun x : ℝ => ratioMain a b x +
      ((Real.log (Real.Gamma (x + a)) - logMain (x + a))
        - (Real.log (Real.Gamma (x + b)) - logMain (x + b)))) atTop (𝓝 0) := by
    have h := (tendsto_ratioMain a b).add (hera.sub herb)
    simpa using h
  have hexp : Tendsto (fun x : ℝ => Real.exp (ratioMain a b x +
      ((Real.log (Real.Gamma (x + a)) - logMain (x + a))
        - (Real.log (Real.Gamma (x + b)) - logMain (x + b))))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hsum
    rw [Real.exp_zero] at h
    exact h
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (max (-a) (-b)))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left 0 (max (-a) (-b))) hx
  have hxa : 0 < x + a := by
    have h1 : -a ≤ max 0 (max (-a) (-b)) :=
      le_trans (le_max_left (-a) (-b)) (le_max_right 0 (max (-a) (-b)))
    linarith
  have hxb : 0 < x + b := by
    have h1 : -b ≤ max 0 (max (-a) (-b)) :=
      le_trans (le_max_right (-a) (-b)) (le_max_right 0 (max (-a) (-b)))
    linarith
  have hga : 0 < Real.Gamma (x + a) := Real.Gamma_pos_of_pos hxa
  have hgb : 0 < Real.Gamma (x + b) := Real.Gamma_pos_of_pos hxb
  have hA : Real.Gamma (x + a) = Real.exp (logMain (x + a) +
      (Real.log (Real.Gamma (x + a)) - logMain (x + a))) := by
    rw [add_sub_cancel, Real.exp_log hga]
  have hB : Real.Gamma (x + b) = Real.exp (logMain (x + b) +
      (Real.log (Real.Gamma (x + b)) - logMain (x + b))) := by
    rw [add_sub_cancel, Real.exp_log hgb]
  show Real.exp (ratioMain a b x +
      ((Real.log (Real.Gamma (x + a)) - logMain (x + a))
        - (Real.log (Real.Gamma (x + b)) - logMain (x + b)))) =
    Real.Gamma (x + a) / Real.Gamma (x + b) / x ^ (a - b)
  rw [hA, hB, Real.rpow_def_of_pos hx0, ← Real.exp_sub, ← Real.exp_sub]
  simp only [Real.log_exp]
  congr 1
  simp only [ratioMain, logMain]
  ring

end AppliedAnalysis.Laplace
