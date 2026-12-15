import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

namespace AppliedAnalysis.Laplace

open MeasureTheory Filter Set
open scoped Asymptotics Topology Interval

/-! ## A7 Leading term of the Laplace method at a boundary point -/

private theorem uIoo_abs_sub_lt {s t x' : ℝ} (hne : s ≠ t) (hx : x' ∈ uIoo s t) :
    |x' - s| < |t - s| := by
  rw [uIoo, mem_Ioo] at hx
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] at hx
    rw [abs_of_pos (by linarith : (0:ℝ) < x' - s), abs_of_pos (by linarith : (0:ℝ) < t - s)]
    linarith [hx.2]
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] at hx
    rw [abs_of_neg (by linarith : x' - s < 0), abs_of_neg (by linarith : t - s < 0)]
    linarith [hx.1]

private theorem deriv1_bound {f : ℝ → ℝ} {s : ℝ} (hf : ContDiff ℝ 1 f) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, |t - s| < δ →
      |(f t - f s) - deriv f s * (t - s)| ≤ ε * |t - s| := by
  intro ε hε
  have hcont : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv' 1
  have hopen : IsOpen {y : ℝ | |deriv f y - deriv f s| < ε} :=
    isOpen_lt (continuous_abs.comp (hcont.sub continuous_const)) continuous_const
  have hsmem : s ∈ {y : ℝ | |deriv f y - deriv f s| < ε} := by
    show |deriv f s - deriv f s| < ε
    rw [sub_self, abs_zero]; exact hε
  have hev : ∀ᶠ y in 𝓝 s, |deriv f y - deriv f s| < ε := hopen.mem_nhds hsmem
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rcases eq_or_ne t s with rfl | hne
  · simp
  · obtain ⟨x', hx', hx'eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := f) (x := t) (x₀ := s) (n := 0) (Ne.symm hne) hf.contDiffOn
    have hwithin : taylorWithinEval f 0 (uIcc s t) s t = f s := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
        Nat.cast_one, inv_one, one_mul, pow_zero, iteratedDerivWithin_zero, one_smul]
    rw [hwithin] at hx'eq
    have hxs : |x' - s| < δ := lt_trans (uIoo_abs_sub_lt (Ne.symm hne) hx') ht
    have hcl : |deriv f x' - deriv f s| < ε := hδ' (by rw [Real.dist_eq]; exact hxs)
    have hkey : f t - f s = deriv f x' * (t - s) := by
      rw [hx'eq, iteratedDeriv_one]; norm_num
    rw [hkey]
    have heq : deriv f x' * (t - s) - deriv f s * (t - s)
        = (deriv f x' - deriv f s) * (t - s) := by ring
    rw [heq, abs_mul]
    exact le_of_lt (mul_lt_mul_of_pos_right hcl (abs_pos.mpr (sub_ne_zero.mpr hne)))

private theorem arg_limit1 {f : ℝ → ℝ} {s : ℝ} (hf : ContDiff ℝ 1 f) (u : ℝ) :
    Tendsto (fun lam : ℝ => lam * (f (s + u / lam) - f s)) atTop (𝓝 (deriv f s * u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_ne u 0 with h0 | hu
  · subst h0
    filter_upwards with lam
    have hz : lam * (f (s + 0 / lam) - f s) - deriv f s * (0:ℝ) = 0 := by simp
    rw [Real.dist_eq, hz, abs_zero]; exact hε
  · have huabs : 0 < |u| := abs_pos.mpr hu
    obtain ⟨δ, hδ, hδ'⟩ := deriv1_bound hf (ε / (2 * |u|)) (by positivity)
    filter_upwards [eventually_gt_atTop (|u| / δ)] with lam hl
    have hlam0 : 0 < lam := lt_of_le_of_lt (div_nonneg (abs_nonneg u) hδ.le) hl
    have hsmall : |u / lam| < δ := by
      rw [abs_div, abs_of_pos hlam0, div_lt_iff₀ hlam0]
      have h' : |u| < lam * δ := by rwa [div_lt_iff₀ hδ] at hl
      simpa [mul_comm] using h'
    have hbound := hδ' (s + u / lam) (by rw [add_sub_cancel_left]; exact hsmall)
    rw [add_sub_cancel_left] at hbound
    have hval : lam * (f (s + u / lam) - f s) - deriv f s * u
        = lam * ((f (s + u / lam) - f s) - deriv f s * (u / lam)) := by
      field_simp
    rw [Real.dist_eq, hval, abs_mul, abs_of_pos hlam0]
    have hmul : lam * |u / lam| = |u| := by
      rw [abs_div, abs_of_pos hlam0]; field_simp
    calc lam * |(f (s + u / lam) - f s) - deriv f s * (u / lam)|
        ≤ lam * (ε / (2 * |u|) * |u / lam|) := mul_le_mul_of_nonneg_left hbound hlam0.le
      _ = ε / (2 * |u|) * (lam * |u / lam|) := by ring
      _ = ε / (2 * |u|) * |u| := by rw [hmul]
      _ = ε / 2 := by field_simp
      _ < ε := by linarith

private theorem pointwise1 {f g : ℝ → ℝ} {s : ℝ} (hf : ContDiff ℝ 1 f)
    (hgcont : ContinuousOn g (Set.Icc s (s + 1))) (u : ℝ) :
    Tendsto (fun lam : ℝ => if 0 ≤ u ∧ u ≤ lam then
        g (s + u / lam) * Real.exp (-(lam * (f (s + u / lam) - f s)))
      else 0) atTop (𝓝 (if 0 ≤ u then g s * Real.exp (-(deriv f s * u)) else 0)) := by
  by_cases hu : 0 ≤ u
  · set F : ℝ → ℝ := fun lam => if 0 ≤ u ∧ u ≤ lam then
        g (s + u / lam) * Real.exp (-(lam * (f (s + u / lam) - f s)))
      else 0 with hF
    have hinner : Tendsto (fun lam : ℝ => s + u / lam) atTop (𝓝 s) := by
      have hdiv : Tendsto (fun lam : ℝ => u / lam) atTop (𝓝 0) :=
        Filter.Tendsto.const_div_atTop tendsto_id u
      simpa using tendsto_const_nhds.add hdiv
    have hmem : ∀ᶠ lam : ℝ in atTop, s + u / lam ∈ Set.Icc s (s + 1) := by
      filter_upwards [eventually_ge_atTop (max u 1)] with lam hl
      have h1 : (1:ℝ) ≤ lam := le_trans (le_max_right _ _) hl
      have hlage : u ≤ lam := le_trans (le_max_left _ _) hl
      have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one h1
      rw [Set.mem_Icc]
      constructor
      · have h0 : 0 ≤ u / lam := div_nonneg hu hlam0.le
        linarith
      · have hle : u / lam ≤ 1 := by
          rw [div_le_iff₀ hlam0]; simpa using hlage
        linarith
    have hmap : Tendsto (fun lam : ℝ => s + u / lam) atTop (𝓝[Set.Icc s (s + 1)] s) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hinner, hmem⟩
    have hs_mem : s ∈ Set.Icc s (s + 1) := ⟨le_refl s, by linarith⟩
    have hg_at : Tendsto (fun lam : ℝ => g (s + u / lam)) atTop (𝓝 (g s)) :=
      (hgcont.continuousWithinAt hs_mem).tendsto.comp hmap
    have hexp : Tendsto (fun lam : ℝ => Real.exp (-(lam * (f (s + u / lam) - f s))))
        atTop (𝓝 (Real.exp (-(deriv f s * u)))) := by
      have harg := arg_limit1 (s := s) hf u
      have hneg : Tendsto (fun lam : ℝ => -(lam * (f (s + u / lam) - f s))) atTop
          (𝓝 (-(deriv f s * u))) := harg.neg
      exact (Real.continuous_exp.tendsto _).comp hneg
    have hbase := hg_at.mul hexp
    rw [if_pos hu]
    refine Tendsto.congr' ?_ hbase
    have hev : ∀ᶠ lam : ℝ in atTop, 0 ≤ u ∧ u ≤ lam := by
      filter_upwards [eventually_ge_atTop u] with lam hl
      exact ⟨hu, hl⟩
    filter_upwards [hev] with lam hl
    simp only [hF]
    rw [if_pos hl]
  · rw [if_neg hu]
    have hzero : (fun lam : ℝ => if 0 ≤ u ∧ u ≤ lam then
        g (s + u / lam) * Real.exp (-(lam * (f (s + u / lam) - f s)))
      else 0) = fun _ => 0 := by
      funext lam
      rw [if_neg (by tauto)]
    rw [hzero]
    exact tendsto_const_nhds

private theorem K_limit_boundary {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hmin : ∀ t ∈ Set.Ioc s (s + 1), f s < f t)
    (hf' : 0 < deriv f s)
    (_hg : 0 < g s) (hgcont : ContinuousOn g (Set.Icc s (s + 1))) :
    Tendsto (fun lam : ℝ => lam *
      ∫ t in s..(s + 1), g t * Real.exp (-(lam * (f t - f s)))) atTop
      (𝓝 (g s / deriv f s)) := by
  classical
  set c : ℝ := deriv f s with hc_def
  have hc : 0 < c := by rw [hc_def]; exact hf'
  -- (1) linear lower bound near s
  obtain ⟨δq, hδq, hδq'⟩ := deriv1_bound hf (c / 2) (by linarith)
  have hlinear : ∀ t, s ≤ t → |t - s| < δq → c / 2 * (t - s) ≤ f t - f s := by
    intro t _ ht
    have h1 := abs_le.mp (by simpa only [← hc_def] using hδq' t ht)
    have habs : |t - s| = t - s := abs_of_nonneg (by linarith)
    rw [habs] at h1
    nlinarith [h1.1]
  -- (2) tail lower bound
  have htail : ∃ m > 0, ∀ t ∈ Set.Icc s (s + 1), δq ≤ |t - s| → m ≤ f t - f s := by
    by_cases hne : (Set.Icc s (s + 1) ∩ {t : ℝ | δq ≤ |t - s|}).Nonempty
    · have hKcpt : IsCompact (Set.Icc s (s + 1) ∩ {t : ℝ | δq ≤ |t - s|}) :=
        isCompact_Icc.inter_right
          (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
      have hcont : ContinuousOn (fun t => f t - f s)
          (Set.Icc s (s + 1) ∩ {t : ℝ | δq ≤ |t - s|}) :=
        (hf.continuous.sub continuous_const).continuousOn
      obtain ⟨x0, hx0, hmin0⟩ := hKcpt.exists_isMinOn hne hcont
      refine ⟨f x0 - f s, ?_, ?_⟩
      · have hx0I : x0 ∈ Set.Icc s (s + 1) := hx0.1
        have hx0δ : δq ≤ |x0 - s| := hx0.2
        have hx0ne : x0 ≠ s := by
          intro h; rw [h, sub_self, abs_zero] at hx0δ; linarith
        have hx0Ioc : x0 ∈ Set.Ioc s (s + 1) :=
          ⟨lt_of_le_of_ne hx0I.1 (Ne.symm hx0ne), hx0I.2⟩
        have hlt : f s < f x0 := hmin x0 hx0Ioc
        linarith
      · intro t ht htδ
        exact hmin0 (show t ∈ Set.Icc s (s + 1) ∩ {t : ℝ | δq ≤ |t - s|} from ⟨ht, htδ⟩)
    · exact ⟨1, one_pos, fun t ht htδ =>
        absurd ⟨t, (show t ∈ Set.Icc s (s + 1) ∩ {t : ℝ | δq ≤ |t - s|} from ⟨ht, htδ⟩)⟩ hne⟩
  obtain ⟨m, hm, htail'⟩ := htail
  -- (3) bound on |g|
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgcont
  have hsIcc : s ∈ Set.Icc s (s + 1) := ⟨le_refl s, by linarith⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM s hsIcc)
  -- integrands
  set G : ℝ → ℝ → ℝ := fun lam u =>
      g (s + u / lam) * Real.exp (-(lam * (f (s + u / lam) - f s))) with hG
  set F : ℝ → ℝ → ℝ := fun lam u => if 0 ≤ u ∧ u ≤ lam then G lam u else 0 with hF
  -- exponent lower bound constants
  set α : ℝ := min (c / 2) m with hα_def
  have hα0 : 0 < α := lt_min (by linarith) hm
  have hαc : α ≤ c / 2 := min_le_left _ _
  have hαm : α ≤ m := min_le_right _ _
  -- dominating function
  set bound : ℝ → ℝ := fun u => if 0 ≤ u then M * Real.exp (-(α * u)) else 0 with hbound_def
  -- measurability
  have hFmeas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (F lam) volume := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
    have hpiece : F lam = (Set.Icc (0:ℝ) lam).piecewise (G lam) 0 := by
      funext u
      simp only [hF, Set.piecewise, Pi.zero_apply]
      by_cases h : 0 ≤ u ∧ u ≤ lam
      · rw [if_pos h, if_pos (by rw [Set.mem_Icc]; exact h)]
      · rw [if_neg h, if_neg (by rw [Set.mem_Icc]; intro hh; exact h hh)]
    rw [hpiece]
    apply (ContinuousOn.measurable_piecewise ?_ ?_ measurableSet_Icc).aestronglyMeasurable
    · have hmaps : Set.MapsTo (fun u : ℝ => s + u / lam) (Set.Icc (0:ℝ) lam)
          (Set.Icc s (s + 1)) := by
        intro u hu
        rw [Set.mem_Icc] at hu
        rw [Set.mem_Icc]
        constructor
        · have h0 : 0 ≤ u / lam := div_nonneg hu.1 hlam.le
          linarith
        · have hle : u / lam ≤ 1 := by
            rw [div_le_iff₀ hlam]; simpa using hu.2
          linarith
      apply ContinuousOn.mul
      · exact hgcont.comp (by fun_prop) hmaps
      · apply Real.continuous_exp.comp_continuousOn
        apply ContinuousOn.neg
        apply ContinuousOn.mul continuousOn_const
        exact ((hf.continuous.comp (by fun_prop)).continuousOn.sub continuousOn_const)
    · exact continuous_zero.continuousOn
  -- domination
  have hdom : ∀ᶠ lam : ℝ in atTop, ∀ᵐ u ∂volume, ‖F lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop 1] with lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    filter_upwards with u
    by_cases h : 0 ≤ u ∧ u ≤ lam
    · have htIcc : s + u / lam ∈ Set.Icc s (s + 1) := by
        rw [Set.mem_Icc]
        constructor
        · have h0 : 0 ≤ u / lam := div_nonneg h.1 hlam0.le
          linarith
        · have hle : u / lam ≤ 1 := by
            rw [div_le_iff₀ hlam0]; simpa using h.2
          linarith
      rw [hF]; simp only; rw [if_pos h]
      rw [hbound_def]; simp only; rw [if_pos h.1]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul (hM _ htIcc) _ (Real.exp_pos _).le hM0
      apply Real.exp_le_exp.mpr
      by_cases hnear : u < δq * lam
      · have htlt : |s + u / lam - s| < δq := by
          rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg h.1 hlam0.le), div_lt_iff₀ hlam0]
          exact hnear
        have hphi := hlinear _ (by
          have h0 : 0 ≤ u / lam := div_nonneg h.1 hlam0.le
          linarith) htlt
        have hphi' : c / 2 * (u / lam) ≤ f (s + u / lam) - f s := by
          simpa only [add_sub_cancel_left] using hphi
        have h1 : c / 2 * u ≤ lam * (f (s + u / lam) - f s) := by
          have h2 := mul_le_mul_of_nonneg_left hphi' hlam0.le
          rwa [show lam * (c / 2 * (u / lam)) = c / 2 * u by field_simp] at h2
        have h3 : α * u ≤ c / 2 * u := mul_le_mul_of_nonneg_right hαc h.1
        linarith
      · push Not at hnear
        have htge : δq ≤ |s + u / lam - s| := by
          rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg h.1 hlam0.le), le_div_iff₀ hlam0]
          exact hnear
        have hphi := htail' _ htIcc htge
        have h1 : α * u ≤ lam * m := by
          calc α * u ≤ α * lam := mul_le_mul_of_nonneg_left h.2 hα0.le
            _ ≤ m * lam := mul_le_mul_of_nonneg_right hαm hlam0.le
            _ = lam * m := by ring
        have h2 : lam * m ≤ lam * (f (s + u / lam) - f s) :=
          mul_le_mul_of_nonneg_left hphi hlam0.le
        linarith
    · rw [hF]; simp only; rw [if_neg h, norm_zero]
      rw [hbound_def]; simp only
      split_ifs
      · exact mul_nonneg hM0 (Real.exp_pos _).le
      · exact le_refl 0
  -- integrability of the dominating function
  have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-(α * u))) (Ioi (0:ℝ)) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x)) (0:ℝ) hα0).mpr
      (by simpa using integrableOn_exp_neg_Ioi (0:ℝ))
    simpa using h
  have hexp_int_Ici : IntegrableOn (fun u : ℝ => Real.exp (-(α * u))) (Ici (0:ℝ)) :=
    hexp_int.congr_set_ae Ioi_ae_eq_Ici.symm
  have hbound_int : Integrable bound volume := by
    have hbd_eq : bound = (Ici (0:ℝ)).indicator (fun u => M * Real.exp (-(α * u))) := by
      funext u; rw [hbound_def, Set.indicator]; by_cases h : 0 ≤ u <;> simp [h]
    rw [hbd_eq, integrable_indicator_iff measurableSet_Ici]
    exact hexp_int_Ici.const_mul M
  -- target integral value
  have hIntIoi : (∫ u in Ioi (0:ℝ), Real.exp (-(c * u))) = 1 / c := by
    have h := integral_comp_mul_left_Ioi' (fun x : ℝ => Real.exp (-x)) (a := (0:ℝ)) (b := c) hc
    rw [mul_zero, integral_exp_neg_Ioi_zero] at h
    have h' : c * (∫ u in Ioi (0:ℝ), Real.exp (-(c * u))) = 1 := by
      simpa only [smul_eq_mul] using h
    rw [eq_div_iff hc.ne', mul_comm]
    exact h'
  have htarget : (∫ u : ℝ, if 0 ≤ u then g s * Real.exp (-(deriv f s * u)) else 0) = g s / deriv f s := by
    rw [← hc_def]
    have hstep : (∫ u : ℝ, if 0 ≤ u then g s * Real.exp (-(c * u)) else 0)
        = ∫ u in Ici (0:ℝ), g s * Real.exp (-(c * u)) := by
      rw [← integral_indicator (s := Ici (0:ℝ))
        (f := fun u => g s * Real.exp (-(c * u))) measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with u
      rw [Set.indicator]
      by_cases h : 0 ≤ u <;> simp [h, Set.mem_Ici]
    rw [hstep, integral_const_mul, setIntegral_congr_set Ioi_ae_eq_Ici.symm, hIntIoi]
    ring
  -- DCT
  have hDCT : Tendsto (fun lam : ℝ => ∫ u, F lam u) atTop
      (𝓝 (∫ u : ℝ, if 0 ≤ u then g s * Real.exp (-(deriv f s * u)) else 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound hFmeas hdom hbound_int ?_
    filter_upwards with u
    exact pointwise1 hf hgcont u
  -- interval identity with substitution
  have hFint : ∀ lam : ℝ, 0 < lam → (∫ u, F lam u) = ∫ u in (0:ℝ)..lam, G lam u := by
    intro lam hlam
    have h1 : (∫ u, F lam u) = ∫ u in Set.Icc (0:ℝ) lam, G lam u := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with u
      simp only [hF, Set.indicator]
      by_cases h : 0 ≤ u ∧ u ≤ lam
      · rw [if_pos h, if_pos (by rw [Set.mem_Icc]; exact h)]
      · rw [if_neg h, if_neg (by rw [Set.mem_Icc]; intro hh; exact h hh)]
    rw [h1, intervalIntegral.integral_of_le (a := (0:ℝ)) (b := lam) hlam.le]
    exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm
  have hsub : ∀ lam : ℝ, 0 < lam → lam *
      (∫ t in s..(s + 1), g t * Real.exp (-(lam * (f t - f s))))
      = ∫ u, F lam u := by
    intro lam hlam
    rw [hFint lam hlam]
    have hne : lam⁻¹ ≠ 0 := inv_ne_zero hlam.ne'
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t => g t * Real.exp (-(lam * (f t - f s))))
      (c := lam⁻¹) (d := s) (a := (0:ℝ)) (b := lam) hne
    have h1e : lam⁻¹ * 0 + s = s := by ring
    have h2e : lam⁻¹ * lam + s = s + 1 := by
      rw [inv_mul_cancel₀ hlam.ne']; ring
    rw [h1e, h2e, smul_eq_mul, inv_inv] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hG]
    have harg : lam⁻¹ * x + s = s + x / lam := by rw [div_eq_mul_inv]; ring
    rw [harg]
  -- assemble
  have hK : Tendsto (fun lam : ℝ => lam *
      ∫ t in s..(s + 1), g t * Real.exp (-(lam * (f t - f s)))) atTop
      (𝓝 (g s / c)) := by
    refine Tendsto.congr' ?_ (by rw [htarget] at hDCT; exact hDCT)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
    exact (hsub lam hlam).symm
  exact hK

/-- **A7**: Leading term of the Laplace method at a boundary point. -/
theorem laplace_leading_boundary {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hmin : ∀ t ∈ Set.Ioc s (s + 1), f s < f t)
    (hf' : 0 < deriv f s)
    (hg : 0 < g s) (hgcont : ContinuousOn g (Set.Icc s (s + 1))) :
    (fun lam : ℝ => ∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
      ~[atTop] (fun lam : ℝ => g s * Real.exp (-(lam * f s)) / (lam * deriv f s)) := by
  have hK := K_limit_boundary hf hmin hf' hg hgcont
  have hgs : g s ≠ 0 := hg.ne'
  have hcne : deriv f s ≠ 0 := hf'.ne'
  have h1 : Tendsto (fun lam : ℝ =>
      (lam * (∫ t in s..(s + 1), g t * Real.exp (-(lam * (f t - f s))))) * deriv f s
        / (g s)) atTop (𝓝 1) := by
    have h2 := (hK.mul_const (deriv f s)).div_const (g s)
    simpa only [div_mul_cancel₀ _ hcne, div_self hgs] using h2
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  simp only [Pi.div_apply]
  have hA : (∫ t in s..(s + 1), g t * Real.exp (-(lam * f t)))
      = Real.exp (-(lam * f s)) *
        (∫ t in s..(s + 1), g t * Real.exp (-(lam * (f t - f s)))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only []
    rw [show -(lam * f t) = -(lam * (f t - f s)) + -(lam * f s) by ring, Real.exp_add]
    ring
  rw [hA]
  have hexpne : Real.exp (-(lam * f s)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexpne, hcne, hgs, hlam.ne']

end AppliedAnalysis.Laplace
