module

public import ZeroFree.LaplaceContinuation
public import PrimeEstimate.QuarticSmoothing
public import Mathlib
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PrimeEstimate.TiledWindowSums

/-! Uses exponential discrepancy decay and holomorphic continuation of weighted prime series to deduce Dedekind zeta zero-freeness from Frobenius grid estimates. -/

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

/-- The integrated prime discrepancy transform equals the normalized shifted numerator divided by the Laplace parameter. -/
theorem laplace_prime_discrep_eq_num_div
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) =
      primeDiscrepancyLaplaceNumerator h R s / s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hw : 1 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  rw [laplace_prime_discrep_eq_dirichlet hs, prime_log_series_eq_pole_add_regular (R := R) hsum hw, primeDiscrepancyLaplaceNumerator,
    add_sub_cancel_right]
  field_simp
  ring

theorem prime_discrep_numerator_im_eq_zero
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {σ : ℝ} (hσ : 0 < σ) : (primeDiscrepancyLaplaceNumerator h R σ).im = 0 := by
  have hσ' : 0 < (σ : ℂ).re := by simpa using hσ
  have hs0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have heq := laplace_prime_discrep_eq_num_div (R := R) hsum hσ'
  have hA : primeDiscrepancyLaplaceNumerator h R σ =
      σ * ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-(σ : ℂ) * t) := by
    rw [heq]
    field_simp
  have hint : ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((∫ t in Ioi (0 : ℝ), integratedPrimeDiscrepancy t * rexp (-σ * t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext t
    push_cast
    ring_nf
  rw [hA, hint]
  simp

theorem analyticAt_dslope_of_analyticAt {f : ℂ → ℂ} {a b : ℂ} (ha : AnalyticAt ℂ f a) (hb : AnalyticAt ℂ f b) :
    AnalyticAt ℂ (dslope f a) b := by
  by_cases hab : b = a
  · subst hab
    obtain ⟨p, hp⟩ := ha
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have hEventuallyLocal : (fun z : ℂ => (z - a)⁻¹ * (f z - f a)) =ᶠ[𝓝 b] dslope f a := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hab] with z hz
      have hz' : z ≠ a := hz
      rw [dslope_of_ne _ hz', slope_def_module, smul_eq_mul]
    refine AnalyticAt.congr ?_ hEventuallyLocal
    exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hab)).mul
      (hb.sub analyticAt_const)

theorem prime_discrep_numerator_zero_im (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    (primeDiscrepancyLaplaceNumerator h R 0).im = 0 := by
  have hz : riemannZeta (0 + 1) ≠ 0 := by
    rw [zero_add]
    exact riemannZeta_ne_zero_of_one_le_re (by simp)
  have hA : ContinuousAt (primeDiscrepancyLaplaceNumerator h R) 0 :=
    (analyticAt_prime_discrep_numerator hh hR hR' (by norm_num) hz).continuousAt
  have h1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have ht : Tendsto (fun σ : ℝ => (primeDiscrepancyLaplaceNumerator h R σ).im) (𝓝[>] 0)
      (𝓝 (primeDiscrepancyLaplaceNumerator h R 0).im) :=
    (Complex.continuous_im.tendsto _).comp (hA.tendsto.comp h1)
  have h0 : Tendsto (fun σ : ℝ => (primeDiscrepancyLaplaceNumerator h R σ).im) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ =>
      (prime_discrep_numerator_im_eq_zero (R := R) hsum hσ).symm)
  exact tendsto_nhds_unique ht h0

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem analyticAt_prime_discrep_num_closed (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (primeDiscrepancyLaplaceNumerator h R) s :=
  analyticAt_prime_discrep_numerator hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem ofReal_prime_discrep_numerator_zero (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((primeDiscrepancyLaplaceNumerator h R 0).re : ℂ) = primeDiscrepancyLaplaceNumerator h R 0 :=
  Complex.ext (by simp) (by simp [prime_discrep_numerator_zero_im hh hR hR' hsum])

/-- The divided difference of the numerator at zero is the Laplace transform of the integrated prime discrepancy centered by the real numerator value at zero. -/
theorem dslope_prime_discrep_eq_laplace (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L integratedPrimeDiscrepancy (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (primeDiscrepancyLaplaceNumerator h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((integratedPrimeDiscrepancy t - (primeDiscrepancyLaplaceNumerator h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := integrableOn_lipschitz_mul_cexp hL hs
  have hSecondIndexCondition : IntegrableOn (fun t : ℝ => (((primeDiscrepancyLaplaceNumerator h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have hFunctionEquality : (fun t : ℝ => ((integratedPrimeDiscrepancy t - (primeDiscrepancyLaplaceNumerator h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) -
      (((primeDiscrepancyLaplaceNumerator h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [hFunctionEquality, integral_sub hi1 hSecondIndexCondition, integral_const_mul, laplace_prime_discrep_eq_num_div hsum hs,
    integral_cexp_neg_mul_Ioi hs, ofReal_prime_discrep_numerator_zero hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

/-- The integrated prime discrepancy converges to the real part of the regularized Laplace numerator at zero. -/
theorem tendsto_integrated_prime_discrepancy (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto integratedPrimeDiscrepancy atTop (𝓝 (primeDiscrepancyLaplaceNumerator h R 0).re) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOn_prime_discrep
  have hG : LipschitzOnWith L (fun t => integratedPrimeDiscrepancy t - (primeDiscrepancyLaplaceNumerator h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (primeDiscrepancyLaplaceNumerator h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (analyticAt_dslope_of_analyticAt (analyticAt_prime_discrep_num_closed hh hR hR' (by simp))
      (analyticAt_prime_discrep_num_closed hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := tendsto_zero_of_laplace_boundary hG hF
    (fun s hs => dslope_prime_discrep_eq_laplace hh hR hR' hsum hL hs)
  simpa using ht.add_const (primeDiscrepancyLaplaceNumerator h R 0).re

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

/-- The Riemann zeta function has no zero at real arguments strictly greater than one half. -/
theorem riemann_zeta_real_shift_ne_zero {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact riemann_zeta_ne_zero_real_unit_interval (by linarith) (by                  linarith)

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem quartic_mixture_rates_pos : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

/-- The Laplace transform of the smoothed discrepancy is a three term combination of divided differences of the integrated discrepancy transform. -/
theorem laplace_smoothed_discrep_expansion {L : NNReal} (hL : LipschitzOnWith L integratedPrimeDiscrepancy (Ici 0))
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Ioi (0 : ℝ), (smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) =
      12 * ((∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-1 * t)) / (1 - s) -
        24 * ((∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-2 * t)) / (2 - s) +
        12 * ((∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-3 * t)) / (3 - s) := by
  have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
    intro k hk
    have h2 := congrArg Complex.re hk
    fin_cases k <;> simp at h2 <;> linarith
  have h1 := laplace_exp_mixture_eq_sum (a := ![12, -24, 12]) quartic_mixture_rates_pos hL hs hsr
  simp only [Fin.sum_univ_three] at h1
  simp only [smoothedPrimeDiscrepancy]
  rw [h1]
  simp
  ring

theorem analyticAt_const_div_sub_id {a k s : ℂ} (hs : k - s ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => a / (k - z)) s :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) hs

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem quartic_denominators_ne_zero {s : ℂ} (hs : s.re < 1) :
    1 - s ≠ 0 ∧ 2 - s ≠ 0 ∧ 3 - s ≠ 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
  · have h2 := congrArg Complex.re h0
    simp at h2
    linarith

theorem add_real_ne_zero_of_re_gt_neg {s : ℂ} {δ : ℝ} (hs : -δ < s.re) : s + δ ≠ 0 := by
  intro h0
  have h2 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
  linarith

theorem analyticAt_quartic_rational_factor {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11) / ((1 - z) * (2 - z) * (3 - z))) s := by
  obtain ⟨h1, h2, h3⟩ := quartic_denominators_ne_zero hs
  have hnum : AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11)) s := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => (1 - z) * (2 - z) * (3 - z)) s := by fun_prop
  exact hnum.div hden (mul_ne_zero (mul_ne_zero h1 h2) h3)

theorem analyticAt_quartic_mixture_multiplier {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 12 / (1 - z) - 24 / (2 - z) + 12 / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := quartic_denominators_ne_zero hs
  exact ((analyticAt_const_div_sub_id h1).sub (analyticAt_const_div_sub_id h2)).add
    (analyticAt_const_div_sub_id h3)

theorem analyticAt_three_shift_fraction_sum {a b d s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => a / (1 - z) - b / (2 - z) + d / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := quartic_denominators_ne_zero hs
  exact ((analyticAt_const_div_sub_id h1).sub (analyticAt_const_div_sub_id h2)).add
    (analyticAt_const_div_sub_id h3)


end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

/-- The centered smoothed discrepancy plus an exponential correction is Laplace integrable to the right of the negative error exponent. -/
theorem exists_shifted_discrep_laplace_integrable
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2) (hBaseCompatibilityBound : HasOneSidedPrimeEstimate δ) :
    ∃ c C' : ℝ, ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => (smoothedPrimeDiscrepancy t - 4 * c + C' * rexp (-δ * t)) * rexp (-σ * t)) (Ioi 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOn_prime_discrep
  have hLogErrorTermLe := ofReal_prime_discrep_numerator_zero hh hR hR' hsum
  have hlim := tendsto_integrated_prime_discrepancy hh hR hR' hsum
  have hSupportingCondition : AnalyticAt ℂ (primeDiscrepancyLaplaceNumerator h R) 0 :=
    analyticAt_prime_discrep_num_closed hh hR hR' (by simp)
  set A := primeDiscrepancyLaplaceNumerator h R with hA
  set c := (A 0).re with hc
  obtain ⟨finiteBlockLattice, hDualCompSum⟩ := exists_lipschitzOn_exp_mixture (a := ![12, -24, 12]) quartic_mixture_rates_pos hL
  have hLogBoundLeScale : LipschitzOnWith finiteBlockLattice smoothedPrimeDiscrepancy (Ici 0) := hDualCompSum
  have hSmoothedDiscrepancyTendsto : Tendsto smoothedPrimeDiscrepancy atTop (𝓝 (4 * c)) := by
    have h1 := tendsto_exp_mixture_tail (a := ![12, -24, 12]) quartic_mixture_rates_pos hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := eventually_exists_smoothed_increment_le (by linarith) hBaseCompatibilityBound
  obtain ⟨C', hC'⟩ := limit_sub_le_of_forward_increments hδ (Real.log_pos one_lt_two) hSmoothedDiscrepancyTendsto hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => smoothedPrimeDiscrepancy t - 4 * c + C' * rexp (-δ * t) with hf
  set integratedDiscrepancyTransform : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t)
    with hAnalyticContinuationDef
  set P : ℂ → ℂ := fun s => 12 * integratedDiscrepancyTransform 1 / (1 - s) - 24 * integratedDiscrepancyTransform 2 / (2 - s) + 12 * integratedDiscrepancyTransform 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have hFunctionEquality : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have hComponentEstimates : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨integrableOn_lipschitz_mul_cexp hLogBoundLeScale hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (integrableOn_cexp_mul_real_exp hsδ).const_mul _⟩
  have hLaplaceCenteredDiscrepancyEq : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, hSecondIndexCondition, hLabelsIndep⟩ := hComponentEstimates s hs
    rw [hFunctionEquality]
    exact (hi1.sub hSecondIndexCondition).add hLabelsIndep
  have hSmoothedLaplaceEqDividedDifferences : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, hSecondIndexCondition, hLabelsIndep⟩ := hComponentEstimates s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have hShiftedLaplaceDenominatorNeZero : s + δ ≠ 0 := add_real_ne_zero_of_re_gt_neg (by linarith)
    obtain ⟨h1, h2, h3⟩ := quartic_denominators_ne_zero hs1
    have hi12 : IntegrableOn (fun t : ℝ => (smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub hSecondIndexCondition
    rw [hFunctionEquality, integral_add hi12 hLabelsIndep, integral_sub hi1 hSecondIndexCondition, integral_const_mul,
      integral_const_mul, laplace_smoothed_discrep_expansion hL hs hs1, integral_cexp_neg_mul_Ioi hs,
      integral_cexp_mul_real_exp hsδ, laplace_prime_discrep_eq_num_div (R := R) hsum hs]
    simp only [hF, hP, hq, hAnalyticContinuationDef]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← hLogErrorTermLe]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have hCorrectedDiscrepancyLaplaceEquality : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (hLaplaceCenteredDiscrepancyEq σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have hContinuedTransformAnalyticOnStrip : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have hRealPartFormula : (σ : ℂ).re < 1 := by simpa using hσ1
    have hNumeratorAnalyticAtRealParam : AnalyticAt ℂ A σ := analyticAt_prime_discrep_numerator hh hR hR'
      (by simpa using hσ2) (riemann_zeta_real_shift_ne_zero hσ2)
    have hSideCondition : (σ : ℂ) + δ ≠ 0 := add_real_ne_zero_of_re_gt_neg (by simpa using hσ)
    rw [hF]
    exact ((((analyticAt_quartic_mixture_multiplier hRealPartFormula).mul (analyticAt_dslope_of_analyticAt hSupportingCondition hNumeratorAnalyticAtRealParam)).add
      (analyticAt_const.mul (analyticAt_quartic_rational_factor hRealPartFormula))).sub
      (analyticAt_three_shift_fraction_sum hRealPartFormula)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) hSideCondition)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have hLaplaceExtensionProperty := landau_laplace_integrable_of_analytic (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos hCorrectedDiscrepancyLaplaceEquality hContinuedTransformAnalyticOnStrip
    (fun σ hσ hσ1 => (hSmoothedLaplaceEqDividedDifferences σ (by simpa using hσ) (by simpa using hσ1)).symm)
  exact ⟨c, C', hLaplaceExtensionProperty⟩

/-- The smoothed prime discrepancy differs from a constant by an absolutely integrable error after multiplication by any exponential below the decay exponent. -/
theorem exists_integrable_weighted_discrep_tail {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : HasOneSidedPrimeEstimate δ) :
    ∃ ℓ : ℝ, ∀ σ < δ,
      IntegrableOn (fun t => |smoothedPrimeDiscrepancy t - ℓ| * rexp (σ * t)) (Set.Ioi 0) := by
  obtain ⟨g, hg, hsum⟩ := exists_analytic_prime_power_remainder
  obtain ⟨R, hR, hR'⟩ := exists_zeta_log_deriv_pole_remainder
  obtain ⟨c, C', hint⟩ := exists_shifted_discrep_laplace_integrable hg hR hR' hsum hδ base_error_le_comparison_error h
  refine ⟨4 * c, fun σ hσ => ?_⟩
  have h1 := hint (-σ) (by linarith)
  have h2 : IntegrableOn (fun t : ℝ => C' * rexp ((σ - δ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C'
  refine IntegrableOn.congr_fun (Integrable.abs (h1.sub h2)) (fun t _ => ?_) measurableSet_Ioi
  have he : rexp ((σ - δ) * t) = rexp (-δ * t) * rexp (σ * t) := by
    rw [← Real.exp_add]
    ring_nf
  have branchPlace : (smoothedPrimeDiscrepancy t - 4 * c + C' * rexp (-δ * t)) * rexp (-(-σ) * t) -
      C' * (rexp (-δ * t) * rexp (σ * t)) = (smoothedPrimeDiscrepancy t - 4 * c) * rexp (σ * t) := by
    rw [neg_neg]
    ring
  simp only [Pi.sub_apply]
  rw [he, branchPlace, abs_mul, abs_of_pos (Real.exp_pos _)]

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology NumberField

/-- A Lipschitz function with exponentially weighted integrable distance from a constant satisfies a pointwise exponential bound at half the weight exponent. -/
theorem exp_decay_of_lipschitz_weighted_L1 {S : ℝ → ℝ} {L : NNReal} {ℓ σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (hσ : 0 ≤ σ)
    (hint : IntegrableOn (fun t => |S t - ℓ| * rexp (σ * t)) (Set.Ioi 0)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |S t - ℓ| ≤ C * rexp (-(σ / 2) * t) := by
  set f : ℝ → ℝ := fun t => |S t - ℓ| * rexp (σ * t) with hf
  set I : ℝ := ∫ u in Set.Ioi (0 : ℝ), f u with hI
  set K : ℝ := (L : ℝ) + 1 with hK
  have hDefectThresholdPos : 0 < K := by positivity
  have hNonnegOrNonzero : ∀ u, 0 ≤ f u := fun u => mul_nonneg (abs_nonneg _) (exp_pos _).le
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun u _ => hNonnegOrNonzero u
  refine ⟨Real.sqrt (4 * K * I), fun t ht => ?_⟩
  set m : ℝ := |S t - ℓ| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  set h : ℝ := m / (2 * K) with hh
  have hFiltrationNormNonneg : 0 ≤ h := div_nonneg hm0 (by positivity)
  have hUniformPointwiseBound : ∀ u ∈ Set.Ioc t (t + h), m / 2 * rexp (σ * t) ≤ f u := by
    intro u hu
    have hu0 : u ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (ht.trans hu.1.le)
    have hd := hS.dist_le_mul u hu0 t (Set.mem_Ici.2 ht)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)] at hd
    have hLK : (L : ℝ) * (u - t) ≤ K * (u - t) := by
      have : 0 ≤ u - t := (sub_pos.2 hu.1).le
      nlinarith
    have hSpanMulHAddOneNonneg : K * (u - t) ≤ m / 2 := by
      have h1 : u - t ≤ h := by linarith [hu.2]
      calc K * (u - t) ≤ K * h := mul_le_mul_of_nonneg_left h1 hDefectThresholdPos.le
        _ = m / 2 := by rw [hh]; field_simp
    have hDistanceComparison : m ≤ |S u - ℓ| + |S u - S t| := by
      rw [hm]
      calc |S t - ℓ| = |(S u - ℓ) - (S u - S t)| := by ring_nf
        _ ≤ |S u - ℓ| + |S u - S t| := abs_sub _ _
    have hdist : m / 2 ≤ |S u - ℓ| := by linarith
    have hPointwiseFormula : rexp (σ * t) ≤ rexp (σ * u) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.1.le hσ)
    exact mul_le_mul hdist hPointwiseFormula (exp_pos _).le (abs_nonneg _)
  have hsub : Set.Ioc t (t + h) ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_of_le_of_lt ht hu.1
  have hDepthLeOutside := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc
    (by simp [Real.volume_Ioc]) hUniformPointwiseBound (hint.mono_set hsub)
  have hvol : volume.real (Set.Ioc t (t + h)) = h := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol] at hDepthLeOutside
  have hle : ∫ u in Set.Ioc t (t + h), f u ≤ I :=
    setIntegral_mono_set hint (Eventually.of_forall fun u => hNonnegOrNonzero u)
      (Eventually.of_forall hsub)
  set e : ℝ := rexp (σ * t) with he
  have he0 : 0 < e := exp_pos _
  have hsq : m ^ 2 * e ≤ 4 * K * I := by
    have h1 : m / 2 * e * h ≤ I := hDepthLeOutside.trans hle
    have h2 : m / 2 * e * h * (4 * K) = m ^ 2 * e := by
      rw [hh]; field_simp; ring
    nlinarith
  have hTwoSqrtTimeAddOneSq : (rexp (-(σ / 2) * t)) ^ 2 = e⁻¹ := by
    rw [← Real.exp_nat_mul, he, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hGrowthOrNonneg : 0 ≤ Real.sqrt (4 * K * I) * rexp (-(σ / 2) * t) :=
    mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le
  refine (pow_le_pow_iff_left₀ hm0 hGrowthOrNonneg two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hTwoSqrtTimeAddOneSq, ← div_eq_mul_inv, le_div_iff₀ he0]
  exact hsq

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology NumberField


theorem tendsto_mul_exp_neg_rate_atTop_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * rexp (-a * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id, pow_one, neg_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem tendsto_exp_neg_rate_atTop_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => rexp (-a * t)) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
    fun t => ?_
  simp only [Function.comp_apply, id, neg_mul]

/-- A sufficiently late exponential window contains two elements whose logarithmic ratio lies between the prescribed exponentially small lower bound and fixed upper bound. -/
theorem eventually_exists_exp_window_log_gap {𝒬 : Set ℕ} (h : HasReciprocalMassInPowerWindows 𝒬) {A η σ : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, ∃ q' ∈ 𝒬,
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ rexp (A * t) ≤ q' ∧ (q' : ℝ) ≤ rexp (B * t) ∧
        rexp (-σ * t) ≤ Real.log ((q' : ℝ) / q) ∧ Real.log ((q' : ℝ) / q) ≤ η := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  have hScaledPairingBound : ∀ᶠ t : ℝ in atTop,
      (|B| / η * t + 1) * (2 * rexp (-σ * t) + rexp (-A * t)) < c := by
    have hlim := (((tendsto_mul_exp_neg_rate_atTop_zero hσ).const_mul 2).add
      (tendsto_mul_exp_neg_rate_atTop_zero hA)).const_mul (|B| / η) |>.add
      (((tendsto_exp_neg_rate_atTop_zero hσ).const_mul 2).add (tendsto_exp_neg_rate_atTop_zero hA))
    simp only [mul_zero, add_zero] at hlim
    exact (hlim.congr fun t => by ring).eventually (gt_mem_nhds hc)
  filter_upwards [tendsto_exp_atTop.eventually hab, hScaledPairingBound, eventually_ge_atTop (0 : ℝ)]
    with t hsum hlt hPositiveOrNonneg
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  by_contra hno
  push Not at hno
  set ρ := rexp (-σ * t) with hρ
  have hRhoNonneg : 0 < ρ := Real.exp_pos _
  have hEnlargedRadiusBound : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set kf : ℕ → ℕ := fun q => ⌊Real.log q / η⌋₊ with hkf
  have hmem : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ q ∈ 𝒬 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨?_, ?_, hq.2⟩
    · rw [mul_comm]
      exact Nat.ceil_le.mp hq.1.1
    · rw [mul_comm]
      exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2
  have hmaps : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      kf q ∈ Finset.range (⌊|B| * t / η⌋₊ + 1) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hmem q hq
    have hScalarSignOrAnnihilation : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    have log_node_abs_le_sq : Real.log q ≤ B * t := by
      rw [← Real.log_exp (B * t)]
      exact Real.log_le_log hScalarSignOrAnnihilation h2
    have hBt : B * t ≤ |B| * t := mul_le_mul_of_nonneg_right (le_abs_self B) hPositiveOrNonneg
    exact div_le_div_of_nonneg_right (log_node_abs_le_sq.trans hBt) hη.le
  have hFiberCardOrComparison : ∀ k : ℕ,
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤ 2 * ρ + rexp (-A * t) := by
    intro k
    set G := ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
      (fun q => kf q = k) with hG
    rcases G.eq_empty_or_nonempty with hRequiredSideCondition | hSideCondition
    · rw [hRequiredSideCondition, Finset.sum_empty]
      positivity
    set m := G.min' hSideCondition with hm
    have hMinMemFilteredWindow : m ∈ G := Finset.min'_mem G hSideCondition
    have hFieldMatrixOrFilterSpec := (Finset.mem_filter.mp hMinMemFilteredWindow).1
    obtain ⟨hm1, -, hMatrixOrIndexCompatibility⟩ := hmem m hFieldMatrixOrFilterSpec
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm1
    have hle : ∀ q ∈ G, m ≤ q ∧ q ≤ ⌊(m : ℝ) * rexp ρ⌋₊ := by
      intro q hFilteredWindowMem
      have hApproximationProperty := (Finset.mem_filter.mp hFilteredWindowMem).1
      have hQMulKPos := (Finset.mem_filter.mp hFilteredWindowMem).2
      have hClassOrNormalizationEq := (Finset.mem_filter.mp hMinMemFilteredWindow).2
      obtain ⟨hLowerEndpoint, hUpperEndpoint, hWindowSetMem⟩ := hmem q hApproximationProperty
      have hThresholdBelowBudget : m ≤ q := Finset.min'_le G q hFilteredWindowMem
      refine ⟨hThresholdBelowBudget, ?_⟩
      by_contra hgt
      push Not at hgt
      have hScalarSignOrAnnihilation : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hLowerEndpoint
      have hlt' : (m : ℝ) * rexp ρ < q := (Nat.floor_lt (by positivity)).mp hgt
      have hLogMultiplicityUpper : 0 ≤ Real.log m := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have hLogModulusLeTime : 0 ≤ Real.log q := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have hLogRatioGtRadius : ρ < Real.log ((q : ℝ) / m) := by
        rw [Real.lt_log_iff_exp_lt (div_pos hScalarSignOrAnnihilation hm0), lt_div_iff₀ hm0, mul_comm]
        exact hlt'
      have hContEps : Real.log ((q : ℝ) / m) < η := by
        rw [Real.log_div hScalarSignOrAnnihilation.ne' hm0.ne']
        have e1 := (Nat.floor_eq_iff (div_nonneg hLogModulusLeTime hη.le)).mp hQMulKPos
        have e2 := (Nat.floor_eq_iff (div_nonneg hLogMultiplicityUpper hη.le)).mp hClassOrNormalizationEq
        have : Real.log q / η - Real.log m / η < 1 := by linarith [e1.2, e2.1]
        rw [← sub_div, div_lt_one hη] at this
        exact this
      have := hno m hMatrixOrIndexCompatibility q hWindowSetMem hm1 (by linarith [(hmem m hFieldMatrixOrFilterSpec).2.1]) hLowerEndpoint hUpperEndpoint hLogRatioGtRadius.le
      linarith
    calc ∑ q ∈ G, (1 : ℝ) / q ≤ ∑ q ∈ G, (1 : ℝ) / m := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact one_div_le_one_div_of_le hm0 (by exact_mod_cast (hle q hq).1)
      _ = G.card / m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Finset.Icc m ⌊(m : ℝ) * rexp ρ⌋₊).card / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          exact_mod_cast Finset.card_le_card fun q hq =>
            Finset.mem_Icc.mpr (hle q hq)
      _ ≤ ((m : ℝ) * rexp ρ + 1 - m) / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          have hMinLeFloorScaledMinSucc : m ≤ ⌊(m : ℝ) * rexp ρ⌋₊ + 1 := by
            have := (hle m hMinMemFilteredWindow).2
            omega
          rw [Nat.card_Icc, Nat.cast_sub hMinLeFloorScaledMinSucc, Nat.cast_add, Nat.cast_one]
          have := Nat.floor_le (by positivity : (0 : ℝ) ≤ m * rexp ρ)
          linarith
      _ = (rexp ρ - 1) + 1 / m := by field_simp; ring
      _ ≤ 2 * ρ + rexp (-A * t) := by
          have h1 : rexp ρ - 1 ≤ 2 * ρ := by
            have := Real.abs_exp_sub_one_le (x := ρ) (by rw [abs_of_pos hRhoNonneg]; exact hEnlargedRadiusBound)
            rw [abs_of_pos hRhoNonneg] at this
            exact (le_abs_self _).trans this
          have h2 : 1 / (m : ℝ) ≤ rexp (-A * t) := by
            rw [neg_mul, Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos _) hm1
          linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  have hRestrictedRelation : ∑ k ∈ Finset.range (⌊|B| * t / η⌋₊ + 1),
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤
      (|B| / η * t + 1) * (2 * ρ + rexp (-A * t)) := by
    refine (Finset.sum_le_sum fun k _ => hFiberCardOrComparison k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ |B| * t / η)
    push_cast
    have e : |B| * t / η = |B| / η * t := by ring
    linarith
  linarith

/-- Reciprocal mass in power windows supplies an element between exponential endpoints for all sufficiently large times. -/
theorem HasReciprocalMassInPowerWindows.eventually_exists_mem_exp_window {𝒬 : Set ℕ} (h : HasReciprocalMassInPowerWindows 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hab] with t hsum
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  have hSideCondition : ∑ q ∈ Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊ with q ∈ 𝒬, (1 : ℝ) / q ≠ 0 :=
    (lt_of_lt_of_le hc hsum).ne'
  obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSideCondition
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  refine ⟨q, hq.2, ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.ceil_le.mp hq.1.1
  · rw [mul_comm]
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology NumberField


theorem exists_subexp_reduction {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (hPrimaryStepRepresentation : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + Real.log q) - S t| ≤ C * rexp (-σ * t))
    {η : ℝ} (hη : 0 < η) (hLogarithmicWidthBound : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ in atTop,
      (∃ p' : ℝ, 2 * p ≤ p' ∧ p' ≤ 2 * p + 1 ∧ |S p' - S p| ≤ K * rexp (-(σ / 4) * p)) ∧
        ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 1 → |S s - S p| ≤ K * rexp (-(σ / 4) * p) + L * η := by
  obtain ⟨B, hB⟩ := eventually_exists_exp_window_log_gap hPowerWindowReciprocalMass (by positivity : 0 < 3 * A) hη (by positivity : 0 < σ / 2)
  obtain ⟨C, hC⟩ := hPrimaryStepRepresentation B
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  set C₀ := max C 0 with hC₀
  have hBaseBoundConstantNonneg : 0 ≤ C₀ := le_max_right _ _
  refine ⟨2 * C₀, by positivity, ?_⟩
  have hScaledPairingBound : ∀ᶠ p : ℝ in atTop, (p + 2) * rexp (-(σ / 4) * p) ≤ 1 := by
    have hlim := (tendsto_mul_exp_neg_rate_atTop_zero (by positivity : 0 < σ / 4)).add
      ((tendsto_exp_neg_rate_atTop_zero (by positivity : 0 < σ / 4)).const_mul 2)
    rw [mul_zero, add_zero] at hlim
    exact (hlim.congr fun p => by ring).eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hB, hScaledPairingBound, eventually_ge_atTop (max T 3)]
    with p ⟨q, hq, q', hq', h1, h2, h3, h4, h5, hTerminalRelation⟩ hMappedStepMeasurable hp
  have hpT : T ≤ p := (le_max_left _ _).trans hp
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hp
  have hp0 : 0 < p := by linarith
  set d := Real.log ((q' : ℝ) / q) with hd
  have hDenominatorCondition : 0 < d := lt_of_lt_of_le (Real.exp_pos _) h5
  have hDerivedBoundOrVanishing : d ≤ 1 := hTerminalRelation.trans hLogarithmicWidthBound
  have hScalarSignOrAnnihilation : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
  have hSecondWindowElementPos : (0 : ℝ) < q' := lt_of_lt_of_le (Real.exp_pos _) h3
  have hSelectedPointEstimate : d + Real.log q = Real.log q' := by
    rw [hd, Real.log_div hSecondWindowElementPos.ne' hScalarSignOrAnnihilation.ne']
    ring
  have hScaledErrorComparison : 3 * A ≤ B := by
    have := Real.exp_le_exp.mp (h1.trans h2)
    nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hadm : ∀ s : ℝ, p ≤ s → s ≤ 3 * p → ∀ r : ℕ, r ∈ 𝒬 → rexp (3 * A * p) ≤ r →
      (r : ℝ) ≤ rexp (B * p) → |S (s + Real.log r) - S s| ≤ C₀ * rexp (-σ * s) := by
    intro s hs1 hComplexSumBound r hr hr1 hCutoffComparison
    have e1 : rexp (A * s) ≤ r := (Real.exp_le_exp.mpr (by nlinarith)).trans hr1
    have e2 : (r : ℝ) ≤ rexp (B * s) := hCutoffComparison.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact (hT s (hpT.trans hs1) r hr e1 e2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hBaseChangeRel : ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 2 →
      |S (s + d) - S s| ≤ 2 * C₀ * rexp (-σ * p) := by
    intro s hs1 hComplexSumBound
    have a1 := hadm (s + d) (by linarith) (by linarith) q hq h1 h2
    have a2 := hadm s hs1 (by linarith) q' hq' h3 h4
    rw [add_assoc, hSelectedPointEstimate] at a1
    have val_table_size_le_pow : C₀ * rexp (-σ * (s + d)) ≤ C₀ * rexp (-σ * p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hBaseBoundConstantNonneg
    have two_mul_denom_lt_pow : C₀ * rexp (-σ * s) ≤ C₀ * rexp (-σ * p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hBaseBoundConstantNonneg
    calc |S (s + d) - S s| = |(S (s + d) - S (s + Real.log q')) + (S (s + Real.log q') - S s)| := by
          ring_nf
      _ ≤ |S (s + d) - S (s + Real.log q')| + |S (s + Real.log q') - S s| := abs_add_le _ _
      _ = |S (s + Real.log q') - S (s + d)| + |S (s + Real.log q') - S s| := by rw [abs_sub_comm]
      _ ≤ 2 * C₀ * rexp (-σ * p) := by linarith
  have hMeshPointDiscrepancyBound : ∀ j : ℕ, p + j * d ≤ 2 * p + 2 →
      |S (p + j * d) - S p| ≤ j * (2 * C₀ * rexp (-σ * p)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hj' : p + j * d ≤ 2 * p + 2 := by nlinarith
      have hj0 : (0 : ℝ) ≤ j * d := by positivity
      have e := hBaseChangeRel (p + j * d) (by linarith) hj'
      have e' := ih hj'
      rw [show p + j * d + d = p + (j + 1) * d by ring] at e
      calc |S (p + (j + 1) * d) - S p|
          = |(S (p + (j + 1) * d) - S (p + j * d)) + (S (p + j * d) - S p)| := by ring_nf
        _ ≤ |S (p + (j + 1) * d) - S (p + j * d)| + |S (p + j * d) - S p| := abs_add_le _ _
        _ ≤ (j + 1) * (2 * C₀ * rexp (-σ * p)) := by linarith
  have hInvLogGapLeExp : 1 / d ≤ rexp ((σ / 2) * p) := by
    rw [one_div_le hDenominatorCondition (Real.exp_pos _), one_div, ← Real.exp_neg]
    rw [show -(σ / 2 * p) = -(σ / 2) * p by ring]
    exact h5
  have hConfigurationEstimate : ∀ j : ℕ, (j : ℝ) ≤ (p + 2) / d →
      j * (2 * C₀ * rexp (-σ * p)) ≤ 2 * C₀ * rexp (-(σ / 4) * p) := by
    intro j hj
    have hPointwiseFormula : rexp ((σ / 2) * p) * rexp (-σ * p) =
        rexp (-(σ / 4) * p) * rexp (-(σ / 4) * p) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    calc j * (2 * C₀ * rexp (-σ * p)) ≤ (p + 2) / d * (2 * C₀ * rexp (-σ * p)) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
      _ ≤ (p + 2) * rexp ((σ / 2) * p) * (2 * C₀ * rexp (-σ * p)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hInvLogGapLeExp (by linarith)
      _ = 2 * C₀ * ((p + 2) * rexp (-(σ / 4) * p)) * rexp (-(σ / 4) * p) := by
          linear_combination (2 * C₀ * (p + 2)) * hPointwiseFormula
      _ ≤ 2 * C₀ * 1 * rexp (-(σ / 4) * p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMappedStepMeasurable (by positivity))
            (Real.exp_pos _).le
      _ = 2 * C₀ * rexp (-(σ / 4) * p) := by ring
  have hDegreePowerComparison : p / d + 1 ≤ (p + 2) / d := by
    rw [add_div, show (2 : ℝ) / d = 2 * (1 / d) by ring]
    have : 1 ≤ 1 / d := by rw [le_div_iff₀ hDenominatorCondition]; linarith
    linarith
  refine ⟨⟨p + ⌈p / d⌉₊ * d, ?_, ?_, ?_⟩, ?_⟩
  · have := Nat.le_ceil (p / d)
    have : p ≤ ⌈p / d⌉₊ * d := by rwa [div_le_iff₀ hDenominatorCondition] at this
    linarith
  · have := Nat.ceil_lt_add_one (div_nonneg hp0.le hDenominatorCondition.le)
    have : (⌈p / d⌉₊ : ℝ) * d < p + d := by
      have h' := mul_lt_mul_of_pos_right this hDenominatorCondition
      rw [add_mul, div_mul_cancel₀ _ hDenominatorCondition.ne', one_mul] at h'
      exact h'
    linarith
  · have hlt := Nat.ceil_lt_add_one (div_nonneg hp0.le hDenominatorCondition.le)
    have hN : (⌈p / d⌉₊ : ℝ) ≤ (p + 2) / d := by linarith
    have hConstructionEq : (⌈p / d⌉₊ : ℝ) * d ≤ p + 2 := by rwa [le_div_iff₀ hDenominatorCondition] at hN
    exact (hMeshPointDiscrepancyBound _ (by linarith)).trans (hConfigurationEstimate _ hN)
  · intro s hs1 hComplexSumBound
    set j := ⌊(s - p) / d⌋₊ with hj
    have hCountablySpanningIci : 0 ≤ (s - p) / d := div_nonneg (by linarith) hDenominatorCondition.le
    have hj1 : (j : ℝ) ≤ (s - p) / d := Nat.floor_le hCountablySpanningIci
    have hj2 : (s - p) / d < j + 1 := Nat.lt_floor_add_one _
    have hActiveInequality : (j : ℝ) * d ≤ s - p := by rwa [le_div_iff₀ hDenominatorCondition] at hj1
    have hOffsetLtNextMeshPoint : s - p < (j + 1) * d := by rwa [div_lt_iff₀ hDenominatorCondition] at hj2
    have hj0 : (0 : ℝ) ≤ j * d := by positivity
    have hjc : (j : ℝ) ≤ (p + 2) / d :=
      hj1.trans (div_le_div_of_nonneg_right (by linarith) hDenominatorCondition.le)
    have w := (hMeshPointDiscrepancyBound j (by linarith)).trans (hConfigurationEstimate j hjc)
    have hl : dist (S s) (S (p + j * d)) ≤ L * dist s (p + j * d) :=
      hS.dist_le_mul s (Set.mem_Ici.mpr (by linarith)) (p + j * d)
        (Set.mem_Ici.mpr (by linarith))
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ s - (p + j * d))] at hl
    have hl' : L * (s - (p + j * d)) ≤ L * η :=
      mul_le_mul_of_nonneg_left (by nlinarith) L.coe_nonneg
    calc |S s - S p| = |(S s - S (p + j * d)) + (S (p + j * d) - S p)| := by ring_nf
      _ ≤ |S s - S (p + j * d)| + |S (p + j * d) - S p| := abs_add_le _ _
      _ ≤ 2 * C₀ * rexp (-(σ / 4) * p) + L * η := by linarith

/-- A Lipschitz function with exponentially small increments along the prescribed logarithmic shifts converges with an error of the same exponential rate. -/
theorem tendsto_with_exp_error_of_log_shifts {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (hPrimaryStepRepresentation : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + Real.log q) - S t| ≤ C * rexp (-σ * t)) :
    ∃ ℓ C : ℝ, Tendsto S atTop (𝓝 ℓ) ∧ ∀ᶠ t : ℝ in atTop, |S t - ℓ| ≤ C * rexp (-σ * t) := by
  have hDiscrepancyCauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set η := min 1 (ε / (2 * ((L : ℝ) + 1))) with hErrorScaleDef
    have hZeroTermFiniteOrScalePos : (0 : ℝ) ≤ L := L.coe_nonneg
    have hEtaPos : 0 < η := lt_min one_pos (by positivity)
    have hLogarithmicWidthBound : η ≤ 1 := min_le_left _ _
    have hGridThresholdBound : (L : ℝ) * η < ε / 2 := by
      have hErrorScaleLe : η ≤ ε / (2 * ((L : ℝ) + 1)) := min_le_right _ _
      calc (L : ℝ) * η ≤ L * (ε / (2 * ((L : ℝ) + 1))) := mul_le_mul_of_nonneg_left hErrorScaleLe hZeroTermFiniteOrScalePos
        _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    obtain ⟨K, hK0, hEventuallyDoubleWindowBounds⟩ := exists_subexp_reduction hS hPowerWindowReciprocalMass hA hσ hPrimaryStepRepresentation hEtaPos hLogarithmicWidthBound
    obtain ⟨T, hT⟩ := eventually_atTop.1 hEventuallyDoubleWindowBounds
    have hr : ∀ᶠ t : ℝ in atTop, rexp (-(σ / 4) * t) ≤ 1 / 2 ∧
        K * (2 * rexp (-(σ / 4) * t)) < ε / 2 := by
      have h1 := tendsto_exp_neg_rate_atTop_zero (by positivity : 0 < σ / 4)
      have h2 := (h1.const_mul 2).const_mul K
      rw [mul_zero, mul_zero] at h2
      exact (h1.eventually (ge_mem_nhds (by norm_num))).and
        (h2.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨t, ⟨hr1, hCutoffComparison⟩, htT⟩ := (hr.and (eventually_ge_atTop (max T 1))).exists
    have hStartAboveThreshold : T ≤ t := (le_max_left _ _).trans htT
    have hAlmostEverywhereCondition : 1 ≤ t := (le_max_right _ _).trans htT
    set r := rexp (-(σ / 4) * t) with radiusOrDecayDef
    have hr0 : 0 < r := Real.exp_pos _
    choose! hParallelToFirstPair hNextTimeGeDouble hNextTimeLeDoubleAddOne hNextStepExpBound using fun p (hp : T ≤ p) => (hT p hp).1
    set P : ℕ → ℝ := fun k => hParallelToFirstPair^[k] t with hP
    have hPs : ∀ k : ℕ, P (k + 1) = hParallelToFirstPair (P k) := fun k => Function.iterate_succ_apply' hParallelToFirstPair k t
    have hIterateLinearLowerBound : ∀ k : ℕ, t + k * t ≤ P k := by
      intro k
      induction k with
      | zero => simp [hP]
      | succ k ih =>
        rw [hPs]
        push_cast
        have hIndexPos : (0 : ℝ) ≤ k * t := by positivity
        have := hNextTimeGeDouble (P k) (hStartAboveThreshold.trans (by linarith))
        linarith
    have hStartLeIterate : ∀ k : ℕ, t ≤ P k := fun k => by
      have := hIterateLinearLowerBound k
      have hIndexPos : (0 : ℝ) ≤ k * t := by positivity
      linarith
    have hIterateExpLeGeometric : ∀ k : ℕ, rexp (-(σ / 4) * P k) ≤ r ^ (k + 1) := by
      intro k
      rw [radiusOrDecayDef, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (hIterateLinearLowerBound k) (by positivity : (0 : ℝ) ≤ σ / 4)
      push_cast
      nlinarith
    have hGeomOrGeodesic : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ (j + 1) ≤ 2 * r := by
      intro n
      have e := geom_sum_mul r n
      have hsum : ∑ j ∈ Finset.range n, r ^ (j + 1) = r * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hGeomPartialSumNonneg : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
        Finset.sum_nonneg fun j _ => pow_nonneg hr0.le j
      have hg : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
        have := pow_nonneg hr0.le n
        linarith
      have hg' : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
        nlinarith [mul_nonneg hGeomPartialSumNonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - r)]
      rw [hsum]
      nlinarith
    have hinv : ∀ k : ℕ, |S (P k) - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) ∧
        ∀ s : ℝ, t ≤ s → s ≤ P k →
          |S s - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) + L * η := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
        refine ⟨by simp [hP], fun s hs1 hComplexSumBound => ?_⟩
        have hst : s = t := le_antisymm (by simpa [hP] using hComplexSumBound) hs1
        rw [hst, sub_self, abs_zero]
        positivity
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have hTPowKPos : T ≤ P k := hStartAboveThreshold.trans (hStartLeIterate k)
        obtain ⟨-, hPlacedEqualityTensorValuation⟩ := hT (P k) hTPowKPos
        have hIterateStepGeomBound : |S (P (k + 1)) - S (P k)| ≤ K * r ^ (k + 1) := by
          rw [hPs]
          exact (hNextStepExpBound _ hTPowKPos).trans (mul_le_mul_of_nonneg_left (hIterateExpLeGeometric k) hK0)
        have hpos : 0 ≤ K * r ^ (k + 1) := by positivity
        rw [Finset.sum_range_succ, mul_add]
        refine ⟨?_, fun s hs1 hComplexSumBound => ?_⟩
        · calc |S (P (k + 1)) - S t| ≤ |S (P (k + 1)) - S (P k)| + |S (P k) - S t| :=
                abs_sub_le _ _ _
            _ ≤ _ := by linarith
        · rcases le_total s (P k) with hs | hs
          · have := ih2 s hs1 hs
            linarith
          · have hApproximationRadiusSqEq : s ≤ 2 * P k + 1 := by
              rw [hPs] at hComplexSumBound
              linarith [hNextTimeLeDoubleAddOne _ hTPowKPos]
            have hb := hPlacedEqualityTensorValuation s hs hApproximationRadiusSqEq
            have hb' : K * rexp (-(σ / 4) * P k) ≤ K * r ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (hIterateExpLeGeometric k) hK0
            calc |S s - S t| ≤ |S s - S (P k)| + |S (P k) - S t| := abs_sub_le _ _ _
              _ ≤ _ := by linarith
    refine ⟨t, fun n hn => ?_⟩
    rw [Real.dist_eq]
    obtain ⟨-, h2⟩ := hinv ⌈n⌉₊
    have hDepthLogPrimeBudget : n ≤ P ⌈n⌉₊ := by
      have h3 := hIterateLinearLowerBound ⌈n⌉₊
      have h4 := Nat.le_ceil n
      have h5 : (0 : ℝ) ≤ ((⌈n⌉₊ : ℕ) : ℝ) * (t - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have hTerminalRelation := h2 n hn hDepthLogPrimeBudget
    have h7 := mul_le_mul_of_nonneg_left (hGeomOrGeodesic ⌈n⌉₊) hK0
    linarith
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hDiscrepancyCauchy
  obtain ⟨B₀, hB₀⟩ := hPowerWindowReciprocalMass.eventually_exists_mem_exp_window hA
  obtain ⟨C, hC⟩ := hPrimaryStepRepresentation B₀
  have hSupportedStepsIncluded : ∀ᶠ t : ℝ in atTop, ∃ t' ≥ t + 1, |S t' - S t| ≤ C * rexp (-σ * t) := by
    filter_upwards [hB₀, hC, eventually_ge_atTop (1 / A)] with t ⟨q, hq, h1, h2⟩ hScaleLeThreshold ht
    refine ⟨t + Real.log q, ?_, hScaleLeThreshold q hq h1 h2⟩
    have log_node_abs_le_sq : A * t ≤ Real.log q := by
      rw [← Real.log_exp (A * t)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have hAdmissibleFactors : 1 ≤ A * t := by
      rw [div_le_iff₀ hA] at ht
      linarith
    linarith
  obtain ⟨C₁, hC₁⟩ := limit_sub_le_of_forward_increments hσ one_pos hℓ
    (hSupportedStepsIncluded.mono fun t ⟨t', ht', h⟩ => ⟨t', ht', (le_abs_self _).trans h⟩)
  obtain ⟨C₂, hC₂⟩ := limit_sub_le_of_forward_increments (G := fun t => -S t) hσ one_pos hℓ.neg
    (hSupportedStepsIncluded.mono fun t ⟨t', ht', h⟩ => ⟨t', ht', by
      show -S t' - -S t ≤ _
      rw [abs_sub_comm] at h
      linarith [le_abs_self (S t - S t')]⟩)
  refine ⟨ℓ, |C₁| + |C₂|, hℓ, ?_⟩
  filter_upwards [hC₁, hC₂] with t h1 h2
  have he := (Real.exp_pos (-σ * t)).le
  have e1 : C₁ * rexp (-σ * t) ≤ (|C₁| + |C₂|) * rexp (-σ * t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg C₂]) he
  have e2 : C₂ * rexp (-σ * t) ≤ (|C₁| + |C₂|) * rexp (-σ * t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂, abs_nonneg C₁]) he
  rw [abs_le]
  constructor <;> linarith

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

/-- The smoothed weighted prime discrepancy is Lipschitz on nonnegative times for weights and centering parameter in the unit interval. -/
theorem exists_lipschitz_weighted_discrepancy {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (smoothedWeightedPrimeDiscrepancy a α) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOn_weighted_discrep ha ha' hα hα'
  exact exists_lipschitzOn_exp_mixture (fun k => by fin_cases k <;> norm_num) hL

/-- The smoothed prime discrepancy is Lipschitz on nonnegative times. -/
theorem exists_lipschitz_prime_discrepancy :
    ∃ L : NNReal, LipschitzOnWith L smoothedPrimeDiscrepancy (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOn_prime_discrep
  exact exists_lipschitzOn_exp_mixture (fun k => by fin_cases k <;> norm_num) hL

/-- Continuity on the nonnegative ray and an integrable bound on the norm past a threshold imply integrability on the positive ray. -/
theorem integrable_on_pos_of_tail_norm_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (hg.mono_set (Set.Ioi_subset_Ioi ht₀))
      ((hf.mono fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact le_of_lt (lt_of_le_of_lt ht₀ ht)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t (le_of_lt ht)

/-- A weighted prime grid estimate gives each class a centering constant whose smoothed discrepancy error is exponentially integrable below the grid exponent. -/
theorem exp_integrable_of_weighted_prime_grid {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hSubgradBound : IsPrimeShareDistribution sh) {𝒬 : Set ℕ} (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : HasWeightedPrimeGridEstimate sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |smoothedWeightedPrimeDiscrepancy (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact hn1
  set S : Γ → ℝ → ℝ := fun c => smoothedWeightedPrimeDiscrepancy (sh c) (1 / Fintype.card Γ) with hScaleSumDef
  set E := smoothedWeightedPrimeDiscrepancy (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 with hE
  choose finiteBlockLattice hDualCompSum using fun c => exists_lipschitz_weighted_discrepancy (hSubgradBound.1 c) (hSubgradBound.distribution_entry_le_one c) hα hα'
  obtain ⟨ShareFourCycleChannel, hSuccLeScaledExponent⟩ := exists_lipschitz_prime_discrepancy
  have hExpansionFormula := one_sided_prime_estimate_of_grid hSubgradBound hPowerWindowReciprocalMass hδ base_error_le_comparison_error h
  obtain ⟨selectedIndex, hSelectedIndexCondition⟩ := exists_integrable_weighted_discrep_tail hδ base_error_le_comparison_error hExpansionFormula
  obtain ⟨C₀, hC₀⟩ := exp_decay_of_lipschitz_weighted_L1 hSuccLeScaledExponent (by linarith : (0 : ℝ) ≤ δ / 2)
    (hSelectedIndexCondition (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := exists_limit_finite_weight_discrep (fun p => (hSubgradBound.prime_share_complement_bounds p).1)
    (fun p => (hSubgradBound.prime_share_complement_bounds p).2) hSubgradBound.finite_support_prime_share_complement
  have hT : ∀ t, 0 ≤ t → ∑ c, S c t = smoothedPrimeDiscrepancy t - E t := fun t ht => by
    rw [smoothed_prime_discrep_eq_share_sum hSubgradBound ht]
    ring
  have hAbsDiscrepancyBoundFromOne : ∀ t, 1 ≤ t →
      |∑ c, S c t - (selectedIndex - m)| ≤ |smoothedPrimeDiscrepancy t - selectedIndex| + |C₁| * (t * rexp (-t)) := by
    intro t ht
    rw [hT t (by linarith)]
    have h2 := hC₁ t ht
    have h3 : C₁ * t * rexp (-t) ≤ |C₁| * (t * rexp (-t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc |smoothedPrimeDiscrepancy t - E t - (selectedIndex - m)| = |(smoothedPrimeDiscrepancy t - selectedIndex) - (E t - m)| := by
          ring_nf
      _ ≤ |smoothedPrimeDiscrepancy t - selectedIndex| + |E t - m| := abs_sub _ _
      _ ≤ |smoothedPrimeDiscrepancy t - selectedIndex| + |C₁| * (t * rexp (-t)) := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (selectedIndex - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (hAbsDiscrepancyBoundFromOne t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    have a1 : C₀ * rexp (-(δ / 2 / 2) * t) ≤ |C₀| * rexp (-(δ / 4) * t) := by
      rw [show δ / 2 / 2 = δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : t * rexp (-t) ≤ 1 / (1 - δ / 4) * rexp (-(δ / 4) * t) := by
      have hm := LaplaceContinuation.mul_exp_neg_le_exp_half (δ := 1 - δ / 4) (t := t) (by linarith)
      have e : rexp (-t) = rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    have a2 : |C₁| * (t * rexp (-t)) ≤ |C₁| * (1 / (1 - δ / 4)) * rexp (-(δ / 4) * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [a1, a2, h1]
  obtain ⟨A, hA1, hUniformUpperOrConvexity⟩ := HasWeightedPrimeGridEstimate.eventually_log_discrep_increment_le hSubgradBound (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + Real.log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := hUniformUpperOrConvexity B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht hAlmostEverywhereCondition q hq hShiftDataOrModulusBound hModulusFactorRel
    have hLogModulusLeTime : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hImageFactorization := fun c' => ht q hq hShiftDataOrModulusBound hModulusFactorRel c'
    have hUniformFamilyEstimate : rexp (-δ * t) ≤ rexp (-(δ / 4) * t) := Real.exp_le_exp.2 (by nlinarith)
    have hShiftedDecayLeUnshifted : rexp (-(δ / 4) * (t + Real.log q)) ≤ rexp (-(δ / 4) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hSummationOrLowerBound := abs_le.1 (hC₂ t hAlmostEverywhereCondition)
    have hTermwiseComparison := abs_le.1 (hC₂ (t + Real.log q) (by linarith))
    have hSumSplitAtClass := Finset.add_sum_erase Finset.univ
      (fun c' => S c' (t + Real.log q) - S c' t) (Finset.mem_univ c)
    have hsum : ∑ c', (S c' (t + Real.log q) - S c' t) =
        (∑ c', S c' (t + Real.log q) - (selectedIndex - m)) - (∑ c', S c' t - (selectedIndex - m)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hFunctionalEquationData : ∑ c' ∈ Finset.univ.erase c, (S c' (t + Real.log q) - S c' t) ≤
        Fintype.card Γ * (|C| * rexp (-δ * t)) := by
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => (hImageFactorization c').trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        _ ≤ ∑ _c' : Γ, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have f1 : C₂ * rexp (-(δ / 4) * t) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have f2 : C₂ * rexp (-(δ / 4) * (t + Real.log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hShiftedDecayLeUnshifted (abs_nonneg _))
    have hPairingAdditivityOrBound : Fintype.card Γ * (|C| * rexp (-δ * t)) ≤
        |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have := mul_le_mul_of_nonneg_left hUniformFamilyEstimate (mul_nonneg (abs_nonneg C) hn.le)
      linarith
    have hProductBudget : C * rexp (-δ * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have g1 : C * rexp (-δ * t) ≤ |C| * rexp (-(δ / 4) * t) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hUniformFamilyEstimate (abs_nonneg _))
      have g2 : |C| * rexp (-(δ / 4) * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
        have := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(δ / 4) * t)).le)
        linarith
      linarith
    have hc' := hImageFactorization c
    rw [abs_le]
    constructor
    · nlinarith [hSumSplitAtClass, hsum, hFunctionalEquationData, f1, f2, hPairingAdditivityOrBound, hSummationOrLowerBound, hTermwiseComparison]
    · nlinarith [hc', hProductBudget, abs_nonneg C₂, Real.exp_pos (-(δ / 4) * t)]
  have hlim : ∀ c, ∃ ℓ : ℝ, Tendsto (S c) atTop (𝓝 ℓ) := by
    intro c
    obtain ⟨ℓ, _, hℓ, _⟩ := tendsto_with_exp_error_of_log_shifts (hDualCompSum c) hPowerWindowReciprocalMass (by linarith : (0 : ℝ) < A)
      (by linarith : (0 : ℝ) < δ / 4) (hshift c)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using hlim
  have hUniformPointwiseBound : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := hPowerWindowReciprocalMass.eventually_exists_prime_in_power_window (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := hUniformUpperOrConvexity B
    refine limit_sub_le_of_forward_increments (C := C) hδ (Real.log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)]
      with t hScaledProfileOrWitness hShiftedBaseClosed hAlmostEverywhereCondition
    obtain ⟨q, hq, hShiftDataOrModulusBound, hModulusFactorRel⟩ := hScaledProfileOrWitness
    have eA : rexp t ^ A = rexp (A * t) := by rw [← Real.exp_mul, mul_comm]
    have eB : rexp t ^ B = rexp (B * t) := by rw [← Real.exp_mul, mul_comm]
    rw [eA] at hShiftDataOrModulusBound
    rw [eB] at hModulusFactorRel
    refine ⟨t + Real.log q, ?_, hShiftedBaseClosed q hq hShiftDataOrModulusBound hModulusFactorRel c⟩
    have h2 : (2 : ℝ) ≤ q := by
      have := Real.add_one_le_exp (A * t)
      nlinarith
    have := Real.log_le_log (by norm_num) h2
    linarith
  choose D hD using hUniformPointwiseBound
  have hTailSumConverges : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (∑ c, ℓ c)) :=
    tendsto_finsetSum _ fun c _ => hℓ c
  have hScaledDecayTendstoZero : Tendsto (fun t : ℝ => C₂ * rexp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(δ / 4) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂
  have hClassSumTendstoExplicitLimit : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (selectedIndex - m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hScaledDecayTendstoZero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.dist_eq]
    exact hC₂ t ht
  have hFirstCoordinateFactorsThroughTest : ∑ c, ℓ c = selectedIndex - m := tendsto_nhds_unique hTailSumConverges hClassSumTendstoExplicitLimit
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (Filter.eventually_all.2 hD)
  set sumAbsClassConstants := ∑ c, |D c| with hRestrictionWitness
  have hSumAbsClassConstantsNonneg : 0 ≤ sumAbsClassConstants := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ t ≥ max t₁ 1, |S c t - ℓ c| ≤
      |smoothedPrimeDiscrepancy t - selectedIndex| + |C₁| * (t * rexp (-t)) + sumAbsClassConstants * rexp (-δ * t) := by
    intro t ht
    have hAlmostEverywhereCondition : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have hOneLeTimeReal : 1 ≤ t := le_trans (le_max_right _ _) ht
    have hContinuity := ht₁ t hAlmostEverywhereCondition
    have hab : ∀ c', D c' * rexp (-δ * t) ≤ |D c'| * rexp (-δ * t) := fun c' =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hle : |D c| * rexp (-δ * t) ≤ sumAbsClassConstants * rexp (-δ * t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))
        (Real.exp_pos _).le
    have hSumSplitAtClass := Finset.add_sum_erase Finset.univ (fun c' => S c' t - ℓ c') (Finset.mem_univ c)
    have hsum : ∑ c', (S c' t - ℓ c') = ∑ c', S c' t - (selectedIndex - m) := by
      rw [Finset.sum_sub_distrib, hFirstCoordinateFactorsThroughTest]
    have hFunctionalEquationData : -(∑ c' ∈ Finset.univ.erase c, (S c' t - ℓ c')) ≤ sumAbsClassConstants * rexp (-δ * t) := by
      rw [← Finset.sum_neg_distrib]
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => by linarith [hContinuity c', hab c']
        _ ≤ ∑ c' : Γ, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = sumAbsClassConstants * rexp (-δ * t) := by rw [hRestrictionWitness, Finset.sum_mul]
    have hAuxiliaryGrowthCondition := abs_le.1 ((hAbsDiscrepancyBoundFromOne t hOneLeTimeReal).trans le_rfl)
    have hk := abs_nonneg (smoothedPrimeDiscrepancy t - selectedIndex)
    have hMajorantConstantLower : 0 ≤ |C₁| * (t * rexp (-t)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [abs_le]
    constructor
    · linarith [hContinuity c, hab c, hle]
    · linarith [hAuxiliaryGrowthCondition.2, hFunctionalEquationData, hSumSplitAtClass, hsum]
  refine ⟨ℓ c, fun σ hσ => ?_⟩
  have hcont : ContinuousOn (fun t => |S c t - ℓ c| * rexp (σ * t)) (Set.Ici 0) :=
    (((hDualCompSum c).continuousOn.sub continuousOn_const).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hσ1 : 0 < 1 - σ := by linarith
  have hg : IntegrableOn (fun t => |smoothedPrimeDiscrepancy t - selectedIndex| * rexp (σ * t) +
      |C₁| * (t * rexp (-((1 - σ) * t))) + sumAbsClassConstants * rexp (-(δ - σ) * t)) (Set.Ioi 0) :=
    ((hSelectedIndexCondition σ hσ).add ((integrable_pos_mul_exp_decay hσ1).const_mul _)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul _)
  refine integrable_on_pos_of_tail_norm_le hcont hg (le_trans zero_le_one (le_max_right t₁ 1))
    fun t ht => ?_
  have hb := hbound t ht
  have e1 : t * rexp (-t) * rexp (σ * t) = t * rexp (-((1 - σ) * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : rexp (-δ * t) * rexp (σ * t) = rexp (-(δ - σ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos (σ * t)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
  have := mul_le_mul_of_nonneg_right hb hpos.le
  calc |S c t - ℓ c| * rexp (σ * t) ≤
      (|smoothedPrimeDiscrepancy t - selectedIndex| + |C₁| * (t * rexp (-t)) + sumAbsClassConstants * rexp (-δ * t)) * rexp (σ * t) :=
        this
    _ = _ := by
      rw [add_mul, add_mul, mul_assoc |C₁|, e1, mul_assoc sumAbsClassConstants, e2]

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology Set

/-- Agreement on an open set away from 1, 2, and 3 extends to each point there where both functions are continuous. -/
theorem eq_at_of_eq_off_one_two_three {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {s₀ : ℂ}
    (hs₀ : s₀ ∈ U) (hf : ContinuousAt f s₀) (hg : ContinuousAt g s₀)
    (h : ∀ s ∈ U, s ≠ 1 → s ≠ 2 → s ≠ 3 → f s = g s) : f s₀ = g s₀ := by
  have hSideCondition : ∀ k : ℂ, ∀ᶠ s in 𝓝[≠] s₀, s ≠ k := by
    intro k
    by_cases hk : s₀ = k
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hk)
  have hEventuallyLocal : f =ᶠ[𝓝[≠] s₀] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀), hSideCondition 1, hSideCondition 2,
      hSideCondition 3] with s hs h1 h2 h3
    exact h s hs h1 h2 h3
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hEventuallyLocal.symm)

/-- Exponential integrability of the centered discrepancy extends the pole-subtracted logarithmically weighted prime series holomorphically to Re w > 1 − δ. -/
theorem exists_weighted_prime_series_extension {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |smoothedWeightedPrimeDiscrepancy a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOn_weighted_discrep ha ha' hα hα'
  set D := integratedWeightedPrimeDiscrepancy a α with hD
  set S := smoothedWeightedPrimeDiscrepancy a α with hS
  have hScaleSumDef : S = expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D := rfl
  have hMixtureExponentsPos : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  obtain ⟨L', hL'⟩ := exists_lipschitzOn_exp_mixture (a := ![12, -24, 12]) hMixtureExponentsPos hL
  rw [← hScaleSumDef] at hL'
  have hSc : ContinuousOn S (Ioi 0) := hL'.continuousOn.mono Ioi_subset_Ici_self
  set R : ℂ → ℂ := LaplaceContinuation.halfLineLaplace (fun t => ((S t - ℓ : ℝ) : ℂ)) with hR
  have hRemainderExpDampedIntegrable : ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn (hSc.sub continuousOn_const)).mul
        (by fun_prop)
    refine (hint (-σ) (by linarith)).mono' hmeas (ae_of_all _ fun t => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp
  have hAuxiliaryEstimate : DifferentiableOn ℂ R {s : ℂ | -δ < s.re} := LaplaceContinuation.differentiableOn_half_line_laplace hRemainderExpDampedIntegrable
  set discrepancyLaplace : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) with hDiscrepancyLaplaceDef
  have hDiscrepancyExpDampedIntegrable : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => (D t : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have h1 := LaplaceTails.integrableOn_laplace_of_lipschitz (LaplaceTails.lipschitzWith_comp_max_zero hL)
      (z := (σ : ℂ)) (by simpa using hσ)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) < t := ht
    simp only [max_eq_left ht'.le]
  have hDiscrepancyLaplaceDiffOn : DifferentiableOn ℂ discrepancyLaplace {s : ℂ | 0 < s.re} := LaplaceContinuation.differentiableOn_half_line_laplace hDiscrepancyExpDampedIntegrable
  have hDualCompSum : ∀ s : ℂ, 0 < s.re →
      ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t) = ℓ / s + R s := by
    intro s hs
    have hR1 : IntegrableOn (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      LaplaceContinuation.integrableOn_cexp_of_real_laplace hRemainderExpDampedIntegrable (by linarith)
    have hE : IntegrableOn (fun t : ℝ => (ℓ : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).const_mul _
    have hsplit : ∀ t : ℝ, (S t : ℂ) * Complex.exp (-s * t) =
        ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) + (ℓ : ℂ) * Complex.exp (-s * t) := by
      intro t
      push_cast
      ring
    have hRs : R s = ∫ t in Ioi (0 : ℝ), ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) := rfl
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    simp_rw [hsplit]
    rw [integral_add hR1 hE, integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0, ← hRs]
    field_simp
    simp
    ring
  have hNormEstimate : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s ≠ 2 → s ≠ 3 →
      discrepancyLaplace s = ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
        (12 * discrepancyLaplace 1 * ((2 - s) * (3 - s)) - 24 * discrepancyLaplace 2 * ((1 - s) * (3 - s)) +
          12 * discrepancyLaplace 3 * ((1 - s) * (2 - s)))) / 24 := by
    intro s hs h1 h2 h3
    have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
      intro k
      fin_cases k <;> simpa
    have hPointwiseFormula := laplace_exp_mixture_eq_sum (a := ![12, -24, 12]) hMixtureExponentsPos hL hs hsr
    rw [← hScaleSumDef, hDualCompSum s hs] at hPointwiseFormula
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg] at hPointwiseFormula
    have e1 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-1 * t)) = discrepancyLaplace 1 := rfl
    have e2 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-2 * t)) = discrepancyLaplace 2 := rfl
    have hFirstDerivedBound : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-3 * t)) = discrepancyLaplace 3 := rfl
    have hRayEventualEstimate : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) = discrepancyLaplace s := rfl
    rw [e1, e2, hFirstDerivedBound, hRayEventualEstimate] at hPointwiseFormula
    have hNormalizationStep : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h2' : (2 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have hPullbackComparison : (3 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    rw [hPointwiseFormula]
    field_simp
    ring
  set G : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
    (12 * discrepancyLaplace 1 * ((2 - s) * (3 - s)) - 24 * discrepancyLaplace 2 * ((1 - s) * (3 - s)) +
      12 * discrepancyLaplace 3 * ((1 - s) * (2 - s)))) / 24 with hG
  have hPointwiseSquaredBound : ∀ s : ℂ, 0 < s.re → discrepancyLaplace s = G s := by
    intro s₀ hs₀
    have hs0 : s₀ ≠ 0 := by
      rintro rfl
      simp at hs₀
    have hRemainderTransformDiffAt : DifferentiableAt ℂ R s₀ :=
      hAuxiliaryEstimate.differentiableAt ((LaplaceContinuation.isOpen_re_gt_half_plane (-δ)).mem_nhds (by simp only [mem_ofPred_eq]; linarith))
    have hDiscrepancyLaplaceDiffAt : DifferentiableAt ℂ discrepancyLaplace s₀ :=
      hDiscrepancyLaplaceDiffOn.differentiableAt ((LaplaceContinuation.isOpen_re_gt_half_plane 0).mem_nhds hs₀)
    refine eq_at_of_eq_off_one_two_three (LaplaceContinuation.isOpen_re_gt_half_plane 0) hs₀ hDiscrepancyLaplaceDiffAt.continuousAt
      ?_ (fun s hs h1 h2 h3 => hNormEstimate s hs h1 h2 h3)
    have hc : ContinuousAt (fun s : ℂ => ℓ / s + R s) s₀ :=
      (continuousAt_const.div continuousAt_id hs0).add hRemainderTransformDiffAt.continuousAt
    simp only [hG]
    fun_prop
  set V : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) +
    s * (12 * discrepancyLaplace 1 * ((2 - s) * (3 - s)) - 24 * discrepancyLaplace 2 * ((1 - s) * (3 - s)) +
      12 * discrepancyLaplace 3 * ((1 - s) * (2 - s)))) / 24 with hV
  have hExtendedScaledTransformDiff : DifferentiableOn ℂ V {s : ℂ | -δ < s.re} := by
    intro s hs
    have hRemainderTransformDiffAt : DifferentiableAt ℂ R s := hAuxiliaryEstimate.differentiableAt ((LaplaceContinuation.isOpen_re_gt_half_plane (-δ)).mem_nhds hs)
    simp only [hV]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have hScaledLaplaceEqExtension : ∀ s : ℂ, 0 < s.re → s * discrepancyLaplace s = V s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    rw [hPointwiseSquaredBound s hs]
    simp only [hG, hV]
    field_simp
  refine ⟨fun w => w ^ 2 * V (w - 1) + (w + 1) * α, ?_, ?_⟩
  · intro w hw
    have hw' : w - 1 ∈ {s : ℂ | -δ < s.re} := by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hw ⊢
      linarith
    have hScaledTransformDiffAtShift : DifferentiableAt ℂ V (w - 1) :=
      hExtendedScaledTransformDiff.differentiableAt ((LaplaceContinuation.isOpen_re_gt_half_plane (-δ)).mem_nhds hw')
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => V (w - 1)) w :=
      hScaledTransformDiffAtShift.comp w (differentiableAt_id.sub_const 1)
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · intro w hw
    have hs : 0 < (w - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hs0 : w - 1 ≠ 0 := by
      intro h0
      rw [h0] at hs
      simp at hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hw
    have hE := laplace_weighted_discrep_eq_dirichlet ha ha' (α := α) hs
    rw [sub_add_cancel] at hE
    have hPointwiseCompatibility : discrepancyLaplace (w - 1) = 1 / (w - 1) * ((w ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1)) := hE
    have h2 := hScaledLaplaceEqExtension (w - 1) hs
    rw [hPointwiseCompatibility] at h2
    simp only
    rw [← h2]
    field_simp
    ring

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology NumberField


/-- A weighted prime grid estimate extends each pole-subtracted logarithmically weighted class prime series holomorphically to Re w > 1 − δ. -/
theorem exists_class_prime_series_extension {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hSubgradBound : IsPrimeShareDistribution sh) {𝒬 : Set ℕ} (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : HasWeightedPrimeGridEstimate sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  obtain ⟨ℓ, hℓ⟩ := exp_integrable_of_weighted_prime_grid hSubgradBound hPowerWindowReciprocalMass hδ base_error_le_comparison_error h c
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu, hu'⟩ := exists_weighted_prime_series_extension (hSubgradBound.1 c) (hSubgradBound.distribution_entry_le_one c) hα hα'
    hδ hℓ
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [hu' w hw]
  push_cast
  rfl

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Complex LSeries

/-- Keeps the given complex coefficients at prime indices and sets all other coefficients to zero. -/
noncomputable def primeOnlyCoeffs (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem tsum_primes_eq_lseries_prime_only (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (primeOnlyCoeffs g) w := by
  have h0 : primeOnlyCoeffs g 0 = 0 := by simp [primeOnlyCoeffs, Nat.not_prime_zero]
  have hsupp : Function.support (fun n => term (primeOnlyCoeffs g) w n) ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra hp
    refine hn ?_
    simp only [term_def₀ h0]
    simp only [Set.mem_ofPred_eq] at hp
    simp [primeOnlyCoeffs, hp]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  rw [term_def₀ h0]
  simp [primeOnlyCoeffs, p.2]

theorem log_weight_prime_only_real_coeffs (s : ℕ → ℝ) :
    logMul (primeOnlyCoeffs fun n => (s n : ℂ)) = primeOnlyCoeffs fun n => (s n * Real.log n : ℂ) := by
  funext n
  simp only [logMul, primeOnlyCoeffs]
  split_ifs
  · rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  · simp

/-- Bounded prime coefficients give a prime-supported Dirichlet series with abscissa of absolute convergence at most one. -/
theorem abscissa_le_one_of_prime_coeff_bound {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (primeOnlyCoeffs g) ≤ 1 := by
  refine abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => ?_⟩
  simp only [primeOnlyCoeffs]
  split_ifs with hp
  · exact (hC n hp).trans (le_max_left _ _)
  · simp

/-- Logarithmic weighting preserves summability of the Dirichlet series with bounded prime coefficients on Re w > 1. -/
theorem log_weighted_prime_only_summable {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (primeOnlyCoeffs g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
    rw [abscissaOfAbsConv_logMul]
    exact (abscissa_le_one_of_prime_coeff_bound hC).trans_lt (by exact_mod_cast hw))

theorem prime_norm_le_sum_of_finite_support {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    ∀ n, n.Prime → ‖g n‖ ≤ ∑ q ∈ S, ‖g q‖ := by
  intro n hn
  by_cases h : n ∈ S
  · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
  · rw [hS n h hn, norm_zero]
    exact Finset.sum_nonneg fun q _ => norm_nonneg _

theorem prime_only_coeff_eq_zero_off_finset {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) {n : ℕ} (hn : n ∉ S) : primeOnlyCoeffs g n = 0 := by
  unfold primeOnlyCoeffs
  split_ifs with hp
  · exact hS n hn hp
  · rfl

theorem lseries_prime_only_eq_sum_of_support {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0)
    (w : ℂ) : LSeries (primeOnlyCoeffs g) w = ∑ n ∈ S, primeOnlyCoeffs g n * (n : ℂ) ^ (-w) := by
  have h0 : primeOnlyCoeffs g 0 = 0 := by simp [primeOnlyCoeffs, Nat.not_prime_zero]
  rw [LSeries, tsum_eq_sum fun n hn => by
    rw [term_def₀ h0, prime_only_coeff_eq_zero_off_finset hS hn, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n

/-- A Dirichlet series supported on finitely many primes defines an entire function. -/
theorem entire_lseries_of_finite_prime_support {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (primeOnlyCoeffs g)) := by
  have : LSeries (primeOnlyCoeffs g) = fun w => ∑ n ∈ S, primeOnlyCoeffs g n * (n : ℂ) ^ (-w) :=
    funext (lseries_prime_only_eq_sum_of_support hS)
  rw [this]
  intro w
  refine DifferentiableAt.fun_sum fun n _ => ?_
  by_cases hn : (n : ℂ) = 0
  · have : primeOnlyCoeffs g n = 0 := by
      have hn' : n = 0 := by exact_mod_cast hn
      simp [primeOnlyCoeffs, hn', Nat.not_prime_zero]
    simp [this]
  · exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Complex Filter Topology Set

theorem is_open_half_plane_re_gt (a : ℝ) : IsOpen {w : ℂ | a < w.re} :=
  isOpen_lt continuous_const continuous_re

/-- Two holomorphic functions on a right half-plane beginning below one agree there if they agree on Re w > 1. -/
theorem eq_on_half_plane_of_eq_above_one {f g : ℂ → ℂ} {a : ℝ} (ha : a < 1)
    (hf : DifferentiableOn ℂ f {w : ℂ | a < w.re}) (hg : DifferentiableOn ℂ g {w : ℂ | a < w.re})
    (hfg : ∀ w : ℂ, 1 < w.re → f w = g w) : EqOn f g {w : ℂ | a < w.re} := by
  have h2 : (2 : ℂ) ∈ {w : ℂ | a < w.re} := by
    simp only [mem_ofPred_eq, re_ofNat]
    linarith
  refine (hf.analyticOnNhd (is_open_half_plane_re_gt a)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (is_open_half_plane_re_gt a)) (convex_halfSpace_re_gt a).isPreconnected h2 ?_
  filter_upwards [(is_open_half_plane_re_gt 1).mem_nhds (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})]
    with w hw using hfg w hw

theorem half_plane_extension_margin_bounds {w : ℂ} (hw : 1 / 2 < w.re) :
    0 < max (1 / 4 : ℝ) (3 / 4 - w.re / 2) ∧ max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < 1 / 2 ∧
      1 - max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < w.re := by
  refine ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), ?_⟩
  have := le_max_right (1 / 4 : ℝ) (3 / 4 - w.re / 2)
  linarith

/-- Compatible holomorphic extensions to all the smaller right half-planes combine into one extension to Re w > 1/2. -/
theorem exists_extension_above_half_of_margins {F : ℂ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w := by
  choose! G hOriginalTagsValid hValuationComparison using h
  set d : ℂ → ℝ := fun w => max (1 / 4 : ℝ) (3 / 4 - w.re / 2) with hd
  have hRestrictedStepsAgree : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < 1 / 2 → 0 < δ₂ → δ₂ < 1 / 2 →
      EqOn (G δ₁) (G δ₂) {w : ℂ | 1 - min δ₁ δ₂ < w.re} := by
    intro δ₁ δ₂ h₁ h₁' h₂ h₂'
    refine eq_on_half_plane_of_eq_above_one (by linarith [lt_min h₁ h₂])
      ((hOriginalTagsValid δ₁ h₁ h₁').mono fun w hw => ?_) ((hOriginalTagsValid δ₂ h₂ h₂').mono fun w hw => ?_)
      fun w hw => (hValuationComparison δ₁ h₁ h₁' w hw).trans (hValuationComparison δ₂ h₂ h₂' w hw).symm
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_left δ₁ δ₂]
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_right δ₁ δ₂]
  refine ⟨fun w => G (d w) w, fun w₀ hw₀ => ?_, fun w hw => ?_⟩
  · have hCenterReAboveHalf : 1 / 2 < w₀.re := hw₀
    obtain ⟨h0, h1, h2⟩ := half_plane_extension_margin_bounds hCenterReAboveHalf
    have hopen : IsOpen ({w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re}) :=
      (is_open_half_plane_re_gt _).inter (is_open_half_plane_re_gt _)
    have hmem : w₀ ∈ {w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re} := ⟨h2, hCenterReAboveHalf⟩
    have heq : (fun w => G (d w) w) =ᶠ[𝓝 w₀] G (d w₀) := by
      filter_upwards [hopen.mem_nhds hmem] with w ⟨hw1, hCompanionIdentity⟩
      obtain ⟨hZeroIndexInstance, hIntersectionComparison, hComplementaryIdentity⟩ := half_plane_extension_margin_bounds hCompanionIdentity
      refine hRestrictedStepsAgree (d w) (d w₀) hZeroIndexInstance hIntersectionComparison h0 h1 ?_
      simp only [mem_ofPred_eq]
      rcases min_choice (d w) (d w₀) with hm | hm <;> rw [hm]
      · exact hComplementaryIdentity
      · exact hw1
    have hda : DifferentiableAt ℂ (G (d w₀)) w₀ :=
      (hOriginalTagsValid (d w₀) h0 h1).differentiableAt ((is_open_half_plane_re_gt _).mem_nhds h2)
    exact (heq.differentiableAt_iff.2 hda).differentiableWithinAt
  · have hw' : 1 / 2 < w.re := by linarith
    obtain ⟨hZeroIndexInstance, hIntersectionComparison, -⟩ := half_plane_extension_margin_bounds hw'
    exact hValuationComparison (d w) hZeroIndexInstance hIntersectionComparison w hw

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Complex Metric Filter Topology

theorem real_centered_ball_subset_half_plane {σ R : ℝ} : ball (R : ℂ) (R - σ) ⊆ {w : ℂ | σ < w.re} := by
  intro w hw
  rw [mem_ball, dist_eq] at hw
  have h := abs_re_le_norm (w - R)
  simp only [sub_re, ofReal_re] at h
  simp only [Set.mem_ofPred_eq]
  linarith [neg_abs_le (w.re - R)]

theorem mem_real_centered_ball_of_re_gt {σ : ℝ} {z : ℂ} (hz : σ < z.re) :
    z ∈ ball ((z.re + z.im ^ 2 / (z.re - σ) + 1 : ℝ) : ℂ)
      (z.re + z.im ^ 2 / (z.re - σ) + 1 - σ) := by
  set a := z.re - σ with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set R : ℝ := z.re + z.im ^ 2 / a + 1 with hR
  have hb : 0 ≤ z.im ^ 2 / a := div_nonneg (sq_nonneg _) ha0.le
  have hZeroCondition : 0 < R - σ := by rw [hR]; linarith
  rw [mem_ball, dist_eq, ← Real.sqrt_sq hZeroCondition.le, Complex.norm_def]
  refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
  rw [Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  have key : z.im ^ 2 = z.im ^ 2 / a * a := by field_simp
  nlinarith [key, sq_nonneg (z.im ^ 2 / a), mul_pos ha0 ha0]

/-- Every holomorphic function on a right half-plane has a holomorphic primitive there. -/
theorem exists_primitive_on_right_half_plane {f : ℂ → ℂ} {σ : ℝ}
    (hf : DifferentiableOn ℂ f {w : ℂ | σ < w.re}) :
    ∃ g : ℂ → ℂ, ∀ z : ℂ, σ < z.re → HasDerivAt g (f z) z := by
  have hopen : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const continuous_re
  set c : ℝ := σ + 1 with hc
  refine ⟨fun w => wedgeIntegral (c : ℂ) w f, fun z hz => ?_⟩
  set R : ℝ := z.re + z.im ^ 2 / (z.re - σ) + 1 with hR
  have hball := real_centered_ball_subset_half_plane (σ := σ) (R := R)
  have hzb : z ∈ ball (R : ℂ) (R - σ) := mem_real_centered_ball_of_re_gt hz
  have hfb : DifferentiableOn ℂ f (ball (R : ℂ) (R - σ)) := hf.mono hball
  have hd : HasDerivAt (fun w => wedgeIntegral (R : ℂ) w f) (f z) z :=
    hfb.isConservativeOn.hasDerivAt_wedgeIntegral hfb.continuousOn hzb
  have hint : ∀ a b : ℝ, σ < a → σ < b →
      IntervalIntegrable (fun x : ℝ => f (x + (0 : ℝ) * I)) MeasureTheory.volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    refine hf.continuousOn.comp (by fun_prop) fun x hx => ?_
    simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_zero, add_zero]
    rcases Set.mem_uIcc.1 hx with h | h <;> linarith [h.1]
  have hBoundaryLtCenter : σ < R := by
    have := hzb
    rw [mem_ball] at this
    linarith [dist_nonneg (x := z) (y := (R : ℂ))]
  refine (hd.const_add (∫ x : ℝ in c..R, f (x + (0 : ℝ) * I))).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  simp only [wedgeIntegral, ofReal_re, ofReal_im]
  rw [← add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (hint c R (by rw [hc]; linarith) hBoundaryLtCenter) (hint R w.re hBoundaryLtCenter hw)]

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Complex Filter Topology Set NumberField

/-- A logarithmic decomposition with the prescribed holomorphic regular part yields zero-freeness of the pole-removed Dedekind zeta function on Re w > 1/2. -/
theorem zero_free_of_zeta_log_decomposition (K : Type*) [Field K] [NumberField K] {P h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + 1 / (w - 1))) w)
    (hζ : ∀ w : ℂ, 1 < w.re → dedekindZeta K w = exp (P w + h w)) :
    HasZeroFreeHalfPlane K (1 / 2) := by
  have hMidpointCalculation := is_open_half_plane_re_gt (1 / 2)
  have hφ : DifferentiableOn ℂ (fun w => deriv h w - G w) {w : ℂ | 1 / 2 < w.re} :=
    (hh.deriv hMidpointCalculation).sub hG
  obtain ⟨U, hU⟩ := exists_primitive_on_right_half_plane hφ
  set Ψ : ℂ → ℂ := fun w => log (w - 1) + P w + h w with hΨ
  have hRegularizedLogPrimitiveDeriv : ∀ w : ℂ, 1 < w.re → HasDerivAt Ψ (deriv h w - G w) w := by
    intro w hw
    have hw1 : w - 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have log_node_abs_le_sq : HasDerivAt (fun t => log (t - 1)) (1 / (w - 1)) w :=
      ((hasDerivAt_id w).sub_const 1).clog hw1
    have hCorrectionHasDeriv : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (hMidpointCalculation.mem_nhds (by simp only [mem_ofPred_eq]; linarith))).hasDerivAt
    convert (log_node_abs_le_sq.add (hP w hw)).add hCorrectionHasDeriv using 1
    ring
  have hBaseChangeRel := is_open_half_plane_re_gt 1
  have hsub : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | 1 / 2 < w.re} := fun w hw => by
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have hD : DifferentiableOn ℂ (fun w => U w - Ψ w) {w : ℂ | 1 < w.re} := fun w hw =>
    ((hU w (hsub hw)).differentiableAt.sub (hRegularizedLogPrimitiveDeriv w hw).differentiableAt).differentiableWithinAt
  have hD' : EqOn (deriv fun w => U w - Ψ w) 0 {w : ℂ | 1 < w.re} := fun w hw => by
    have hd := ((hU w (hsub hw)).sub (hRegularizedLogPrimitiveDeriv w hw)).deriv
    rw [sub_self] at hd
    rw [Pi.zero_apply]
    exact hd
  obtain ⟨a, ha⟩ := hBaseChangeRel.exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    hD hD'
  refine ⟨fun w => exp (U w - a), fun w hw => ?_, fun w hw => ?_, fun w _ => exp_ne_zero _⟩
  · exact ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt
  · have h1 : U w - a = Ψ w := by linear_combination ha w hw
    have hw0 : w - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at this
      linarith
    simp only [h1, hΨ, hζ w hw, add_assoc, exp_add, exp_log hw0]

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Complex LSeries NumberField

open scoped Classical in
/-- Weighted Frobenius prime grid estimates for all margins below one-half give the zero-free half-plane Re w > 1/2 for each intermediate field. -/
theorem intermediate_zeta_zero_free_of_grid (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HasWeightedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ) :
    HasZeroFreeHalfPlane K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set selectedWitnessFamily : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have hSelectedIndexCard : selectedWitnessFamily.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [selectedWitnessFamily])
  have hm0 : 0 < m := Nat.card_pos
  have hCardNatPos : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨hPrimeShareComponentNonneg, hSmallUpper, -⟩ := arith_frob_share_distribution L
  have hSelectedFrobeniusSharesSumLeOne : ∀ p, ∑ c ∈ selectedWitnessFamily, arithmeticFrobeniusShare L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selectedWitnessFamily)
      fun c _ _ => hPrimeShareComponentNonneg c p).trans (hSmallUpper p)
  have hFrobeniusShareLeOne : ∀ c p, arithmeticFrobeniusShare L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => hPrimeShareComponentNonneg c p) (Finset.mem_univ c)).trans (hSmallUpper p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (degreeOnePrimeCount K p : ℝ) with hr
  have hConfigurationEstimate : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ selectedWitnessFamily, arithmeticFrobeniusShare L c p := by
    intro p hp hPrimeDoesNotDivide
    exact degree_one_count_eq_sum_frob_shares L K hp (fun hd => hPrimeDoesNotDivide (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ selectedWitnessFamily, arithmeticFrobeniusShare L c p = 0 := by
    intro p hpS hp
    have hPrimeDoesNotDivide : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [hConfigurationEstimate p hp hPrimeDoesNotDivide, sub_self]
  set primeKernelDifference : ℕ → ℂ := primeOnlyCoeffs fun p => (degreeOnePrimeCount K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => primeOnlyCoeffs fun p => (arithmeticFrobeniusShare L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ selectedWitnessFamily, arithmeticFrobeniusShare L c p : ℝ) : ℂ) with hg
  have hBaseFixedBySmul : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have hReductionBot : ∀ p, p.Prime → ‖(degreeOnePrimeCount K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases hPrimeDoesNotDivide : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hPrimeDoesNotDivide))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [hConfigurationEstimate p hp hPrimeDoesNotDivide]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (hSelectedFrobeniusSharesSumLeOne p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(arithmeticFrobeniusShare L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (hPrimeShareComponentNonneg c p)]
    exact hFrobeniusShareLeOne c p
  have hsplit : logMul primeKernelDifference = (n / m : ℂ) • (∑ c ∈ selectedWitnessFamily, logMul (a c)) + logMul (primeOnlyCoeffs g) := by
    funext k
    simp only [logMul, hfK, ha, hg, primeOnlyCoeffs, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have hLogMulPrimeOnlyCoeffs : logMul (primeOnlyCoeffs g) = primeOnlyCoeffs fun p => log p * g p := by
    funext k
    simp only [logMul, primeOnlyCoeffs]
    split_ifs <;> simp
  have hInjectiveImageRankEq : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [hBaseFixedBySmul p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (primeOnlyCoeffs g))) := by
    rw [hLogMulPrimeOnlyCoeffs]
    exact entire_lseries_of_finite_prime_support hInjectiveImageRankEq
  have hQ := split_primes_have_power_window_mass L
  have hFrobeniusShareDistribution := arith_frob_share_distribution L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul primeKernelDifference) w - 1 / (w - 1) := by
    intro δ hδ base_error_le_comparison_error
    choose u hud hu using fun c =>
      exists_class_prime_series_extension hFrobeniusShareDistribution hQ hδ base_error_le_comparison_error.le (h δ hδ base_error_le_comparison_error) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ selectedWitnessFamily, u c w + LSeries (logMul (primeOnlyCoeffs g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        log_weighted_prime_only_summable (hab c) hw
      have hsg : LSeriesSummable (logMul (primeOnlyCoeffs g)) w :=
        log_weighted_prime_only_summable (prime_norm_le_sum_of_finite_support hBaseFixedBySmul) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := tsum_primes_eq_lseries_prime_only (fun k => (arithmeticFrobeniusShare L c k * Real.log k : ℂ)) w
        have e2 := log_weight_prime_only_real_coeffs (arithmeticFrobeniusShare L c)
        rw [hu c w hw, hcard, e1, show a c = primeOnlyCoeffs fun k => (arithmeticFrobeniusShare L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, hSelectedIndexCard, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hCardNatPos.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, hOriginalTagsValid, hValuationComparison⟩ := exists_extension_above_half_of_margins hcont
  obtain ⟨hFiltrationNormNonneg, hSecondSupportDisjoint, hζ⟩ := exists_dedekind_zeta_prime_log K
  have habs : abscissaOfAbsConv primeKernelDifference ≤ 1 := abscissa_le_one_of_prime_coeff_bound hReductionBot
  refine zero_free_of_zeta_log_decomposition K (P := LSeries primeKernelDifference) (h := hFiltrationNormNonneg) (G := G) hSecondSupportDisjoint hOriginalTagsValid
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := primeKernelDifference) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [hValuationComparison w hw]
    ring
  · have hFirstDerivedBound := tsum_primes_eq_lseries_prime_only (fun k => (degreeOnePrimeCount K k : ℂ)) w
    rw [hζ w hw, hFirstDerivedBound]

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open NumberField

/-- Weighted Frobenius prime grid estimates for all Galois number fields yield the zero-free half-plane Re w > 1/2 for every number field. -/
theorem all_zeta_zero_free_of_frobenius_grid
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      HasWeightedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ) :
    AllDedekindZetaZeroFreeAboveHalf := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := exists_isomorphic_galois_subfield K
  have hK' := intermediate_zeta_zero_free_of_grid L K' (h L)
  unfold HasZeroFreeHalfPlane at hK' ⊢
  rwa [dedekind_zeta_eq_of_ringEquiv e]

end ShuktaAnalysis
end
end
