module

public import ERH.PrimeEstimate.QuarticDepthIntegrals
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib
public import ERH.PrimeEstimate.QuarticWindowDiscretization
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Relates smoothed prime discrepancies to Laplace transforms and uses Frobenius grid estimates to continue weighted prime series and deduce Dedekind zeta zero-freeness. -/

section
section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology Set



theorem integrated_quartic_eq_log_add {y : ℝ} (h : 1 ≤ y) :
    integratedQuarticKernel y = integratedQuarticKernel 1 + log y := by
  have hi : ∫ u in (1 : ℝ)..y, quarticSmoothingKernel u = ∫ u in (1 : ℝ)..y, u⁻¹ :=
    intervalIntegral.integral_congr fun u hu ↦ by simp_all [quarticSmoothingKernel]
  unfold integratedQuarticKernel
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_quartic_kernel le_rfl zero_le_one)
    (intervalIntegrable_quartic_kernel zero_le_one h), hi, integral_inv_of_pos one_pos (by linarith), div_one]

/-- Multiplies the shifted log quartic cutoff by exponential decay in the integration variable. -/
noncomputable def shiftedQuarticDensity (T v : ℝ) : ℝ :=
  logQuarticCutoff T v * rexp (-v)

theorem integrableOn_ramp_shifted_density {a T L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun v ↦ max (v - a) 0 * shiftedQuarticDensity T v) (Ioi L) := by
  have := continuous_log_quartic_cutoff T
  refine IntegrableOn.mono_set (LaplaceTails.integrableOn_of_affine_exp_bound
    (A := 4 * |a|) (B := 4) one_pos (by norm_num)
    (by unfold shiftedQuarticDensity
        fun_prop) ?_) (Ioi_subset_Ioi hL)
  intro v hv
  obtain ⟨h0, h4⟩ := log_quartic_cutoff_bounds T v
  rw [shiftedQuarticDensity, ← mul_assoc, norm_of_nonneg (by positivity), neg_one_mul]
  gcongr
  nlinarith [show max (v - a) 0 ≤ |a| + v by grind, abs_nonneg a]

/-- The integrated quartic kernel at an inverse exponential equals the integral of the corresponding ramp against the quartic density. -/
theorem integrated_quartic_exp_eq_ramp_integral (b : ℝ) :
    integratedQuarticKernel (rexp (-b)) =
      ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (logQuarticCutoff 0 u * rexp (-u)) := by
  let F (u : ℝ) := (u - b) * ((1 - rexp (-u)) ^ 4 - 1) - integratedQuarticKernel (rexp (-u))
  have h := tendsto_exp_neg_atTop_nhds_zero
  have hK : Tendsto (fun u ↦ integratedQuarticKernel (rexp (-u))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integrated_quartic_nonneg (exp_pos _).le)
      (fun _ ↦ integrated_quartic_le_four_mul (exp_pos _).le) (by simpa using h.const_mul (4 : ℝ))
  have hl : Tendsto F atTop (𝓝 0) := by
    have h2 := (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).sub (h.const_mul b)).mul (((((h.const_sub 1).pow 2).add (h.const_sub 1)).add_const 1).add
      ((h.const_sub 1).pow 3))).neg.sub hK
    grind
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (le_max_right b 0)) (fun u hu ↦ by grind),
    integral_Ioi_of_hasDerivAt_of_nonneg' _ _ hl]
  · rcases le_total 0 b with h | h
    · simp [max_eq_left h, F]
    · rw [max_eq_right h, integrated_quartic_eq_log_add (one_le_exp (by linarith))]
      simp [F]
      ring
  · intro u hu
    have he := (hasDerivAt_id' u).neg.exp
    refine ((((hasDerivAt_id' u).sub_const b).mul (((he.const_sub 1).pow 4).sub_const 1)).sub
      ((hasDerivAt_integrated_quartic (exp_pos (-u))).comp u he)).congr_deriv ?_
    simp [logQuarticCutoff, quarticSmoothingKernel, max_eq_left (sub_nonneg.mpr ((le_max_left b 0).trans hu)),
      max_eq_left (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ((le_max_right b 0).trans hu))))]
  · intro u _
    unfold logQuarticCutoff
    positivity

open Real MeasureTheory Filter Topology

/-- Forms the finite set of positive natural primes up to a given bound. -/
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.Ioc 0 N).filter Nat.Prime

theorem weighted_log_smoothed_one_eq : weightedLogSmoothedPrimeSum (fun _ ↦ 1) = logSmoothedPrimeSum := by
  ext
  simp [weightedLogSmoothedPrimeSum, logSmoothedPrimeSum]

theorem integrated_weighted_discrep_one_eq :
    integratedWeightedPrimeDiscrepancy (fun _ ↦ 1) 1 = integratedPrimeDiscrepancy := by
  ext
  simp [integratedWeightedPrimeDiscrepancy, integratedPrimeDiscrepancy, weighted_log_smoothed_one_eq]

open Finset in
/-- When the finite prime cutoff dominates the exponential argument, the prime sum can be expressed using a logarithmic filter. -/
theorem sum_primes_floor_exp_eq_log_filter {u : ℝ} {N : ℕ} (hN : exp u < N + 1) (w : ℕ → ℝ) :
    ∑ p ∈ Ioc 0 ⌊exp u⌋₊ with p.Prime, w p =
      ∑ p ∈ primesUpTo N, if log p ≤ u then w p else 0 := by
  rw [primesUpTo, sum_ite, sum_const_zero, add_zero, filter_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  have key (p : ℕ) (hp : 0 < p) : p ≤ ⌊exp u⌋₊ ↔ log p ≤ u :=
    (Nat.le_floor_iff (exp_pos u).le).trans (log_le_iff_le_exp (by positivity)).symm
  have hle := Nat.lt_succ_iff.mp
    ((Nat.floor_lt (exp_pos u).le).mpr (by simpa))
  grind

theorem weighted_log_smoothed_eq_finite_ramps (a : ℕ → ℝ) {u} {N : ℕ} (hN : exp u < N + 1) :
    weightedLogSmoothedPrimeSum a (exp u) = ∑ p ∈ primesUpTo N, a p * log p * max (u - log p) 0 := by
  rw [weightedLogSmoothedPrimeSum, sum_primes_floor_exp_eq_log_filter hN]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Finset.mem_filter.1 hp).2.pos
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  grind

private theorem primeRamps (a : ℕ → ℝ) (u : ℝ) :
    HasSum (fun p : Nat.Primes ↦ a p * log p * max (u - log p) 0)
      (weightedLogSmoothedPrimeSum a (exp u)) := by
  rw [weighted_log_smoothed_eq_finite_ramps a (Nat.lt_floor_add_one (exp u)),
    primesUpTo, ← Finset.sum_subtype_eq_sum_filter]
  apply hasSum_sum_of_ne_finset_zero
  intro p hp
  have h : u < log p := by
    rw [lt_log_iff_exp_lt (Nat.cast_pos.mpr p.property.pos), ← Nat.floor_lt (exp_pos u).le]
    exact lt_of_not_ge fun h ↦ hp (Finset.mem_subtype.mpr (Finset.mem_Ioc.mpr ⟨p.property.pos, h⟩))
  grind

theorem continuous_weighted_smoothed_sum_exp (a : ℕ → ℝ) :
    Continuous fun u : ℝ ↦ weightedLogSmoothedPrimeSum a (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  refine ContinuousAt.congr ?_ (by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v statusFlagWeight
    exact (weighted_log_smoothed_eq_finite_ramps a (by linarith)).symm)
  fun_prop

theorem weighted_log_smoothed_sum_nonneg {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (u : ℝ) :
    0 ≤ weightedLogSmoothedPrimeSum a (exp u) := by
  rw [← (primeRamps a u).tsum_eq]
  exact tsum_nonneg fun p ↦ by have := ha p
                               positivity

open Chebyshev in
theorem log_smoothed_sum_exp_eq_zero {u : ℝ} (hu : u ≤ 0) : logSmoothedPrimeSum (exp u) = 0 := by
  have h1 : exp u < ((1 : ℕ) : ℝ) + 1 := (exp_le_one_iff.2 hu).trans_lt (by norm_num)
  rw [← weighted_log_smoothed_one_eq, weighted_log_smoothed_eq_finite_ramps _ h1]
  rfl

open Chebyshev in
theorem log_smoothed_sum_exp_le_log_four_mul (u : ℝ) : logSmoothedPrimeSum (exp u) ≤ log 4 * exp u := by
  have h4 : 0 ≤ log (4 : ℝ) := by positivity
  rcases le_or_gt u 0 with hu | hu
  · rw [log_smoothed_sum_exp_eq_zero hu]
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have hN' : ∀ v ≤ u, exp v < (N : ℝ) + 1 := fun v hv ↦
    ((exp_le_exp.2 hv).trans_lt hN).trans (by simp)
  let f (p : ℕ) := (Ioi (log p)).indicator (fun _ ↦ log p)
  have hf p : IntegrableOn (f p) (Ioc 0 u) :=
    (intervalIntegrable_const (a := 0) (b := u) (μ := volume)).1.indicator measurableSet_Ioi
  have hF p : (∫ v in Ioc 0 u, f p v) = log p * max (u - log p) 0 := by
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.2 (log_natCast_nonneg p)]
    simp [measureReal_def, volume_Ioc, ENNReal.toReal_ofReal', mul_comm]
  have h : (∫ v in Ioc 0 u, ∑ p ∈ primesUpTo N, f p v) ≤ ∫ v in Ioc 0 u, log 4 * exp v := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun p _ ↦ hf p) (((continuous_const (y := log 4)).mul continuous_exp).intervalIntegrable (μ := volume) 0 u).1 measurableSet_Ioc fun v hv ↦
      le_trans ?_ (theta_le_log4_mul_x (exp_pos v).le)
    rw [theta, sum_primes_floor_exp_eq_log_filter (hN' _ hv.2)]
    exact Finset.sum_le_sum fun p _ ↦ by
      simp only [f, indicator_apply, mem_Ioi]
      split_ifs <;> linarith [log_natCast_nonneg p]
  rw [integral_finsetSum _ fun p _ ↦ hf p, ← intervalIntegral.integral_of_le hu.le,
    intervalIntegral.integral_const_mul, integral_exp, exp_zero] at h
  simp_rw [hF] at h
  rw [← weighted_log_smoothed_one_eq, weighted_log_smoothed_eq_finite_ramps _ (hN' u le_rfl)]
  simp only [one_mul]
  linarith

open Real MeasureTheory Filter Topology Set

/-- Sums the logarithm weighted positive part ramps associated with the elements of a finite set. -/
noncomputable def finiteLogPrimeRampSum (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, log p * max (v - log p) 0

theorem integral_Ioi_translate_zero (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), f u = ∫ v in Ioi a, f (v - a) := by
  simpa [sub_eq_add_neg] using ((measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-a)) f (Ioi 0)).symm

/-- The normalized integrated kernel equals the integral of the corresponding prime ramp against the shifted quartic density. -/
theorem normalized_quartic_eq_ramp_integral {x p L : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hL : L ≤ log x) :
    integratedQuarticKernel (x / p) / x =
      ∫ v in Ioi L, max (v - log p) 0 * shiftedQuarticDensity (log x) v := by
  have hxp : x / p = rexp (-(log p - log x)) := by
    rw [neg_sub, exp_sub, exp_log hx, exp_log hp]
  rw [hxp, integrated_quartic_exp_eq_ramp_integral,
    integral_Ioi_translate_zero _ (log x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi hL) (fun v statusFlagWeight ↦ by
      simp [shiftedQuarticDensity, log_quartic_cutoff_eq_zero_of_le (not_lt.1 statusFlagWeight.2)])]
  rw [div_eq_iff hx.ne', ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  have h1 : logQuarticCutoff 0 (v - log x) = logQuarticCutoff (log x) v := by
    simp [logQuarticCutoff]
  have h2 : rexp (-(v - log x)) = rexp (-v) * x := by
    rw [neg_sub, exp_sub, exp_log hx, div_eq_mul_inv, ← exp_neg]
    ring
  simp [shiftedQuarticDensity]
  grind

private theorem cutoffDiff {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    let a := max (1 - x) 0
    let b := max (1 - y) 0
    0 ≤ 4 * a ^ 3 - 4 * b ^ 3 ∧ 4 * a ^ 3 - 4 * b ^ 3 ≤ 12 * (y - x) := by
  dsimp only
  set a := max (1 - x) 0
  set b := max (1 - y) 0
  have hb : 0 ≤ b := le_max_right _ _
  have ha : a ≤ 1 := by grind
  have hba : b ≤ a := by grind
  have hab : a - b ≤ y - x := by grind
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  exact ⟨by linarith [pow_le_pow_left₀ hb hba 3], by
    nlinarith only [mul_le_mul hab hsq (by positivity) (by linarith)]⟩

theorem shifted_quartic_density_sub_bounds {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ shiftedQuarticDensity t v - shiftedQuarticDensity t' v ∧
      shiftedQuarticDensity t v - shiftedQuarticDensity t' v ≤
        12 * (rexp (t' - v) - rexp (t - v)) * rexp (-v) := by
  have e := cutoffDiff (exp_pos (t - v)).le (exp_le_exp.2 (sub_le_sub_right h v))
  simp only [shiftedQuarticDensity, ← sub_mul, logQuarticCutoff]
  exact ⟨mul_nonneg e.1 (exp_pos _).le, mul_le_mul_of_nonneg_right e.2 (exp_pos _).le⟩

private theorem rampDiff {p x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) (hp : 0 < p) :
    let k := integratedQuarticKernel (x / p) / x - integratedQuarticKernel (y / p) / y
    let f v := (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log y) v) * max (v - log p) 0
    IntegrableOn f (Ioi (log x)) ∧ k = ∫ v in Ioi (log x), f v ∧ 0 ≤ k := by
  dsimp only
  have hx0 : 0 < x := by linarith
  have ht := log_nonneg hx
  have hi := integrableOn_ramp_shifted_density (a := log p) (T := log x) ht
  have hj := integrableOn_ramp_shifted_density (a := log p) (T := log y) ht
  rw [normalized_quartic_eq_ramp_integral hx0 hp le_rfl,
    normalized_quartic_eq_ramp_integral (hx0.trans_le h) hp (log_le_log hx0 h), ← integral_sub hi hj]
  simp_rw [mul_comm (_ - _) (max _ _), mul_sub]
  refine ⟨hi.sub hj, trivial, integral_nonneg fun v ↦ ?_⟩
  rw [← mul_sub]
  exact mul_nonneg (le_max_right _ _) (shifted_quartic_density_sub_bounds (log_le_log hx0 h) v).1

theorem finite_ramp_sum_le_log_smoothed_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℝ) :
    finiteLogPrimeRampSum S v ≤ log 4 * rexp v := by
  refine le_trans ?_ (log_smoothed_sum_exp_le_log_four_mul v)
  have h := primeRamps (fun _ ↦ 1) v
  simp [weighted_log_smoothed_one_eq] at h
  rw [finiteLogPrimeRampSum, ← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum (ι := Nat.Primes) _ (fun _ _ ↦ by positivity) h

theorem quartic_density_sub_mul_le_exp {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g v : ℝ}
    (hg : g ≤ log 4 * rexp v) :
    (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g ≤
      12 * log 4 * (x' - x) * rexp (-v) := by
  obtain ⟨h₀, h₁⟩ := shifted_quartic_density_sub_bounds (log_le_log (by linarith) hxx) v
  refine (mul_le_mul_of_nonneg_left hg h₀).trans
    ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_)
  rw [exp_sub, exp_sub, exp_log (by linarith), exp_log (by linarith), ← sub_div, exp_neg]
  field_simp

private theorem densityIntegral {x x' Z : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') (hZ : 1 ≤ Z)
    {g : ℝ → ℝ} (h0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ log 4 * rexp v)
    (hz : ∀ v, log x < v → v ≤ log Z → g v = 0) :
    ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v ≤
      12 * log 4 * (x' - x) / Z := by
  have hi := (integrable_indicator_iff measurableSet_Ioi).2 <|
    (exp_neg_integrableOn_Ioi (log Z) one_pos).const_mul (12 * log 4 * (x' - x))
  simp at hi
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun v ↦
    mul_nonneg (shifted_quartic_density_sub_bounds (log_le_log (by linarith) hxx) v).1 (h0 v)) hi.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)) ?_
  · by_cases h : log Z < v
    · rw [indicator_of_mem (mem_Ioi.mpr h)]
      exact quartic_density_sub_mul_le_exp hx hxx (hg v)
    simp_all
  · refine (setIntegral_le_integral hi (ae_of_all _ (indicator_nonneg fun v _ ↦
      by positivity))).trans_eq ?_
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi, exp_neg,
      exp_log (by linarith), div_eq_mul_inv]

open Real MeasureTheory Filter Topology NumberField

theorem share_sum_le_ramp_integral {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {w : ℕ → ℝ} (hw : ∀ p, w p ≤ 1)
    {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, w p * log p * (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') ≤
      ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) *
        finiteLogPrimeRampSum S v := by
  have h p hp := rampDiff hx hxx (Nat.cast_pos.mpr (hS p hp).pos)
  unfold finiteLogPrimeRampSum
  simp_rw [Finset.mul_sum, mul_left_comm (_ - _) (log _)]
  rw [integral_finsetSum _ fun p hp ↦ (h p hp).1.const_mul _]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [integral_const_mul, ← (h p hp).2.1, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (log_natCast_nonneg p) (h p hp).2.2) (hw p)

theorem IsPrimeShareDistribution.distribution_entry_le_one {Γ} [Fintype Γ] {sh : Γ → ℕ → ℝ}
    (h : IsPrimeShareDistribution sh) c (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ ↦ h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

open Finset in
/-- A truncated prime grid estimate gives a weighted prime grid estimate by controlling the kernel tail and the relative endpoint error. -/
theorem weighted_prime_grid_of_truncated_grid {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (hSubgradBound : IsPrimeShareDistribution sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2) (h : HasTruncatedPrimeGridEstimate sh 𝒬 δ) :
    HasWeightedPrimeGridEstimate sh 𝒬 δ := by
  have hWindowLengthBound : 0 ≤ log 4 := by positivity
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B ↦ ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * log 4, ?_⟩
  filter_upwards [hC, (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds one_half_pos), eventually_ge_atTop (2 : ℝ)] with x hTruncatedGridWitness hInvScaleLeGridError hx2 q hq hShiftDataOrModulusBound hModulusFactorRel c S hS
  obtain ⟨Z, integerNodeProjectiveConv, x', hGridLowerLeIntermediate, hIntermediateScaleLeUpper, hUniformUpperOrConvexity⟩ := hTruncatedGridWitness q hq hShiftDataOrModulusBound hModulusFactorRel c
  set e := x ^ (-δ)
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxq :=
    le_trans (by simpa using rpow_le_rpow_of_exponent_le hx1 hA) hShiftDataOrModulusBound
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have hBaseScaleLeIntermediate : x ≤ x' := by
    nlinarith
  have hIntermediateScaleGeOne := hx1.trans hBaseScaleLeIntermediate
  have hComparisonInputOffsetZero : 0 < x' := by linarith
  have hFirstLowerBound : 1 ≤ Z := by nlinarith
  rw [← sum_filter_add_sum_filter_not S (fun p ↦ p ≤ ⌊Z⌋₊)]
  set U := S.filter (fun p ↦ p ≤ ⌊Z⌋₊)
  set V := S.filter (fun p ↦ ¬ p ≤ ⌊Z⌋₊)
  have hU : ∀ p ∈ U, p.Prime := by grind
  have hV : ∀ p ∈ V, p.Prime := by grind
  have hAboveCutoffPrimeSumBound := (share_sum_le_ramp_integral hV (hSubgradBound.distribution_entry_le_one c) hx1 hX1).trans
    (densityIntegral hx1 hX1 hFirstLowerBound (by intro v; unfold finiteLogPrimeRampSum; positivity)
      (finite_ramp_sum_le_log_smoothed_sum hV) fun v _ hv ↦ by
        refine sum_eq_zero fun p hp ↦ ?_
        have hlt := log_lt_log (by linarith) (Nat.lt_of_floor_lt (not_le.1 (mem_filter.1 hp).2))
        grind)
  have hBelowCutoffReplacementBound := le_trans (sum_le_sum_of_subset_of_nonneg (s := U)
    (by grind) (fun p hp _ ↦ mul_nonneg (mul_nonneg (hSubgradBound.1 c p) (log_natCast_nonneg p))
      (rampDiff hx1 hBaseScaleLeIntermediate
        (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos)).2.2)) hUniformUpperOrConvexity
  have hBelowCutoffPrimeSumBound := (share_sum_le_ramp_integral hU (hSubgradBound.distribution_entry_le_one c) hIntermediateScaleGeOne
    hIntermediateScaleLeUpper).trans (densityIntegral hIntermediateScaleGeOne
      hIntermediateScaleLeUpper hIntermediateScaleGeOne (by intro v; unfold finiteLogPrimeRampSum; positivity)
        (finite_ramp_sum_le_log_smoothed_sum hU) fun _ h h' ↦ (h.not_ge h').elim)
  have hInvScaleLeGridError : x⁻¹ ≤ e := by
    rw [← rpow_neg_one]
    bound
  have hTruncationTailErrorLe : 12 * log 4 * (X - x) / Z ≤ 12 * log 4 * e := by
    rw [mul_div_assoc]
    gcongr
    refine le_trans ?_ hInvScaleLeGridError
    rw [div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ hx0]
    nlinarith
  have hRelativeIncrementErrorLe : 12 * log 4 * (X - x') / x' ≤ 24 * log 4 * e := by
    rw [div_le_iff₀ hComparisonInputOffsetZero]
    have h2 : X - x' ≤ 2 * e * x' := by nlinarith
    nlinarith
  simp [mul_sub] at hBelowCutoffReplacementBound hBelowCutoffPrimeSumBound hAboveCutoffPrimeSumBound hRelativeIncrementErrorLe hTruncationTailErrorLe ⊢
  linarith

open NumberField

open Real MeasureTheory Filter Topology

theorem weighted_log_smoothed_le_unweighted {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    weightedLogSmoothedPrimeSum a (exp u) ≤ log 4 * exp u := by
  refine le_trans ?_ (log_smoothed_sum_exp_le_log_four_mul u)
  rw [← weighted_log_smoothed_one_eq]
  exact hasSum_le (fun p ↦ by gcongr; simp_all) (primeRamps a u) (primeRamps (fun _ ↦ 1) u)

theorem abs_weighted_discrep_le_two_add_abs {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |weightedLogSmoothedPrimeSum a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h4 : log (4 : ℝ) < 2 := by rw [log_four_eq]; linarith [log_two_lt_d9]
  have hB := mul_le_mul_of_nonneg_right (weighted_log_smoothed_le_unweighted ha' u) (exp_pos (-u)).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hB
  have := mul_nonneg (weighted_log_smoothed_sum_nonneg ha u) (exp_pos (-u)).le
  grind

theorem continuous_normalized_weighted_discrep (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ ↦ weightedLogSmoothedPrimeSum a (exp u) * exp (-u) - α :=
  ((continuous_weighted_smoothed_sum_exp a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem hasDerivAt_integrated_weighted_discrep (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (integratedWeightedPrimeDiscrepancy a α)
      (weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α) t :=
  ((continuous_normalized_weighted_discrep a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem lipschitz_integrated_weighted_discrep {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (α : ℝ) :
    LipschitzWith ⟨2 + |α|, by positivity⟩ (integratedWeightedPrimeDiscrepancy a α) := by
  have h := hasDerivAt_integrated_weighted_discrep a α
  refine lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (h t).differentiableAt) fun t ↦ ?_
  rw [(h t).deriv]
  exact abs_weighted_discrep_le_two_add_abs ha ha' α t

/-- The Laplace transform of the weighted log smoothed prime sum equals the weighted logarithmic prime Dirichlet series divided by the squared parameter. -/
theorem laplace_weighted_smoothed_eq_prime_dir {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    {w : ℂ} (hw : 1 < w.re) :
    ∫ t in Ioi (0 : ℝ), (weightedLogSmoothedPrimeSum a (exp t) : ℂ) * Complex.exp (-w * t) =
      (w ^ 2)⁻¹ * ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-w) := by
  have h : 0 < w.re := by linarith
  let F (p : Nat.Primes) (t : ℝ) :=
    ((a p * log p : ℝ) : ℂ) * ((max (t - log p) 0 : ℝ) * Complex.exp (-w * t))
  have hi (p : Nat.Primes) : IntegrableOn (F p) (Ioi 0) :=
    (integrableOn_complex_ramp_exp (log_natCast_nonneg _) h).const_mul _
  have he (t : ℝ) : (∑' p, F p t) =
      (weightedLogSmoothedPrimeSum a (exp t) : ℂ) * Complex.exp (-w * t) := by
    simpa only [F, Complex.ofReal_mul, mul_assoc] using
      ((Complex.hasSum_ofReal.mpr (primeRamps a t)).mul_right (Complex.exp (-w * t))).tsum_eq
  simp_rw [← he]
  rw [← integral_tsum_of_summable_integral_norm hi (by
    refine (((summable_log_mul_nat_rpow hw).subtype Nat.Prime).div_const (w.re ^ 2)).of_nonneg_of_le
      (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    change _ ≤ log p * (p : ℝ) ^ (-w.re) / w.re ^ 2
    simp only [F, norm_mul, Complex.norm_real, norm_of_nonneg (mul_nonneg (ha p) (log_natCast_nonneg _)),
      norm_of_nonneg (le_max_right _ _), norm_cexp_neg_mul_eq_exp_re]
    rw [integral_const_mul, integral_real_ramp_exp (log_natCast_nonneg _) h, ← mul_div_assoc,
      rpow_def_of_pos (Nat.cast_pos.mpr p.property.pos), mul_neg, mul_comm _ w.re, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (ha' p)) (sq_nonneg _)), ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [integral_const_mul, integral_complex_ramp_exp (log_natCast_nonneg _) h,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg _), mul_comm _ (-w)]
  push_cast
  ring

variable {a : ℕ → ℝ} {α : ℝ}

private theorem integralByParts {𝕜 : Type} [RCLike 𝕜] {u v f g : ℝ → 𝕜}
    (hu : ∀ x, HasDerivAt u (f x) x) (hv : ∀ x, HasDerivAt v (g x) x)
    (h1 : IntegrableOn (u * g) (Ioi 0)) (h2 : IntegrableOn (f * v) (Ioi 0))
    (h3 : IntegrableOn (u * v) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), u x * g x = 0 - u 0 * v 0 - ∫ x in Ioi (0 : ℝ), f x * v x :=
  integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ ↦ hu x) (fun x _ ↦ hv x) h1 h2
    (((hu 0).mul (hv 0)).continuousAt.continuousWithinAt)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ ↦ (hu x).mul (hv x)) (h2.add h1) h3)

open Real MeasureTheory Filter Topology LaplaceTails

open Real MeasureTheory Filter Topology Set LaplaceTails

open Matrix in
theorem exp_mixture_eq_log_quartic_deriv {u : ℝ} (hu : 0 ≤ u) :
    ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u) =
      logQuarticCutoffDeriv 0 u := by
  have e (n : ℕ) : rexp (-(u * n)) = rexp (-u) ^ n := by rw [← exp_nat_mul, mul_neg, mul_comm (n : ℝ) u]
  have e₂ := e 2
  have e₃ := e 3
  norm_num at e₂ e₃
  have he := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hu))
  norm_num [Fin.sum_univ_three, cons_val_two, head_cons, tail_cons, logQuarticCutoffDeriv, max_eq_left he]
  ring_nf
  rw [e₂, e₃]

theorem abs_four_sub_log_quartic_cutoff_le (T v : ℝ) : |4 - logQuarticCutoff T v| ≤ 12 * rexp (T - v) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (log_quartic_cutoff_bounds T v).2)]
  simpa [logQuarticCutoff] using (cutoffDiff le_rfl (exp_pos (T - v)).le).2

theorem integrableOn_mul_quartic_complement {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ v, |g v| ≤ M) (T a : ℝ) :
    IntegrableOn (fun v ↦ g v * (4 - logQuarticCutoff T v)) (Ioi a) := by
  refine Integrable.mono' (((exp_neg_integrableOn_Ioi a one_pos).const_mul (M * 12 * rexp T)))
    ((hg.mul (continuous_const.sub (continuous_log_quartic_cutoff T))).aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_mul, norm_eq_abs, norm_eq_abs]
  refine (mul_le_mul (hM v) (abs_four_sub_log_quartic_cutoff_le T v)
    (abs_nonneg _) ((abs_nonneg _).trans (hM 0))).trans_eq ?_
  rw [neg_one_mul, sub_eq_add_neg, exp_add]
  ring

variable {D g : ℝ → ℝ} {L : NNReal} {M : ℝ}

/-- The difference of two exponential mixture tails is the integral of the derivative against the corresponding difference of quartic cutoffs. -/
theorem exp_mixture_tail_sub_eq_cutoff_integral (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t t' : ℝ} (ht : 0 ≤ t) (hSuccessiveOrder : t ≤ t') :
    expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t' - expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t =
      ∫ v in Ioi 0, g v * (logQuarticCutoff t v - logQuarticCutoff t' v) := by
  have base (t : ℝ) (ht : 0 ≤ t) :
    expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t =
      4 * D 0 + ∫ v in Ioi 0, g v * (4 - logQuarticCutoff t v) := by
    have hi {k : ℝ → ℝ} (hk : Continuous k) (hb : ∀ v, |k v| ≤ 12 * rexp (t - v)) :
        IntegrableOn (D * k) (Ioi 0) := by
      refine integrableOn_of_affine_exp_bound (A := 12 * rexp t * |D 0|) (B := 12 * rexp t * L) one_pos
        (by positivity) (hDL.continuous.mul hk).aestronglyMeasurable fun v hv ↦ ?_
      have hd := norm_le_norm_add_const_of_dist_le (hDL.dist_le_mul v 0)
      simp [abs_of_pos hv] at hd
      rw [Pi.mul_apply, norm_mul, norm_eq_abs, norm_eq_abs]
      refine (mul_le_mul hd (hb v) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [exp_sub, div_eq_mul_inv, ← exp_neg, neg_one_mul]
      ring
    have h := integralByParts hD (fun v ↦ (hasDerivAt_log_quartic_cutoff t v).sub_const 4)
      (hi (continuous_log_quartic_cutoff_deriv t) (fun v ↦ by
        obtain ⟨h0, h1⟩ := log_quartic_derivative_bounds t v
        grind))
      (by simpa only [Pi.mul_def, Pi.neg_def, ← mul_neg, neg_sub] using (integrableOn_mul_quartic_complement hg hM t 0).neg)
      (hi ((continuous_log_quartic_cutoff t).sub continuous_const)
        fun v ↦ by simpa only [abs_sub_comm] using abs_four_sub_log_quartic_cutoff_le t v)
    unfold expMixtureTailIntegral
    rw [integral_Ioi_translate_zero _ t, setIntegral_congr_fun measurableSet_Ioi
      (g := fun v ↦ D v * logQuarticCutoffDeriv t v) (fun v hv ↦ by
        rw [exp_mixture_eq_log_quartic_deriv (sub_nonneg.2 hv.le)]
        simp [logQuarticCutoffDeriv, mul_comm]),
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_Ioi (Ioi_subset_Ioi ht) (fun v hv ↦ by
          have hv' : v ≤ t := not_lt.1 hv.2
          simp [logQuarticCutoffDeriv, max_eq_right (sub_nonpos.2 (one_le_exp (sub_nonneg.2 hv')))]),
      h, sub_eq_add_neg _ (∫ _ in _, _), ← integral_neg]
    simp only [log_quartic_cutoff_eq_zero_of_le ht]
    congr 1
    · ring
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      ring
  rw [base _ (ht.trans hSuccessiveOrder), base _ ht,
    add_sub_add_left_eq_sub, ← integral_sub (integrableOn_mul_quartic_complement hg hM t' 0)
      (integrableOn_mul_quartic_complement hg hM t 0)]
  grind

theorem integral_log_quartic_cutoff_sub {t t' : ℝ} (ht : 0 ≤ t) (hSuccessiveOrder : t ≤ t') :
    ∫ v in Ioi 0, (logQuarticCutoff t v - logQuarticCutoff t' v) = 4 * (t' - t) := by
  have hi T : IntegrableOn (fun v ↦ 4 - logQuarticCutoff T v) (Ioi 0) := by
    simpa using integrableOn_mul_quartic_complement (continuous_const (y := (1 : ℝ))) (M := 1) (by simp) T 0
  have e (T : ℝ) (hT : 0 ≤ T) :
      ∫ v in Ioi 0, (4 - logQuarticCutoff T v) =
        4 * T + ∫ v in Ioi 0, (4 - logQuarticCutoff 0 v) := by
    rw [← intervalIntegral.integral_interval_add_Ioi (hi T) ((hi T).mono_set (Ioi_subset_Ioi hT)),
      intervalIntegral.integral_of_le hT, integral_Ioi_translate_zero _ T]
    simp only [logQuarticCutoff, zero_sub, neg_sub]
    congr 1
    have hconst : ∫ _ in Ioc (0 : ℝ) T, (4 : ℝ) = 4 * T := by
      simp [measureReal_def, volume_Ioc, ENNReal.toReal_ofReal hT, mul_comm]
    rw [← hconst]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    simp [max_eq_right (sub_nonpos.2 (one_le_exp (sub_nonneg.2 hv.2)))]
  have h := integral_sub (hi t') (hi t)
  rw [e t' (ht.trans hSuccessiveOrder), e t ht] at h
  grind

open Real MeasureTheory Filter Topology Set

theorem integrableOn_quartic_density_sub_mul {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    IntegrableOn (fun v ↦ (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) *
      weightedLogSmoothedPrimeSum a (exp v)) (Ioi (log x)) := by
  have hc := continuous_weighted_smoothed_sum_exp a
  have := continuous_log_quartic_cutoff (log x)
  have := continuous_log_quartic_cutoff (log x')
  refine ((exp_neg_integrableOn_Ioi (log x) one_pos).const_mul
    (12 * log 4 * (x' - x))).mono' (by unfold shiftedQuarticDensity
                                       fun_prop) (ae_of_all _ fun v ↦ ?_)
  rw [norm_of_nonneg (mul_nonneg
    (shifted_quartic_density_sub_bounds (log_le_log (by linarith) hxx) v).1 (weighted_log_smoothed_sum_nonneg ha v)), neg_one_mul]
  exact quartic_density_sub_mul_le_exp hx hxx (weighted_log_smoothed_le_unweighted ha' v)

/-- Integrating the weighted log smoothed prime sum against a quartic density difference gives the corresponding weighted prime series. -/
theorem weighted_quartic_integral_eq_prime_sum (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) *
        weightedLogSmoothedPrimeSum a (rexp v) =
      ∑' p : Nat.Primes, a p * log p *
        (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') := by
  let d v := shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v
  let F (p : Nat.Primes) v := d v * (a p * log p * max (v - log p) 0)
  have hs v : HasSum (fun p ↦ F p v) (d v * weightedLogSmoothedPrimeSum a (rexp v)) :=
    (primeRamps a v).mul_left _
  have hc := continuous_log_quartic_cutoff (log x)
  have hc' := continuous_log_quartic_cutoff (log x')
  refine (hasSum_integral_of_dominated_convergence F
    (fun p ↦ by unfold F d shiftedQuarticDensity
                fun_prop)
    (fun p ↦ ae_of_all _ fun v ↦ le_of_eq (norm_of_nonneg ?_))
    (ae_of_all _ fun v ↦ (hs v).summable)
    (by simp_rw [(hs _).tsum_eq]
        exact integrableOn_quartic_density_sub_mul hx hxx ha ha')
    (ae_of_all _ hs)).tsum_eq.symm.trans ?_
  · exact mul_nonneg (shifted_quartic_density_sub_bounds (log_le_log (by linarith) hxx) v).1
      (mul_nonneg (mul_nonneg (ha _) (log_natCast_nonneg _)) (le_max_right _ _))
  refine tsum_congr fun p ↦ ?_
  rw [(rampDiff hx hxx (Nat.cast_pos.mpr p.property.pos)).2.1, ← integral_const_mul]
  grind

/-- The smoothed weighted discrepancy increment equals a weighted quartic prime difference minus the reference density correction. -/
theorem smoothed_weighted_discrep_sub_eq (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    smoothedWeightedPrimeDiscrepancy a α (log x') - smoothedWeightedPrimeDiscrepancy a α (log x) =
      (∑' p : Nat.Primes, a p * log p *
          (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x')) -
        4 * α * log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht := log_nonneg hx
  have h := log_le_log hx0 hxx
  have hi := integrableOn_quartic_density_sub_mul hx hxx ha ha'
  have hz v (hv : v ∈ Ioi (0 : ℝ) \ Ioi (log x)) :
      logQuarticCutoff (log x) v - logQuarticCutoff (log x') v = 0 := by
    have h0 := not_lt.mp hv.2
    rw [log_quartic_cutoff_eq_zero_of_le h0, log_quartic_cutoff_eq_zero_of_le (h0.trans h), sub_self]
  have hc T := integrableOn_mul_quartic_complement (continuous_const (y := α))
    (fun _ ↦ le_rfl) T (log x)
  have hk := integral_log_quartic_cutoff_sub ht h
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi ht) hz] at hk
  unfold smoothedWeightedPrimeDiscrepancy
  rw [exp_mixture_tail_sub_eq_cutoff_integral (lipschitz_integrated_weighted_discrep ha ha' α)
    (hasDerivAt_integrated_weighted_discrep a α) (continuous_normalized_weighted_discrep a α)
    (abs_weighted_discrep_le_two_add_abs ha ha' α) ht h,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi ht)
      (fun v hv ↦ by simp_all), ← weighted_quartic_integral_eq_prime_sum ha ha' hx hxx,
    log_div (by linarith) hx0.ne', mul_comm 4 α, mul_assoc α, ← hk, ← integral_const_mul,
    ← integral_sub hi (((hc (log x')).sub (hc (log x))).congr_fun (fun v _ ↦ by simp
                                                                                ring) measurableSet_Ioi)]
  unfold shiftedQuarticDensity
  grind

open Real MeasureTheory Filter Topology NumberField

/-- The integrated weighted prime discrepancy has a Laplace transform given by the shifted prime Dirichlet series and the reference density term. -/
theorem laplace_weighted_discrep_eq_dirichlet (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (integratedWeightedPrimeDiscrepancy a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  have hE := integrableOn_exp_mul_complex_Ioi (a := -s) (by simp_all) 0
  have hD : IntegrableOn (fun t : ℝ ↦ ((weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    hE.bdd_mul (Complex.continuous_ofReal.comp (continuous_normalized_weighted_discrep a α)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Complex.norm_real, norm_eq_abs]
        exact abs_weighted_discrep_le_two_add_abs ha ha' α t)
  have hs0 : s ≠ 0 := by aesop
  have h := integrableOn_laplace_of_lipschitz
    (lipschitz_integrated_weighted_discrep ha ha' α) hs
  have hv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -Complex.exp (-s * t) / s)
      (Complex.exp (-s * x)) x := by
    refine ((((Complex.ofRealCLM.hasDerivAt).const_mul (-s)).cexp.neg).div_const s).congr_deriv ?_
    simp_all
  rw [integralByParts (fun x ↦ (hasDerivAt_integrated_weighted_discrep a α x).ofReal_comp) hv h
    (by simpa [IntegrableOn, Pi.mul_def, mul_div_assoc'] using hD.neg.div_const s)
    (by simpa [IntegrableOn, Pi.mul_def, mul_div_assoc'] using h.neg.div_const s),
    ← laplace_weighted_smoothed_eq_prime_dir ha ha' (by simp_all)]
  have h : ∀ t : ℝ, (weightedLogSmoothedPrimeSum a (exp t) : ℂ) * Complex.exp (-(s + 1) * t) =
      ((weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) * Complex.exp (-s * t) +
        α * Complex.exp (-s * t) := fun t ↦ by
    push_cast
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  simp_rw [h]
  rw [integral_add hD (hE.const_mul _), integral_const_mul, integral_exp_mul_complex_Ioi (by simp_all) 0]
  simp [integratedWeightedPrimeDiscrepancy, integral_neg, mul_div_assoc', integral_div]
  ring

open Finset in
theorem smoothed_weighted_discrep_finset_sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    smoothedWeightedPrimeDiscrepancy (fun p ↦ ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, smoothedWeightedPrimeDiscrepancy (a i) (α i) t := by
  unfold smoothedWeightedPrimeDiscrepancy expMixtureTailIntegral
  rw [← integral_finsetSum]
  swap
  · intro i _
    simp_rw [sum_mul, mul_assoc]
    refine integrable_finsetSum _ fun k _ ↦ Integrable.const_mul
      (integrableOn_exp_mul_translate (lipschitz_integrated_weighted_discrep (ha i) (ha' i) (α i)) ?_ ht) _
    fin_cases k <;> norm_num
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [← mul_sum]
  unfold integratedWeightedPrimeDiscrepancy
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_normalized_weighted_discrep (a i) (α i)).intervalIntegrable ..]
  congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  simp [weightedLogSmoothedPrimeSum, sum_mul]
  rw [sum_comm]

open Finset in
/-- For finitely supported weights, the smoothed discrepancy at zero reference density approaches a constant with error bounded by a linear times exponential term. -/
theorem exists_limit_finite_weight_discrep (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |smoothedWeightedPrimeDiscrepancy a 0 t - ℓ| ≤ C * (t * rexp (-t)) := by
  let S : Finset Nat.Primes := hfin.toFinset.subtype Nat.Prime
  let F (x : ℝ) (p : Nat.Primes) := a p * log p * (integratedQuarticKernel (x / p) / x)
  refine ⟨smoothedWeightedPrimeDiscrepancy a 0 0 + ∑ p ∈ S, F 1 p,
    (∑ p ∈ S, a p * log p) * 5, mul_nonneg (sum_nonneg fun p _ ↦
      mul_nonneg (ha p) (log_natCast_nonneg _)) (by norm_num), fun t ht ↦ ?_⟩
  rw [← mul_assoc]
  have he := exp_pos t
  have h := smoothed_weighted_discrep_sub_eq (α := 0) ha ha' le_rfl (one_le_exp (by linarith : 0 ≤ t))
  rw [log_exp, log_one, mul_zero, zero_mul, sub_zero,
    tsum_eq_sum (s := S) (by
      intro p hp
      have : a p = 0 := not_not.mp (fun hn ↦ hp (mem_subtype.mpr (hfin.mem_toFinset.mpr hn)))
      simp_all)] at h
  simp_rw [mul_sub, sum_sub_distrib] at h
  rw [sub_add_eq_sub_sub, h, sub_right_comm, sub_self, zero_sub, abs_neg,
    sum_mul, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.property.one_lt.le
  have hy := div_pos he (by linarith : (0 : ℝ) < p)
  have hk := (integrated_quartic_le_four_add_log hy).trans
    (show 4 + max (log (exp t / p)) 0 ≤ 5 * t by
      have := (log_le_iff_le_exp hy).mpr (div_le_self he.le hp1)
      grind)
  have hn := mul_nonneg (ha p) (log_natCast_nonneg p)
  rw [abs_of_nonneg (mul_nonneg hn (div_nonneg (integrated_quartic_nonneg hy.le) he.le)),
    exp_neg, div_eq_mul_inv, ← mul_assoc, mul_assoc (a p * log p) 5]
  gcongr

end ShuktaAnalysis
namespace ShuktaAnalysis

open Real MeasureTheory Filter

variable {Γ} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem IsPrimeShareDistribution.prime_share_complement_bounds (h : IsPrimeShareDistribution sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) ↦ h.1 c p]⟩
  simp

open Fintype in
/-- The smoothed prime discrepancy is a sum of class weighted discrepancies and a correction from the complement of their prime shares. -/
theorem smoothed_prime_discrep_eq_share_sum [Nonempty Γ] (h : IsPrimeShareDistribution sh) {t} (ht : 0 ≤ t) :
    smoothedPrimeDiscrepancy t = ∑ c, smoothedWeightedPrimeDiscrepancy (sh c) (1 / card Γ) t +
      smoothedWeightedPrimeDiscrepancy (fun p ↦ if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hsum := smoothed_weighted_discrep_finset_sum Finset.univ
    (a := fun i ↦ Option.elim i (fun p ↦ if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i ↦ Option.elim i 0 fun _ ↦ 1 / (card Γ : ℝ))
    (fun i ↦ by cases i
                exact fun p ↦ (h.prime_share_complement_bounds p).1
                exact h.1 _)
    (fun i ↦ by cases i
                exact fun p ↦ (h.prime_share_complement_bounds p).2
                exact h.distribution_entry_le_one _)
    ht
  simp only [sum_option, Option.elim] at hsum
  rw [add_comm, ← hsum]
  unfold smoothedPrimeDiscrepancy smoothedWeightedPrimeDiscrepancy
  rw [← integrated_weighted_discrep_one_eq]
  unfold integratedWeightedPrimeDiscrepancy
  have hw : weightedLogSmoothedPrimeSum (fun p ↦
      (if p.Prime then 1 - ∑ c, sh c p else 0) + ∑ c, sh c p) = weightedLogSmoothedPrimeSum (fun _ ↦ 1) := by
    funext X
    exact Finset.sum_congr rfl fun p hp ↦ by simp_all
  simp_all

end ShuktaAnalysis
namespace ShuktaAnalysis

open Real MeasureTheory Filter

/-- Positive reciprocal mass in power windows gives eventual existence of a member in a suitable power window. -/
theorem HasReciprocalMassInPowerWindows.eventually_exists_prime_in_power_window {𝒬 : Set ℕ} (h : HasReciprocalMassInPowerWindows 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, ∃ q ∈ 𝒬, x ^ A ≤ q ∧ (q : ℝ) ≤ x ^ B := by
  classical
  obtain ⟨B, c, hc, hB⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_ge_atTop 0] with x hx hx0
  obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_le hx).ne'
  simp [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (rpow_nonneg hx0 B)] at hq
  aesop

theorem tsum_primes_le_of_finset_le {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, f p ≤ c) : ∑' p : Nat.Primes, f p ≤ c := by
  refine tsum_le_of_sum_le' (by simpa using h ∅ (by simp)) fun s ↦ ?_
  have := h (s.image Subtype.val) fun p hp ↦ by obtain ⟨p', _, rfl⟩ := Finset.mem_image.1 hp
                                                exact p'.2
  exact (Finset.sum_image fun a _ b _ hab ↦ Subtype.val_injective hab).symm.le.trans this

open Finset in
private theorem abs_le_sum_of_lower {ι : Type*} [Fintype ι] (f b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, -b i ≤ f i) (i : ι) :
    |f i| ≤ |∑ j, f j| + ∑ j, b j := by
  have h := single_le_sum (f := fun j ↦ f j + b j)
    (fun j _ ↦ by linarith [hf j]) (mem_univ i)
  have hi := single_le_sum (fun j _ ↦ hb j) (mem_univ i)
  rw [sum_add_distrib] at h
  grind [abs_le, le_abs_self, abs_nonneg]

variable {Γ} [Fintype Γ] {sh : Γ → ℕ → ℝ}

open Fintype in
/-- A weighted prime grid estimate gives an eventual exponentially small upper bound for logarithmic discrepancy increments at prime shifts. -/
theorem HasWeightedPrimeGridEstimate.eventually_log_discrep_increment_le [Nonempty Γ] (hSubgradBound : IsPrimeShareDistribution sh) {𝒬 : Set ℕ} {δ : ℝ}
    (h : HasWeightedPrimeGridEstimate sh 𝒬 δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → ∀ c : Γ,
        smoothedWeightedPrimeDiscrepancy (sh c) (1 / card Γ) (t + log q) -
          smoothedWeightedPrimeDiscrepancy (sh c) (1 / card Γ) t ≤ C * rexp (-δ * t) := by
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B ↦ ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht ht0 q hq hl hu c
  have h1 := (one_le_exp (mul_nonneg (by linarith) ht0)).trans hl
  have h2 := exp_pos t
  have h3 := smoothed_weighted_discrep_sub_eq (α := 1 / card Γ) (hSubgradBound.1 c)
    (hSubgradBound.distribution_entry_le_one c)
    (one_le_exp ht0) (show exp t ≤ q * exp t by nlinarith)
  rw [log_mul (by linarith) h2.ne', log_exp, add_comm, mul_div_cancel_right₀ _ h2.ne'] at h3
  have h4 := tsum_primes_le_of_finset_le (ht q hq (by rwa [← exp_mul, mul_comm])
    (by rwa [← exp_mul, mul_comm]) c)
  rw [← exp_mul, mul_comm t, div_eq_mul_one_div 4] at h4
  linarith

open Real MeasureTheory Filter Topology Set

end ShuktaAnalysis
namespace ShuktaAnalysis.LaplaceContinuation

open Real MeasureTheory Filter Topology Set

/-- Integrates a complex valued function against the complex Laplace exponential over the positive real axis. -/
noncomputable def halfLineLaplace (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), g t * Complex.exp (-s * t)

/-- Integrability at real Laplace parameters gives integrability at complex parameters with the same real parts. -/
theorem integrableOn_cexp_of_real_laplace {g : ℝ → ℂ} {a : ℝ} {s : ℂ}
    (h : IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-(a : ℂ) * t)) (Ioi 0))
    (hs : a ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-s * t)) (Ioi 0) := by
  refine (h.mul_bdd (c := 1) (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (((a : ℂ) - s) * t)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)).congr (.of_forall fun t ↦ ?_)
  · rw [Complex.norm_exp, exp_le_one_iff]
    simp [sub_mul]
    nlinarith [mem_Ioi.1 ht]
  · dsimp only
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring

theorem mul_exp_neg_le_exp_half {δ t : ℝ} (hδ : 0 < δ) : t * rexp (-δ * t) ≤ 1 / δ := by
  rw [le_div_iff₀ hδ, neg_mul, exp_neg, mul_right_comm, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  linarith [add_one_le_exp (δ * t)]

/-- Laplace integrability throughout an open right half plane implies integrability of the first moment in the same half plane. -/
theorem integrableOn_laplace_first_moment {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ (-(t : ℂ) * g t) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
  intro σ hσ
  refine ((hint ((σ₀ + σ) / 2) (by linarith)).bdd_mul (c := 1 / ((σ - σ₀) / 2)) (by fun_prop :
    Continuous fun t : ℝ ↦ -(t : ℂ) * Complex.exp (-(((σ - σ₀) / 2 : ℝ) : ℂ) * t)).aestronglyMeasurable
    ?_).congr (ae_of_all _ fun t ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real, norm_of_nonneg (le_of_lt ht)]
    simpa using mul_exp_neg_le_exp_half (by linarith : 0 < (σ - σ₀) / 2)
  · dsimp only
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    ring

open Complex in
/-- Differentiating the half line Laplace transform inserts minus the integration variable in the integrand. -/
theorem hasDerivAt_half_line_laplace {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ g t * exp (-(σ : ℂ) * t)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt (halfLineLaplace g) (halfLineLaplace (fun t ↦ -(t : ℂ) * g t) s) s := by
  have hi {z : ℂ} (hz : σ₀ < z.re) := integrableOn_cexp_of_real_laplace (hint _ hz) le_rfl
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (t : ℝ) ↦ g t * exp (-z * t))
    (F' := fun (z : ℂ) (t : ℝ) ↦ (-(t : ℂ) * g t) * exp (-z * t))
    ((isOpen_lt continuous_const continuous_re).mem_nhds (show (s.re + σ₀) / 2 < s.re by linarith))
    (Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun z hz ↦ (hi hz).1)
    (hi hs)
    (integrableOn_cexp_of_real_laplace (integrableOn_laplace_first_moment hint _ hs) le_rfl).1
    ?_ (integrableOn_laplace_first_moment hint _ (by linarith : σ₀ < (s.re + σ₀) / 2)).norm ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    simp only [norm_mul, norm_cexp_neg_mul_eq_exp_re, ofReal_re]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [mem_Ioi.1 ht])) (by positivity)
  · filter_upwards with t z _
    convert (((hasDerivAt_neg z).mul_const (t : ℂ)).cexp).const_mul (g t) using 1
    ring

/-- The iterated derivative of a Laplace transform is the transform of the corresponding signed moment. -/
theorem iteratedDeriv_half_line_laplace (n : ℕ) : ∀ {g : ℝ → ℂ} {σ₀ : ℝ},
    (∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) →
    ∀ {s : ℝ}, σ₀ < s →
      IntegrableOn (fun t : ℝ ↦ ((-(t : ℂ)) ^ n * g t) * Complex.exp (-(s : ℂ) * t)) (Ioi 0) ∧
      iteratedDeriv n (halfLineLaplace g) s = halfLineLaplace (fun t ↦ (-(t : ℂ)) ^ n * g t) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro g σ₀ hg s hs
    have hm := ih (integrableOn_laplace_first_moment hg) hs
    refine ⟨hm.1.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi, ?_⟩
    rw [iteratedDeriv_succ', EventuallyEq.iteratedDeriv_eq n (Eventually.mono
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs) fun z hz ↦ (hasDerivAt_half_line_laplace hg hz).deriv),
      hm.2]
    ring

open Real MeasureTheory Filter Topology Set Nat

open ENNReal in
/-- For an eventually nonnegative function, a summable series of weighted moments gives Laplace integrability at the shifted real parameter. -/
theorem laplace_integrable_of_moment_series {f : ℝ → ℝ} {a r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hpos : ∀ t, T < t → 0 ≤ f t)
    (hDualQuadForm : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ n * (f t * rexp (-a * t))) (Ioi 0))
    (hsum : Summable (fun n : ℕ ↦
      ∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t)))) :
    IntegrableOn (fun t : ℝ ↦ f t * rexp (-(a - r) * t)) (Ioi 0) := by
  let g t := f t * rexp (-a * t)
  let k (n : ℕ) (t : ℝ) := (r * t) ^ n / (n ! : ℝ) * g t
  have hg : IntegrableOn g (Ioi 0) := by simpa [g] using hDualQuadForm 0
  have hk n : IntegrableOn (k n) (Ioi 0) :=
    IntegrableOn.congr_fun ((hDualQuadForm n).const_mul (r ^ n / (n ! : ℝ)))
      (fun t _ ↦ by simp [k, g, mul_pow]; ring) measurableSet_Ioi
  let H := Ioc (0 : ℝ) T
  let U := Ioi T
  have hH : H ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hU := Ioi_subset_Ioi hT
  have hE (t : ℝ) : rexp (r * t) * g t = f t * rexp (-(a - r) * t) := by
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  have hi : IntegrableOn (fun t ↦ rexp (r * t) * g t) H :=
    (hg.mono_set hH).bdd_mul (c := rexp (r * T)) (by fun_prop : Continuous fun t : ℝ ↦ rexp (r * t)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [norm_of_nonneg (exp_pos _).le]
        gcongr
        exact ht.2)
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  refine (hi.congr_fun (fun t _ ↦ hE t) measurableSet_Ioc).union ?_
  refine ⟨((by fun_prop : Continuous fun t : ℝ ↦ rexp (r * t)).aestronglyMeasurable.mul (hg.mono_set hU).1).congr
    (.of_forall hE), ?_⟩
  have hp n t (ht : t ∈ U) : 0 ≤ k n t := by
    have := hpos t ht
    have : 0 ≤ t := hT.trans ht.le
    positivity
  have hhead : Summable (fun n ↦ ∫ t in H, k n t) := by
    refine Summable.of_norm_bounded ((summable_pow_div_factorial (r * T)).mul_right (∫ t in H, ‖g t‖))
      fun n ↦ (norm_integral_le_of_norm_le ((hg.mono_set hH).norm.const_mul _) ?_).trans_eq
        (integral_const_mul _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    dsimp only [k]
    rw [norm_mul, norm_of_nonneg (by positivity)]
    gcongr
    exact ht.2
  have htail : Summable (fun n ↦ ∫ t in U, k n t) :=
    (hsum.sub hhead).congr fun n ↦ by
      rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hk n).mono_set hH) ((hk n).mono_set hU), add_sub_cancel_left]
  change ∫⁻ t in U, ‖f t * rexp (-(a - r) * t)‖ₑ < ⊤
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ ∑' n, ENNReal.ofReal (k n t))
    (fun t ht ↦ by
      have hs := (NormedSpace.expSeries_div_hasSum_exp (r * t)).mul_right (g t)
      rw [← exp_eq_exp_ℝ, hE] at hs
      rw [enorm_eq_ofReal (mul_nonneg (hpos t ht) (exp_pos _).le), ← hs.tsum_eq,
        ofReal_tsum_of_nonneg (fun n ↦ hp n t ht) hs.summable]),
    lintegral_tsum (fun n ↦ ((hk n).mono_set hU).aemeasurable.ennreal_ofReal)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal ((hk _).mono_set hU)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hp _ t ht)]
  rw [← ofReal_tsum_of_nonneg (fun n ↦ setIntegral_nonneg measurableSet_Ioi (hp n)) htail]
  exact ofReal_lt_top

end ShuktaAnalysis.LaplaceContinuation
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology Set Nat
open ShuktaAnalysis.LaplaceContinuation

theorem integrableOn_laplace_mono_param {f : ℝ → ℝ} {σ σ' : ℝ} (hle : σ ≤ σ')
    (h : IntegrableOn (fun t : ℝ ↦ f t * rexp (-σ * t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ f t * rexp (-σ' * t)) (Ioi 0) := by
  have hc : IntegrableOn (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    exact_mod_cast Integrable.ofReal (𝕜 := ℂ) h
  simpa only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, RCLike.re_to_complex,
    Complex.ofReal_re] using (integrableOn_cexp_of_real_laplace (s := σ') hc (by simpa)).re

open Complex in
/-- For an eventually nonnegative function, analytic continuation across the real axis extends its interval of Laplace integrability. -/
theorem landau_laplace_integrable_of_analytic {f : ℝ → ℝ} {F : ℂ → ℂ} {σ₀ σ₁ σ₂ t₀ : ℝ}
    (h₁₂ : σ₁ < σ₂)
    (hpos : ∀ t ≥ t₀, 0 ≤ f t)
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun t : ℝ ↦ f t * rexp (-σ * t)) (Ioi 0))
    (hF : ∀ σ : ℝ, σ₀ < σ → σ < σ₂ → AnalyticAt ℂ F σ)
    (hLaplaceRepresentation : ∀ σ : ℝ, σ₁ < σ → σ < σ₂ →
      F σ = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * exp (-(σ : ℂ) * t)) :
    ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ ↦ f t * rexp (-σ * t)) (Ioi 0) := by
  intro σ hσ
  by_contra H
  set S := {τ | IntegrableOn (fun t : ℝ ↦ f t * rexp (-τ * t)) (Ioi 0)}
  have hb : ∀ τ ∈ S, σ ≤ τ := fun τ hτ ↦ not_lt.1 fun h ↦ H (integrableOn_laplace_mono_param h.le hτ)
  have hne : S.Nonempty := ⟨σ₁ + 1, hint _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨σ, hb⟩
  have h0 := le_csInf hne hb
  have h1 := le_of_forall_gt_imp_ge_of_dense fun τ hτ ↦ csInf_le hbdd (hint τ hτ)
  have hgt : ∀ τ, sInf S < τ → τ ∈ S := fun τ hτ ↦ by
    obtain ⟨τ', h1, h2⟩ := exists_lt_of_csInf_lt hne hτ
    exact integrableOn_laplace_mono_param h2.le h1
  have hgint : ∀ τ : ℝ, sInf S < τ →
      IntegrableOn (fun t : ℝ ↦ (f t : ℂ) * exp (-(τ : ℂ) * t)) (Ioi 0) :=
    fun τ hτ ↦ by exact_mod_cast Integrable.ofReal (hgt τ hτ)
  have hL := DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (hasDerivAt_half_line_laplace hgint hz).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)
  obtain ⟨η, hη, hB⟩ := (hF _ (by linarith) (by linarith : sInf S < σ₂)).exists_ball_analyticOnNhd
  obtain ⟨ρ, hρ, hρη, hρ2⟩ : ∃ ρ > 0, ρ ≤ η ∧ ρ ≤ σ₂ - sInf S :=
    ⟨_, lt_min hη (by linarith), min_le_left _ _, min_le_right _ _⟩
  set a := sInf S + ρ / 4 with ha
  set r := 3 * ρ / 8 with hr
  have haS : sInf S < a := by linarith
  have hFL : F =ᶠ[𝓝 (a : ℂ)] halfLineLaplace fun t ↦ (f t : ℂ) :=
    ((hF a (by linarith) (by linarith)).frequently_eq_iff_eventually_eq (hL a haS)).1
      (((continuous_ofReal.continuousWithinAt (s := {a}ᶜ)).tendsto_nhdsWithin fun _ h ↦ by simpa).frequently
        ((eventuallyEq_of_mem (Ioo_mem_nhds haS (by linarith)) (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun x hx ↦ (hF x (by grind) hx.2).restrictScalars.comp (ofRealCLM.analyticAt x))
      (fun x hx ↦ (hL x hx.1).restrictScalars.comp (ofRealCLM.analyticAt x)) isPreconnected_Ioo
      (z₀ := (σ₁ + σ₂) / 2) ⟨by linarith, by linarith⟩
      (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun x hx ↦
        hLaplaceRepresentation x hx.1 hx.2))).filter_mono nhdsWithin_le_nhds).frequently)
  have hz : ((a - r : ℝ) : ℂ) ∈ Metric.ball (a : ℂ) (ρ / 2) :=
    Metric.mem_ball.2 ((isometry_ofReal.dist_eq _ _).trans_lt
      (by rw [Real.dist_eq, abs_lt]
          grind))
  have hT := hasSum_taylorSeries_on_ball (hB.mono (Metric.ball_subset_ball' (by
    rw [isometry_ofReal.dist_eq, Real.dist_eq, abs_of_pos (by linarith : 0 < a - sInf S)]
    linarith))).differentiableOn hz
  have hm n := iteratedDeriv_half_line_laplace n hgint haS
  linarith [csInf_le hbdd (laplace_integrable_of_moment_series (by linarith : 0 ≤ r) (le_max_right t₀ 0)
    (fun t ht ↦ hpos t ((le_max_left _ _).trans ht.le)) (fun n ↦ Integrable.mono (hm n).1
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ n).aestronglyMeasurable.mul (hgt a haS).1)
      (ae_of_all _ fun t ↦ le_of_eq (by simp [norm_exp]
                                        ring)))
    (summable_ofReal.1 (hT.summable.congr fun n ↦ by
      rw [hFL.iteratedDeriv_eq n, (hm n).2, halfLineLaplace,
        smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      push_cast
      rw [← neg_mul_neg (r : ℂ), mul_pow]
      ring)))]

open Real MeasureTheory Filter Topology

/-- An eventual exponential upper bound on forward increments with a positive minimum step gives the same decay rate for the limit minus the function. -/
theorem limit_sub_le_of_forward_increments {G : ℝ → ℝ} {c C δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hG : Tendsto G atTop (𝓝 c))
    (hPrimaryStepRepresentation : ∀ᶠ t in atTop, ∃ t' ≥ t + h, G t' - G t ≤ C * rexp (-δ * t)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ t in atTop, c - G t ≤ C' * rexp (-δ * t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hPrimaryStepRepresentation
  choose! n hn hn' using hT
  obtain ⟨D, hD, hC⟩ : ∃ D ≥ 0, C ≤ D * (1 - rexp (-δ * h)) :=
    ⟨_, le_max_right _ 0, (div_le_iff₀ (sub_pos.2 (exp_lt_one_iff.2 (by nlinarith)))).1 (le_max_left _ _)⟩
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have key : ∀ k : ℕ, t + k * h ≤ n^[k] t ∧
      G (n^[k] t) + D * rexp (-δ * n^[k] t) ≤ G t + D * rexp (-δ * t) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 : T ≤ n^[k] t := by nlinarith
      have := hn _ h1
      have := hn' _ h1
      have := mul_le_mul_of_nonneg_left ((exp_le_exp.2 (by nlinarith :
        -δ * n (n^[k] t) ≤ -δ * h + -δ * n^[k] t)).trans_eq (exp_add _ _)) hD
      push_cast
      constructor <;> linarith [ih.1, ih.2, mul_le_mul_of_nonneg_right hC (exp_pos (-δ * n^[k] t)).le]
  linarith [le_of_tendsto' (hG.comp (tendsto_atTop_mono (fun k ↦ (key k).1) (tendsto_atTop_add_const_left _ t
    (Tendsto.atTop_mul_const hh tendsto_natCast_atTop_atTop)))) fun k ↦ (by
      linarith [(key k).2, mul_nonneg hD (exp_pos (-δ * n^[k] t)).le] : G (n^[k] t) ≤ G t + D * rexp (-δ * t))]

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

/-- The compactly supported bump viewed as a Schwartz function. -/
noncomputable def fourierBumpSchwartz : 𝓢(ℝ, ℂ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

theorem hasCompactSupport_fourier_bump : HasCompactSupport ⇑fourierBumpSchwartz :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

/-- Applies the inverse Fourier transform to the bump in Schwartz space. -/
noncomputable def inverseFourierBumpSchwartz : 𝓢(ℝ, ℂ) := 𝓕⁻ fourierBumpSchwartz

theorem integrable_inverse_bump_first_moment :
    Integrable (fun u : ℝ ↦ |u| * ‖inverseFourierBumpSchwartz u‖) := by
  simpa using inverseFourierBumpSchwartz.integrable_pow_mul volume 1

theorem integral_inverse_fourier_bump_eq_one : ∫ u : ℝ, inverseFourierBumpSchwartz u = 1 := by
  have h0 : fourierBumpSchwartz 0 = 1 := by
    change (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) 0 : ℝ) : ℂ) = 1
    simp [ContDiffBump.one_of_mem_closedBall]
  simpa [fourier_eq, inverseFourierBumpSchwartz, SchwartzMap.fourierInv_coe, h0] using
    congrFun (fourierBumpSchwartz.continuous.fourier_fourierInv_eq fourierBumpSchwartz.integrable
      (𝓕 fourierBumpSchwartz).integrable) 0

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem abs_le_at_zero_add_lipschitz_mul (hG : LipschitzOnWith L G (Ici 0)) {t} (ht : 0 ≤ t) :
    |G t| ≤ |G 0| + L * t := by
  simpa [Real.norm_eq_abs, Real.dist_eq, abs_of_nonneg ht] using
    norm_le_norm_add_const_of_dist_le (hG.dist_le_mul t ht 0 le_rfl)

theorem integrableOn_lipschitz_mul_cexp
    (hG : LipschitzOnWith L G (Ici 0)) {s} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (G t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
  exact (LaplaceTails.integrableOn_laplace_of_lipschitz (LaplaceTails.lipschitzWith_comp_max_zero hG) hs).congr_fun
    (fun t ht ↦ by simp [max_eq_left (le_of_lt ht)]) measurableSet_Ioi

/-- Restricts the exponentially damped real function to the positive axis and regards its values as complex. -/
noncomputable def dampedPositiveAxis (G : ℝ → ℝ) (σ t : ℝ) : ℂ :=
  indicator (Ioi 0) (fun t ↦ (G t : ℂ) * Complex.exp (-σ * t)) t

theorem integrable_damped_positive_axis (hG : LipschitzOnWith L G (Ici 0)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (dampedPositiveAxis G σ) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_lipschitz_mul_cexp hG (s := σ) (by simpa))

/-- Convolving the damped positive axis function with the inverse Fourier bump gives a Fourier integral of its Laplace transform. -/
theorem bump_convolution_eq_laplace_integral (hG : LipschitzOnWith L G (Ici 0))
    (hLaplaceRepresentation : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ∫ u : ℝ, dampedPositiveAxis G σ (T - u) * inverseFourierBumpSchwartz u =
      ∫ ξ : ℝ, fourierBumpSchwartz ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I) := by
  have hg := (integrable_damped_positive_axis hG hσ).comp_sub_left T
  have := fourierBumpSchwartz.continuous
  simp_rw [inverseFourierBumpSchwartz, SchwartzMap.fourierInv_coe, fourierInv_eq', ← integral_const_mul]
  rw [integral_integral_swap ((hg.norm.mul_prod fourierBumpSchwartz.integrable.norm).mono'
    (hg.aestronglyMeasurable.comp_fst.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun z ↦ by simp [Function.uncurry, Complex.norm_exp]))]
  congr 1 with ξ
  rw [hLaplaceRepresentation _ (by simp_all), ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine (integral_sub_left_eq_self _ volume T).symm.trans (congr_arg _ (funext fun u ↦ ?_))
  simp [dampedPositiveAxis, indicator]
  · ring_nf
    simp [Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
    ring_nf

theorem norm_damped_positive_axis_le (hG : LipschitzOnWith L G (Ici 0)) {σ : ℝ} (hσ : 0 ≤ σ)
    (T u : ℝ) : ‖dampedPositiveAxis G σ (T - u) * inverseFourierBumpSchwartz u‖ ≤
      (|G 0| + L * |T|) * ‖inverseFourierBumpSchwartz u‖ + L * (|u| * ‖inverseFourierBumpSchwartz u‖) := by
  have h : ‖dampedPositiveAxis G σ (T - u)‖ ≤ |G 0| + L * |T - u| := by
    by_cases ht : u < T
    · simp [dampedPositiveAxis, ht, Complex.norm_exp, abs_of_pos (sub_pos.2 ht)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 (by nlinarith))).trans
        (abs_le_at_zero_add_lipschitz_mul hG (sub_pos.2 ht).le)
    · simp [dampedPositiveAxis, ht]
      positivity
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left (abs_sub T u) L.coe_nonneg, norm_nonneg (inverseFourierBumpSchwartz u)]

/-- The damped bump convolution tends to the undamped convolution as the damping parameter decreases to zero. -/
theorem tendsto_damped_bump_convolution_zero (hG : LipschitzOnWith L G (Ici 0))
    (T : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ u : ℝ, dampedPositiveAxis G σ (T - u) * inverseFourierBumpSchwartz u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, dampedPositiveAxis G 0 (T - u) * inverseFourierBumpSchwartz u)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ((integrable_damped_positive_axis hG hσ).comp_sub_left
      T).aestronglyMeasurable.mul inverseFourierBumpSchwartz.integrable.aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun σ hσ ↦ .of_forall (norm_damped_positive_axis_le hG (le_of_lt hσ) T))
    ((inverseFourierBumpSchwartz.integrable.norm.const_mul _).add
      (integrable_inverse_bump_first_moment.const_mul _))
    (.of_forall fun u ↦ Tendsto.mul_const _ (Tendsto.mono_left (Continuous.tendsto (by
      unfold dampedPositiveAxis indicator
      split_ifs <;> fun_prop) 0) nhdsWithin_le_nhds))

open Complex in
/-- The Fourier integral over a positive Laplace vertical line tends to the imaginary axis integral as the real part tends to zero. -/
theorem tendsto_bump_laplace_integral_boundary (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re}) (T : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ ξ : ℝ, fourierBumpSchwartz ξ * exp (2 * π * (T * ξ) * I) *
        F (σ + 2 * π * ξ * I)) (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, fourierBumpSchwartz ξ * exp (2 * π * (T * ξ) * I) *
        F (2 * π * ξ * I))) := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod hasCompactSupport_fourier_bump).image
    (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (z.1 : ℂ) + 2 * π * z.2 * I)).exists_bound_of_continuousOn
    (hF.mono (by rintro _ ⟨z, hz, rfl⟩
                 simpa using hz.1.1))
  refine tendsto_integral_filter_of_dominated_convergence _
    (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ((fourierBumpSchwartz.continuous.mul (by fun_prop)).mul
      (hF.comp_continuous (by fun_prop) fun ξ ↦ by simpa using le_of_lt hσ)).aestronglyMeasurable)
    ?_ (fourierBumpSchwartz.integrable.norm.const_mul B) (.of_forall fun ξ ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with σ hσ
    refine .of_forall fun ξ ↦ ?_
    by_cases hξ : ξ ∈ tsupport (⇑fourierBumpSchwartz)
    · simpa [norm_exp, mul_comm B] using mul_le_mul_of_nonneg_left
        (hB _ ⟨(σ, ξ), ⟨⟨le_of_lt hσ.1, le_of_lt hσ.2⟩, hξ⟩, rfl⟩) (norm_nonneg (fourierBumpSchwartz ξ))
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  · exact Tendsto.const_mul _ ((hF _ (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun σ hσ ↦ by simpa using le_of_lt hσ⟩))

open Complex in
/-- The Fourier integral of the compactly supported bump times the imaginary axis restriction tends to zero at infinity. -/
theorem tendsto_bump_fourier_integral_zero (F : ℂ → ℂ) :
    Tendsto (fun T : ℝ ↦ ∫ ξ : ℝ, fourierBumpSchwartz ξ * exp (2 * π * (T * ξ) * I) *
      F (2 * π * ξ * I)) atTop (𝓝 0) := by
  refine ((Real.tendsto_integral_exp_smul_cocompact
    (fun ξ : ℝ ↦ fourierBumpSchwartz ξ * F (2 * π * ξ * I))).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).congr fun T ↦ ?_
  simp 
  congr 1
  funext ξ
  rw [Circle.smul_def, fourierChar_apply, smul_eq_mul]
  push_cast
  ring_nf

/-- Integrates the absolute argument times the norm of the inverse Fourier bump. -/
noncomputable def inverseBumpFirstMoment : ℝ := ∫ u : ℝ, |u| * ‖inverseFourierBumpSchwartz u‖

/-- The convolution error is bounded by the Lipschitz constant times the first bump moment plus a boundary tail. -/
theorem norm_sub_bump_convolution_le (hG : LipschitzOnWith L G (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) :
    ‖(G T : ℂ) - ∫ u : ℝ, dampedPositiveAxis G 0 (T - u) * inverseFourierBumpSchwartz u‖ ≤
      L * inverseBumpFirstMoment + |G 0| * ∫ u in Ici T, ‖inverseFourierBumpSchwartz u‖ := by
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ dampedPositiveAxis G 0 (T - u)) volume := by
    have : (fun u : ℝ ↦ dampedPositiveAxis G 0 (T - u)) = indicator (Iio T) fun u ↦ (G (T - u) : ℂ) := by
      ext
      simp [dampedPositiveAxis, indicator]
    rw [this, aestronglyMeasurable_indicator_iff measurableSet_Iio]
    exact (Complex.continuous_ofReal.comp_continuousOn (hG.continuousOn.comp (by fun_prop)
      fun u hu ↦ sub_nonneg.2 (le_of_lt hu))).aestronglyMeasurable measurableSet_Iio
  have hk := inverseFourierBumpSchwartz.integrable (μ := volume)
  have h1 := integrable_inverse_bump_first_moment.const_mul (L : ℝ)
  have h2 := (hk.norm.indicator (s := Ici T) measurableSet_Ici).const_mul |G 0|
  rw [← mul_one (G T : ℂ), ← integral_inverse_fourier_bump_eq_one, ← integral_const_mul,
    ← integral_sub (hk.const_mul _) (((hk.norm.const_mul _).add
      (integrable_inverse_bump_first_moment.const_mul _)).mono'
      (by exact hm.mul hk.aestronglyMeasurable)
      (.of_forall (norm_damped_positive_axis_le hG le_rfl T)))]
  refine (norm_integral_le_of_norm_le (h1.add h2) (.of_forall fun u ↦ ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul]
    by_cases hu : u < T
    · simpa [dampedPositiveAxis, hu, ← Complex.ofReal_sub, Real.dist_eq, mul_assoc]
        using mul_le_mul_of_nonneg_right (hG.dist_le_mul T hT (T - u) (sub_nonneg.2 hu.le))
          (norm_nonneg (inverseFourierBumpSchwartz u))
    · simp [dampedPositiveAxis, not_lt.1 hu]
      have h := (abs_le_at_zero_add_lipschitz_mul hG hT).trans <|
        add_le_add_right (mul_le_mul_of_nonneg_left (le_trans (le_of_not_gt hu) (le_abs_self u)) L.coe_nonneg) _
      nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (inverseFourierBumpSchwartz u))]
  · rw [integral_add' h1 h2, integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ici,
      inverseBumpFirstMoment]

/-- The function is eventually bounded in absolute value by its Lipschitz constant times the first bump moment plus any positive margin. -/
theorem eventually_abs_le_bump_moment_add (hG : LipschitzOnWith L G (Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hLaplaceRepresentation : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, |G T| ≤ L * inverseBumpFirstMoment + ε := by
  filter_upwards [eventually_ge_atTop 0, (tendsto_zero_iff_norm_tendsto_zero.1
    (tendsto_bump_fourier_integral_zero F)).eventually (eventually_lt_nhds (half_pos hε)),
    ((tendsto_integral_Ici_zero (μ := volume) tendsto_id).const_mul |G 0|).eventually
      (eventually_lt_nhds (show |G 0| * 0 < ε / 2 by simpa using half_pos hε))]
    with T hT h1 h2
  change |G 0| * (∫ u in Ici T, ‖inverseFourierBumpSchwartz u‖) < ε / 2 at h2
  have hD := norm_sub_bump_convolution_le hG hT
  rw [tendsto_nhds_unique (tendsto_damped_bump_convolution_zero hG T)
    ((tendsto_bump_laplace_integral_boundary hF T).congr' (eventually_mem_nhdsWithin.mono fun σ hσ ↦
      (bump_convolution_eq_laplace_integral hG hLaplaceRepresentation hσ T).symm))] at hD
  linarith [(norm_sub_norm_le _ _).trans hD, Complex.norm_real (G T), norm_eq_abs (G T)]

end ShuktaAnalysis
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

/-- A Lipschitz function on the positive axis tends to zero if its Laplace transform extends continuously to the closed right half plane. -/
theorem tendsto_zero_of_laplace_boundary {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}
    (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hLaplaceRepresentation : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t)) :
    Tendsto G atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨c, hc, h⟩ := exists_pos_mul_lt (half_pos hε) (L * inverseBumpFirstMoment)
  have hc0 : (c : ℂ) ≠ 0 := by aesop
  have hR : ∀ s : ℂ, 0 < s.re → (c : ℂ)⁻¹ * F (s / c) =
      ∫ t in Set.Ioi (0 : ℝ), (G (c * t) : ℂ) * Complex.exp (-s * t) := fun s hs ↦ by
    have := integral_comp_mul_left_Ioi (fun v : ℝ ↦ (G v : ℂ) * Complex.exp (-(s / c) * v)) 0 hc
    simp only [mul_zero, Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_inv] at this
    rw [hLaplaceRepresentation (s / c) (by simp_all), ← this]
    field_simp
  filter_upwards [(tendsto_id.atTop_div_const hc).eventually (eventually_abs_le_bump_moment_add
    (L := L * c.toNNReal) (.of_dist_le_mul fun x hx y hy ↦ by
      simpa [dist_eq, ← mul_sub, abs_of_pos hc, mul_assoc, max_eq_left hc.le] using
        hG.dist_le_mul (c * x) (mul_nonneg hc.le hx) (c * y) (mul_nonneg hc.le hy))
    (continuousOn_const.mul (hF.comp (by fun_prop) fun s hs ↦ by simpa using div_nonneg hs hc.le))
    hR (half_pos hε))] with T hT
  simp [mul_div_cancel₀ _ hc.ne', coe_toNNReal _ hc.le] at hT
  rw [dist_eq, sub_zero]
  linarith

open Set

private theorem laplace_add_const {f : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (h : IntegrableOn (fun t ↦ f t * Complex.exp (-s * t)) (Ioi 0)) (c : ℂ) :
    IntegrableOn (fun t ↦ (f t + c) * Complex.exp (-s * t)) (Ioi 0) ∧
      LaplaceContinuation.halfLineLaplace (fun t ↦ f t + c) s =
        LaplaceContinuation.halfLineLaplace f s + c / s := by
  have he := (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).const_mul c
  simp only [LaplaceContinuation.halfLineLaplace, add_mul]
  refine ⟨h.add he, ?_⟩
  rw [integral_add h he, integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using hs) 0]
  simp [div_eq_mul_inv]

open Real MeasureTheory Filter Topology

open Set

/-- Removes the simple pole and the higher prime power remainder from the negative zeta logarithmic derivative, using its regular value at one. -/
noncomputable def regularizedPrimeLogSeries (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

/-- Forms the normalized shifted prime series remainder that appears in the integrated discrepancy transform. -/
noncomputable def primeDiscrepancyLaplaceNumerator (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (regularizedPrimeLogSeries h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem analyticAt_regular_prime_log_series (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (hRealPartFormula : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (regularizedPrimeLogSeries h R) w := by
  obtain rfl | hw := eq_or_ne w 1
  · refine (hR.sub (hh 1 (by norm_num))).congr
      (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (by simp [regularizedPrimeLogSeries]))
    filter_upwards [hR', self_mem_nhdsWithin] with z hz hz'
    change R z - h z = _
    rw [regularizedPrimeLogSeries, if_neg (by simpa using hz'), hz]
    ring
  · refine AnalyticAt.congr (f := fun z ↦ -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      (((analyticAt_zeta_log_deriv hw hz).neg.sub
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw))).sub (hh w hRealPartFormula)) ?_
    filter_upwards [eventually_ne_nhds hw] with z hz'
    grind [regularizedPrimeLogSeries]

theorem analyticAt_prime_discrep_numerator (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hRealPartFormula : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (primeDiscrepancyLaplaceNumerator h R) s := by
  have hq := analyticAt_regular_prime_log_series hh hR hR' (by simp; linarith) hz
  have hn : s + 1 ≠ 0 := ne_of_apply_ne Complex.re (by simp; linarith)
  unfold primeDiscrepancyLaplaceNumerator
  fun_prop (disch := exact pow_ne_zero _ hn)

end ShuktaAnalysis
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology Set NumberField

theorem analyticAt_dslope_of_analyticAt {f : ℂ → ℂ} {a b : ℂ} (ha : AnalyticAt ℂ f a) (hb : AnalyticAt ℂ f b) :
    AnalyticAt ℂ (dslope f a) b := by
  obtain rfl | hab := eq_or_ne b a
  · exact ⟨_, ha.choose_spec.has_fpower_series_dslope_fslope⟩
  · refine AnalyticAt.congr ?_ (f := fun z ↦ (z - a)⁻¹ * (f z - f a)) (by
      filter_upwards [eventually_ne_nhds hab] with z hz
      rw [dslope_of_ne _ hz, slope_def_module, smul_eq_mul])
    fun_prop (disch := positivity)

theorem quartic_mixture_rates_pos : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

/-- The smoothed prime discrepancy differs from a constant by an absolutely integrable error after multiplication by any exponential below the decay exponent. -/
theorem exists_integrable_weighted_discrep_tail {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + log 2,
      smoothedPrimeDiscrepancy t' - smoothedPrimeDiscrepancy t ≤ C * rexp (-δ * t)) :
    ∃ (L : NNReal) (ℓ : ℝ), LipschitzOnWith L smoothedPrimeDiscrepancy (Ici 0) ∧ ∀ σ < δ,
      IntegrableOn (fun t => |smoothedPrimeDiscrepancy t - ℓ| * rexp (σ * t)) (Ioi 0) := by
  obtain ⟨g, hh, hsum⟩ := exists_analytic_prime_power_remainder
  obtain ⟨R, hR, hR'⟩ := exists_zeta_log_deriv_pole_remainder
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L integratedPrimeDiscrepancy (Ici 0) := by
    rw [← integrated_weighted_discrep_one_eq]
    exact ⟨_, (lipschitz_integrated_weighted_discrep (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 1).lipschitzOnWith⟩
  let A := primeDiscrepancyLaplaceNumerator g R
  let J := LaplaceContinuation.halfLineLaplace fun t ↦ (integratedPrimeDiscrepancy t : ℂ)
  have hne {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by aesop
  have hJ {s : ℂ} (hs : 0 < s.re) : J s = A s / s := by
    have h := laplace_weighted_discrep_eq_dirichlet (α := 1)
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hs
    simp only [integrated_weighted_discrep_one_eq, Complex.ofReal_one, one_mul] at h
    change J s = _ at h
    rw [h, hsum _ (by simpa using hs)]
    have hs1 : s + 1 ≠ 1 := by simpa using hne hs
    have hn : s + 1 ≠ 0 := hne (by simp; linarith)
    simp only [A, primeDiscrepancyLaplaceNumerator, regularizedPrimeLogSeries, if_neg hs1, add_sub_cancel_right]
    field_simp [hne hs]
    ring
  have hAnalytic {s : ℂ} (hs : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) : AnalyticAt ℂ A s :=
    analyticAt_prime_discrep_numerator hh hR hR' hs hz
  have hAn (s : ℂ) (hs : 0 ≤ s.re) := hAnalytic (by linarith) (riemannZeta_ne_zero_of_one_le_re (by simp_all : 1 ≤ (s + 1).re))
  have hA0 := hAn 0 (by simp)
  have hreal : ((A 0).re : ℂ) = A 0 := by
    refine Complex.ext (by simp) ?_
    have hc : ContinuousAt A 0 := hA0.continuousAt
    have ht : ContinuousAt (fun σ : ℝ ↦ (A σ).im) 0 := by fun_prop
    have ht' : Tendsto (fun σ : ℝ ↦ (A σ).im) (𝓝[>] 0) (𝓝 (A 0).im) := by simpa [ContinuousWithinAt] using ht.continuousWithinAt (s := Ioi 0)
    rw [Complex.ofReal_im, tendsto_nhds_unique ht'  (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ ↦ ?_))]
    have e : J σ = ((∫ t in Ioi 0, integratedPrimeDiscrepancy t * rexp (-σ * t) : ℝ) : ℂ) := by
      dsimp [J, LaplaceContinuation.halfLineLaplace]
      rw [← integral_complex_ofReal]
      simp
    rw [hJ (by simpa using hσ), div_eq_iff (by simp_all)] at e
    simp_all
  let c := (A 0).re
  let B := dslope A 0
  have hB {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ B s :=
    analyticAt_dslope_of_analyticAt hA0 (hAn s hs)
  have hJB {s : ℂ} (hs : 0 < s.re) : J s = B s + c / s := by
    simp only [hJ hs, B, dslope_of_ne _ (hne hs), slope_def_module, smul_eq_mul, sub_zero]
    rw [show (c : ℂ) = A 0 from hreal]
    simp [div_eq_inv_mul]
    ring
  have hlim : Tendsto integratedPrimeDiscrepancy atTop (𝓝 c) := by
    have hc : LipschitzOnWith L (fun t ↦ integratedPrimeDiscrepancy t - c) (Ici 0) := by
      intro x hx y hy
      aesop
    simpa using (tendsto_zero_of_laplace_boundary hc (fun s hs ↦ (hB hs).continuousAt.continuousWithinAt)
      fun s hs ↦ by
        have e := (laplace_add_const hs (integrableOn_lipschitz_mul_cexp hL hs) (-(c : ℂ))).2
        change _ = J s + _ at e
        rw [hJB hs, neg_div, add_neg_cancel_right] at e
        simpa only [LaplaceContinuation.halfLineLaplace, ← sub_eq_add_neg, Complex.ofReal_sub] using e.symm).add_const c
  let w : Fin 3 → ℝ := ![12, -24, 12]
  let r : Fin 3 → ℝ := ![1, 2, 3]
  have hr := quartic_mixture_rates_pos
  have hSlim : Tendsto smoothedPrimeDiscrepancy atTop (𝓝 (4 * c)) := by
    have h' := tendsto_exp_mixture_tail (a := w) hr hL hlim
    rwa [show c * ∑ k, w k / r k = 4 * c by simp [w, r, Fin.sum_univ_three]; ring] at h'
  obtain ⟨C, hC⟩ := h
  obtain ⟨M, _, hM⟩ := limit_sub_le_of_forward_increments hδ (log_pos one_lt_two) hSlim hC
  obtain ⟨T, hT⟩ := eventually_atTop.mp hM
  let f t := smoothedPrimeDiscrepancy t - 4 * c + M * rexp (-δ * t)
  let F (s : ℂ) := (∑ k, (w k : ℂ) * (B s - B (r k)) / (r k - s)) + M / (s + δ)
  have hf (s : ℂ) : (fun t ↦ (f t : ℂ) * Complex.exp (-s * t)) =
      fun t ↦ ((smoothedPrimeDiscrepancy t : ℂ) + -(4 * (c : ℂ))) * Complex.exp (-s * t) +
        M * Complex.exp (-(s + δ) * t) := by
    ext t
    simp only [f]
    push_cast
    rw [add_mul, mul_assoc, ← Complex.exp_add, show -(δ : ℂ) * t + -s * t = -(s + δ) * t by ring]
    ring
  obtain ⟨L', hL'⟩ : ∃ L, LipschitzOnWith L smoothedPrimeDiscrepancy (Ici 0) :=
    exists_lipschitzOn_exp_mixture hr hL
  have h₁ {s : ℂ} (hs : 0 < s.re) := laplace_add_const hs
    (integrableOn_lipschitz_mul_cexp hL' hs) (-(4 * (c : ℂ)))
  have h₂ {s : ℂ} (hs : 0 < s.re) := (integrableOn_exp_mul_complex_Ioi (a := -(s + δ))
    (by simp; linarith) 0).const_mul (M : ℂ)
  have hi {s : ℂ} (hs : 0 < s.re) :
      IntegrableOn (fun t ↦ (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    rw [hf]
    exact (h₁ hs).1.add (h₂ hs)
  have hnr (σ : ℝ) (hσ : σ < 1) (k : Fin 3) : (r k : ℂ) - σ ≠ 0 := by
    have hk : 1 ≤ r k := by fin_cases k <;> norm_num [r]
    exact sub_ne_zero.2 (Complex.ofReal_injective.ne (hσ.trans_le hk).ne')
  have hLand := landau_laplace_integrable_of_analytic (f := f) (F := F) (σ₀ := -δ) (σ₂ := 1) zero_lt_one
    (fun t ht ↦ by dsimp [f]; linarith [hT t ht])
    (fun σ hσ ↦ by simpa only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      RCLike.re_to_complex, Complex.ofReal_re] using (hi (s := σ) (by simpa using hσ)).re)
    (fun σ hσ hσ1 ↦ by
      have hz : riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
        rcases le_or_gt 0 σ with h0 | h0
        · exact riemannZeta_ne_zero_of_one_le_re (by simp_all)
        · exact_mod_cast riemann_zeta_ne_zero_real_unit_interval (by linarith) (by linarith)
      have hB' := analyticAt_dslope_of_analyticAt hA0
        (hAnalytic (by simp; linarith) hz)
      fun_prop (disch := first | exact (hnr σ hσ1) _ | (norm_cast; linarith)))
    (fun σ hσ hσ1 ↦ by
      have hs : 0 < (σ : ℂ).re := by simpa
      have hEq := (h₁ hs).2
      simp only [LaplaceContinuation.halfLineLaplace] at hEq
      have hSm := laplace_exp_mixture_eq_sum (a := w) hr hL hs
        (fun k ↦ (sub_ne_zero.mp (hnr σ hσ1 k)).symm)
      change (∫ t in Ioi 0, (smoothedPrimeDiscrepancy t : ℂ) * Complex.exp (-σ * t)) =
        ∑ k, (w k : ℂ) * (J σ - J (r k)) / (r k - σ) at hSm
      rw [hf, integral_add (h₁ hs).1 (h₂ hs), hEq, hSm, integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith) 0, hJB hs]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, mul_div_assoc]
      simp_rw [fun k ↦ hJB (s := r k) (by simpa using hr k)]
      simp [F, w, r, Fin.sum_univ_three]
      have h1 := hnr σ hσ1 0
      have h2 := hnr σ hσ1 1
      have h3 := hnr σ hσ1 2
      simp [r] at h1 h2 h3
      field_simp [hne hs, h1, h2, h3]
      ring)
  refine ⟨L', 4 * c, hL', fun σ hσ ↦ ?_⟩
  refine IntegrableOn.congr_fun (Integrable.abs ((hLand (-σ) (by linarith)).sub
    ((integrableOn_exp_mul_Ioi (by linarith : σ - δ < 0) 0).const_mul M))) (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, f, neg_neg, add_mul, mul_assoc, ← exp_add]
  rw [show -δ * t + σ * t = (σ - δ) * t by ring, add_sub_cancel_right, abs_mul, abs_of_pos (exp_pos _)]

/-- A Lipschitz function with exponentially weighted integrable distance from a constant satisfies a pointwise exponential bound at half the weight exponent. -/
theorem exp_decay_of_lipschitz_weighted_L1 {S : ℝ → ℝ} {L : NNReal} {ℓ σ : ℝ}
    (hS : LipschitzOnWith L S (Ici 0)) (hσ : 0 ≤ σ)
    (hint : IntegrableOn (fun t ↦ |S t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |S t - ℓ| ≤ C * rexp (-(σ / 2) * t) := by
  set I := ∫ u in Ioi (0 : ℝ), |S u - ℓ| * rexp (σ * u)
  refine ⟨sqrt (4 * (L + 1) * I), sqrt_nonneg _, fun t ht ↦ ?_⟩
  set m := |S t - ℓ| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  have hsub : Ioc t (t + m / (2 * (L + 1))) ⊆ Ioi 0 := by grind
  have hb : ∀ u ∈ Ioc t (t + m / (2 * (L + 1))), m / 2 * rexp (σ * t) ≤ |S u - ℓ| * rexp (σ * u) := by
    intro u hu
    have hd := hS.dist_le_mul u (mem_Ici.2 (ht.trans hu.1.le)) t (mem_Ici.2 ht)
    rw [dist_eq, dist_eq, abs_of_pos (sub_pos.2 hu.1), abs_sub_comm] at hd
    have := (le_div_iff₀ (by positivity)).1 (by grind : u - t ≤ m / (2 * (L + 1)))
    have := abs_sub_le (S t) (S u) ℓ
    exact mul_le_mul (by nlinarith) (exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.1.le hσ))
      (exp_pos _).le (abs_nonneg _)
  have h1 := setIntegral_ge_of_const_le_real measurableSet_Ioc (by simp) hb
    (hint.mono_set hsub)
  have : 0 ≤ m / (2 * (L + 1)) := by positivity
  rw [measureReal_def, volume_Ioc, ENNReal.toReal_ofReal (by linarith), add_sub_cancel_left] at h1
  have h2 := h1.trans (setIntegral_mono_set hint (Eventually.of_forall fun u ↦ mul_nonneg (abs_nonneg _)
    (exp_pos _).le) (Eventually.of_forall hsub))
  rw [show m / 2 * rexp (σ * t) * (m / (2 * (L + 1))) = m ^ 2 * rexp (σ * t) / (4 * (L + 1)) by grind,
    div_le_iff₀ (by positivity)] at h2
  refine (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, sq_sqrt (by positivity), ← exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(σ / 2) * t) = -(σ * t) by
    linarith, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  linarith

theorem tendsto_mul_exp_neg_rate_atTop_zero (b c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (b * t + c) * rexp (-a * t)) atTop (𝓝 0) := by
  have h n := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
  have := ((h 1).const_mul (b / a)).add ((h 0).const_mul c)
  grind

/-- A sufficiently late exponential window contains two elements whose logarithmic ratio lies between the prescribed exponentially small lower bound and a smaller exponential upper bound. -/
theorem eventually_exists_exp_window_log_gap {𝒬 : Set ℕ} (h : HasReciprocalMassInPowerWindows 𝒬) {A η σ : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hηA : η < A) (hησ : η < σ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, ∃ q' ∈ 𝒬,
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ rexp (A * t) ≤ q' ∧ (q' : ℝ) ≤ rexp (B * t) ∧
        rexp (-σ * t) ≤ log ((q' : ℝ) / q) ∧ log ((q' : ℝ) / q) ≤ rexp (-η * t) := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  let a t := rexp (-η * t)
  have hlim (k : ℝ) (hk : η < k) (c : ℝ) :
      Tendsto (fun t ↦ (|B| * t / a t + 1) * (c * rexp (-k * t))) atTop (𝓝 0) := by
    have h := (tendsto_mul_exp_neg_rate_atTop_zero (c * |B|) 0 (sub_pos.2 hk)).add
      (tendsto_mul_exp_neg_rate_atTop_zero 0 c (hη.trans hk))
    simpa only [add_zero] using h.congr (fun t ↦ by
      rw [show rexp (-(k - η) * t) = rexp (-k * t) / a t by
        rw [← exp_sub]
        congr 1
        ring]
      ring)
  have : ∀ᶠ t : ℝ in atTop, (|B| * t / a t + 1) * (2 * rexp (-σ * t) + rexp (-A * t)) < c :=
    (((hlim σ hησ 2).add (hlim A hηA 1)).congr fun t ↦ by
      ring).eventually (gt_mem_nhds (by simpa))
  filter_upwards [tendsto_exp_atTop.eventually hab, this, eventually_ge_atTop (0 : ℝ)]
    with t hsum hlt ht
  simp only [← exp_mul, mul_comm t] at hsum
  let W := (Finset.Icc ⌈rexp (A * t)⌉₊ ⌊rexp (B * t)⌋₊).filter (· ∈ 𝒬)
  change c ≤ ∑ q ∈ W, (1 : ℝ) / q at hsum
  by_contra hno
  push Not at hno
  have ha : 0 < a t := exp_pos _
  set ρ := rexp (-σ * t)
  have hρ : 0 < ρ := exp_pos _
  set kf : ℕ → ℕ := fun q ↦ ⌊log q / a t⌋₊
  have hmem (q) (hq : q ∈ W) : rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ q ∈ 𝒬 := by
    rcases Finset.mem_filter.mp hq with ⟨hq, hQ⟩
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (exp_pos _).le] at hq
    exact ⟨hq.1, hq.2, hQ⟩
  have hmaps : ∀ q ∈ W,
      kf q ∈ Finset.range (⌊|B| * t / a t⌋₊ + 1) := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hmem q hq
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ ha.le)
    rw [← log_exp (|B| * t)]
    exact log_le_log ((exp_pos _).trans_le h1)
      (h2.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self B) ht)))
  have hF (k : ℕ) : ∑ q ∈ W.filter (fun q ↦ kf q = k), (1 : ℝ) / q ≤ 2 * ρ + rexp (-A * t) := by
    set G := W.filter (fun q ↦ kf q = k)
    rcases G.eq_empty_or_nonempty with hG | hG
    · rw [hG, Finset.sum_empty]
      positivity
    set m := G.min' hG
    have hmG := G.min'_mem hG
    obtain ⟨hm1, hm2, hmQ⟩ := hmem m (Finset.mem_filter.mp hmG).1
    have hm0 := (exp_pos _).trans_le hm1
    have h1 : (1 : ℝ) ≤ rexp (A * t) := by simp_all
    have bin (q) (hq : q ∈ G) := (Nat.floor_eq_iff
      (div_nonneg (log_nonneg (h1.trans (hmem q (Finset.mem_filter.mp hq).1).1)) ha.le)).mp
      (show kf q = k from (Finset.mem_filter.mp hq).2)
    have hle : ∀ q ∈ G, m ≤ q ∧ q ≤ ⌊(m : ℝ) * rexp ρ⌋₊ := by
      intro q hqG
      obtain ⟨hq1, hq2, hqQ⟩ := hmem q (Finset.mem_filter.mp hqG).1
      refine ⟨G.min'_le q hqG, ?_⟩
      have hq0 := (exp_pos _).trans_le hq1
      have e : log q / a t - log m / a t < 1 := by linarith [(bin q hqG).2, (bin m hmG).1]
      rw [← sub_div, div_lt_one ha, ← log_div hq0.ne' hm0.ne'] at e
      rw [Nat.le_floor_iff (by positivity), mul_comm (m : ℝ), ← div_le_iff₀ hm0,
        ← log_le_iff_le_exp (div_pos hq0 hm0)]
      exact le_of_not_gt fun h ↦ e.not_ge (hno m hmQ q hqQ hm1 hm2 hq1 hq2 h.le).le
    calc ∑ q ∈ G, (1 : ℝ) / q ≤ ∑ q ∈ G, (1 : ℝ) / m :=
          Finset.sum_le_sum fun q hq => one_div_le_one_div_of_le hm0 (by simp_all)
      _ = G.card / m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Finset.Icc m ⌊(m : ℝ) * rexp ρ⌋₊).card / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          exact_mod_cast Finset.card_le_card fun q hq => Finset.mem_Icc.mpr (hle q hq)
      _ ≤ ((m : ℝ) * rexp ρ + 1 - m) / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          rw [Nat.card_Icc, Nat.cast_sub (by grind), Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ m * rexp ρ)]
      _ = (rexp ρ - 1) + 1 / m := by grind
      _ ≤ 2 * ρ + rexp (-A * t) := by
          have := abs_exp_sub_one_le
            (by rw [abs_of_pos hρ]
                exact exp_le_one_iff.mpr (by nlinarith))
          have h2 : 1 / (m : ℝ) ≤ rexp (-A * t) := by
            rw [neg_mul, exp_neg, ← one_div]
            gcongr
          grind
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  have := hsum.trans (Finset.sum_le_sum fun k _ => hF k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at this
  linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ |B| * t / a t))
    (by positivity : (0 : ℝ) ≤ 2 * ρ + rexp (-A * t))]


open Finset in
/-- A Lipschitz function with exponentially small increments along the prescribed logarithmic shifts converges with an error of the same exponential rate. -/
theorem tendsto_with_exp_error_of_log_shifts {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Ici 0)) (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (hPrimaryStepRepresentation : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + log q) - S t| ≤ C * rexp (-σ * t)) :
    ∃ ℓ, Tendsto S atTop (𝓝 ℓ) := by
  let η := min A (σ / 4)
  have hη : 0 < η := lt_min hA (by positivity)
  have hηA : η ≤ A := min_le_left _ _
  have hησ : η ≤ σ / 4 := min_le_right _ _
  obtain ⟨K, hK, hE⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ in atTop,
      ∀ s ∈ Icc p (2 * p), |S s - S p| ≤ K * rexp (-η * p) := by
    obtain ⟨B, hB⟩ := eventually_exists_exp_window_log_gap hPowerWindowReciprocalMass
      (mul_pos three_pos hA) hη (by linarith) (show η < 2 * η by linarith)
    obtain ⟨C, hC⟩ := hPrimaryStepRepresentation B
    obtain ⟨T, hT⟩ := eventually_atTop.1 hC
    set C₀ := max C 0
    have hc : 0 ≤ C₀ := le_max_right _ _
    refine ⟨2 * C₀ + L, by positivity, ?_⟩
    filter_upwards [hB, (tendsto_mul_exp_neg_rate_atTop_zero 1 0 (show 0 < σ - 3 * η by linarith)).eventually
      (gt_mem_nhds one_pos), eventually_ge_atTop T, eventually_ge_atTop (1 : ℝ)]
      with p ⟨q, hq, q', hq', h1, h2, h3, h4, h5, h6⟩ hpE hpT hp
    set d := log ((q' : ℝ) / q) with hd
    have hd₀ := (exp_pos _).trans_le h5
    have hd₁ : d ≤ 1 := h6.trans (exp_le_one_iff.2 (by nlinarith))
    have hSelectedPointEstimate : d + log q = log q' := by
      rw [hd, log_div ((exp_pos _).trans_le h3).ne' ((exp_pos _).trans_le h1).ne', sub_add_cancel]
    have hB0 : 0 ≤ B := by nlinarith [exp_le_exp.mp (h1.trans h2)]
    have hadm (s : ℝ) (hs1 : p ≤ s) (hs2 : s ≤ 3 * p) (r : ℕ) (hr : r ∈ 𝒬)
        (hr1 : rexp (3 * A * p) ≤ r) (hr2 : (r : ℝ) ≤ rexp (B * p)) :
        |S (s + log r) - S s| ≤ C₀ * rexp (-σ * p) :=
      (hT s (hpT.trans hs1) r hr ((exp_le_exp.mpr (by nlinarith)).trans hr1)
        (hr2.trans (exp_le_exp.mpr (by nlinarith)))).trans
          (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le hc)
    have step (s : ℝ) (hs1 : p ≤ s) (hs2 : s ≤ 2 * p) :
        |S (s + d) - S s| ≤ 2 * C₀ * rexp (-σ * p) := by
      have e := hadm (s + d) (by linarith) (by linarith) q hq h1 h2
      rw [add_assoc, hSelectedPointEstimate, abs_sub_comm] at e
      linarith [hadm s hs1 (by linarith) q' hq' h3 h4, abs_sub_le (S (s + d)) (S (s + log q')) (S s)]
    have hMeshPointDiscrepancyBound : ∀ j : ℕ, p + j * d ≤ 2 * p →
        |S (p + j * d) - S p| ≤ j * (2 * C₀ * rexp (-σ * p)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        push_cast at hj ⊢
        have hj' : p + j * d ≤ 2 * p := by nlinarith
        have hj0 : (0 : ℝ) ≤ j * d := by positivity
        have e := step (p + j * d) (by linarith) hj'
        grind
    intro s hs
    obtain ⟨hps, hsp⟩ : p ≤ s ∧ s ≤ 2 * p := hs
    set j := ⌊(s - p) / d⌋₊
    have hj : (j : ℝ) * d ≤ s - p := (le_div_iff₀ hd₀).1 (Nat.floor_le (by positivity))
    have hj' := (div_lt_iff₀ hd₀).1 (Nat.lt_floor_add_one ((s - p) / d))
    have hje : j * rexp (-(2 * η) * p) ≤ p := by nlinarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg j)]
    have hpow : rexp (-σ * p) = rexp (-(2 * η) * p) * rexp (-(σ - 3 * η) * p) * rexp (-η * p) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hje (exp_pos (-(σ - 3 * η) * p)).le)
      (exp_pos (-η * p)).le
    have he' : j * rexp (-σ * p) ≤ rexp (-η * p) := by
      rw [hpow]
      nlinarith [mul_le_mul_of_nonneg_right hpE.le (exp_pos (-η * p)).le]
    have H := mul_le_mul_of_nonneg_left he' (show 0 ≤ 2 * C₀ by positivity)
    have w := hMeshPointDiscrepancyBound j (by linarith)
    have hl := hS.dist_le_mul s (mem_Ici.mpr (by linarith)) (p + j * d) (mem_Ici.mpr (by linarith))
    rw [dist_eq, dist_eq, abs_of_nonneg (by linarith : 0 ≤ s - (p + j * d))] at hl
    linarith [abs_sub_le (S s) (S (p + j * d)) (S p),
      mul_le_mul_of_nonneg_left (by linarith : s - (p + j * d) ≤ rexp (-η * p)) L.coe_nonneg]
  let e (p : ℝ) := rexp (-η * p)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using tendsto_mul_exp_neg_rate_atTop_zero 0 1 hη
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hE.and ((eventually_ge_atTop (1 : ℝ)).and
    ((he.eventually (ge_mem_nhds one_half_pos)).and
      ((he.const_mul (2 * K)).eventually (by simpa using gt_mem_nhds hε)))))
  have H (n : ℕ) : ∀ p ≥ T, ∀ s ≥ p, s ≤ p + n → |S s - S p| ≤ 2 * K * e p := by
    induction n with
    | zero =>
      intro p hp s hs hn
      rw [show s = p by simpa using le_antisymm (by simpa using hn) hs]
      simp
      positivity
    | succ n ih =>
      intro p hp s hs hn
      obtain ⟨hb, hp1, he', -⟩ := hT p hp
      by_cases h : s ≤ 2 * p
      · have := hb s ⟨hs, h⟩
        nlinarith [show 0 ≤ e p from (exp_pos _).le]
      · have hr : e (2 * p) ≤ e p / 2 := by
          rw [show e (2 * p) = e p * e p by simp [e, ← exp_add]; ring]
          nlinarith [show 0 ≤ e p from (exp_pos _).le]
        push_cast at hn
        have := ih (2 * p) (by linarith) s (by linarith) (by linarith)
        nlinarith [abs_sub_le (S s) (S (2 * p)) (S p), hb (2 * p) ⟨by linarith, le_rfl⟩]
  exact ⟨T, fun s hs ↦ by
    rw [dist_eq]
    exact (H ⌈s - T⌉₊ T le_rfl s hs (by linarith [Nat.le_ceil (s - T)])).trans_lt
      (hT T le_rfl).2.2.2⟩

/-- Continuity on the nonnegative ray and an integrable bound on the norm past a threshold imply integrability on the positive ray. -/
theorem integrable_on_pos_of_tail_norm_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : IntegrableOn g (Ioi 0)) (hle : ∀ᶠ t in atTop, ‖f t‖ ≤ g t) :
    IntegrableOn f (Ioi 0) := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 hle
  have ht₀ : 0 ≤ (max t 0) := le_max_right _ _
  rw [← Ioc_union_Ioi_eq_Ioi ht₀]
  exact (((hf.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self).union
    (Integrable.mono' (hg.mono_set (Ioi_subset_Ioi ht₀)) ((hf.mono fun t ht ↦ (ht₀.trans_lt ht).le).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ht x ((le_max_left _ _).trans hx.le)))

/-- Exponential integrability of the centered discrepancy extends the pole-subtracted logarithmically weighted prime series holomorphically to Re w > 1 − δ. -/
theorem exists_weighted_prime_series_extension {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t ↦ |smoothedWeightedPrimeDiscrepancy a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  have hL := (lipschitz_integrated_weighted_discrep ha ha' α).lipschitzOnWith (s := Ici 0)
  set S := smoothedWeightedPrimeDiscrepancy a α
  have hSc : ContinuousOn S (Ioi 0) :=
    (exists_lipschitzOn_exp_mixture quartic_mixture_rates_pos hL).choose_spec.continuousOn.mono Ioi_subset_Ici_self
  set R := LaplaceContinuation.halfLineLaplace fun t ↦ (S t - ℓ : ℂ)
  have hI : ∀ σ > -δ, IntegrableOn (fun t ↦ (S t - ℓ : ℂ) * Complex.exp (-σ * t)) (Ioi 0) :=
    fun σ hσ ↦ (hint (-σ) (by linarith)).mono' (ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioi)
      (ae_of_all _ fun t ↦ by simp [Complex.norm_exp, ← Complex.ofReal_sub])
  set F := fun z ↦ ∫ t in Ioi 0, (integratedWeightedPrimeDiscrepancy a α t : ℂ) * Complex.exp (-z * t)
  set V := fun s ↦ (1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) / 24 +
    s * (F 1 * (2 - s) * (3 - s) / 2 - F 2 * (1 - s) * (3 - s) + F 3 * (1 - s) * (2 - s) / 2)
  have key : ∀ s : ℂ, 0 < s.re → s * F s = V s := by
    intro s hs
    obtain rfl | h1 := eq_or_ne s 1
    · ring
    obtain rfl | h2 := eq_or_ne s 2
    · ring
    obtain rfl | h3 := eq_or_ne s 3
    · ring
    have e := (laplace_add_const hs
      (LaplaceContinuation.integrableOn_cexp_of_real_laplace (hI _ (by linarith)) le_rfl) (ℓ : ℂ)).2
    simp only [sub_add_cancel] at e
    have := e.symm.trans (laplace_exp_mixture_eq_sum quartic_mixture_rates_pos hL hs
      fun k ↦ by fin_cases k <;> simpa)
    simp [V, F, Fin.sum_univ_three] at this ⊢
    have h0 : s ≠ 0 := by aesop
    field_simp at this
    linear_combination -this / 24
  refine ⟨fun w ↦ w ^ 2 * V (w - 1) + (w + 1) * α, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have := (LaplaceContinuation.hasDerivAt_half_line_laplace hI
      (show -δ < (w - 1).re by simp at hw ⊢
                               linarith)).differentiableAt
    simp [V]
    fun_prop
  · have hs : 0 < (w - 1).re := by simp_all
    have hs0 : w - 1 ≠ 0 := ne_of_apply_ne Complex.re hs.ne'
    have hw0 : w ≠ 0 := ne_of_apply_ne Complex.re (zero_lt_one.trans hw).ne'
    simp [← key _ hs, show F (w - 1) = _ from laplace_weighted_discrep_eq_dirichlet ha ha' hs]
    field_simp
    ring

/-- A weighted prime grid estimate extends each pole-subtracted logarithmically weighted class prime series holomorphically to Re w > 1 − δ. -/
theorem exists_class_prime_series_extension {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hSubgradBound : IsPrimeShareDistribution sh) {𝒬 : Set ℕ} (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : HasWeightedPrimeGridEstimate sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  classical
  let S c := smoothedWeightedPrimeDiscrepancy (sh c) (1 / Fintype.card Γ)
  set E := smoothedWeightedPrimeDiscrepancy (fun p ↦ if p.Prime then 1 - ∑ c, sh c p else 0) 0
  choose L hL using fun c ↦ exists_lipschitzOn_exp_mixture (a := ![12, -24, 12]) quartic_mixture_rates_pos
    (lipschitz_integrated_weighted_discrep (hSubgradBound.1 c) (hSubgradBound.distribution_entry_le_one c)
      (1 / Fintype.card Γ)).lipschitzOnWith
  obtain ⟨m, C₁, hC₁, hE⟩ := exists_limit_finite_weight_discrep (fun p ↦ (hSubgradBound.prime_share_complement_bounds p).1)
    (fun p ↦ (hSubgradBound.prime_share_complement_bounds p).2) (hSubgradBound.2.2.subset (by intro p hp; aesop))
  obtain ⟨A, hA1, hU⟩ := h.eventually_log_discrep_increment_le hSubgradBound
  obtain ⟨B, hB⟩ := hPowerWindowReciprocalMass.eventually_exists_prime_in_power_window (by linarith : (0 : ℝ) < A)
  obtain ⟨C, hC⟩ := hU B
  have hStep : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ ∃ u ≥ t + log 2,
      ∀ c, S c u - S c t ≤ C * rexp (-δ * t) := by
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)] with t ⟨q, hq, h1, h2⟩ ht ht1
    rw [← exp_mul, mul_comm] at h1 h2
    have := log_le_log (by norm_num) (show (2 : ℝ) ≤ q by nlinarith [add_one_le_exp (A * t)])
    exact ⟨ht1, t + log q, by linarith, ht q hq h1 h2⟩
  have hPoly (a : ℝ) (ha : a < 1) (t : ℝ) :
      t * rexp (-t) ≤ (1 / (1 - a)) * rexp (-a * t) := calc
    _ = t * rexp (-(1 - a) * t) * rexp (-a * t) := by
      rw [mul_assoc, ← exp_add, show -(1 - a) * t + -a * t = -t by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (LaplaceContinuation.mul_exp_neg_le_exp_half (by linarith)) (exp_pos _).le
  have hG (t : ℝ) (ht : 1 ≤ t) :=
    smoothed_prime_discrep_eq_share_sum hSubgradBound (show 0 ≤ t by linarith)
  obtain ⟨_, ℓ₀, hL0, hℓ₀⟩ := exists_integrable_weighted_discrep_tail hδ base_error_le_comparison_error
    (by
      let b := C₁ * (1 / (1 - δ))
      have hEd (t v : ℝ) (ht : 1 ≤ t) (hv : t ≤ v) : |E v - m| ≤ b * rexp (-δ * t) :=
        (hE v (ht.trans hv)).trans (by
          have hd : 0 < 1 - δ := by linarith
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hPoly δ (by linarith) v).trans
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity))) hC₁)
      refine ⟨Fintype.card Γ * C + 2 * b, hStep.mono fun t ⟨ht, u, hu, hs⟩ ↦ ⟨u, hu, ?_⟩⟩
      have htu : t ≤ u := by linarith [log_pos one_lt_two]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hs c
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      rw [hG t ht, hG u (ht.trans htu)]
      linarith [(abs_le.mp (hEd t u ht htu)).2, (abs_le.mp (hEd t t ht le_rfl)).1])
  obtain ⟨C₀, hC₀, h₀⟩ := exp_decay_of_lipschitz_weighted_L1 hL0 (by linarith) (hℓ₀ (δ / 2) (by linarith))
  have hAbs (t : ℝ) (ht : 1 ≤ t) :
      |∑ c, S c t - (ℓ₀ - m)| ≤ |smoothedPrimeDiscrepancy t - ℓ₀| + C₁ * (t * rexp (-t)) := by
    have he := hG t ht
    rw [show ∑ c, S c t - (ℓ₀ - m) = (smoothedPrimeDiscrepancy t - ℓ₀) - (E t - m) by linarith]
    exact (abs_sub _ _).trans (add_le_add_right (hE t ht) _)
  let e (t : ℝ) := rexp (-(δ / 4) * t)
  let C₂ := C₀ + C₁ * (1 / (1 - δ / 4))
  have hC₂ : 0 ≤ C₂ := by
    have : 0 < 1 - δ / 4 := by linarith
    positivity
  have h₂ (t : ℝ) (ht : 1 ≤ t) : |∑ c, S c t - (ℓ₀ - m)| ≤ C₂ * e t := by
    have h1 := h₀ t (by linarith)
    rw [show δ / 2 / 2 = δ / 4 by ring] at h1
    linarith [hAbs t ht, mul_le_mul_of_nonneg_left (hPoly (δ / 4) (by linarith) t) hC₁]
  choose ℓ hℓ using fun c ↦ tendsto_with_exp_error_of_log_shifts (hL c) hPowerWindowReciprocalMass
    (show 0 < A by linarith) (show 0 < δ / 4 by linarith) fun B ↦ by
    obtain ⟨C, hC⟩ := hU B
    refine ⟨Fintype.card Γ * |C| + 2 * C₂, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht ht1 q hq h1 h2
    let u := t + log q
    have htu : t ≤ u := le_add_of_nonneg_right (log_natCast_nonneg q)
    have he : e u ≤ e t := exp_le_exp.2 (mul_le_mul_of_nonpos_left htu (by linarith))
    have hb i : -(|C| * e t) ≤ S i t - S i u := by
      have h := (ht q hq h1 h2 i).trans (show C * rexp (-δ * t) ≤ |C| * e t from
        mul_le_mul (le_abs_self _) (exp_le_exp.2 (by nlinarith)) (exp_pos _).le (abs_nonneg _))
      linarith
    rw [abs_sub_comm]
    refine (abs_le_sum_of_lower (fun i ↦ S i t - S i u) _ (fun _ ↦ by dsimp [e]; positivity) hb c).trans ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs : |(∑ i, S i t) - ∑ i, S i u| ≤ 2 * C₂ * e t := by
      rw [← sub_sub_sub_cancel_right _ _ (ℓ₀ - m)]
      exact (abs_sub _ _).trans (by linarith [h₂ t ht1, h₂ u (ht1.trans htu), mul_le_mul_of_nonneg_left he hC₂])
    linarith
  choose D hD₀ hD using fun c ↦ limit_sub_le_of_forward_increments hδ (log_pos one_lt_two) (hℓ c)
    (hStep.mono fun _ ⟨_, u, hu, hs⟩ ↦ ⟨u, hu, hs c⟩)
  have hsumℓ : ∑ c, ℓ c = ℓ₀ - m := tendsto_nhds_unique (tendsto_finsetSum _ fun c _ ↦ hℓ c) (by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_
      (tendsto_mul_exp_neg_rate_atTop_zero 0 C₂ (by linarith : 0 < δ / 4))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [dist_eq, zero_mul, zero_add]
    exact h₂ t ht)
  obtain ⟨u, hu, hu'⟩ := exists_weighted_prime_series_extension (hSubgradBound.1 c)
    (hSubgradBound.distribution_entry_le_one c) hδ (ℓ := ℓ c)
    fun σ hσ ↦ integrable_on_pos_of_tail_norm_le
    ((((hL c).continuousOn.sub continuousOn_const).abs).mul (by fun_prop))
    (((hℓ₀ σ hσ).add ((integrable_pos_mul_exp_decay (by linarith : 0 < 1 - σ)).const_mul C₁)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul (∑ c, D c)))
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_all.2 hD] with t ht hdt
      have hb : |S c t - ℓ c| ≤ |smoothedPrimeDiscrepancy t - ℓ₀| +
          C₁ * (t * rexp (-t)) + (∑ i, D i) * rexp (-δ * t) := by
        refine (abs_le_sum_of_lower (fun i ↦ S i t - ℓ i) (fun i ↦ D i * rexp (-δ * t))
          (fun i ↦ mul_nonneg (hD₀ i) (exp_pos _).le) (fun i ↦ by
            have hi := hdt i
            change ℓ i - S i t ≤ _ at hi
            linarith) c).trans ?_
        rw [Finset.sum_sub_distrib, hsumℓ, ← Finset.sum_mul]
        exact add_le_add_left (hAbs t ht) _
      rw [norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq ?_
      simp [add_mul, mul_assoc, ← exp_add]
      ring_nf)
  exact ⟨u, hu, fun w hw ↦ by simp_all⟩

end ShuktaAnalysis
namespace ShuktaAnalysis

open Complex LSeries Filter Topology Set NumberField Metric

/-- Keeps the given complex coefficients at prime indices and sets all other coefficients to zero. -/
noncomputable def primeOnlyCoeffs (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem tsum_primes_eq_lseries_prime_only (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (primeOnlyCoeffs g) w := by
  have h0 : primeOnlyCoeffs g 0 = 0 := rfl
  rw [LSeries, ← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
    (Function.support_subset_iff'.2 fun n hn ↦ by simp_all [term_def₀ h0, primeOnlyCoeffs])]
  exact tsum_congr fun p ↦ by simp [term_def₀ h0, primeOnlyCoeffs, p.2]

theorem log_weight_prime_only_real_coeffs (s : ℕ → ℝ) :
    logMul (primeOnlyCoeffs fun n ↦ (s n : ℂ)) = primeOnlyCoeffs fun n ↦ (s n * Real.log n : ℂ) := by
  ext n
  simp [logMul, primeOnlyCoeffs, mul_comm]

theorem abscissa_le_one_of_prime_coeff_bound {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (primeOnlyCoeffs g) ≤ 1 :=
  abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ ↦ by
    unfold primeOnlyCoeffs
    aesop⟩

theorem entire_lseries_of_finite_prime_support {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (logMul (primeOnlyCoeffs g))) ∧
      ∀ w, LSeriesSummable (logMul (primeOnlyCoeffs g)) w := by
  have hs w : LSeriesSummable (logMul (primeOnlyCoeffs g)) w := by
    refine (hasSum_sum_of_ne_finset_zero (s := S) fun n hn ↦ ?_).summable
    by_cases hp : n.Prime <;> simp [term, logMul, primeOnlyCoeffs, hp, hS n hn]
  exact ⟨fun w ↦ (LSeries_hasDerivAt ((hs ((w.re - 1 : ℝ) : ℂ)).abscissaOfAbsConv_le.trans_lt
    (by simpa only [Complex.ofReal_re, EReal.coe_lt_coe_iff] using sub_lt_self w.re one_pos))).differentiableAt, hs⟩

/-- Compatible holomorphic extensions to all the smaller right half-planes combine into one extension to Re w > 1/2. -/
theorem exists_extension_above_half_of_margins {F : ℂ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w := by
  choose! G hG hGF using h
  have hd : ∀ w : ℂ, 1 / 2 < w.re →
      (fun d : ℝ ↦ 0 < d ∧ d < 1 / 2 ∧ 1 - d < w.re) (max (1 / 4 : ℝ) (3 / 4 - w.re / 2)) :=
    fun w hw ↦ ⟨by positivity, max_lt (by norm_num) (by linarith),
      by linarith [le_max_right (1 / 4 : ℝ) (3 / 4 - w.re / 2)]⟩
  refine ⟨fun w ↦ G (max (1 / 4 : ℝ) (3 / 4 - w.re / 2)) w, fun w₀ hw₀ ↦ ?_, fun w hw ↦
    let ⟨a, b, _⟩ := hd w (by linarith); hGF _ a b w hw⟩
  obtain ⟨h0, h1, h2⟩ := hd w₀ hw₀
  exact (((hG _ h0 h1).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h2)).congr_of_eventuallyEq
      (eventually_of_mem (((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_re)).mem_nhds
        ⟨h2, hw₀⟩) fun w ⟨hw1, hw2⟩ ↦ let ⟨a, b, c⟩ := hd w hw2; (fun δ ε h1 h2 h3 h4 w hw hw' ↦
    (((hG δ h1 h2).mono (setOf_subset_setOf.2 fun w ↦ (le_max_left _ _).trans_lt)).analyticOnNhd
      (isOpen_lt continuous_const continuous_re)).eqOn_of_preconnected_of_eventuallyEq
      (((hG ε h3 h4).mono (setOf_subset_setOf.2 fun w ↦ (le_max_right _ _).trans_lt)).analyticOnNhd
      (isOpen_lt continuous_const continuous_re)) (convex_halfSpace_re_gt _).isPreconnected
      (max_lt (by norm_num
                  linarith) (by norm_num
                                linarith) : _ < (2 : ℂ).re)
      (eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
        fun w hw ↦ (hGF δ h1 h2 w hw).trans (hGF ε h3 h4 w hw).symm) (max_lt hw hw')) _ _ a b h0 h1 w c hw1)).differentiableWithinAt

/-- Every holomorphic function on a right half-plane has a holomorphic primitive there. -/
theorem exists_primitive_on_right_half_plane {f : ℂ → ℂ} {σ : ℝ}
    (hf : DifferentiableOn ℂ f {w : ℂ | σ < w.re}) :
    ∃ g : ℂ → ℂ, ∀ z : ℂ, σ < z.re → HasDerivAt g (f z) z := by
  refine ⟨fun w ↦ wedgeIntegral ((σ + 1 : ℝ) : ℂ) w f, fun z hz ↦ ?_⟩
  have ha0 : 0 < z.re - σ := by linarith
  have hb : 0 ≤ z.im ^ 2 / (z.re - σ) := by positivity
  have key : z.im ^ 2 = z.im ^ 2 / (z.re - σ) * (z.re - σ) := by field_simp
  set R : ℝ := z.re + z.im ^ 2 / (z.re - σ) + 1 with hR0
  have hfb : DifferentiableOn ℂ f (ball (R : ℂ) (R - σ)) := hf.mono fun w hw ↦ show σ < w.re by
    linarith [(abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hw))).1, sub_re w R, ofReal_re R]
  have hint : ∀ a b : ℝ, σ < a → σ < b →
      IntervalIntegrable (fun x : ℝ ↦ f (x + (0 : ℝ) * I)) MeasureTheory.volume a b :=
    fun a b ha hb ↦ (hf.continuousOn.comp (by fun_prop) fun x hx ↦ show σ < _ by
      simp
      rcases mem_uIcc.1 hx with h | h <;> linarith [h.1]).intervalIntegrable
  have hR : σ < R := by linarith
  refine ((hfb.isConservativeOn.hasDerivAt_wedgeIntegral hfb.continuousOn (by
    rw [mem_ball, dist_eq_re_im, Real.sqrt_lt' (by linarith), hR0]
    simp only [ofReal_re, ofReal_im]
    nlinarith)).const_add
    (∫ x : ℝ in (σ + 1)..R, f (x + (0 : ℝ) * I))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  simp only [wedgeIntegral, ofReal_re, ofReal_im]
  rw [← add_assoc, intervalIntegral.integral_add_adjacent_intervals (hint _ R (by linarith) hR) (hint R w.re hR hw)]

/-- A logarithmic decomposition with the prescribed holomorphic regular part yields zero-freeness of the pole-removed Dedekind zeta function on Re w > 1/2. -/
theorem zero_free_of_zeta_log_decomposition (K : Type*) [Field K] [NumberField K] {P h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + 1 / (w - 1))) w)
    (hζ : ∀ w : ℂ, 1 < w.re → dedekindZeta K w = exp (P w + h w)) :
    HasZeroFreeHalfPlane K (1 / 2) := by
  obtain ⟨U, hU⟩ := exists_primitive_on_right_half_plane ((hh.deriv (isOpen_lt continuous_const continuous_re)).sub hG)
  have hΨ : ∀ w : ℂ, 1 < w.re → HasDerivAt (fun w ↦ U w - (log (w - 1) + P w + h w)) 0 w := fun w hw ↦ by
    convert (hU w (by linarith)).sub (((((hasDerivAt_id' w).sub_const 1).clog
      (mem_slitPlane_iff.2 (.inl (by simp_all)))).add (hP w hw)).add
      (hh.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds (by grind))).hasDerivAt) using 1
    rw [Pi.sub_apply]
    ring
  obtain ⟨a, ha⟩ := (isOpen_lt continuous_const continuous_re).exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt 1).isPreconnected (fun w hw ↦ (hΨ w hw).differentiableAt.differentiableWithinAt)
    fun w hw ↦ (hΨ w hw).deriv
  refine ⟨fun w ↦ exp (U w - a), fun w hw ↦ ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt,
    fun w hw ↦ ?_, fun w _ ↦ exp_ne_zero _⟩
  rw [hζ w hw, ← exp_log (sub_ne_zero.2 (by aesop)), ← exp_add]
  grind


open scoped Classical in
/-- Weighted Frobenius prime grid estimates for all margins below one-half give the zero-free half-plane Re w > 1/2 for each intermediate field. -/
theorem intermediate_zeta_zero_free_of_grid (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HasWeightedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ) :
    HasZeroFreeHalfPlane K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set W := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have hW : W.card = m := by
    rw [← Nat.card_eq_finsetCard]
    aesop
  have hcard := Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank ℚ L)
  have hsh := arith_frob_share_distribution L
  have h0 := hsh.1
  have h1 := hsh.2.1
  set D : ℕ := (discr L).natAbs
  set S := Finset.range (D + 1)
  have hD : ∀ p, p ∣ D → p ∈ S := fun p hd ↦
    Finset.mem_range_succ_iff.2 (Nat.le_of_dvd (by simp [D, discr_ne_zero]) hd)
  set r : ℕ → ℝ := fun p ↦ (degreeOnePrimeCount K p : ℝ) with hr
  have hr' : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ W, arithmeticFrobeniusShare L c p :=
    fun p hp hpD ↦ degree_one_count_eq_sum_frob_shares L K hp (mt Int.natCast_dvd.1 hpD)
  set g : ℕ → ℂ := fun p ↦ ((r p - n / m * ∑ c ∈ W, arithmeticFrobeniusShare L c p : ℝ) : ℂ) with hg
  have hg0 : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp [g, hr' p hp (mt (hD p) hpS)]
  have hsplit : logMul (primeOnlyCoeffs fun p => (degreeOnePrimeCount K p : ℂ)) =
      (n / m : ℂ) • (∑ c ∈ W, logMul (primeOnlyCoeffs fun p => (arithmeticFrobeniusShare L c p : ℂ))) +
        logMul (primeOnlyCoeffs g) := by
    funext k
    simp [logMul, hg, primeOnlyCoeffs, Pi.smul_apply]
    split_ifs
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    simp
  obtain ⟨hgd, hgs⟩ := entire_lseries_of_finite_prime_support hg0
  obtain ⟨G, hG, hGF⟩ := exists_extension_above_half_of_margins (F := fun w =>
      LSeries (logMul (primeOnlyCoeffs fun p => (degreeOnePrimeCount K p : ℂ))) w - 1 / (w - 1)) fun δ hδ hδ' => by
    choose u hud hu using fun c => exists_class_prime_series_extension hsh
      (split_primes_have_power_window_mass L) hδ hδ'.le (h δ hδ hδ') c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ W, u c w + LSeries (logMul (primeOnlyCoeffs g)) w,
      ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hgd.differentiableOn, fun w hw => ?_⟩
    have hsa c := LSeriesSummable_of_abscissaOfAbsConv_lt_re ((abscissaOfAbsConv_logMul.trans_le
      (abscissa_le_one_of_prime_coeff_bound (fun p _ ↦ by
        simpa [abs_of_nonneg (h0 c p)] using hsh.distribution_entry_le_one c p :
          ∀ p, p.Prime → ‖(arithmeticFrobeniusShare L c p : ℂ)‖ ≤ 1))).trans_lt (by exact_mod_cast hw))
    rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) (hgs w),
      LSeries_smul, LSeries_sum fun c _ => hsa c]
    simp [log_weight_prime_only_real_coeffs, ← tsum_primes_eq_lseries_prime_only, fun c => hu c w hw, hcard, hW]
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    grind
  obtain ⟨H, hH, hζ⟩ := exists_dedekind_zeta_prime_log K
  refine zero_free_of_zeta_log_decomposition K (P := LSeries (primeOnlyCoeffs fun p => (degreeOnePrimeCount K p : ℂ)))
    hH hG (fun w hw => ?_) fun w hw => by rw [hζ w hw, tsum_primes_eq_lseries_prime_only (fun k => (degreeOnePrimeCount K k : ℂ))]
  convert LSeries_hasDerivAt ((abscissa_le_one_of_prime_coeff_bound (C := n + ∑ q ∈ S, r q)
    fun p hp => ?_).trans_lt (by exact_mod_cast hw)) using 1
  · simp_all
  rw [Complex.norm_natCast]
  change r p ≤ _
  have hS0 : 0 ≤ ∑ q ∈ S, r q := by positivity
  by_cases hpD : p ∣ D
  · linarith [Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) (hD p hpD)]
  · rw [hr' p hp hpD]
    have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) (Nat.one_le_cast.2 Nat.card_pos)
    nlinarith [mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun c _ _ => h0 c p).trans (h1 p)) (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))]

/-- Weighted Frobenius prime grid estimates for all Galois number fields yield the zero-free half-plane Re w > 1/2 for every number field. -/
theorem all_zeta_zero_free_of_frobenius_grid
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      HasWeightedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ) :
    AllDedekindZetaZeroFreeAboveHalf := by
  intro K _ _
  let g : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField L := {}
  let f := (normalClosure.algHomEquiv ℚ K (AlgebraicClosure ℚ)).symm g
  let K' := f.fieldRange
  have e : K ≃+* K' := (AlgEquiv.ofInjectiveField f).toRingEquiv
  have hK' := intermediate_zeta_zero_free_of_grid L K' (h L)
  unfold HasZeroFreeHalfPlane at hK' ⊢
  have he : dedekindZeta K = dedekindZeta K' := by
    let f := RingOfIntegers.mapRingEquiv e
    funext s
    unfold dedekindZeta
    congr 1
    funext n
    congr 1
    exact Nat.card_congr (f.idealComapOrderIso.symm.toEquiv.subtypeEquiv fun I ↦
      (congrArg (· = n) (Nat.card_congr (Ideal.quotientEquiv I _ f rfl).toEquiv)).to_iff)
  rwa [he]

end ShuktaAnalysis
end
end
end
