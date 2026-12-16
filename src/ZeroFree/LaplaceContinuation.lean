module

public import PrimeEstimate.QuarticSmoothing
public import PrimeEstimate.DepthIntegrals
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib
public import PrimeEstimate.TiledWindowSums

/-! Expresses smoothed prime discrepancies through Laplace transforms of weighted prime Dirichlet series and transfers truncated grid estimates to full estimates. -/

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology Set

theorem quartic_kernel_eq_cubic {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    quarticSmoothingKernel y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  unfold quarticSmoothingKernel
  grind

theorem quartic_kernel_eq_inv {y : ℝ} (h : 1 ≤ y) : quarticSmoothingKernel y = y⁻¹ := by
  unfold quarticSmoothingKernel
  simp_all

theorem hasDerivAt_integrated_quartic_poly (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 4 * u - 3 * u ^ 2 + 4 / 3 * u ^ 3 - u ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
  convert (((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
    ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)) using 1
  · rfl
  linarith

theorem integrated_quartic_eq_polynomial {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    integratedQuarticKernel y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  unfold integratedQuarticKernel
  have hc : ∫ u in (0 : ℝ)..y, quarticSmoothingKernel u =
      ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    grind [quarticSmoothingKernel]
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_integrated_quartic_poly u) (by apply Continuous.intervalIntegrable
                                                         fun_prop)]
  ring

theorem intervalIntegrable_quartic_zero_one :
    IntervalIntegrable quarticSmoothingKernel volume 0 1 := by
  have hp : IntervalIntegrable (fun u : ℝ ↦ 4 - 6 * u + 4 * u ^ 2 - u ^ 3) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegrable_iff] at hp ⊢
  refine hp.congr_fun (fun u hu ↦ ?_) measurableSet_uIoc
  grind [quarticSmoothingKernel]

theorem integrated_quartic_eq_log_add {y : ℝ} (h : 1 ≤ y) :
    integratedQuarticKernel y = 25 / 12 + log y := by
  have heq : EqOn quarticSmoothingKernel (fun u : ℝ ↦ u⁻¹) (uIcc 1 y) := by
    intro u hu
    simp_all [quarticSmoothingKernel]
  have hcont : ContinuousOn quarticSmoothingKernel (uIcc 1 y) := by
    refine (continuousOn_inv₀.mono fun u hu ↦ ?_).congr heq
    rw [uIcc_of_le h] at hu
    grind
  have h1 := integrated_quartic_eq_polynomial zero_le_one le_rfl
  unfold integratedQuarticKernel at h1 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals intervalIntegrable_quartic_zero_one
    hcont.intervalIntegrable, h1, intervalIntegral.integral_congr heq,
    integral_inv_of_pos zero_lt_one (by linarith)]
  norm_num

theorem exp_neg_nat_mul_eq_pow (k : ℕ) (u : ℝ) : rexp (-(k * u)) = rexp (-u) ^ k := by
  rw [← exp_nat_mul]
  ring_nf

/-- The quartic cutoff at shift zero times the exponential density expands into four decaying exponentials on the nonnegative axis. -/
theorem log_quartic_density_exp_expansion {u : ℝ} (hu : 0 ≤ u) :
    logQuarticCutoff 0 u * rexp (-u) = 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    simp_all
  have hFirstDerivedBound : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast exp_neg_nat_mul_eq_pow 3 u
  have hSecondDerivedBound : rexp (-(4 * u)) = rexp (-u) ^ 4 := by exact_mod_cast exp_neg_nat_mul_eq_pow 4 u
  simp only [logQuarticCutoff, zero_sub, max_eq_left h1, (by exact_mod_cast exp_neg_nat_mul_eq_pow 1 u), (by exact_mod_cast exp_neg_nat_mul_eq_pow 2 u), hFirstDerivedBound, hSecondDerivedBound]
  ring

theorem integrableOn_real_ramp_exp {b σ : ℝ} (hb : 0 ≤ b) (hσ : 0 < σ) :
    IntegrableOn (fun t ↦ max (t - b) 0 * rexp (-(σ * t))) (Ioi 0) := by
  refine (integrable_pos_mul_exp_decay hσ).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith) (le_of_lt ht)) (exp_pos _).le

theorem integral_exp_neg_Ioi_of_rate_pos {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in Ioi (0 : ℝ), rexp (-(σ * u)) = 1 / σ := by
  have h := integral_exp_mul_Ioi (neg_neg_of_pos hσ) 0
  simp_all

theorem integrableOn_exp_neg_mul_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ ↦ rexp (-(σ * u))) (Ioi 0) := by
  simpa using exp_neg_integrableOn_Ioi 0 hσ

/-- Integrating a shifted nonnegative ramp against the quartic density gives a four term exponential formula. -/
theorem integral_ramp_log_quartic_density {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (logQuarticCutoff 0 u * rexp (-u)) =
      4 * rexp (-(1 * b)) / 1 ^ 2 - 12 * rexp (-(2 * b)) / 2 ^ 2 +
        12 * rexp (-(3 * b)) / 3 ^ 2 - 4 * rexp (-(4 * b)) / 4 ^ 2 := by
  have hI : ∀ σ : ℝ, 0 < σ →
      Integrable (fun t ↦ max (t - b) 0 * rexp (-(σ * t))) (volume.restrict (Ioi 0)) :=
    fun σ hσ ↦ integrableOn_real_ramp_exp hb hσ
  have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (logQuarticCutoff 0 u * rexp (-u)) =
      ∫ u in Ioi (0 : ℝ), (4 * (max (u - b) 0 * rexp (-(1 * u))) -
        12 * (max (u - b) 0 * rexp (-(2 * u))) + 12 * (max (u - b) 0 * rexp (-(3 * u))) -
        4 * (max (u - b) 0 * rexp (-(4 * u)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [log_quartic_density_exp_expansion (le_of_lt hu)]
    ring
  rw [hc, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, integral_real_ramp_exp hb (by norm_num : (0 : ℝ) < 1),
      integral_real_ramp_exp hb (by norm_num : (0 : ℝ) < 2),
      integral_real_ramp_exp hb (by norm_num : (0 : ℝ) < 3),
      integral_real_ramp_exp hb (by norm_num : (0 : ℝ) < 4)]
    ring
  all_goals first
    | exact (hI _ (by norm_num)).const_mul _
    | exact ((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)
    | exact (((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)).add
        ((hI _ (by norm_num)).const_mul _)

/-- The quartic cutoff times exponential decay is integrable on the positive axis and has integral one. -/
theorem log_quartic_density_integral_one :
    IntegrableOn (fun u ↦ logQuarticCutoff 0 u * rexp (-u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), logQuarticCutoff 0 u * rexp (-u) = 1 := by
  have hE : ∀ σ : ℝ, 0 < σ → Integrable (fun u : ℝ ↦ rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ ↦ integrableOn_exp_neg_mul_Ioi hσ
  have heq : EqOn (fun u : ℝ ↦ 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u))) (fun u ↦ logQuarticCutoff 0 u * rexp (-u)) (Ioi 0) :=
    fun u hu ↦ (log_quartic_density_exp_expansion (le_of_lt hu)).symm
  refine ⟨IntegrableOn.congr_fun (((((hE 1 (by norm_num)).const_mul 4).sub ((hE 2 (by norm_num)).const_mul 12)).add
      ((hE 3 (by norm_num)).const_mul 12)).sub ((hE 4 (by norm_num)).const_mul 4)) heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, integral_exp_neg_Ioi_of_rate_pos (by norm_num : (0 : ℝ) < 1),
      integral_exp_neg_Ioi_of_rate_pos (by norm_num : (0 : ℝ) < 2),
      integral_exp_neg_Ioi_of_rate_pos (by norm_num : (0 : ℝ) < 3),
      integral_exp_neg_Ioi_of_rate_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)
    | exact (((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)).add
        ((hE _ (by norm_num)).const_mul _)

/-- Multiplies the shifted log quartic cutoff by exponential decay in the integration variable. -/
noncomputable def shiftedQuarticDensity (T v : ℝ) : ℝ :=
  logQuarticCutoff T v * rexp (-v)

theorem shifted_quartic_density_bounds (T v : ℝ) : 0 ≤ shiftedQuarticDensity T v ∧ shiftedQuarticDensity T v ≤ 4 * rexp (-v) := by
  obtain ⟨h0, h4⟩ := log_quartic_cutoff_bounds T v
  have he := exp_pos (-v)
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h4 he.le⟩

theorem integrableOn_ramp_shifted_density (a T : ℝ) {L} (hL : 0 ≤ L) :
    IntegrableOn (fun v ↦ max (v - a) 0 * shiftedQuarticDensity T v) (Ioi L) := by
  have hc := continuous_log_quartic_cutoff T
  have hcont : Continuous fun v ↦ max (v - a) 0 * shiftedQuarticDensity T v := by
    unfold shiftedQuarticDensity
    fun_prop
  refine IntegrableOn.mono_set ?_ (Ioi_subset_Ioi hL)
  refine (((integrable_pos_mul_exp_decay one_pos).const_mul 4).add
    ((integrableOn_exp_neg_mul_Ioi one_pos).const_mul (4 * |a|))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := shifted_quartic_density_bounds T u
  have hu' : (0 : ℝ) < u := hu
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) h0)]
  simp 
  calc max (u - a) 0 * shiftedQuarticDensity T u ≤ (u + |a|) * (4 * rexp (-u)) :=
        mul_le_mul (max_le (by grind)
    (by positivity)) h4 h0 (by positivity)
    _ = 4 * (u * rexp (-u)) + 4 * |a| * rexp (-u) := by ring

theorem integrableOn_ramp_quartic_density (b : ℝ) :
    IntegrableOn (fun u ↦ max (u - b) 0 * (logQuarticCutoff 0 u * rexp (-u))) (Ioi 0) :=
  integrableOn_ramp_shifted_density b 0 le_rfl

/-- The integrated quartic kernel at an inverse exponential equals the integral of the corresponding ramp against the quartic density. -/
theorem integrated_quartic_exp_eq_ramp_integral (b : ℝ) :
    integratedQuarticKernel (rexp (-b)) =
      ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (logQuarticCutoff 0 u * rexp (-u)) := by
  have e1 : rexp (-(1 * b)) = rexp (-b) ^ 1 := by simp
  have e2 : rexp (-(2 * b)) = rexp (-b) ^ 2 := by exact_mod_cast exp_neg_nat_mul_eq_pow 2 b
  have hFirstDerivedBound : rexp (-(3 * b)) = rexp (-b) ^ 3 := by exact_mod_cast exp_neg_nat_mul_eq_pow 3 b
  have hSecondDerivedBound : rexp (-(4 * b)) = rexp (-b) ^ 4 := by exact_mod_cast exp_neg_nat_mul_eq_pow 4 b
  rcases le_or_gt 0 b with hb | hb
  · rw [integral_ramp_log_quartic_density hb, integrated_quartic_eq_polynomial
      (exp_pos _).le (exp_le_one_iff.2 (by linarith)), e1, e2, hFirstDerivedBound, hSecondDerivedBound]
    ring
  · obtain ⟨hwi, hw⟩ := log_quartic_density_integral_one
    have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (logQuarticCutoff 0 u * rexp (-u)) =
        ∫ u in Ioi (0 : ℝ), (max (u - 0) 0 * (logQuarticCutoff 0 u * rexp (-u)) +
          (-b) * (logQuarticCutoff 0 u * rexp (-u))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      grind
    rw [hc, integral_add (integrableOn_ramp_quartic_density 0) (hwi.const_mul _),
      integral_const_mul, hw, (integral_ramp_log_quartic_density (le_refl (0 : ℝ))), integrated_quartic_eq_log_add
      (one_le_exp (by linarith)), log_exp]
    norm_num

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

/-- When the finite prime cutoff dominates the exponential argument, the prime sum can be expressed using a logarithmic filter. -/
theorem sum_primes_floor_exp_eq_log_filter {u : ℝ} {N : ℕ} (hN : exp u < N + 1) (w : ℕ → ℝ) :
    ∑ p ∈ Finset.Ioc 0 ⌊exp u⌋₊ with p.Prime, w p =
      ∑ p ∈ primesUpTo N, if log p ≤ u then w p else 0 := by
  rw [primesUpTo, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  have key : ∀ p : ℕ, 0 < p → (p ≤ ⌊exp u⌋₊ ↔ log p ≤ u) := fun p hp ↦ by
    rw [Nat.le_floor_iff (exp_pos u).le, log_le_iff_le_exp (by simp_all)]
  ext p
  simp 
  constructor
  · rintro ⟨⟨h0, hle⟩, hp⟩
    exact ⟨⟨h0, Nat.lt_succ_iff.mp (by exact_mod_cast (lt_of_le_of_lt ((Nat.le_floor_iff (exp_pos u).le).1 hle) hN))⟩, hp, (key p h0).1 hle⟩
  simp_all

theorem weighted_log_smoothed_eq_finite_ramps (a : ℕ → ℝ) {u} {N : ℕ} (hN : exp u < N + 1) :
    weightedLogSmoothedPrimeSum a (exp u) = ∑ p ∈ primesUpTo N, a p * log p * max (u - log p) 0 := by
  rw [weightedLogSmoothedPrimeSum, sum_primes_floor_exp_eq_log_filter hN]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Finset.mem_filter.1 hp).2.pos
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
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
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [weighted_log_smoothed_eq_finite_ramps a (by linarith)]
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (ha p) (log_natCast_nonneg p)) (le_max_right _ _)

theorem log_smoothed_prime_sum_eq_finite_ramps {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    logSmoothedPrimeSum (exp u) = ∑ p ∈ primesUpTo N, log p * max (u - log p) 0 := by
  rw [← weighted_log_smoothed_one_eq]
  simpa using weighted_log_smoothed_eq_finite_ramps (fun _ ↦ 1) hN

theorem theta_exp_eq_finite_log_cutoff {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    Chebyshev.theta (exp u) = ∑ p ∈ primesUpTo N, if log p ≤ u then log p else 0 :=
  sum_primes_floor_exp_eq_log_filter hN fun p ↦ log p

theorem hasDerivAt_shifted_pos_part {a u : ℝ} (h : a ≠ u) :
    HasDerivAt (fun v ↦ max (v - a) 0) (if a < u then 1 else 0) u := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [h]
    exact ((hasDerivAt_id' u).sub_const a).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds h] with v statusFlagWeight
      grind)
  · simp [not_lt.mpr h.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [eventually_lt_nhds h] with v statusFlagWeight
      grind)

theorem continuous_log_smoothed_prime_sum_exp : Continuous fun u : ℝ ↦ logSmoothedPrimeSum (exp u) := by
  rw [← weighted_log_smoothed_one_eq]
  exact continuous_weighted_smoothed_sum_exp _

/-- The derivative of the log smoothed prime sum in log coordinates equals Chebyshev theta away from logarithmic breakpoints. -/
theorem hasDerivAt_log_smoothed_sum_exp {u : ℝ} (hu : u ∉ range fun n : ℕ ↦ log (n : ℝ)) :
    HasDerivAt (fun v ↦ logSmoothedPrimeSum (exp v)) (Chebyshev.theta (exp u)) u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have hEventuallyLocal : (fun v ↦ ∑ p ∈ primesUpTo N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v ↦ logSmoothedPrimeSum (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v statusFlagWeight
    exact (log_smoothed_prime_sum_eq_finite_ramps (by linarith)).symm
  have hθ : Chebyshev.theta (exp u) =
      ∑ p ∈ primesUpTo N, log p * (if log p < u then 1 else 0) := by
    rw [theta_exp_eq_finite_log_cutoff (by linarith)]
    grind
  rw [hθ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEventuallyLocal.symm
  exact HasDerivAt.fun_sum fun p _ ↦ (hasDerivAt_shifted_pos_part fun h ↦ hu ⟨p, h⟩).const_mul (log p)

theorem log_smoothed_sum_exp_eq_zero {u : ℝ} (hu : u ≤ 0) : logSmoothedPrimeSum (exp u) = 0 := by
  have h1 : exp u < ((1 : ℕ) : ℝ) + 1 := by
    have := exp_le_one_iff.mpr hu
    grind
  rw [log_smoothed_prime_sum_eq_finite_ramps h1]
  rfl

theorem log_smoothed_sum_exp_le_log_four_mul (u : ℝ) : logSmoothedPrimeSum (exp u) ≤ log 4 * exp u := by
  have h4 : 0 ≤ log (4 : ℝ) := by positivity
  rcases le_or_gt u 0 with hu | hu
  · rw [log_smoothed_sum_exp_eq_zero hu]
    positivity
  have hint : IntervalIntegrable (fun v ↦ Chebyshev.theta (exp v)) volume 0 u :=
    (Chebyshev.theta_mono.comp exp_monotone).intervalIntegrable
  have hle :=
    intervalIntegral.integral_mono_on hu.le hint
      ((by fun_prop : Continuous fun v ↦ log 4 * exp v).intervalIntegrable 0 u)
      fun v _ ↦ Chebyshev.theta_le_log4_mul_x (exp_pos v).le
  rw [(integral_eq_of_hasDerivAt_off_countable_of_le (fun v ↦ logSmoothedPrimeSum (exp v))
    (fun v ↦ Chebyshev.theta (exp v)) hu.le (countable_range _)
    continuous_log_smoothed_prime_sum_exp.continuousOn (fun x hx ↦ hasDerivAt_log_smoothed_sum_exp hx.2) hint), log_smoothed_sum_exp_eq_zero le_rfl, intervalIntegral.integral_const_mul, integral_exp,
    exp_zero, sub_zero] at hle
  linarith

open Real MeasureTheory Filter Topology Set

/-- Sums the logarithm weighted positive part ramps associated with the elements of a finite set. -/
noncomputable def finiteLogPrimeRampSum (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, log p * max (v - log p) 0

theorem integral_Ioi_translate_zero (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), f u = ∫ v in Ioi a, f (v - a) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-a)) f (Ioi 0)
  have hs : (fun x ↦ x + -a) ⁻¹' Ioi (0 : ℝ) = Ioi a := by
    simp
  grind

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

/-- The density difference at two ordered shifts is nonnegative and has a product exponential upper bound. -/
theorem shifted_quartic_density_sub_bounds {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ shiftedQuarticDensity t v - shiftedQuarticDensity t' v ∧
      shiftedQuarticDensity t v - shiftedQuarticDensity t' v ≤ 12 * rexp (t' - v) * rexp (-v) := by
  obtain ⟨h0, h1⟩ := log_quartic_cutoff_sub_bounds h v
  have he := exp_pos (-v)
  simp [shiftedQuarticDensity, ← sub_mul]
  simp_all

/-- A finite sum of prime kernel differences equals the integral of the finite ramp sum against the corresponding density difference. -/
theorem sum_quartic_sub_eq_ramp_sum_integral {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, log p *
        (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') =
      ∫ v in Ioi (log x),
        (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * finiteLogPrimeRampSum S v := by
  have hx0 : 0 < x := by linarith
  have hL := log_nonneg hx
  have hJointUniform := log_le_log hx0 hxx
  rw [Finset.sum_congr rfl (by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
    rw [normalized_quartic_eq_ramp_integral hx0 hp0 le_rfl,
      normalized_quartic_eq_ramp_integral (hx0.trans_le hxx) hp0 hJointUniform, ← integral_sub
        (integrableOn_ramp_shifted_density _ _ hL) (integrableOn_ramp_shifted_density _ _ hL),
      ← integral_const_mul]), ← integral_finsetSum]
  · simp [finiteLogPrimeRampSum, Finset.mul_sum]
    grind
  · intro p _
    exact ((integrableOn_ramp_shifted_density _ _ hL).sub
      (integrableOn_ramp_shifted_density _ _ hL)).const_mul _

theorem normalized_quartic_sub_nonneg {x x' p : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    (hp : 0 < p) :
    0 ≤ integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x' := by
  have hx0 : 0 < x := by linarith
  have hL := log_nonneg hx
  have hJointUniform := log_le_log hx0 hxx
  rw [normalized_quartic_eq_ramp_integral hx0 hp le_rfl,
    normalized_quartic_eq_ramp_integral (hx0.trans_le hxx) hp hJointUniform, ← integral_sub
      (integrableOn_ramp_shifted_density _ _ hL) (integrableOn_ramp_shifted_density _ _ hL)]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ ↦ ?_
  rw [← mul_sub]
  exact mul_nonneg (le_max_right _ _) (shifted_quartic_density_sub_bounds hJointUniform v).1

theorem finite_log_prime_ramp_sum_nonneg (S : Finset ℕ) (v : ℝ) : 0 ≤ finiteLogPrimeRampSum S v :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)

theorem finite_ramp_sum_le_log_smoothed_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℝ) :
    finiteLogPrimeRampSum S v ≤ logSmoothedPrimeSum (rexp v) := by
  rw [log_smoothed_prime_sum_eq_finite_ramps (by
    have h1 := Nat.le_ceil (rexp v)
    have h2 : (⌈rexp v⌉₊ : ℝ) ≤ (max (S.sup id) ⌈rexp v⌉₊ : ℕ) := by
      exact_mod_cast le_max_right _ _
    linarith)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
    (fun p _ _ ↦ mul_nonneg (log_natCast_nonneg p) (le_max_right _ _))
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(hS p hp).pos, (Finset.le_sup (f := id) hp).trans (le_max_left _ _)⟩, hS p hp⟩

theorem quartic_density_sub_mul_le_exp {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ} {v : ℝ}
    (hg0 : 0 ≤ g v) (hg : g v ≤ log 4 * rexp v) :
    (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v ≤
      12 * log 4 * x' * rexp (-v) := by
  have hComparisonInputOffsetZero : 0 < x' := by linarith
  obtain ⟨_, hIntersectionComparison⟩ := shifted_quartic_density_sub_bounds (log_le_log (by linarith) hxx) v
  have hEventuallyLocal : rexp (-v) * rexp v = 1 := by rw [← exp_add]
                                                       simp
  calc (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v
      ≤ (12 * rexp (log x' - v) * rexp (-v)) * (log 4 * rexp v) :=
        by nlinarith
    _ = 12 * log 4 * x' * rexp (-v) := by
      rw [exp_sub, exp_log hComparisonInputOffsetZero, div_eq_mul_inv, ← exp_neg]
      grind

theorem integrableOn_quartic_density_sub_mul {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ}
    (hLevelRepresentationFormula : Continuous g) (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ log 4 * rexp v) :
    IntegrableOn (fun v ↦ (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v)
      (Ioi (log x)) := by
  have h1 := continuous_log_quartic_cutoff (log x)
  have h2 := continuous_log_quartic_cutoff (log x')
  have hcont : Continuous fun v ↦
      (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v := by
    unfold shiftedQuarticDensity
    fun_prop
  have hE : IntegrableOn (fun v ↦ 12 * log 4 * x' * rexp (-v)) (Ioi (log x)) := by
    have h := (exp_neg_integrableOn_Ioi (log x) one_pos).const_mul (12 * log 4 * x')
    aesop
  refine hE.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  obtain ⟨hZeroIndexInstance, _⟩ := shifted_quartic_density_sub_bounds (log_le_log (by linarith) hxx) v
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hZeroIndexInstance (hg0 v))]
  exact quartic_density_sub_mul_le_exp hx hxx (hg0 v) (hg v)

/-- A nonnegative exponentially bounded function vanishing below the logarithmic cutoff contributes at most a constant times the upper scale divided by the cutoff. -/
theorem quartic_density_tail_integral_le {x x' Z : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') (integerNodeProjectiveConv : 1 ≤ Z)
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ log 4 * rexp v)
    (hRenamedVariableEq : ∀ v, v ≤ log Z → g v = 0) :
    ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v ≤
      12 * log 4 * x' / Z := by
  have hJointUniform := log_le_log (by linarith) hxx
  have hc : 0 ≤ 12 * log 4 * x' := by
    bound
  obtain ⟨B, hFirstTermDef⟩ : ∃ B : ℝ → ℝ,
      B = indicator (Ioi (log Z)) fun v ↦ 12 * log 4 * x' * rexp (-v) := by simp
  have hBi : Integrable B := by
    rw [hFirstTermDef]
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    have h := (exp_neg_integrableOn_Ioi (log Z) one_pos).const_mul (12 * log 4 * x')
    aesop
  have hB : ∫ v, B v = 12 * log 4 * x' / Z := by
    rw [hFirstTermDef, integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi,
      exp_neg, exp_log (by linarith), div_eq_mul_inv]
  have hB0 : ∀ v, 0 ≤ B v := fun v ↦ by
    rw [hFirstTermDef]
    exact indicator_nonneg (fun v _ ↦ mul_nonneg hc (exp_pos _).le) v
  calc ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v
      ≤ ∫ v in Ioi (log x), B v :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v ↦ mul_nonneg (shifted_quartic_density_sub_bounds hJointUniform v).1 (hg0 v))
          hBi.integrableOn (Eventually.of_forall (by
    intro v
    by_cases statusFlagWeight : log Z < v
    · rw [hFirstTermDef, indicator_of_mem (mem_Ioi.2 statusFlagWeight)]
      exact quartic_density_sub_mul_le_exp hx hxx (hg0 v) (hg v)
    simp_all))
    _ ≤ ∫ v, B v := setIntegral_le_integral hBi (Eventually.of_forall hB0)
    _ = 12 * log 4 * x' / Z := hB

theorem log_quartic_sub_le_exp_sub {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    logQuarticCutoff t v - logQuarticCutoff t' v ≤ 12 * (rexp (t' - v) - rexp (t - v)) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := by aesop
  have hα : 0 < α := exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have hWitnessSecondCondition : 0 ≤ b := le_max_right _ _
  have hFirstConstraint : a ≤ 1 := by grind
  have hba : b ≤ a := by grind
  have hab : a - b ≤ β - α := by
    grind
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  simp [logQuarticCutoff]
  nlinarith

/-- The integral of the quartic density increment against an exponentially bounded nonnegative function is bounded by the relative increment of the scale. -/
theorem quartic_density_increment_integral_le {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v)
    (hg : ∀ v, g v ≤ log 4 * rexp v) :
    ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v ≤
      12 * log 4 * (x' - x) / x := by
  have hx0 : 0 < x := by linarith
  have hComparisonInputOffsetZero : 0 < x' := by linarith
  have hJointUniform := log_le_log hx0 hxx
  have hPointwiseRewrite : ∀ v, (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v ≤
      12 * log 4 * (x' - x) * rexp (-v) := by
    intro v
    have hc := log_quartic_sub_le_exp_sub hJointUniform v
    have hd : shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v =
        (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v) * rexp (-v) := by
      simp [shiftedQuarticDensity]
      ring
    have he1 : rexp (log x' - v) = x' * rexp (-v) := by
      rw [sub_eq_add_neg, exp_add, exp_log hComparisonInputOffsetZero]
    have hSecondLevelBound : rexp (log x - v) = x * rexp (-v) := by
      rw [sub_eq_add_neg, exp_add, exp_log hx0]
    have hEventuallyLocal : rexp (-v) * rexp v = 1 := by rw [← exp_add]
                                                         simp
    have h0 := (shifted_quartic_density_sub_bounds hJointUniform v).1
    rw [hd] at h0 ⊢
    calc (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v) * rexp (-v) * g v
        ≤ (12 * (x' * rexp (-v) - x * rexp (-v)) * rexp (-v)) * (log 4 * rexp v) :=
          by bound
      _ = 12 * log 4 * (x' - x) * rexp (-v) := by
          grind
  calc ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) * g v
      ≤ ∫ v in Ioi (log x), 12 * log 4 * (x' - x) * rexp (-v) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v ↦ mul_nonneg (shifted_quartic_density_sub_bounds hJointUniform v).1 (hg0 v))
          (by
    have h := (exp_neg_integrableOn_Ioi (log x) one_pos).const_mul (12 * log 4 * (x' - x))
    simp_all) (Eventually.of_forall hPointwiseRewrite)
    _ = 12 * log 4 * (x' - x) / x := by
        rw [integral_const_mul, integral_exp_neg_Ioi, exp_neg, exp_log hx0,
          div_eq_mul_inv]

open Real MeasureTheory Filter Topology NumberField

theorem share_sum_le_ramp_integral {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {w : ℕ → ℝ} (hw : ∀ p, w p ≤ 1)
    {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, w p * log p * (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') ≤
      ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) *
        finiteLogPrimeRampSum S v := by
  rw [← sum_quartic_sub_eq_ramp_sum_integral (fun p hp ↦ (hS p hp).pos) hx hxx]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (log_natCast_nonneg p)
    (normalized_quartic_sub_nonneg hx hxx (by exact_mod_cast (hS p hp).pos))) (hw p)

/-- A truncated prime grid estimate gives a weighted prime grid estimate by controlling the kernel tail and the relative endpoint error. -/
theorem weighted_prime_grid_of_truncated_grid {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (hSubgradBound : IsPrimeShareDistribution sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2) (h : HasTruncatedPrimeGridEstimate sh 𝒬 δ) :
    HasWeightedPrimeGridEstimate sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := hSubgradBound
  have hSmallUpper := fun c p ↦
    (Finset.single_le_sum (fun c' _ ↦ h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have hWindowLengthBound : 0 ≤ log 4 := by positivity
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B ↦ ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * log 4, ?_⟩
  filter_upwards [hC, (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds one_half_pos), eventually_ge_atTop (2 : ℝ)] with x hTruncatedGridWitness hInvScaleLeGridError hx2 q hq hShiftDataOrModulusBound hModulusFactorRel c S hS
  obtain ⟨Z, integerNodeProjectiveConv, x', hGridLowerLeIntermediate, hIntermediateScaleLeUpper, hUniformUpperOrConvexity⟩ := hTruncatedGridWitness q hq hShiftDataOrModulusBound hModulusFactorRel c
  set ε := x ^ (-δ) with hApproximationErrorDef
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := by positivity
  have hxq : x ≤ (q : ℝ) := by
    have := rpow_le_rpow_of_exponent_le hx1 hA
    rw [rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have hLowerEndpoint : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have hBaseScaleLeIntermediate : x ≤ x' := by
    nlinarith
  have hIntermediateScaleGeOne := hx1.trans hBaseScaleLeIntermediate
  have hComparisonInputOffsetZero : 0 < x' := by linarith
  have hQuantityNonneg : 0 < X := by linarith
  have hFirstLowerBound : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p ↦ p ≤ ⌊Z⌋₊)
  set S₂ := S.filter (fun p ↦ ¬ p ≤ ⌊Z⌋₊)
  have hS₁ : ∀ p ∈ S₁, p.Prime := by grind
  have hS₂ : ∀ p ∈ S₂, p.Prime := by grind
  have hAboveCutoffPrimeSumBound := (share_sum_le_ramp_integral hS₂ (hSmallUpper c) hx1 hX1).trans
    (quartic_density_tail_integral_le hx1 hX1 hFirstLowerBound (finite_log_prime_ramp_sum_nonneg S₂)
      (fun v ↦ (finite_ramp_sum_le_log_smoothed_sum hS₂ v).trans (log_smoothed_sum_exp_le_log_four_mul v)) fun v hv ↦ by
        unfold finiteLogPrimeRampSum
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hlt : log Z < log p := log_lt_log (by linarith) (Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2))
        grind)
  have hsplit : ∀ p ∈ S₁, sh c p * log p *
      (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (X / p) / X) =
      sh c p * log p *
        (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') +
      sh c p * log p *
        (integratedQuarticKernel (x' / p) / x' - integratedQuarticKernel (X / p) / X) :=
    by grind
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hBelowCutoffReplacementBound : ∑ p ∈ S₁, sh c p * log p *
      (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * log p *
        (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
    · grind
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (log_natCast_nonneg p))
        (normalized_quartic_sub_nonneg hx1 hBaseScaleLeIntermediate (by exact_mod_cast hp.pos))
  have hBelowCutoffPrimeSumBound := (share_sum_le_ramp_integral hS₁ (hSmallUpper c) hIntermediateScaleGeOne
    hIntermediateScaleLeUpper).trans (quartic_density_increment_integral_le hIntermediateScaleGeOne
      hIntermediateScaleLeUpper (finite_log_prime_ramp_sum_nonneg S₁)
        fun v ↦ (finite_ramp_sum_le_log_smoothed_sum hS₁ v).trans (log_smoothed_sum_exp_le_log_four_mul v))
  have hInvScaleLeGridError : x⁻¹ ≤ ε := by
    rw [← rpow_neg_one]
    bound
  have hTruncationTailErrorLe : 12 * log 4 * X / Z ≤ 12 * log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := by bound
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    simpa
  have hRelativeIncrementErrorLe : 12 * log 4 * (X - x') / x' ≤ 24 * log 4 * ε := by
    rw [div_le_iff₀ hComparisonInputOffsetZero]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  linarith

open NumberField

theorem abs_norm_map_ringOfIntegers_equiv {K K' : Type*} [Field K] [NumberField K] [Field K']
    [NumberField K'] (e : K ≃+* K') (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (RingOfIntegers.mapRingEquiv e)) = Ideal.absNorm I := (Nat.card_congr (Ideal.quotientEquiv I _ (RingOfIntegers.mapRingEquiv e) rfl).toEquiv).symm

/-- Transports ideals of rings of integers along a number field ring equivalence. -/
noncomputable def ringOfIntegersIdealEquiv {K K' : Type*} [Field K] [NumberField K] [Field K']
    [NumberField K'] (e : K ≃+* K') : Ideal (𝓞 K) ≃ Ideal (𝓞 K') where
  toFun I := I.map (RingOfIntegers.mapRingEquiv e)
  invFun J := J.map (RingOfIntegers.mapRingEquiv e).symm
  left_inv I := Ideal.map_of_equiv (I := I) (RingOfIntegers.mapRingEquiv e)
  right_inv J := Ideal.map_of_equiv (I := J) (RingOfIntegers.mapRingEquiv e).symm

theorem dedekind_zeta_eq_of_ringEquiv {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
    (e : K ≃+* K') : dedekindZeta K = dedekindZeta K' := by
  funext s
  unfold dedekindZeta
  congr 1
  funext n
  congr 1
  exact Nat.card_congr ((ringOfIntegersIdealEquiv e).subtypeEquiv fun I ↦ by
    rw [show ringOfIntegersIdealEquiv e I = I.map (RingOfIntegers.mapRingEquiv e) from rfl,
      abs_norm_map_ringOfIntegers_equiv])

/-- Every number field is isomorphic to an intermediate field of a finite Galois extension of the rationals. -/
theorem exists_isomorphic_galois_subfield (K : Type) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (K' : IntermediateField ℚ L), Nonempty (K ≃+* K') := by
  let g : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField L := { }
  let f : K →ₐ[ℚ] L := (normalClosure.algHomEquiv ℚ K (AlgebraicClosure ℚ)).symm g
  exact ⟨L, inferInstance, inferInstance, inferInstance, f.fieldRange,
    ⟨(AlgEquiv.ofInjectiveField f).toRingEquiv⟩⟩

open Real MeasureTheory Filter Topology

theorem weighted_log_smoothed_le_unweighted {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    weightedLogSmoothedPrimeSum a (exp u) ≤ logSmoothedPrimeSum (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [weighted_log_smoothed_eq_finite_ramps a (by linarith), log_smoothed_prime_sum_eq_finite_ramps (by linarith)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)) (ha' p)

theorem abs_normalized_weighted_discrep_le_two {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (u : ℝ) :
    |weightedLogSmoothedPrimeSum a (exp u) * exp (-u) - α| ≤ 2 := by
  have h4 : log (4 : ℝ) < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hB := mul_le_mul_of_nonneg_right ((weighted_log_smoothed_le_unweighted ha' u).trans
    (log_smoothed_sum_exp_le_log_four_mul u)) (exp_pos (-u)).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hB
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (weighted_log_smoothed_sum_nonneg ha u) (exp_pos (-u)).le]

theorem abs_weighted_discrep_le_two_add_abs {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |weightedLogSmoothedPrimeSum a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h := abs_normalized_weighted_discrep_le_two ha ha' le_rfl zero_le_one u
  grind

theorem continuous_normalized_weighted_discrep (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ ↦ weightedLogSmoothedPrimeSum a (exp u) * exp (-u) - α :=
  ((continuous_weighted_smoothed_sum_exp a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem hasDerivAt_integrated_weighted_discrep (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (integratedWeightedPrimeDiscrepancy a α)
      (weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α) t :=
  ((continuous_normalized_weighted_discrep a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_integrated_weighted_discrep (a : ℕ → ℝ) (α : ℝ) :
    Continuous (integratedWeightedPrimeDiscrepancy a α) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_integrated_weighted_discrep a α t).continuousAt

theorem abs_integrated_weighted_discrep_le {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    (α t : ℝ) : |integratedWeightedPrimeDiscrepancy a α t| ≤ (2 + |α|) * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 + |α|)
    (f := fun u : ℝ ↦ weightedLogSmoothedPrimeSum a (exp u) * exp (-u) - α)
    fun u _ ↦ abs_weighted_discrep_le_two_add_abs ha ha' α u
  aesop

theorem lipschitz_integrated_weighted_discrep {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    LipschitzWith 2 (integratedWeightedPrimeDiscrepancy a α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hc := continuous_normalized_weighted_discrep a α
  rw [dist_eq, dist_eq, integratedWeightedPrimeDiscrepancy, integratedWeightedPrimeDiscrepancy,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 2)
    (f := fun u : ℝ ↦ weightedLogSmoothedPrimeSum a (exp u) * exp (-u) - α)
    fun u _ ↦ abs_normalized_weighted_discrep_le_two ha ha' hα hα' u
  simp_all

/-- The Laplace transform of the weighted log smoothed prime sum equals the weighted logarithmic prime Dirichlet series divided by the squared parameter. -/
theorem laplace_weighted_smoothed_eq_prime_dir {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    {w : ℂ} (hw : 1 < w.re) :
    ∫ t in Ioi (0 : ℝ), (weightedLogSmoothedPrimeSum a (exp t) : ℂ) * Complex.exp (-w * t) =
      (w ^ 2)⁻¹ * ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-w) := by
  have hw0 : 0 < w.re := by linarith
  set F : ℕ → ℝ → ℂ := fun n t ↦ if n.Prime then
    ((a n * log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t) else 0 with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦ by
    by_cases hn : n.Prime <;> simp only [hF, hn, ↓reduceIte]
    · refine ((integrableOn_complex_ramp_exp (log_natCast_nonneg n) hw0).const_mul
        ((a n * log n : ℝ) : ℂ)).congr (Eventually.of_forall fun t ↦ ?_)
      push_cast
      ring
    · exact integrable_zero _ _ _
  have hnorm : ∀ n, ∫ t, ‖F n t‖ ∂(volume.restrict (Ioi 0)) =
      if n.Prime then a n * log n * rexp (-(w.re * log n)) / w.re ^ 2 else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have hPointwiseRewrite : ∀ t : ℝ, ‖((a n * log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t)‖ =
          a n * log n * (max (t - log n) 0 * rexp (-(w.re * t))) := by
        intro t
        rw [norm_mul, norm_cexp_neg_mul_eq_exp_re, Complex.norm_real,
          norm_of_nonneg (mul_nonneg (mul_nonneg (ha n) (log_natCast_nonneg n))
            (le_max_right _ _)), mul_assoc]
      simp_rw [hPointwiseRewrite]
      rw [integral_const_mul, integral_real_ramp_exp (log_natCast_nonneg n) hw0]
      ring
    · simp [hF, hn]
  have hex := integral_tsum_of_summable_integral_norm hint (by
    refine ((summable_log_mul_nat_rpow hw).div_const (w.re ^ 2)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [hnorm]
    · split_ifs with hn
      · rw [rpow_def_of_pos (by exact_mod_cast hn.pos)]
        exact div_le_div_of_nonneg_right (by
          rw [show log (n : ℝ) * -w.re = -(w.re * log n) by ring]
          have := mul_nonneg (log_natCast_nonneg n) (exp_pos (-(w.re * log n))).le
          nlinarith [ha' n, ha n]) (sq_nonneg _)
      positivity)
  have hPointwiseRewrite : ∀ t : ℝ, ∑' n, F n t =
      (weightedLogSmoothedPrimeSum a (exp t) : ℂ) * Complex.exp (-w * t) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (exp t)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n t = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hlt : t < log n := by
          rw [lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast (by
          simp at hn
          exact hn hp.pos)
          linarith
        rw [max_eq_right (by linarith), mul_zero, Complex.ofReal_zero, zero_mul]
      simp
    rw [tsum_eq_sum hz, weighted_log_smoothed_eq_finite_ramps a (N := N) (by linarith),
      Complex.ofReal_sum, Finset.sum_mul, primesUpTo, Finset.sum_filter]
  calc ∫ t in Ioi (0 : ℝ), (weightedLogSmoothedPrimeSum a (exp t) : ℂ) * Complex.exp (-w * t) = ∑' n, ∫ t in Ioi (0 : ℝ), F n t := by grind
    _ = ∑' n : ℕ, if n.Prime then (a n * log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹ else 0 :=
        tsum_congr (by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have hPlacedRealizationFormula : ∀ t : ℝ, ((a n * log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t) =
          ((a n * log n : ℝ) : ℂ) * (((max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t)) :=
        fun t ↦ by push_cast
                   ring
      simp_rw [hPlacedRealizationFormula]
      rw [integral_const_mul, integral_complex_ramp_exp (log_natCast_nonneg n) hw0]
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne_zero), ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm _ (-w)]
      push_cast
      ring
    simp_all)
    _ = ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-w) * (w ^ 2)⁻¹ :=
        (tsum_primes_eq_tsum_ite_complex fun n ↦ (a n * log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹).symm
    _ = (w ^ 2)⁻¹ * ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-w) := by
        rw [tsum_mul_right, mul_comm]

variable {a : ℕ → ℝ} {α : ℝ}

/-- The weighted discrepancy transform is the shifted weighted prime sum transform minus the reference density divided by the Laplace parameter. -/
theorem laplace_weighted_discrepancy_shift (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), ((weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
        Complex.exp (-s * t) =
      (∫ t in Ioi (0 : ℝ), (weightedLogSmoothedPrimeSum a (exp t) : ℂ) *
        Complex.exp (-(s + 1) * t)) - α / s := by
  have hE := integrableOn_exp_mul_complex_Ioi (a := -s) (by simp_all) 0
  have hD : IntegrableOn (fun t : ℝ ↦ ((weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    hE.bdd_mul (c := 2 + |α|) (Complex.continuous_ofReal.comp (continuous_normalized_weighted_discrep a α)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_weighted_discrep_le_two_add_abs ha ha' α t)
  have h : ∀ t : ℝ, (weightedLogSmoothedPrimeSum a (exp t) : ℂ) * Complex.exp (-(s + 1) * t) =
      ((weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) * Complex.exp (-s * t) +
        α * Complex.exp (-s * t) := fun t ↦ by
    push_cast
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  simp_rw [h]
  rw [integral_add hD (hE.const_mul _), integral_const_mul, integral_exp_mul_complex_Ioi (by simp_all) 0]
  simp 
  ring

/-- The Laplace transform of the integrated weighted discrepancy is the transform of its derivative divided by the Laplace parameter. -/
theorem laplace_integrated_weighted_discrep (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (integratedWeightedPrimeDiscrepancy a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * ∫ t in Ioi (0 : ℝ),
        ((weightedLogSmoothedPrimeSum a (exp t) * exp (-t) - α : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by aesop
  have hsn := norm_pos_iff.mpr hs0
  have statusFlagWeight : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -Complex.exp (-s * t) / s)
      (Complex.exp (-s * x)) x := by
    intro x _
    have h := (((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp.neg).div_const s
    have h' := h.comp_ofReal
    convert h' using 1
    · funext y
      simp only [Pi.neg_apply, id]
    · simp only [id]
      field_simp
  have hPreparationBound :=
    Complex.continuous_ofReal.comp (continuous_integrated_weighted_discrep a α)
  have hLaplaceExponentialContinuous : Continuous fun t : ℝ ↦ Complex.exp (-s * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have huv : IntegrableOn ((fun t : ℝ ↦ (integratedWeightedPrimeDiscrepancy a α t : ℂ)) *
      fun t : ℝ ↦ Complex.exp (-s * t)) (Ioi 0) := by
    refine Integrable.mono' ((integrable_pos_mul_exp_decay hs).const_mul (2 + |α|))
      (hPreparationBound.mul hLaplaceExponentialContinuous).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := ht
    rw [Pi.mul_apply, norm_mul, norm_cexp_neg_mul_eq_exp_re, Complex.norm_real, norm_eq_abs]
    have h1 := abs_integrated_weighted_discrep_le ha ha' α t
    rw [abs_of_pos ht'] at h1
    calc |integratedWeightedPrimeDiscrepancy a α t| * rexp (-(s.re * t)) ≤ (2 + |α|) * t * rexp (-(s.re * t)) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = (2 + |α|) * (t * rexp (-(s.re * t))) := by ring
  have h0 : Tendsto ((fun t : ℝ ↦ (integratedWeightedPrimeDiscrepancy a α t : ℂ)) *
      fun t : ℝ ↦ -Complex.exp (-s * t) / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun t : ℝ ↦ (integratedWeightedPrimeDiscrepancy a α t : ℂ)) *
        fun t : ℝ ↦ -Complex.exp (-s * t) / s) := hPreparationBound.mul (hLaplaceExponentialContinuous.neg.div_const s)
    have h := hc.tendsto 0
    simp only [Pi.mul_apply, integratedWeightedPrimeDiscrepancy, intervalIntegral.integral_same,
      Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t : ℝ ↦ (integratedWeightedPrimeDiscrepancy a α t : ℂ)) *
      fun t : ℝ ↦ -Complex.exp (-s * t) / s) atTop (𝓝 0) := by
    have ha0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs).div_const ‖s‖).const_mul (2 + |α|)
    rw [zero_div, mul_zero] at ha0
    refine squeeze_zero_norm' ?_ ha0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_cexp_neg_mul_eq_exp_re, Complex.norm_real,
      norm_eq_abs, rpow_one, neg_mul]
    have h1 := abs_integrated_weighted_discrep_le ha ha' α t
    rw [abs_of_nonneg ht] at h1
    calc |integratedWeightedPrimeDiscrepancy a α t| * (rexp (-(s.re * t)) / ‖s‖)
        ≤ (2 + |α|) * t * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = (2 + |α|) * (t * rexp (-(s.re * t)) / ‖s‖) := by ring
  rw [integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ ↦ (hasDerivAt_integrated_weighted_discrep a α x).ofReal_comp) statusFlagWeight huv (((integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).neg.div_const s).bdd_mul (c := 2 + |α|)
      (Complex.continuous_ofReal.comp (continuous_normalized_weighted_discrep a α)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_weighted_discrep_le_two_add_abs ha ha' α t)) h0 hinf]
  simp [mul_neg, integral_neg, mul_div_assoc', integral_div]
  ring

open Real MeasureTheory Filter Topology LaplaceTails

/-- A finite sum of decaying exponentials times a shifted Lipschitz function is integrable on the positive axis. -/
theorem integrableOn_exp_mixture_mul_shift {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Ioi 0) := by
  have h : IntegrableOn (fun u ↦ ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Ioi 0) :=
    integrable_finsetSum _ fun k _ ↦ (integrableOn_exp_mul_translate hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [Finset.sum_mul, mul_assoc]

theorem exp_mixture_tail_integral_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    expMixtureTailIntegral a r (fun v ↦ ∑ i ∈ s, D i v) t = ∑ i ∈ s, expMixtureTailIntegral a r (D i) t := by
  unfold expMixtureTailIntegral
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ ↦ integrableOn_exp_mixture_mul_shift hr (hD i) ht

theorem weighted_log_smoothed_finset_sum {ι : Type*} s (a : ι → ℕ → ℝ) (X : ℝ) :
    weightedLogSmoothedPrimeSum (fun p ↦ ∑ i ∈ s, a i p) X = ∑ i ∈ s, weightedLogSmoothedPrimeSum (a i) X := by
  unfold weightedLogSmoothedPrimeSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem integrated_weighted_discrep_finset_sum {ι : Type*} s (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    integratedWeightedPrimeDiscrepancy (fun p ↦ ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, integratedWeightedPrimeDiscrepancy (a i) (α i) t := by
  unfold integratedWeightedPrimeDiscrepancy
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_normalized_weighted_discrep (a i) (α i)).intervalIntegrable 0 t]
  simp [weighted_log_smoothed_finset_sum, Finset.sum_mul, Finset.sum_sub_distrib]

open Real MeasureTheory Filter Topology Set LaplaceTails

theorem exp_mixture_eq_log_quartic_deriv {u : ℝ} (hu : 0 ≤ u) :
    ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u) =
      logQuarticCutoffDeriv 0 u := by
  have hy : 0 ≤ 1 - rexp (-u) := by
    simp_all
  have h2 : rexp (-2 * u) = rexp (-u) ^ 2 := by
    rw [sq, ← exp_add]
    ring
  have h3 : rexp (-3 * u) = rexp (-u) ^ 3 := by
    rw [pow_succ, sq, ← exp_add, ← exp_add]
    ring
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
  Matrix.head_cons, Matrix.tail_cons]
  grind [logQuarticCutoffDeriv]

theorem abs_four_sub_log_quartic_cutoff_le (T v : ℝ) : |4 - logQuarticCutoff T v| ≤ 12 * rexp (T - v) := by
  rcases le_or_gt v T with h | h
  · rw [log_quartic_cutoff_eq_zero_of_le h, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := one_le_exp (by linarith : 0 ≤ T - v)
    linarith
  · have hy0 : 0 < rexp (T - v) := exp_pos _
    have hy1 : rexp (T - v) < 1 := by simp_all
    have hc : logQuarticCutoff T v = 4 * (1 - rexp (T - v)) ^ 3 := by
      grind [logQuarticCutoff]
    rw [hc, abs_le]
    constructor <;> nlinarith [mul_pos hy0 hy0, mul_pos (mul_pos hy0 hy0) hy0]

theorem integrableOn_mul_quartic_complement {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ v, |g v| ≤ M) (T a : ℝ) :
    IntegrableOn (fun v ↦ g v * (4 - logQuarticCutoff T v)) (Ioi a) := by
  refine Integrable.mono' (((exp_neg_integrableOn_Ioi a one_pos).const_mul (M * 12 * rexp T)))
    ((hg.mul (continuous_const.sub (continuous_log_quartic_cutoff T))).aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_mul, norm_eq_abs, norm_eq_abs]
  calc |g v| * |4 - logQuarticCutoff T v| ≤ M * (12 * rexp (T - v)) :=
        mul_le_mul (hM v) (abs_four_sub_log_quartic_cutoff_le T v) (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
    _ = M * 12 * rexp T * rexp (-1 * v) := by
        rw [neg_one_mul, sub_eq_add_neg, exp_add]
        ring

/-- The quartic complement integral splits at the shift into a constant weighted interval integral and a translated tail. -/
theorem integral_quartic_complement_split {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ v, |g v| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    ∫ v in Ioi 0, g v * (4 - logQuarticCutoff T v) =
      4 * (∫ v in (0 : ℝ)..T, g v) + ∫ u in Ioi 0, g (T + u) * (4 - logQuarticCutoff 0 u) := by
  have hint := integrableOn_mul_quartic_complement hg hM T 0
  have h1 : ∫ v in Ioc 0 T, g v * (4 - logQuarticCutoff T v) = 4 * ∫ v in (0 : ℝ)..T, g v := by
    rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v statusFlagWeight ↦ ?_
    rw [log_quartic_cutoff_eq_zero_of_le statusFlagWeight.2]
    ring
  have h2 : ∫ v in Ioi T, g v * (4 - logQuarticCutoff T v) =
      ∫ u in Ioi 0, g (T + u) * (4 - logQuarticCutoff 0 u) := by
    rw [integral_Ioi_translate_zero (fun u ↦ g (T + u) * (4 - logQuarticCutoff 0 u)) T]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [show T + (v - T) = v by ring, ← log_quartic_cutoff_translate T (v - T), sub_add_cancel]
  have h0 : ∫ v in Ioi 0, g v * (4 - logQuarticCutoff T v) =
      (∫ v in Ioc 0 T, g v * (4 - logQuarticCutoff T v)) + ∫ v in Ioi T, g v * (4 - logQuarticCutoff T v) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := T)) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT)),
      Ioc_union_Ioi_eq_Ioi hT]
  simp_all

variable {D g : ℝ → ℝ} {L : NNReal} {M : ℝ}

/-- Integration by parts expresses the mixture tail using four times the value at the shift and a quartic complement integral. -/
theorem exp_mixture_tail_eq_value_add_integral (hDL : LipschitzWith L D)
    (hD : ∀ v, HasDerivAt D (g v) v) (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) (t : ℝ) :
    expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t =
      4 * D t + ∫ u in Ioi 0, g (t + u) * (4 - logQuarticCutoff 0 u) := by
  have hk : expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t =
      ∫ u in Ioi 0, D (t + u) * logQuarticCutoffDeriv 0 u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [exp_mixture_eq_log_quartic_deriv (le_of_lt hu), mul_comm]
  rw [hk]
  have hNormNonzeroOrSign := (abs_nonneg _).trans (hM 0)
  have hContinuity : Continuous fun x ↦ D (t + x) := hDL.continuous.comp (continuous_const.add continuous_id)
  have hCoarseFactorUpper : ∀ u, 0 ≤ u → |D (t + u)| ≤ |D t| + L * u := fun u hu ↦ by
    have h1 := hDL.dist_le_mul (t + u) t
    rw [dist_eq, dist_eq, add_sub_cancel_left, abs_of_nonneg hu] at h1
    grind
  have hcR := fun u ↦ by
    have h := abs_four_sub_log_quartic_cutoff_le 0 u
    rwa [abs_sub_comm, zero_sub] at h
  have statusFlagWeight : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x ↦ logQuarticCutoff 0 x - 4) (logQuarticCutoffDeriv 0 x) x :=
    fun x _ ↦ (hasDerivAt_log_quartic_cutoff 0 x).sub_const 4
  have huv' : IntegrableOn ((fun x ↦ D (t + x)) * logQuarticCutoffDeriv 0) (Ioi 0) := by
    refine integrableOn_of_affine_exp_bound (A := 12 * |D t|) (B := 12 * L) (ρ := 1) one_pos
      (by positivity) (hContinuity.mul (continuous_log_quartic_cutoff_deriv 0)).aestronglyMeasurable ?_
    intro v statusFlagWeight
    rw [Pi.mul_apply, norm_mul, norm_eq_abs, norm_eq_abs]
    obtain ⟨h0, h1⟩ := log_quartic_derivative_bounds 0 v
    rw [abs_of_nonneg h0]
    rw [zero_sub] at h1
    calc |D (t + v)| * logQuarticCutoffDeriv 0 v ≤ (|D t| + L * v) * (12 * rexp (-v)) :=
          mul_le_mul (hCoarseFactorUpper v statusFlagWeight.le) h1 h0 (by positivity)
      _ = (12 * |D t| + 12 * L * v) * rexp (-1 * v) := by rw [neg_one_mul]
                                                          ring
  have hLevelRepresentationFormula : Continuous fun x ↦ g (t + x) := hg.comp (continuous_const.add continuous_id)
  have hu'v : IntegrableOn ((fun x ↦ g (t + x)) * fun x ↦ logQuarticCutoff 0 x - 4) (Ioi 0) := by
    refine integrableOn_of_affine_exp_bound (A := 12 * M) (B := 0) (ρ := 1) one_pos le_rfl
      (hLevelRepresentationFormula.mul ((continuous_log_quartic_cutoff 0).sub continuous_const)).aestronglyMeasurable ?_
    intro v _
    rw [Pi.mul_apply, norm_mul, norm_eq_abs, norm_eq_abs]
    calc |g (t + v)| * |logQuarticCutoff 0 v - 4| ≤ M * (12 * rexp (-v)) :=
          mul_le_mul (hM _) (hcR v) (abs_nonneg _) hNormNonzeroOrSign
      _ = (12 * M + 0 * v) * rexp (-1 * v) := by rw [neg_one_mul]
                                                 ring
  have h_infty : Tendsto ((fun x ↦ D (t + x)) * fun x ↦ logQuarticCutoff 0 x - 4) atTop (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ ↦ (|D t| + L * x) * (12 * rexp (-x))) atTop (𝓝 0) := by
      have e0 := tendsto_exp_neg_atTop_nhds_zero
      have e1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h := (e0.const_mul (12 * |D t|)).add (e1.const_mul (12 * (L : ℝ)))
      simp only [mul_zero, add_zero, pow_one] at h
      exact h.congr fun x ↦ by ring
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Pi.mul_apply, norm_mul, norm_eq_abs, norm_eq_abs]
    exact mul_le_mul (hCoarseFactorUpper x hx) (hcR x) (abs_nonneg _) (by positivity)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ ↦
    (hD (t + x)).comp_const_add t x) statusFlagWeight huv' hu'v (by
    have hc : Continuous ((fun x ↦ D (t + x)) * fun x ↦ logQuarticCutoff 0 x - 4) :=
      hContinuity.mul ((continuous_log_quartic_cutoff 0).sub continuous_const)
    have h := hc.tendsto 0
    have h0 : logQuarticCutoff 0 0 = 0 := log_quartic_cutoff_eq_zero_of_le le_rfl
    simp only [Pi.mul_apply, add_zero, h0] at h
    exact h.mono_left nhdsWithin_le_nhds) h_infty
  have hneg : ∫ u in Ioi (0 : ℝ), g (t + u) * (4 - logQuarticCutoff 0 u) =
      -∫ u in Ioi (0 : ℝ), g (t + u) * (logQuarticCutoff 0 u - 4) := by
    rw [← integral_neg]
    ring
  linarith

/-- The exponential mixture tail equals four times the function value at zero plus an integral against the shifted quartic complement. -/
theorem exp_mixture_tail_eq_base_add_integral (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t =
      4 * D 0 + ∫ v in Ioi 0, g v * (4 - logQuarticCutoff t v) := by
  rw [exp_mixture_tail_eq_value_add_integral hDL hD hg hM t, integral_quartic_complement_split hg hM ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hD x) (hg.intervalIntegrable 0 t)]
  ring

/-- The difference of two exponential mixture tails is the integral of the derivative against the corresponding difference of quartic cutoffs. -/
theorem exp_mixture_tail_sub_eq_cutoff_integral (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t t' : ℝ} (ht : 0 ≤ t) (hSuccessiveOrder : t ≤ t') :
    expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t' - expMixtureTailIntegral ![12, -24, 12] ![1, 2, 3] D t =
      ∫ v in Ioi 0, g v * (logQuarticCutoff t v - logQuarticCutoff t' v) := by
  rw [exp_mixture_tail_eq_base_add_integral hDL hD hg hM (ht.trans hSuccessiveOrder), exp_mixture_tail_eq_base_add_integral hDL hD hg hM ht,
    add_sub_add_left_eq_sub, ← integral_sub (integrableOn_mul_quartic_complement hg hM t' 0)
      (integrableOn_mul_quartic_complement hg hM t 0)]
  grind

theorem integral_log_quartic_cutoff_sub {t t' : ℝ} (ht : 0 ≤ t) (hSuccessiveOrder : t ≤ t') :
    ∫ v in Ioi 0, (logQuarticCutoff t v - logQuarticCutoff t' v) = 4 * (t' - t) := by
  have h1 : ∀ v, |(fun _ : ℝ ↦ (1 : ℝ)) v| ≤ 1 := by simp
  have hc : Continuous fun _ : ℝ ↦ (1 : ℝ) := continuous_const
  have e := fun T (hT : 0 ≤ T) ↦ integral_quartic_complement_split hc h1 hT
  simp at e
  have hi := fun T ↦ integrableOn_mul_quartic_complement hc h1 T 0
  simp at hi
  calc ∫ v in Ioi 0, (logQuarticCutoff t v - logQuarticCutoff t' v)
      = ∫ v in Ioi 0, ((4 - logQuarticCutoff t' v) - (4 - logQuarticCutoff t v)) := by
        simp
    _ = (∫ v in Ioi 0, (4 - logQuarticCutoff t' v)) - ∫ v in Ioi 0, (4 - logQuarticCutoff t v) :=
        integral_sub (hi t') (hi t)
    _ = 4 * (t' - t) := by
        rw [e t' (ht.trans hSuccessiveOrder), e t ht]
        ring

open Real MeasureTheory Filter Topology Set

theorem tsum_primes_eq_tsum_ite_real (f : ℕ → ℝ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n ↦ by aesop]
  exact tsum_subtype {p : ℕ | p.Prime} f

/-- Integrating the weighted log smoothed prime sum against a quartic density difference gives the corresponding weighted prime series. -/
theorem weighted_quartic_integral_eq_prime_sum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) *
        weightedLogSmoothedPrimeSum a (rexp v) =
      ∑' p : Nat.Primes, a p * log p *
        (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') := by
  have hx0 : 0 < x := by linarith
  have ht := log_nonneg hx
  have hSuccessiveOrder := log_le_log hx0 hxx
  set t := log x with hScaleDependentThresholdDef
  set t' := log x' with hLogUpperScaleDef
  set F : ℕ → ℝ → ℝ := fun n v ↦ if n.Prime then a n * log n *
    (max (v - log n) 0 * shiftedQuarticDensity t v - max (v - log n) 0 * shiftedQuarticDensity t' v) else 0
    with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi t)) := by
    intro n
    by_cases hn : n.Prime
    · simp [hF, hn]
      exact ((integrableOn_ramp_shifted_density _ t ht).sub
        (integrableOn_ramp_shifted_density _ t' ht)).const_mul _
    simp_all
  have hSummandsNonneg : ∀ n v, 0 ≤ F n v := by
    intro n v
    simp [hF]
    split_ifs with hn
    · refine mul_nonneg (mul_nonneg (ha n) (log_natCast_nonneg n)) ?_
      rw [← mul_sub]
      exact mul_nonneg (le_max_right _ _) (shifted_quartic_density_sub_bounds hSuccessiveOrder v).1
    simp
  have hW :=
    integrableOn_quartic_density_sub_mul hx hxx (continuous_weighted_smoothed_sum_exp a)
      (weighted_log_smoothed_sum_nonneg ha)
      (fun v ↦ (weighted_log_smoothed_le_unweighted ha' v).trans (log_smoothed_sum_exp_le_log_four_mul v))
  have hStepEstimate : ∀ N v, ∑ n ∈ Finset.range N, F n v ≤
      (shiftedQuarticDensity t v - shiftedQuarticDensity t' v) * weightedLogSmoothedPrimeSum a (rexp v) := by
    intro N v
    obtain ⟨K, hK⟩ := exists_nat_gt (rexp v)
    rw [weighted_log_smoothed_eq_finite_ramps a (by
      have : (K : ℝ) ≤ (max K N : ℕ) := by exact_mod_cast le_max_left K N
      linarith), Finset.mul_sum]
    calc ∑ n ∈ Finset.range N, F n v
        = ∑ n ∈ (Finset.range N).filter Nat.Prime, (shiftedQuarticDensity t v - shiftedQuarticDensity t' v) *
            (a n * log n * max (v - log n) 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [hF]
          split_ifs
          · ring
          · rfl
      _ ≤ ∑ n ∈ primesUpTo (max K N), (shiftedQuarticDensity t v - shiftedQuarticDensity t' v) *
            (a n * log n * max (v - log n) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hn.2.pos, (hn.1.le.trans (le_max_right K N))⟩, hn.2⟩) fun n _ _ ↦
            mul_nonneg (shifted_quartic_density_sub_bounds hSuccessiveOrder v).1
              (mul_nonneg (mul_nonneg (ha n) (log_natCast_nonneg n)) (le_max_right _ _))
  have hZeroOrNonnegativeSum : Summable fun n ↦ ∫ v in Ioi t, F n v := by
    refine summable_of_sum_range_le (c := ∫ v in Ioi t, (shiftedQuarticDensity t v - shiftedQuarticDensity t' v) *
      weightedLogSmoothedPrimeSum a (rexp v)) (fun n ↦ setIntegral_nonneg measurableSet_Ioi
        fun v _ ↦ hSummandsNonneg n v) fun N ↦ ?_
    rw [← integral_finsetSum _ fun n _ ↦ hint n]
    exact setIntegral_mono_on (integrable_finsetSum _ fun n _ ↦ hint n) hW measurableSet_Ioi
      fun v _ ↦ hStepEstimate N v
  have hnorm : ∀ n, ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) = ∫ v in Ioi t, F n v := fun n ↦
    integral_congr_ae (Eventually.of_forall fun v ↦ norm_of_nonneg (hSummandsNonneg n v))
  have hex := integral_tsum_of_summable_integral_norm hint (by
    simp_rw [hnorm]
    exact hZeroOrNonnegativeSum)
  have hPointwiseRewrite : ∀ v, ∑' n, F n v =
      (shiftedQuarticDensity t v - shiftedQuarticDensity t' v) * weightedLogSmoothedPrimeSum a (rexp v) := by
    intro v
    obtain ⟨N, hN⟩ := exists_nat_gt (rexp v)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n v = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp at hn
          exact hn hp.pos
        have hlt : v < log n := by
          rw [lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        grind
      simp
    rw [tsum_eq_sum hz, weighted_log_smoothed_eq_finite_ramps a (N := N) (by linarith), Finset.mul_sum,
      primesUpTo, Finset.sum_filter]
    grind
  calc ∫ v in Ioi t, (shiftedQuarticDensity t v - shiftedQuarticDensity t' v) * weightedLogSmoothedPrimeSum a (rexp v)
      = ∫ v in Ioi t, ∑' n, F n v := by simp_rw [hPointwiseRewrite]
    _ = ∑' n, ∫ v in Ioi t, F n v := hex.symm
    _ = ∑' n : ℕ, if n.Prime then a n * log n *
          (integratedQuarticKernel (x / n) / x - integratedQuarticKernel (x' / n) / x') else 0 :=
        tsum_congr (by
    intro n
    by_cases hn : n.Prime
    · simp [hF, hn, ↓reduceIte]
      have hCardNatPos : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [integral_const_mul, integral_sub (integrableOn_ramp_shifted_density _ t ht)
        (integrableOn_ramp_shifted_density _ t' ht), ← normalized_quartic_eq_ramp_integral hx0 hCardNatPos
        le_rfl, ← normalized_quartic_eq_ramp_integral (hx0.trans_le hxx) hCardNatPos hSuccessiveOrder]
    · simp [hF, hn])
    _ = _ := (tsum_primes_eq_tsum_ite_real fun n ↦ a n * log n *
          (integratedQuarticKernel (x / n) / x - integratedQuarticKernel (x' / n) / x')).symm

/-- The smoothed weighted discrepancy increment equals a weighted quartic prime difference minus the reference density correction. -/
theorem smoothed_weighted_discrep_sub_eq {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    smoothedWeightedPrimeDiscrepancy a α (log x') - smoothedWeightedPrimeDiscrepancy a α (log x) =
      (∑' p : Nat.Primes, a p * log p *
          (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x')) -
        4 * α * log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht := log_nonneg hx
  have hSuccessiveOrder := log_le_log hx0 hxx
  have hNormalizedRemainderContinuous :=
    (continuous_weighted_smoothed_sum_exp a).mul (continuous_exp.comp continuous_neg)
  have hTestWeightUniformBound : ∀ v, |weightedLogSmoothedPrimeSum a (rexp v) * rexp (-v)| ≤ 2 := fun v ↦ by
    simpa using abs_normalized_weighted_discrep_le_two ha ha' le_rfl zero_le_one v
  have hOddMixedMomentIntegrable : IntegrableOn (fun v ↦ weightedLogSmoothedPrimeSum a (rexp v) * rexp (-v) *
      (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v)) (Ioi 0) :=
    ((integrableOn_mul_quartic_complement hNormalizedRemainderContinuous hTestWeightUniformBound (log x') 0).sub
      (integrableOn_mul_quartic_complement hNormalizedRemainderContinuous hTestWeightUniformBound (log x) 0)).congr_fun
      (fun v _ ↦ by simp 
                    ring) measurableSet_Ioi
  have hVanishing : ∫ v in Ioi 0, weightedLogSmoothedPrimeSum a (rexp v) * rexp (-v) *
      (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v) =
      ∫ v in Ioi (log x), (shiftedQuarticDensity (log x) v - shiftedQuarticDensity (log x') v) *
        weightedLogSmoothedPrimeSum a (rexp v) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union
      (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := log x)) measurableSet_Ioi
      (hOddMixedMomentIntegrable.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_left))
      (hOddMixedMomentIntegrable.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_right))]
    have hI : ∫ v in Ioc 0 (log x), weightedLogSmoothedPrimeSum a (rexp v) * rexp (-v) *
        (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun v statusFlagWeight ↦ by
        rw [log_quartic_cutoff_eq_zero_of_le statusFlagWeight.2, log_quartic_cutoff_eq_zero_of_le (statusFlagWeight.2.trans hSuccessiveOrder), sub_zero, mul_zero]]
      simp
    rw [hI, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp only [shiftedQuarticDensity]
    ring
  unfold smoothedWeightedPrimeDiscrepancy
  rw [exp_mixture_tail_sub_eq_cutoff_integral (lipschitz_integrated_weighted_discrep ha ha' hα hα')
    (hasDerivAt_integrated_weighted_discrep a α) (continuous_normalized_weighted_discrep a α)
    (abs_normalized_weighted_discrep_le_two ha ha' hα hα') ht hSuccessiveOrder]
  have hsplit : ∫ v in Ioi 0, (weightedLogSmoothedPrimeSum a (rexp v) * rexp (-v) - α) *
      (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v) =
      (∫ v in Ioi 0, weightedLogSmoothedPrimeSum a (rexp v) * rexp (-v) *
        (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v)) -
      ∫ v in Ioi 0, α * (logQuarticCutoff (log x) v - logQuarticCutoff (log x') v) := by
    rw [← integral_sub hOddMixedMomentIntegrable (((integrableOn_mul_quartic_complement (continuous_const (y := α)) (M := |α|)
      (fun _ ↦ le_rfl) (log x') 0).sub (integrableOn_mul_quartic_complement
        (continuous_const (y := α)) (M := |α|) (fun _ ↦ le_rfl) (log x) 0)).congr_fun
      (fun v _ ↦ by simp 
                    ring) measurableSet_Ioi)]
    grind
  rw [hsplit, integral_const_mul, integral_log_quartic_cutoff_sub ht hSuccessiveOrder, hVanishing,
    weighted_quartic_integral_eq_prime_sum ha ha' hx hxx, log_div (by linarith) hx0.ne']
  ring

theorem abs_integrated_quartic_le_four_add {y t : ℝ} (hy0 : 0 ≤ y) (hKernelArgumentLeExp : y ≤ rexp t) (ht : 0 ≤ t) :
    |integratedQuarticKernel y| ≤ 4 + t := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [integrated_quartic_eq_polynomial hy0 hy1, abs_le]
    have h3 := pow_nonneg hy0 3
    constructor <;> nlinarith
  · rw [integrated_quartic_eq_log_add hy1.le]
    have hPositiveLimitOrScale := log_nonneg hy1.le
    have hlt : log y ≤ t := by
      rw [← log_exp t]
      bound
    grind

theorem tsum_primes_eq_sum_finite_support {a : ℕ → ℝ} (hfin : (Function.support a).Finite)
    (G : ℕ → ℝ) :
    ∑' p : Nat.Primes, a p * G p = ∑ n ∈ hfin.toFinset, if n.Prime then a n * G n else 0 := by
  rw [tsum_primes_eq_tsum_ite_real fun n ↦ a n * G n]
  refine tsum_eq_sum fun n hn ↦ ?_
  simp_all

open Real MeasureTheory Filter Topology NumberField

theorem exists_lipschitzOn_weighted_discrep {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (integratedWeightedPrimeDiscrepancy a α) (Ici 0) :=
  ⟨2, (lipschitz_integrated_weighted_discrep ha ha' hα hα').lipschitzOnWith⟩

/-- The integrated weighted prime discrepancy has a Laplace transform given by the shifted prime Dirichlet series and the reference density term. -/
theorem laplace_weighted_discrep_eq_dirichlet {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (integratedWeightedPrimeDiscrepancy a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [laplace_integrated_weighted_discrep ha ha' hs, laplace_weighted_discrepancy_shift ha ha' hs,
    laplace_weighted_smoothed_eq_prime_dir ha ha' (w := s + 1)
      (by simp_all)]

/-- The discrepancy increment differs from its quartic prime series formula by at most a constant divided by the starting scale. -/
theorem exists_quartic_prime_increment_error {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |smoothedWeightedPrimeDiscrepancy a α (log x') - smoothedWeightedPrimeDiscrepancy a α (log x) -
          ((∑' p : Nat.Primes, a p * log p *
              (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x')) -
            4 * α * log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx ↦ ?_⟩
  rw [smoothed_weighted_discrep_sub_eq ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem smoothed_weighted_discrep_finset_sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    smoothedWeightedPrimeDiscrepancy (fun p ↦ ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, smoothedWeightedPrimeDiscrepancy (a i) (α i) t := by
  unfold smoothedWeightedPrimeDiscrepancy
  rw [show integratedWeightedPrimeDiscrepancy (fun p ↦ ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v ↦ ∑ i ∈ s, integratedWeightedPrimeDiscrepancy (a i) (α i) v from
    funext fun v ↦ integrated_weighted_discrep_finset_sum s a α v]
  exact exp_mixture_tail_integral_finset_sum s (fun k ↦ by fin_cases k <;> norm_num) (fun i ↦
    lipschitz_integrated_weighted_discrep (ha i) (ha' i) (hα i) (hα' i)) ht

/-- For finitely supported weights, the smoothed discrepancy at zero reference density approaches a constant with error bounded by a linear times exponential term. -/
theorem exists_limit_finite_weight_discrep {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |smoothedWeightedPrimeDiscrepancy a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨smoothedWeightedPrimeDiscrepancy a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (log n * (integratedQuarticKernel (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, log n, fun t ht ↦ ?_⟩
  have hPositiveOrNonneg : 0 ≤ t := by linarith
  have branchPlace := smoothed_weighted_discrep_sub_eq ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (one_le_exp hPositiveOrNonneg)
  rw [log_one, log_exp] at branchPlace
  have scalarExtensionGaloisAction : ∑' p : Nat.Primes, a p * log p * (integratedQuarticKernel (1 / p) / 1 -
      integratedQuarticKernel (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (log n * (integratedQuarticKernel (1 / n) / 1 -
        integratedQuarticKernel (rexp t / n) / rexp t)) else 0 := by
    rw [← tsum_primes_eq_sum_finite_support hfin]
    grind
  have key : ∀ n : ℕ, (if n.Prime then a n * (log n * (integratedQuarticKernel (1 / n) / 1 -
      integratedQuarticKernel (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (log n * (integratedQuarticKernel (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (log n * (integratedQuarticKernel (rexp t / n) / rexp t))
        else 0) := by grind
  rw [scalarExtensionGaloisAction, Finset.sum_congr rfl fun n _ ↦ key n, Finset.sum_sub_distrib] at branchPlace
  have hS : smoothedWeightedPrimeDiscrepancy a 0 t - (smoothedWeightedPrimeDiscrepancy a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (log n * (integratedQuarticKernel (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (log n * (integratedQuarticKernel (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  have hl := log_natCast_nonneg n
  have he := exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hKernelArgumentLeExp := div_le_self he.le hn1
    have hk := abs_integrated_quartic_le_four_add            (div_nonneg he.le (by linarith)) hKernelArgumentLeExp hPositiveOrNonneg
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, exp_neg]
    have hFirstConstraint : |a n| ≤ 1 := by grind
    calc |a n| * (log n * (|integratedQuarticKernel (rexp t / n)| / rexp t))
        ≤ 1 * (log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    positivity

end ShuktaAnalysis
namespace ShuktaAnalysis

open Real MeasureTheory Filter

variable {Γ} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem IsPrimeShareDistribution.distribution_entry_le_one (h : IsPrimeShareDistribution sh) c (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ ↦ h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

theorem weighted_smoothed_congr_on_primes {a b : ℕ → ℝ} (hab : ∀ p, p.Prime → a p = b p) :
    weightedLogSmoothedPrimeSum a = weightedLogSmoothedPrimeSum b := by
  funext X
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp_all

theorem smoothed_weighted_congr_on_primes {a b : ℕ → ℝ} (α : ℝ) (hab : ∀ p, p.Prime → a p = b p) :
    smoothedWeightedPrimeDiscrepancy a α = smoothedWeightedPrimeDiscrepancy b α := by
  unfold smoothedWeightedPrimeDiscrepancy integratedWeightedPrimeDiscrepancy
  rw [weighted_smoothed_congr_on_primes hab]

theorem smoothed_weighted_discrep_const_one : smoothedWeightedPrimeDiscrepancy (fun _ ↦ 1) 1 = smoothedPrimeDiscrepancy := by
  unfold smoothedWeightedPrimeDiscrepancy smoothedPrimeDiscrepancy integratedWeightedPrimeDiscrepancy integratedPrimeDiscrepancy
    weightedLogSmoothedPrimeSum logSmoothedPrimeSum
  simp

theorem IsPrimeShareDistribution.prime_share_complement_bounds (h : IsPrimeShareDistribution sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) ↦ h.1 c p]⟩
  simp

theorem IsPrimeShareDistribution.finite_support_prime_share_complement (h : IsPrimeShareDistribution sh) :
    (Function.support fun p : ℕ ↦ if p.Prime then 1 - ∑ c, sh c p else 0).Finite := by
  refine h.2.2.subset fun p hp ↦ ?_
  aesop

/-- The smoothed prime discrepancy is a sum of class weighted discrepancies and a correction from the complement of their prime shares. -/
theorem smoothed_prime_discrep_eq_share_sum [Nonempty Γ] (h : IsPrimeShareDistribution sh) {t} (ht : 0 ≤ t) :
    smoothedPrimeDiscrepancy t = ∑ c, smoothedWeightedPrimeDiscrepancy (sh c) (1 / Fintype.card Γ) t +
      smoothedWeightedPrimeDiscrepancy (fun p ↦ if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hn : (0 : ℝ) < Fintype.card Γ := by positivity
  have hsum := smoothed_weighted_discrep_finset_sum (ι := Option Γ) Finset.univ
    (a := fun i ↦ Option.elim i (fun p ↦ if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i ↦ Option.elim i 0 fun _ ↦ 1 / (Fintype.card Γ : ℝ))
    (fun i p ↦ by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_share_complement_bounds p).1 | exact h.1 _ p)
    (fun i p ↦ by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_share_complement_bounds p).2 | exact h.distribution_entry_le_one _ p)
    (fun i ↦ by cases i <;> simp only [Option.elim] <;> first | exact le_rfl | positivity)
    (fun i ↦ by
      cases i <;> simp only [Option.elim]
      · simp
      · rw [div_le_one hn]
        aesop)
    ht
  simp only [Fintype.sum_option, Option.elim] at hsum
  have hα : (0 : ℝ) + ∑ _c : Γ, 1 / (Fintype.card Γ : ℝ) = 1 := by
    simp
  rw [hα, smoothed_weighted_congr_on_primes 1 (b := fun _ ↦ 1) (fun p hp ↦ by simp_all),
    smoothed_weighted_discrep_const_one] at hsum
  linarith

end ShuktaAnalysis
namespace ShuktaAnalysis

open Real MeasureTheory Filter

/-- Positive reciprocal mass in power windows gives eventual existence of a member in a suitable power window. -/
theorem HasReciprocalMassInPowerWindows.eventually_exists_prime_in_power_window {𝒬 : Set ℕ} (h : HasReciprocalMassInPowerWindows 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, ∃ q ∈ 𝒬, x ^ A ≤ q ∧ (q : ℝ) ≤ x ^ B := by
  classical
  obtain ⟨B, c, hc, hEventuallyLocal⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [hEventuallyLocal, eventually_ge_atTop 0] with x hx hx0
  by_contra hSideCondition
  push Not at hSideCondition
  rw [Finset.sum_eq_zero fun q hq ↦ ?_] at hx
  · linarith
  obtain ⟨hq, hPrimeInWindowSet⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hq
  exact ((hSideCondition q hPrimeInWindowSet (Nat.ceil_le.1 h1)).not_ge
    ((Nat.le_floor_iff (rpow_nonneg hx0 B)).1 h2)).elim

theorem tsum_primes_le_of_finset_le {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, f p ≤ c) : ∑' p : Nat.Primes, f p ≤ c := by
  refine tsum_le_of_sum_le' (by simpa using h ∅ (by simp)) fun s ↦ ?_
  have := h (s.image Subtype.val) fun p hp ↦ by obtain ⟨p', _, rfl⟩ := Finset.mem_image.1 hp
                                                exact p'.2
  exact (Finset.sum_image fun a _ b _ hab ↦ Subtype.val_injective hab).symm.le.trans this

theorem log_add_const_div_le_neg_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : δ ≤ 1 / 2) :
    (25 / 12 + log x) / x ≤ 49 / 12 * x ^ (-δ) := by
  have hx0 : 0 < x := by linarith
  have log_node_abs_le_sq : log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) :=
    log_le_rpow_div hx0.le (by norm_num)
  have hBaseChangeRel : 1 ≤ x ^ (1 / 2 : ℝ) := one_le_rpow hx (by norm_num)
  have hsub : x ^ (1 / 2 : ℝ) / x = x ^ (-(1 / 2) : ℝ) := by
    rw [← rpow_sub_one hx0.ne']
    norm_num
  calc (25 / 12 + log x) / x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) / x :=
        by bound
    _ = 49 / 12 * (x ^ (1 / 2 : ℝ) / x) := by ring
    _ ≤ 49 / 12 * x ^ (-δ) := by rw [hsub]
                                 gcongr

theorem quartic_prime_diff_le_log_div {x x' p : ℝ} (hp : 1 ≤ p) (hpx : p ≤ x) (hxx : x ≤ x') :
    integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x' ≤
      (25 / 12 + log x) / x := by
  have hp0 : 0 < p := by linarith
  have h2 := (one_le_div hp0).2 (hpx.trans hxx)
  rw [integrated_quartic_eq_log_add ((one_le_div hp0).2 hpx), integrated_quartic_eq_log_add h2]
  have hnn : 0 ≤ (25 / 12 + log (x' / p)) / x' :=
    by bound
  have : (25 / 12 + log (x / p)) / x ≤ (25 / 12 + log x) / x :=
    by bound
  linarith

/-- A weighted prime grid estimate and reciprocal mass in power windows imply a one sided prime estimate. -/
theorem one_sided_prime_estimate_of_grid {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hSubgradBound : IsPrimeShareDistribution sh) {𝒬 : Set ℕ} (hPowerWindowReciprocalMass : HasReciprocalMassInPowerWindows 𝒬) {δ : ℝ} (hδ : 0 < δ) (base_error_le_comparison_error : δ ≤ 1 / 2)
    (h : HasWeightedPrimeGridEstimate sh 𝒬 δ) : HasOneSidedPrimeEstimate δ := by
  classical
  obtain ⟨A, hA1, hCB⟩ := h
  obtain ⟨B, hB⟩ := hPowerWindowReciprocalMass.eventually_exists_prime_in_power_window (by linarith : (0 : ℝ) < A)
  obtain ⟨C, hC⟩ := hCB B
  set F := hSubgradBound.2.2.toFinset with hF
  set M := ∑ p ∈ F, log p with hM
  have hNormNonzeroOrSign : 0 ≤ M := by positivity
  have hn : (0 : ℝ) < Fintype.card Γ := by positivity
  refine ⟨Fintype.card Γ * C + M * (49 / 12), ?_⟩
  filter_upwards [hB, hC, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((F.sup id : ℕ) : ℝ)]
    with x hxB hxC hx2 hxF
  obtain ⟨q, hPrimeInWindowSet, hShiftDataOrModulusBound, hModulusFactorRel⟩ := hxB
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxA : x ≤ x ^ A := by
    simpa using rpow_le_rpow_of_exponent_le hx1 hA1
  have hxq := hxA.trans hShiftDataOrModulusBound
  have hUpperEndpoint := hx2.trans hxq
  have hxx : x ≤ q * x := by nlinarith
  refine ⟨q * x, by nlinarith, fun S hS ↦ ?_⟩
  have hLogModulusLeTime : log (q * x / x) = log q := by
    field_simp
  rw [hLogModulusLeTime]
  set b : ℕ → ℝ := fun p ↦
    integratedQuarticKernel (x / p) / x - integratedQuarticKernel (q * x / p) / (q * x) with hb
  have hPrimeKernelDifferenceNonneg := fun p hp ↦
    normalized_quartic_sub_nonneg hx1 hxx (Nat.cast_pos.2 (hS p hp).pos)
  have hsplit : ∑ p ∈ S, log p * b p =
      ∑ c, ∑ p ∈ S, sh c p * log p * b p +
        ∑ p ∈ S, (1 - ∑ c, sh c p) * (log p * b p) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hShareSummedPrimeDifferenceLe : ∑ c, ∑ p ∈ S, sh c p * log p * b p ≤
      4 * log q + Fintype.card Γ * C * x ^ (-δ) := by
    refine (Finset.sum_le_sum fun c _ ↦ hxC q hPrimeInWindowSet hShiftDataOrModulusBound hModulusFactorRel c S hS).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hcompl : ∑ p ∈ S, (1 - ∑ c, sh c p) * (log p * b p) ≤ M * (49 / 12 * x ^ (-δ)) := by
    have hPointwiseRewrite : ∀ p ∈ S, (1 - ∑ c, sh c p) * (log p * b p) ≤
        if p ∈ F then log p * ((25 / 12 + log x) / x) else 0 := by
      intro p hp
      have hpr := hS p hp
      have hlb := mul_nonneg (log_natCast_nonneg p) (hPrimeKernelDifferenceNonneg p hp)
      have hc := hSubgradBound.prime_share_complement_bounds p
      simp only [hpr, ite_true] at hc
      split_ifs with hProjectionFixedByJoint
      · have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast Finset.le_sup (f := id) hProjectionFixedByJoint) hxF
        have hb' :=
          quartic_prime_diff_le_log_div (by exact_mod_cast hpr.one_lt.le) hpx hxx
        calc (1 - ∑ c, sh c p) * (log p * b p) ≤ 1 * (log p * b p) :=
              by nlinarith
          _ ≤ log p * ((25 / 12 + log x) / x) := by
              rw [one_mul]
              gcongr
      simp_all
    refine (Finset.sum_le_sum hPointwiseRewrite).trans ?_
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ ↦
      mul_nonneg (log_natCast_nonneg p)
        (div_nonneg (by bound) hx0.le)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (log_add_const_div_le_neg_rpow hx1 base_error_le_comparison_error) hNormNonzeroOrSign
  linarith

variable {Γ} [Fintype Γ] {sh : Γ → ℕ → ℝ}

/-- A weighted prime grid estimate gives an eventual exponentially small upper bound for logarithmic discrepancy increments at prime shifts. -/
theorem HasWeightedPrimeGridEstimate.eventually_log_discrep_increment_le [Nonempty Γ] (hSubgradBound : IsPrimeShareDistribution sh) {𝒬 : Set ℕ} {δ : ℝ}
    (base_error_le_comparison_error : δ ≤ 1) (h : HasWeightedPrimeGridEstimate sh 𝒬 δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → ∀ c : Γ,
        smoothedWeightedPrimeDiscrepancy (sh c) (1 / Fintype.card Γ) (t + log q) -
          smoothedWeightedPrimeDiscrepancy (sh c) (1 / Fintype.card Γ) t ≤ C * rexp (-δ * t) := by
  obtain ⟨A, hA1, hCB⟩ := h
  refine ⟨A, hA1, fun B ↦ ?_⟩
  obtain ⟨C, hC⟩ := hCB B
  have hn : (0 : ℝ) < Fintype.card Γ := by positivity
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    aesop
  choose K hK using fun c ↦ exists_quartic_prime_increment_error (hSubgradBound.1 c) (hSubgradBound.distribution_entry_le_one c) hα hα'
  refine ⟨C + ∑ c, |K c|, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht hPositiveOrNonneg q hPrimeInWindowSet
    hShiftDataOrModulusBound hModulusFactorRel c
  set x := rexp t with hx
  have hx1 := one_le_exp hPositiveOrNonneg
  have hx0 := exp_pos t
  have hxA : x ^ A = rexp (A * t) := by rw [hx, ← exp_mul, mul_comm]
  have hxB : x ^ B = rexp (B * t) := by rw [hx, ← exp_mul, mul_comm]
  have hDecayPowerEqLogExp : x ^ (-δ) = rexp (-δ * t) := by rw [hx, ← exp_mul, mul_comm]
  have hLowerEndpoint : (1 : ℝ) ≤ q := le_trans (by rw [← hxA]
                                                    exact one_le_rpow hx1 (by linarith)) hShiftDataOrModulusBound
  have hScalarSignOrAnnihilation : (0 : ℝ) < q := by linarith
  have hxx : x ≤ q * x := by nlinarith
  have hbound := ht q hPrimeInWindowSet (by rw [hxA]
                                            exact hShiftDataOrModulusBound) (by rw [hxB]
                                                                                exact hModulusFactorRel) c
  have hPrimaryStepRepresentation := hK c x (q * x) hx1 hxx
  have hLogArgumentExpansion := log_exp t
  have hLogLowerBound : log (q * x) = t + log q := by
    rw [log_mul hScalarSignOrAnnihilation.ne' hx0.ne', hLogArgumentExpansion, add_comm]
  have hLogScaleRatioEqLogPrime : log (q * x / x) = log q := by
    grind
  have hWeightedQuarticSeriesUpper := tsum_primes_le_of_finset_le hbound
  have hRedKerMetricLe : K c / x ≤ (∑ c, |K c|) * x ^ (-δ) := by
    have h1 :=
      (le_abs_self _).trans (Finset.single_le_sum (fun c _ ↦ abs_nonneg (K c)) (Finset.mem_univ c))
    have h2 : 1 / x ≤ x ^ (-δ) := by
      rw [one_div, ← rpow_neg_one]
      bound
    rw [div_eq_mul_one_div]
    gcongr
  rw [← hDecayPowerEqLogExp]
  grind

open Real MeasureTheory Filter Topology Set

/-- The one sided prime estimate yields an exponentially small upper bound for an eventual smoothed discrepancy increment over some shift of at least log two. -/
theorem eventually_exists_smoothed_increment_le {δ : ℝ} (hDeltaRange : δ ≤ 1) (h : HasOneSidedPrimeEstimate δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + log 2,
      smoothedPrimeDiscrepancy t' - smoothedPrimeDiscrepancy t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht hPositiveOrNonneg
  obtain ⟨x', hx', hS⟩ := ht
  have hx0 := exp_pos t
  refine ⟨log x', ?_, ?_⟩
  · have h2 := log_le_log (by positivity) hx'
    rw [log_mul (by norm_num) hx0.ne', log_exp] at h2
    linarith
  · have h2 := smoothed_weighted_discrep_sub_eq (a := fun _ ↦ 1) (α := 1) (fun _ ↦ zero_le_one)
      (fun _ ↦ le_rfl) zero_le_one le_rfl (one_le_exp hPositiveOrNonneg) (by linarith : rexp t ≤ x')
    rw [smoothed_weighted_discrep_const_one, log_exp] at h2
    simp at h2
    have h3 := tsum_primes_le_of_finset_le hS
    rw [← exp_mul, mul_comm t] at h3
    linarith

end ShuktaAnalysis
namespace ShuktaAnalysis.LaplaceContinuation

open Real MeasureTheory Filter Topology Set

/-- Integrates a complex valued function against the complex Laplace exponential over the positive real axis. -/
noncomputable def halfLineLaplace (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), g t * Complex.exp (-s * t)

/-- Integrability at real Laplace parameters gives integrability at complex parameters with the same real parts. -/
theorem integrableOn_cexp_of_real_laplace {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-s * t)) (Ioi 0) :=
  Integrable.mono (hint s.re hs) ((((hint s.re hs).1.mul (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (s.re * t)).aestronglyMeasurable).congr (g := g) (ae_of_all _ fun t ↦ by
      simp [mul_assoc, ← Complex.exp_add])).mul
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ by simp [Complex.norm_exp])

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
    simpa using mul_exp_neg_le_exp_half (t := t) (by linarith : 0 < (σ - σ₀) / 2)
  · dsimp only
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    ring

theorem isOpen_re_gt_half_plane (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Differentiating the half line Laplace transform inserts minus the integration variable in the integrand. -/
theorem hasDerivAt_half_line_laplace {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt (halfLineLaplace g) (halfLineLaplace (fun t ↦ -(t : ℂ) * g t) s) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (t : ℝ) ↦ g t * Complex.exp (-z * t))
    (F' := fun (z : ℂ) (t : ℝ) ↦ (-(t : ℂ) * g t) * Complex.exp (-z * t))
    ((isOpen_re_gt_half_plane ((s.re + σ₀) / 2)).mem_nhds (show (s.re + σ₀) / 2 < s.re by linarith))
    (Eventually.mono ((isOpen_re_gt_half_plane σ₀).mem_nhds hs) fun z hz ↦
      (integrableOn_cexp_of_real_laplace hint hz).1)
    (integrableOn_cexp_of_real_laplace hint hs)
    (integrableOn_cexp_of_real_laplace (integrableOn_laplace_first_moment hint) hs).1
    ?_ (integrableOn_laplace_first_moment hint _ (by linarith : σ₀ < (s.re + σ₀) / 2)).norm ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    rw [norm_mul, norm_mul (-(t : ℂ) * g t), Complex.norm_exp, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (norm_nonneg _)
    simp 
    nlinarith [mem_Ioi.1 ht]
  · filter_upwards with t z _
    convert (((hasDerivAt_neg z).mul_const (t : ℂ)).cexp).const_mul (g t) using 1
    ring

/-- The half line Laplace transform is holomorphic on a right half plane of absolute integrability. -/
theorem differentiableOn_half_line_laplace {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    DifferentiableOn ℂ (halfLineLaplace g) {s : ℂ | σ₀ < s.re} :=
  fun _ hs ↦ (hasDerivAt_half_line_laplace hint hs).differentiableAt.differentiableWithinAt

/-- The iterated derivative of a Laplace transform is the transform of the corresponding signed moment. -/
theorem iteratedDeriv_half_line_laplace (n : ℕ) : ∀ {g : ℝ → ℂ} {σ₀ : ℝ},
    (∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) →
    ∀ {s : ℝ}, σ₀ < s →
      iteratedDeriv n (halfLineLaplace g) s = halfLineLaplace (fun t ↦ (-(t : ℂ)) ^ n * g t) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro g σ₀ hg s hs
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq n (Eventually.mono
      ((isOpen_re_gt_half_plane σ₀).mem_nhds hs) fun z hz ↦ (hasDerivAt_half_line_laplace hg hz).deriv),
      ih (integrableOn_laplace_first_moment hg) hs]
    ring

open Real MeasureTheory Filter Topology Set Nat

/-- For an eventually nonnegative function, a summable series of weighted moments gives Laplace integrability at the shifted real parameter. -/
theorem laplace_integrable_of_moment_series {f : ℝ → ℝ} {a r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hpos : ∀ t, T < t → 0 ≤ f t)
    (hDualQuadForm : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ n * (f t * rexp (-a * t))) (Ioi 0))
    (hsum : Summable (fun n : ℕ ↦
      ∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t)))) :
    IntegrableOn (fun t : ℝ ↦ f t * rexp (-(a - r) * t)) (Ioi 0) := by
  set k : ℕ → ℝ → ℝ := fun n t ↦ (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t)) with hk
  have hTaylorIntegrandsIntegrable : ∀ n, IntegrableOn (k n) (Ioi 0) := fun n ↦ by
    refine IntegrableOn.congr_fun ((hDualQuadForm n).const_mul (r ^ n / (n ! : ℝ))) (fun t _ ↦ ?_)
      measurableSet_Ioi
    ring
  have h0 : IntegrableOn (fun t : ℝ ↦ f t * rexp (-a * t)) (Ioi 0) := by simpa using hDualQuadForm 0
  have hsub : Ioc 0 T ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hTailSubsetPositiveAxis := Ioi_subset_Ioi hT
  have hunion := Ioc_union_Ioi_eq_Ioi hT
  have hTaylorIntegrandsNonnegOnTail : ∀ n, ∀ t ∈ Ioi T, 0 ≤ k n t := fun n t ht ↦
    mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hr (hT.trans_lt ht).le) n) (cast_nonneg _))
      (mul_nonneg (hpos t ht) (exp_pos _).le)
  have hhead : Summable (fun n ↦ ∫ t in Ioc 0 T, k n t) := by
    refine Summable.of_norm_bounded ((summable_pow_div_factorial (r * T)).mul_right
      (∫ t in Ioc 0 T, ‖f t * rexp (-a * t)‖)) fun n ↦ (norm_integral_le_of_norm_le
      ((h0.mono_set hsub).norm.const_mul ((r * T) ^ n / (n ! : ℝ))) ?_).trans_eq (integral_const_mul _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [hk, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [norm_of_nonneg (div_nonneg (pow_nonneg (mul_nonneg hr ht.1.le) n) (cast_nonneg _))]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hr ht.1.le) (mul_le_mul_of_nonneg_left ht.2 hr) n) (cast_nonneg _)
  have hsplit := fun n ↦ setIntegral_union (f := k n) (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((hTaylorIntegrandsIntegrable n).mono_set hsub) ((hTaylorIntegrandsIntegrable n).mono_set hTailSubsetPositiveAxis)
  simp [hunion] at hsplit
  have htail : Summable (fun n ↦ ∫ t in Ioi T, k n t) :=
    (hsum.sub hhead).congr (fun n ↦ by simp_all)
  have hPointwiseFormula : ∀ t, rexp (r * t) * (f t * rexp (-a * t)) = f t * rexp (-(a - r) * t) :=
    fun t ↦ by rw [mul_left_comm, ← exp_add]
               ring
  have hShiftedLaplaceIntegrableTail : IntegrableOn (fun t : ℝ ↦ f t * rexp (-(a - r) * t)) (Ioi T) := by
    refine ⟨(((by fun_prop : Continuous fun t : ℝ ↦ rexp (r * t)).aestronglyMeasurable.mul h0.1).congr
      (ae_of_all _ hPointwiseFormula)).mono_measure (Measure.restrict_mono hTailSubsetPositiveAxis le_rfl), ?_⟩
    show ∫⁻ t in Ioi T, ‖f t * rexp (-(a - r) * t)‖ₑ < ⊤
    rw [setLIntegral_congr_fun measurableSet_Ioi (by
      intro t ht
      have hs : HasSum (fun n ↦ k n t) (f t * rexp (-(a - r) * t)) := by
        have he := NormedSpace.expSeries_div_hasSum_exp (r * t)
        rw [← exp_eq_exp_ℝ] at he
        rw [← hPointwiseFormula t]
        exact he.mul_right _
      simp only
      rw [enorm_eq_ofReal (mul_nonneg (hpos t ht) (exp_pos _).le), ← hs.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hTaylorIntegrandsNonnegOnTail n t ht) hs.summable]),
      lintegral_tsum (fun n ↦ ((hTaylorIntegrandsIntegrable n).mono_set hTailSubsetPositiveAxis).aemeasurable.ennreal_ofReal)]
    simp_rw [(fun n ↦
      (ofReal_integral_eq_lintegral_ofReal ((hTaylorIntegrandsIntegrable n).mono_set hTailSubsetPositiveAxis)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hTaylorIntegrandsNonnegOnTail n t ht)).symm)]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ setIntegral_nonneg measurableSet_Ioi (fun t ht ↦ hTaylorIntegrandsNonnegOnTail n t ht)) htail]
    exact ENNReal.ofReal_lt_top
  have hShiftedLaplaceIntegrableInitial : IntegrableOn (fun t : ℝ ↦ f t * rexp (-(a - r) * t)) (Ioc 0 T) := IntegrableOn.congr_fun ((h0.mono_set hsub).bdd_mul
      (by fun_prop : Continuous fun t : ℝ ↦ rexp (r * t)).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hr)))
      (fun t _ ↦ hPointwiseFormula t) measurableSet_Ioc
  rw [← hunion]
  exact hShiftedLaplaceIntegrableInitial.union hShiftedLaplaceIntegrableTail

end ShuktaAnalysis.LaplaceContinuation
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology Set Nat
open ShuktaAnalysis.LaplaceContinuation

theorem integrableOn_laplace_mono_param {f : ℝ → ℝ} {σ σ' : ℝ} (hle : σ ≤ σ')
    (h : IntegrableOn (fun t : ℝ ↦ f t * rexp (-σ * t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ f t * rexp (-σ' * t)) (Ioi 0) := by
  refine Integrable.mono h ((h.1.mul (by fun_prop : Continuous fun t : ℝ ↦
    rexp ((σ - σ') * t)).aestronglyMeasurable).congr (ae_of_all _ fun t ↦ ?_)) ?_
  · simp only [Pi.mul_apply, mul_assoc, ← exp_add]
    ring
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by simp_all)) (norm_nonneg _)

/-- For an eventually nonnegative function, analytic continuation across the real axis extends its interval of Laplace integrability. -/
theorem landau_laplace_integrable_of_analytic {f : ℝ → ℝ} {F : ℂ → ℂ} {σ₀ σ₁ σ₂ t₀ : ℝ}
    (h₁₂ : σ₁ < σ₂)
    (hpos : ∀ t ≥ t₀, 0 ≤ f t)
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun t : ℝ ↦ f t * rexp (-σ * t)) (Ioi 0))
    (hF : ∀ σ : ℝ, σ₀ < σ → σ < σ₂ → AnalyticAt ℂ F σ)
    (hLaplaceRepresentation : ∀ σ : ℝ, σ₁ < σ → σ < σ₂ →
      F σ = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-(σ : ℂ) * t)) :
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
      IntegrableOn (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) :=
    fun τ hτ ↦ by exact_mod_cast Integrable.ofReal (𝕜 := ℂ) (hgt τ hτ)
  have hL := (differentiableOn_half_line_laplace hgint).analyticOnNhd (isOpen_re_gt_half_plane _)
  obtain ⟨η, hη, hB⟩ := (hF _ (by linarith) (by linarith : sInf S < σ₂)).exists_ball_analyticOnNhd
  obtain ⟨ρ, hρ, hρη, hρ2⟩ : ∃ ρ > 0, ρ ≤ η ∧ ρ ≤ σ₂ - sInf S :=
    ⟨_, lt_min hη (by linarith), min_le_left _ _, min_le_right _ _⟩
  set a := sInf S + ρ / 4 with ha
  set r := 3 * ρ / 8 with hr
  have haS : sInf S < a := by linarith
  have hFL : F =ᶠ[𝓝 (a : ℂ)] halfLineLaplace fun t ↦ (f t : ℂ) :=
    ((hF a (by linarith) (by linarith)).frequently_eq_iff_eventually_eq (hL a haS)).1
      (((Complex.continuous_ofReal.continuousWithinAt (s := {a}ᶜ)).tendsto_nhdsWithin fun _ h ↦ by simpa).frequently
        ((eventuallyEq_of_mem (Ioo_mem_nhds haS (by linarith)) (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun x hx ↦ (hF x (by grind) hx.2).restrictScalars.comp (Complex.ofRealCLM.analyticAt x))
      (fun x hx ↦ (hL x hx.1).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)) isPreconnected_Ioo
      (z₀ := (σ₁ + σ₂) / 2) ⟨by linarith, by linarith⟩
      (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun x hx ↦
        hLaplaceRepresentation x hx.1 hx.2))).filter_mono nhdsWithin_le_nhds).frequently)
  have hz : ((a - r : ℝ) : ℂ) ∈ Metric.ball (a : ℂ) (ρ / 2) :=
    Metric.mem_ball.2 ((Complex.isometry_ofReal.dist_eq _ _).trans_lt
      (by rw [Real.dist_eq, abs_lt]
          grind))
  have hT := Complex.hasSum_taylorSeries_on_ball (hB.mono (Metric.ball_subset_ball' (by
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_pos (by linarith : 0 < a - sInf S)]
    linarith))).differentiableOn hz
  have hM : ∀ n : ℕ, ∀ τ : ℝ, sInf S < τ → IntegrableOn
      (fun t : ℝ ↦ ((-(t : ℂ)) ^ n * (f t : ℂ)) * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := by
    intro n
    induction n with
    | zero => simp_all
    | succ n ih =>
      exact fun τ hτ ↦ (integrableOn_laplace_first_moment ih τ hτ).congr_fun (fun t _ ↦ by ring)
        measurableSet_Ioi
  linarith [csInf_le hbdd (laplace_integrable_of_moment_series (by linarith : 0 ≤ r) (le_max_right t₀ 0)
    (fun t ht ↦ hpos t ((le_max_left _ _).trans ht.le)) (fun n ↦ Integrable.mono (hM n a haS)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ n).aestronglyMeasurable.mul (hgt a haS).1)
      (ae_of_all _ fun t ↦ le_of_eq (by simp [norm_pow, Complex.norm_exp]
                                        ring)))
    (Complex.summable_ofReal.1 (hT.summable.congr fun n ↦ by
      rw [hFL.iteratedDeriv_eq n, iteratedDeriv_half_line_laplace n hgint haS, halfLineLaplace,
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
    ∃ C' : ℝ, ∀ᶠ t in atTop, c - G t ≤ C' * rexp (-δ * t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hPrimaryStepRepresentation
  choose! n hn hn' using hT
  obtain ⟨D, hD, hC⟩ : ∃ D ≥ 0, C ≤ D * (1 - rexp (-δ * h)) :=
    ⟨_, le_max_right _ 0, (div_le_iff₀ (sub_pos.2 (exp_lt_one_iff.2 (by nlinarith)))).1 (le_max_left _ _)⟩
  refine ⟨D, ?_⟩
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

/-- A complex valued smooth bump centered at zero equals one on the unit interval around zero and vanishes outside radius two. -/
noncomputable def fourierBump : ℝ → ℂ :=
  fun x ↦ ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℂ)

theorem contDiff_fourier_bump : ContDiff ℝ ∞ fourierBump :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem hasCompactSupport_fourier_bump : HasCompactSupport fourierBump :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

/-- Views the smooth compactly supported bump as a Schwartz function. -/
noncomputable def fourierBumpSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_fourier_bump.toSchwartzMap contDiff_fourier_bump

theorem continuous_fourier_bump : Continuous fourierBump ∧ Integrable fourierBump :=
  ⟨contDiff_fourier_bump.continuous, fourierBumpSchwartz.integrable⟩

/-- Applies the inverse Fourier transform to the bump in Schwartz space. -/
noncomputable def inverseFourierBumpSchwartz : 𝓢(ℝ, ℂ) := 𝓕⁻ fourierBumpSchwartz

/-- Takes the inverse Fourier transform of the compactly supported complex bump. -/
noncomputable def inverseFourierBump : ℝ → ℂ := 𝓕⁻ fourierBump

theorem inverse_fourier_bump_eq_schwartz : inverseFourierBump = ⇑inverseFourierBumpSchwartz :=
  (SchwartzMap.fourierInv_coe fourierBumpSchwartz).symm

/-- The inverse transform of the bump equals its integral against the positive sign Fourier exponential. -/
theorem inverse_fourier_bump_eq_integral (u : ℝ) :
    inverseFourierBump u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * fourierBump ξ := by
  simp [inverseFourierBump, fourierInv_eq']

theorem integrable_inverse_fourier_bump : Integrable inverseFourierBump :=
  inverse_fourier_bump_eq_schwartz ▸ inverseFourierBumpSchwartz.integrable

theorem integrable_inverse_bump_first_moment :
    Integrable (fun u : ℝ ↦ |u| * ‖inverseFourierBump u‖) := by
  rw [inverse_fourier_bump_eq_schwartz]
  simpa using inverseFourierBumpSchwartz.integrable_pow_mul volume 1

theorem integral_inverse_fourier_bump_eq_one : ∫ u : ℝ, inverseFourierBump u = 1 := by
  simpa [fourier_eq, inverseFourierBump, fourierBump, ContDiffBump.one_of_mem_closedBall] using
    congrFun (continuous_fourier_bump.1.fourier_fourierInv_eq continuous_fourier_bump.2 (𝓕 fourierBumpSchwartz).integrable) 0

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem abs_le_at_zero_add_lipschitz_mul (hG : LipschitzOnWith L G (Ici 0)) {t} (ht : 0 ≤ t) :
    |G t| ≤ |G 0| + L * t := by
  have := hG.dist_le_mul t ht 0 le_rfl
  rw [Real.dist_0_eq_abs, abs_of_nonneg ht, Real.dist_eq] at this
  grind

theorem integrableOn_lipschitz_mul_cexp {G : ℝ → ℝ} {L : NNReal}
    (hG : LipschitzOnWith L G (Ici 0)) {s} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (G t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
  refine LaplaceTails.integrableOn_of_affine_exp_bound (A := |G 0|) (B := L) hs L.2
    (((Complex.continuous_ofReal.comp_continuousOn (hG.continuousOn.mono Ioi_subset_Ici_self)).mul
      (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) fun t ht ↦ ?_
  simpa [Complex.norm_exp] using mul_le_mul_of_nonneg_right (abs_le_at_zero_add_lipschitz_mul hG ht.le) (exp_pos (-s.re * t)).le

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
    ∫ u : ℝ, dampedPositiveAxis G σ (T - u) * inverseFourierBump u =
      ∫ ξ : ℝ, fourierBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I) := by
  have hg := (integrable_damped_positive_axis hG hσ).comp_sub_left T
  have := continuous_fourier_bump.1
  simp_rw [inverse_fourier_bump_eq_integral, ← integral_const_mul]
  rw [integral_integral_swap ((hg.norm.mul_prod continuous_fourier_bump.2.norm).mono'
    (hg.aestronglyMeasurable.comp_fst.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun z ↦ by simp [Function.uncurry, Complex.norm_exp]))]
  congr 1 with ξ
  rw [hLaplaceRepresentation _ (by simp_all), ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine (integral_sub_left_eq_self _ volume T).symm.trans (congr_arg _ (funext fun u ↦ ?_))
  simp [dampedPositiveAxis, indicator]
  · push_cast
    ring_nf
    simp [Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
    ring_nf

theorem norm_damped_positive_axis_le (hG : LipschitzOnWith L G (Ici 0)) {σ : ℝ} (hσ : 0 ≤ σ)
    (T u : ℝ) : ‖dampedPositiveAxis G σ (T - u) * inverseFourierBump u‖ ≤
      (|G 0| + L * |T|) * ‖inverseFourierBump u‖ + L * (|u| * ‖inverseFourierBump u‖) := by
  have h : ‖dampedPositiveAxis G σ (T - u)‖ ≤ |G 0| + L * |T - u| := by
    by_cases ht : u < T
    · simp [dampedPositiveAxis, ht, Complex.norm_exp, abs_of_pos (sub_pos.2 ht)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 (by nlinarith))).trans
        (abs_le_at_zero_add_lipschitz_mul hG (sub_pos.2 ht).le)
    · simp [dampedPositiveAxis, ht]
      positivity
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left (abs_sub T u) L.coe_nonneg, norm_nonneg (inverseFourierBump u)]

/-- The damped bump convolution tends to the undamped convolution as the damping parameter decreases to zero. -/
theorem tendsto_damped_bump_convolution_zero (hG : LipschitzOnWith L G (Ici 0))
    (T : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ u : ℝ, dampedPositiveAxis G σ (T - u) * inverseFourierBump u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, dampedPositiveAxis G 0 (T - u) * inverseFourierBump u)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ((integrable_damped_positive_axis hG hσ).comp_sub_left
      T).aestronglyMeasurable.mul integrable_inverse_fourier_bump.aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun σ hσ ↦ .of_forall (norm_damped_positive_axis_le hG (le_of_lt hσ) T))
    ((integrable_inverse_fourier_bump.norm.const_mul _).add
      (integrable_inverse_bump_first_moment.const_mul _))
    (.of_forall fun u ↦ Tendsto.mul_const _ (Tendsto.mono_left (Continuous.tendsto (by
      unfold dampedPositiveAxis indicator
      split_ifs <;> fun_prop) 0) nhdsWithin_le_nhds))

/-- The Fourier integral over a positive Laplace vertical line tends to the imaginary axis integral as the real part tends to zero. -/
theorem tendsto_bump_laplace_integral_boundary (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re}) (T : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ ξ : ℝ, fourierBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, fourierBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I))) := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod hasCompactSupport_fourier_bump).image
    (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (z.1 : ℂ) + 2 * π * z.2 * Complex.I)).exists_bound_of_continuousOn
    (hF.mono (by rintro _ ⟨z, hz, rfl⟩
                 simpa using hz.1.1))
  refine tendsto_integral_filter_of_dominated_convergence _
    (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ((continuous_fourier_bump.1.mul (by fun_prop)).mul
      (hF.comp_continuous (by fun_prop) fun ξ ↦ by simpa using le_of_lt hσ)).aestronglyMeasurable)
    ?_ (continuous_fourier_bump.2.norm.const_mul B) (.of_forall fun ξ ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with σ hσ
    refine .of_forall fun ξ ↦ ?_
    by_cases hξ : ξ ∈ tsupport fourierBump
    · simpa [Complex.norm_exp, mul_comm B] using mul_le_mul_of_nonneg_left
        (hB _ ⟨(σ, ξ), ⟨⟨le_of_lt hσ.1, le_of_lt hσ.2⟩, hξ⟩, rfl⟩) (norm_nonneg (fourierBump ξ))
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  · exact Tendsto.const_mul _ ((hF _ (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun σ hσ ↦ by simpa using le_of_lt hσ⟩))

/-- The Fourier integral of the compactly supported bump times the imaginary axis restriction tends to zero at infinity. -/
theorem tendsto_bump_fourier_integral_zero (F : ℂ → ℂ) :
    Tendsto (fun T : ℝ ↦ ∫ ξ : ℝ, fourierBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
      F (2 * π * ξ * Complex.I)) atTop (𝓝 0) := by
  refine ((Real.tendsto_integral_exp_smul_cocompact
    (fun ξ : ℝ ↦ fourierBump ξ * F (2 * π * ξ * Complex.I))).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).congr fun T ↦ ?_
  simp 
  congr 1
  funext ξ
  rw [Circle.smul_def, fourierChar_apply, smul_eq_mul]
  push_cast
  ring_nf

/-- Integrates the absolute argument times the norm of the inverse Fourier bump. -/
noncomputable def inverseBumpFirstMoment : ℝ := ∫ u : ℝ, |u| * ‖inverseFourierBump u‖

theorem aestronglyMeasurable_damped_axis_shift (hG : LipschitzOnWith L G (Ici 0))
    (T : ℝ) : AEStronglyMeasurable (fun u : ℝ ↦ dampedPositiveAxis G 0 (T - u)) volume := by
  have : (fun u : ℝ ↦ dampedPositiveAxis G 0 (T - u)) = indicator (Iio T) fun u ↦ (G (T - u) : ℂ) := by
    ext
    simp [dampedPositiveAxis, indicator]
  rw [this, aestronglyMeasurable_indicator_iff measurableSet_Iio]
  exact (Complex.continuous_ofReal.comp_continuousOn (hG.continuousOn.comp (by fun_prop)
    fun u hu ↦ sub_nonneg.2 (le_of_lt hu))).aestronglyMeasurable measurableSet_Iio

/-- The convolution error is bounded by the Lipschitz constant times the first bump moment plus a boundary tail. -/
theorem norm_sub_bump_convolution_le (hG : LipschitzOnWith L G (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) :
    ‖(G T : ℂ) - ∫ u : ℝ, dampedPositiveAxis G 0 (T - u) * inverseFourierBump u‖ ≤
      L * inverseBumpFirstMoment + (|G 0| + L * T) * ∫ u in Ici T, ‖inverseFourierBump u‖ := by
  have hk := integrable_inverse_fourier_bump
  have h1 := integrable_inverse_bump_first_moment.const_mul (L : ℝ)
  have h2 := (hk.norm.indicator (s := Ici T) measurableSet_Ici).const_mul (|G 0| + L * T)
  rw [← mul_one (G T : ℂ), ← integral_inverse_fourier_bump_eq_one, ← integral_const_mul,
    ← integral_sub (hk.const_mul _) (((hk.norm.const_mul _).add
      (integrable_inverse_bump_first_moment.const_mul _)).mono'
      (by exact (aestronglyMeasurable_damped_axis_shift hG T).mul hk.aestronglyMeasurable)
      (.of_forall (norm_damped_positive_axis_le hG le_rfl T)))]
  refine (norm_integral_le_of_norm_le (h1.add h2) (.of_forall fun u ↦ ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul]
    by_cases hu : u < T
    · simpa [dampedPositiveAxis, hu, ← Complex.ofReal_sub, Real.dist_eq, mul_assoc]
        using mul_le_mul_of_nonneg_right (hG.dist_le_mul T hT (T - u) (sub_nonneg.2 hu.le))
          (norm_nonneg (inverseFourierBump u))
    · simp [dampedPositiveAxis, not_lt.1 hu]
      nlinarith [mul_le_mul_of_nonneg_right (abs_le_at_zero_add_lipschitz_mul hG hT)
        (norm_nonneg (inverseFourierBump u)), (by positivity : (0 : ℝ) ≤ L * (|u| * ‖inverseFourierBump u‖))]
  · rw [integral_add' h1 h2, integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ici,
      inverseBumpFirstMoment]

/-- An affine function times the tail integral of the inverse bump norm tends to zero. -/
theorem tendsto_affine_mul_inverse_bump_tail (a b : ℝ) :
    Tendsto (fun T : ℝ ↦ (a + b * T) * ∫ u in Ici T, ‖inverseFourierBump u‖) atTop (𝓝 0) := by
  have hm := integrable_inverse_bump_first_moment
  have htail : Tendsto (fun T : ℝ ↦ ∫ u in Ici T, |u| * ‖inverseFourierBump u‖) atTop (𝓝 0) := by
    simpa [integral_indicator measurableSet_Ici] using tendsto_integral_filter_of_dominated_convergence
      (F := fun T u ↦ indicator (Ici T) (fun u ↦ |u| * ‖inverseFourierBump u‖) u) (f := 0) _
      (.of_forall fun T ↦ (hm.indicator measurableSet_Ici).aestronglyMeasurable)
      (.of_forall fun T ↦ .of_forall fun u ↦ norm_indicator_le_norm_self _ _) hm.norm
      (.of_forall fun u ↦ tendsto_const_nhds.congr' ((eventually_gt_atTop u).mono fun T hT ↦
        (indicator_of_notMem (not_le.2 hT) _).symm))
  refine squeeze_zero_norm' ?_ (by simpa using htail.const_mul (|a| + |b|))
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hI : 0 ≤ ∫ u in Ici T, ‖inverseFourierBump u‖ := by positivity
  have : T * ∫ u in Ici T, ‖inverseFourierBump u‖ ≤ ∫ u in Ici T, |u| * ‖inverseFourierBump u‖ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrable_inverse_fourier_bump.norm.integrableOn.const_mul T)
      hm.integrableOn measurableSet_Ici fun u hu ↦
        mul_le_mul_of_nonneg_right (le_trans hu (le_abs_self u)) (norm_nonneg _)
  have hab : |a + b * T| ≤ (|a| + |b|) * T := by
    have := abs_add_le a (b * T)
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at this
    nlinarith [abs_nonneg a]
  rw [norm_eq_abs, abs_mul, abs_of_nonneg hI]
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ |a| + |b|)]

/-- The function is eventually bounded in absolute value by its Lipschitz constant times the first bump moment plus any positive margin. -/
theorem eventually_abs_le_bump_moment_add (hG : LipschitzOnWith L G (Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hLaplaceRepresentation : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, |G T| ≤ L * inverseBumpFirstMoment + ε := by
  filter_upwards [eventually_ge_atTop 0, (tendsto_zero_iff_norm_tendsto_zero.1
    (tendsto_bump_fourier_integral_zero F)).eventually (eventually_lt_nhds (half_pos hε)),
    (tendsto_affine_mul_inverse_bump_tail |G 0| L).eventually (eventually_lt_nhds (half_pos hε))]
    with T hT h1 h2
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

theorem integral_cexp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) = 1 / s := by
  rw [integral_exp_mul_complex_Ioi (a := -s) (by simp_all) 0]
  simp

theorem integral_cexp_mul_real_exp {a : ℝ} {s} (hs : 0 < s.re + a) :
    ∫ t in Ioi (0 : ℝ), (rexp (-a * t) : ℂ) * Complex.exp (-s * t) = 1 / (s + a) := by
  rw [← integral_cexp_neg_mul_Ioi (by simp_all)]
  congr 1
  ext t
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  ring

theorem integrableOn_cexp_mul_real_exp {a : ℝ} {s} (hs : 0 < s.re + a) :
    IntegrableOn (fun t : ℝ ↦ (rexp (-a * t) : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
  simp_rw [Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  simp_rw [← add_mul]
  exact integrableOn_exp_mul_complex_Ioi (by simp
                                             linarith) 0

open Real MeasureTheory Filter Topology

theorem exists_lipschitzOn_prime_discrep :
    ∃ L : NNReal, LipschitzOnWith L integratedPrimeDiscrepancy (Ici 0) := by
  rw [← integrated_weighted_discrep_one_eq]
  exact exists_lipschitzOn_weighted_discrep (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) zero_le_one le_rfl

/-- The Laplace transform of the integrated prime discrepancy is expressed in terms of the shifted logarithmic prime Dirichlet series. -/
theorem laplace_prime_discrep_eq_dirichlet {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (integratedPrimeDiscrepancy t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [← integrated_weighted_discrep_one_eq]
  simpa using laplace_weighted_discrep_eq_dirichlet (a := fun _ ↦ 1) (α := 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl) hs

open Set

/-- Removes the simple pole and the higher prime power remainder from the negative zeta logarithmic derivative, using its regular value at one. -/
noncomputable def regularizedPrimeLogSeries (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

/-- Forms the normalized shifted prime series remainder that appears in the integrated discrepancy transform. -/
noncomputable def primeDiscrepancyLaplaceNumerator (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (regularizedPrimeLogSeries h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem analyticAt_regular_prime_series_off_one (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    {w} (hw1 : w ≠ 1) (hRealPartFormula : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (regularizedPrimeLogSeries h R) w := by
  have hEventuallyLocal : (fun z : ℂ ↦ -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      =ᶠ[𝓝 w] regularizedPrimeLogSeries h R := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z hCriticalValueCondition
    grind [regularizedPrimeLogSeries]
  refine AnalyticAt.congr ?_ hEventuallyLocal
  have h1 := analyticAt_zeta_log_deriv hw1 hz
  exact (h1.neg.sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1))).sub (hh w hRealPartFormula)

theorem analyticAt_regular_prime_series_one (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w) :
    AnalyticAt ℂ (regularizedPrimeLogSeries h R) 1 := by
  have hEventuallyLocal : (fun w : ℂ ↦ R w - h w) =ᶠ[𝓝 1] regularizedPrimeLogSeries h R := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hR', self_mem_nhdsWithin] with w hw hw1
      grind [regularizedPrimeLogSeries]
    simp [regularizedPrimeLogSeries]
  exact (hR.sub (hh 1 (by norm_num))).congr hEventuallyLocal

theorem analyticAt_regular_prime_log_series (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (hRealPartFormula : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (regularizedPrimeLogSeries h R) w := by
  by_cases hw1 : w = 1
  · subst hw1
    exact analyticAt_regular_prime_series_one hh hR hR'
  · exact analyticAt_regular_prime_series_off_one hh hw1 hRealPartFormula hz

theorem prime_log_series_eq_pole_add_regular
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {w} (hw : 1 < w.re) :
    ∑' p : Nat.Primes, (log p : ℂ) * (p : ℂ) ^ (-w) = 1 / (w - 1) + regularizedPrimeLogSeries h R w := by
  have hw1 : w ≠ 1 := by
    aesop
  simp only [regularizedPrimeLogSeries, hw1]
  grind

theorem analyticAt_prime_discrep_numerator (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hRealPartFormula : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (primeDiscrepancyLaplaceNumerator h R) s := by
  have hs1 : (s + 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h0 ↦ ?_
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hQ :=
    AnalyticAt.comp (g := regularizedPrimeLogSeries h R) (f := fun z : ℂ ↦ z + 1) (x := s)
      (analyticAt_regular_prime_log_series hh hR hR' (by
    simp only [Complex.add_re, Complex.one_re]
    linarith) hz) (analyticAt_id.add analyticAt_const)
  exact ((hQ.sub analyticAt_id).sub analyticAt_const).div
    ((analyticAt_id.add analyticAt_const).pow 2) hs1

end ShuktaAnalysis
end
end
