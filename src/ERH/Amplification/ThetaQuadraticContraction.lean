module

public import Mathlib
public import ERH.PrimeEstimate.QuarticPrimeDiscrepancy

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.IndicatorScaleEstimates

open Real

/-- The indicator modulus hypotheses bound the exponent, digit order, prime scale logarithm and upper endpoint logarithm by the time parameter. -/
theorem indicator_parameters_of_modulus_bounds {C n : ℕ} {S T hi : ℝ} {Y q : ℕ} (hC : 1 ≤ C) (hS : 100 ≤ S) (hhi : 1 ≤ hi)
    (hn : 1 ≤ n) (hDigitCountMulLogYLe : n * log (2 * Y) ≤ T) (hY : (hi * S) ^ C ≤ Y) (hq : (Y : ℝ) ^ n * (hi * S) ^ C ≤ q)
    (hScaledIntegral : (q : ℝ) ≤ exp T) :
    (C : ℝ) ≤ T ∧ (n : ℝ) ≤ T ∧ log (2 * Y) ≤ T ∧ 100 ≤ (Y : ℝ) ∧ log hi ≤ T := by
  grw [← Bound.le_self_pow_of_pos (by bound) hC] at hY
  have := exp_one_lt_three
  have : 1 ≤ log (2 * Y) := by
    rw [le_log_iff_exp_le (by nlinarith)]
    nlinarith
  rify at hn
  grw [show hi ≤ 2 * Y by nlinarith, ← exp_le_exp, ← mul_one (C : ℝ),
    exp_nat_mul, ← hScaledIntegral, ← hq, ← one_le_pow₀ (by nlinarith), one_mul]
  and_intros
  gcongr
  all_goals nlinarith

/-- A sufficiently narrow relative prime interval bounds its prime powers by three times the corresponding powers of its base. -/
theorem prime_pow_le_of_relative_width {P Y ζ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hY : 0 ≤ Y) (hζ : 0 ≤ ζ) (hOrderMulWidthLeOne : n * ζ ≤ 1)
    (hP0 : 0 ≤ P) (hP : P ≤ Y * (1 + ζ)) : P ≤ 2 * Y ∧ P ^ n ≤ 3 * Y ^ n := by
  rify at hn
  constructor
  nlinarith
  grw [hP, mul_pow, add_comm, add_one_le_exp, ← exp_nat_mul,
    hOrderMulWidthLeOne, exp_one_lt_three, mul_comm]

/-- The auxiliary scale and growth parameter satisfy the polynomial and logarithmic bounds needed for interval indicators. -/
theorem indicator_auxiliary_scale_bounds {c C : ℕ} {S T hi} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C) (hT : 100 ≤ T)
    (hExponentLeT : (C : ℝ) ≤ T) (hTS : T ^ C ≤ S) (hhi : 1 ≤ hi) (hLogHiLeT : log hi ≤ T) (hS : 100 ≤ S) :
    100 ≤ T ^ 24 ∧ (T ^ 24) ^ 50 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 ∧
      log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ T ^ 24 ∧
      ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ^ 1000 ≤ (hi * S) ^ C ∧ T ^ 24 ≤ S ∧
      log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ T ^ 2 ∧ log (T ^ 24) ≤ T ^ 2 ∧
      12 * (T ^ 24) ^ 20 ≤ (hi * S) ^ C := by
  grw [← hTS]
  simp (disch := positivity) [log_mul, mul_pow, ← pow_mul]
  grw [hLogHiLeT, log_le_self (by positivity), ← show T ^ 2 ≤ T ^ 24 by bound]
  and_intros
  -- Absorb the factor 12 in the last inequality into one more power of T.
  rotate_right
  grw [← hhi, one_pow, one_mul, show 12 ≤ T by linarith, ← pow_succ']
  -- Cancel the common powers in the profile height bound.
  rotate_left 2
  ring_nf
  field_simp
  bound
  any_goals gcongr
  all_goals
    rify at *
    nlinarith

open Nat

/-- The explicit iteration count and cutoff satisfy the order, profile height and step size requirements for the theta window. -/
theorem theta_window_iteration_parameters {T} {j : ℕ} (hT : 100 ≤ T) (hHalfDimensionBudget : (j : ℝ) ≤ T) :
    ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) ≤ T ^ 5 ∧ 2 ≤ ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ ∧
      (((2 * ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ + 5 : ℕ)) : ℝ) ≤ T ^ 10 ∧
      j ≤ 2 * ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ + 5 ∧
      20 / (1 / (12 * T ^ 3)) * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) / 4 ≤ T ^ 24 ∧
      1 / (2 * (⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ : ℝ)) ≤
        1 / (12 * T ^ 3) / (50 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ)) := by
  have : 10000 ≤ T ^ 2 := by nlinarith
  rify
  grw [← le_ceil, ceil_lt_add_one (by positivity)]
  field_simp
  grw [show _ ^ 3 ≤ T ^ 5 by
      grw [hHalfDimensionBudget]
      nlinarith [show T ≤ T ^ 3 by bound],
    ← cast_nonneg]
  field_simp
  and_intros
  all_goals nlinarith [show T ≤ T ^ 8 by bound]

/-- The enlarged auxiliary modulus has logarithm at most the twelfth power of the time parameter. -/
theorem log_enlarged_modulus_le_pow_twelve {T} {Y q n' : ℕ} (hT : 100 ≤ T) (hScaledIntegral : (q : ℝ) ≤ exp T)
    (hY : 1 ≤ (Y : ℝ)) (hSecondCoordinateControl : Real.log (2 * Y) ≤ T) (hn' : (n' : ℝ) ≤ T ^ 10) :
    log ((max q (8 * (2 * Y) ^ n') * ⌈T ^ 24⌉₊ ^ 20 * ⌈T ^ 24⌉₊ ^ 40 : ℕ) : ℝ) ≤ T ^ 12 := by
  have := add_one_le_exp T
  push_cast
  grw [log_le_iff_le_exp (by positivity), hScaledIntegral, show 8 ≤ exp T by linarith,
    le_exp_of_log_le hSecondCoordinateControl, max_eq_right (by bound), mul_assoc, ← pow_add,
    ceil_lt_add_one (by positivity), ← one_pow 24,
    pow_add_pow_le (by positivity) zero_le_one (by decide), this]
  simp [← exp_nat_mul, ← exp_add]
  nlinarith [show T ^ 2 ≤ T ^ 11 by bound]

theorem combined_cost_and_error_bounds {c C} {T hi} {N j : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hhi : 1 ≤ hi) (hN : (N : ℝ) ≤ T ^ 5) (hHalfDimensionBudget : (j : ℝ) ≤ T) :
    (4 + 40 / (1 / (12 * T ^ 3))) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
        (hi * (T ^ 24) ^ (c + 20)) ^ 3 ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
        hi * T ^ C ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (10 * N / T ^ 24) + 40 / T ^ 24 ≤ 1 ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (10 * N / T ^ 24) + 40 / T ^ 24 + Real.sqrt (3 * j * (1 / (12 * T ^ 3))) ≤
        T⁻¹ := by
  -- With 6 + 5 + 48 + 661 = 720, both cost terms have a common factor of T ^ 720.
  grw [show 4 + _ ≤ T ^ 6 by nlinarith [pow_le_pow_left₀ (by norm_num) hT 3], hN,
    show T ^ 12 ≤ T ^ 661 by
      gcongr
      all_goals linarith,
    show _ + _ ≤ hi * T ^ (26 * c + 721) by
      ring_nf
      field_simp
      nlinarith [show 1 ≤ T ^ (c * 26) * hi by bound],
    mul_pow, ← pow_mul, ← pow_mul,
    show _ + _ ≤ T⁻¹ / 2 by
      field_simp
      nlinarith [show T ≤ T ^ 12 by bound],
    ← le_sub_iff_add_le', sqrt_le_iff]
  and_intros
  any_goals gcongr
  bound
  any_goals grind
  all_goals
    field_simp
    linarith

private theorem ceil_mul_ceil_bounds {lo hi P : ℝ} (hlo : 0 < lo) (h : lo ≤ hi) (hP : 1 ≤ P) :
    let x := hi / lo
    let N := (⌈x⌉₊ : ℝ) * ⌈P⌉₊
    P ≤ N ∧ x ≤ N ∧ N ≤ 4 * x * P ∧ lo * N ≤ 4 * hi * P := by
  intro x N
  have hx := (one_le_div hlo).2 h
  have := ceil_lt_add_one (zero_le_one.trans hx)
  have := ceil_lt_add_one (zero_le_one.trans hP)
  have := le_ceil x
  have := le_ceil P
  have h4 : N ≤ 4 * x * P := by nlinarith
  refine ⟨by nlinarith, by nlinarith, h4, (le_div_iff₀' hlo).1 ?_⟩
  grind

/-- The chosen multiple of a ceiling ratio satisfies upper and lower count bounds and a lower bound on the resulting step. -/
theorem ceil_ratio_multiple_bounds {c} {T lo hi lam} (hT : 100 ≤ T) (hlo : 0 < lo) (hWindowLowerEndpointLe : lo ≤ lam)
    (hConstructionWitness : lam ≤ 8 * T ^ 5 * hi) :
    (T ^ 24) ^ c ≤ ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ∧
      ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo / (4 * (T ^ 24) ^ c) ≤ lam / ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) := by
  have hP : 1 ≤ (T ^ 24) ^ c := by bound
  obtain ⟨h1, -, h3, h4⟩ := ceil_mul_ceil_bounds hlo hWindowLowerEndpointLe hP
  have hh : 0 < hi := by nlinarith [pow_pos (by linarith : 0 < T) 5]
  have h5 := div_le_div_of_nonneg_right hConstructionWitness hlo.le
  push_cast
  refine ⟨h1, ?_, (div_le_div_iff₀ (by positivity) (by linarith)).2 (by linarith)⟩
  grw [h3, h5, show T ^ 5 ≤ T ^ 24 by bound, pow_succ _ c]
  ring_nf
  bound

/-- The explicit lower cutoff count gives the required endpoint separation, count bounds and upper bound on its scaled step. -/
theorem lower_cutoff_count_bounds {c} {T lo hi} (hT : 100 ≤ T) (hlo : 0 < lo) (hlh : lo < hi) :
    8 * hi / lo + 1 ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      (T ^ 24) ^ c ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo ≤ 2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ)) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) *
          (2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ))) ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
  have hP : 1 ≤ (T ^ 24) ^ c := by bound
  obtain ⟨h1, h2, h3, h4⟩ := ceil_mul_ceil_bounds hlo hlh.le hP
  have h6 : 1 ≤ T ^ 24 := by bound
  have hhi := hlo.trans hlh
  push_cast
  rw [mul_div_assoc, pow_succ _ c, mul_assoc (8 : ℝ)]
  set A := (⌈hi / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊
  have h5 : 2 ≤ 8 * A + 1 := by linarith
  refine ⟨by linarith, by linarith, by nlinarith, by field_simp
                                                     nlinarith, ?_⟩
  rw [mul_left_comm, mul_one_sub, mul_one_div_cancel (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ hi * (T ^ 24) ^ c)]

/-- The interval ratio and count bounds control the step from below and the relevant powers of the window scale from above. -/
theorem window_scale_powers_of_ratio_bounds {c C : ℕ} {S T lo hi lam : ℝ} {Y k : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hTS : T ^ 24 ≤ S) (hlo : 1 ≤ lo) (hlh : lo < hi) (hX : (S * hi / lo) ^ C ≤ lo)
    (hY : (hi * S) ^ C ≤ Y) (hConstructionWitness : 0 < lam) (hk : (k : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
    (ht : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (hLambdaLeScaledHi : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
    ((k : ℝ) * T ^ 24) ^ c ≤ lam / k ∧ lam ^ c ≤ Y ∧ lam ≤ hi * (T ^ 24) ^ (c + 2) := by
  rw [mul_div_assoc] at hX
  have hh : 1 ≤ hi := by linarith
  set a := T ^ 24
  set x := hi / lo
  set z := S * x
  have hx := (one_le_div (by linarith)).2 hlh.le
  have ha : 100 ≤ a := hT.trans (le_self_pow₀ (by linarith) (by decide))
  have haz : a ≤ z := by nlinarith
  have hz : 0 ≤ z := by linarith
  have hS : 0 ≤ S := by linarith
  have hl : lam ≤ hi * a ^ (c + 2) := by
    grw [hLambdaLeScaledHi, show 66 ≤ a by linarith, pow_succ _ (c + 1)]
    linarith
  have hka : (k : ℝ) * a ≤ z ^ (c + 3) := by
    grw [hk, show 40 * x ≤ z by nlinarith, haz, haz]
    ring_nf
    rfl
  have h4 : 4 * a ^ c ≤ z ^ (c + 1) := by
    rw [pow_succ' z]
    bound
  refine ⟨?_, ?_, hl⟩
  · refine le_trans ?_ ht
    rw [le_div_iff₀ (by positivity)]
    grw [hka, h4, ← pow_mul, ← pow_add, ← hX]
    gcongr <;> nlinarith
  · grw [hl, hTS, show hi ≤ hi ^ (c + 2) by bound, ← mul_pow, ← pow_mul, ← hY]
    bound

end ShuktaAnalysis.IndicatorScaleEstimates
namespace ShuktaAnalysis.StepBoxUnion

open ShuktaAnalysis.AdjacentProfileAveraging

theorem theta_series_max_zero γ e om : thetaSeries (max γ 0) e om = thetaSeries γ e om := by
  funext i
  simp [thetaSeries, backwardAverageProfile, finPredSaturating]

theorem geometric_iteration_nonneg γ e N : 0 ≤ geometricIteration γ e N :=
  theta_iterate_nonneg γ e N

theorem theta_iterate_monotone_gamma e N : Monotone fun γ : ℝ ↦ geometricIteration γ e N := fun γ γ' h ↦ by
  induction N <;> simp only [SupportShiftBounds.theta_iterate_zero, SupportShiftBounds.theta_iterate_succ]
  · rfl
  · exact QuadraticBarrier.theta_series_mono_input (max_le_max_right _ h) (by assumption)

theorem theta_iterate_eq_zero_of_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 :=
  theta_iterate_eq_zero_of_shift_nonpos hγ he N

theorem theta_iterate_zero_error_scale {τ} (hτ : 0 < τ) γ e N : geometricIteration (τ * γ) (τ * e) N = τ • geometricIteration γ e N := by
  have hs : Function.Semiconj (τ • ·) (thetaSeries γ e) (thetaSeries (τ * γ) (τ * e)) := fun p ↦ by
    have hm (x : ℝ) : max (τ * x) 0 = τ * max x 0 := by
      rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
    funext i
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, hm, ← mul_add, mul_div_assoc, ← mul_sub, ← mul_ite]
  simpa [geometricIteration] using (hs.iterate_right N (0 : ℕ → ℝ)).symm

theorem theta_iterate_antitone_index γ e N : Antitone (geometricIteration γ e N) := by
  induction N with
  | zero => exact antitone_const
  | succ N ih =>
    rw [SupportShiftBounds.theta_iterate_succ]
    refine antitone_nat_of_succ_le fun i ↦ ?_
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating]
    bound

theorem continuous_theta_iterate_gamma e N i : Continuous fun γ : ℝ ↦ geometricIteration γ e N i := by
  induction N generalizing i <;>
    simp [SupportShiftBounds.theta_iterate_zero, SupportShiftBounds.theta_iterate_succ, thetaSeries,
      backwardAverageProfile, forwardAverageProfile, finPredSaturating, continuous_const]
  split_ifs <;> fun_prop

/-- The natural cutoff is the floor of the input divided by four times the step plus one half. -/
def cutoffIndex (γ e : ℝ) := ⌊γ / (4 * e) + 1 / 2⌋₊

/-- The fractional part of the shifted ratio of the input to four times the step determines the interpolation weight. -/
def cutoffFraction (γ e : ℝ) := Int.fract (γ / (4 * e) + 1 / 2)

/-- The profile is a scaled square of the positive distance between the cutoff and the successor index. -/
def truncatedQuadraticProfile (e : ℝ) (b i : ℕ) := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

/-- The candidate fixed profile linearly interpolates two consecutive truncated quadratic profiles using the fractional cutoff. -/
def interpolatedFixedProfile (γ e : ℝ) (i : ℕ) :=
  (1 - cutoffFraction γ e) * truncatedQuadraticProfile e (cutoffIndex γ e) i + cutoffFraction γ e * truncatedQuadraticProfile e (cutoffIndex γ e + 1) i

open Int in
theorem gamma_eq_of_cutoff_parts {γ e} (hγ : 0 ≤ γ) (he : 0 < e) :
    0 ≤ cutoffFraction γ e ∧ cutoffFraction γ e < 1 ∧
      γ = 4 * e * ((cutoffIndex γ e : ℝ) + cutoffFraction γ e) - 2 * e := by
  refine ⟨fract_nonneg _, fract_lt_one _, ?_⟩
  rw [cutoffIndex, cutoffFraction, natCast_floor_eq_intCast_floor (by positivity), floor_add_fract]
  grind

theorem fixed_profile_zero_of_cutoff_le {γ e i} (hi : cutoffIndex γ e ≤ i) : interpolatedFixedProfile γ e i = 0 := by
  rify at hi
  grind [interpolatedFixedProfile, truncatedQuadraticProfile]

theorem fixed_profile_at_offset {γ e} j s (h : cutoffIndex γ e = j + s + 1) :
    interpolatedFixedProfile γ e j =
      2 * e * ((s : ℝ) ^ 2 + cutoffFraction γ e * (2 * s + 1)) := by
  simp [interpolatedFixedProfile, truncatedQuadraticProfile, h]
  grind

/-- The interpolated quadratic profile is a fixed point of the theta update for nonnegative input and positive step size. -/
theorem theta_series_interpolated_fixed {γ e} (hγ : 0 ≤ γ) (he : 0 < e) :
    thetaSeries γ e (interpolatedFixedProfile γ e) = interpolatedFixedProfile γ e := by
  funext i
  obtain ⟨hy0, hy1, hg⟩ := gamma_eq_of_cutoff_parts hγ he
  have := mul_lt_mul_of_pos_left hy1 he
  have key (t : ℕ) : 0 ≤ e * (t + 1) * (t + 2 * cutoffFraction γ e) := by positivity
  unfold thetaSeries backwardAverageProfile forwardAverageProfile
  rcases le_or_gt (cutoffIndex γ e) i with hib | hib
  · have hP : finPredSaturating γ (interpolatedFixedProfile γ e) i ≤ 2 * e * cutoffFraction γ e := by
      rcases i with _ | k
      · simp [show cutoffIndex γ e = 0 by omega] at hg
        grind [finPredSaturating, = fixed_profile_zero_of_cutoff_le]
      · simp [finPredSaturating]
        by_cases hk : cutoffIndex γ e ≤ k
        · rw [fixed_profile_zero_of_cutoff_le hk]
          positivity
        · rw [fixed_profile_at_offset k 0 (by omega)]
          simp
    grind [= fixed_profile_zero_of_cutoff_le]
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hib
    have hQ : finPredSaturating γ (interpolatedFixedProfile γ e) i =
        2 * e * (((s : ℝ) + 1) ^ 2 + cutoffFraction γ e * (2 * s + 3)) := by
      rcases i with _ | k
      · simp [hs] at hg
        simp [finPredSaturating, max_eq_left hγ, fixed_profile_at_offset _ _ hs]
        linarith
      · rw [SupportShiftBounds.support_shift_at_succ, fixed_profile_at_offset k (s + 1) (by omega)]
        grind
    have := key s
    rw [hQ, fixed_profile_at_offset _ _ hs]
    rcases s with _ | t
    · grind [= fixed_profile_zero_of_cutoff_le]
    · have := key t
      rw [fixed_profile_at_offset (i + 1) t (by omega)]
      grind

/-- The squared positive parts at the half-shifted and unshifted indices bound the scaled interpolated fixed profile. -/
theorem scaled_fixed_profile_le_sq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * interpolatedFixedProfile γ e i ∧
      8 * e * interpolatedFixedProfile γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hf0, hf1, hg⟩ := gamma_eq_of_cutoff_parts hγ he
  set f := cutoffFraction γ e with hf
  rcases le_or_gt (cutoffIndex γ e) i with hib | hib
  · rw [fixed_profile_zero_of_cutoff_le hib, mul_zero]
    rify at hib
    rw [max_eq_right (by nlinarith)]
    simp
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hib
    simp [hs] at hg
    rw [fixed_profile_at_offset _ _ hs, ← hf,
      show γ - 4 * e * (i + 1 / 2) = 4 * e * (s + f) by linarith,
      show γ - 4 * e * i = 4 * e * (s + f + 1 / 2) by linarith,
      max_eq_left (by positivity), max_eq_left (by positivity)]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg e) (mul_nonneg hf0 (sub_nonneg.2 hf1.le))]
    · nlinarith [mul_nonneg (sq_nonneg e) (by positivity : 0 ≤ (s : ℝ) + f ^ 2 + 1 / 4)]

/-- Every finite theta iterate lies below the interpolated fixed profile for nonnegative input and positive step size. -/
theorem theta_iterate_le_fixed_profile {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) N : geometricIteration γ e N ≤ interpolatedFixedProfile γ e := by
  rw [← Function.iterate_fixed (theta_series_interpolated_fixed hγ he) N]
  exact Monotone.iterate (fun _ _ h ↦ QuadraticBarrier.theta_series_mono_input le_rfl h) N fun i ↦
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (scaled_fixed_profile_le_sq hγ he i).1) (by positivity)

/-- The barrier radius extends the natural cutoff by two indices. -/
def barrierRadius (γ e : ℝ) := cutoffIndex γ e + 2

/-- The quadratic barrier weight subtracts the square of the half-shifted index from the squared barrier radius. -/
def barrierWeight (γ e : ℝ) (i : ℕ) := (barrierRadius γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

/-- The contraction rate is one minus the reciprocal of twice the squared barrier radius. -/
def contractionRate (γ e : ℝ) := 1 - 1 / (2 * (barrierRadius γ e : ℝ) ^ 2)

namespace ThetaContraction

/-- The difference between ordered theta updates is bounded by the weighted average of the neighboring input differences. -/
theorem theta_sub_le_neighbor_average γ e {om otherProfile} (h : om ≤ otherProfile) i :
    let d := otherProfile - om
    thetaSeries γ e otherProfile i - thetaSeries γ e om i ≤ (d (i - 1) + 2 * d i + d (i + 1)) / 4 := by
  dsimp
  simp [Pi.le_def] at h
  grind [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating]

theorem one_le_barrier_weight {γ e i} (hi : i ≤ cutoffIndex γ e) : 1 ≤ barrierWeight γ e i := by
  rify at hi
  simp [barrierWeight, barrierRadius]
  nlinarith

theorem contraction_rate_nonneg γ e : 0 ≤ contractionRate γ e := by
  unfold contractionRate barrierRadius
  bound

theorem barrier_sub_half_le_rate_mul γ e i :
    (barrierWeight γ e (i - 1) + 2 * barrierWeight γ e i + barrierWeight γ e (i + 1)) / 4 ≤
      contractionRate γ e * barrierWeight γ e i := by
  cases i <;>
    simp [barrierWeight, contractionRate, barrierRadius] <;>
    field_simp <;>
    nlinarith [sq_nonneg (cutoffIndex γ e : ℝ)]

end ThetaContraction

open ThetaContraction

/-- The difference between the fixed profile and the finite theta iterate decays geometrically with the quadratic barrier weight. -/
theorem fixed_sub_iterate_le_geometric {γ e} (hγ : 0 ≤ γ) (he : 0 < e) n i
    (hi : i ≤ cutoffIndex γ e) :
    8 * e * (interpolatedFixedProfile γ e i - geometricIteration γ e n i) ≤
      γ ^ 2 * contractionRate γ e ^ n * barrierWeight γ e i := by
  have := contraction_rate_nonneg γ e
  induction n generalizing i with
  | zero =>
    simp [SupportShiftBounds.theta_iterate_zero]
    grw [(scaled_fixed_profile_le_sq hγ he i).2, max_le (sub_le_self _ (by positivity)) hγ,
      ← one_le_barrier_weight hi, mul_one]
  | succ n ih =>
    by_cases hib : cutoffIndex γ e ≤ i
    · have := zero_le_one.trans (one_le_barrier_weight hi)
      grw [fixed_profile_zero_of_cutoff_le hib, ← theta_iterate_nonneg γ e (n + 1) i]
      simp
      positivity
    · have ht := theta_sub_le_neighbor_average γ e (theta_iterate_le_fixed_profile hγ he n) i
      simp [theta_series_interpolated_fixed hγ he] at ht
      rw [SupportShiftBounds.theta_iterate_succ, pow_succ _ n]
      have := ih (i - 1) (by omega)
      have := ih i hi
      have := ih (i + 1) (by omega)
      have : 0 ≤ γ ^ 2 * contractionRate γ e ^ n := by positivity
      nlinarith [barrier_sub_half_le_rate_mul γ e i]

def core_existence_of_weak_reduction (B : ℕ) := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

open Real Nat in
/-- After the prescribed number of iterations, the scaled theta profile lies between explicit shifted and unshifted truncated squares. -/
theorem theta_iterate_quadratic_bounds {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNondegeneracyBound : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (hGammaMulBlockLe : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n} (hn : core_existence_of_weak_reduction B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * geometricIteration γ e n i ∧
      8 * e * geometricIteration γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by bound
  have H := scaled_fixed_profile_le_sq hNondegeneracyBound he0 i
  refine ⟨?_, by grw [theta_iterate_le_fixed_profile hNondegeneracyBound he0 n i, H.2]⟩
  rcases le_or_gt (γ - 4 * e * (i + 1 / 2) - e) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]
    have := theta_iterate_nonneg γ e n i
    positivity
  rw [max_eq_left h.le]
  rw [max_eq_left (by linarith)] at H
  have hi : i ≤ cutoffIndex γ e := le_floor (by
    field_simp
    nlinarith)
  set b := (B : ℝ) + 4
  set L := 24 * b ^ 4
  have hR : (barrierRadius γ e : ℝ) ≤ b := by
    simp [barrierRadius, cutoffIndex]
    rify at hB
    linarith [floor_le (show 0 ≤ γ / (4 * e) + 1 / 2 by positivity)]
  have hn' := ceil_le.1 hn
  have hρ := contraction_rate_nonneg γ e
  have hq : contractionRate γ e ^ n ≤ L⁻¹ := by
    have hr : contractionRate γ e ≤ exp (-(1 / (2 * b ^ 2))) := by
      grw [contractionRate, hR, one_sub_le_exp_neg]
      bound
    grw [hr, ← exp_nat_mul, ← exp_log (show 0 < L by positivity), ← exp_neg, exp_le_exp,
      mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hl : γ ^ 2 * contractionRate γ e ^ n * barrierWeight γ e i ≤ e ^ 2 := by
    grw [barrierWeight, sub_le_self _ (sq_nonneg _), hR, hq, show γ ^ 2 ≤ 6 by nlinarith, he]
    dsimp [L, b]
    field_simp
    grind
  nlinarith [fixed_sub_iterate_le_geometric hNondegeneracyBound he0 n i hi]

open MeasureTheory Set
open scoped ENNReal

/-- The integer box scale is four times the successor of the largest box index. -/
def boxScale B₁ := 4 * (B₁ + 1)

/-- The theta step for a box is the reciprocal of twice its index plus two. -/
def boxStep (B : ℕ) : ℝ := 1 / (2 * B + 2)

/-- The intercept of the affine box parameter is the ratio of the index plus five to the index plus one. -/
def boxIntercept (B : ℕ) := ((B : ℝ) + 5) / ((B : ℝ) + 1)

/-- The input to the box theta iteration is the positive part of an affine decreasing function of the real variable. -/
def boxGamma (B₁ B : ℕ) μ := max (boxIntercept B - 4 * B * μ / boxScale B₁) 0

/-- The profile sums scaled theta iterates over the box indices with logarithmic interval weights. -/
def weightedBoxProfile (B₁ : ℕ) (μ : ℝ) (i : ℕ) :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i

/-- The uniform height bound for the weighted box profile is six times the logarithm of the box scale. -/
def profileHeightBound B₁ := 6 * Real.log (boxScale B₁)

private lemma box_gamma_le_intercept {B₁ B μ} (hμ : 0 ≤ μ) : boxGamma B₁ B μ ≤ boxIntercept B :=
  max_le (sub_le_self _ (by positivity)) (by unfold boxIntercept
                                             positivity)

private lemma box_intercept_le_seven_thirds {B} (hB : 2 ≤ B) : boxIntercept B ≤ 7 / 3 := by
  rify at hB
  unfold boxIntercept
  field_simp
  linarith

open Real Finset in
private lemma sum_log_edge_sizes_le (n : ℕ) :
    ∑ B ∈ Icc 2 n, log (1 + 1 / (B : ℝ)) ≤ log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · positivity
    · rw [sum_Icc_succ_top (by omega)]
      grw [ih, ← log_mul (by positivity) (by positivity)]
      grind

theorem box_profile_antitone_index (B₁ : ℕ) μ : Antitone (weightedBoxProfile B₁ μ) := fun i j hij ↦
  Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left (theta_iterate_antitone_index _ _ _ hij) (by unfold boxStep
                                                                                                     bound)

theorem box_profile_antitone_mu (B₁ i : ℕ) : Antitone fun μ : ℝ ↦ weightedBoxProfile B₁ μ i := fun μ ν hμν ↦
  Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left
    (theta_iterate_monotone_gamma _ _ (by unfold boxGamma
                                          gcongr) i) (by unfold boxStep
                                                         bound)

open Finset Real in
/-- The logarithmically weighted sum of box iterates is bounded by the uniform profile height for nonnegative inputs. -/
theorem box_profile_le_height_bound {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ} (hμ : 0 ≤ μ) i :
    weightedBoxProfile B₁ μ i ≤ profileHeightBound B₁ := by
  calc
    _ ≤ ∑ B ∈ Icc 2 B₁, log (1 + 1 / (B : ℝ)) * 6 := sum_le_sum fun B hB ↦ by
      have he : 0 < boxStep B := by unfold boxStep
                                    positivity
      have h0 : 0 ≤ boxGamma B₁ B μ := le_max_right _ _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by bound)
      grw [theta_iterate_le_fixed_profile h0 he _ i, (scaled_fixed_profile_le_sq h0 he i).2,
        max_le (sub_le_self _ (by positivity)) h0, box_gamma_le_intercept hμ,
        box_intercept_le_seven_thirds (mem_Icc.mp hB).1]
      all_goals norm_num [boxIntercept] <;> positivity
    _ ≤ _ := by
      grw [← sum_mul, profileHeightBound, mul_comm (6 : ℝ), sum_log_edge_sizes_le]
      gcongr
      simp [boxScale]
      linarith

/-- The weighted box profile vanishes when the input reaches one third of the box scale. -/
theorem box_profile_eq_zero_of_mu_ge {B₁ : ℕ} {μ} (hμ : (boxScale B₁ : ℝ) / 3 ≤ μ) i :
    weightedBoxProfile B₁ μ i = 0 := by
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hb := (Finset.mem_Icc.1 hB).1
  have hg : boxGamma B₁ B μ ≤ 0 := by
    refine max_le (sub_nonpos.2 ((box_intercept_le_seven_thirds hb).trans ?_)) le_rfl
    rw [le_div_iff₀ (by bound)]
    rify at hb
    nlinarith
  simp [theta_iterate_eq_zero_of_nonpos hg (show 0 ≤ boxStep B by unfold boxStep
                                                                  positivity)]

open Finset in
/-- The weighted box profile vanishes once the index reaches one eighth of the box scale plus two. -/
theorem box_profile_eq_zero_of_index_ge {B₁ : ℕ} {μ} (hμ : 0 < μ) {i : ℕ}
    (hi : (boxScale B₁ : ℝ) / 8 + 2 ≤ i) : weightedBoxProfile B₁ μ i = 0 := by
  refine sum_eq_zero fun B hB ↦ ?_
  have hB' : (B : ℝ) ≤ B₁ := by simp_all
  have he : 0 < boxStep B := by unfold boxStep
                                positivity
  have h0 : 0 ≤ boxGamma B₁ B μ := le_max_right _ _
  have hz := theta_iterate_le_fixed_profile h0 he (core_existence_of_weak_reduction B) i
  rw [fixed_profile_zero_of_cutoff_le (Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 (by
    grw [box_gamma_le_intercept hμ.le]
    unfold boxIntercept boxStep
    simp [boxScale] at hi
    push_cast
    field_simp
    nlinarith)))] at hz
  simp [hz.antisymm (theta_iterate_nonneg ..)]

def digitKernelEnergy (m v u : ℝ) := ENNReal.ofReal ((max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 / u)

def supportedEntropyProfile (m v μ : ℝ) := ∫⁻ u in Ioo 0 (μ / 2), digitKernelEnergy m v u

theorem supported_entropy_antitone_v {m} (hm : 0 < m) μ :
    Antitone (supportedEntropyProfile m · μ) := fun _ _ h ↦
  setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal (by
    have := hu.1
    gcongr)

open Real in
theorem supported_entropy_le_log_ratio {m v μ} (hm : 0 < m) (statusFlagWeight : 0 < v) :
    supportedEntropyProfile m v μ ≤ ENNReal.ofReal (log (m * min μ 1 / (8 * v))) := by
  let a := 4 * v / m
  let b := min μ 1 / 2
  have ha : 0 < a := by positivity
  refine (setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_).trans ((setLIntegral_le_lintegral _ _).trans
    ((lintegral_indicator_le (fun u ↦ ENNReal.ofReal u⁻¹) (Ioo a b)).trans ?_))
  · have hu0 := hu.1
    have hd : 0 ≤ 4 * v / (m * u) := by positivity
    rw [indicator_apply]
    split_ifs with h
    · unfold digitKernelEnergy
      rw [← one_div]
      bound
    · suffices 1 - 2 * u - 4 * v / (m * u) ≤ 0 by simp_all [digitKernelEnergy]
      by_contra! hz
      apply h
      have hh := (div_lt_one (mul_pos hm hu0)).1 (show 4 * v / (m * u) < 1 by linarith)
      exact ⟨(div_lt_iff₀ hm).2 (by linarith), by grind⟩
  rcases le_or_gt b a with h | h
  · simp_all
  rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h.le, integral_inv_of_pos ha (ha.trans h),
    show b / a = m * min μ 1 / (8 * v) by grind]
  · exact ((continuousOn_id.inv₀ fun _ hx ↦ (ha.trans_le hx.1).ne').integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ inv_nonneg.2 (ha.trans hu.1).le

def depth m c μ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ}).toReal

open Real in
theorem entropy_superlevel_subset_ioo {m c μ v} (hm : 0 < m) (hv : 0 < v)
    (h : ENNReal.ofReal c < supportedEntropyProfile m v μ) :
    v < m * min μ 1 / 8 ∧ v < m / 8 * min μ 1 * exp (-c) := by
  have hμ : 0 < μ := by
    contrapose! h
    simp_all [supportedEntropyProfile]
  obtain ⟨h1, h2⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 (h.trans_le (supported_entropy_le_log_ratio hm hv))
  rw [lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)] at h1 h2
  rw [exp_zero] at h2
  rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos c)]
  grind

theorem volume_entropy_superlevel_le {m c μ b} (hb : 0 ≤ b)
    (h : ∀ v, 0 < v → ENNReal.ofReal c < supportedEntropyProfile m v μ → v < b) : depth m c μ ≤ b := by
  rw [← sub_zero b, ← Real.volume_real_Ioo_of_le hb]
  exact measureReal_mono (fun v ⟨hv, h'⟩ ↦ ⟨hv, h v hv h'⟩) measure_Ioo_lt_top.ne

theorem volume_entropy_superlevel_ne_top {m c μ} (hm : 0 < m) :
    volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ} ≠ ⊤ :=
  ne_top_of_le_ne_top measure_Ioo_lt_top.ne
    (measure_mono fun _ ⟨hv, h⟩ ↦ ⟨hv, (entropy_superlevel_subset_ioo hm hv h).1⟩)

theorem depth_le_scaled_min_div_eight {m c μ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 :=
  volume_entropy_superlevel_le (by positivity) fun _ hv h ↦ (entropy_superlevel_subset_ioo hm hv h).1

theorem depth_monotone_mu {m c} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := fun μ μ' h ↦
  measureReal_mono (fun v ⟨hv, hlt⟩ ↦ ⟨hv, hlt.trans_le (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith)))⟩)
    (volume_entropy_superlevel_ne_top hm)

theorem depth_antitone_threshold {m} (hm : 0 < m) μ : Antitone fun c : ℝ ↦ depth m c μ := fun _ _ h ↦
  measureReal_mono (fun v ⟨hv, hlt⟩ ↦ ⟨hv, (ENNReal.ofReal_le_ofReal h).trans_lt hlt⟩)
    (volume_entropy_superlevel_ne_top hm)

/-- Every positive parameter strictly below the depth has supported entropy greater than the threshold. -/
theorem lt_supported_entropy_of_lt_depth {m c μ v : ℝ} (hm : 0 < m) (statusFlagWeight : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < supportedEntropyProfile m v μ := by
  contrapose! h
  refine volume_entropy_superlevel_le statusFlagWeight.le fun w _ hw ↦ ?_
  contrapose! hw
  exact (supported_entropy_antitone_v hm μ hw).trans h

theorem le_depth_of_lt_supported_entropy {m c μ v : ℝ} (hm : 0 < m) (statusFlagWeight : 0 < v)
    (h : ENNReal.ofReal c < supportedEntropyProfile m v μ) : v ≤ depth m c μ := by
  rw [← sub_zero v, ← Real.volume_real_Ioc_of_le statusFlagWeight.le]
  exact measureReal_mono (fun w ⟨hw, hwv⟩ ↦ ⟨hw, h.trans_le (supported_entropy_antitone_v hm μ hwv)⟩)
    (volume_entropy_superlevel_ne_top hm)

open Real in
private theorem depth_le_exp_bound_all_thresholds {m c μ} (hm : 0 < m) (hμ : 0 < μ) :
    depth m c μ ≤ m / 8 * min μ 1 * exp (-c) :=
  volume_entropy_superlevel_le (by positivity) fun _ hv h ↦ (entropy_superlevel_subset_ioo hm hv h).2

theorem integrable_on_depth_ioi {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    IntegrableOn (fun c : ℝ ↦ depth m c μ) (Ioi 0) :=
  ((integrableOn_exp_neg_Ioi 0).const_mul (m / 8 * min μ 1)).mono'
    (depth_antitone_threshold hm μ).measurable.aestronglyMeasurable (ae_of_all _ fun c ↦
      (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le (depth_le_exp_bound_all_thresholds hm hμ))

open ENNReal in
/-- The layer cake identity expresses the integral of depth as the real value of the supported entropy integral. -/
private theorem integral_depth_eq_lintegral_entropy {m μ} (hm : 0 < m) :
    ∫ c in Ioi 0, depth m c μ = (∫⁻ v in Ioi 0, supportedEntropyProfile m v μ).toReal := by
  have hfin {v} (hv : 0 < v) :=
    ne_top_of_le_ne_top ofReal_ne_top (supported_entropy_le_log_ratio (μ := μ) hm hv)
  rw [setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ (ofReal_toReal (hfin hv)).symm,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun v ↦ toReal_nonneg)
      (supported_entropy_antitone_v hm μ).measurable.ennreal_toReal.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := (depth m · μ)) (ae_of_all _ fun c ↦ toReal_nonneg)
      (depth_antitone_threshold hm μ).measurable.aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
  rw [Measure.restrict_apply' measurableSet_Ioi, depth,
    ofReal_toReal (volume_entropy_superlevel_ne_top hm)]
  congr 1
  exact ext fun v ↦ and_comm.trans (and_congr_left fun hv ↦
    ofReal_lt_iff_lt_toReal hc.le (hfin hv))

private theorem lintegral_affine_pow (n : ℕ) {a k C b : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hb : 0 ≤ b) {s}
    (h : s ∩ Iic (a / k) = Ioc 0 b) :
    ∫⁻ x in s, ENNReal.ofReal (C * max (a - k * x) 0 ^ (n + 1)) =
      ENNReal.ofReal (C * (k⁻¹ * ((a ^ (n + 2) - (a - k * b) ^ (n + 2)) / (n + 2)))) := by
  have hp {x} (hx : x ∈ Ioc 0 b) :=
    sub_nonneg.2 ((le_div_iff₀' hk).1 (h.ge hx).2)
  rw [← setLIntegral_eq_of_support_subset (μ := volume.restrict s) (s := Iic (a / k))
    (Function.support_subset_iff'.2 fun x hx ↦ by
      simp [max_eq_right (sub_nonpos.2 ((div_le_iff₀' hk).1 (not_le.1 hx).le))]),
    Measure.restrict_restrict measurableSet_Iic, inter_comm, h,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_of_all _ fun _ ↦ by positivity),
    setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ C * (a - k * x) ^ (n + 1))
      (fun _ hx ↦ by simp_all),
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (f := (· ^ (n + 1))) hk.ne' a, integral_pow]
  norm_num [add_assoc]

/-- The integral of depth over positive thresholds equals the scale divided by ninety-six times the truncated quartic expression. -/
theorem integral_depth_eq_quartic {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = m / 96 * (1 - (max (1 - μ) 0) ^ 4) := by
  rw [integral_depth_eq_lintegral_entropy hm]
  unfold supportedEntropyProfile
  rw [lintegral_lintegral_swap (by unfold digitKernelEnergy
                                   fun_prop),
    setLIntegral_congr_fun measurableSet_Ioo (g := fun u ↦ ENNReal.ofReal ((m / 12) * max (1 - 2 * u) 0 ^ 3)) ?_,
    setLIntegral_congr Ioo_ae_eq_Ioc]
  · rw [lintegral_affine_pow 2
      (by norm_num) (by positivity) (by positivity) (Ioc_inter_Iic ..),
      show 1 - 2 * min (μ / 2) (1 / 2) = max (1 - μ) 0 by grind,
      ENNReal.toReal_ofReal]
    · ring
    bound
  · intro u hu
    have hu0 := hu.1
    simp [digitKernelEnergy, ← div_mul_eq_mul_div, div_eq_inv_mul _ u]
    set k := 4 / (m * u)
    have hk : 0 < k := by positivity
    rw [lintegral_affine_pow 1 hk (by positivity) (b := max (1 - 2 * u) 0 / k) (by positivity) (by
      rw [← max_div_div_right hk.le, zero_div, Ioi_inter_Iic]
      aesop)]
    simp [max_def]
    grind

open Real in
/-- The depth integral above a threshold exceeding the logarithmic scale is bounded by the smaller of the input and one. -/
theorem integral_depth_tail_le_min {m μ Ω} (hm : 1 ≤ m) (hμ : 0 < μ) (hSampleInhabitation : log m ≤ Ω) :
    ∫ c in Ioi Ω, depth m c μ ≤ min μ 1 := by
  have hm0 := zero_lt_one.trans_le hm
  have : m * exp (-Ω) ≤ 1 := by
    grw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _), le_exp_of_log_le hSampleInhabitation]
  refine (integral_mono ((integrable_on_depth_ioi hm0 hμ).mono_set
    (Ioi_subset_Ioi ((log_nonneg hm).trans hSampleInhabitation)))
    ((integrableOn_exp_neg_Ioi Ω).const_mul _) fun c ↦ depth_le_exp_bound_all_thresholds hm0 hμ).trans ?_
  rw [integral_const_mul, integral_exp_neg_Ioi]
  nlinarith [(by positivity : (0 : ℝ) ≤ min μ 1)]

/-- The supported entropy at an integer multiple of the input decomposes into integrals over the indexed box intervals. -/
theorem supported_entropy_eq_sum_intervals {B₁ : ℕ} {m μ : ℝ} (hm : m = 4 * ((B₁ : ℝ) + 1)) (hμ : 0 < μ) {j : ℕ}
    (hj : 1 ≤ j) :
    supportedEntropyProfile m (j * μ) μ = ∑ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u := by
  have hm0 : 0 < m := by linarith
  rify at hj
  have hz : ∀ a ≤ 4 * μ / m, ∫⁻ u in Ioc 0 a, digitKernelEnergy m (j * μ) u = 0 := fun a ha ↦
    setLIntegral_eq_zero measurableSet_Ioc fun u hu ↦ by
      have hu0 := hu.1
      have : 1 ≤ 4 * (j * μ) / (m * u) := (one_le_div (by positivity)).2
        (by nlinarith [(le_div_iff₀ hm0).1 (hu.2.trans ha)])
      simp [digitKernelEnergy, max_eq_right (by linarith : 1 - 2 * u - 4 * (j * μ) / (m * u) ≤ 0)]
  rw [supportedEntropyProfile, show μ / 2 = (2 * (B₁ : ℝ) + 2) * μ / m by grind]
  simp_rw [← mul_add_one, ← Nat.cast_succ, setLIntegral_congr Ioo_ae_eq_Ioc]
  clear hm
  induction B₁ with
  | zero => bound
  | succ N ih =>
    rcases N with _ | N
    · bound
    rw [Finset.sum_Icc_succ_top (by omega), ← ih,
      ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (by positivity) (by bound)]

/-- The logarithmic measure of a box interval equals the logarithm of one plus the reciprocal of its index. -/
theorem integral_inv_box_interval_eq_log {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) :
    ∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), u⁻¹ = Real.log (1 + 1 / B) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by bound),
    integral_inv_of_pos (by positivity) (by positivity)]
  field_simp

end ShuktaAnalysis.StepBoxUnion
end
end
