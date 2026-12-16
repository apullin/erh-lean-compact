module

public import Mathlib
public import ERH.PrimeEstimate.QuarticSmoothing

/-! Proves convergence bounds for the theta iteration using an interpolated quadratic fixed profile and establishes the scales needed for interval indicators. -/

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
  simp (disch := positivity) [log_pow, log_mul, mul_pow, ← pow_mul]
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
    P ≤ ⌈hi / lo⌉₊ * ⌈P⌉₊ ∧ hi / lo ≤ ⌈hi / lo⌉₊ * ⌈P⌉₊ ∧ (⌈hi / lo⌉₊ * ⌈P⌉₊ : ℝ) ≤ 4 * (hi / lo) * P ∧
      lo * (⌈hi / lo⌉₊ * ⌈P⌉₊) ≤ 4 * hi * P := by
  have hx := (one_le_div hlo).mpr h
  have := ceil_lt_add_one (by linarith : (0 : ℝ) ≤ hi / lo)
  have := ceil_lt_add_one (by linarith : (0 : ℝ) ≤ P)
  have := le_ceil (hi / lo)
  have := le_ceil P
  have h4 : (⌈hi / lo⌉₊ * ⌈P⌉₊ : ℝ) ≤ 4 * (hi / lo) * P := by nlinarith
  refine ⟨by nlinarith, by nlinarith, h4, ?_⟩
  calc _ ≤ lo * (4 * (hi / lo) * P) := by gcongr
    _ = 4 * hi * P := by field_simp

/-- The chosen multiple of a ceiling ratio satisfies upper and lower count bounds and a lower bound on the resulting step. -/
theorem ceil_ratio_multiple_bounds {c} {T lo hi lam} (hT : 100 ≤ T) (hlo : 0 < lo) (hWindowLowerEndpointLe : lo ≤ lam)
    (hConstructionWitness : lam ≤ 8 * T ^ 5 * hi) :
    (T ^ 24) ^ c ≤ ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ∧
      ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo / (4 * (T ^ 24) ^ c) ≤ lam / ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) := by
  have hP : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (one_le_pow₀ (by linarith))
  obtain ⟨h1, -, h3, h4⟩ := ceil_mul_ceil_bounds hlo hWindowLowerEndpointLe hP
  have hhi : 0 < hi := by nlinarith [pow_pos (by linarith : (0 : ℝ) < T) 5]
  have h5 : lam / lo ≤ 8 * T ^ 5 * (hi / lo) := by rw [← mul_div_assoc]; gcongr
  push_cast
  refine ⟨h1, ?_, ?_⟩
  · rw [pow_succ _ c]
    linarith [mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ (T ^ 24) ^ c),
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num : 5 ≤ 24))
        (by positivity : (0 : ℝ) ≤ hi / lo * (T ^ 24) ^ c), (by positivity : (0 : ℝ) ≤ T ^ 24 * (hi / lo * (T ^ 24) ^ c))]
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith

/-- The explicit lower cutoff count gives the required endpoint separation, count bounds and upper bound on its scaled step. -/
theorem lower_cutoff_count_bounds {c} {T lo hi} (hT : 100 ≤ T) (hlo : 0 < lo) (hlh : lo < hi) :
    8 * hi / lo + 1 ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      (T ^ 24) ^ c ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo ≤ 2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ)) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) *
          (2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ))) ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
  have hP : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (one_le_pow₀ (by linarith))
  obtain ⟨h1, h2, h3, h4⟩ := ceil_mul_ceil_bounds hlo hlh.le hP
  have h5 : (2 : ℝ) ≤ 8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 := by linarith
  have h6 : (1 : ℝ) ≤ T ^ 24 := one_le_pow₀ (by linarith)
  have hhi : 0 < hi := by linarith
  push_cast
  rw [mul_div_assoc, pow_succ _ c]
  refine ⟨by linarith, by linarith, ?_, by nlinarith [one_div_le_one_div_of_le (by norm_num) h5], ?_⟩
  · nlinarith [one_le_mul_of_one_le_of_one_le ((one_le_div hlo).mpr hlh.le) hP]
  · rw [mul_left_comm, mul_one_sub, mul_one_div_cancel (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ hi * (T ^ 24) ^ c)]

/-- The interval ratio and count bounds control the step from below and the relevant powers of the window scale from above. -/
theorem window_scale_powers_of_ratio_bounds {c C : ℕ} {S T lo hi lam : ℝ} {Y k : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hTS : T ^ 24 ≤ S) (hlo : 1 ≤ lo) (hlh : lo < hi) (hX : (S * hi / lo) ^ C ≤ lo)
    (hY : (hi * S) ^ C ≤ Y) (hConstructionWitness : 0 < lam) (hk : (k : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
    (ht : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (hLambdaLeScaledHi : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
    ((k : ℝ) * T ^ 24) ^ c ≤ lam / k ∧ lam ^ c ≤ Y ∧ lam ≤ hi * (T ^ 24) ^ (c + 2) := by
  rw [mul_div_assoc] at hX
  have hlo0 : 0 < lo := by linarith
  have hhi : 0 < hi := by linarith
  have hx : 1 ≤ hi / lo := (one_le_div hlo0).mpr hlh.le
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hS : 0 < S := by linarith
  have hZ : T ^ 24 ≤ S * (hi / lo) := by nlinarith
  have hZ' : hi / lo * T ^ 24 ≤ S * (hi / lo) := by nlinarith
  have h0 : (0 : ℝ) ≤ hi * (T ^ 24) ^ (c + 1) := by positivity
  have hl : lam ≤ hi * (T ^ 24) ^ (c + 2) := by
    rw [pow_succ _ (c + 1)]
    linarith [mul_le_mul_of_nonneg_left hR h0]
  refine ⟨?_, ?_, hl⟩
  · calc ((k : ℝ) * T ^ 24) ^ c ≤ ((S * (hi / lo)) ^ (c + 3)) ^ c := by
          gcongr
          calc (k : ℝ) * T ^ 24 ≤ 40 * (hi / lo * T ^ 24) * (T ^ 24) ^ (c + 1) := by
                nlinarith [mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ T ^ 24)]
            _ ≤ S * (hi / lo) * (S * (hi / lo)) * (S * (hi / lo)) ^ (c + 1) := by gcongr <;> linarith
            _ = _ := by ring
      _ ≤ lo / (4 * (T ^ 24) ^ c) := by
          rw [← pow_mul, le_div_iff₀ (by positivity)]
          calc _ ≤ (S * (hi / lo)) ^ ((c + 3) * c) * (S * (hi / lo)) ^ (c + 1) := by
                rw [pow_succ' _ c]
                gcongr
                linarith
            _ ≤ lo := by
                rw [← pow_add]
                exact (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans hX
      _ ≤ lam / k := ht
  · calc lam ^ c ≤ ((hi * S) ^ (c + 2)) ^ c := by
          gcongr
          calc lam ≤ hi * (T ^ 24) ^ (c + 2) := hl
            _ ≤ hi ^ (c + 2) * S ^ (c + 2) := by
                gcongr
                exact le_self_pow₀ (by linarith) (by omega)
            _ = _ := (mul_pow ..).symm
      _ ≤ Y := by
          rw [← pow_mul]
          exact (pow_le_pow_right₀ (by nlinarith) (by nlinarith)).trans hY

end ShuktaAnalysis.IndicatorScaleEstimates
namespace ShuktaAnalysis.StepBoxUnion

open ShuktaAnalysis.AdjacentProfileAveraging

theorem theta_series_mono_input {γ γ' e} {om otherProfile} (hγ : γ ≤ γ') (hom : om ≤ otherProfile) :
    thetaSeries γ e om ≤ thetaSeries γ' e otherProfile := fun i ↦ by
  unfold thetaSeries backwardAverageProfile forwardAverageProfile finPredSaturating
  split_ifs <;> gcongr <;> first | apply hom | assumption

theorem theta_series_max_zero γ e om : thetaSeries (max γ 0) e om = thetaSeries γ e om := by
  funext i
  simp only [thetaSeries, backwardAverageProfile, finPredSaturating, max_eq_left (le_max_right γ 0)]

theorem signed_basis_filtration_smul {τ} (hτ : 0 < τ) γ e om :
    thetaSeries (τ * γ) (τ * e) (τ • om) = τ • thetaSeries γ e om := by
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x ↦ by rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  funext i
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, Pi.smul_apply,
    smul_eq_mul, hm, ← mul_add, mul_div_assoc, ← mul_sub, ← mul_ite]

theorem geometric_iteration_succ_eq_theta_series γ e N : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' (thetaSeries γ e) N 0

theorem geometric_iteration_nonneg γ e N : 0 ≤ geometricIteration γ e N := by
  cases N
  · exact le_rfl
  · exact fun i ↦ by
      simp only [geometric_iteration_succ_eq_theta_series, Pi.zero_apply, thetaSeries, backwardAverageProfile,
        forwardAverageProfile]
      positivity

theorem theta_iterate_monotone_gamma e N : Monotone fun γ : ℝ ↦ geometricIteration γ e N := fun γ γ' h ↦ by
  induction N with
  | zero => exact le_rfl
  | succ N ih => simp only [geometric_iteration_succ_eq_theta_series]; exact theta_series_mono_input h ih

theorem theta_iterate_eq_zero_of_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [geometric_iteration_succ_eq_theta_series, ih]
    funext i
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, max_eq_right hγ, hm]

theorem theta_iterate_zero_error_scale {τ} (hτ : 0 < τ) γ e N : geometricIteration (τ * γ) (τ * e) N = τ • geometricIteration γ e N := by
  induction N with
  | zero => exact (smul_zero τ).symm
  | succ N ih => simp only [geometric_iteration_succ_eq_theta_series, ih, signed_basis_filtration_smul hτ]

theorem theta_iterate_antitone_index γ e N : Antitone (geometricIteration γ e N) := by
  induction N with
  | zero => exact fun _ _ _ ↦ le_rfl
  | succ N ih =>
    rw [geometric_iteration_succ_eq_theta_series]
    refine antitone_nat_of_succ_le fun i ↦ ?_
    simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel]
    gcongr
    all_goals try split_ifs with h
    all_goals first | exact ih (by omega) | (subst h; linarith [le_max_right γ 0])

theorem continuous_theta_iterate_gamma e N i : Continuous fun γ : ℝ ↦ geometricIteration γ e N i := by
  induction N generalizing i with
  | zero => simp [geometricIteration, continuous_const]
  | succ N ih =>
    simp only [geometric_iteration_succ_eq_theta_series, thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating]
    have := ih 0; have := ih i; have := ih (i + 1); have := ih (i - 1)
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

theorem cutoff_fraction_mem_ico (γ e : ℝ) : 0 ≤ cutoffFraction γ e ∧ cutoffFraction γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem gamma_eq_of_cutoff_parts {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((cutoffIndex γ e : ℝ) + cutoffFraction γ e) - 2 * e := by
  rw [cutoffIndex, cutoffFraction, natCast_floor_eq_intCast_floor (by positivity), Int.floor_add_fract, mul_add,
    mul_div_cancel₀ _ (by positivity : 4 * e ≠ 0)]
  ring

theorem fixed_profile_zero_of_cutoff_le {γ e : ℝ} {i : ℕ} (hi : cutoffIndex γ e ≤ i) : interpolatedFixedProfile γ e i = 0 := by
  have : (cutoffIndex γ e : ℝ) ≤ i := by exact_mod_cast hi
  unfold interpolatedFixedProfile truncatedQuadraticProfile
  rw [max_eq_right (by linarith), max_eq_right (by push_cast; linarith)]
  ring

theorem fixed_profile_at_offset {γ e : ℝ} {j s : ℕ} (h : cutoffIndex γ e = j + s + 1) :
    interpolatedFixedProfile γ e j =
      2 * e * ((1 - cutoffFraction γ e) * (s : ℝ) ^ 2 + cutoffFraction γ e * ((s : ℝ) + 1) ^ 2) := by
  have : (0 : ℝ) ≤ s := s.cast_nonneg
  unfold interpolatedFixedProfile truncatedQuadraticProfile
  rw [h]
  push_cast
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The interpolated quadratic profile is a fixed point of the theta update for nonnegative input and positive step size. -/
theorem theta_series_interpolated_fixed {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    thetaSeries γ e (interpolatedFixedProfile γ e) = interpolatedFixedProfile γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico γ e
  have h1 : 0 ≤ 1 - cutoffFraction γ e := by linarith
  have := mul_lt_mul_of_pos_left hy1 he
  have key : ∀ t : ℕ, 0 ≤ e * (1 - cutoffFraction γ e) * (t * (t + 1)) + e * cutoffFraction γ e * ((t + 1) * (t + 2)) :=
    fun t ↦ by positivity
  show (max ((finPredSaturating γ (interpolatedFixedProfile γ e) i + interpolatedFixedProfile γ e i) / 2 - e) 0 +
      max ((interpolatedFixedProfile γ e i + interpolatedFixedProfile γ e (i + 1)) / 2 - e) 0) / 2 = interpolatedFixedProfile γ e i
  rcases le_or_gt (cutoffIndex γ e) i with hib | hib
  · have hP : finPredSaturating γ (interpolatedFixedProfile γ e) i ≤ 2 * e * cutoffFraction γ e := by
      rcases i with _ | k
      · have hg := gamma_eq_of_cutoff_parts hγ he
        rw [show cutoffIndex γ e = 0 by omega] at hg
        push_cast at hg
        show interpolatedFixedProfile γ e 0 + max γ 0 ≤ _
        rw [fixed_profile_zero_of_cutoff_le hib, max_eq_left hγ]
        nlinarith
      · show interpolatedFixedProfile γ e k ≤ _
        by_cases hk : cutoffIndex γ e ≤ k
        · rw [fixed_profile_zero_of_cutoff_le hk]
          positivity
        · rw [fixed_profile_at_offset (j := k) (s := 0) (by omega)]
          push_cast
          linarith
    rw [fixed_profile_zero_of_cutoff_le hib, fixed_profile_zero_of_cutoff_le (by omega : cutoffIndex γ e ≤ i + 1),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, cutoffIndex γ e = i + s + 1 := ⟨cutoffIndex γ e - i - 1, by omega⟩
    have hQ : finPredSaturating γ (interpolatedFixedProfile γ e) i =
        2 * e * ((1 - cutoffFraction γ e) * ((s : ℝ) + 1) ^ 2 + cutoffFraction γ e * ((s : ℝ) + 2) ^ 2) := by
      rcases i with _ | k
      · have hg := gamma_eq_of_cutoff_parts hγ he
        rw [hs] at hg
        push_cast at hg
        show interpolatedFixedProfile γ e 0 + max γ 0 = _
        rw [max_eq_left hγ, fixed_profile_at_offset hs]
        linear_combination hg
      · show interpolatedFixedProfile γ e k = _
        rw [fixed_profile_at_offset (j := k) (s := s + 1) (by omega)]
        push_cast
        ring
    rw [hQ, fixed_profile_at_offset hs, max_eq_left (by linarith [key s])]
    rcases s with _ | t
    · rw [fixed_profile_zero_of_cutoff_le (by omega : cutoffIndex γ e ≤ i + 1), max_eq_right (by push_cast; nlinarith)]
      push_cast
      ring
    · rw [fixed_profile_at_offset (j := i + 1) (s := t) (by omega), max_eq_left (by push_cast; linarith [key t])]
      push_cast
      ring

/-- The squared positive parts at the half-shifted and unshifted indices bound the scaled interpolated fixed profile. -/
theorem scaled_fixed_profile_le_sq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * interpolatedFixedProfile γ e i ∧
      8 * e * interpolatedFixedProfile γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico γ e
  have h1 : 0 ≤ 1 - cutoffFraction γ e := by linarith
  have hg := gamma_eq_of_cutoff_parts hγ he
  rcases le_or_gt (cutoffIndex γ e) i with hib | hib
  · have hb : (cutoffIndex γ e : ℝ) ≤ i := by exact_mod_cast hib
    rw [fixed_profile_zero_of_cutoff_le hib, mul_zero, max_eq_right (by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he])]
    exact ⟨by norm_num, by positivity⟩
  · obtain ⟨s, hs⟩ : ∃ s, cutoffIndex γ e = i + s + 1 := ⟨cutoffIndex γ e - i - 1, by omega⟩
    have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
    rw [hs] at hg
    push_cast at hg
    have h2 : γ - 4 * e * (i + 1 / 2) = 4 * e * (s + cutoffFraction γ e) := by linear_combination hg
    have h3 : γ - 4 * e * i = 4 * e * (s + cutoffFraction γ e) + 2 * e := by linear_combination hg
    rw [fixed_profile_at_offset hs, h2, h3, max_eq_left (by positivity), max_eq_left (by positivity)]
    constructor <;> nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 h1),
      mul_nonneg (mul_self_nonneg e) (sq_nonneg (cutoffFraction γ e)), mul_nonneg (mul_self_nonneg e) hs0,
      mul_self_nonneg e]

private theorem fixed_profile_le_sq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * interpolatedFixedProfile γ e i ≤ γ ^ 2 :=
  (scaled_fixed_profile_le_sq hγ he i).2.trans
    (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (by positivity)) hγ) 2)

/-- Every finite theta iterate lies below the interpolated fixed profile for nonnegative input and positive step size. -/
theorem theta_iterate_le_fixed_profile {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) N : geometricIteration γ e N ≤ interpolatedFixedProfile γ e := by
  induction N with
  | zero =>
    obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico γ e
    have : 0 ≤ 1 - cutoffFraction γ e := by linarith
    exact fun i ↦ by unfold interpolatedFixedProfile truncatedQuadraticProfile; positivity
  | succ n ih =>
    rw [geometric_iteration_succ_eq_theta_series, ← theta_series_interpolated_fixed hγ he]
    exact theta_series_mono_input le_rfl ih

/-- The theta iterate vanishes at every index at or beyond the rounded cutoff for positive step size. -/
theorem theta_iterate_zero_of_floor_le {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) N {i : ℕ}
    (hi : cutoffIndex γ e ≤ i) : geometricIteration γ e N i = 0 :=
  le_antisymm ((theta_iterate_le_fixed_profile hγ he N i).trans (fixed_profile_zero_of_cutoff_le hi).le) (geometric_iteration_nonneg γ e N i)


/-- The barrier radius extends the natural cutoff by two indices. -/
def barrierRadius (γ e : ℝ) := cutoffIndex γ e + 2

/-- The quadratic barrier weight subtracts the square of the half-shifted index from the squared barrier radius. -/
def barrierWeight (γ e : ℝ) (i : ℕ) := (barrierRadius γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

/-- The contraction rate is one minus the reciprocal of twice the squared barrier radius. -/
def contractionRate (γ e : ℝ) := 1 - 1 / (2 * (barrierRadius γ e : ℝ) ^ 2)

namespace ThetaContraction

/-- The difference between ordered theta updates is bounded by the weighted average of the neighboring input differences. -/
theorem theta_sub_le_neighbor_average {γ e} {om otherProfile} (h : om ≤ otherProfile) i :
    thetaSeries γ e otherProfile i - thetaSeries γ e om i ≤
      ((otherProfile (i - 1) - om (i - 1)) + 2 * (otherProfile i - om i) + (otherProfile (i + 1) - om (i + 1))) / 4 := by
  have hp : finPredSaturating γ otherProfile i - finPredSaturating γ om i = otherProfile (i - 1) - om (i - 1) := by
    unfold finPredSaturating
    split_ifs with hi <;> simp [hi]
  have := h i
  have := h (i - 1)
  have := h (i + 1)
  unfold thetaSeries backwardAverageProfile forwardAverageProfile
  simp only [max_def]
  split_ifs <;> linarith

theorem cast_barrier_radius (γ e : ℝ) : (barrierRadius γ e : ℝ) = cutoffIndex γ e + 2 := by
  simp [barrierRadius]

theorem barrier_weight_le_radius_sq (γ e : ℝ) (i : ℕ) : barrierWeight γ e i ≤ (barrierRadius γ e : ℝ) ^ 2 :=
  sub_le_self _ (sq_nonneg _)

theorem one_le_barrier_weight {γ e : ℝ} {i : ℕ} (hi : i ≤ cutoffIndex γ e) : 1 ≤ barrierWeight γ e i := by
  have : (i : ℝ) ≤ cutoffIndex γ e := by exact_mod_cast hi
  rw [barrierWeight, cast_barrier_radius]
  nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]

/-- The weighted neighboring average of the barrier weight equals its central value minus one half. -/
theorem barrier_average_eq_sub_half (γ e : ℝ) (i : ℕ) :
    (barrierWeight γ e (i - 1) + 2 * barrierWeight γ e i + barrierWeight γ e (i + 1)) / 4 =
      barrierWeight γ e i - 1 / 2 := by
  rcases i with _ | i <;> simp only [barrierWeight, zero_tsub, add_tsub_cancel_right] <;> push_cast <;> ring

theorem contraction_rate_nonneg (γ e : ℝ) : 0 ≤ contractionRate γ e := by
  rw [contractionRate, cast_barrier_radius, sub_nonneg, div_le_one (by positivity)]
  nlinarith [((cutoffIndex γ e).cast_nonneg : (0 : ℝ) ≤ cutoffIndex γ e)]

theorem barrier_sub_half_le_rate_mul (γ e : ℝ) (i : ℕ) :
    (barrierWeight γ e (i - 1) + 2 * barrierWeight γ e i + barrierWeight γ e (i + 1)) / 4 ≤
      contractionRate γ e * barrierWeight γ e i := by
  have hM : 0 < (barrierRadius γ e : ℝ) ^ 2 := by rw [cast_barrier_radius]; positivity
  have h1 := barrier_weight_le_radius_sq γ e i
  have h2 : 1 / (2 * (barrierRadius γ e : ℝ) ^ 2) * barrierWeight γ e i ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  rw [barrier_average_eq_sub_half, contractionRate]
  linarith

end ThetaContraction

open ThetaContraction

/-- The difference between the fixed profile and the finite theta iterate decays geometrically with the quadratic barrier weight. -/
theorem fixed_sub_iterate_le_geometric {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) n {i}
    (hi : i ≤ cutoffIndex γ e) :
    8 * e * (interpolatedFixedProfile γ e i - geometricIteration γ e n i) ≤
      γ ^ 2 * contractionRate γ e ^ n * barrierWeight γ e i := by
  have hρ := contraction_rate_nonneg γ e
  induction n generalizing i with
  | zero =>
    show 8 * e * (_ - 0) ≤ _
    nlinarith [fixed_profile_le_sq hγ he i, one_le_barrier_weight hi, sq_nonneg γ]
  | succ n ih =>
    by_cases hib : cutoffIndex γ e ≤ i
    · rw [fixed_profile_zero_of_cutoff_le hib, theta_iterate_zero_of_floor_le hγ he _ hib, sub_self, mul_zero]
      exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_barrier_weight hi))
    · have ht := theta_sub_le_neighbor_average (γ := γ) (e := e) (theta_iterate_le_fixed_profile hγ he n) i
      rw [theta_series_interpolated_fixed hγ he] at ht
      rw [geometric_iteration_succ_eq_theta_series, pow_succ _ n]
      have := ih (i := i - 1) (by omega)
      have := ih (i := i) (by omega)
      have := ih (i := i + 1) (by omega)
      linarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 8 * e),
        mul_le_mul_of_nonneg_left (barrier_sub_half_le_rate_mul γ e i)
          (by positivity : 0 ≤ γ ^ 2 * contractionRate γ e ^ n)]

def core_existence_of_weak_reduction (B : ℕ) := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

/-- After the prescribed number of iterations, the scaled theta profile lies between explicit shifted and unshifted truncated squares. -/
theorem theta_iterate_quadratic_bounds {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNondegeneracyBound : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (hGammaMulBlockLe : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n} (hn : core_existence_of_weak_reduction B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * geometricIteration γ e n i ∧
      8 * e * geometricIteration γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have : 0 ≤ geometricIteration γ e n i := geometric_iteration_nonneg γ e n i
  have hsq := (scaled_fixed_profile_le_sq hNondegeneracyBound he0 i).1
  refine ⟨?_, (mul_le_mul_of_nonneg_left (theta_iterate_le_fixed_profile hNondegeneracyBound he0 n i)
    (by positivity)).trans (scaled_fixed_profile_le_sq hNondegeneracyBound he0 i).2⟩
  rcases le_or_gt (γ - 4 * e * (i + 1 / 2) - e) 0 with hae | hae
  · rw [max_eq_right hae]
    nlinarith
  rw [max_eq_left hae.le]
  rw [max_eq_left (by linarith)] at hsq
  rcases le_or_gt i (cutoffIndex γ e) with hib | hib
  · have : γ ^ 2 * contractionRate γ e ^ n * barrierWeight γ e i ≤ e ^ 2 := by
      have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
      have hρ := contraction_rate_nonneg γ e
      have hW := zero_le_one.trans (one_le_barrier_weight hib)
      have h0 : (0 : ℝ) < barrierRadius γ e := by rw [cast_barrier_radius]; positivity
      have hb : (cutoffIndex γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := Nat.floor_le (by positivity)
      have hR : (barrierRadius γ e : ℝ) ≤ B + 4 := by rw [cast_barrier_radius]; linarith
      have hL : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
      have hq : contractionRate γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
        calc contractionRate γ e ^ n ≤ Real.exp (-(1 / (2 * (barrierRadius γ e : ℝ) ^ 2))) ^ n :=
              pow_le_pow_left₀ hρ (Real.one_sub_le_exp_neg _) n
          _ = Real.exp (-(n / (2 * (barrierRadius γ e : ℝ) ^ 2))) := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
          _ ≤ Real.exp (-Real.log (24 * ((B : ℝ) + 4) ^ 4)) := by
              gcongr
              rw [le_div_iff₀ (by positivity)]
              have : (core_existence_of_weak_reduction B : ℝ) ≤ n := by exact_mod_cast hn
              unfold core_existence_of_weak_reduction at this
              have := Nat.le_ceil (2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4))
              nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hR 2) hL]
          _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      have s1 := mul_le_mul (mul_le_mul_of_nonneg_left hq (sq_nonneg γ))
        ((barrier_weight_le_radius_sq γ e i).trans (pow_le_pow_left₀ h0.le hR 2)) hW (by positivity)
      have s2 : γ ^ 2 * (24 * ((B : ℝ) + 4) ^ 4)⁻¹ * ((B : ℝ) + 4) ^ 2 = γ ^ 2 / (24 * ((B : ℝ) + 4) ^ 2) := by
        field_simp
      have : γ ^ 2 / (24 * ((B : ℝ) + 4) ^ 2) ≤ e ^ 2 := by
        rw [he, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul (by nlinarith : γ ^ 2 ≤ 49 / 9) (by nlinarith : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * ((B : ℝ) + 4) ^ 2)
          (sq_nonneg _) (by norm_num)]
      linarith
    nlinarith [fixed_sub_iterate_le_geometric hNondegeneracyBound he0 n hib]
  · rw [fixed_profile_zero_of_cutoff_le hib.le, mul_zero] at hsq
    nlinarith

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

private lemma box_scale_cast B₁ : (boxScale B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold boxScale; push_cast; ring

private lemma box_scale_pos B₁ : (0 : ℝ) < boxScale B₁ := by
  rw [box_scale_cast]; positivity

private lemma box_step_pos (B : ℕ) : 0 < boxStep B := by
  unfold boxStep; positivity

private lemma box_intercept_pos (B : ℕ) : 0 < boxIntercept B := by
  unfold boxIntercept; positivity

private lemma box_intercept_le_seven_thirds {B : ℕ} (hB : 2 ≤ B) : boxIntercept B ≤ 7 / 3 := by
  have hCellRewriteBounds : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold boxIntercept
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma box_coefficient_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) :=
  mul_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by unfold boxStep; positivity)

open Real in
private lemma sum_log_edge_sizes_le (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, log (1 + 1 / (B : ℝ)) ≤ log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
      exact log_nonneg (by norm_num)
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have : log ((n : ℝ) + 1) + log (1 + 1 / ((n + 1 : ℕ) : ℝ)) = log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← log_mul (by positivity) (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

theorem box_profile_antitone_index (B₁ : ℕ) μ : Antitone (weightedBoxProfile B₁ μ) := fun i j hij ↦
  Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left (theta_iterate_antitone_index _ _ _ hij) (box_coefficient_nonneg B)

theorem box_profile_antitone_mu (B₁ i : ℕ) : Antitone fun μ : ℝ ↦ weightedBoxProfile B₁ μ i := fun μ ν hμν ↦
  Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left
    (theta_iterate_monotone_gamma _ _ (by unfold boxGamma; gcongr) i) (box_coefficient_nonneg B)

open Finset Real in
/-- The logarithmically weighted sum of box iterates is bounded by the uniform profile height for nonnegative inputs. -/
theorem box_profile_le_height_bound {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ} (hμ : 0 ≤ μ) i :
    weightedBoxProfile B₁ μ i ≤ profileHeightBound B₁ := by
  unfold weightedBoxProfile profileHeightBound
  calc _ ≤ ∑ B ∈ Icc 2 B₁, log (1 + 1 / (B : ℝ)) * 6 :=
        sum_le_sum fun B hB ↦ by
          have he := box_step_pos B
          have h0 : 0 ≤ boxGamma B₁ B μ := le_max_right _ _
          have h1 : boxGamma B₁ B μ ≤ boxIntercept B := max_le (sub_le_self _ (by positivity)) (box_intercept_pos B).le
          have := box_intercept_le_seven_thirds (mem_Icc.mp hB).1
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left (theta_iterate_le_fixed_profile h0 he
            (core_existence_of_weak_reduction B) i) (by linarith : (0 : ℝ) ≤ 8 * boxStep B), fixed_profile_le_sq h0 he i])
            (log_nonneg (le_add_of_nonneg_right (by positivity)))
    _ ≤ 6 * log (boxScale B₁) := by
        rw [← sum_mul]
        have : (B₁ : ℝ) + 1 ≤ boxScale B₁ := by rw [box_scale_cast]; linarith [(B₁.cast_nonneg : (0 : ℝ) ≤ B₁)]
        linarith [(sum_log_edge_sizes_le B₁).trans (log_le_log (by positivity) this)]

/-- The weighted box profile vanishes when the input reaches one third of the box scale. -/
theorem box_profile_eq_zero_of_mu_ge {B₁ : ℕ} {μ} (hμ : (boxScale B₁ : ℝ) / 3 ≤ μ) i :
    weightedBoxProfile B₁ μ i = 0 := by
  unfold weightedBoxProfile
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / boxScale B₁ := by
    rw [le_div_iff₀ (box_scale_pos B₁)]
    nlinarith
  have h2 : boxIntercept B ≤ 4 * (B : ℝ) / 3 := by
    rw [boxIntercept, div_le_iff₀ (by positivity)]
    nlinarith
  have hγ : boxGamma B₁ B μ ≤ 0 := max_le (by linarith) le_rfl
  rw [theta_iterate_eq_zero_of_nonpos hγ (box_step_pos B).le]
  simp

open Finset in
/-- The weighted box profile vanishes once the index reaches one eighth of the box scale plus two. -/
theorem box_profile_eq_zero_of_index_ge {B₁ : ℕ} {μ} (hμ : 0 < μ) {i : ℕ}
    (hi : (boxScale B₁ : ℝ) / 8 + 2 ≤ i) : weightedBoxProfile B₁ μ i = 0 := by
  unfold weightedBoxProfile
  refine sum_eq_zero fun B hB ↦ ?_
  have : (2 : ℝ) ≤ B := by exact_mod_cast (mem_Icc.mp hB).1
  have hB' : (B : ℝ) ≤ B₁ := by exact_mod_cast (mem_Icc.mp hB).2
  have := box_scale_pos B₁
  have he := box_step_pos B
  have h0 : 0 ≤ boxGamma B₁ B μ := le_max_right _ _
  have h1 : boxGamma B₁ B μ * ((B : ℝ) + 1) < B + 5 :=
    (lt_div_iff₀ (by positivity)).mp (max_lt (sub_lt_self _ (by positivity)) (box_intercept_pos B))
  have h2 : boxGamma B₁ B μ / (4 * boxStep B) = boxGamma B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold boxStep
    field_simp
    ring
  rw [box_scale_cast] at hi
  have hfix : cutoffIndex (boxGamma B₁ B μ) (boxStep B) < i + 1 :=
    (Nat.floor_lt (by positivity)).mpr (by rw [h2]; push_cast; linarith)
  rw [theta_iterate_zero_of_floor_le h0 he _ (by omega)]
  simp


def digitKernelEnergy (m v u : ℝ) := ENNReal.ofReal ((max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 / u)

def supportedEntropyProfile (m v μ : ℝ) := ∫⁻ u in Ioo 0 (μ / 2), digitKernelEnergy m v u

theorem entropy_integrand_zero_of_nonpos {m v u} (h : 1 - 2 * u - 4 * v / (m * u) ≤ 0) :
    digitKernelEnergy m v u = 0 := by
  simp [digitKernelEnergy, max_eq_right h]

theorem supported_entropy_antitone_v {m v v'} (hm : 0 < m) (statusFlagWeight : v ≤ v') μ :
    supportedEntropyProfile m v' μ ≤ supportedEntropyProfile m v μ :=
  setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal (by have := hu.1; gcongr)

open Real in
theorem supported_entropy_le_log_ratio {m v μ} (hm : 0 < m) (statusFlagWeight : 0 < v) (hμ : 0 < μ) :
    supportedEntropyProfile m v μ ≤ ENNReal.ofReal (log (m * min μ 1 / (8 * v))) := by
  have ha : 0 < 4 * v / m := by positivity
  refine (setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_).trans ((setLIntegral_le_lintegral _ _).trans
    ((lintegral_indicator (measurableSet_Ioo (a := 4 * v / m) (b := min μ 1 / 2))
      fun u ↦ ENNReal.ofReal (1 / u)).trans_le ?_))
  · have hu0 := hu.1
    have : 0 ≤ 4 * v / (m * u) := by positivity
    rw [indicator_apply]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_one₀ (le_max_right _ _)
        (max_le (by linarith) zero_le_one)) hu0.le)
    · refine (entropy_integrand_zero_of_nonpos (not_lt.1 fun H ↦ h ⟨?_, ?_⟩)).le
      · rw [div_lt_iff₀ hm]
        linarith [(div_lt_one (by positivity)).1 (by linarith : 4 * v / (m * u) < 1)]
      · rw [lt_div_iff₀ two_pos]
        exact lt_min (by linarith [hu.2]) (by linarith)
  rcases le_or_gt (min μ 1 / 2) (4 * v / m) with h | h
  · simp [Ioo_eq_empty_of_le h]
  rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h.le, integral_one_div_of_pos ha (ha.trans h),
    show min μ 1 / 2 / (4 * v / m) = m * min μ 1 / (8 * v) by field_simp; ring]
  · exact (ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id
      fun x hx ↦ (ha.trans_le hx.1).ne')).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ (one_div_pos.2 (ha.trans hu.1)).le

def depth m c μ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ}).toReal

open Real in
theorem entropy_superlevel_subset_ioo {m c μ v} (hm : 0 < m) (hv : 0 < v)
    (h : ENNReal.ofReal c < supportedEntropyProfile m v μ) :
    v < m * min μ 1 / 8 ∧ v < m / 8 * min μ 1 * exp (-c) := by
  have hμ : 0 < μ := by
    by_contra h'
    simp [supportedEntropyProfile, Ioo_eq_empty_of_le (by linarith : μ / 2 ≤ 0)] at h
  obtain ⟨h1, h2⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 (h.trans_le (supported_entropy_le_log_ratio hm hv hμ))
  rw [lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)] at h1 h2
  rw [exp_zero] at h2
  rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos c)]
  constructor <;> linarith

theorem volume_entropy_superlevel_le {m c μ b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, 0 < v → ENNReal.ofReal c < supportedEntropyProfile m v μ → v < b) : depth m c μ ≤ b :=
  calc depth m c μ ≤ (volume (Ioo 0 b)).toReal :=
        ENNReal.toReal_mono (by simp) (measure_mono fun v ⟨hv, h'⟩ ↦ ⟨hv, h v hv h'⟩)
    _ = b := by simp [hb]

theorem volume_entropy_superlevel_ne_top {m} (hm : 0 < m) c μ :
    volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ} ≠ ⊤ :=
  ne_top_of_le_ne_top measure_Ioo_lt_top.ne
    (measure_mono fun v ⟨hv, h⟩ ↦ ⟨hv, (entropy_superlevel_subset_ioo hm hv h).1⟩)

theorem depth_le_scaled_min_div_eight {m c μ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 :=
  volume_entropy_superlevel_le (by positivity) fun _ hv h ↦ (entropy_superlevel_subset_ioo hm hv h).1

theorem depth_monotone_mu {m c} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := fun μ μ' h ↦
  ENNReal.toReal_mono (volume_entropy_superlevel_ne_top hm c μ')
    (measure_mono fun v ⟨hv, hlt⟩ ↦ ⟨hv, hlt.trans_le (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith)))⟩)

theorem depth_antitone_threshold {m} (hm : 0 < m) μ : Antitone fun c : ℝ ↦ depth m c μ := fun c c' h ↦
  ENNReal.toReal_mono (volume_entropy_superlevel_ne_top hm c μ)
    (measure_mono fun v ⟨hv, hlt⟩ ↦ ⟨hv, (ENNReal.ofReal_le_ofReal h).trans_lt hlt⟩)

/-- Every positive parameter strictly below the depth has supported entropy greater than the threshold. -/
theorem lt_supported_entropy_of_lt_depth {m c μ v : ℝ} (hm : 0 < m) (statusFlagWeight : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < supportedEntropyProfile m v μ := by
  by_contra hle
  exact h.not_ge (volume_entropy_superlevel_le statusFlagWeight.le fun w _ h' ↦
    not_le.1 fun hwv ↦ hle (h'.trans_le (supported_entropy_antitone_v hm hwv μ)))

theorem le_depth_of_lt_supported_entropy {m c μ v : ℝ} (hm : 0 < m) (statusFlagWeight : 0 < v)
    (h : ENNReal.ofReal c < supportedEntropyProfile m v μ) : v ≤ depth m c μ :=
  calc v = (volume (Ioc 0 v)).toReal := by simp [statusFlagWeight.le]
    _ ≤ depth m c μ := ENNReal.toReal_mono (volume_entropy_superlevel_ne_top hm c μ)
        (measure_mono fun w ⟨hw, hwv⟩ ↦ ⟨hw, h.trans_le (supported_entropy_antitone_v hm hwv μ)⟩)

open Real in
private theorem depth_le_exp_bound_all_thresholds {m c μ} (hm : 0 < m) (hμ : 0 < μ) :
    depth m c μ ≤ m / 8 * min μ 1 * exp (-c) :=
  volume_entropy_superlevel_le (by positivity) fun _ hv h ↦ (entropy_superlevel_subset_ioo hm hv h).2

theorem integrable_on_depth_ioi {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    IntegrableOn (fun c : ℝ ↦ depth m c μ) (Ioi 0) :=
  ((integrableOn_exp_neg_Ioi 0).const_mul (m / 8 * min μ 1)).mono'
    (depth_antitone_threshold hm μ).measurable.aestronglyMeasurable (ae_of_all _ fun c ↦
      (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le (depth_le_exp_bound_all_thresholds hm hμ))

/-- The layer cake identity expresses the integral of depth as the real value of the supported entropy integral. -/
private theorem integral_depth_eq_lintegral_entropy {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = (∫⁻ v in Ioi 0, supportedEntropyProfile m v μ).toReal := by
  have hfin v (hv : 0 < v) : supportedEntropyProfile m v μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supported_entropy_le_log_ratio hm hv hμ)
  rw [setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ (ENNReal.ofReal_toReal (hfin v hv)).symm,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun v ↦ ENNReal.toReal_nonneg)
      (Antitone.measurable fun v v' h ↦ supported_entropy_antitone_v hm h μ).ennreal_toReal.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := (depth m · μ)) (ae_of_all _ fun c ↦ ENNReal.toReal_nonneg)
      (depth_antitone_threshold hm μ).measurable.aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
  rw [Measure.restrict_apply' measurableSet_Ioi, depth,
    ENNReal.ofReal_toReal (volume_entropy_superlevel_ne_top hm c μ)]
  congr 1
  exact Set.ext fun v ↦ and_comm.trans (and_congr_left fun hv ↦
    ENNReal.ofReal_lt_iff_lt_toReal hc.le (hfin v hv))

private theorem measurable_entropy_integrand_prod m :
    Measurable fun p : ℝ × ℝ ↦ digitKernelEnergy m p.1 p.2 := by
  unfold digitKernelEnergy
  fun_prop

/-- Integrating the entropy integrand over the positive parameter gives a scaled cubic positive part. -/
private theorem lintegral_entropy_integrand_eq_cubic {m u} (hm : 0 < m) (hu : 0 < u) :
    ∫⁻ v in Ioi 0, digitKernelEnergy m v u = ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) := by
  unfold digitKernelEnergy
  simp_rw [← div_mul_eq_mul_div]
  set k := 4 / (m * u) with hk'
  have hk : 0 < k := by positivity
  set a := 1 - 2 * u
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun v hv ↦ by
      simp [max_eq_right (by nlinarith [mem_Ioi.1 hv] : a - k * v ≤ 0)]]
    simp
  have hT : 0 < a / k := div_pos ha hk
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun v hv ↦ by
      simp [max_eq_right (by linarith [(div_lt_iff₀ hk).1 hv] : a - k * v ≤ 0)],
    lintegral_zero, add_zero,
    setLIntegral_congr_fun measurableSet_Ioc (g := fun v ↦ ENNReal.ofReal ((a - k * v) ^ 2 / u))
      fun v hv ↦ by rw [max_eq_left (by linarith [(le_div_iff₀ hk).1 hv.2])],
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (by filter_upwards with v; positivity),
    ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ (a - k * v) ^ 3 * (-1 / (3 * k * u)))
      (fun x _ ↦ by
        convert (((hasDerivAt_id' x).const_mul k).const_sub a |>.pow 3).mul_const (-1 / (3 * k * u)) using 1
        field_simp
        ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _), max_eq_left ha.le, hk']
  congr 1
  field_simp
  ring

private theorem lintegral_cubic_eq_quartic {m s} (hm : 0 < m) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    ∫⁻ u in Ioc 0 s, ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) =
      ENNReal.ofReal (m / 96 * (1 - (1 - 2 * s) ^ 4)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun u ↦ ENNReal.ofReal (m * (1 - 2 * u) ^ 3 / 12))
      fun u hu ↦ by rw [max_eq_left (by linarith [hu.2])],
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have : 0 ≤ 1 - 2 * u := by linarith [hu.2]
        positivity),
    ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ (1 - 2 * u) ^ 4 * (-m / 96))
      (fun x _ ↦ by
        convert (((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub 1 |>.pow 4).mul_const (-m / 96) using 1
        push_cast
        ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  ring

/-- The positive-parameter integral of the supported entropy profile is the extended real image of an explicit truncated quartic expression. -/
private theorem lintegral_supported_entropy_eq_quartic {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫⁻ v in Ioi 0, supportedEntropyProfile m v μ = ENNReal.ofReal (m / 96 * (1 - (max (1 - μ) 0) ^ 4)) := by
  unfold supportedEntropyProfile
  rw [lintegral_lintegral_swap (measurable_entropy_integrand_prod m).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ lintegral_entropy_integrand_eq_cubic hm hu.1,
    setLIntegral_congr Ioo_ae_eq_Ioc]
  rcases le_or_gt μ 1 with h1 | h1
  · rw [lintegral_cubic_eq_quartic hm (by positivity) (by linarith),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 - μ)]
    congr 2
    ring
  · rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 : ℝ) / 2 ≤ μ / 2),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      lintegral_cubic_eq_quartic hm (by norm_num) le_rfl,
      setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) fun u hu ↦ by
        simp [max_eq_right (by linarith [hu.1] : 1 - 2 * u ≤ 0)],
      lintegral_zero, add_zero, max_eq_right (by linarith : 1 - μ ≤ 0)]
    norm_num

/-- The integral of depth over positive thresholds equals the scale divided by ninety-six times the truncated quartic expression. -/
theorem integral_depth_eq_quartic {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = m / 96 * (1 - (max (1 - μ) 0) ^ 4) := by
  rw [integral_depth_eq_lintegral_entropy hm hμ, lintegral_supported_entropy_eq_quartic hm hμ,
    ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)))

open Real in
/-- The depth integral above a threshold exceeding the logarithmic scale is bounded by the smaller of the input and one. -/
theorem integral_depth_tail_le_min {m μ Ω} (hm : 1 ≤ m) (hμ : 0 < μ) (hSampleInhabitation : log m ≤ Ω) :
    ∫ c in Ioi Ω, depth m c μ ≤ min μ 1 := by
  have hm0 : 0 < m := by linarith
  have : m * exp (-Ω) ≤ 1 := by
    rw [← exp_log hm0, ← exp_add]
    exact exp_le_one_iff.2 (by linarith)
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
  have hm0 : 0 < m := by rw [hm]; positivity
  have hz : ∀ a ≤ 4 * μ / m, ∫⁻ u in Ioc 0 a, digitKernelEnergy m (j * μ) u = 0 := fun a ha ↦
    (setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ entropy_integrand_zero_of_nonpos (by
      have := hu.1
      have := (le_div_iff₀ hm0).1 (hu.2.trans ha)
      have : 1 ≤ 4 * (j * μ) / (m * u) :=
        (one_le_div (by positivity)).2 (by nlinarith [(Nat.one_le_cast.2 hj : (1 : ℝ) ≤ j)])
      linarith)).trans lintegral_zero
  rw [supportedEntropyProfile, setLIntegral_congr Ioo_ae_eq_Ioc,
    show μ / 2 = (2 * (B₁ : ℝ) + 2) * μ / m by rw [hm, eq_div_iff (by positivity)]; ring]
  clear hm
  induction B₁ with
  | zero => rw [hz _ (by gcongr; norm_num)]; simp
  | succ N ih =>
    rcases N with _ | N
    · rw [hz _ (by norm_num)]; simp
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, setLIntegral_congr Ioo_ae_eq_Ioc,
      show 2 * ((N + 1 + 1 : ℕ) : ℝ) * μ / m = (2 * ((N + 1 : ℕ) : ℝ) + 2) * μ / m by push_cast; ring,
      ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (by positivity) (div_le_div_of_nonneg_right (by push_cast; linarith) hm0.le)]

/-- The logarithmic measure of a box interval equals the logarithm of one plus the reciprocal of its index. -/
theorem integral_inv_box_interval_eq_log {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) :
    ∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), u⁻¹ = Real.log (1 + 1 / B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by gcongr; linarith),
    integral_inv_of_pos (by positivity) (by positivity)]
  congr 1
  field_simp

end ShuktaAnalysis.StepBoxUnion
end
end
