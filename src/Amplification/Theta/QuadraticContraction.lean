module

public import Mathlib
public import PrimeEstimate.QuarticSmoothing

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

theorem ceil_le_twice_of_one_le {x} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

/-- The chosen multiple of a ceiling ratio satisfies upper and lower count bounds and a lower bound on the resulting step. -/
theorem ceil_ratio_multiple_bounds {c} {T lo hi lam} (hT : 100 ≤ T) (hlo : 0 < lo) (hWindowLowerEndpointLe : lo ≤ lam)
    (hConstructionWitness : lam ≤ 8 * T ^ 5 * hi) :
    (T ^ 24) ^ c ≤ ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ∧
      ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo / (4 * (T ^ 24) ^ c) ≤ lam / ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (one_le_pow₀ hSummationOrLowerBound)
  have hx1 := (one_le_div hlo).mpr hWindowLowerEndpointLe
  have hFirstConstraint := hx1.trans (le_ceil _)
  have hSecondConstraint := ceil_le_twice_of_one_le hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := le_ceil _
  have hComparisonInequality := ceil_le_twice_of_one_le hP1
  have hScaleSign := hlo.trans_le hWindowLowerEndpointLe
  have hkle : (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := by
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ (2 * (lam / lo)) * (2 * (T ^ 24) ^ c) :=
          mul_le_mul hSecondConstraint hComparisonInequality (cast_nonneg _) (by positivity)
      _ = 4 * (lam / lo) * (T ^ 24) ^ c := by ring
  have hIndexPos : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := by
    have : (0 : ℝ) < ⌈(T ^ 24) ^ c⌉₊ := by linarith
    exact mul_pos (by linarith) this
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · calc (T ^ 24) ^ c = 1 * (T ^ 24) ^ c := (one_mul _).symm
      _ ≤ (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := mul_le_mul hFirstConstraint hm1 (by positivity) (by linarith)
  · have hLargeTComparison : 32 * T ^ 5 ≤ 40 * T ^ 24 := by
      have : T ^ 5 ≤ T ^ 24 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
      have : 0 ≤ T ^ 5 := by positivity
      linarith
    have hUpperEndpointNonneg : 0 ≤ hi / lo := by
      have : 0 ≤ hi := by
        by_contra hneg
        have hneg := not_le.mp hneg
        have : 8 * T ^ 5 * hi < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
        linarith
      positivity
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := hkle
      _ ≤ 4 * (8 * T ^ 5 * hi / lo) * (T ^ 24) ^ c := by gcongr
      _ = (hi / lo) * (T ^ 24) ^ c * (32 * T ^ 5) := by ring
      _ ≤ (hi / lo) * (T ^ 24) ^ c * (40 * T ^ 24) := by gcongr
      _ = 40 * (hi / lo) * (T ^ 24) ^ (c + 1) := by ring
  · rw [div_le_div_iff₀ (by positivity) hIndexPos]
    calc lo * ((⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊) ≤ lo * (4 * (lam / lo) * (T ^ 24) ^ c) := by gcongr
      _ = lam * (4 * (T ^ 24) ^ c) := by field_simp

/-- The explicit lower cutoff count gives the required endpoint separation, count bounds and upper bound on its scaled step. -/
theorem lower_cutoff_count_bounds {c} {T lo hi} (hT : 100 ≤ T) (hlo : 0 < lo) (hlh : lo < hi) :
    8 * hi / lo + 1 ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      (T ^ 24) ^ c ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo ≤ 2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ)) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) *
          (2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ))) ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ hSummationOrLowerBound (by norm_num))
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have hx1 := (one_le_div hlo).mpr hlh.le
  have hFirstConstraint : hi / lo ≤ (⌈hi / lo⌉₊ : ℝ) := le_ceil _
  have hSecondConstraint := ceil_le_twice_of_one_le hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := le_ceil _
  have hComparisonInequality := ceil_le_twice_of_one_le hP1
  set a : ℝ := (⌈hi / lo⌉₊ : ℝ) with ha
  set m : ℝ := (⌈(T ^ 24) ^ c⌉₊ : ℝ) with hm
  set P : ℝ := (T ^ 24) ^ c with hP
  set x : ℝ := hi / lo with hx
  have ham := mul_le_mul hFirstConstraint (hP1.trans hm1) (by norm_num) (by linarith)
  have hCeilProductLeDoubled := mul_le_mul hSecondConstraint hComparisonInequality (by linarith) (by linarith)
  have hCastUpper : (2 : ℝ) ≤ 8 * a * m + 1 := by nlinarith
  have hIndexScalePositive : (0 : ℝ) < 8 * a * m + 1 := by linarith
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 8 * hi / lo = 8 * x := by rw [hx]; ring
    rw [this]; nlinarith
  · nlinarith
  · have hxP := one_le_mul_of_one_le_of_one_le hx1 hP1
    calc 8 * a * m + 1 ≤ 8 * ((2 * x) * (2 * P)) + x * P := by nlinarith
      _ = x * P * 33 := by ring
      _ ≤ x * P * (40 * T ^ 24) := by gcongr; linarith
      _ = 40 * x * (T ^ 24) ^ (c + 1) := by rw [hP]; ring
  · have := one_div_le_one_div_of_le (by norm_num) hCastUpper
    nlinarith
  · have heq : (8 * a * m + 1) * (2 * lo * (1 - 1 / (8 * a * m + 1))) = 16 * lo * (a * m) := by
      field_simp; ring
    rw [heq]
    have hRatioLogPos : lo * x = hi := by rw [hx]; field_simp
    calc 16 * lo * (a * m) ≤ 16 * lo * ((2 * x) * (2 * P)) := by gcongr
      _ = 64 * (lo * x) * P := by ring
      _ = 64 * hi * P := by rw [hRatioLogPos]
      _ ≤ 66 * hi * (P * T ^ 24) := by
          have hhi : 0 ≤ hi := by linarith
          have : P ≤ P * T ^ 24 := le_mul_of_one_le_right (by linarith) (by linarith)
          nlinarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by rw [hP]; ring

/-- The interval ratio and count bounds control the step from below and the relevant powers of the window scale from above. -/
theorem window_scale_powers_of_ratio_bounds {c C : ℕ} {S T lo hi lam : ℝ} {Y k : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hTS : T ^ 24 ≤ S) (hlo : 1 ≤ lo) (hlh : lo < hi) (hX : (S * hi / lo) ^ C ≤ lo)
    (hY : (hi * S) ^ C ≤ Y) (hConstructionWitness : 0 < lam) (hk : (k : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
    (ht : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (hLambdaLeScaledHi : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
    ((k : ℝ) * T ^ 24) ^ c ≤ lam / k ∧ lam ^ c ≤ Y ∧ lam ≤ hi * (T ^ 24) ^ (c + 2) := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ hSummationOrLowerBound (by norm_num))
  set R : ℝ := T ^ 24 with hCutoffDefinition
  have hS := hR.trans hTS
  have hPositiveMultiplicity : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have hx1 := (one_le_div hPositiveMultiplicity).mpr hlh.le
  have hRatioFactorization : S * hi / lo = S * (hi / lo) := by ring
  have hScaleLeScaledRatio : S ≤ S * hi / lo := by rw [hRatioFactorization]; exact le_mul_of_one_le_right (by linarith) hx1
  set X : ℝ := S * hi / lo with hGrowthVariableDef
  have hHundredLeX := hS.trans hScaleLeScaledRatio
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hRadiusLeX := hTS.trans hScaleLeScaledRatio
  have hRealTermsNonneg : (c + 3) * c + (c + 1) ≤ C := by nlinarith
  have hComplexTermsNonneg : (c + 2) * c ≤ C := by nlinarith
  have hLambdaLeHiMulPower : lam ≤ hi * R ^ (c + 2) := by
    calc lam ≤ 66 * hi * R ^ (c + 1) := hLambdaLeScaledHi
      _ ≤ R * hi * R ^ (c + 1) := by gcongr; linarith
      _ = hi * R ^ (c + 2) := by ring
  refine ⟨?_, ?_, hLambdaLeHiMulPower⟩
  · have hScaleProductBound : (k : ℝ) * R ≤ X ^ (c + 3) := by
      calc (k : ℝ) * R ≤ 40 * (hi / lo) * R ^ (c + 1) * R := by gcongr
        _ = 40 * ((hi / lo) * R) * R ^ (c + 1) := by ring
        _ ≤ X * X * X ^ (c + 1) := by
            have h1 : (hi / lo) * R ≤ X := by
              have := mul_le_mul_of_nonneg_left hTS (by positivity : (0 : ℝ) ≤ hi / lo)
              calc (hi / lo) * R ≤ (hi / lo) * S := this
                _ = X := by rw [hRatioFactorization]; ring
            have h2 : R ^ (c + 1) ≤ X ^ (c + 1) := pow_le_pow_left₀ (by linarith) hRadiusLeX _
            gcongr; linarith
        _ = X ^ (c + 3) := by ring
    have hFourMulRPowLeXPow : 4 * R ^ c ≤ X ^ (c + 1) := by
      calc 4 * R ^ c ≤ X * X ^ c :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hRadiusLeX c) (by positivity) (by linarith)
        _ = X ^ (c + 1) := by ring
    have hNormOrOrbitWitness : X ^ ((c + 3) * c) * (4 * R ^ c) ≤ lo := by
      calc X ^ ((c + 3) * c) * (4 * R ^ c) ≤ X ^ ((c + 3) * c) * X ^ (c + 1) := by gcongr
        _ = X ^ ((c + 3) * c + (c + 1)) := (pow_add X _ _).symm
        _ ≤ X ^ C := pow_le_pow_right₀ hX1 hRealTermsNonneg
        _ ≤ lo := hX
    calc ((k : ℝ) * R) ^ c ≤ (X ^ (c + 3)) ^ c := pow_le_pow_left₀ (by positivity) hScaleProductBound c
      _ = X ^ ((c + 3) * c) := by rw [← pow_mul]
      _ ≤ lo / (4 * R ^ c) := by rw [le_div_iff₀ (by positivity)]; exact hNormOrOrbitWitness
      _ ≤ lam / k := ht
  · have hUniformNormBound : (1 : ℝ) ≤ hi * S := by nlinarith
    have hl : lam ≤ (hi * S) ^ (c + 2)     := by
      calc lam ≤ hi * R ^ (c + 2) := hLambdaLeHiMulPower
        _ ≤ hi * S ^ (c + 2) := by gcongr
        _ ≤ hi ^ (c + 2) * S ^ (c + 2)     := by
            gcongr; exact le_self_pow₀     hhi (by omega)
        _ = (hi * S) ^ (c + 2) := by ring
    calc lam ^ c ≤ ((hi * S) ^ (c + 2))    ^ c := pow_le_pow_left₀ hConstructionWitness.le hl c
      _ = (hi * S) ^ ((c + 2) * c) := by   rw [← pow_mul]
      _ ≤ (hi * S) ^ C := pow_le_pow_right₀ hUniformNormBound hComplexTermsNonneg
      _ ≤ Y := hY

end ShuktaAnalysis.IndicatorScaleEstimates
namespace ShuktaAnalysis.StepBoxUnion

open ShuktaAnalysis.AdjacentProfileAveraging

theorem theta_series_mono_input {γ γ' e} {om otherProfile} (hγ : γ ≤ γ') (hom : om ≤ otherProfile) :
    thetaSeries γ e om ≤ thetaSeries γ' e otherProfile := by
  intro i
  have hp : finPredSaturating γ om i ≤ finPredSaturating γ' otherProfile i := by
    unfold finPredSaturating
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : backwardAverageProfile γ e om i ≤ backwardAverageProfile γ' e otherProfile i := by
    unfold backwardAverageProfile
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : forwardAverageProfile e om i ≤ forwardAverageProfile e otherProfile i := by
    unfold forwardAverageProfile
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (backwardAverageProfile γ e om i + forwardAverageProfile e om i) / 2 ≤ (backwardAverageProfile γ' e otherProfile i + forwardAverageProfile e otherProfile i) / 2
  linarith

theorem theta_series_nonneg γ e om : 0 ≤ thetaSeries γ e om := by
  intro i
  have h1 : 0 ≤ backwardAverageProfile γ e om i := by unfold backwardAverageProfile; exact le_max_right _ _
  have h2 : 0 ≤ forwardAverageProfile e om i := by unfold forwardAverageProfile; exact le_max_right _ _
  show 0 ≤ (backwardAverageProfile γ e om i + forwardAverageProfile e om i) / 2
  linarith

theorem theta_series_max_zero γ e om : thetaSeries (max γ 0) e om = thetaSeries γ e om := by
  have h : ∀ i, finPredSaturating (max γ 0) om i = finPredSaturating γ om i := by
    intro i
    unfold finPredSaturating
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [thetaSeries, backwardAverageProfile, h]

theorem signed_basis_filtration_smul {τ} (hτ : 0 < τ) γ e om :
    thetaSeries (τ * γ) (τ * e) (τ • om) = τ • thetaSeries γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x ↦ by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : finPredSaturating (τ * γ) (τ • om) i = τ * finPredSaturating γ om i := by
    unfold finPredSaturating
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : backwardAverageProfile (τ * γ) (τ * e) (τ • om) i = τ * backwardAverageProfile γ e om i := by
    unfold backwardAverageProfile
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : forwardAverageProfile (τ * e) (τ • om) i = τ * forwardAverageProfile e om i := by
    unfold forwardAverageProfile
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [thetaSeries, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

/-- The theta update preserves nonnegative successive differences bounded by the positive part of the input parameter. -/
theorem theta_series_preserves_gap_bounds {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    i : 0 ≤ thetaSeries γ e om i - thetaSeries γ e om (i + 1) ∧
      thetaSeries γ e om i - thetaSeries γ e om (i + 1) ≤ max γ 0 := by
  have key : ∀ x y : ℝ, x ≤ y →
      0 ≤ max (y - e) 0 - max (x - e) 0 ∧ max (y - e) 0 - max (x - e) 0 ≤ y - x := by
    intro x y hxy
    constructor
    · have : max (x - e) 0 ≤ max (y - e) 0 := max_le_max (by linarith) le_rfl
      linarith
    · have h3 : max (y - e) 0 ≤ max (x - e) 0 + (y - x) := by
        apply max_le
        · have := le_max_left (x - e) 0
          linarith
        · have := le_max_right (x - e) 0
          linarith
      linarith
  have hSmulComponentMem : ∀ j, finPredSaturating γ om (j + 1) = om j := by
    intro j
    simp [finPredSaturating]
  have hY : ∀ j, forwardAverageProfile e om j = backwardAverageProfile γ e om (j + 1) := by
    intro j
    simp only [forwardAverageProfile, backwardAverageProfile, hSmulComponentMem]
  have hReplicationSlope : ∀ j, thetaSeries γ e om j = (backwardAverageProfile γ e om j + backwardAverageProfile γ e om (j + 1)) / 2 := by
    intro j
    simp only [thetaSeries, hY]
  have hs : 0 ≤ (finPredSaturating γ om i + om i) - (finPredSaturating γ om (i + 2) + om (i + 2)) ∧
      (finPredSaturating γ om i + om i) - (finPredSaturating γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 := hSmulComponentMem (i + 1)
    have a := h i
    have b := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : finPredSaturating γ om 0 = om 0 + max γ 0 := by simp [finPredSaturating]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 := hSmulComponentMem k
      have c := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, hComplexSumBound⟩ := hs
  have supportBits : 0 ≤ backwardAverageProfile γ e om i - backwardAverageProfile γ e om (i + 2) ∧
      backwardAverageProfile γ e om i - backwardAverageProfile γ e om (i + 2) ≤
        ((finPredSaturating γ om i + om i) - (finPredSaturating γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((finPredSaturating γ om (i + 2) + om (i + 2)) / 2) ((finPredSaturating γ om i + om i) / 2) (by linarith)
    simp only [backwardAverageProfile]
    constructor <;> linarith [this.1, this.2]
  have t1 := hReplicationSlope i
  have t2 := hReplicationSlope (i + 1)
  rw [t1, t2]
  constructor <;> linarith [supportBits.1, supportBits.2]

theorem geometric_iteration_succ_eq_theta_series γ e N : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' (thetaSeries γ e) N 0

theorem theta_iterate_zero_steps γ e : geometricIteration γ e 0 = 0 := rfl

theorem geometric_iteration_nonneg γ e N : 0 ≤ geometricIteration γ e N := by
  cases N with
  | zero => rw [theta_iterate_zero_steps]
  | succ N => rw [geometric_iteration_succ_eq_theta_series]; exact theta_series_nonneg _ _ _

theorem theta_iterate_monotone_gamma e N : Monotone fun γ : ℝ ↦ geometricIteration γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [theta_iterate_zero_steps, theta_iterate_zero_steps]
  | succ N ih => rw [geometric_iteration_succ_eq_theta_series, geometric_iteration_succ_eq_theta_series]; exact theta_series_mono_input h ih

theorem theta_iterate_eq_zero_of_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [geometric_iteration_succ_eq_theta_series, ih]
    funext i
    simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem theta_iterate_zero_error_scale {τ} (hτ : 0 < τ) γ e N : geometricIteration (τ * γ) (τ * e) N = τ • geometricIteration γ e N := by
  induction N with
  | zero => rw [theta_iterate_zero_steps, theta_iterate_zero_steps, smul_zero]
  | succ N ih => rw [geometric_iteration_succ_eq_theta_series, geometric_iteration_succ_eq_theta_series, ih, signed_basis_filtration_smul hτ]

/-- Every successive difference of a theta iterate lies between zero and the positive part of the input parameter. -/
theorem theta_iterate_gap_bounds γ e N i :
    0 ≤ geometricIteration γ e N i - geometricIteration γ e N (i + 1) ∧ geometricIteration γ e N i - geometricIteration γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [theta_iterate_zero_steps]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [geometric_iteration_succ_eq_theta_series]; exact theta_series_preserves_gap_bounds ih i

theorem theta_iterate_antitone_index γ e N : Antitone (geometricIteration γ e N) :=
  antitone_nat_of_succ_le fun i ↦ by linarith [(theta_iterate_gap_bounds γ e N i).1]

theorem continuous_theta_iterate_gamma e N i : Continuous fun γ : ℝ ↦ geometricIteration γ e N i := by
  induction N generalizing i with
  | zero => simp only [theta_iterate_zero_steps, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [geometric_iteration_succ_eq_theta_series, thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

/-- The natural cutoff is the floor of the input divided by four times the step plus one half. -/
def cutoffIndex (γ e : ℝ) := ⌊γ / (4 * e) + 1 / 2⌋₊

/-- The fractional part of the shifted ratio of the input to four times the step determines the interpolation weight. -/
def cutoffFraction (γ e : ℝ) := Int.fract (γ / (4 * e) + 1 / 2)

/-- The profile is a scaled square of the positive distance between the cutoff and the successor index. -/
def truncatedQuadraticProfile (e : ℝ) (b i : ℕ) := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

/-- The candidate fixed profile linearly interpolates two consecutive truncated quadratic profiles using the fractional cutoff. -/
def interpolatedFixedProfile (γ e : ℝ) (i : ℕ) :=
  (1 - cutoffFraction γ e) * truncatedQuadraticProfile e (cutoffIndex γ e) i + cutoffFraction γ e * truncatedQuadraticProfile e (cutoffIndex γ e + 1) i

theorem cutoff_fraction_mem_ico {γ e : ℝ} : 0 ≤ cutoffFraction γ e ∧ cutoffFraction γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem cutoff_index_add_fraction {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (cutoffIndex γ e : ℝ) + cutoffFraction γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold cutoffIndex cutoffFraction
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem gamma_eq_of_cutoff_parts {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((cutoffIndex γ e : ℝ) + cutoffFraction γ e) - 2 * e := by
  have hBasisEmbeddingOrPos := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [cutoff_index_add_fraction hγ he, mul_add, h4]
  ring

theorem fixed_profile_zero_of_cutoff_le {γ e : ℝ} {i : ℕ} (hi : cutoffIndex γ e ≤ i) : interpolatedFixedProfile γ e i = 0 := by
  unfold interpolatedFixedProfile truncatedQuadraticProfile
  have hb : (cutoffIndex γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((cutoffIndex γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((cutoffIndex γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem fixed_profile_at_offset {γ e : ℝ} {j s : ℕ} (h : cutoffIndex γ e = j + s + 1) :
    interpolatedFixedProfile γ e j =
      2 * e * ((1 - cutoffFraction γ e) * (s : ℝ) ^ 2 + cutoffFraction γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold interpolatedFixedProfile truncatedQuadraticProfile
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

/-- The shifted fixed profile at an interior index is an interpolation of the next two squared distances. -/
theorem shift_fixed_profile_at_offset {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s}
    (hs : cutoffIndex γ e = i + s + 1) :
    finPredSaturating γ (interpolatedFixedProfile γ e) i =
      2 * e * ((1 - cutoffFraction γ e) * ((s : ℝ) + 1) ^ 2 + cutoffFraction γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := gamma_eq_of_cutoff_parts hγ he
    have hb : (cutoffIndex γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show interpolatedFixedProfile γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, fixed_profile_at_offset hs]
    linear_combination hg
  · show interpolatedFixedProfile γ e k = _
    rw [fixed_profile_at_offset (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem shift_fixed_profile_le_of_cutoff_le {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i} (hi : cutoffIndex γ e ≤ i) :
    finPredSaturating γ (interpolatedFixedProfile γ e) i ≤ 2 * e * cutoffFraction γ e := by
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico (γ := γ) (e := e)
  rcases i with _ | k
  · have hWitnessSecondCondition : cutoffIndex γ e = 0 := by omega
    have hg := gamma_eq_of_cutoff_parts                    hγ he
    rw [hWitnessSecondCondition] at hg
    push_cast at hg
    show interpolatedFixedProfile γ e 0 + max γ 0 ≤        _
    rw [fixed_profile_zero_of_cutoff_le hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show interpolatedFixedProfile γ e k ≤ _
    by_cases hk : cutoffIndex γ e ≤ k
    · rw [fixed_profile_zero_of_cutoff_le hk]
      exact mul_nonneg (by linarith) hy0
    · rw [fixed_profile_at_offset (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

/-- The clipped left average of the interpolated profile equals an interpolation of consecutive integer products. -/
theorem left_average_fixed_profile_eq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s}
    (hs : cutoffIndex γ e = i + s + 1) :
    max ((finPredSaturating γ (interpolatedFixedProfile γ e) i + interpolatedFixedProfile γ e i) / 2 - e) 0 =
      2 * e * ((1 - cutoffFraction γ e) * ((s : ℝ) * (s + 1)) + cutoffFraction γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico (γ := γ) (e := e)
  have hOneSubFractionNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  rw [shift_fixed_profile_at_offset hγ he hs, fixed_profile_at_offset hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le hOneSubFractionNonneg) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

/-- The clipped right average of the interpolated profile equals an interpolation of consecutive integer products. -/
theorem right_average_fixed_profile_eq {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : cutoffIndex γ e = i + s + 1) :
    max ((interpolatedFixedProfile γ e i + interpolatedFixedProfile γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - cutoffFraction γ e) * (((s : ℝ) - 1) * s) + cutoffFraction γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico (γ := γ) (e := e)
  have hOneSubFractionNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  rcases s with _ | t
  · rw [fixed_profile_at_offset (s := 0) hs, fixed_profile_zero_of_cutoff_le (by omega : cutoffIndex γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [fixed_profile_at_offset hs,
      fixed_profile_at_offset (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le hOneSubFractionNonneg) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

/-- The interpolated quadratic profile is a fixed point of the theta update for nonnegative input and positive step size. -/
theorem theta_series_interpolated_fixed {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    thetaSeries γ e (interpolatedFixedProfile γ e) = interpolatedFixedProfile γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico (γ := γ) (e := e)
  show (max ((finPredSaturating γ (interpolatedFixedProfile γ e) i + interpolatedFixedProfile γ e i) / 2 - e) 0 +
      max ((interpolatedFixedProfile γ e i + interpolatedFixedProfile γ e (i + 1)) / 2 - e) 0) / 2 = interpolatedFixedProfile γ e i
  rcases le_or_gt (cutoffIndex γ e) i with hib | hib
  · have hP := shift_fixed_profile_le_of_cutoff_le hγ he hib
    have hErrorMulFractionLt : e * cutoffFraction γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [fixed_profile_zero_of_cutoff_le hib, fixed_profile_zero_of_cutoff_le (by omega : cutoffIndex γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, cutoffIndex γ e = i + s + 1 := ⟨cutoffIndex γ e - i - 1, by omega⟩
    rw [left_average_fixed_profile_eq hγ he hs, right_average_fixed_profile_eq he hs, fixed_profile_at_offset hs]
    ring

theorem interpolated_fixed_profile_nonneg {γ e} (he : 0 < e) i : 0 ≤ interpolatedFixedProfile γ e i := by
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico (γ := γ) (e := e)
  have hOneSubFractionNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  unfold interpolatedFixedProfile truncatedQuadraticProfile
  exact add_nonneg (mul_nonneg hOneSubFractionNonneg (by positivity)) (mul_nonneg hy0 (by positivity))

/-- The squared positive part at the half-shifted index bounds the scaled interpolated fixed profile from below. -/
theorem shifted_sq_le_scaled_fixed_profile {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * interpolatedFixedProfile γ e i := by
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico (γ := γ) (e := e)
  have hOneSubFractionNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  have hg := gamma_eq_of_cutoff_parts hγ he
  rcases le_or_gt (cutoffIndex γ e) i with hib | hib
  · have hb : (cutoffIndex γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [fixed_profile_zero_of_cutoff_le hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, cutoffIndex γ e = i + s + 1 := ⟨cutoffIndex γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + cutoffFraction γ e) := by
      linear_combination hg
    rw [fixed_profile_at_offset hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 hOneSubFractionNonneg)]

/-- The squared positive part at the given index bounds the scaled interpolated fixed profile from above. -/
theorem scaled_fixed_profile_le_sq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * interpolatedFixedProfile γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := cutoff_fraction_mem_ico (γ := γ) (e := e)
  have hg := gamma_eq_of_cutoff_parts hγ he
  rcases le_or_gt (cutoffIndex γ e) i with hib | hib
  · rw [fixed_profile_zero_of_cutoff_le hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, cutoffIndex γ e = i + s + 1 := ⟨cutoffIndex γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + cutoffFraction γ e) + 2 * e := by
      linear_combination hg
    rw [fixed_profile_at_offset hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (cutoffFraction γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

/-- Every finite theta iterate lies below the interpolated fixed profile for nonnegative input and positive step size. -/
theorem theta_iterate_le_fixed_profile {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) N : geometricIteration γ e N ≤ interpolatedFixedProfile γ e := by
  induction N with
  | zero => exact fun i ↦ interpolated_fixed_profile_nonneg he i
  | succ n ih =>
    have hs : geometricIteration γ e (n + 1) = thetaSeries γ e (geometricIteration γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc thetaSeries γ e (geometricIteration γ e n) ≤ thetaSeries γ e (interpolatedFixedProfile γ e) := theta_series_mono_input le_rfl ih
      _ = interpolatedFixedProfile γ e := theta_series_interpolated_fixed hγ he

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

theorem max_zero_sub_le_max_sub_zero {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem theta_iteration_step_eq γ e N : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' (thetaSeries γ e) N 0

/-- The difference between ordered theta updates is bounded by the weighted average of the neighboring input differences. -/
theorem theta_sub_le_neighbor_average {γ e} {om otherProfile} (h : om ≤ otherProfile) i :
    thetaSeries γ e otherProfile i - thetaSeries γ e om i ≤
      ((otherProfile (i - 1) - om (i - 1)) + 2 * (otherProfile i - om i) + (otherProfile (i + 1) - om (i + 1))) / 4 := by
  have hp : finPredSaturating γ otherProfile i - finPredSaturating γ om i = otherProfile (i - 1) - om (i - 1) := by
    unfold finPredSaturating
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : backwardAverageProfile γ e otherProfile i - backwardAverageProfile γ e om i ≤ ((otherProfile (i - 1) - om (i - 1)) + (otherProfile i - om i)) / 2 := by
    unfold backwardAverageProfile
    have h1 := h i
    have h2 := h (i - 1)
    have := max_zero_sub_le_max_sub_zero (a := (finPredSaturating γ otherProfile i + otherProfile i) / 2 - e) (b := (finPredSaturating γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : forwardAverageProfile e otherProfile i - forwardAverageProfile e om i ≤ ((otherProfile i - om i) + (otherProfile (i + 1) - om (i + 1))) / 2 := by
    unfold forwardAverageProfile
    have h1 := h i
    have h2 := h (i + 1)
    have := max_zero_sub_le_max_sub_zero (a := (otherProfile i + otherProfile (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold thetaSeries
  linarith

theorem cast_barrier_radius (γ e : ℝ) : (barrierRadius γ e : ℝ) = cutoffIndex γ e + 2 := by
  simp only [barrierRadius, Nat.cast_add, Nat.cast_ofNat]

theorem barrier_weight_le_radius_sq (γ e : ℝ) (i : ℕ) : barrierWeight γ e i ≤ (barrierRadius γ e : ℝ) ^ 2 := by
  simp only [barrierWeight]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem barrier_weight_nonneg {γ e : ℝ} {i : ℕ} (hi : i ≤ cutoffIndex γ e + 1) : 0 ≤ barrierWeight γ e i := by
  simp only [barrierWeight, cast_barrier_radius]
  have hi' : (i : ℝ) ≤ cutoffIndex γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ cutoffIndex γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ cutoffIndex γ e + 2)]

theorem one_le_barrier_weight {γ e : ℝ} {i : ℕ} (hi : i ≤ cutoffIndex γ e) : 1 ≤ barrierWeight γ e i := by
  simp only [barrierWeight, cast_barrier_radius]
  have hi' : (i : ℝ) ≤ cutoffIndex γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ cutoffIndex γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ cutoffIndex γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ cutoffIndex γ e + 1 / 2)]

open Nat in
/-- The weighted neighboring average of the barrier weight equals its central value minus one half. -/
theorem barrier_average_eq_sub_half (γ e : ℝ) (i : ℕ) :
    (barrierWeight γ e (i - 1) + 2 * barrierWeight γ e i + barrierWeight γ e (i + 1)) / 4 =
      barrierWeight γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [barrierWeight, zero_tsub, zero_add, cast_zero, cast_one]
    ring
  · simp only [barrierWeight, add_sub_cancel]
    push_cast
    ring

theorem contraction_rate_nonneg (γ e : ℝ) : 0 ≤ contractionRate γ e := by
  simp only [contractionRate, cast_barrier_radius]
  have h0 : (0 : ℝ) ≤ cutoffIndex γ e := by positivity
  have : 1 / (2 * ((cutoffIndex γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem barrier_sub_half_le_rate_mul (γ e : ℝ) (i : ℕ) :
    barrierWeight γ e i - 1 / 2 ≤ contractionRate γ e * barrierWeight γ e i := by
  have hM : 0 < (barrierRadius γ e : ℝ) ^ 2 := by
    rw [cast_barrier_radius]
    positivity
  have hle := barrier_weight_le_radius_sq γ e i
  have hLocalDivisibility : barrierWeight γ e i / (2 * (barrierRadius γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : contractionRate γ e * barrierWeight γ e i =
      barrierWeight γ e i - barrierWeight γ e i / (2 * (barrierRadius γ e : ℝ) ^ 2) := by
    simp only [contractionRate]
    ring
  linarith

/-- The geometric bound for the fixed profile error holds through the successor of the cutoff index. -/
theorem fixed_sub_iterate_le_through_succ {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ cutoffIndex γ e + 1 →
      interpolatedFixedProfile γ e i - geometricIteration γ e n i ≤ γ ^ 2 / (8 * e) * contractionRate γ e ^ n * barrierWeight γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := contraction_rate_nonneg γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : cutoffIndex γ e ≤ i
    · rw [fixed_profile_zero_of_cutoff_le hib, theta_iterate_zero_of_floor_le hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (barrier_weight_nonneg hi)
    · push_neg at hib
      have hTransferredCertificate : geometricIteration γ e 0 i = 0 := rfl
      rw [hTransferredCertificate, sub_zero, pow_zero, mul_one]
      have hsq := scaled_fixed_profile_le_sq hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have hComparisonInequality := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : interpolatedFixedProfile γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (one_le_barrier_weight hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : cutoffIndex γ e ≤ i
    · rw [fixed_profile_zero_of_cutoff_le hib, theta_iterate_zero_of_floor_le hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (barrier_weight_nonneg hi)
    · push_neg at hib
      have ht := theta_sub_le_neighbor_average (γ := γ) (e := e) (theta_iterate_le_fixed_profile hγ he n) i
      rw [theta_series_interpolated_fixed hγ he] at ht
      rw [theta_iteration_step_eq]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := barrier_average_eq_sub_half γ e i
      have hr := barrier_sub_half_le_rate_mul γ e i
      have hGeometricFactorNonneg := mul_nonneg hK (pow_nonneg hρ n)
      calc interpolatedFixedProfile γ e i - thetaSeries γ e (geometricIteration γ e n) i
          ≤ ((interpolatedFixedProfile γ e (i - 1) - geometricIteration γ e n (i - 1)) + 2 * (interpolatedFixedProfile γ e i - geometricIteration γ e n i) +
              (interpolatedFixedProfile γ e (i + 1) - geometricIteration γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * contractionRate γ e ^ n * barrierWeight γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * contractionRate γ e ^ n * barrierWeight γ e i) +
              γ ^ 2 / (8 * e) * contractionRate γ e ^ n * barrierWeight γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * contractionRate γ e ^ n *
              ((barrierWeight γ e (i - 1) + 2 * barrierWeight γ e i + barrierWeight γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * contractionRate γ e ^ n * (barrierWeight γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * contractionRate γ e ^ n * (contractionRate γ e * barrierWeight γ e i) :=
            mul_le_mul_of_nonneg_left hr hGeometricFactorNonneg
        _ = γ ^ 2 / (8 * e) * contractionRate γ e ^ (n + 1) * barrierWeight γ e i := by ring

end ThetaContraction

open ThetaContraction

/-- The difference between the fixed profile and the finite theta iterate decays geometrically with the quadratic barrier weight. -/
theorem fixed_sub_iterate_le_geometric {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) n {i}
    (hi : i ≤ cutoffIndex γ e) :
    interpolatedFixedProfile γ e i - geometricIteration γ e n i ≤ γ ^ 2 / (8 * e) * contractionRate γ e ^ n * barrierWeight γ e i :=
  fixed_sub_iterate_le_through_succ hγ he n i (by omega)

def core_existence_of_weak_reduction (B : ℕ) := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace ThetaContraction

open Real in
/-- The prescribed iteration count makes the contraction factor power at most the reciprocal of the specified quartic polynomial. -/
theorem contraction_pow_le_inv_quartic {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNondegeneracyBound : 0 ≤ γ)
    (hGammaMulBlockLe : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n} (hn : core_existence_of_weak_reduction B ≤ n) :
    contractionRate γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (barrierRadius γ e : ℝ) with hDiscretizationSizeDef
  have hProfileSizePos : N = cutoffIndex γ e + 2 := cast_barrier_radius γ e
  have hb : (cutoffIndex γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold cutoffIndex
    exact Nat.floor_le (by have := div_nonneg hNondegeneracyBound (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have hScalarNeZero : 0 < N := by rw [hProfileSizePos]; positivity
  have hNormOrProductLowerBound : N ≤ P := by rw [hProfileSizePos, hP]; linarith
  have hRadiusSqLePSq := pow_le_pow_left₀ (by linarith) hNormOrProductLowerBound 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have hTwiceRadiusSqPos := mul_pos two_pos (pow_pos hScalarNeZero 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos hTwiceRadiusSqPos
  have hρ : contractionRate γ e = 1 - x := by simp only [contractionRate, hx, hDiscretizationSizeDef]
  have hRhoNonneg := hρ ▸ contraction_rate_nonneg γ e
  have hRadiusUpperEstimate : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have hPowerOrMembershipBound := pow_le_pow_left₀ hRhoNonneg hRadiusUpperEstimate n
  rw [← exp_nat_mul] at hPowerOrMembershipBound
  have hPolynomialLower : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hZeroTermFiniteOrScalePos := log_nonneg hPolynomialLower
  have hr : 2 * P ^ 2 * log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * log (24 * P ^ 4))
    have h2 : (core_existence_of_weak_reduction B : ℝ) ≤ n := by exact_mod_cast hn
    unfold core_existence_of_weak_reduction at h2
    rw [← hP] at h2
    linarith
  have hL : log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ hTwiceRadiusSqPos]
    nlinarith [mul_le_mul_of_nonneg_left hRadiusSqLePSq hZeroTermFiniteOrScalePos]
  have hPointwiseFormula : exp (n * -x) ≤ exp (-log (24 * P ^ 4)) :=
    exp_le_exp.mpr (by linarith)
  rw [exp_neg, exp_log (by positivity)] at hPointwiseFormula
  rw [hρ]
  exact le_trans hPowerOrMembershipBound hPointwiseFormula

theorem sum_matrix_errors_le_step_budget {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNondegeneracyBound : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (hGammaMulBlockLe : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n} (hn : core_existence_of_weak_reduction B ≤ n) {i}
    (hi : i ≤ cutoffIndex γ e) :
    γ ^ 2 * contractionRate γ e ^ n * barrierWeight γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have hPrimeCastPos : 0 < P := by rw [hP]; positivity
  have hR := contraction_pow_le_inv_quartic hB he hNondegeneracyBound hGammaMulBlockLe hn
  rw [← hP] at hR
  have hFunctionalOnStep : 0 ≤ barrierWeight γ e i := barrier_weight_nonneg (by omega)
  have hb : (cutoffIndex γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold cutoffIndex
    exact Nat.floor_le (by have := div_nonneg hNondegeneracyBound (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have hNormOrProductLowerBound : (barrierRadius γ e : ℝ) ≤ P := by rw [cast_barrier_radius, hP]; linarith
  have hBarrierWeightLePSq :=
    le_trans (barrier_weight_le_radius_sq γ e i) (pow_le_pow_left₀ (by positivity) hNormOrProductLowerBound 2)
  have s1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) hBarrierWeightLePSq hFunctionalOnStep (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have hSecondLevelBound : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have hInstantiatedEstimate : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [hSecondLevelBound, div_le_div_iff₀ (by positivity) (by positivity)]
    have hGammaSqLeFortyNineNinths : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have hAlphabetOrCoordinateCondition : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right hGammaSqLeFortyNineNinths (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end ThetaContraction

/-- After the prescribed number of iterations, the scaled theta profile lies between explicit shifted and unshifted truncated squares. -/
theorem theta_iterate_quadratic_bounds {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNondegeneracyBound : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (hGammaMulBlockLe : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n} (hn : core_existence_of_weak_reduction B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * geometricIteration γ e n i ∧
      8 * e * geometricIteration γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hIterateValueNonneg : 0 ≤ geometricIteration γ e n i := geometric_iteration_nonneg γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (theta_iterate_le_fixed_profile hNondegeneracyBound he0 n i) (by positivity))
    (scaled_fixed_profile_le_sq hNondegeneracyBound he0 i)⟩
  have hsq := shifted_sq_le_scaled_fixed_profile hNondegeneracyBound he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ cutoffIndex γ e
    · have hr := fixed_sub_iterate_le_geometric hNondegeneracyBound he0 n hib
      have hWeightedErrorLeSq := sum_matrix_errors_le_step_budget hB he hNondegeneracyBound hγ hGammaMulBlockLe hn hib
      have hEightEMulQuotient : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have hPositiveMargin : 8 * e * (interpolatedFixedProfile γ e i - geometricIteration γ e n i) ≤
          γ ^ 2 * contractionRate γ e ^ n * barrierWeight γ e i := by
        calc 8 * e * (interpolatedFixedProfile γ e i - geometricIteration γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * contractionRate γ e ^ n * barrierWeight γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (contractionRate γ e ^ n * barrierWeight γ e i) := by ring
          _ = γ ^ 2 * contractionRate γ e ^ n * barrierWeight γ e i := by rw [hEightEMulQuotient]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [fixed_profile_zero_of_cutoff_le hib.le, mul_zero] at hsq
      nlinarith

open ShuktaAnalysis.AdjacentProfileAveraging MeasureTheory Set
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

private lemma box_coefficient_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := box_step_pos B
    linarith

private lemma box_gamma_antitone B₁ B {μ ν} (h : μ ≤ ν) :
    boxGamma B₁ B ν ≤ boxGamma B₁ B μ := by
  unfold boxGamma
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / boxScale B₁ ≤ 4 * B * ν / boxScale B₁ := by gcongr
  linarith

open Real in
private lemma sum_log_edge_sizes_le (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, log (1 + 1 / (B : ℝ)) ≤ log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : log ((n : ℝ) + 1) + log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

open Real in
private lemma sum_log_steps_le_log_box_scale (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, log (1 + 1 / (B : ℝ)) ≤ log (boxScale B₁) := by
  refine (sum_log_edge_sizes_le B₁).trans (log_le_log (by positivity) ?_)
  rw [box_scale_cast]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

open Real in
private lemma box_summand_le_log_mul_six (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ} (hμ : 0 ≤ μ) i :
    log (1 + 1 / (B : ℝ)) * (8 * boxStep B) *
        geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i ≤ log (1 + 1 / (B : ℝ)) * 6 := by
  have he := box_step_pos B
  have hNondegeneracyBound : 0 ≤ boxGamma B₁ B μ := le_max_right _ _
  have hGammaLeIntercept : boxGamma B₁ B μ ≤ boxIntercept B := by
    unfold boxGamma
    apply max_le _ (box_intercept_pos B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / boxScale B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := box_intercept_le_seven_thirds hB
  have h1 := theta_iterate_le_fixed_profile hNondegeneracyBound he (core_existence_of_weak_reduction B) i
  have h2 := scaled_fixed_profile_le_sq hNondegeneracyBound he i
  have hFourStepMulIndexNonneg : 0 ≤ 4 * boxStep B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (boxGamma B₁ B μ - 4 * boxStep B * i) 0 ≤ boxGamma B₁ B μ :=
    max_le (by linarith) hNondegeneracyBound
  have h5 : (max (boxGamma B₁ B μ - 4 * boxStep B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have hTerminalRelation : 8 * boxStep B * geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * boxStep B)
    linarith
  have log_node_abs_le_sq : 0 ≤ log (1 + 1 / (B : ℝ)) := by
    apply log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hTerminalRelation log_node_abs_le_sq

theorem box_profile_antitone_index (B₁ : ℕ) μ : Antitone (weightedBoxProfile B₁ μ) := by
  intro i j hij
  unfold weightedBoxProfile
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (theta_iterate_antitone_index _ _ _ hij) (box_coefficient_nonneg B)

theorem box_profile_antitone_mu (B₁ i : ℕ) : Antitone fun μ : ℝ ↦ weightedBoxProfile B₁ μ i := by
  intro μ ν hμν
  unfold weightedBoxProfile
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (theta_iterate_monotone_gamma _ _ (box_gamma_antitone B₁ B hμν) i) (box_coefficient_nonneg B)

open Finset Real in
/-- The logarithmically weighted sum of box iterates is bounded by the uniform profile height for nonnegative inputs. -/
theorem box_profile_le_height_bound {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ} (hμ : 0 ≤ μ) i :
    weightedBoxProfile B₁ μ i ≤ profileHeightBound B₁ := by
  unfold weightedBoxProfile profileHeightBound
  calc ∑ B ∈ Icc 2 B₁, log (1 + 1 / (B : ℝ)) * (8 * boxStep B) *
          geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i
      ≤ ∑ B ∈ Icc 2 B₁, log (1 + 1 / (B : ℝ)) * 6 := by
        apply sum_le_sum
        intro B hB
        exact box_summand_le_log_mul_six B₁ (mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Icc 2 B₁, log (1 + 1 / (B : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun B _ ↦ by ring
    _ ≤ 6 * log (boxScale B₁) := by
        have := sum_log_steps_le_log_box_scale B₁
        linarith

/-- The weighted box profile vanishes when the input reaches one third of the box scale. -/
theorem box_profile_eq_zero_of_mu_ge {B₁ : ℕ} {μ} (hμ : (boxScale B₁ : ℝ) / 3 ≤ μ) i :
    weightedBoxProfile B₁ μ i = 0 := by
  unfold weightedBoxProfile
  apply Finset.sum_eq_zero
  intro B hB
  have hRelTendstoZero : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := box_scale_pos B₁
  have hγ : boxGamma B₁ B μ = 0 := by
    unfold boxGamma
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / boxScale B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : boxIntercept B ≤ 4 * (B : ℝ) / 3 := by
      unfold boxIntercept
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, theta_iterate_eq_zero_of_nonpos le_rfl (box_step_pos B).le]
  simp

open Finset in
/-- The weighted box profile vanishes once the index reaches one eighth of the box scale plus two. -/
theorem box_profile_eq_zero_of_index_ge {B₁ : ℕ} {μ} (hμ : 0 < μ) {i : ℕ}
    (hi : (boxScale B₁ : ℝ) / 8 + 2 ≤ i) : weightedBoxProfile B₁ μ i = 0 := by
  unfold weightedBoxProfile
  apply sum_eq_zero
  intro B hB
  have hRelTendstoZero : (2 : ℝ) ≤ B := by exact_mod_cast (mem_Icc.mp hB).1
  have hBudgetSlack : (B : ℝ) ≤ B₁ := by exact_mod_cast (mem_Icc.mp hB).2
  have hm := box_scale_pos B₁
  have he := box_step_pos B
  have hNondegeneracyBound : 0 ≤ boxGamma B₁ B μ := le_max_right _ _
  have hτ := box_intercept_pos B
  have hGammaLeIntercept : boxGamma B₁ B μ < boxIntercept B := by
    unfold boxGamma
    have : 0 < 4 * (B : ℝ) * μ / boxScale B₁ := by positivity
    exact max_lt (by linarith) hτ
  have hGammaDivFourStep : boxGamma B₁ B μ / (4 * boxStep B) = boxGamma B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold boxStep
    field_simp
    ring
  have hReferenceUpperBoundRelation : boxIntercept B * ((B : ℝ) + 1) = B + 5 := by
    unfold boxIntercept
    field_simp
  have hx : boxGamma B₁ B μ / (4 * boxStep B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [hGammaDivFourStep]
    push_cast
    rw [box_scale_cast] at hi
    have : boxGamma B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← hReferenceUpperBoundRelation]
      exact mul_lt_mul_of_pos_right hGammaLeIntercept (by positivity)
    linarith
  have hfix : cutoffIndex (boxGamma B₁ B μ) (boxStep B) ≤ i := by
    unfold cutoffIndex
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [theta_iterate_zero_of_floor_le hNondegeneracyBound he _ hfix]
  simp

open MeasureTheory Set
open scoped ENNReal

def digitKernelEnergy (m v u : ℝ) := ENNReal.ofReal ((max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 / u)

def supportedEntropyProfile (m v μ : ℝ) := ∫⁻ u in Ioo 0 (μ / 2), digitKernelEnergy m v u

theorem entropy_integrand_zero_of_nonpos {m v u} (h : 1 - 2 * u - 4 * v / (m * u) ≤ 0) :
    digitKernelEnergy m v u = 0 := by
  unfold digitKernelEnergy
  rw [max_eq_right h]
  simp

theorem supported_entropy_antitone_v {m v v'} (hm : 0 < m) (statusFlagWeight : v ≤ v') μ :
    supportedEntropyProfile m v' μ ≤ supportedEntropyProfile m v μ := by
  unfold supportedEntropyProfile
  refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
  unfold digitKernelEnergy
  apply ENNReal.ofReal_le_ofReal
  have hu0 := hu.1
  have h1 : 4 * v / (m * u) ≤ 4 * v' / (m * u) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hm hu0).le
  have h2 : max (1 - 2 * u - 4 * v' / (m * u)) 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 :=
    max_le_max (by linarith) le_rfl
  have h3 :=
    pow_le_pow_left₀ (le_max_right _ 0) h2 2
  exact div_le_div_of_nonneg_right h3 hu0.le

theorem supported_entropy_mono_mu m v {μ μ'} (hμ : μ ≤ μ') : supportedEntropyProfile m v μ ≤ supportedEntropyProfile m v μ' := by
  unfold supportedEntropyProfile
  exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))

theorem supported_entropy_zero_of_large_v {m v μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (statusFlagWeight : m * min μ 1 ≤ 8 * v) :
    supportedEntropyProfile m v μ = 0 := by
  unfold supportedEntropyProfile
  have hMinimizerCondition := lt_min hμ one_pos
  have hComponentIdentity : 0 < v := by
    have := mul_pos hm hMinimizerCondition
    linarith
  have h0 : ∀ u ∈ Ioo (0 : ℝ) (μ / 2), digitKernelEnergy m v u = 0 := by
    intro u hu
    have hu0 := hu.1
    apply entropy_integrand_zero_of_nonpos
    by_cases hu2 : 1 / 2 ≤ u
    · have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
      linarith
    · push_neg at hu2
      have hPathHasLinearGrowth : u < min μ 1 / 2 := by
        rw [lt_div_iff₀ two_pos]
        exact lt_min (by linarith [hu.2]) (by linarith)
      have hmul := mul_lt_mul_of_pos_left hPathHasLinearGrowth hm
      have hScalePowerProduct : m * (min μ 1 / 2) = m * min μ 1 / 2 := by ring
      have hle : m * u ≤ 4 * v := by linarith
      have := (one_le_div (mul_pos hm hu0)).mpr hle
      linarith
  have h1 : ∫⁻ u in Ioo 0 (μ / 2), digitKernelEnergy m v u ≤ ∫⁻ _u in Ioo 0 (μ / 2), (0 : ℝ≥0∞) :=
    setLIntegral_mono' measurableSet_Ioo fun u hu ↦ (h0 u hu).le
  rw [lintegral_zero] at h1
  exact le_antisymm h1 (zero_le)

open Real in
/-- The supported entropy profile is bounded by the nonnegative extended real image of the logarithmic support ratio. -/
theorem supported_entropy_le_log_ratio {m v μ} (hm : 0 < m) (statusFlagWeight : 0 < v) (hμ : 0 < μ) :
    supportedEntropyProfile m v μ ≤ ENNReal.ofReal (log (m * min μ 1 / (8 * v))) := by
  have hm0 := hm.ne'
  have hComponentIdentity := statusFlagWeight.ne'
  set a := 4 * v / m with hBaseTermDef
  set b := min μ 1 / 2 with hSecondaryTermDef
  have ha : 0 < a := div_pos (by linarith) hm
  have hb := div_pos (lt_min hμ one_pos) two_pos
  rcases le_or_gt b a with hba | hab
  · have hle : m * min μ 1 ≤ 8 * v := by
      rw [hSecondaryTermDef, hBaseTermDef, div_le_div_iff₀ two_pos hm] at hba
      linarith
    rw [supported_entropy_zero_of_large_v hm hμ hle]
    exact zero_le
  · have hPointwiseRewrite : ∀ u ∈ Ioo (0 : ℝ) (μ / 2),
        digitKernelEnergy m v u ≤ (Ioo a b).indicator (fun u ↦ ENNReal.ofReal (1 / u)) u := by
      intro u hu
      have hu0 := hu.1
      by_cases hmem : u ∈ Ioo a b
      · rw [indicator_apply, if_pos hmem]
        unfold digitKernelEnergy
        apply ENNReal.ofReal_le_ofReal
        have hB : 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 := le_max_right _ _
        have hB1 : max (1 - 2 * u - 4 * v / (m * u)) 0 ≤ 1 := by
          apply max_le _ zero_le_one
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
        have hsq : (max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 ≤ 1 := by nlinarith
        exact div_le_div_of_nonneg_right hsq hu0.le
      · rw [indicator_apply, if_neg hmem]
        apply le_of_eq
        apply entropy_integrand_zero_of_nonpos
        simp only [mem_Ioo, not_and_or, not_lt] at hmem
        rcases hmem with h | h
        · have hle : m * u ≤ 4 * v := by
            rw [hBaseTermDef, le_div_iff₀ hm] at h
            linarith
          have := (one_le_div (mul_pos hm hu0)).mpr hle
          linarith
        · have hu2 : 1 / 2 ≤ u := by
            rcases le_total μ 1 with h1 | h1
            · rw [hSecondaryTermDef, min_eq_left h1] at h
              linarith [hu.2]
            · rw [hSecondaryTermDef, min_eq_right h1] at h
              linarith
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
    have hint : IntegrableOn (fun u : ℝ ↦ 1 / u) (Ioo a b) := by
      have hc : ContinuousOn (fun u : ℝ ↦ 1 / u) (Icc a b) :=
        continuousOn_const.div continuousOn_id fun x hx ↦ (ha.trans_le hx.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc supportedEntropyProfile m v μ
        ≤ ∫⁻ u in Ioo 0 (μ / 2), (Ioo a b).indicator (fun u ↦ ENNReal.ofReal (1 / u)) u :=
          setLIntegral_mono' measurableSet_Ioo hPointwiseRewrite
      _ ≤ ∫⁻ u, (Ioo a b).indicator (fun u ↦ ENNReal.ofReal (1 / u)) u :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioo a b, ENNReal.ofReal (1 / u) := lintegral_indicator measurableSet_Ioo _
      _ = ENNReal.ofReal (∫ u in Ioo a b, 1 / u) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact hint
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            exact (one_div_pos.mpr (ha.trans hu.1)).le
      _ = ENNReal.ofReal (log (b / a)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
            integral_one_div_of_pos ha hb]
      _ = ENNReal.ofReal (log (m * min μ 1 / (8 * v))) := by
          congr 2
          rw [hBaseTermDef, hSecondaryTermDef]
          field_simp
          ring

def depth m c μ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ}).toReal

/-- The set consists of positive real parameters where the supported entropy profile strictly exceeds the given threshold. -/
def entropySuperlevelSet m c μ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ}

theorem supported_entropy_zero_of_mu_nonpos m v {μ} (hμ : μ ≤ 0) : supportedEntropyProfile m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [supportedEntropyProfile, Ioo_eq_empty_of_le h]

theorem entropy_superlevel_empty_of_nonpos {m μ} c (hμ : μ ≤ 0) : entropySuperlevelSet m c μ = ∅ := by
  ext v
  simp [entropySuperlevelSet, supported_entropy_zero_of_mu_nonpos m v hμ]

theorem entropy_superlevel_subset_ioo {m c μ} (hm : 0 < m) (hμ : 0 < μ) :
    entropySuperlevelSet m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨hComponentIdentity, hlt⟩
  refine ⟨hComponentIdentity, ?_⟩
  by_contra hDepthLeOutside
  push_neg at hDepthLeOutside
  have hPositiveMargin : m * min μ 1 ≤ 8 * v := by linarith
  rw [supported_entropy_zero_of_large_v hm hμ hPositiveMargin] at hlt
  simp at hlt

theorem volume_entropy_superlevel_le {m c μ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (entropySuperlevelSet m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (entropySuperlevelSet m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (entropy_superlevel_subset_ioo hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem volume_entropy_superlevel_ne_top {m} (hm : 0 < m) c μ : volume (entropySuperlevelSet m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [entropy_superlevel_empty_of_nonpos c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_entropy_superlevel_le hm h)

theorem depth_le_scaled_min_div_eight {m c μ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (entropySuperlevelSet m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_entropy_superlevel_le hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem depth_monotone_mu {m c} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (entropySuperlevelSet m c μ)).toReal ≤ (volume (entropySuperlevelSet m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [entropy_superlevel_empty_of_nonpos c h0]
    simp
  · refine ENNReal.toReal_mono (volume_entropy_superlevel_ne_top hm c μ') (measure_mono ?_)
    rintro v ⟨statusFlagWeight, hlt⟩
    exact ⟨statusFlagWeight, lt_of_lt_of_le hlt (supported_entropy_mono_mu m v h)⟩

theorem depth_antitone_threshold {m} (hm : 0 < m) μ : Antitone fun c : ℝ ↦ depth m c μ := by
  intro c c' h
  show (volume (entropySuperlevelSet m c' μ)).toReal ≤ (volume (entropySuperlevelSet m c μ)).toReal
  refine ENNReal.toReal_mono (volume_entropy_superlevel_ne_top hm c μ) (measure_mono ?_)
  rintro v ⟨statusFlagWeight, hlt⟩
  exact ⟨statusFlagWeight, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

/-- Every positive parameter strictly below the depth has supported entropy greater than the threshold. -/
theorem lt_supported_entropy_of_lt_depth {m c μ v : ℝ} (hm : 0 < m) (statusFlagWeight : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < supportedEntropyProfile m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : entropySuperlevelSet m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((supported_entropy_antitone_v hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (entropySuperlevelSet m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal statusFlagWeight.le]
  linarith

theorem le_depth_of_lt_supported_entropy {m c μ v : ℝ} (hm : 0 < m) (statusFlagWeight : 0 < v)
    (h : ENNReal.ofReal c < supportedEntropyProfile m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ entropySuperlevelSet m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (supported_entropy_antitone_v hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal statusFlagWeight.le]
    _ ≤ (volume (entropySuperlevelSet m c μ)).toReal :=
        ENNReal.toReal_mono (volume_entropy_superlevel_ne_top hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

theorem measurable_depth_threshold {m} (hm : 0 < m) μ : Measurable fun c : ℝ ↦ depth m c μ :=
  (depth_antitone_threshold hm μ).measurable

open Real in
private theorem depth_le_exp_bound_all_thresholds {m c μ} (hm : 0 < m) (hμ : 0 < μ) :
    depth m c μ ≤ m / 8 * min μ 1 * exp (-c) := by
  have hsub : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ} ⊆
      Ioo 0 (m / 8 * min μ 1 * exp (-c)) := by
    rintro v ⟨statusFlagWeight, hlt⟩
    refine ⟨statusFlagWeight, ?_⟩
    have h1 := hlt.trans_le (supported_entropy_le_log_ratio hm statusFlagWeight hμ)
    rw [ENNReal.ofReal_lt_ofReal_iff'] at h1
    have hpos : 0 < m * min μ 1 / (8 * v) := by positivity
    have h2 := (lt_log_iff_exp_lt hpos).1 h1.1
    rw [lt_div_iff₀ (by positivity)] at h2
    have he := exp_pos c
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ he]
    nlinarith
  unfold depth
  have hfin : volume (Ioo 0 (m / 8 * min μ 1 * exp (-c))) ≠ ⊤ := by simp [volume_Ioo]
  calc (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ}).toReal
      ≤ (volume (Ioo 0 (m / 8 * min μ 1 * exp (-c)))).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ = m / 8 * min μ 1 * exp (-c) := by
        rw [volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]

theorem integrable_on_depth_ioi {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    IntegrableOn (fun c : ℝ ↦ depth m c μ) (Ioi 0) := by
  have hg : IntegrableOn (fun c : ℝ ↦ m / 8 * min μ 1 * Real.exp (-c)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hg.mono' ((depth_antitone_threshold hm μ).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold depth; exact ENNReal.toReal_nonneg)]
  exact depth_le_exp_bound_all_thresholds hm hμ

/-- The layer cake identity expresses the integral of depth as the real value of the supported entropy integral. -/
private theorem integral_depth_eq_lintegral_entropy {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = (∫⁻ v in Ioi 0, supportedEntropyProfile m v μ).toReal := by
  have hfin : ∀ v : ℝ, 0 < v → supportedEntropyProfile m v μ ≠ ⊤ := fun v statusFlagWeight ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supported_entropy_le_log_ratio hm statusFlagWeight hμ)
  have hmeas :=
    Antitone.measurable fun v v' h ↦ supported_entropy_antitone_v hm h μ
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun c ↦ depth m c μ)
    (ae_of_all _ fun c ↦ ENNReal.toReal_nonneg)
    (measurable_depth_threshold hm μ).aestronglyMeasurable]
  congr 1
  have hEntropyLintegralToReal : ∫⁻ v in Ioi 0, ENNReal.ofReal (supportedEntropyProfile m v μ).toReal =
      ∫⁻ t in Ioi 0, volume.restrict (Ioi (0 : ℝ)) {v | t < (supportedEntropyProfile m v μ).toReal} :=
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun v ↦ ENNReal.toReal_nonneg)
      hmeas.ennreal_toReal.aemeasurable
  have h1 : ∫⁻ v in Ioi 0, supportedEntropyProfile m v μ = ∫⁻ v in Ioi 0, ENNReal.ofReal (supportedEntropyProfile m v μ).toReal :=
    setLIntegral_congr_fun measurableSet_Ioi (fun v statusFlagWeight ↦ (ENNReal.ofReal_toReal (hfin v statusFlagWeight)).symm)
  rw [h1, hEntropyLintegralToReal]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun c hc ↦ ?_)
  have hc := hc
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have hScaledSetEquality : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ} =
      {v : ℝ | c < (supportedEntropyProfile m v μ).toReal} ∩ Ioi 0 := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨statusFlagWeight, h⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hc.le (hfin v statusFlagWeight)).1 h, statusFlagWeight⟩
    · rintro ⟨h, statusFlagWeight⟩
      exact ⟨statusFlagWeight, (ENNReal.ofReal_lt_iff_lt_toReal hc.le (hfin v statusFlagWeight)).2 h⟩
  have hsub : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ} ⊆ Ioo 0 (m * min μ 1 / 8) := by
    rintro v ⟨statusFlagWeight, h⟩
    refine ⟨statusFlagWeight, ?_⟩
    by_contra hle
    push Not at hle
    rw [supported_entropy_zero_of_large_v hm hμ (by linarith : m * min μ 1 ≤ 8 * v)] at h
    simp at h
  have hSideCondition : volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportedEntropyProfile m v μ} ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hsub)
  rw [depth, ENNReal.ofReal_toReal hSideCondition, hScaledSetEquality]

private theorem measurable_entropy_integrand_prod m :
    Measurable fun p : ℝ × ℝ ↦ digitKernelEnergy m p.1 p.2 := by
  unfold digitKernelEnergy
  fun_prop

/-- Integrating the entropy integrand over the positive parameter gives a scaled cubic positive part. -/
private theorem lintegral_entropy_integrand_eq_cubic {m u} (hm : 0 < m) (hu : 0 < u) :
    ∫⁻ v in Ioi 0, digitKernelEnergy m v u = ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) := by
  set k := 4 / (m * u) with hEntropySlopeDef
  have hk : 0 < k := by positivity
  have hFunctionEquality : ∀ v : ℝ, 4 * v / (m * u) = k * v := fun v ↦ by rw [hEntropySlopeDef]; ring
  unfold digitKernelEnergy
  simp_rw [hFunctionEquality]
  set a := 1 - 2 * u with hBaseTermDef
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) (fun v statusFlagWeight ↦ by
      have hv' : (0 : ℝ) < v := statusFlagWeight
      have : a - k * v ≤ 0 := by nlinarith
      simp [max_eq_right this])]
    simp
  · set T := a / k with hTransformDef
    have hT : 0 < T := div_pos ha hk
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h2 : ∫⁻ v in Ioi T, ENNReal.ofReal ((max (a - k * v) 0) ^ 2 / u) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) (fun v statusFlagWeight ↦ by
        have hv' := statusFlagWeight
        have : a < k * v := by
          have := (div_lt_iff₀ hk).1 hv'
          linarith
        simp [sub_nonpos.2 this.le])]
      simp
    rw [h2, add_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun v ↦ ENNReal.ofReal ((a - k * v) ^ 2 / u))
      (fun v statusFlagWeight ↦ by
        have hv' := statusFlagWeight.2
        have : k * v ≤ a := by
          have := (le_div_iff₀ hk).1 hv'
          linarith
        simp only [max_eq_left (sub_nonneg.2 this)])]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Ioc (by fun_prop)))
      (by
        filter_upwards with v
        positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v ↦ (a - k * v) ^ 3 * (-1 / (3 * k * u)))
        (fun x _ ↦ by
          have h1 : HasDerivAt (fun v ↦ a - k * v) (-k) x := by
            simpa using ((hasDerivAt_id' x).const_mul k).const_sub a
          have h := (h1.pow 3).mul_const (-1 / (3 * k * u))
          convert h using 1
          field_simp
          ring)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [max_eq_left ha.le, hTransformDef, hEntropySlopeDef]
    field_simp
    ring

private theorem lintegral_cubic_eq_quartic {m s} (hm : 0 < m) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    ∫⁻ u in Ioc 0 s, ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) =
      ENNReal.ofReal (m / 96 * (1 - (1 - 2 * s) ^ 4)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun u ↦ ENNReal.ofReal (m * (1 - 2 * u) ^ 3 / 12))
    (fun u hu ↦ by
      have hu' := hu.2
      have : 0 ≤ 1 - 2 * u := by linarith
      simp only [max_eq_left this])]
  rw [← ofReal_integral_eq_lintegral_ofReal ((Continuous.integrableOn_Ioc (by fun_prop)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' := hu.2
      have : 0 ≤ 1 - 2 * u := by linarith
      positivity)]
  congr 1
  rw [← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ (1 - 2 * u) ^ 4 * (-m / 96))
      (fun x _ ↦ by
        have h1 : HasDerivAt (fun u ↦ 1 - 2 * u) (-2) x := by
          simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
        have h := (h1.pow 4).mul_const (-m / 96)
        convert h using 1
        push_cast
        ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The positive-parameter integral of the supported entropy profile is the extended real image of an explicit truncated quartic expression. -/
private theorem lintegral_supported_entropy_eq_quartic {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫⁻ v in Ioi 0, supportedEntropyProfile m v μ = ENNReal.ofReal (m / 96 * (1 - (max (1 - μ) 0) ^ 4)) := by
  unfold supportedEntropyProfile
  rw [lintegral_lintegral_swap (measurable_entropy_integrand_prod m).aemeasurable]
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun u hu ↦ lintegral_entropy_integrand_eq_cubic hm hu.1)]
  rcases le_or_gt μ 1 with h1 | h1
  · rw [setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_cubic_eq_quartic hm (by positivity) (by linarith)]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - μ)]
    congr 2
    ring
  · rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 : ℝ) / 2 < μ / 2),
      lintegral_union measurableSet_Ioo
        (disjoint_left.2 fun x h1 h2 ↦ absurd h2.1 (not_lt.2 h1.2))]
    have h2 : ∫⁻ u in Ioo (1 / 2) (μ / 2), ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 0) (fun u hu ↦ by
        have hu' := hu.1
        have : 1 - 2 * u ≤ 0 := by linarith
        simp [max_eq_right this])]
      simp
    rw [h2, add_zero, lintegral_cubic_eq_quartic hm (by norm_num) le_rfl,
      max_eq_right (by linarith : 1 - μ ≤ 0)]
    norm_num

/-- The integral of depth over positive thresholds equals the scale divided by ninety-six times the truncated quartic expression. -/
theorem integral_depth_eq_quartic {m μ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = m / 96 * (1 - (max (1 - μ) 0) ^ 4) := by
  rw [integral_depth_eq_lintegral_entropy hm hμ, lintegral_supported_entropy_eq_quartic hm hμ,
    ENNReal.toReal_ofReal]
  have h1 : max (1 - μ) 0 ^ 4 ≤ 1 :=
    pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
  exact mul_nonneg (by positivity) (by linarith)

/-- The depth decays exponentially in the nonnegative threshold with an explicit scale-dependent coefficient. -/
theorem depth_le_mul_exp_neg {m c μ} (hm : 0 < m) (hμ : 0 < μ) (hc : 0 ≤ c) :
    depth m c μ ≤ m / 8 * min μ 1 * Real.exp (-c) := depth_le_exp_bound_all_thresholds hm hμ

open Real in
/-- The depth integral above a threshold exceeding the logarithmic scale is bounded by the smaller of the input and one. -/
theorem integral_depth_tail_le_min {m μ Ω} (hm : 1 ≤ m) (hμ : 0 < μ) (hSampleInhabitation : log m ≤ Ω) :
    ∫ c in Ioi Ω, depth m c μ ≤ min μ 1 := by
  have hm0 : 0 < m := by linarith
  have hWeightSumNonneg := (log_nonneg hm).trans hSampleInhabitation
  have hint :=
    (integrable_on_depth_ioi hm0 hμ).mono_set (Ioi_subset_Ioi hWeightSumNonneg)
  have hg : IntegrableOn (fun c : ℝ ↦ m / 8 * min μ 1 * exp (-c)) (Ioi Ω) :=
    (integrableOn_exp_neg_Ioi Ω).const_mul _
  have hMinimizerCondition : 0 ≤ min μ 1 := by positivity
  have hPointwiseFormula : exp (-Ω) ≤ 1 / m := by
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le hm0 ?_
    rw [← exp_log hm0]
    exact exp_le_exp.2 hSampleInhabitation
  calc ∫ c in Ioi Ω, depth m c μ ≤ ∫ c in Ioi Ω, m / 8 * min μ 1 * exp (-c) :=
        setIntegral_mono_on hint hg measurableSet_Ioi
          (fun c hc ↦ depth_le_mul_exp_neg hm0 hμ (hWeightSumNonneg.trans (le_of_lt hc)))
    _ = m / 8 * min μ 1 * exp (-Ω) := by rw [integral_const_mul, integral_exp_neg_Ioi]
    _ ≤ m / 8 * min μ 1 * (1 / m) := by gcongr
    _ = min μ 1 / 8 := by field_simp
    _ ≤ min μ 1 := by linarith

private theorem entropy_integrand_zero_on_initial {m μ u} (hm : 0 < m) (hμ : 0 < μ) {j : ℕ}
    (hj : 1 ≤ j) (hu : 0 < u) (hu' : u ≤ 4 * μ / m) : digitKernelEnergy m (j * μ) u = 0 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hWitnessUpperInequality : m * u ≤ 4 * μ := by
    have := (le_div_iff₀ hm).1 hu'
    linarith
  have h1 : 1 ≤ 4 * (j * μ) / (m * u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : max (1 - 2 * u - 4 * (j * μ) / (m * u)) 0 = 0 := max_eq_right (by linarith)
  rw [digitKernelEnergy, h2]
  simp

/-- An integral over the full half-open interval decomposes into the sum of integrals over consecutive box intervals. -/
private theorem lintegral_ioc_eq_sum_box_intervals (f : ℝ → ℝ≥0∞) {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ u in Ioc (4 * μ / m) ((2 * N + 2) * μ / m), f u =
      ∑ B ∈ Finset.Icc 2 N, ∫⁻ u in Ioc (2 * B * μ / m) ((2 * B + 2) * μ / m), f u := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : 4 * μ / m ≤ (2 * (N : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      nlinarith
    have h2 : (2 * (N : ℝ) + 2) * μ / m ≤ (2 * ((N + 1 : ℕ) : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      push_cast
      nlinarith
    have h3 : 2 * ((N + 1 : ℕ) : ℝ) * μ / m = (2 * (N : ℝ) + 2) * μ / m := by
      push_cast
      ring
    rw [h3, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc h1 h2]

/-- The supported entropy at an integer multiple of the input decomposes into integrals over the indexed box intervals. -/
theorem supported_entropy_eq_sum_intervals {B₁ : ℕ} {m μ : ℝ} (hm : m = 4 * ((B₁ : ℝ) + 1)) (hμ : 0 < μ) {j : ℕ}
    (hj : 1 ≤ j) :
    supportedEntropyProfile m (j * μ) μ = ∑ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have hMidpointCalculation : (2 * (B₁ : ℝ) + 2) * μ / m = μ / 2 := by
    rw [hm]
    field_simp
    ring
  have hcell : ∀ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u =
        ∫⁻ u in Ioc (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u :=
    fun B _ ↦ setLIntegral_congr Ioo_ae_eq_Ioc
  rw [Finset.sum_congr rfl hcell, supportedEntropyProfile, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hz : ∀ a, a ≤ 4 * μ / m →
      ∫⁻ u in Ioc 0 a, digitKernelEnergy m (j * μ) u = 0 := by
    intro a ha
    rw [setLIntegral_congr_fun measurableSet_Ioc
      (fun u hu ↦ entropy_integrand_zero_on_initial hm0 hμ hj hu.1 (hu.2.trans ha))]
    simp
  rcases Nat.eq_zero_or_pos B₁ with h0 | hpos
  · subst h0
    have : μ / 2 ≤ 4 * μ / m := by
      rw [hm]
      norm_num
      linarith
    rw [hz _ this]
    simp
  · have h1 : (0 : ℝ) ≤ 4 * μ / m := by positivity
    have h2 : 4 * μ / m ≤ (2 * (B₁ : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm0.le
      have : (1 : ℝ) ≤ B₁ := by exact_mod_cast hpos
      nlinarith
    rw [← hMidpointCalculation, ← Ioc_union_Ioc_eq_Ioc h1 h2,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hz _ le_rfl, zero_add,
      lintegral_ioc_eq_sum_box_intervals _ hm0 hμ                   hpos]

/-- The logarithmic measure of a box interval equals the logarithm of one plus the reciprocal of its index. -/
theorem integral_inv_box_interval_eq_log {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) :
    ∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), u⁻¹ = Real.log (1 + 1 / B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ha : 0 < 2 * B * μ / m := by positivity
  have hab : 2 * B * μ / m ≤ (2 * B + 2) * μ / m := by gcongr; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (by positivity)]
  congr 1
  field_simp

end ShuktaAnalysis.StepBoxUnion
end
end
