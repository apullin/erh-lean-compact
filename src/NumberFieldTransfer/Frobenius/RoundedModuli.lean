module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Windows.InterpolationScales
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Scalars.StableBlockRanks
public import ShuktaDegree.LatticeDegrees
public import DigitFiltration.Equivariance.PrimePowerActions
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.MeasuredCells
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.OppositePairings
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import DigitFiltration.Projective.SlicesAndFlats
import DigitFiltration.Profiles.CombinationCores
public import Ultraproduct.TightFiltrations
public import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.SlopeMeasures
public import NumberFieldTransfer.Nodes.DivisorReduction
public import PolynomialFiltration.CompletedActions
public import ShuktaDegree.DivisorObjectives
public import PolynomialFiltration.DivisorGeneration
public import PolynomialFiltration.GeneratedPairings
public import PolynomialFiltration.DivisorData
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Replication.IndependentCones
public import RankedSubspace.ConstraintRealization
public import PolynomialFiltration.GradedSaturation
public import DigitFiltration.Projective.RationalSupportLimits

/-! Controls rounded prime-power moduli and bounded local filtration lifts and constructs reduced Frobenius divisors with degree bounds. -/

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

open Classical in
/-- Returns the least natural exponent whose power reaches the threshold, or zero if no such exponent exists. -/
def ceilingPowerExponent (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

/-- Returns the base raised to the least natural exponent whose power reaches the given threshold, using exponent zero when none exists. -/
def ceilingPrimePower (P : ℕ) (x : ℝ) : ℕ := P ^ ceilingPowerExponent P x

/-- Raises the rounded prime power to the digit depth plus three. -/
def roundingBlockSize (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := ceilingPrimePower P x ^ (n + 3)

/-- Divides the original modulus by the rounding block times the stage power and multiplies the resulting quotient by the block. -/
def roundedStageModulus (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := roundingBlockSize P x n * (q / (roundingBlockSize P x n * ceilingPrimePower P x ^ j))

/-- Multiplies the rounding block by the rounded prime power. -/
def successorBlockModulus (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := roundingBlockSize P x n * ceilingPrimePower P x

/-- The rounded prime power reaches the threshold, is strictly below the prime times the threshold, and is divisible by the prime. -/
theorem ceiling_prime_power_bounds {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ ceilingPrimePower P x ∧ (ceilingPrimePower P x : ℝ) < P * x ∧ P ∣ ceilingPrimePower P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ ceilingPowerExponent P x ∧ 0 < ceilingPowerExponent P x ∧
      (P : ℝ) ^ (ceilingPowerExponent P x - 1) < x := by
    unfold ceilingPowerExponent
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold ceilingPrimePower
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ ceilingPowerExponent P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem ceiling_prime_power_pos (P : ℕ) (x : ℝ) : 0 < ceilingPrimePower P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : ceilingPowerExponent 0 x = 0 := by
      unfold ceilingPowerExponent
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [ceilingPrimePower, h0]
  · unfold ceilingPrimePower
    exact pow_pos hP _

/-- The rounding block divides both derived moduli, and the rounded prime power divides the block. -/
theorem rounded_moduli_divisibility (P : ℕ) (x : ℝ) (n q j : ℕ) :
    roundingBlockSize P x n ∣ roundedStageModulus P x n q j ∧ roundingBlockSize P x n ∣ successorBlockModulus P x n ∧ ceilingPrimePower P x ∣ roundingBlockSize P x n := by
  unfold roundedStageModulus successorBlockModulus roundingBlockSize
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

/-- The scaled rounded modulus is at most the original modulus and loses at most one unit of its rounding step. -/
theorem rounded_modulus_scaled_bounds (P : ℕ) (x : ℝ) (n q j : ℕ) :
    roundedStageModulus P x n q j * ceilingPrimePower P x ^ j ≤ q ∧
      (q : ℝ) - roundingBlockSize P x n * ceilingPrimePower P x ^ j ≤ roundedStageModulus P x n q j * ceilingPrimePower P x ^ j := by
  have hΓ := ceiling_prime_power_pos P x
  have hs : 0 < roundingBlockSize P x n := by unfold roundingBlockSize; exact pow_pos hΓ _
  have hsG : 0 < roundingBlockSize P x n * ceilingPrimePower P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : roundedStageModulus P x n q j * ceilingPrimePower P x ^ j
      = q / (roundingBlockSize P x n * ceilingPrimePower P x ^ j) * (roundingBlockSize P x n * ceilingPrimePower P x ^ j) := by
    unfold roundedStageModulus; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < roundedStageModulus P x n q j * ceilingPrimePower P x ^ j + roundingBlockSize P x n * ceilingPrimePower P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (roundedStageModulus P x n q j : ℝ) * (ceilingPrimePower P x : ℝ) ^ j
      + (roundingBlockSize P x n : ℝ) * (ceilingPrimePower P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem rounded_modulus_succ_mul_le (P : ℕ) (x : ℝ) (n q j : ℕ) :
    roundedStageModulus P x n q (j + 1) * ceilingPrimePower P x ≤ roundedStageModulus P x n q j := by
  unfold roundedStageModulus
  rw [pow_succ, ← mul_assoc (roundingBlockSize P x n),
    ← Nat.div_div_eq_div_mul q (roundingBlockSize P x n * ceilingPrimePower P x ^ j) (ceilingPrimePower P x),
    mul_assoc (roundingBlockSize P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem rounding_block_le_modulus_of_le {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : roundingBlockSize P x n * ceilingPrimePower P x ^ j ≤ q) : roundingBlockSize P x n ≤ roundedStageModulus P x n q j ∧ 0 < roundedStageModulus P x n q j := by
  have hΓ := ceiling_prime_power_pos P x
  have hs : 0 < roundingBlockSize P x n := by unfold roundingBlockSize; exact pow_pos hΓ _
  have hsG : 0 < roundingBlockSize P x n * ceilingPrimePower P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (roundingBlockSize P x n * ceilingPrimePower P x ^ j) := Nat.div_pos hq hsG
  unfold roundedStageModulus
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.MatrixDefectCalculus

namespace DivisibilityBounds

/-- The logarithm of a cost between one and the prescribed quadratic count bound lies between zero and four times the scale. -/
theorem log_cost_le_four_mul_scale {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (hInitialCapacityGeOne : 1 ≤ G') (he'0 : 0 < e')
    (hRepresentationEq : Real.log (G' / e') ≤ T) (hFactorLeScale : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have hScalarSignOrAnnihilation : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 hRepresentationEq
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) hFactorLeScale 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq hScalarSignOrAnnihilation (by positivity)

theorem scaleFiltration {fieldConstant N T G G' : ℝ} (data_const_le_T : 1 ≤ fieldConstant) (hN : 1 ≤ N) (hSummationOrLowerBound : 1 ≤ T) (hInitialCapacityGeOne : 1 ≤ G')
    (hG : (50 * fieldConstant * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (fieldConstant * N ^ 2 * T * G')) ≤ G ∧ 2500 * (fieldConstant * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (fieldConstant * N ^ 7 * G' * (fieldConstant * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have hScalarNeZero : 0 ≤ N := by linarith
  have hInitialCapacityNonneg : 0 ≤ G' := by linarith
  have hConstantLeThreshold : 1 ≤ fieldConstant * T := one_le_mul_of_one_le_of_one_le data_const_le_T hSummationOrLowerBound
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hCountSqGeOne : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ fieldConstant * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 hConstantLeThreshold) (sub_nonneg.2 hCountSqGeOne)]
  have hPN : N ≤ fieldConstant * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 hConstantLeThreshold)]
  have hK1 : 1 ≤ fieldConstant * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 hInitialCapacityGeOne)]
  have hK0 : 0 ≤ fieldConstant * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (fieldConstant * N ^ 2 * T) * (fieldConstant * N ^ 2 * T * G') ≤ G := by linarith
  have hInnerAmplifiedBudgetLe : 2500 * (N * (fieldConstant * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have hAdmissibleFiltrationNonnegative : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 hScalarNeZero, mul_nonneg hScalarNeZero hK0]
  have hRequiredSideCondition : 0 ≤ G := by linarith
  have hCapacityComparisonProductNonneg : 0 ≤ 2500 * (fieldConstant * N ^ 2 * T) * (fieldConstant * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ fieldConstant * N ^ 2 * T) hK0]
  have hQuantityNonneg : 0 ≤ N ^ 7 * G' * (fieldConstant * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg hScalarNeZero 7) hInitialCapacityNonneg) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK hCapacityComparisonProductNonneg hRequiredSideCondition) hAdmissibleFiltrationNonnegative hScalarNeZero (mul_nonneg hRequiredSideCondition hRequiredSideCondition)
  have h2 : fieldConstant ≤ fieldConstant ^ 3 * T ^ 3 := by
    have : 1 ≤ fieldConstant ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ data_const_le_T) (one_le_pow₀ hSummationOrLowerBound)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ fieldConstant)]
  have h3 := mul_le_mul_of_nonneg_right h2 hQuantityNonneg
  have h4 : 0 ≤ fieldConstant ^ 3 * T ^ 3 * (N ^ 7 * G' * (fieldConstant * N ^ 2 * T * G')) := mul_nonneg (by positivity) hQuantityNonneg
  refine ⟨hInnerAmplifiedBudgetLe, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], hAdmissibleFiltrationNonnegative, ?_⟩
  linarith [h1, h3, h4]

/-- The first and second matrix defect costs fit the prime weight scale, and the second stage radius and complexity fit the outer capacity. -/
theorem two_stage_costs_le_prime_scale {d fieldConstant N T G e Λ G' A H₁ M₂ H₂ : ℝ} (hDerivedBoundOrVanishing : 1 ≤ d) (hdc : d ≤ fieldConstant) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (hTopPowFourLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (hInitialCapacityGeOne : 1 ≤ G')
    (hG : (50 * fieldConstant * N ^ 2 * T) ^ 2 * G' ≤ G) (hSupportingCondition : 0 ≤ A) (hA : A ≤ 3 * N * G') (hLogTermNonneg : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (fieldConstant * N ^ 2 * T * G')) (hOuterRadiusNonneg : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (hOuterComplexityNonneg : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (fieldConstant * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have data_const_le_T : 1 ≤ fieldConstant := hDerivedBoundOrVanishing.trans hdc
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hScalarNeZero : 0 ≤ N := by linarith
  have hInitialCapacityNonneg : 0 ≤ G' := by linarith
  obtain ⟨hInnerAmplifiedBudgetLe, hGK, hAdmissibleFiltrationNonnegative, hPositiveScaleFactor⟩ := scaleFiltration data_const_le_T hN hSummationOrLowerBound hInitialCapacityGeOne hG
  have hConstantLeThreshold : 1 ≤ fieldConstant * T := one_le_mul_of_one_le_of_one_le data_const_le_T hSummationOrLowerBound
  have hK0 : 0 ≤ fieldConstant * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left hConstantLeThreshold (mul_nonneg (sq_nonneg N) hInitialCapacityNonneg), mul_nonneg (sq_nonneg N) hInitialCapacityNonneg]
  have hRequiredSideCondition : 0 ≤ G := by linarith
  have hYStrict : 0 ≤ fieldConstant * N ^ 7 * G' * (fieldConstant * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hScalarNeZero 7)) hInitialCapacityNonneg) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hCapacityOverErrorGeOne : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ hCapacityOverErrorGeOne (by norm_num)
      _ ≤ Λ := hΛ
  have hCountCapacityNonneg : 0 ≤ 3 * N * G' := by have := mul_nonneg hScalarNeZero hInitialCapacityNonneg; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ hLogTermNonneg hCountCapacityNonneg
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (fieldConstant * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg hScalarNeZero 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSupportingCondition) (pow_nonneg hScalarNeZero 3)) hLogTermNonneg
    have hInstantiatedEstimate := mul_le_mul hdc s2 s0 (by linarith)
    have hPairingComparisonFormula := mul_le_mul_of_nonneg_right hInstantiatedEstimate (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [hPairingComparisonFormula, hPositiveScaleFactor, hYStrict]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have hNormNonzeroOrSign : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) hInitialCapacityNonneg; linarith
    have s1 := mul_le_mul hM₂ hH₂ hOuterComplexityNonneg hNormNonzeroOrSign
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (fieldConstant * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg hScalarNeZero 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hOuterRadiusNonneg) (pow_nonneg hScalarNeZero 3)) hOuterComplexityNonneg
    have hInstantiatedEstimate := mul_le_mul hdc s2 s0 (by linarith)
    have hPairingComparisonFormula := mul_le_mul_of_nonneg_right hInstantiatedEstimate (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have hCountPowSixCostNonneg : 0 ≤ fieldConstant * N ^ 6 * G' * (fieldConstant * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ fieldConstant) (pow_nonneg hScalarNeZero 6)) hInitialCapacityNonneg) hK0
      linarith
    have hTerminalRelation := mul_le_mul_of_nonneg_left hN hCountPowSixCostNonneg
    linarith [hPairingComparisonFormula, hPositiveScaleFactor, hYStrict, hTerminalRelation]
  · linarith [mul_le_mul_of_nonneg_left hConstantLeThreshold (mul_nonneg (sq_nonneg N) hInitialCapacityNonneg)]
  · linarith [mul_nonneg hScalarNeZero hK0]

theorem scaledShiftCols {d fieldConstant N T G' L₁ L₂ : ℝ} (hDerivedBoundOrVanishing : 1 ≤ d) (hdc : d ≤ fieldConstant) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (hInitialCapacityGeOne : 1 ≤ G') (hOneAddNonneg : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (hScaledProductEstimate : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + fieldConstant * N * (N * (G' + 2)) * L₁ ∧
    N * G' + fieldConstant * N * (N * (G' + 2)) * L₁ ≤ 13 * (fieldConstant * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + fieldConstant * N * (N * (G' + 2)) * L₁) + fieldConstant * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + fieldConstant * N * (N * (G' + 2)) * L₁) + fieldConstant * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (fieldConstant * N ^ 2 * T * G') := by
  have hScalarNeZero : 0 ≤ N := by linarith
  have hInitialCapacityNonneg : 0 ≤ G' := by linarith
  have data_const_le_T : 0 ≤ fieldConstant := by linarith
  have hSecondComparison : 0 ≤ fieldConstant * N := mul_nonneg data_const_le_T hScalarNeZero
  have hCountCapacityNonneg : 0 ≤ N * G' := mul_nonneg hScalarNeZero hInitialCapacityNonneg
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN hScalarNeZero]
  have hCountSqLeMulInitialCapacity : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left hInitialCapacityGeOne (sq_nonneg N)]
  have hCountSqCapacityNonneg : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) hInitialCapacityNonneg
  have hConstantLeThreshold : 1 ≤ fieldConstant * T := one_le_mul_of_one_le_of_one_le (hDerivedBoundOrVanishing.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ fieldConstant * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left hConstantLeThreshold hCountSqCapacityNonneg]
  have hSupportingCondition : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left hInitialCapacityGeOne hScalarNeZero]
  have hI0 : 0 ≤ fieldConstant * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg hSecondComparison hSupportingCondition) hOneAddNonneg
  have hLogTermNonneg : 0 ≤ N * G' + fieldConstant * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + fieldConstant * N * (N * (G' + 2)) * L₁ ≤ 13 * (fieldConstant * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA hSecondComparison) h1b hOneAddNonneg
      (by linarith [mul_nonneg hSecondComparison hCountCapacityNonneg])
    linarith [mul_le_mul_of_nonneg_right hNN hInitialCapacityNonneg]
  have hOuterRadiusNonneg : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have hTransferredBound : 0 ≤ fieldConstant * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg hSecondComparison hOuterRadiusNonneg) hScaledProductEstimate
  refine ⟨hSupportingCondition, hA, hLogTermNonneg, hH₁, hOuterRadiusNonneg, hM₂, by linarith [mul_nonneg hScalarNeZero hLogTermNonneg], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ hScalarNeZero
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ hSecondComparison) h2b hScaledProductEstimate (by linarith [mul_nonneg hSecondComparison hCountSqCapacityNonneg])
  linarith

end DivisibilityBounds

/-- The two nested box sum approximation costs satisfy the required exceptional prime weight bounds, and the outer radius and complexity fit the scale. -/
theorem iterated_box_budget_bounds {d fieldConstant N T G e Λ G' e' : ℝ} (hDerivedBoundOrVanishing : 1 ≤ d) (hdc : d ≤ fieldConstant) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (hTopPowFourLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (hInitialCapacityGeOne : 1 ≤ G') (he'0 : 0 < e')
    (hTotalErrorLeOne : e' ≤ 1) (hRepresentationEq : Real.log (G' / e') ≤ T) (hFactorLeScale : N ≤ Real.exp T)
    (hG : (50 * fieldConstant * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + fieldConstant * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + fieldConstant * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + fieldConstant * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          fieldConstant * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + fieldConstant * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        fieldConstant * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have hScalarNeZero : 0 ≤ N := by linarith
  have hInitialCapacityNonneg : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN hScalarNeZero]
  have hCountSqGeOne : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hCountSqLeMulInitialCapacity : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left hInitialCapacityGeOne (sq_nonneg N)]
  have hCountSqCapacityNonneg : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) hInitialCapacityNonneg
  have hInnerLogArgumentGeOne : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have hInnerLogArgumentLe : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have hOuterLogArgumentGeOne : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have hOuterLogArgumentLe : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨hOneAddNonneg, h1b⟩ := DivisibilityBounds.log_cost_le_four_mul_scale hN hT hInitialCapacityGeOne he'0 hRepresentationEq hFactorLeScale (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) hInnerLogArgumentGeOne hInnerLogArgumentLe
  obtain ⟨hScaledProductEstimate, h2b⟩ := DivisibilityBounds.log_cost_le_four_mul_scale hN hT hInitialCapacityGeOne he'0 hRepresentationEq hFactorLeScale (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) hOuterLogArgumentGeOne hOuterLogArgumentLe
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at hOneAddNonneg h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at hScaledProductEstimate h2b ⊢
  obtain ⟨hSupportingCondition, hA, hLogTermNonneg, hH₁, hOuterRadiusNonneg, hM₂, hOuterComplexityNonneg, hH₂⟩ := DivisibilityBounds.scaledShiftCols hDerivedBoundOrVanishing hdc hN hT hInitialCapacityGeOne hOneAddNonneg h1b hScaledProductEstimate h2b
  exact ⟨hLogTermNonneg, DivisibilityBounds.two_stage_costs_le_prime_scale hDerivedBoundOrVanishing hdc hN hT hTopPowFourLeG he he1 hΛ hInitialCapacityGeOne hG hSupportingCondition hA hLogTermNonneg hH₁ hOuterRadiusNonneg hM₂ hOuterComplexityNonneg hH₂⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.MatrixDefectCalculus
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

namespace ModularSampleArithmetic

theorem locally_uniform_comp_bijective {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) {f : Γ → Δ}
    (hf : Function.Bijective f) : IsLocallyUniform (f ∘ E) := by
  refine ⟨h.1.comp f, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := hf.2 c
  have hFunctionEquality : (fun ω => (f ∘ E) ω = f a) = (fun ω => E ω = a) :=
    funext fun ω => propext hf.1.eq_iff
  rw [hFunctionEquality, h.2 a, Fintype.card_of_bijective hf]

theorem nat_eq_of_mod_and_div_eq {a b k : ℕ} (h1 : a % k = b % k) (h2 : a / k = b / k) : a = b := by
  rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]

theorem nat_mod_eq_of_zmod_cast_eq {a b n : ℕ} (h : (a : ZMod n) = (b : ZMod n)) : a % n = b % n := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast] using this

theorem div_lt_of_lt_mul_right {a k n : ℕ} (hk : 0 < k) (h : a < k * n) : a / k < n :=
  (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact h)

theorem mixed_radix_nat_decomposition (m0 M a : ℕ) :
    a = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) * (m0 * M) + a % m0) := by
  have h1 := Nat.div_add_mod a (m0 * M)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) = q at h1 ⊢
  generalize a % (m0 * M) = r at h1 h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h1
  subst h2
  ring

theorem mixed_radix_mod_decomposition (m0 M v₁ a : ℕ) :
    a % (m0 * M * v₁) = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) % v₁ * (m0 * M) + a % m0) := by
  have h0 := Nat.mod_mul (x := a) (a := m0 * M) (b := v₁)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  rw [h0]
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) % v₁ = q
  generalize a % (m0 * M) = r at h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h2
  ring

end ModularSampleArithmetic

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta ShuktaAnalysis

/-- A sufficiently strong capacity bound yields rescaled data with a power of the original scale, controlled tolerance and error, and increased capacity. -/
theorem exists_power_rescaled_capacity (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ k : ℕ) (hc₁ : 1 ≤ c₁)
    (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g → ∃ sc' : DigitApproximationScales,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.HasAccurateFieldWindow c₁ sc' g := by
  refine ⟨45 * k * c₁ + 5 * k, fun w sc g hGaloisGridParams => ?_⟩
  obtain ⟨hR, -, hCompatibleBasePrimeWeights, data_const_le_T⟩ := hGaloisGridParams
  obtain ⟨⟨he, hτ⟩, hK, hPointwiseFormula, hScalePowLeBeta, hScalePowLeLo, hScalePowLeLambda, hlo, hShortPrimeSupport, hY⟩ := hR
  have hIndexPos : k ≠ 0 := by omega
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_scale
  have hTargetNonzero : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hSummationOrLowerBound
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ hSummationOrLowerBound h
  have hOneLeScale : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hSummationOrLowerBound) hScalePowLeBeta
  have hStrictNondegeneracy : (0 : ℝ) < g.β := g.base_scale_pos
  have hOneLeBetaMulScaleT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBetaScalePowersMonotone : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ hOneLeBetaMulScaleT h
  have hAuxiliaryScaleInequality : k * c₁ ≤ 45 * k * c₁ + 5 * k := by nlinarith
  have hIntermediateComparison : (sc.T ^ k) ^ c₁ ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul]; exact hmono hAuxiliaryScaleInequality
  have h1 : (sc.T ^ k) ^ c₁ ≤ g.β := hIntermediateComparison.trans hScalePowLeBeta
  have h2 : (sc.T ^ k) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by nlinarith)) hScalePowLeBeta
  have h4 : (g.β * sc.T ^ k) ^ c₁ ≤ (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc (g.β * sc.T ^ k) ^ c₁ ≤ ((g.β * sc.T) ^ k) ^ c₁ := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ hOneLeScale hIndexPos
      _ = (g.β * sc.T) ^ (k * c₁) := by rw [← pow_mul]
      _ ≤ _ := hBetaScalePowersMonotone hAuxiliaryScaleInequality
  have h5 : ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 ≤
      (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 = (g.β * sc.T ^ (2 * k)) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ (2 * k)) ^ (20 * c₁) := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ hOneLeScale (by omega)
      _ = (g.β * sc.T) ^ (2 * k * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := hBetaScalePowersMonotone (by nlinarith)
  have hTPowKPos : sc.T ≤ sc.T ^ k := le_self_pow₀ hSummationOrLowerBound hIndexPos
  have hX1 : (1 : ℝ) ≤ (sc.T ^ k) ^ c₁ := one_le_pow₀ (one_le_pow₀ hSummationOrLowerBound)
  have hQuantityNonneg : (0 : ℝ) < (sc.T ^ k) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have hXCoordRelation : sc.T ^ k ≤ (sc.T ^ k) ^ c₁ := le_self_pow₀ (one_le_pow₀ hSummationOrLowerBound) (by omega)
  have he0 : 0 < sc.e := sc.entropy_drop_pos
  have hRequiredSideCondition : 0 ≤ sc.G := le_trans (by linarith [sc.hundred_le_scale]) sc.scale_le_size_bound
  have hCapacityPowerComparison : (0 : ℝ) < sc.T ^ (45 * k * c₁ + 5 * k) := pow_pos hTargetNonzero _
  have hinv : sc.T ^ (45 * k * c₁ + 5 * k) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ hCapacityPowerComparison he0]; exact he
  have h3 : ((sc.T ^ k) ^ c₁) ^ 2 ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have hYX : ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (45 * k * c₁ + 5 * k) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have hPowerScaleLeEnlargedCapacity : sc.T ^ k ≤ max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ k ≤ g.β * sc.T ^ k := le_mul_of_one_le_left (by positivity) hOneLeScale
      _ ≤ (g.β * sc.T ^ k) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := k) hSummationOrLowerBound]) (by omega)
  have hCellWeightUpperEstimate : g.β⁻¹ ≤ (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 := by
    have : (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 = ((sc.T ^ k) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) / ((sc.T ^ k) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans hScalePowLeLambda
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.weight_normalizer_ge_error_ratio
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ k) ^ c₁ * sc.G * (sc.T ^ k) ^ c₁ * sc.e = sc.G * (((sc.T ^ k) ^ c₁) ^ 2 * sc.e) := by
            ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : DigitApproximationScales :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ k, e := ((sc.T ^ k) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁), lo := sc.lo, Y := sc.Y,
      has_bounded_filtration_support := sc.has_bounded_filtration_support, one_le_digit_depth := sc.one_le_digit_depth, depth_mul_log_endpoint_le := sc.depth_mul_log_endpoint_le.trans hTPowKPos,
      hundred_le_scale := sc.hundred_le_scale.trans hTPowKPos, scale_le_size_bound := hPowerScaleLeEnlargedCapacity, entropy_drop_pos := inv_pos.mpr hQuantityNonneg,
      error_le_scale_bound := by rw [one_div]; exact inv_anti₀ (by positivity) hXCoordRelation, mismatch_tolerance_pos := inv_pos.mpr hStrictNondegeneracy,
      mismatch_le_error_ratio_pow := hCellWeightUpperEstimate, weight_normalizer_ge_error_ratio := hΛ }
  have hζ : (sc.T ^ (45 * k * c₁ + 5 * k))⁻¹ ≤ ((sc.T ^ k) ^ c₁)⁻¹ := inv_anti₀ hQuantityNonneg hIntermediateComparison
  have hW : HasScaledPrimeWindow c₁ sc' g sc'.T :=
    ⟨hK.trans hTPowKPos, hPointwiseFormula.trans hTPowKPos, h1, h4.trans hScalePowLeLo, h4.trans hScalePowLeLambda, hlo, fun P hP => by
      obtain ⟨ha, hb⟩ := hShortPrimeSupport P hP
      refine ⟨ha, hb.trans ?_⟩
      gcongr, hY⟩
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, hW⟩, hW, ShuktaAnalyticData.HasTripleDivisorWindow.mono w hζ hCompatibleBasePrimeWeights, data_const_le_T.trans hTPowKPos⟩
  show (sc.T ^ k) ^ c₁ * sc.e ≤ ((sc.T ^ k) ^ c₁)⁻¹
  have hRescaledPowerNonzero : (sc.T ^ k) ^ c₁ ≠ 0 := hQuantityNonneg.ne'
  calc (sc.T ^ k) ^ c₁ * sc.e = ((sc.T ^ k) ^ c₁) ^ 2 * sc.e * ((sc.T ^ k) ^ c₁)⁻¹ := by
        first | (field_simp; ring) | field_simp
    _ ≤ 1 * ((sc.T ^ k) ^ c₁)⁻¹ := by gcongr
    _ = ((sc.T ^ k) ^ c₁)⁻¹ := one_mul _

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The residue ideal norm equals the prime raised to its residue degree, which lies between one and the field degree. -/
theorem residue_norm_prime_pow_and_degree (p : LiftedFiltration L) :
    Ideal.absNorm p.1.residueKernelIdeal = (p.1.P : ℕ) ^ idealNormPrimeLog L p.1.P p.1.residueKernelIdeal ∧
      1 ≤ idealNormPrimeLog L p.1.P p.1.residueKernelIdeal ∧ idealNormPrimeLog L p.1.P p.1.residueKernelIdeal ≤ Module.finrank ℚ L := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.residueKernelIdeal := prime_mem_residue_hom_ker p.1.ι
  have hmax : p.1.residueKernelIdeal.IsMaximal := (residue_kernel_maximal_lies_over (p.1.P : ℕ) p.1.ι).1
  have hdvd : Ideal.absNorm p.1.residueKernelIdeal ∣ (p.1.P : ℕ) ^ Module.finrank ℚ L := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    have h2 : Ideal.absNorm (Ideal.span {((p.1.P : ℕ) : 𝓞 L)}) = (p.1.P : ℕ) ^ Module.finrank ℚ L := by
      rw [Ideal.absNorm_span_singleton]
      have : ((p.1.P : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) ((p.1.P : ℕ) : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
      simp [Int.natAbs_pow]
    rwa [h2] at h1
  obtain ⟨m, hm, hPrimePowerCastOrFactorEq⟩ := (Nat.dvd_prime_pow hPp).1 hdvd
  have hf : idealNormPrimeLog L p.1.P p.1.residueKernelIdeal = m := by
    unfold idealNormPrimeLog; rw [hPrimePowerCastOrFactorEq]; exact Nat.log_pow hPp.one_lt m
  have hSideCondition : Ideal.absNorm p.1.residueKernelIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hmax.ne_top
  refine ⟨by rw [hf, hPrimePowerCastOrFactorEq], ?_, by rw [hf]; exact hm⟩
  rw [hf]; rcases Nat.eq_zero_or_pos m with h0 | h0
  · exact absurd (by rw [hPrimePowerCastOrFactorEq, h0, pow_zero]) hSideCondition
  · exact h0

/-- There is a full set of distinct residue representatives with bounded house, including zero and with all integer representatives nonnegative. -/
theorem exists_bounded_residue_representatives {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c : ℝ} (hb : HasIntegralBasisBounds b c)
    (p : LiftedFiltration L) :
    ∃ (C : Type) (_ : Fintype C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Function.Injective (fun v => p.1.ι (ul v)) ∧
      (∀ a : 𝓞 L, ∃ v, p.1.ι (ul v) = p.1.ι a) ∧
      Fintype.card C = Ideal.absNorm p.1.residueKernelIdeal ∧ 2 ≤ Fintype.card C ∧
      (∀ v, NumberField.house (ul v : L) ≤ c ^ 5 * (p.1.P : ℕ)) ∧
      ∀ v (n : ℤ), ul v = (n : 𝓞 L) → 0 ≤ n := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.residueKernelIdeal := prime_mem_residue_hom_ker p.1.ι
  have hmax : p.1.residueKernelIdeal.IsMaximal := (residue_kernel_maximal_lies_over (p.1.P : ℕ) p.1.ι).1
  have hbot : p.1.residueKernelIdeal ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hmem; exact hPp.ne_zero (by exact_mod_cast hmem)
  obtain ⟨hN, -, hfd⟩ := residue_norm_prime_pow_and_degree p
  have hcard0 : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = Ideal.absNorm p.1.residueKernelIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 L ⧸ p.1.residueKernelIdeal) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard0]; exact (Ideal.absNorm_eq_zero_iff (I := p.1.residueKernelIdeal)).not.2 hbot
  letI : Fintype (𝓞 L ⧸ p.1.residueKernelIdeal) := Fintype.ofFinite _
  letI : Field (𝓞 L ⧸ p.1.residueKernelIdeal) := Ideal.Quotient.field p.1.residueKernelIdeal
  obtain ⟨rep, hrep, hRepresentativeHouseComparison⟩ := hb.scalar_extension_comparison hbot
  have hKernelCondition : ∀ x y : 𝓞 L, p.1.ι x = p.1.ι y ↔
      Ideal.Quotient.mk p.1.residueKernelIdeal x = Ideal.Quotient.mk p.1.residueKernelIdeal y := by
    intro x y
    rw [Ideal.Quotient.eq, Pair.residueKernelIdeal, RingHom.mem_ker, map_sub, sub_eq_zero]
  let ul : 𝓞 L ⧸ p.1.residueKernelIdeal → 𝓞 L := fun r =>
    if h : ∃ n : ℕ, n < (p.1.P : ℕ) ∧ Ideal.Quotient.mk p.1.residueKernelIdeal (n : 𝓞 L) = r
    then ((Nat.find h : ℕ) : 𝓞 L) else rep r
  have hul : ∀ r, Ideal.Quotient.mk p.1.residueKernelIdeal (ul r) = r := by
    intro r; simp only [ul]; split_ifs with h
    · exact (Nat.find_spec h).2
    · exact hrep r
  have hc1 : 1 ≤ c := hb.one_le
  have hc0 : 0 ≤ c := by linarith
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast hPp.one_lt.le
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hBasisCardPos : 0 < Fintype.card D := by rw [hd]; exact Module.finrank_pos
  have hScaleIdentity : (Ideal.absNorm p.1.residueKernelIdeal : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (p.1.P : ℕ) := by
    have h1 : (Ideal.absNorm p.1.residueKernelIdeal : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card D := by
      rw [hN, hd]; push_cast
      exact pow_le_pow_right₀ hP1 hfd
    calc (Ideal.absNorm p.1.residueKernelIdeal : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ (((p.1.P : ℕ) : ℝ) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (p.1.P : ℕ) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hBasisCardPos.ne']
  have hint : ∀ (r : 𝓞 L ⧸ p.1.residueKernelIdeal) (z : ℤ), Ideal.Quotient.mk p.1.residueKernelIdeal (z : 𝓞 L) = r →
      ∃ n : ℕ, n < (p.1.P : ℕ) ∧ Ideal.Quotient.mk p.1.residueKernelIdeal (n : 𝓞 L) = r := by
    intro r z hz
    have hPz : (0 : ℤ) < ((p.1.P : ℕ) : ℤ) := by exact_mod_cast hPp.pos
    refine ⟨(z % ((p.1.P : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos z hPz
      have h0 := Int.emod_nonneg z hPz.ne'
      omega
    · rw [← hz, Ideal.Quotient.eq]
      have h0 := Int.emod_nonneg z hPz.ne'
      have hcast : (((z % ((p.1.P : ℕ) : ℤ)).toNat : ℕ) : 𝓞 L) = ((z % ((p.1.P : ℕ) : ℤ) : ℤ) : 𝓞 L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [hcast, ← Ideal.neg_mem_iff, neg_sub]
      have hsplit : (z : 𝓞 L) - ((z % ((p.1.P : ℕ) : ℤ) : ℤ) : 𝓞 L) =
          ((p.1.P : ℕ) : 𝓞 L) * ((z / ((p.1.P : ℕ) : ℤ) : ℤ) : 𝓞 L) := by
        have h := congrArg (Int.cast : ℤ → 𝓞 L) (Int.mul_ediv_add_emod z ((p.1.P : ℕ) : ℤ))
        push_cast at h
        linear_combination -h
      rw [hsplit]; exact Ideal.mul_mem_right _ _ hmem
  refine ⟨𝓞 L ⧸ p.1.residueKernelIdeal, inferInstance, 0, ul, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∃ n : ℕ, n < (p.1.P : ℕ) ∧ Ideal.Quotient.mk p.1.residueKernelIdeal (n : 𝓞 L) = 0 :=
      ⟨0, hPp.pos, by simp⟩
    simp only [ul, dif_pos h]
    rw [(Nat.find_eq_zero h).2 ⟨hPp.pos, by simp⟩]; simp
  · intro r s hrs
    have := (hKernelCondition _ _).1 hrs
    rwa [hul, hul] at this
  · intro a
    exact ⟨Ideal.Quotient.mk p.1.residueKernelIdeal a, (hKernelCondition _ _).2 (hul _)⟩
  · rw [← Nat.card_eq_fintype_card, hcard0]
  · exact Fintype.one_lt_card
  · intro r
    simp only [ul]; split_ifs with h
    · have hlt := (Nat.find_spec h).1
      have : ((((Nat.find h : ℕ) : 𝓞 L)) : L) = (((Nat.find h : ℕ) : ℤ) : L) := by simp
      rw [this, NumberField.house_intCast]
      have h5 : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ hc1
      have : (((Nat.find h : ℕ) : ℤ) : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast hlt.le
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · calc NumberField.house (rep r : L) ≤ c ^ 2 * basisCoeffMaxAbs b (rep r) := hb.house_le_sq_const_mul_max_coeff _
        _ ≤ c ^ 2 * (c * (p.1.P : ℕ)) := by
            gcongr
            exact (hRepresentativeHouseComparison r).trans (mul_le_mul_of_nonneg_left hScaleIdentity hc0)
        _ = c ^ 3 * (p.1.P : ℕ) := by ring
        _ ≤ c ^ 5 * (p.1.P : ℕ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by norm_num)) (by positivity)
  · intro r n hn
    simp only [ul] at hn; split_ifs at hn with h
    · have : (((Nat.find h : ℕ) : ℤ)) = n := by exact_mod_cast hn
      omega
    · exact absurd (hint r n (by rw [← hn]; exact hrep r)) h

private theorem residue_pow_abs_norm_eq_self (p : LiftedFiltration L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.residueKernelIdeal = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hmax : p.1.residueKernelIdeal.IsMaximal := (residue_kernel_maximal_lies_over (p.1.P : ℕ) p.1.ι).1
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.residueKernelIdeal := prime_mem_residue_hom_ker p.1.ι
  have hbot : p.1.residueKernelIdeal ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hmem; exact p.1.P.2.ne_zero (by exact_mod_cast hmem)
  have hcard0 : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = Ideal.absNorm p.1.residueKernelIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 L ⧸ p.1.residueKernelIdeal) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard0]; exact (Ideal.absNorm_eq_zero_iff (I := p.1.residueKernelIdeal)).not.2 hbot
  letI : Fintype (𝓞 L ⧸ p.1.residueKernelIdeal) := Fintype.ofFinite _
  letI : Field (𝓞 L ⧸ p.1.residueKernelIdeal) := Ideal.Quotient.field p.1.residueKernelIdeal
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk p.1.residueKernelIdeal a)
  rw [← Nat.card_eq_fintype_card, hcard0] at h1
  have h2 := congrArg (Ideal.Quotient.lift p.1.residueKernelIdeal p.1.ι (fun x hx => hx)) h1
  erw [map_pow, Ideal.Quotient.lift_mk] at h2
  exact h2

theorem residue_frobenius_comp_injective (p : LiftedFiltration L) {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) {C : Type} {ul : C → 𝓞 L}
    (hul : Function.Injective fun v => p.1.ι (ul v)) :
    Function.Injective fun v => p.1.ι (σ • ul v) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  intro v w hvw
  simp only [hσ] at hvw
  exact hul (frobenius_inj _ (p.1.P : ℕ) (by simpa [frobenius_def] using hvw))

/-- Raising the residue of the Frobenius image to the inverse Frobenius exponent recovers the original residue. -/
theorem residue_eq_frob_pow_inverse (p : LiftedFiltration L) {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) (a : 𝓞 L) :
    p.1.ι a = p.1.ι (σ • a) ^ ((p.1.P : ℕ) ^ (idealNormPrimeLog L p.1.P p.1.residueKernelIdeal - 1)) := by
  obtain ⟨hN, hf1, -⟩ := residue_norm_prime_pow_and_degree p
  rw [hσ, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hf1, ← hN, residue_pow_abs_norm_eq_self]

/-- The residue degree equals one exactly when the automorphism inducing Frobenius at the lifted prime is the identity. -/
theorem residue_degree_eq_one_iff_frob_eq_one (p : LiftedFiltration L) {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) :
    idealNormPrimeLog L p.1.P p.1.residueKernelIdeal = 1 ↔ σ = 1 := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  obtain ⟨hN, hf1, -⟩ := residue_norm_prime_pow_and_degree p
  constructor
  · intro hf
    have hfix : ∀ a : 𝓞 L, p.1.ι a ^ (p.1.P : ℕ) = p.1.ι a := by
      intro a; have := residue_pow_abs_norm_eq_self p a; rwa [hN, hf, pow_one] at this
    obtain ⟨σ₀, -, huniq⟩ := exists_unique_residue_frobenius (L := L) (p.1.P : ℕ) p.2 p.1.ι
    rw [huniq σ hσ, huniq 1 (fun x => by rw [one_smul, hfix])]
  · intro h1
    subst h1
    have hmax : p.1.residueKernelIdeal.IsMaximal := (residue_kernel_maximal_lies_over (p.1.P : ℕ) p.1.ι).1
    have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.residueKernelIdeal := prime_mem_residue_hom_ker p.1.ι
    have hbot : p.1.residueKernelIdeal ≠ ⊥ := by
      intro h; rw [h, Ideal.mem_bot] at hmem; exact hPp.ne_zero (by exact_mod_cast hmem)
    have hcard0 : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = Ideal.absNorm p.1.residueKernelIdeal := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hfin : Finite (𝓞 L ⧸ p.1.residueKernelIdeal) := by
      apply Nat.finite_of_card_ne_zero
      rw [hcard0]; exact (Ideal.absNorm_eq_zero_iff (I := p.1.residueKernelIdeal)).not.2 hbot
    letI : Fintype (𝓞 L ⧸ p.1.residueKernelIdeal) := Fintype.ofFinite _
    letI : Field (𝓞 L ⧸ p.1.residueKernelIdeal) := Ideal.Quotient.field p.1.residueKernelIdeal
    have hPartitionPreservation : ∀ x : 𝓞 L ⧸ p.1.residueKernelIdeal, x ^ (p.1.P : ℕ) = x := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply RingHom.injective (Ideal.Quotient.lift p.1.residueKernelIdeal p.1.ι (fun x hx => hx))
      erw [map_pow, Ideal.Quotient.lift_mk, ← hσ a, one_smul]
    have hSideCondition : (Polynomial.X ^ (p.1.P : ℕ) - Polynomial.X : Polynomial (𝓞 L ⧸ p.1.residueKernelIdeal)) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ hPp.one_lt
    have hle : (Finset.univ : Finset (𝓞 L ⧸ p.1.residueKernelIdeal)).card ≤ (p.1.P : ℕ) := by
      have := Polynomial.card_le_degree_of_subset_roots
        (p := (Polynomial.X ^ (p.1.P : ℕ) - Polynomial.X : Polynomial (𝓞 L ⧸ p.1.residueKernelIdeal)))
        (Z := Finset.univ) (by
          intro x _
          rw [Polynomial.mem_roots hSideCondition, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, hPartitionPreservation, sub_self])
      rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ hPp.one_lt] at this
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard0, hN] at hle
    by_contra hf
    have h2 : 2 ≤ idealNormPrimeLog L p.1.P p.1.residueKernelIdeal := by omega
    have := Nat.pow_le_pow_right hPp.pos h2
    have hP2 := hPp.two_le
    nlinarith

theorem exists_term_repeat_subspace (h : NumberFieldLocalShuktaData L) {fieldConstant : ℝ} {m0 : ℕ} (hS : h.HasBalancedShortIdealElements fieldConstant m0) (hm0 : 0 < m0)
    (hc : (m0 : ℝ) ≤ fieldConstant) (p : LiftedFiltration L) (hP : fieldConstant < (p.1.P : ℕ)) :
    ∃ π : 𝓞 L, π ∈ p.1.residueKernelIdeal ∧ NumberField.house (π : L) ≤ fieldConstant * (p.1.P : ℕ) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.span {π, ((p.1.P : ℕ) : 𝓞 L) ^ e} = p.1.residueKernelIdeal := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.residueKernelIdeal := prime_mem_residue_hom_ker p.1.ι
  have hbot : p.1.residueKernelIdeal ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hmem; exact hPp.ne_zero (by exact_mod_cast hmem)
  obtain ⟨hN, -, hfd⟩ := residue_norm_prime_pow_and_degree p
  obtain ⟨π, hπ, 𝔪, hSpanningFamily, hm, hφ⟩ := hS p.1.residueKernelIdeal hbot
  have hd : Fintype.card h.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis h.b).symm
  have hBasisCardPos : 0 < Fintype.card h.D := by rw [hd]; exact Module.finrank_pos
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast hPp.one_lt.le
  have hScaleIdentity : (Ideal.absNorm p.1.residueKernelIdeal : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ (p.1.P : ℕ) := by
    have h1 : (Ideal.absNorm p.1.residueKernelIdeal : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card h.D := by
      rw [hN, hd]; push_cast
      exact pow_le_pow_right₀ hP1 hfd
    calc (Ideal.absNorm p.1.residueKernelIdeal : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)
        ≤ (((p.1.P : ℕ) : ℝ) ^ Fintype.card h.D) ^ ((1 : ℝ) / Fintype.card h.D) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (p.1.P : ℕ) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hBasisCardPos.ne']
  have hc0 : 0 ≤ fieldConstant := by
    have : (0 : ℝ) ≤ m0 := by positivity
    linarith
  refine ⟨π, hπ, ?_, ?_⟩
  · unfold NumberField.house
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    rw [NumberField.canonicalEmbedding.apply_at]
    exact (hφ φ).1.trans (mul_le_mul_of_nonneg_left hScaleIdentity hc0)
  · intro e he
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hπ
      · exact Ideal.pow_mem_of_mem _ hmem e (by omega)
    · have hcop : 𝔪 ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} = ⊤ := by
        have hnd : ¬ (p.1.P : ℕ) ∣ m0 := fun hUnitDiagVal => by
          have h1 := Nat.le_of_dvd hm0 hUnitDiagVal
          have h2 : ((p.1.P : ℕ) : ℝ) ≤ m0 := by exact_mod_cast h1
          linarith
        have hCoordIdentity : Nat.Coprime m0 ((p.1.P : ℕ) ^ e) :=
          Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hPp).2 hnd))
        have hic : IsCoprime (m0 : ℤ) (((p.1.P : ℕ) ^ e : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hCoordIdentity
        have hAuxIntCoprimePrimePower : IsCoprime (m0 : 𝓞 L) (((p.1.P : ℕ) : 𝓞 L) ^ e) := by
          have := hic.map (Int.castRingHom (𝓞 L)); simpa using this
        have hsup : Ideal.span {(m0 : 𝓞 L)} ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} = ⊤ :=
          Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff _ _).2 hAuxIntCoprimePrimePower)
        rw [eq_top_iff, ← hsup]; exact sup_le_sup_right hm _
      calc p.1.residueKernelIdeal = p.1.residueKernelIdeal * (𝔪 ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e}) := by
            rw [hcop, Ideal.mul_top]
        _ = p.1.residueKernelIdeal * 𝔪 ⊔ p.1.residueKernelIdeal * Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} := Ideal.mul_sup _ _ _
        _ ≤ Ideal.span {π} ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} := by
            rw [hSpanningFamily]; exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _
        _ = Ideal.span {π, ((p.1.P : ℕ) : 𝓞 L) ^ e} := by rw [Ideal.span_insert]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.PlaceSlopeBounds
open Shukta Shukta.DigitFiltrations MetricCone

theorem base_pow_mem_closed {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [ClosedSubspaceSystem.subspace_pow_unit_eq] using ClosedSubspaceSystem.base_pow_mem_closed (T := v.T) (ι := Unit)

theorem origin_mem_unit_lattice {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [ClosedSubspaceSystem.subspace_pow_unit_eq] using v.T.base_pow_mem_lattice Unit

theorem prime_support_of_bounded_slope {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] {z : ValuedFiltration 𝔏} {φ : ℝ} (hz : HasBoundedSlopeRange z φ) : z.HasPrimeSupportInClosedInterval φ :=
  ⟨fun _ ha => hz.step_eq_top_of_le_neg_radius ha, hz.2⟩

theorem place_filtration_le_neg_slope_shift {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {z : ValuedFiltration 𝔏} {φ : ℝ} (hz : HasBoundedSlopeRange z φ) :
    (v.filtrationLift z).pt.1 ≤ v.T.approx_tensor_pow (-φ) v.T.o := by
  refine v.place_filtration_le_of_step_bounds (prime_support_of_bounded_slope hz) (v.T.shift_mem_lattice _ (origin_mem_unit_lattice v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.local_subspace_map_bot, ClosedSubspaceSystem.shift_bot_eq_bot]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.localSubspaceOrderHom (z.step β) ≤ v.T.o := by simpa [ClosedSubspaceSystem.subspace_pow_unit_eq] using hp.2.1
    calc v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (z.step β)) ≤ v.T.approx_tensor_pow (-β) v.T.o :=
          (ClosedSubspaceSystem.shift_le_shift_iff_closed (-β) hp.1 (base_pow_mem_closed v)).2 ho
      _ ≤ v.T.approx_tensor_pow (-φ) v.T.o := ClosedSubspaceSystem.shift_anti_closed (by linarith) (base_pow_mem_closed v)

/-- For bounded slopes, the shifted base at the enlarged radius lies below the place realization of the grid-rounded filtration. -/
theorem tensor_shift_le_place_of_rounding {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {z : ValuedFiltration 𝔏} {φ δ : ℝ} (hz : HasBoundedSlopeRange z φ)
    (hδ : 0 < δ) : v.T.approx_tensor_pow (φ + δ) v.T.o ≤ (v.filtrationLift (z.discretizeLevels δ 0 hδ)).pt.1 := by
  have hIsLubSeq := v.finite_range_lift_spec _ (hz.finite_range_discretize_of_bounded hδ)
  have htop : (z.discretizeLevels δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.discretizeLevels hδ).step_eq_top_of_le_neg_radius le_rfl
  have := hIsLubSeq.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.local_subspace_map_top, neg_neg] using this

theorem eventually_inv_nat_succ_le {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

/-- A filtration with bounded slopes has place realization above the base shifted by the slope bound plus any positive margin. -/
theorem tensor_shift_le_place_add_epsilon {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {z : ValuedFiltration 𝔏} {φ ε : ℝ} (hz : HasBoundedSlopeRange z φ)
    (hε : 0 < ε) : v.T.approx_tensor_pow (φ + ε) v.T.o ≤ (v.filtrationLift z).pt.1 := by
  set c : v.T.toShiftedLatticeSystem.L Unit := ⟨v.T.approx_tensor_pow (φ + ε) v.T.o, v.T.shift_mem_lattice _ (origin_mem_unit_lattice v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → ValuedFiltration 𝔏 := fun k => z.discretizeLevels (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => ContinuousValuedLattice.valuationDistance (v.filtrationLift (w k)).pt (v.filtrationLift z).pt) atTop (𝓝 0) := by
    have hInvNatSuccTendstoZero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hUniformUpperOrConvexity : Tendsto (fun k : ℕ => √(ShiftedValuedLattice.rank (v.T.toShiftedLatticeSystem.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using hInvNatSuccTendstoZero.const_mul (√(ShiftedValuedLattice.rank (v.T.toShiftedLatticeSystem.L Unit)))
    refine squeeze_zero (fun k => ContinuousValuedLattice.valuation_distance_nonneg _ _) (fun k => ?_) hUniformUpperOrConvexity
    refine (ShiftedLatticeFiltration.point_valuation_dist_le_sqrt_rank_dist _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.filtrationLift (w k)) (v.filtrationLift z) ≤ dist (w k) z := by
          simpa using v.lipschitz_filtration_lift.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(totalValuation 𝔏) := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.total_valuation_eq_one, Real.sqrt_one, mul_one]
  have hEventuallyLocal : ∀ᶠ k : ℕ in atTop, c ≤ (v.filtrationLift (w k)).pt := by
    obtain ⟨K, hK⟩ := eventually_inv_nat_succ_le hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.approx_tensor_pow (φ + ε) v.T.o ≤ (v.filtrationLift (w k)).pt.1
    exact (ClosedSubspaceSystem.shift_anti_closed (by linarith [hK k hk]) (base_pow_mem_closed v)).trans (tensor_shift_le_place_of_rounding v hz (hδ k))
  exact ContinuousValuedLattice.le_of_tendsto_valuation_distance (a := fun _ => c) (x := c)
    (by simpa [ContinuousValuedLattice.valuation_distance_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim hEventuallyLocal

theorem tensor_shift_le_place_of_slope_bound {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {z : ValuedFiltration 𝔏} {φ : ℝ} (hz : HasBoundedSlopeRange z φ) :
    v.T.approx_tensor_pow φ v.T.o ≤ (v.filtrationLift z).pt.1 := by
  have hN := (v.filtrationLift z).pt.2
  refine ClosedSubspaceSystem.le_of_le_all_negative_tensor_shifts hN fun ε hε => ?_
  have hC : v.T.approx_tensor_pow (φ + ε) v.T.o ∈ v.T.C Unit := v.T.shift_mem_closed _ _ (base_pow_mem_closed v)
  have h := (ClosedSubspaceSystem.shift_le_shift_iff_closed (-ε) hC (v.T.lattice_le_closed Unit hN)).2 (tensor_shift_le_place_add_epsilon v hz hε)
  rwa [← ClosedSubspaceSystem.shift_add_closed _ _ (base_pow_mem_closed v), show -ε + (φ + ε) = φ by ring] at h

theorem place_point_bounded_of_centered_slopes {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {y : ValuedFiltration 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : HasBoundedSlopeRange y.centerBySlopeMoment φ) : v.T.IsBoundedByBaseShifts (v.centeredFiltrationLift y).pt.1 φ :=
  ⟨tensor_shift_le_place_of_slope_bound v hy, place_filtration_le_neg_slope_shift v hy⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.PlaceSlopeBounds
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaussianPlaceApproximation
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

section FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

theorem embedded_matrix_degree_defect_zero (y : ValuedFiltration 𝔏) : v.integerMatrixDegreeDefect (v.centeredFiltrationLift y) = 0 :=
  (v.centered_lift_metric_and_slope y y).2.1

theorem dist_place_map_le (y y' : ValuedFiltration 𝔏) : dist (v.centeredFiltrationLift y) (v.centeredFiltrationLift y') ≤ dist y y' :=
  (v.centered_lift_metric_and_slope y y').1.trans (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one y y')

theorem embedded_centered_slope_bound {y : ValuedFiltration 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : HasBoundedSlopeRange y.centerBySlopeMoment φ) :
    v.T.IsBoundedByBaseShifts (v.centeredFiltrationLift y).pt.1 φ :=
  PlaceSlopeBounds.place_point_bounded_of_centered_slopes v hφ hy

theorem centered_clamp_has_bounded_slopes (hm : totalValuation 𝔏 = 1) (y : ValuedFiltration 𝔏) (a : ℝ≥0) : HasBoundedSlopeRange (y.truncateRange a).centerBySlopeMoment (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hUniformUpperOrConvexity : (y.truncateRange a).slopeMoment ≤ a := by
    have hs : ∀ β, (y.truncateRange a).step β ≤ (ValuedFiltration.const (a : ℝ) : ValuedFiltration 𝔏).step β := by
      intro β
      rw [ValuedFiltration.step_truncate_range, ValuedFiltration.step_const_cut]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := ValuedFiltration.slope_moment_le_of_step_le hs
    rwa [ValuedFiltration.slope_moment_const, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.truncateRange a).slopeMoment := by
    have hs : ∀ β, (ValuedFiltration.const (-(a : ℝ)) : ValuedFiltration 𝔏).step β ≤ (y.truncateRange a).step β := by
      intro β
      rw [ValuedFiltration.step_truncate_range, ValuedFiltration.step_const_cut]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := ValuedFiltration.slope_moment_le_of_step_le hs
    rwa [ValuedFiltration.slope_moment_const, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.truncateRange a).slopeMoment ≤ -(a : ℝ) := by linarith
    rw [ValuedFiltration.centerBySlopeMoment, ValuedFiltration.step_translate_levels, ValuedFiltration.step_truncate_range, if_pos h1]
  · have h1 : ¬ β - -(y.truncateRange a).slopeMoment ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.truncateRange a).slopeMoment ≤ (a : ℝ) := by push_neg; linarith
    rw [ValuedFiltration.centerBySlopeMoment, ValuedFiltration.step_translate_levels, ValuedFiltration.step_truncate_range, if_neg h1, if_neg h2]

/-- Under Gaussian even moment bounds, the distance to the slope-clamped filtration is at most four times the squared radial norm divided by the cutoff. -/
theorem dist_to_clamped_le_second_moment {x : ValuedFiltration 𝔏} (hx : HasGaussianEvenMomentBounds x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.truncateRange a) ≤ 4 * radialNorm x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.opposite_truncation_dist_eq (σ := radialNorm x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.truncateRange a) ^ 2 ≤ (4 * radialNorm x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * radialNorm x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.truncateRange a)]

/-- Gaussian even moment bounds yield a bounded defect-free local point near the filtration embedding with explicit norm-dependent distance. -/
theorem exists_bounded_place_point_of_moments {x : ValuedFiltration 𝔏} (hx : HasGaussianEvenMomentBounds x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.toShiftedLatticeSystem.X, v.integerMatrixDegreeDefect n = 0 ∧ v.T.IsBoundedByBaseShifts n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.centeredFiltrationLift x) ≤ 4 * radialNorm x ^ 2 / a := by
  refine ⟨v.centeredFiltrationLift (x.truncateRange a), embedded_matrix_degree_defect_zero v _, embedded_centered_slope_bound v (by positivity) (centered_clamp_has_bounded_slopes v.total_valuation_eq_one x a), ?_⟩
  calc dist (v.centeredFiltrationLift (x.truncateRange a)) (v.centeredFiltrationLift x) ≤ dist (x.truncateRange a) x := dist_place_map_le v _ _
    _ = dist x (x.truncateRange a) := dist_comm _ _
    _ ≤ 4 * radialNorm x ^ 2 / a := dist_to_clamped_le_second_moment hx ha

end FiltrationLift

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem gaussian_moments_of_replication {x : h.W.M.F} (hx : IsFiniteSupportFiltrationImage h x) : HasGaussianEvenMomentBounds x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact realization_has_gaussian_moment_bounds (W := h.W) hy

/-- An admissible replication filtration admits a defect-free bounded local point within four times its squared radial norm divided by the cutoff. -/
theorem exists_bounded_local_point_of_replication (p : LiftedFiltration L) {x : h.W.M.F} (hx : IsFiniteSupportFiltrationImage h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X, (h.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0 ∧ (h.toPlaceEmbedding p).T.IsBoundedByBaseShifts n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.toPlaceEmbedding p).centeredFiltrationLift x) ≤ 4 * radialNorm x ^ 2 / a :=
  exists_bounded_place_point_of_moments (h.toPlaceEmbedding p) (gaussian_moments_of_replication h hx) ha

end Host

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaussianPlaceApproximation
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}

/-- A change between defect-free local points raises the pairing by at most the centered test norm times the distance between the points. -/
theorem local_pairing_le_add_centered_norm {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) (y : ValuedFiltration 𝔏) {n n' : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) (hn' : v.integerMatrixDegreeDefect n' = 0) : v.b y n ≤ v.b y n' + radialNorm y.centerBySlopeMoment * dist n n' := by
  have hWitnessSecondCondition : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.abs_busemann_le_norm_mul_dist 0 m
    rw [ValuedFiltration.centered_filtration_zero] at h
    have h0 : radialNorm (0 : ValuedFiltration 𝔏) = 0 := by simp [radialNorm]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.centered_lift_metric_and_slope y 0).2.2.2.2) n n' hn hn'
  rw [hWitnessSecondCondition, hWitnessSecondCondition, sub_zero, sub_zero, ValuedFiltration.centered_filtration_zero] at h
  have h' : dist y.centerBySlopeMoment 0 = radialNorm y.centerBySlopeMoment := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem centered_reduction_dist_le (Z : SubspaceReduction B ι R) (y y' : M.F) :
    dist (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration y').centerBySlopeMoment ≤ dist y y' := by
  rw [← Z.reduce_filtration_center_eq, ← Z.reduce_filtration_center_eq]
  exact (Z.dist_reduce_filtration_le _ _).trans (ValuedFiltration.centered_dist_le_dist B.toPlaceEmbedding.total_valuation_eq_one y y')

theorem centered_reduction_radial_norm_eq (Z : SubspaceReduction B ι R) (y : M.F) : radialNorm (Z.reduceFiltration y).centerBySlopeMoment = radialNorm y.centerBySlopeMoment := by
  rw [← Z.reduce_filtration_center_eq]
  exact (Z.reduceFiltration_mean_eq _).2

/-- For a finite-range local test input, the local pairing is bounded above by the centered reduction pairing and a centered norm correction. -/
theorem local_pairing_le_reduced_of_finite (Z : SubspaceReduction B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.toPlaceEmbedding.b y (B.toPlaceEmbedding.centeredFiltrationLift (s • z)) ≤ s * conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z).centerBySlopeMoment + 2 * radialNorm y.centerBySlopeMoment := by
  set v := B.toPlaceEmbedding with statusFlagWeight
  have hm : totalValuation (M.Sub Unit) = 1 := v.total_valuation_eq_one
  set w : M.F := s • z with hw
  set z' : M.F := w.discretizeLevels 1 0 one_pos with hz'
  have hKernelFiniteSupport : (Set.range w.step).Finite := ValuedFiltration.finite_range_step_smul hz s
  have hRoundedTestFiniteRange : (Set.range z'.step).Finite := by
    refine hKernelFiniteSupport.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (ValuedFiltration.step_discretize_levels 1 0 one_pos w a).symm⟩
  have hRoundedTestStepCeil : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', ValuedFiltration.step_discretize_levels]
  have hd : dist w z' ≤ 1 := by
    have h1 := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have hReferenceCharacterization : dist (v.centeredFiltrationLift w) (v.centeredFiltrationLift z') ≤ 1 :=
    ((v.centered_lift_metric_and_slope w z').1).trans ((ValuedFiltration.centered_dist_le_dist hm w z').trans hd)
  have h1 := local_pairing_le_add_centered_norm v y (v.centered_lift_metric_and_slope w w).2.1 (v.centered_lift_metric_and_slope z' z').2.1
  have hy0 : 0 ≤ radialNorm y.centerBySlopeMoment := dist_nonneg
  have hNormalizationStep : v.b y (v.centeredFiltrationLift w) ≤ v.b y (v.centeredFiltrationLift z') + radialNorm y.centerBySlopeMoment := by nlinarith
  have h2 : v.b y (v.centeredFiltrationLift z') ≤ conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z').centerBySlopeMoment := local_pairing_le_centered_red_pairing Z y hRoundedTestFiniteRange hRoundedTestStepCeil
  have h3 := cone_pairing_sub_le_norm_mul_dist (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z').centerBySlopeMoment (Z.reduceFiltration w).centerBySlopeMoment
  have hdr : dist (Z.reduceFiltration z').centerBySlopeMoment (Z.reduceFiltration w).centerBySlopeMoment ≤ 1 := by
    refine (centered_reduction_dist_le Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have hNormSqLePairing : (Z.reduceFiltration w).centerBySlopeMoment = s • (Z.reduceFiltration z).centerBySlopeMoment := by
    rw [hw, Z.reduceFiltration_box_eq, ValuedFiltration.centered_filtration_smul]
  rw [hNormSqLePairing, cone_pairing_smul_right, centered_reduction_radial_norm_eq] at h3
  rw [hNormSqLePairing] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

/-- The local pairing with an embedded scaled filtration is at most the scaled centered reduction pairing plus twice the centered test norm. -/
theorem local_pairing_le_reduced_centered (Z : SubspaceReduction B ι R) (y z : M.F) (s : ℝ≥0) :
    B.toPlaceEmbedding.b y (B.toPlaceEmbedding.centeredFiltrationLift (s • z)) ≤ s * conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z).centerBySlopeMoment + 2 * radialNorm y.centerBySlopeMoment := by
  set v := B.toPlaceEmbedding with statusFlagWeight
  have hm : totalValuation (M.Sub Unit) = 1 := v.total_valuation_eq_one
  have hy0 : 0 ≤ radialNorm y.centerBySlopeMoment := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * radialNorm y.centerBySlopeMoment + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp ValuedFiltration.finite_range_valued_filtrations_dense z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have hDenominatorCondition : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := local_pairing_le_reduced_of_finite Z y z₀ hfin s
  have hReferenceCharacterization : dist (v.centeredFiltrationLift (s • z)) (v.centeredFiltrationLift (s • z₀)) ≤ s * dist z z₀ :=
    ((v.centered_lift_metric_and_slope _ _).1).trans ((ValuedFiltration.centered_dist_le_dist hm _ _).trans (le_of_eq (MetricCone.dist_smul_eq_mul_dist s z z₀)))
  have h1 := local_pairing_le_add_centered_norm v y (v.centered_lift_metric_and_slope (s • z) (s • z)).2.1 (v.centered_lift_metric_and_slope (s • z₀) (s • z₀)).2.1
  have hNormalizationStep : v.b y (v.centeredFiltrationLift (s • z)) ≤ v.b y (v.centeredFiltrationLift (s • z₀)) + radialNorm y.centerBySlopeMoment * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left hReferenceCharacterization hy0]
  have h3 := cone_pairing_sub_le_norm_mul_dist (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z₀).centerBySlopeMoment (Z.reduceFiltration z).centerBySlopeMoment
  have hdr : dist (Z.reduceFiltration z₀).centerBySlopeMoment (Z.reduceFiltration z).centerBySlopeMoment ≤ dist z z₀ := by
    refine (centered_reduction_dist_le Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [centered_reduction_radial_norm_eq] at h3
  have h5 : conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z₀).centerBySlopeMoment ≤ conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z).centerBySlopeMoment + radialNorm y.centerBySlopeMoment * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have hTerminalRelation : (s : ℝ) * conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z₀).centerBySlopeMoment ≤
      s * conePairing (Z.reduceFiltration y).centerBySlopeMoment (Z.reduceFiltration z).centerBySlopeMoment + s * (radialNorm y.centerBySlopeMoment * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * radialNorm y.centerBySlopeMoment * dist z z₀ ≤ ε := by
    have hPositiveMargin : 2 * s * radialNorm y.centerBySlopeMoment * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hDenominatorCondition
    have hArithmeticRewrite : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, hNormalizationStep, hTerminalRelation, h7]

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

/-- Defines the Frobenius action on the algebraic closure of the prime field. -/
def primeClosureFrobeniusAction (P : Nat.Primes) : IsAdmissibleReindexing (primeFieldAlgClosure P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  IsAdmissibleReindexing.frobeniusAction (primeFieldAlgClosure P) P.1

theorem frobenius_action_Q_zero (P : Nat.Primes) : (primeClosureFrobeniusAction P).Q 0 = 1 := by
  simp [IsAdmissibleReindexing.Q]

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- Reduces the divisor filtration and takes its level-zero divisor for the prime closure Frobenius action. -/
def reducedFrobeniusDivisor (c : FiniteGradedFamilyFiltration M) : CompletedFamilyFiltration (primeClosureFrobeniusAction P) R := (Z.reduceDivisorFiltration c).toCompletedFiltration (primeClosureFrobeniusAction P) 0

theorem frobenius_divisor_eval_eq_reduced (c : FiniteGradedFamilyFiltration M) (s : OnePoint (primeFieldAlgClosure P)) : (Z.reducedFrobeniusDivisor c).evaluationFiber s = Z.reducedDivisorEval c (toRealCoordinates s) := by
  unfold reducedFrobeniusDivisor
  rw [FiniteGradedFamilyFiltration.eval_to_completed_filtration]
  cases s <;> rfl

theorem frobenius_divisor_pairing_eq_reduced (c : FiniteGradedFamilyFiltration M) (s : OnePoint (primeFieldAlgClosure P)) (z : R.F) :
    CompletedFamilyFiltration.asymptoticJetPairing s z (Z.reducedFrobeniusDivisor c) = (Z.reduceDivisorFiltration c).asymptoticJetPairing (projectiveChartMatrix s) z := by
  unfold reducedFrobeniusDivisor
  rw [FiniteGradedFamilyFiltration.pairing_to_completed_filtration, frobenius_action_Q_zero, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

/-- The Frobenius divisor satisfies its divisor condition and has degree at most that of the reduced divisor filtration. -/
theorem frobenius_divisor_condition_degree (c : FiniteGradedFamilyFiltration M) : (Z.reducedFrobeniusDivisor c).HasFiniteFiltrationDegree ∧ (Z.reducedFrobeniusDivisor c).degreeDefect ≤ (Z.reduceDivisorFiltration c).degreeDefect := by
  have h := (Z.reduceDivisorFiltration c).degree_to_completed_filtration_le (Λ := primeClosureFrobeniusAction P) 0
  rw [frobenius_action_Q_zero, NNReal.coe_one, div_one] at h
  exact h

theorem projective_coordinates_ne_zero (s : OnePoint (primeFieldAlgClosure P)) : toRealCoordinates s ≠ 0 := by
  cases s <;> simp [toRealCoordinates]

theorem frobenius_divisor_distribution_eq (c : FiniteGradedFamilyFiltration M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.reducedFrobeniusDivisor c).slopeMeasure = (c.evaluationFiber p).slopeMeasure := by
  rw [← CompletedFamilyFiltration.law_completed_filtration_eval (Z.reducedFrobeniusDivisor c) OnePoint.infty, frobenius_divisor_eval_eq_reduced]
  exact Z.reduced_eval_distribution_eq c (projective_coordinates_ne_zero _) hp

theorem frobenius_divisor_radial_norm_eq (c : FiniteGradedFamilyFiltration M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : radialNorm (Z.reducedFrobeniusDivisor c) = radialNorm (c.evaluationFiber p) := by
  rw [← CompletedFamilyFiltration.norm_completed_filtration_eval (Z.reducedFrobeniusDivisor c) OnePoint.infty]
  have h : radialNorm ((Z.reducedFrobeniusDivisor c).evaluationFiber OnePoint.infty) ^ 2 = radialNorm (c.evaluationFiber p) ^ 2 := by
    rw [ValuedFiltration.radial_norm_sq_eq_slope_second_moment, ValuedFiltration.radial_norm_sq_eq_slope_second_moment, CompletedFamilyFiltration.law_completed_filtration_eval, Z.frobenius_divisor_distribution_eq c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end SubspaceReduction
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- Scales the reduced Frobenius divisor by the reciprocal of the sample count times the normalization scale. -/
def normalizedFrobeniusDivisor (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) : CompletedFamilyFiltration (primeClosureFrobeniusAction P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.reducedFrobeniusDivisor c

theorem normalized_frobenius_divisor_eval (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (primeFieldAlgClosure P)) :
    (Z.normalizedFrobeniusDivisor c k a₀).evaluationFiber s = ((k : ℝ≥0) * a₀)⁻¹ • Z.reducedDivisorEval c (toRealCoordinates s) := by
  simp only [normalizedFrobeniusDivisor, CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, Z.frobenius_divisor_eval_eq_reduced]

theorem normalized_frobenius_divisor_pairing (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (primeFieldAlgClosure P)) (z : R.F) :
    CompletedFamilyFiltration.asymptoticJetPairing s z (Z.normalizedFrobeniusDivisor c k a₀) = CompletedFamilyFiltration.asymptoticJetPairing s z (Z.reducedFrobeniusDivisor c) / ((k : ℝ) * a₀) := by
  rw [normalizedFrobeniusDivisor, CompletedFamilyFiltration.completed_filtration_pairing_smul, div_eq_inv_mul]
  push_cast
  ring

theorem normalized_frobenius_divisor_norm (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) :
    radialNorm (Z.normalizedFrobeniusDivisor c k a₀) = radialNorm (Z.reducedFrobeniusDivisor c) / ((k : ℝ) * a₀) := by
  rw [normalizedFrobeniusDivisor, radial_norm_smul, div_eq_inv_mul]
  push_cast
  ring

theorem normalized_frobenius_divisor_condition (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) : (Z.normalizedFrobeniusDivisor c k a₀).HasFiniteFiltrationDegree := by
  unfold CompletedFamilyFiltration.HasFiniteFiltrationDegree
  rw [normalizedFrobeniusDivisor, CompletedFamilyFiltration.extended_filtration_degree_smul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.frobenius_divisor_condition_degree c).1

theorem normalized_frobenius_divisor_degree (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.normalizedFrobeniusDivisor c k a₀).degreeDefect = (Z.reducedFrobeniusDivisor c).degreeDefect / ((k : ℝ) * a₀) := by
  unfold CompletedFamilyFiltration.degreeDefect
  rw [normalizedFrobeniusDivisor, CompletedFamilyFiltration.extended_filtration_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end SubspaceReduction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- The degree of the reduced Frobenius divisor plus the sum of its integrated reduction orders at finitely many points is at most the original degree. -/
theorem frobenius_degree_add_orders_le (c : FiniteGradedFamilyFiltration M) (V : Finset (OnePoint (primeFieldAlgClosure P))) (q : ℕ) :
    (Z.reducedFrobeniusDivisor c).degreeDefect + ∑ x ∈ V, Z.integratedReductionOrder c x q ≤ c.degreeDefect := by
  have h1 := Z.HasAggregateStatusCap c V q
  have h2 := (Z.frobenius_divisor_condition_degree c).2
  linarith


end SubspaceReduction
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

theorem integral_grid_round_of_bounded_steps {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsBoundedIntegralFiltration (shiftedIntegralRounding z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [shifted_rounding_step, shifted_rounding_step, Int.ceil_intCast]
  · rw [shifted_rounding_step]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [shifted_rounding_step]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

/-- The pairing of a divisor with the grid-rounded test filtration is interval integrable over the rounding parameter. -/
theorem interval_integrable_rounded_pairing {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (𝔟 : SaturatedGradedFamily M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.asymptoticJetPairing G (shiftedIntegralRounding z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, statusFlagWeight⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • projectiveChartMatrix v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [projectiveChartMatrix, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [projectiveChartMatrix]
      field_simp
  have hUnitDiagVal : (projectiveChartMatrix v).det ≠ 0 := by rw [projective_chart_det_eq_one]; exact one_ne_zero
  have e : (fun θ => 𝔟.asymptoticJetPairing G (shiftedIntegralRounding z θ)) = fun θ => 𝔟.asymptoticJetPairing (projectiveChartMatrix v) (FiltrationDegreeObjectives.shiftedIntegralRounding θ z) := by
    funext θ
    exact SaturatedGradedFamily.slope_pairing_eq_of_row_smul hUnitDiagVal 𝔟 hG statusFlagWeight _
  rw [e]
  exact FiltrationDegreeObjectives.intervalIntegrable_rounded_pairing 𝔟 v z

theorem to_field_unimodular_matrix {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

theorem reduce_grid_round_eq (z : M.F) (θ : ℝ) : Z.reduceFiltration (shiftedIntegralRounding z θ) = shiftedIntegralRounding (Z.reduceFiltration z) θ := by
  apply ValuedFiltration.ext
  funext a
  rw [reduceFiltration_step_eq, shifted_rounding_step, shifted_rounding_step, reduceFiltration_step_eq]

/-- The divisor pairing of a bounded test filtration is at most the reduced pairing plus the truncated reduction order at the matching point. -/
theorem divisor_pairing_le_reduced_add_order {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.asymptoticJetPairing (toF g) z ≤ (Z.reduceGradedDivisor 𝔟).asymptoticJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) + Z.scalarExtensionOrderHom 𝔟 x q := by
  have hJointDependenceSupport := to_field_unimodular_matrix (𝔽 := 𝔽) hg
  have hdx : (projectiveChartMatrix x).det ≠ 0 := by rw [projective_chart_det_eq_one]; exact one_ne_zero
  have hi1 := interval_integrable_rounded_pairing 𝔟 hJointDependenceSupport z
  have hSecondIndexCondition := interval_integrable_rounded_pairing (Z.reduceGradedDivisor 𝔟) hdx (Z.reduceFiltration z)
  have hPointwiseRewrite : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.asymptoticJetPairing (toF g) (shiftedIntegralRounding z θ) ≤
      (Z.reduceGradedDivisor 𝔟).asymptoticJetPairing (projectiveChartMatrix x) (shiftedIntegralRounding (Z.reduceFiltration z) θ) + Z.scalarExtensionOrderHom 𝔟 x q := by
    intro θ hθ
    have hz := integral_grid_round_of_bounded_steps hlo hhi hθ
    have hz' := Z.reduce_preserves_finite_level hz
    rw [Z.reduce_grid_round_eq] at hz'
    have hs := Z.truncated_divisor_pairing_le_red h hg hgx hz hq
    rw [Z.reduce_grid_round_eq] at hs
    rw [SaturatedGradedFamily.slope_pairing_eq_at_cutoff hJointDependenceSupport 𝔟 hz, SaturatedGradedFamily.slope_pairing_eq_at_cutoff hdx (Z.reduceGradedDivisor 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (hSecondIndexCondition.add intervalIntegrable_const) hPointwiseRewrite
  rw [intervalIntegral.integral_add hSecondIndexCondition intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [SaturatedGradedFamily.slope_pairing_eq_integral_slices hJointDependenceSupport 𝔟 z, SaturatedGradedFamily.slope_pairing_eq_integral_slices hdx (Z.reduceGradedDivisor 𝔟) (Z.reduceFiltration z)]
  simpa using hmono

/-- The filtration pairing is bounded by the reduced pairing and integrated reduction order when the truncation depth is large enough for the slope range. -/
theorem filtration_pairing_le_reduced_add_order (c : FiniteGradedFamilyFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.asymptoticJetPairing (toF g) z ≤ (Z.reduceDivisorFiltration c).asymptoticJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) + Z.integratedReductionOrder c x q := by
  have hJointDependenceSupport := to_field_unimodular_matrix (𝔽 := 𝔽) hg
  have hdx : (projectiveChartMatrix x).det ≠ 0 := by rw [projective_chart_det_eq_one]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).asymptoticJetPairing (toF g) z - if a < 0 then z.slopeMoment else 0 :=
    PolynomialBundleEstimates.integrable_step_sub_strict_baseline c (fun 𝔟 => 𝔟.asymptoticJetPairing (toF g) z)
      (by rw [SaturatedGradedFamily.const_slope_pairing_eq hJointDependenceSupport, FiltrationDegreeTheory.pairing_unit_step_bot_eq_zero])
      (by rw [SaturatedGradedFamily.const_slope_pairing_eq hJointDependenceSupport, ValuedFiltration.pairing_unit_step_top_eq_moment])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.reduceDivisorFiltration c).step a).asymptoticJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) - if a < 0 then (Z.reduceFiltration z).slopeMoment else 0 :=
    PolynomialBundleEstimates.integrable_step_sub_strict_baseline (Z.reduceDivisorFiltration c) (fun 𝔟 => 𝔟.asymptoticJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z))
      (by rw [SaturatedGradedFamily.const_slope_pairing_eq hdx, FiltrationDegreeTheory.pairing_unit_step_bot_eq_zero])
      (by rw [SaturatedGradedFamily.const_slope_pairing_eq hdx, ValuedFiltration.pairing_unit_step_top_eq_moment])
  have hO := Z.integrable_scalar_extension_order c x q
  have hm : (Z.reduceFiltration z).slopeMoment = z.slopeMoment := (Z.reduceFiltration_mean_eq z).1
  have hPointwiseRewrite : ∀ a, ((c.step a).asymptoticJetPairing (toF g) z - if a < 0 then z.slopeMoment else 0) ≤
      (((Z.reduceDivisorFiltration c).step a).asymptoticJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) - if a < 0 then (Z.reduceFiltration z).slopeMoment else 0) +
        Z.scalarExtensionOrderHom (c.step a) x q := by
    intro a
    have hs := Z.divisor_pairing_le_reduced_add_order (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.reduceDivisorFiltration c).step a = Z.reduceGradedDivisor (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.asymptoticJetPairing (toF g) z = ∫ a, ((c.step a).asymptoticJetPairing (toF g) z - if a < 0 then z.slopeMoment else 0) := rfl
    _ ≤ ∫ a, ((((Z.reduceDivisorFiltration c).step a).asymptoticJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) -
          if a < 0 then (Z.reduceFiltration z).slopeMoment else 0) + Z.scalarExtensionOrderHom (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) hPointwiseRewrite
    _ = (Z.reduceDivisorFiltration c).asymptoticJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) + Z.integratedReductionOrder c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end SubspaceReduction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- The truncated filtration pairing is bounded by the corresponding Frobenius divisor pairing and the integrated reduction order. -/
theorem truncated_pairing_le_frob_add_order (c : FiniteGradedFamilyFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {y : M.F} {n : ℕ} (hy : IsBoundedIntegralFiltration y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.finiteJetPairing (toF g) y n ≤ CompletedFamilyFiltration.asymptoticJetPairing x (Z.reduceFiltration y) (Z.reducedFrobeniusDivisor c) + Z.integratedReductionOrder c x q := by
  have hd : (projectiveChartMatrix x).det ≠ 0 := by cases x <;> simp [projectiveChartMatrix, Matrix.det_fin_two]
  rw [Z.frobenius_divisor_pairing_eq_reduced, FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff hd (Z.reduceDivisorFiltration c) (Z.reduce_preserves_finite_level hy)]
  exact Z.truncated_filtration_pairing_le_red c hg hgx hy hq

/-- The original filtration pairing is at most the Frobenius divisor pairing on the reduced test plus the integrated reduction order. -/
theorem filtration_pairing_le_frob_add_order (c : FiniteGradedFamilyFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.asymptoticJetPairing (toF g) z ≤ CompletedFamilyFiltration.asymptoticJetPairing x (Z.reduceFiltration z) (Z.reducedFrobeniusDivisor c) + Z.integratedReductionOrder c x q := by
  rw [Z.frobenius_divisor_pairing_eq_reduced]
  exact Z.filtration_pairing_le_reduced_add_order c hg hgx hlo hhi hq

end SubspaceReduction
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations Filter

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- The sum of interpolation node pairings is bounded by the reduced test paired with the Frobenius divisor evaluation at any residue point. -/
theorem sum_node_pairing_le_frob_eval {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) (s : OnePoint (primeFieldAlgClosure P)) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing ((Z.reducedFrobeniusDivisor D.divisorFiltration).evaluationFiber s) (Z.reduceFiltration y) := by
  rw [Z.frobenius_divisor_eval_eq_reduced]
  exact Z.sum_pairing_le_reduced_divisor_eval D (projective_coordinates_ne_zero s) y

/-- The sum of interpolation node pairings is bounded by the pairing of the reduced Frobenius divisor with the constant lift of the reduced test. -/
theorem sum_node_pairing_le_frob_constant {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing (Z.reducedFrobeniusDivisor D.divisorFiltration) (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction P) (Z.reduceFiltration y)) := by
  haveI : Infinite (OnePoint (primeFieldAlgClosure P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (CompletedFamilyFiltration.tendsto_eval_inner_cofinite (Z.reducedFrobeniusDivisor D.divisorFiltration) (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction P) (Z.reduceFiltration y)))
    (Eventually.of_forall fun s => ?_)
  rw [CompletedFamilyFiltration.eval_const_filtration]
  exact Z.sum_node_pairing_le_frob_eval D s y

end SubspaceReduction
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)


/-- The normalized Frobenius pairing bounds the original truncated pairing from below after subtracting the reduction order allowance and the test approximation error. -/
theorem normalized_frob_pairing_ge_trunc (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {y : M.F} {n : ℕ} (hy : IsBoundedIntegralFiltration y n) {w : R.F}
    (hw : dist w (Z.reduceFiltration y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.integratedReductionOrder c x q ≤ Or) :
    (c.finiteJetPairing (toF g) y n - Or - 6 * radialNorm (Z.reducedFrobeniusDivisor c)) / ((k : ℝ) * a₀) ≤ CompletedFamilyFiltration.asymptoticJetPairing x w (Z.normalizedFrobeniusDivisor c k a₀) := by
  have h1 := Z.truncated_pairing_le_frob_add_order c hg hgx hy hq
  have h2 := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ := Z.reducedFrobeniusDivisor c) (s := x) (z := Z.reduceFiltration y) (z' := w)
  have h3 : dist (Z.reduceFiltration y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := MetricCone.radial_norm_nonneg (Z.reducedFrobeniusDivisor c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.normalized_frobenius_divisor_pairing]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- The normalized Frobenius pairing minus its degree bounds the normalized original truncated pairing after subtracting the original degree and test approximation error. -/
theorem normalized_frob_pairing_sub_degree_ge (c : FiniteGradedFamilyFiltration M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {y : M.F} {n : ℕ} (hy : IsBoundedIntegralFiltration y n) {w : R.F}
    (hw : dist w (Z.reduceFiltration y) ≤ 3) :
    (c.finiteJetPairing (toF g) y n - c.degreeDefect - 6 * radialNorm (Z.reducedFrobeniusDivisor c)) / ((k : ℝ) * a₀) ≤
      CompletedFamilyFiltration.asymptoticJetPairing x w (Z.normalizedFrobeniusDivisor c k a₀) - (Z.normalizedFrobeniusDivisor c k a₀).degreeDefect := by
  have hb := Z.frobenius_degree_add_orders_le c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.truncated_pairing_le_frob_add_order c hg hgx hy (le_refl (2 * n))
  have h2 := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ := Z.reducedFrobeniusDivisor c) (s := x) (z := Z.reduceFiltration y) (z' := w)
  have h3 : dist (Z.reduceFiltration y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := MetricCone.radial_norm_nonneg (Z.reducedFrobeniusDivisor c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.normalized_frobenius_divisor_pairing, Z.normalized_frobenius_divisor_degree, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- The scaled sum of interpolation node pairings is bounded by the normalized Frobenius divisor paired with the constant lift of the reduced test. -/
theorem normalized_sum_pairing_le_frob_constant {m : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, conePairing (D.z v) y) / ((k : ℝ) * a₀) ≤ conePairing (Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀) (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction P) (Z.reduceFiltration y)) := by
  have h := Z.sum_node_pairing_le_frob_constant D y
  rw [normalizedFrobeniusDivisor, MetricCone.cone_pairing_smul_left, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end SubspaceReduction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

/-- Bounds squared distance to a fiber by the two squared norms minus twice the normalized slope pairing. -/
theorem CompletedFamilyFiltration.dist_sq_le_norms_sub_scaled_slope {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {N : RankedSubspaceSystem.{0} K} (ξ : CompletedFamilyFiltration Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.evaluationFiber x) Φ ^ 2 ≤ radialNorm Φ ^ 2 + radialNorm ξ ^ 2 - 2 * CompletedFamilyFiltration.asymptoticJetPairing x (a₀ • Φ) ξ / a₀ := by
  have h1 := CompletedFamilyFiltration.slope_pairing_le_fiber_pairing (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [MetricCone.cone_pairing_smul_left] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : CompletedFamilyFiltration.asymptoticJetPairing x (a₀ • Φ) ξ / a₀ ≤ conePairing Φ (ξ.evaluationFiber x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [MetricCone.dist_sq_eq_norm_sq_sub_pairing, CompletedFamilyFiltration.norm_completed_filtration_eval, MetricCone.cone_pairing_comm (ξ.evaluationFiber x) Φ, mul_div_assoc]
  linarith

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- Bounds the reduced slope pairing below using the original fiber norm, the order bound, and the reduction approximation error. -/
theorem slope_ge_of_reduced_fiber_approx {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x)
    (hoff : D.IsOffDivisor (firstRowKernelVector (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.integratedReductionOrder D.divisorFiltration x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.reduceFiltration ((k : ℝ≥0)⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))) ^ 2 / k - Or - e₁ * radialNorm (Z.reducedFrobeniusDivisor D.divisorFiltration)) / ((k : ℝ) * a₀ ^ 2) ≤
      CompletedFamilyFiltration.asymptoticJetPairing x (t • Φ) (Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀) := by
  have hCastLower : 1 ≤ k := by omega
  have hIndexPos : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hScaleProductBound : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hMatrixDetNeZero : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := generic_pairing_div_le_slope_pairing D hk hMatrixDetNeZero hoff (k : ℝ≥0) (by push_cast; linarith) hIndexPos D.divisorFiltration
  rw [FiniteGradedFamilyFiltration.generic_self_pairing_eq_fiber_norm_sq (c := D.divisorFiltration) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.convolution_fiber_has_integral_cutoff hoff.1
  have hAggregateEquality : (D.totalWindowRadius : ℝ) ≤ k * R₀ := by
    have : D.totalWindowRadius ≤ k * R₀ := by
      unfold PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero hIndexPos
  have hlo : ((k : ℝ≥0)⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [ValuedFiltration.smul_filtration_step hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [ValuedFiltration.smul_filtration_step hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast hCastLower
    nlinarith
  have hReductionComparison := Z.filtration_pairing_le_frob_add_order D.divisorFiltration hg hgx hlo hhi (q := q) (by omega)
  have hlip := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ := Z.reducedFrobeniusDivisor D.divisorFiltration) (s := x)
    (z := Z.reduceFiltration ((k : ℝ≥0)⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g)))) (z' := a₀ • Φ)
  have hn := MetricCone.radial_norm_nonneg (Z.reducedFrobeniusDivisor D.divisorFiltration)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))) ^ 2 / k - Or - e₁ * radialNorm (Z.reducedFrobeniusDivisor D.divisorFiltration) ≤
      CompletedFamilyFiltration.asymptoticJetPairing x (a₀ • Φ) (Z.reducedFrobeniusDivisor D.divisorFiltration) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have hPositiveOrNonneg : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst hPositiveOrNonneg
    rw [MetricCone.zero_smul_cone_point, CompletedFamilyFiltration.completed_filtration_pairing_zero]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have hGeomOrGeodesic : CompleteCAT0Space.geodesicInterpolate (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [MetricCone.ConeCalculus.geodesic_interpolate_zero_left _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have hSlopePairingConcavity := CompletedFamilyFiltration.slope_pairing_has_pairing_properties (ξ := Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at hSlopePairingConcavity
    rw [hGeomOrGeodesic, CompletedFamilyFiltration.completed_filtration_pairing_zero, mul_zero, zero_add, Z.normalized_frobenius_divisor_pairing] at hSlopePairingConcavity
    have hLiftedNormSq : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [hLiftedNormSq] at hSlopePairingConcavity
    have hka : (0 : ℝ) < k * a₀ := mul_pos hScaleProductBound ha'
    calc (t : ℝ) * (radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))) ^ 2 / k - Or - e₁ * radialNorm (Z.reducedFrobeniusDivisor D.divisorFiltration)) / (k * a₀ ^ 2)
        = (t / a₀) * ((radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))) ^ 2 / k - Or - e₁ * radialNorm (Z.reducedFrobeniusDivisor D.divisorFiltration)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (CompletedFamilyFiltration.asymptoticJetPairing x (a₀ • Φ) (Z.reducedFrobeniusDivisor D.divisorFiltration) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ CompletedFamilyFiltration.asymptoticJetPairing x (t • Φ) (Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀) := hSlopePairingConcavity

/-- Bounds squared distance to the normalized reduced fiber using the order bound and the distance from the reduced source fiber. -/
theorem reduced_fiber_dist_sq_le_of_approx {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (primeFieldAlgClosure P)}
    (hgx : g.map ι = projectiveChartMatrix x) (hoff : D.IsOffDivisor (firstRowKernelVector (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.integratedReductionOrder D.divisorFiltration x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.reduceFiltration ((k : ℝ≥0)⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀).evaluationFiber x) Φ ^ 2 ≤ radialNorm Φ ^ 2 + radialNorm (Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀) ^ 2 -
      2 * ((radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))) ^ 2 / k - Or - e₁ * radialNorm (Z.reducedFrobeniusDivisor D.divisorFiltration)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.slope_ge_of_reduced_fiber_approx D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := CompletedFamilyFiltration.dist_sq_le_norms_sub_scaled_slope (Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))) ^ 2 / k - Or - e₁ * radialNorm (Z.reducedFrobeniusDivisor D.divisorFiltration)) / ((k : ℝ) * a₀ ^ 2) ≤
      CompletedFamilyFiltration.asymptoticJetPairing x (a₀ • Φ) (Z.normalizedFrobeniusDivisor D.divisorFiltration k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g))) ^ 2 / k - Or - e₁ * radialNorm (Z.reducedFrobeniusDivisor D.divisorFiltration)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end SubspaceReduction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

theorem matrix_direction_ne_zero_of_det_ne_zero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    firstRowKernelVector g ≠ 0 := by
  intro h0
  simp only [firstRowKernelVector, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- The squared distance between the two normalized reduced fibers is at most twice the local order divided by the index. -/
theorem reduced_fiber_dist_sq_le_twice_order {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x)
    (hoff : D.IsOffDivisor (firstRowKernelVector (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.reduceFiltration ((k : ℝ≥0)⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF g)))) ((k : ℝ≥0)⁻¹ • Z.reducedDivisorEval D.divisorFiltration (firstRowKernelVector (projectiveChartMatrix x))) ^ 2 ≤
      2 * Z.integratedReductionOrder D.divisorFiltration x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hJointDependenceSupport : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (projectiveChartMatrix x).det ≠ 0 := by rw [projective_chart_det_eq_one]; exact one_ne_zero
  have hp0 : firstRowKernelVector (toF (𝔽 := 𝔽) g) ≠ 0 := matrix_direction_ne_zero_of_det_ne_zero hJointDependenceSupport
  have hScalarSignOrAnnihilation : firstRowKernelVector (projectiveChartMatrix x) ≠ 0 := matrix_direction_ne_zero_of_det_ne_zero hd
  set H := D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.reducedDivisorEval D.divisorFiltration (firstRowKernelVector (projectiveChartMatrix x)) with hF
  have hIndexScalePositive : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hIndexPos : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hInverseIndexNeZero : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero hIndexPos
  have h1 := generic_pairing_div_le_slope_pairing D hk hJointDependenceSupport hoff (k : ℝ≥0) (by push_cast; linarith) hIndexPos D.divisorFiltration
  have node_prime_approx := D.convolution_fiber_has_integral_cutoff hp0
  have hAggregateEquality : (D.totalWindowRadius : ℝ) ≤ k * R₀ := by exact_mod_cast centered_proj_conv_eval_dist_le D hR
  have hCastUpper : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [ValuedFiltration.smul_filtration_step hInverseIndexNeZero]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← node_prime_approx.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← node_prime_approx.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.filtration_pairing_le_reduced_add_order D.divisorFiltration hg hgx hlo hhi (q := q) (by omega)
  have h3 := FiniteGradedFamilyFiltration.slope_pairing_le_fiber_pairing hd (Z.reduceDivisorFiltration D.divisorFiltration) (Z.reduceFiltration ((k : ℝ≥0)⁻¹ • H))
  have hFiberMismatchProbBound : (Z.reduceDivisorFiltration D.divisorFiltration).evaluationFiber (firstRowKernelVector (projectiveChartMatrix x)) = F := rfl
  rw [hFiberMismatchProbBound] at h3
  have hSelfPairingEqFiberNormSq : D.divisorFiltration.genericFiberPairing D.divisorFiltration = radialNorm H ^ 2 := FiniteGradedFamilyFiltration.generic_self_pairing_eq_fiber_norm_sq D.divisorFiltration hp0
  have hLineNormSq : radialNorm F ^ 2 = radialNorm H ^ 2 := by
    rw [ValuedFiltration.radial_norm_sq_eq_slope_second_moment, ValuedFiltration.radial_norm_sq_eq_slope_second_moment, hF, Z.reduced_eval_distribution_eq D.divisorFiltration hScalarSignOrAnnihilation hp0]
  have hny : radialNorm (Z.reduceFiltration ((k : ℝ≥0)⁻¹ • H)) = radialNorm ((k : ℝ≥0)⁻¹ • H) := (Z.reduceFiltration_mean_eq _).2
  rw [MetricCone.dist_sq_eq_norm_sq_sub_pairing, hny, radial_norm_smul, radial_norm_smul, cone_pairing_smul_right]
  rw [hSelfPairingEqFiberNormSq] at h1
  set y := Z.reduceFiltration ((k : ℝ≥0)⁻¹ • H)
  have hAuxiliaryScaleInequality : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [hAuxiliaryScaleInequality]
  have hIndexCastNNRealReal : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [hIndexCastNNRealReal] at h1
  have hip : radialNorm H ^ 2 / k - Z.integratedReductionOrder D.divisorFiltration x q ≤ conePairing y F := by linarith
  have hSecondaryComparison : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ hIndexScalePositive.ne'
  have key : ((k : ℝ)⁻¹ * radialNorm H) ^ 2 + ((k : ℝ)⁻¹ * radialNorm F) ^ 2 - 2 * ((k : ℝ)⁻¹ * conePairing y F) =
      (k : ℝ)⁻¹ * (2 * (radialNorm H ^ 2 / k - conePairing y F)) := by
    rw [mul_pow, mul_pow, hLineNormSq]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 hIndexScalePositive
  calc (k : ℝ)⁻¹ * (2 * (radialNorm H ^ 2 / k - conePairing y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.integratedReductionOrder D.divisorFiltration x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.integratedReductionOrder D.divisorFiltration x q / k := by field_simp

end SubspaceReduction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field.ModularLiftReduction
open Shukta ShuktaAnalysis.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- Reduction of a modular basis lift is the sum of the reduced coefficients times the reduced basis vectors. -/
theorem map_modular_lift_eq_sum {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* primeFieldAlgClosure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : modularBasisCoordinates D N) :
    ι (liftModularBasisVector b x) = ∑ c, ZMod.castHom hPN (primeFieldAlgClosure P) (x c) * ι (b c) := by
  simp only [liftModularBasisVector, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem map_modular_lift_add_of_dvd {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* primeFieldAlgClosure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : modularBasisCoordinates D N) :
    ι (liftModularBasisVector b (x + y)) = ι (liftModularBasisVector b x) + ι (liftModularBasisVector b y) := by
  rw [map_modular_lift_eq_sum b ι hPN, map_modular_lift_eq_sum b ι hPN, map_modular_lift_eq_sum b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem map_modular_lift_translate_of_dvd {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* primeFieldAlgClosure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : modularBasisCoordinates D N) (t : O) :
    ι (liftModularBasisVector b (translateModularCoords b x t)) = ι (liftModularBasisVector b x) + ι t := by
  rw [translateModularCoords, map_modular_lift_add_of_dvd b ι hPN]
  congr 1
  rw [map_modular_lift_eq_sum b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [reduceBasisCoords, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

/-- The quotient map on modular basis lifts is surjective when the residue characteristic divides the modulus. -/
theorem modular_lift_quotient_surjective {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* primeFieldAlgClosure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : modularBasisCoordinates D N => Ideal.Quotient.mk (RingHom.ker ι) (liftModularBasisVector b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨translateModularCoords b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (liftModularBasisVector b (translateModularCoords b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_modular_lift_translate_of_dvd b ι hPN, sub_eq_zero]
  simp [liftModularBasisVector]

/-- Modular coordinates decompose as a residue quotient times a finite fiber, with first projection given by reduction. -/
theorem exists_modular_residue_product_equiv {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* primeFieldAlgClosure P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : modularBasisCoordinates D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (liftModularBasisVector b x) := by
  classical
  let f : modularBasisCoordinates D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (liftModularBasisVector b x)
      map_zero' := by simp [liftModularBasisVector]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (liftModularBasisVector b (x + y)) = Ideal.Quotient.mk _ (liftModularBasisVector b x) + Ideal.Quotient.mk _ (liftModularBasisVector b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          map_modular_lift_add_of_dvd b ι hPN, sub_self] }
  have hf : Function.Surjective f := modular_lift_quotient_surjective b ι hPN
  have hs : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine ⟨f.ker, Fintype.ofFinite _,
    { toFun := fun x => (f x, ⟨x - Function.surjInv hf (f x), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => Function.surjInv hf p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨a, r⟩ := p
        have h1 : f (Function.surjInv hf a + r) = a := by
          rw [map_add, hs, (AddMonoidHom.mem_ker).1 r.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        simp [h1] }, fun x => rfl⟩

end ShuktaAnalysis.Field.ModularLiftReduction
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, DigitSampleSpace → Γ k) (s : κ → ℝ≥0)

theorem zero_offset_filtration_subtype : IsBoxCone {y : h.W.M.F | y.slopeMoment = 0} where
  zero := ValuedFiltration.slope_moment_zero
  smul c x hx := by
    show (c • x).slopeMoment = 0
    rw [ValuedFiltration.slope_moment_smul, show x.slopeMoment = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).slopeMoment = 0
    rw [ValuedFiltration.slope_moment_box_add, show x.slopeMoment = 0 from hx, show y.slopeMoment = 0 from hy, add_zero]

theorem filtration_mean_zero_of_smul {y : h.W.M.F} (hy : y.slopeMoment = 0) : y.centerBySlopeMoment = y := by
  unfold ValuedFiltration.centerBySlopeMoment
  rw [hy, neg_zero, ValuedFiltration.translate_levels_zero]

theorem splice_config_offset_eq_zero (hL : ∀ k, Loc (Z k)) : (spliceConfig h.W Z s).slopeMoment = 0 :=
  (zero_offset_filtration_subtype h).finsetBoxFold fun k _ => (zero_offset_filtration_subtype h).smul _ _ (h.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local (hL k))).1

/-- The joint filtration of coordinatewise factors of independent samples is the convolution of the individual partition filtrations. -/
theorem partition_refinement_eq_box_sum (integerNodeProjectiveConv : IsIndependentDigitFamily Z) {Θ : κ → Type} {A : ∀ k, DigitSampleSpace → Θ k} (hDifferenceCoordinateUniform : ∀ k, Loc (A k))
    (hCoordinateFactorsThrough : ∀ k, IsDeterminedBy (A k) (Z k)) :
    kernelPartitionFiltration h.W (fun o k => A k o) = finsetBoxFold Finset.univ fun k => kernelPartitionFiltration h.W (A k) := by
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  apply MulAction.injective g
  beta_reduce
  rw [smul_finset_box_fold, smul_partitionFiltration g (loc_pi_of_forall_loc hDifferenceCoordinateUniform)]
  have h1 : (fun k => g • kernelPartitionFiltration h.W (A k)) = fun k => kernelPartitionFiltration h.W (renameDigits g (A k)) :=
    funext fun k => smul_partitionFiltration g (hDifferenceCoordinateUniform k)
  rw [h1]
  exact partitionFiltration2_pi_eq_finset_box h.W (Z := fun k => renameDigits g (A k))
    (fun k => fun _ _ hxy => hCoordinateFactorsThrough k _ _ (hRenamedCoordinateSupport k hxy)) hd

/-- The splice pairing with the joint filtration of uniform factors bounds their weighted logarithmic cardinalities from below. -/
theorem entropy_sum_le_splice_pairing (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, DigitSampleSpace → Θ k} (hA : ∀ k, IsLocallyUniform (A k)) (hCoordinateFactorsThrough : ∀ k, IsDeterminedBy (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ conePairing (kernelPartitionFiltration h.W (fun o k => A k o)) (spliceConfig h.W Z s) := by
  have hDifferenceCoordinateUniform : ∀ k, Loc (A k) := fun k => (hL k).local_of_determined_by (hCoordinateFactorsThrough k)
  rw [partition_refinement_eq_box_sum h Z integerNodeProjectiveConv hDifferenceCoordinateUniform hCoordinateFactorsThrough, show spliceConfig h.W Z s = finsetBoxFold Finset.univ (fun k => s k • kernelPartitionFiltration h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.extended_filtered_system_is_dense
  have key := (finset_box_independent_cones (W := h.W) integerNodeProjectiveConv (Shukta.DigitFiltrations.DigitProbability.indep_const_of_local (loc_pi_of_forall_loc hL))
    (𝒦 := fun k => {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (Z k) y}) (fun k => isBoxSubcone_replicationBound_fixed (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => kernelPartitionFiltration h.W (A k)) (x' := fun k => s k • kernelPartitionFiltration h.W (Z k))
    (fun k => ⟨partitionFiltration_replication_bound (hDifferenceCoordinateUniform k), (partitionFiltration_fixed_by_stabilizer (hDifferenceCoordinateUniform k)).mono (hCoordinateFactorsThrough k)⟩)
    (fun k => smul_partFiltration2_mem_fixed_cone (h := h) (hL k) (fun _ _ e => e) (s k))
    ((fixed_over_variable_is_closed_cone _).1.zero) ((fixed_over_variable_is_closed_cone _).1.zero)).2.2.1
  simp only [box_zero_right, cone_pairing_zero_left, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [cone_pairing_smul_right, cone_pairing_comm, pairing_partition_of_factors_through (hL k) (hCoordinateFactorsThrough k), (hA k).H]

/-- The weighted logarithmic cardinalities of uniform factors bound their pairing with the splice at a place from below. -/
theorem entropy_sum_le_place_pairing (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, DigitSampleSpace → Θ k} (hA : ∀ k, IsLocallyUniform (A k)) (hCoordinateFactorsThrough : ∀ k, IsDeterminedBy (A k) (Z k)) (p : LiftedFiltration L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.toPlaceEmbedding p).b (kernelPartitionFiltration h.W (fun o k => A k o)) ((h.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig h.W Z s)) := by
  have hDifferenceCoordinateUniform : ∀ k, Loc (A k) := fun k => (hL k).local_of_determined_by (hCoordinateFactorsThrough k)
  have h1 := PlaceEmbeddingEquivariance.centered_pairing_le_place_pairing h p (kernelPartitionFiltration h.W (fun o k => A k o)) (spliceConfig h.W Z s)
  have hm : (kernelPartitionFiltration h.W (fun o k => A k o)).slopeMoment = 0 := (h.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local (loc_pi_of_forall_loc hDifferenceCoordinateUniform))).1
  rw [filtration_mean_zero_of_smul h hm, filtration_mean_zero_of_smul h (splice_config_offset_eq_zero h Z s hL)] at h1
  exact (entropy_sum_le_splice_pairing h Z s integerNodeProjectiveConv hL hA hCoordinateFactorsThrough).trans h1

theorem replicationBound_spliceConfig (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ k, Loc (Z k)) : IsNonpositiveOnFixedPoints (spliceConfig h.W Z s) :=
  ((isBoxSubcone_replicationBound_fixed (h := h) (fun o k => Z k o)).finsetBoxFold fun k _ =>
    smul_partFiltration2_mem_fixed_cone (h := h) (loc_pi_of_forall_loc hL) (fun _ _ e => congrFun e k) (s k)).1

theorem splice_config_fixed_by_stabilizer (hL : ∀ k, Loc (Z k)) : IsFixedOverVariable (fun o k => Z k o) (spliceConfig h.W Z s) :=
  (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun k _ => (fixed_over_variable_is_closed_cone _).1.smul _ _ ((partitionFiltration_fixed_by_stabilizer (hL k)).mono fun _ _ e => congrFun e k)

theorem exists_supportedFiltration_eq_foldr_box {ι : Type} [DecidableEq ι] (I : ι → Finset RichIndex)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → IndexedPartitionFiltration RichIndex)
    (hy : ∀ a, (y a).IsSupportedFiltration (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.isSupported_zeroFiltration, h.W.realization_zero_test_function⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : IndexedPartitionFiltration RichIndex, xa.IsSupportedFiltration (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.isSupported_zeroFiltration, by rw [h0, MetricCone.zero_smul_cone_point]; exact h.W.realization_zero_test_function⟩
      · exact ⟨(y a).scaleFiltration (t a), (hy a).scaleFiltration (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem isFiniteSupportImage_spliceConfig (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ k, Loc (Z k)) : IsFiniteSupportFiltrationImage h (spliceConfig h.W Z s) := by
  classical
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have hy : ∀ k, (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g (Z k)))).IsSupportedFiltration (I k) :=
    fun k => IndexedPartitionFiltration.isSupported_stepFiltration (depends_on_iff_kernel_support.mp (hRenamedCoordinateSupport k))
  obtain ⟨x, hx, hF⟩ := exists_supportedFiltration_eq_foldr_box h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • spliceConfig h.W Z s = finsetBoxFold Finset.univ fun k => s k • h.W.F (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g (Z k)))) := by
    unfold spliceConfig
    rw [smul_finset_box_fold]
    congr 1
    funext k
    rw [smul_comm g (s k), smul_partitionFiltration g (hL k)]
    rfl
  have hP : x.HasFiniteFiltrationSupport := ⟨_, hx⟩
  have hx' : h.W.F x = g • spliceConfig h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : IsFiniteRenaming (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.act_on_realized_test_function (g⁻¹) hP, ← h.W.smul_eq_act_on_filtration, hx', inv_smul_smul]

theorem pairing_bound_on_measurable_piece (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ k, Loc (Z k)) :
    radialNorm (spliceConfig h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← cone_pairing_self, fourier_convolution_restriction h.W ⟨2, two_ne_zero, by norm_num⟩ integerNodeProjectiveConv hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta MetricCone

variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- Bounds the squared displacement of a combined convolution by the pairing defect and the displacements of its components. -/
theorem dist_sq_box_isometry_le_pairing_error (g : ValuedFiltration L → ValuedFiltration L) (hg : Isometry g) (hConvolutionClosed : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F stageRealization : ValuedFiltration L} {o hOppositeFlagPair : ℝ} (hPreservedCondition : ValuedFiltration.IsOppositeFiltration F stageRealization) (hy : ValuedFiltration.IsSplitAlongFiltration F stageRealization y)
    (hu : ValuedFiltration.IsSplitAlongFiltration F stageRealization u) (hJointlyIndepLAndW : g F = F) (hPointFixedByStabilizer : conePairing y F = 0) (huF : conePairing u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (hOtherBlockPairingsZero : conePairing y u ≤ conePairing u (g y) + hOppositeFlagPair) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * hOppositeFlagPair + 2 * o * (radialNorm ((y ⊞₂ u) ⊞₂ F) + radialNorm u) := by
  obtain ⟨p, hp⟩ : ∃ p : ValuedFiltration L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have hNormPreservation : ∀ x, radialNorm (g x) = radialNorm x := fun x => by
    unfold radialNorm
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, cone_box_comm y u, hPreservedCondition.box_assoc_of_split_along hu hy, cone_box_comm u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, hPreservedCondition.box_assoc_of_split_along hy hu]
  have hIsometryCombinedBoxFormula : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, hConvolutionClosed]
  have hAuxTopCombinedPairingZero : conePairing F (y ⊞₂ u) = 0 := by
    rw [hPreservedCondition.pairing_box_eq_add_of_flat_locus hy hu, cone_pairing_comm F y, cone_pairing_comm F u, hPointFixedByStabilizer, huF]; ring
  have hp2 : radialNorm p ^ 2 = radialNorm y ^ 2 + radialNorm u ^ 2 + radialNorm F ^ 2 + 2 * conePairing y u := by
    rw [hp, radial_norm_sq_box (y ⊞₂ u) F, cone_pairing_comm (y ⊞₂ u) F, hAuxTopCombinedPairingZero, radial_norm_sq_box y u]; ring
  have hA : conePairing (y ⊞₂ F) p = radialNorm y ^ 2 + radialNorm F ^ 2 + conePairing y u := by
    rw [e1, ConeCalculus.pairing_left_box, radial_norm_sq_box, cone_pairing_comm (y ⊞₂ F) u, hPreservedCondition.pairing_sum_le_pairing_box hy hu, hPointFixedByStabilizer, huF,
      cone_pairing_comm u y]; ring
  have hB : conePairing (g p) (g (y ⊞₂ F)) = conePairing (y ⊞₂ F) p := by rw [cone_pairing_comm, cone_pairing_map_isometry_zero hg h0]
  have hC : conePairing (g p) (g (y ⊞₂ F)) - conePairing (g p) (y ⊞₂ F) ≤ radialNorm p * o := by
    have h := cone_pairing_sub_le_norm_mul_dist (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [hNormPreservation] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (radial_norm_nonneg _))
  have hD : conePairing (g p) (y ⊞₂ F) + conePairing (g p) u ≤ conePairing (g p) p := by
    have h := pairing_sum_le_pairing_box (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : conePairing u (g y) + conePairing u (g (u ⊞₂ F)) ≤ conePairing u (g p) := by
    rw [hIsometryCombinedBoxFormula]; exact pairing_sum_le_pairing_box _ _ _
  have hF : conePairing u (u ⊞₂ F) - conePairing u (g (u ⊞₂ F)) ≤ radialNorm u * o := by
    have h := cone_pairing_sub_le_norm_mul_dist u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (radial_norm_nonneg _))
  have hG : conePairing u (u ⊞₂ F) = radialNorm u ^ 2 := by rw [ConeCalculus.pairing_left_box, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * radialNorm p ^ 2 - 2 * conePairing (g p) p := by
    rw [dist_sq_eq_norm_sq_sub_pairing, hNormPreservation, cone_pairing_comm]; ring
  have hcu : conePairing (g p) u = conePairing u (g p) := cone_pairing_comm _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, hOtherBlockPairingsZero]

/-- Bounds a cone pairing using a complement decomposition, lower pairing bounds, and the distances introduced by a convolution-preserving isometry. -/
theorem pairing_le_of_box_complement (g : ValuedFiltration L → ValuedFiltration L) (hg : Isometry g) (hConvolutionClosed : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F stageRealization a spliceComplementPartner C terminalFiltration terminalDualFiltration sourceTopFiltration sourceDualFiltration : ValuedFiltration L} {spliceDistanceError κ H υ : ℝ} (hPreservedCondition : ValuedFiltration.IsOppositeFiltration F stageRealization)
    (hy : ValuedFiltration.IsSplitAlongFiltration F stageRealization y) (hu : ValuedFiltration.IsSplitAlongFiltration F stageRealization u) (hJointlyIndepLAndW : g F = F)
    (hImageOrSizeBound : ValuedFiltration.IsOppositeFiltration sourceTopFiltration sourceDualFiltration) (hCombinedSourceCompatibility : ValuedFiltration.IsSplitAlongFiltration sourceTopFiltration sourceDualFiltration ((y ⊞₂ u) ⊞₂ F)) (hPartnerSourceCompatibility : ValuedFiltration.IsSplitAlongFiltration sourceTopFiltration sourceDualFiltration spliceComplementPartner)
    (hPolynomialOrImageBound : dist (g a ⊞₂ sourceTopFiltration) (spliceComplementPartner ⊞₂ sourceTopFiltration) ≤ spliceDistanceError) (hC : spliceComplementPartner ⊞₂ C = terminalFiltration ⊞₂ F) (hAuxiliaryBoxCompatibility : ValuedFiltration.IsSplitAlongFiltration F stageRealization terminalFiltration)
    (hTerminalPairCondition : ValuedFiltration.IsOppositeFiltration terminalFiltration terminalDualFiltration) (h1 : 0 ≤ conePairing F a) (h2 : 0 ≤ conePairing y C) (h3 : 0 ≤ conePairing u C) (h4 : 0 ≤ conePairing u terminalDualFiltration)
    (h5 : 0 ≤ conePairing F terminalDualFiltration) (hPointFixedByStabilizer : conePairing y F ≤ 0) (huF : conePairing u F ≤ 0) (hκ : radialNorm F ^ 2 - κ ≤ conePairing F C) (hH : -H ≤ conePairing y terminalDualFiltration) (hPlacedPairingLowerBound : υ ≤ conePairing u a) :
    conePairing y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * radialNorm a +
      spliceDistanceError * radialNorm ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : ValuedFiltration L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at hCombinedSourceCompatibility ⊢
  have hNormPreservation : ∀ x, radialNorm (g x) = radialNorm x := fun x => by
    unfold radialNorm
    rw [← hg.dist_eq x 0, h0]
  have hpk : ValuedFiltration.IsSplitAlongFiltration F stageRealization p := by rw [hp]; exact hPreservedCondition.is_split_along_box (hPreservedCondition.is_split_along_box hy hu) hPreservedCondition.is_split_along_opposite_left
  have s1 : conePairing a y + conePairing a u ≤ conePairing a p := by
    have h := pairing_sum_le_pairing_box a y u
    have h' := pairing_sum_le_pairing_box a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ conePairing a F := by rw [cone_pairing_comm]; exact h1
    linarith
  have s2 : conePairing a p = conePairing (g a) (g p) := (cone_pairing_map_isometry_zero hg h0 a p).symm
  have hInstantiatedEstimate : conePairing (g a) (g p) - conePairing (g a) p ≤ dist p (g p) * radialNorm a := by
    have h := cone_pairing_sub_le_norm_mul_dist (g a) (g p) p
    rw [hNormPreservation, dist_comm] at h
    linarith [mul_comm (radialNorm a) (dist p (g p))]
  have hPairingComparisonFormula : conePairing p (g a) ≤ conePairing p spliceComplementPartner + spliceDistanceError * radialNorm p := by
    have h := pairing_sum_le_pairing_box p (g a) sourceTopFiltration
    have h' := cone_pairing_sub_le_norm_mul_dist p (g a ⊞₂ sourceTopFiltration) (spliceComplementPartner ⊞₂ sourceTopFiltration)
    have h'' := hImageOrSizeBound.pairing_sum_le_pairing_box hPartnerSourceCompatibility hCombinedSourceCompatibility
    have hLocalOperationComplexity := mul_le_mul_of_nonneg_left hPolynomialOrImageBound (radial_norm_nonneg p)
    linarith [mul_comm (radialNorm p) spliceDistanceError]
  have hPairingDecomposition : conePairing p spliceComplementPartner + conePairing p C ≤ conePairing p terminalFiltration + conePairing p F := by
    have h := pairing_sum_le_pairing_box p spliceComplementPartner C
    rw [hC, hPreservedCondition.pairing_sum_le_pairing_box hAuxiliaryBoxCompatibility hpk] at h
    exact h
  have hPairingOrBasisIdentity := hTerminalPairCondition.pairing_opposite_add_nonpos p
  have hModelPairingBound : conePairing p F ≤ radialNorm F ^ 2 := by
    have h : conePairing F p = radialNorm F ^ 2 + conePairing F (y ⊞₂ u) := by
      rw [hp, cone_box_comm (y ⊞₂ u) F, ConeCalculus.pairing_left_box]
    rw [hPreservedCondition.pairing_box_eq_add_of_flat_locus hy hu, cone_pairing_comm F y, cone_pairing_comm F u] at h
    rw [cone_pairing_comm]; linarith
  have hScaledInequality : radialNorm F ^ 2 - κ ≤ conePairing p C := by
    have h := pairing_sum_le_pairing_box C (y ⊞₂ u) F
    have h' := pairing_sum_le_pairing_box C y u
    rw [← hp] at h
    linarith [cone_pairing_comm C y, cone_pairing_comm C u, cone_pairing_comm C F, cone_pairing_comm C p]
  have hCombinedPairingGeNegError : -H ≤ conePairing p terminalDualFiltration := by
    have h := pairing_sum_le_pairing_box terminalDualFiltration (y ⊞₂ u) F
    have h' := pairing_sum_le_pairing_box terminalDualFiltration y u
    rw [← hp] at h
    linarith [cone_pairing_comm terminalDualFiltration y, cone_pairing_comm terminalDualFiltration u, cone_pairing_comm terminalDualFiltration F, cone_pairing_comm terminalDualFiltration p]
  have c1 : conePairing a y = conePairing y a := cone_pairing_comm _ _
  have c2 : conePairing a u = conePairing u a := cone_pairing_comm _ _
  have hTransportedIdentity : conePairing (g a) p = conePairing p (g a) := cone_pairing_comm _ _
  linarith

end ShuktaAnalysis.Field.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations Polynomial

variable {𝔽 : Type} [Field 𝔽]

/-- An order-preserving lift into a closed subspace system that preserves rank and satisfies the integer matrix compatibility laws. -/
structure IntegralSubspaceLift (M : RankedSubspaceSystem.{0} 𝔽) (T : ClosedSubspaceSystem) where
  localSubspaceOrderHom : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.IsSaturatedSubspace (localSubspaceOrderHom S) ∧ T.endomorphismRank (localSubspaceOrderHom S) = RankedSubspaceSystem.subspaceRank S
  bot : ∀ {ι : Type} [Fintype ι], localSubspaceOrderHom (⊥ : M.Sub ι) = ⊥
  degree_direct_sum_of_generated : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    localSubspaceOrderHom (S.degree_direct_sum_of_generated S' : M.Sub (ι ⊕ κ)) = (localSubspaceOrderHom S).degree_direct_sum_of_generated (localSubspaceOrderHom S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    localSubspaceOrderHom (S ⊓ S'.pullbackTensorValuation (castIntMatrix 𝔽 t)) = localSubspaceOrderHom S ⊓ (localSubspaceOrderHom S').pullbackTensorValuation t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (localSubspaceOrderHom S).map t ≤ localSubspaceOrderHom (S.map (castIntMatrix 𝔽 t))

/-- Stores a sequence of polynomial coefficient subspaces, its evaluation fibers, and the uniform rank and kernel identities. -/
structure PolynomialFiberRankData (M : RankedSubspaceSystem.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  level_rank_le_mul_asymptotic_rank : ∀ N : ℕ, RankedSubspaceSystem.subspaceRank (S N) ≤ N * rk
  rank_lower_bound_by_defect : ∀ N : ℕ, N * rk - dg ≤ RankedSubspaceSystem.subspaceRank (S N)
  succ_rank_sub_rank_le : ∀ N : ℕ, RankedSubspaceSystem.subspaceRank (S (N + 1)) - RankedSubspaceSystem.subspaceRank (S N) ≤ rk
  eval_kernel_eq_linear_factor_image : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).pullbackTensorValuation (castIntMatrix 𝔽 (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (castIntMatrix 𝔽 (linearPolynomialMulMatrix (1 : ℤ) (-u) N))
  eventually_forall_nat_le : ∀ (N : ℕ) (u : ℤ), (S N).map (castIntMatrix 𝔽 (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  rank_evaluation_fiber_eq_asymptotic : ∀ u : ℤ, RankedSubspaceSystem.subspaceRank (fib u) = rk

variable {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem}

def restrictToDigitInterval (b : IntegralSubspaceLift M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.approx_tensor_pow (-E) (b.localSubspaceOrderHom S)

/-- The real relative rank between the digit interval restriction and its restriction at the base lattice. -/
def digitIntervalRelativeRank (b : IntegralSubspaceLift M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (restrictToDigitInterval b n E S) (restrictToDigitInterval b T.o E S)).toReal

def lam (b : IntegralSubspaceLift M T) (n : T.Sub Unit) (E : ℝ) (G : PolynomialFiberRankData M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((restrictToDigitInterval b n E (G.S N)).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N)) (T.approx_tensor_pow t n)).toReal

def matrixDefectLogSum (b : IntegralSubspaceLift M T) (n : T.Sub Unit) (E : ℝ) (G : PolynomialFiberRankData M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def finiteNodeMultiplicityProduct (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

/-- Sends a coefficient vector to the coefficients of its remainder on division by a monic polynomial. -/
def monicRemainderMatrix (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

/-- Sends a coefficient vector to the coefficients of its quotient on division by a monic polynomial. -/
def monicQuotientMatrix (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

/-- Includes a shorter coefficient vector into a longer one by padding it with zeros. -/
def coefficientInclusionMatrix (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

/-- Evaluates a polynomial coefficient vector at the equally spaced nodes of an arithmetic progression. -/
def arithmeticProgressionEvalMatrix (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

/-- Gives the common interpolation denominator for equally spaced nodes as the spacing power times a factorial. -/
def vandermondeDenominator (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inf_shift_o_pow_mem_L (hn : n ∈ T.L Unit) (S : M.Sub ι) : restrictToDigitInterval b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (ClosedSubspaceSystem.coordinate_power_mem_system (T.lattice_le_closed Unit hn)) (T.shift_mem_closed _ _ (b.pure S).1.1)

theorem closed_lattice_shifts_commute {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.approx_tensor_pow t (T.approx_tensor_pow s X) = T.approx_tensor_pow s (T.approx_tensor_pow t X) := by
  rw [← ClosedSubspaceSystem.shift_add_closed _ _ hX, ← ClosedSubspaceSystem.shift_add_closed _ _ hX, add_comm]

theorem lattice_pow_le_shifted_base_pow {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) : n.pow ι ≤ T.approx_tensor_pow (-E) (T.o.pow ι) := by
  have hBaseMemC : T.o ∈ T.C Unit := T.lattice_le_closed Unit Shukta.ShiftedRankCalculus.origin_mem_unit_lattice
  rw [ClosedSubspaceSystem.shift_pow_closed _ hBaseMemC]
  exact SubspaceSystem.Sub.subspace_coordinate_power_mono hLatticeLeShiftedBase

theorem integral_lift_le_restrict_digit_interval {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.localSubspaceOrderHom S ≤ restrictToDigitInterval b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (SubspaceSystem.Sub.subspace_coordinate_power_mono hon)) ?_
  have h := ClosedSubspaceSystem.shift_anti_closed (show -E ≤ 0 by linarith) hB.1
  rwa [ClosedSubspaceSystem.shift_zero_closed hB.1] at h

theorem restriction_rel_integral_lift_ne_top {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (restrictToDigitInterval b n E S) (b.localSubspaceOrderHom S) ≠ ⊤ := by
  have h := RelativeRankSubspaceSystem.rel_le_rel_of_left_le _ (inf_le_right : restrictToDigitInterval b n E S ≤ T.approx_tensor_pow (-E) (b.localSubspaceOrderHom S)) (b.localSubspaceOrderHom S)
  rw [Shukta.ShiftedRankCalculus.rel_shift_saturated_self (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- Intersecting the digit interval restriction with the shifted lattice power gives the shift of the restriction. -/
theorem restrict_digit_interval_inf_shift (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    restrictToDigitInterval b n E S ⊓ T.approx_tensor_pow t (n.pow ι) = T.approx_tensor_pow t (restrictToDigitInterval b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.localSubspaceOrderHom S ∈ T.C ι := hB.1
  have hLatticePowerClosed : n.pow ι ∈ T.C ι := ClosedSubspaceSystem.coordinate_power_mem_system (T.lattice_le_closed Unit hn)
  have hBaseMemC : T.o.pow ι ∈ T.C ι := ClosedSubspaceSystem.base_pow_mem_closed
  have hFactorBoundCond : T.approx_tensor_pow (-E) (b.localSubspaceOrderHom S) ∈ T.C ι := T.shift_mem_closed _ _ hBC
  have hnt : T.approx_tensor_pow t (n.pow ι) ≤ T.approx_tensor_pow (-E) (T.approx_tensor_pow t (T.o.pow ι)) := by
    rw [← closed_lattice_shifts_commute hBaseMemC]
    exact (ClosedSubspaceSystem.shift_le_shift_iff_closed t hLatticePowerClosed (T.shift_mem_closed _ _ hBaseMemC)).2 (lattice_pow_le_shifted_base_pow hLatticeLeShiftedBase)
  have hPointwiseRewrite : T.approx_tensor_pow (-E) (T.approx_tensor_pow t (b.localSubspaceOrderHom S)) = T.approx_tensor_pow (-E) (b.localSubspaceOrderHom S) ⊓ T.approx_tensor_pow (-E) (T.approx_tensor_pow t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, ClosedSubspaceSystem.shift_inf_closed _ hBC (T.shift_mem_closed _ _ hBaseMemC)]
  have hmono : T.approx_tensor_pow (-E) (T.approx_tensor_pow t (b.localSubspaceOrderHom S)) ≤ T.approx_tensor_pow (-E) (b.localSubspaceOrderHom S) :=
    (ClosedSubspaceSystem.shift_le_shift_iff_closed (-E) (T.shift_mem_closed _ _ hBC) hBC).2 (T.shift_le_self_of_nonneg t ht _ hBC)
  rw [restrictToDigitInterval, ClosedSubspaceSystem.shift_inf_closed t hLatticePowerClosed hFactorBoundCond, closed_lattice_shifts_commute hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [hPointwiseRewrite]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.shift_le_self_of_nonneg t ht _ hLatticePowerClosed)) (inf_le_right.trans hmono)) inf_le_left

/-- The relative rank from the digit interval restriction to the shifted lattice power equals the shift times the subspace rank. -/
theorem restriction_rel_shift_pow_eq_rank (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (restrictToDigitInterval b n E S) (T.approx_tensor_pow t (n.pow ι)) = ENNReal.ofReal (t * RankedSubspaceSystem.subspaceRank S) := by
  have hB := (b.pure S).1
  have hBC : b.localSubspaceOrderHom S ∈ T.C ι := hB.1
  have hX : restrictToDigitInterval b n E S ∈ T.C ι := inf_shift_o_pow_mem_L b hn S
  have hBX : b.localSubspaceOrderHom S ≤ restrictToDigitInterval b n E S := integral_lift_le_restrict_digit_interval b hE hon S
  have hfin := restriction_rel_integral_lift_ne_top b (n := n) (E := E) S
  have hNextXBudgetLe : T.approx_tensor_pow t (restrictToDigitInterval b n E S) ≤ restrictToDigitInterval b n E S := T.shift_le_self_of_nonneg t ht _ hX
  have hBt : T.approx_tensor_pow t (b.localSubspaceOrderHom S) ≤ b.localSubspaceOrderHom S := T.shift_le_self_of_nonneg t ht _ hBC
  have hShiftedLiftLeShiftedRestriction : T.approx_tensor_pow t (b.localSubspaceOrderHom S) ≤ T.approx_tensor_pow t (restrictToDigitInterval b n E S) := (ClosedSubspaceSystem.shift_le_shift_iff_closed t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add hShiftedLiftLeShiftedRestriction hNextXBudgetLe
  rw [ClosedSubspaceSystem.rel_shift_closed_eq t hX hBC, e1] at e2
  have hFirstDerivedBound : T.rel (restrictToDigitInterval b n E S) (T.approx_tensor_pow t (n.pow ι)) = T.rel (restrictToDigitInterval b n E S) (T.approx_tensor_pow t (restrictToDigitInterval b n E S)) := by
    apply RelativeRankSubspaceSystem.rel_eq_of_inf_eq
    rw [restrict_digit_interval_inf_shift b hE hn hon hLatticeLeShiftedBase S ht, inf_eq_right.2 hNextXBudgetLe]
  rw [hFirstDerivedBound, ← (b.pure S).2, ← Shukta.ShiftedRankCalculus.rel_saturated_self_shift hB t]
  rw [add_comm (T.rel (restrictToDigitInterval b n E S) (T.approx_tensor_pow t (restrictToDigitInterval b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

/-- The local degree is the real relative rank of the digit interval restriction over the integral lift, and that relative rank is finite. -/
theorem local_degree_eq_restriction_rel (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o)
    (S : M.Sub ι) :
    T.rel (restrictToDigitInterval b n E S) (b.localSubspaceOrderHom S) ≠ ⊤ ∧ T.latticeDegree (b.localSubspaceOrderHom S) n = (T.rel (restrictToDigitInterval b n E S) (b.localSubspaceOrderHom S)).toReal := by
  refine ⟨restriction_rel_integral_lift_ne_top b S, ?_⟩
  rw [ClosedSubspaceSystem.lattice_degree_eq_of_upper_shift_bound (b.pure S).1 hn hLatticeLeShiftedBase]
  exact Shukta.ShiftedRankCalculus.signed_rel_rank_eq_of_ge (integral_lift_le_restrict_digit_interval b hE hon S)

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cast_int_matrix_mul_eq (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : castIntMatrix R (s * t) = castIntMatrix R s * castIntMatrix R t := by
  ext i j
  simp [castIntMatrix, Matrix.mul_apply]

theorem cast_int_matrix_identity (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    castIntMatrix R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [castIntMatrix, Matrix.one_apply, hij]

theorem matrix_map_lattice_power_le {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.mp hy
  rw [SubspaceSystem.Sub.mem_subspace_coordinate_power] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [generated_subspace_action_apply, Finset.sum_apply]

/-- The image of a digit interval restriction under an integer matrix lies in the restriction of the image. -/
theorem map_restrict_digit_interval_le (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (restrictToDigitInterval b n E S).map t ≤ restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (castIntMatrix 𝔽 t))).1.1
  refine (le_inf (SubspaceSystem.Sub.subspace_map_mono t inf_le_left) (SubspaceSystem.Sub.subspace_map_mono t inf_le_right)).trans
    (inf_le_inf (matrix_map_lattice_power_le t n) ?_)
  rw [← ClosedSubspaceSystem.shift_map_closed (-E) t hB, ClosedSubspaceSystem.shift_le_shift_iff_closed (-E) (T.map_mem_closed t _ hB) hB']
  exact b.map t S

/-- Digit interval restriction commutes with the image under an integer matrix that has an integer left inverse. -/
theorem map_restrict_digit_interval_of_left_inv [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (restrictToDigitInterval b n E S).map t = restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t)) := by
  classical
  have hst : castIntMatrix 𝔽 s * castIntMatrix 𝔽 t = 1 := by rw [← cast_int_matrix_mul_eq, h, cast_int_matrix_identity]
  have hChangeOfBasisEq : (S.map (castIntMatrix 𝔽 t)).map (castIntMatrix 𝔽 s) = S := by
    rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, hst, SubspaceSystem.Sub.subspace_map_one]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hImageInProjectionKernel : S.map (castIntMatrix 𝔽 t) ≤ (⊥ : M.Sub κ).pullbackTensorValuation (castIntMatrix 𝔽 (1 - t * s)) := by
    rw [← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_map_map_eq_mul, ← cast_int_matrix_mul_eq, hz]
    simp [castIntMatrix]
  have hLocChainPure : b.localSubspaceOrderHom (S.map (castIntMatrix 𝔽 t)) ≤ (⊥ : T.Sub κ).pullbackTensorValuation (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (castIntMatrix 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr hImageInProjectionKernel, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (castIntMatrix 𝔽 t))).1.1
  have hAuxiliaryComparison : T.approx_tensor_pow (-E) (b.localSubspaceOrderHom (S.map (castIntMatrix 𝔽 t))) ≤ (⊥ : T.Sub κ).pullbackTensorValuation (1 - t * s) := by
    have e := ClosedSubspaceSystem.shift_inf_comap_closed (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr hLocChainPure, ClosedSubspaceSystem.shift_bot_eq_bot] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (map_restrict_digit_interval_le b hE hn t S)
  have hY : restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := SubspaceSystem.Sub.subspace_le_iff_coe_le.mp (inf_le_right.trans hAuxiliaryComparison) hy
    rw [SubspaceSystem.Sub.mem_subspace_pullback, SubspaceSystem.Sub.coe_subspace_bot, Submodule.mem_bot, generated_subspace_action_sub_apply, generated_subspace_action_one_apply, generated_subspace_action_mul,
      sub_eq_zero] at h0
    exact SubspaceSystem.Sub.mem_subspace_map.mpr ⟨_, by simp, h0.symm⟩
  calc restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t))
      = ((restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t))).pullbackTensorValuation t).map t := by
        rw [SubspaceSystem.Sub.map_pullback_eq_range_inf, inf_eq_right.mpr hY]
    _ ≤ (restrictToDigitInterval b n E S).map t := by
        apply SubspaceSystem.Sub.subspace_map_mono t
        calc (restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t))).pullbackTensorValuation t
            = (((restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t))).pullbackTensorValuation t).map t).map s := by
              rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, h, SubspaceSystem.Sub.subspace_map_one]
          _ ≤ (restrictToDigitInterval b n E (S.map (castIntMatrix 𝔽 t))).map s :=
              SubspaceSystem.Sub.subspace_map_mono s (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.mpr le_rfl)
          _ ≤ restrictToDigitInterval b n E ((S.map (castIntMatrix 𝔽 t)).map (castIntMatrix 𝔽 s)) := map_restrict_digit_interval_le b hE hn s _
          _ = restrictToDigitInterval b n E S := by rw [hChangeOfBasisEq]

/-- Digit interval restriction commutes with intersecting a subspace with the kernel of an integer matrix. -/
theorem restrict_digit_interval_inf_kernel (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    restrictToDigitInterval b n E S ⊓ (⊥ : T.Sub κ).pullbackTensorValuation t = restrictToDigitInterval b n E (S ⊓ (⊥ : M.Sub κ).pullbackTensorValuation (castIntMatrix 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold restrictToDigitInterval
  rw [b.comap, b.bot, ClosedSubspaceSystem.shift_inf_comap_closed (-E) t hB (T.bot_mem' κ), ClosedSubspaceSystem.shift_bot_eq_bot, inf_assoc]

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta

variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_eq_rel_map_add_kernel (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).pullbackTensorValuation t) (Y ⊓ (⊥ : T.Sub κ).pullbackTensorValuation t) := by
  rw [T.toRelativeRankSubspaceSystem.rel_eq_rel_map_add_kernel t h]
  congr 1
  refine T.toRelativeRankSubspaceSystem.rel_eq_of_inf_eq ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem rel_matrix_map_of_left_inverse [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.toRelativeRankSubspaceSystem.rel_matrix_map_of_left_inverse h X Y

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta.PolynomialFiltrations Polynomial

theorem polynomial_eq_sum_coeff_of_degree_lt (p : ℤ[X]) (N : ℕ) (hp : p.degree < N) :
    p = ∑ s ∈ Finset.range N, C (p.coeff s) * X ^ s := by
  rcases eq_or_ne p 0 with h0 | h0
  · subst h0; simp
  · conv_lhs => rw [p.as_sum_range' N ((natDegree_lt_iff_degree_lt h0).2 hp)]
    exact Finset.sum_congr rfl fun s _ => (C_mul_X_pow_eq_monomial).symm

theorem coeff_mul_eq_truncated_sum (b p : ℤ[X]) (k r : ℕ) (hp : p.degree < k) :
    ∑ s : Fin k, (b * X ^ (s : ℕ)).coeff r * p.coeff s = (b * p).coeff r := by
  conv_rhs => rw [polynomial_eq_sum_coeff_of_degree_lt p k hp, Finset.mul_sum, finsetSum_coeff, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem coeff_mod_monic_eq_sum (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) %ₘ b).coeff r * p.coeff s = (p %ₘ b).coeff r := by
  conv_rhs => rw [polynomial_eq_sum_coeff_of_degree_lt p N hp]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff,
    Fin.sum_univ_eq_sum_range (fun s => (X ^ s %ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]

theorem coeff_div_monic_eq_sum (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) /ₘ b).coeff r * p.coeff s = (p /ₘ b).coeff r := by
  let F : ℤ[X] →+ ℤ[X] := AddMonoidHom.mk' (fun q => q /ₘ b) (fun q₁ q₂ => add_divByMonic q₁ q₂)
  have hF : ∀ q, F q = q /ₘ b := fun q => rfl
  conv_rhs => rw [polynomial_eq_sum_coeff_of_degree_lt p N hp, ← hF, map_sum, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => (X ^ s /ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hF, ← smul_eq_C_mul, smul_divByMonic, coeff_smul, smul_eq_mul, mul_comm]

theorem node_product_monic_and_nat_degree (v : ℤ) (P J : ℕ) : (finiteNodeMultiplicityProduct v P J).Monic ∧ (finiteNodeMultiplicityProduct v P J).natDegree = J := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _, ?_⟩
  unfold finiteNodeMultiplicityProduct
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

theorem node_product_degree_eq (v : ℤ) (P J : ℕ) : (finiteNodeMultiplicityProduct v P J).degree = J := by
  rw [degree_eq_natDegree (node_product_monic_and_nat_degree v P J).1.ne_zero, (node_product_monic_and_nat_degree v P J).2]

/-- The inclusion, remainder, quotient, and multiplication matrices satisfy the splitting identities for division by the node polynomial. -/
theorem monic_division_matrix_identities (v : ℤ) (P J k : ℕ) :
    coefficientInclusionMatrix J (k + J) * monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J) +
        polynomialMulMatrix (finiteNodeMultiplicityProduct v P J) k (k + J) * monicQuotientMatrix (finiteNodeMultiplicityProduct v P J) k (k + J) = 1 ∧
      monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J) * coefficientInclusionMatrix J (k + J) = 1 ∧
      monicQuotientMatrix (finiteNodeMultiplicityProduct v P J) k (k + J) * polynomialMulMatrix (finiteNodeMultiplicityProduct v P J) k (k + J) = 1 ∧
      monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J) * polynomialMulMatrix (finiteNodeMultiplicityProduct v P J) k (k + J) = 0 := by
  set b := finiteNodeMultiplicityProduct v P J with hAuxiliaryProfileDef
  have hb : b.Monic := (node_product_monic_and_nat_degree v P J).1
  have hComparisonUpperBound : b.degree = J := node_product_degree_eq v P J
  have hComponentRegularity : ∀ p : ℤ[X], (b * p).degree = (J : WithBot ℕ) + p.degree := fun p => by
    rw [degree_mul, hComparisonUpperBound]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r i
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    have hIndexedEstimate : (X ^ (i : ℕ) %ₘ b).degree < J := hComparisonUpperBound ▸ degree_modByMonic_lt _ hb
    have hQuotientDegreeLtBound : (X ^ (i : ℕ) /ₘ b).degree < k := by
      by_cases hMonomialDegreeLtNodeCount : (i : ℕ) < J
      · rw [(divByMonic_eq_zero_iff hb).2 (by rw [degree_X_pow, hComparisonUpperBound]; exact_mod_cast hMonomialDegreeLtNodeCount), degree_zero]
        exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [natDegree_divByMonic _ hb, natDegree_X_pow, (node_product_monic_and_nat_degree v P J).2]
        exact_mod_cast (show (i : ℕ) - J < k by omega)
    have h1 : ∑ s : Fin J, coefficientInclusionMatrix J (k + J) r s * monicRemainderMatrix b J (k + J) s i = (X ^ (i : ℕ) %ₘ b).coeff r := by
      simp only [coefficientInclusionMatrix, monicRemainderMatrix, ite_mul, one_mul, zero_mul]
      by_cases hr : (r : ℕ) < J
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp
        · intro s _ hs
          have hSideCondition : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hs (Fin.ext h.symm)
          simp [hSideCondition]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hIndexedEstimate (by exact_mod_cast (not_lt.1 hr)))).symm
        · intro s _
          have hSideCondition : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hr (h ▸ s.2)
          simp [hSideCondition]
    have h2 : ∑ s : Fin k, polynomialMulMatrix b k (k + J) r s * monicQuotientMatrix b k (k + J) s i = (b * (X ^ (i : ℕ) /ₘ b)).coeff r :=
      coeff_mul_eq_truncated_sum b _ k r hQuotientDegreeLtBound
    rw [h1, h2, ← coeff_add, modByMonic_add_div, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hX : ((X : ℤ[X]) ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact_mod_cast (show (i : ℕ) < k + J by omega)
    have h := coeff_mod_monic_eq_sum b (X ^ (i : ℕ)) (k + J) r hX
    have hs : ∀ s : Fin (k + J), monicRemainderMatrix b J (k + J) r s * coefficientInclusionMatrix J (k + J) s i =
        (X ^ (s : ℕ) %ₘ b).coeff r * (X ^ (i : ℕ) : ℤ[X]).coeff s := fun s => by
      simp only [monicRemainderMatrix, coefficientInclusionMatrix, coeff_X_pow]
    rw [Finset.sum_congr rfl fun s _ => hs s, h,
      (modByMonic_eq_self_iff hb).2 (by rw [degree_X_pow, hComparisonUpperBound]; exact_mod_cast i.2), coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [hComponentRegularity, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), monicQuotientMatrix b k (k + J) r s * polynomialMulMatrix b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) /ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeff_div_monic_eq_sum b _ (k + J) r hd, mul_divByMonic_cancel_left _ hb, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [hComponentRegularity, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), monicRemainderMatrix b J (k + J) r s * polynomialMulMatrix b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) %ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeff_mod_monic_eq_sum b _ (k + J) r hd,
      (modByMonic_eq_zero_iff_dvd hb).2 (dvd_mul_right _ _), coeff_zero]

/-- Evaluation at the progression nodes factors through the monic remainder matrix and the square Vandermonde matrix. -/
theorem eval_matrix_eq_vandermonde_mul_rem (v : ℤ) (P J k : ℕ) :
    arithmeticProgressionEvalMatrix v P J (k + J) = arithmeticProgressionEvalMatrix v P J J * monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J) := by
  set b := finiteNodeMultiplicityProduct v P J with hAuxiliaryProfileDef
  have hb : b.Monic := (node_product_monic_and_nat_degree v P J).1
  ext j i
  rw [Matrix.mul_apply]
  set u : ℤ := v + (P : ℤ) * (j : ℕ) with hu
  have hScaleIdentity : b.eval u = 0 := by
    rw [hAuxiliaryProfileDef, finiteNodeMultiplicityProduct, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
  have h := congrArg (eval u) (modByMonic_add_div (X ^ (i : ℕ)) b)
  rw [eval_add, eval_mul, hScaleIdentity, zero_mul, add_zero, eval_pow, eval_X] at h
  have shift_scale_tendsto_atTop : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hb1 : b ≠ 1 := by
    intro h1
    have := (node_product_monic_and_nat_degree v P J).2
    rw [← hAuxiliaryProfileDef, h1, natDegree_one] at this
    omega
  have hlt : (X ^ (i : ℕ) %ₘ b).natDegree < J := by
    have := natDegree_modByMonic_lt (X ^ (i : ℕ)) hb hb1
    rwa [(node_product_monic_and_nat_degree v P J).2] at this
  show u ^ (i : ℕ) = _
  rw [← h, eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun s => (X ^ (i : ℕ) %ₘ b).coeff s * u ^ s) J]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [arithmeticProgressionEvalMatrix, monicRemainderMatrix, ← hu]
  ring

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace DigitIntervalRankData


theorem base_le_nonpos_shift {T : ClosedSubspaceSystem} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.approx_tensor_pow (-E) T.o := by
  have hBaseMemC : T.o ∈ T.C Unit := T.lattice_le_closed Unit Shukta.ShiftedRankCalculus.origin_mem_unit_lattice
  have h := ClosedSubspaceSystem.shift_anti_closed (show -E ≤ 0 by linarith) hBaseMemC
  rwa [ClosedSubspaceSystem.shift_zero_closed hBaseMemC] at h

theorem shift_le_base_of_le_negative_shift {T : ClosedSubspaceSystem} {n : T.Sub Unit} {E : ℝ} (hFiniteRestrictedSum : n ∈ T.C Unit) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) :
    T.approx_tensor_pow E n ≤ T.o := by
  have hBaseMemC : T.o ∈ T.C Unit := T.lattice_le_closed Unit Shukta.ShiftedRankCalculus.origin_mem_unit_lattice
  have h := (ClosedSubspaceSystem.shift_le_shift_iff_closed E hFiniteRestrictedSum (T.shift_mem_closed _ _ hBaseMemC)).2 hLatticeLeShiftedBase
  rwa [← ClosedSubspaceSystem.shift_add_closed _ _ hBaseMemC, add_neg_cancel, ClosedSubspaceSystem.shift_zero_closed hBaseMemC] at h

theorem restriction_mono_parameters {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : restrictToDigitInterval b n E S ≤ restrictToDigitInterval b n E S' :=
  inf_le_inf_left _ ((ClosedSubspaceSystem.shift_le_shift_iff_closed (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.localSubspaceOrderHom.monotone h))

theorem restrict_base_le_restrict_lattice {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    restrictToDigitInterval b T.o E S ≤ restrictToDigitInterval b n E S :=
  inf_le_inf_right _ (SubspaceSystem.Sub.subspace_coordinate_power_mono hon)

theorem shift_restriction_le_base_restriction {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (S : M.Sub ι) : T.approx_tensor_pow E (restrictToDigitInterval b n E S) ≤ restrictToDigitInterval b T.o E S := by
  have hFiniteRestrictedSum : n ∈ T.C Unit := T.lattice_le_closed Unit hn
  rw [← restrict_digit_interval_inf_shift b hE hn hon hLatticeLeShiftedBase S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [ClosedSubspaceSystem.shift_pow_closed _ hFiniteRestrictedSum]
  exact SubspaceSystem.Sub.subspace_coordinate_power_mono (shift_le_base_of_le_negative_shift hFiniteRestrictedSum hLatticeLeShiftedBase)

/-- The relative rank of a digit interval restriction against its shift is the shift times the original subspace rank. -/
theorem restriction_rel_own_shift_eq_rank {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (restrictToDigitInterval b n E S) (T.approx_tensor_pow t (restrictToDigitInterval b n E S)) = ENNReal.ofReal (t * RankedSubspaceSystem.subspaceRank S) := by
  rw [← restriction_rel_shift_pow_eq_rank b hE hn hon hLatticeLeShiftedBase S ht]
  apply RelativeRankSubspaceSystem.rel_eq_of_inf_eq
  rw [restrict_digit_interval_inf_shift b hE hn hon hLatticeLeShiftedBase S ht, inf_eq_right.2 (T.shift_le_self_of_nonneg t ht _ (inf_shift_o_pow_mem_L b hn S))]

theorem digit_interval_rel_base_ne_top {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (S : M.Sub ι) : T.rel (restrictToDigitInterval b n E S) (restrictToDigitInterval b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [restriction_rel_own_shift_eq_rank b hE hn hon hLatticeLeShiftedBase S hE]; exact ENNReal.ofReal_ne_top)
    (RelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ _ (shift_restriction_le_base_restriction b hE hn hon hLatticeLeShiftedBase S))

theorem exists_linear_factor_matrix_left_inv (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * linearPolynomialMulMatrix (1 : ℤ) (-u) N = 1 := by
  refine ⟨monicQuotientMatrix (finiteNodeMultiplicityProduct u 1 1) N (N + 1), ?_⟩
  have h := (monic_division_matrix_identities u 1 1 N).2.2.1
  have hq : polynomialMulMatrix (finiteNodeMultiplicityProduct u 1 1) N (N + 1) = linearPolynomialMulMatrix (1 : ℤ) (-u) N := by
    have hp : finiteNodeMultiplicityProduct u 1 1 = Polynomial.X - Polynomial.C u := by simp [finiteNodeMultiplicityProduct]
    ext r i
    rw [hp]
    simp only [polynomialMulMatrix, linearPolynomialMulMatrix, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

/-- The evaluation kernel in the restricted successor space equals the linear-factor image of the restricted predecessor space. -/
theorem restricted_eval_kernel_eq_factor_image {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o)
    (G : PolynomialFiberRankData M) (N : ℕ) (u : ℤ) :
    restrictToDigitInterval b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).pullbackTensorValuation (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) =
      (restrictToDigitInterval b n E (G.S N)).map (linearPolynomialMulMatrix (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := exists_linear_factor_matrix_left_inv u N
  rw [restrict_digit_interval_inf_kernel b hE hn, G.eval_kernel_eq_linear_factor_image N u, map_restrict_digit_interval_of_left_inv b hE hn hon hLatticeLeShiftedBase _ s hs]

/-- The successor relative rank splits as the relative rank of the two evaluation images plus the predecessor relative rank. -/
theorem restriction_rel_succ_eq_eval_add_prev {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o)
    (G : PolynomialFiberRankData M) (N : ℕ) (u : ℤ) :
    T.rel (restrictToDigitInterval b n E (G.S (N + 1))) (restrictToDigitInterval b T.o E (G.S (N + 1))) =
      T.rel ((restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)))
          ((restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (restrictToDigitInterval b n E (G.S N)) (restrictToDigitInterval b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := exists_linear_factor_matrix_left_inv u N
  rw [rel_eq_rel_map_add_kernel (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) (restrict_base_le_restrict_lattice b E hon _),
    restricted_eval_kernel_eq_factor_image b hE hn hon hLatticeLeShiftedBase G N u,
    restricted_eval_kernel_eq_factor_image b hE Shukta.ShiftedRankCalculus.origin_mem_unit_lattice le_rfl (base_le_nonpos_shift hE) G N u, rel_matrix_map_of_left_inverse _ s hs]

/-- The relative rank of the evaluation image against its shifted image accounts for the rank increment from one coefficient space to the next. -/
theorem eval_rel_shift_add_prev_rank_eq {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o)
    (G : PolynomialFiberRankData M) (N : ℕ) (u : ℤ) :
    T.rel ((restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.approx_tensor_pow E (restrictToDigitInterval b n E (G.S (N + 1)))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * RankedSubspaceSystem.subspaceRank (G.S N)) = ENNReal.ofReal (E * RankedSubspaceSystem.subspaceRank (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := exists_linear_factor_matrix_left_inv u N
  have hXC : restrictToDigitInterval b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := inf_shift_o_pow_mem_L b hn _
  have hPredecessorRestrictionClosed : restrictToDigitInterval b n E (G.S N) ∈ T.C (Fin N) := inf_shift_o_pow_mem_L b hn _
  have h1 := rel_eq_rel_map_add_kernel (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) (T.shift_le_self_of_nonneg E hE _ hXC)
  have hk : T.approx_tensor_pow E (restrictToDigitInterval b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).pullbackTensorValuation (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.approx_tensor_pow E (restrictToDigitInterval b n E (G.S N))).map (linearPolynomialMulMatrix (1 : ℤ) (-u) N) := by
    rw [← ClosedSubspaceSystem.shift_map_closed E _ hPredecessorRestrictionClosed, ← restricted_eval_kernel_eq_factor_image b hE hn hon hLatticeLeShiftedBase G N u]
    have e := ClosedSubspaceSystem.shift_inf_comap_closed E (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [ClosedSubspaceSystem.shift_bot_eq_bot] at e
    exact e.symm
  rw [hk, restricted_eval_kernel_eq_factor_image b hE hn hon hLatticeLeShiftedBase G N u, rel_matrix_map_of_left_inverse _ s hs, restriction_rel_own_shift_eq_rank b hE hn hon hLatticeLeShiftedBase _ hE,
    restriction_rel_own_shift_eq_rank b hE hn hon hLatticeLeShiftedBase _ hE] at h1
  exact h1.symm

/-- The relative rank of the fiber above the enlarged evaluation image plus the evaluation shift rank equals the scaled fiber rank. -/
theorem fiber_rel_add_eval_rel_eq_scaled_rank {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o)
    (G : PolynomialFiberRankData M) (N : ℕ) (u : ℤ) :
    T.rel (restrictToDigitInterval b n E (G.fib u))
        ((restrictToDigitInterval b n E (G.S N)).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N) ⊔ T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u))) +
      T.rel ((restrictToDigitInterval b n E (G.S N)).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N)) (T.approx_tensor_pow E n) = ENNReal.ofReal (E * G.rk) := by
  have hPrimeComparisonBound : (restrictToDigitInterval b n E (G.S N)).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N) ≤ restrictToDigitInterval b n E (G.fib u) :=
    (map_restrict_digit_interval_le b hE hn _ _).trans (restriction_mono_parameters b n E (G.eventually_forall_nat_le N u))
  have hXC : restrictToDigitInterval b n E (G.fib u) ∈ T.C Unit := inf_shift_o_pow_mem_L b hn _
  have hpX := T.shift_le_self_of_nonneg E hE _ hXC
  have e := T.rel_add (le_sup_right : T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u)) ≤
    (restrictToDigitInterval b n E (G.S N)).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N) ⊔ T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u))) (sup_le hPrimeComparisonBound hpX)
  rw [restriction_rel_own_shift_eq_rank b hE hn hon hLatticeLeShiftedBase _ hE, G.rank_evaluation_fiber_eq_asymptotic, RelativeRankSubspaceSystem.rel_sup_right_eq] at e
  rw [e]
  congr 1
  apply RelativeRankSubspaceSystem.rel_eq_of_inf_eq
  rw [← restrict_digit_interval_inf_shift b hE hn hon hLatticeLeShiftedBase _ hE, ClosedSubspaceSystem.subspace_pow_unit_eq, ← inf_assoc, inf_eq_left.2 hPrimeComparisonBound]

end DigitIntervalRankData

open DigitIntervalRankData in
/-- The local degree of an evaluation fiber lies between successive digit interval rank increments corrected by the two evaluation defects. -/
theorem fiber_degree_between_rank_increments (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (G : PolynomialFiberRankData M) (N : ℕ) (u : ℤ) :
    digitIntervalRelativeRank b n E (G.S (N + 1)) - digitIntervalRelativeRank b n E (G.S N) - matrixDefectLogSum b T.o E G (N + 1) u E ≤
        T.latticeDegree (b.localSubspaceOrderHom (G.fib u)) n ∧
      T.latticeDegree (b.localSubspaceOrderHom (G.fib u)) n ≤
        digitIntervalRelativeRank b n E (G.S (N + 1)) - digitIntervalRelativeRank b n E (G.S N) + matrixDefectLogSum b n E G (N + 1) u E := by
  classical
  have hBaseIsLattice : T.o ∈ T.L Unit := Shukta.ShiftedRankCalculus.origin_mem_unit_lattice
  have hBaseLeNegativeShift : T.o ≤ T.approx_tensor_pow (-E) T.o := base_le_nonpos_shift hE
  have hrk : 0 ≤ G.rk := by rw [← G.rank_evaluation_fiber_eq_asymptotic u]; unfold RankedSubspaceSystem.subspaceRank; exact ENNReal.toReal_nonneg
  have hNextHoldEBudgetLe : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have hLocChainPure : T.latticeDegree (b.localSubspaceOrderHom (G.fib u)) n =
      (T.rel (restrictToDigitInterval b n E (G.fib u)) (restrictToDigitInterval b T.o E (G.fib u))).toReal := by
    have h0 := local_degree_eq_restriction_rel b hE hBaseIsLattice le_rfl hBaseLeNegativeShift (G.fib u)
    rw [ClosedSubspaceSystem.lattice_degree_at_origin (b.pure _).1] at h0
    have hz : T.rel (restrictToDigitInterval b T.o E (G.fib u)) (b.localSubspaceOrderHom (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : restrictToDigitInterval b T.o E (G.fib u) = b.localSubspaceOrderHom (G.fib u) := le_antisymm (T.strict hz) (integral_lift_le_restrict_digit_interval b hE le_rfl _)
    rw [(local_degree_eq_restriction_rel b hE hn hon hLatticeLeShiftedBase (G.fib u)).2, hY]
  have hXC : restrictToDigitInterval b n E (G.fib u) ∈ T.C Unit := inf_shift_o_pow_mem_L b hn _
  have hTruncatedSubspaceClosed : restrictToDigitInterval b T.o E (G.fib u) ∈ T.C Unit := inf_shift_o_pow_mem_L b hBaseIsLattice _
  have hSuccessorRestrictionClosed : restrictToDigitInterval b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := inf_shift_o_pow_mem_L b hn _
  have hLatticeEvaluationClosed : (restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.map_mem_closed _ _ hSuccessorRestrictionClosed
  have hShiftedFiberLeBaseFiber : T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u)) ≤ restrictToDigitInterval b T.o E (G.fib u) := shift_restriction_le_base_restriction b hE hn hon hLatticeLeShiftedBase _
  have hYX : restrictToDigitInterval b T.o E (G.fib u) ≤ restrictToDigitInterval b n E (G.fib u) := restrict_base_le_restrict_lattice b E hon _
  have hLatticeEvaluationLeLatticeFiber : (restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ≤ restrictToDigitInterval b n E (G.fib u) :=
    (map_restrict_digit_interval_le b hE hn _ _).trans (restriction_mono_parameters b n E (G.eventually_forall_nat_le (N + 1) u))
  have hBaseEvaluationLeBaseFiber : (restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ≤ restrictToDigitInterval b T.o E (G.fib u) :=
    (map_restrict_digit_interval_le b hE hBaseIsLattice _ _).trans (restriction_mono_parameters b T.o E (G.eventually_forall_nat_le (N + 1) u))
  have hBaseEvalLeLatticeEval : (restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) :=
    SubspaceSystem.Sub.subspace_map_mono _ (restrict_base_le_restrict_lattice b E hon _)
  have hShiftedEvalLeBaseEval : (T.approx_tensor_pow E (restrictToDigitInterval b n E (G.S (N + 1)))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) :=
    SubspaceSystem.Sub.subspace_map_mono _ (shift_restriction_le_base_restriction b hE hn hon hLatticeLeShiftedBase _)
  have hShiftedEvaluationLeFiberShift : (T.approx_tensor_pow E (restrictToDigitInterval b n E (G.S (N + 1)))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u)) := by
    rw [← ClosedSubspaceSystem.shift_map_closed E _ hSuccessorRestrictionClosed]
    exact (ClosedSubspaceSystem.shift_le_shift_iff_closed E hLatticeEvaluationClosed hXC).2 hLatticeEvaluationLeLatticeFiber
  have hShiftedBaseFiberLeShiftedLatticeFiber : T.approx_tensor_pow E (restrictToDigitInterval b T.o E (G.fib u)) ≤ T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u)) :=
    (ClosedSubspaceSystem.shift_le_shift_iff_closed E hTruncatedSubspaceClosed hXC).2 hYX
  have BinaryResidueField := restriction_rel_succ_eq_eval_add_prev b hE hn hon hLatticeLeShiftedBase G N u
  have hNodeFrameOrNormIdentity := digit_interval_rel_base_ne_top b hE hn hon hLatticeLeShiftedBase (G.S (N + 1))
  have hPredecessorRelativeRankFinite := digit_interval_rel_base_ne_top b hE hn hon hLatticeLeShiftedBase (G.S N)
  rw [BinaryResidueField] at hNodeFrameOrNormIdentity
  have hg := (ENNReal.add_ne_top.1 hNodeFrameOrNormIdentity).1
  have hResultingRelation : digitIntervalRelativeRank b n E (G.S (N + 1)) - digitIntervalRelativeRank b n E (G.S N) =
      (T.rel ((restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)))
        ((restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold digitIntervalRelativeRank
    rw [BinaryResidueField, ENNReal.toReal_add hg hPredecessorRelativeRankFinite]
    ring
  have hWeightedComparison := fiber_rel_add_eval_rel_eq_scaled_rank b hE hn hon hLatticeLeShiftedBase G (N + 1) u
  have hMainEstimateComparison := fiber_rel_add_eval_rel_eq_scaled_rank b hE hBaseIsLattice le_rfl hBaseLeNegativeShift G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (hWeightedComparison ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (hMainEstimateComparison ▸ ENNReal.ofReal_ne_top)
  have hComparisonAfterNonnegMul := congrArg ENNReal.toReal hWeightedComparison
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal hNextHoldEBudgetLe] at hComparisonAfterNonnegMul
  have hRescaledBound := congrArg ENNReal.toReal hMainEstimateComparison
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal hNextHoldEBudgetLe] at hRescaledBound
  have hLatticeIntervalDefectFormula : matrixDefectLogSum b n E G (N + 1) u E = E * G.rk -
      (T.rel ((restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) (T.approx_tensor_pow E n)).toReal := rfl
  have hBaseIntervalDefectFormula : matrixDefectLogSum b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) (T.approx_tensor_pow E T.o)).toReal := rfl
  have hWeightedTermComparison : T.rel (restrictToDigitInterval b n E (G.fib u)) (restrictToDigitInterval b T.o E (G.fib u)) ≤
      T.rel (restrictToDigitInterval b n E (G.fib u))
          ((restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u))) +
        T.rel ((restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)))
          ((restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((restrictToDigitInterval b n E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            restrictToDigitInterval b T.o E (G.fib u)) (restrictToDigitInterval b T.o E (G.fib u)) :=
          RelativeRankSubspaceSystem.rel_le_rel_of_left_le _ (sup_le_sup_left hShiftedFiberLeBaseFiber _) _
      _ = _ := RelativeRankSubspaceSystem.rel_sup_right_eq _ _ _
      _ ≤ _ := RelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ _ hBaseEvaluationLeBaseFiber
  have hRealRelativeRankLowerComparison := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) hWeightedTermComparison
  rw [ENNReal.toReal_add h3.1 hg] at hRealRelativeRankLowerComparison
  have hSummationIdentity := T.rel_add hShiftedFiberLeBaseFiber hYX
  rw [restriction_rel_own_shift_eq_rank b hE hn hon hLatticeLeShiftedBase _ hE, G.rank_evaluation_fiber_eq_asymptotic] at hSummationIdentity
  have hTerminalRelation := ENNReal.add_ne_top.1 (hSummationIdentity ▸ ENNReal.ofReal_ne_top)
  have hRealFiberChainRelAdd := congrArg ENNReal.toReal hSummationIdentity
  rw [ENNReal.toReal_add hTerminalRelation.1 hTerminalRelation.2, ENNReal.toReal_ofReal hNextHoldEBudgetLe] at hRealFiberChainRelAdd
  have hEvaluationRankIncrementIdentity := eval_rel_shift_add_prev_rank_eq b hE hn hon hLatticeLeShiftedBase G N u
  have hAuxiliaryNumericBound := ENNReal.add_ne_top.1 (hEvaluationRankIncrementIdentity ▸ ENNReal.ofReal_ne_top)
  have hRealEvaluationRankIncrement := congrArg ENNReal.toReal hEvaluationRankIncrementIdentity
  rw [ENNReal.toReal_add hAuxiliaryNumericBound.1 hAuxiliaryNumericBound.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold RankedSubspaceSystem.subspaceRank; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold RankedSubspaceSystem.subspaceRank; exact ENNReal.toReal_nonneg))] at hRealEvaluationRankIncrement
  have hEvaluationChainRelAdd := T.rel_add hShiftedEvalLeBaseEval hBaseEvalLeLatticeEval
  have hArithmeticRewrite := ENNReal.add_ne_top.1 (hEvaluationChainRelAdd ▸ hAuxiliaryNumericBound.1)
  have hRealEvaluationChainRelAdd := congrArg ENNReal.toReal hEvaluationChainRelAdd
  rw [ENNReal.toReal_add hArithmeticRewrite.1 hArithmeticRewrite.2] at hRealEvaluationChainRelAdd
  have hBaseFiberRelShiftedFiberLe : T.rel (restrictToDigitInterval b T.o E (G.fib u)) (T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u))) ≤
      T.rel (restrictToDigitInterval b T.o E (G.fib u))
          ((restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.approx_tensor_pow E (restrictToDigitInterval b T.o E (G.fib u))) +
        T.rel ((restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.approx_tensor_pow E (restrictToDigitInterval b n E (G.S (N + 1)))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((restrictToDigitInterval b T.o E (G.S (N + 1))).map (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u))) (T.approx_tensor_pow E (restrictToDigitInterval b n E (G.fib u))) :=
          RelativeRankSubspaceSystem.rel_le_rel_of_left_le _ (sup_le_sup_left hShiftedBaseFiberLeShiftedLatticeFiber _) _
      _ = _ := RelativeRankSubspaceSystem.rel_sup_right_eq _ _ _
      _ ≤ _ := RelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ _ hShiftedEvaluationLeFiberShift
  have hRealRelativeRankUpperComparison := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, hArithmeticRewrite.2⟩) hBaseFiberRelShiftedFiberLe
  rw [ENNReal.toReal_add h4.1 hArithmeticRewrite.2] at hRealRelativeRankUpperComparison
  have hsucc := mul_le_mul_of_nonneg_left (G.succ_rank_sub_rank_le N) hE
  rw [hLocChainPure, hResultingRelation, hLatticeIntervalDefectFormula, hBaseIntervalDefectFormula]
  constructor <;> linarith [hsucc, hComparisonAfterNonnegMul, hRescaledBound, hRealRelativeRankLowerComparison, hRealFiberChainRelAdd, hRealRelativeRankUpperComparison, hRealEvaluationChainRelAdd, hRealEvaluationRankIncrement]

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem coeff_inclusion_self_eq_identity (J : ℕ) : coefficientInclusionMatrix J J = 1 := by
  ext r i
  simp [coefficientInclusionMatrix, Matrix.one_apply, Fin.ext_iff]

theorem coeff_inclusion_succ_eq_mul {J N : ℕ} (h : J ≤ N) : coefficientInclusionMatrix J (N + 1) = coefficientInclusionMatrix N (N + 1) * coefficientInclusionMatrix J N := by
  ext r i
  simp only [coefficientInclusionMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem coeff_inclusion_eq_factor_difference (N : ℕ) : coefficientInclusionMatrix N (N + 1) = linearPolynomialMulMatrix (1 : ℤ) 1 N - linearPolynomialMulMatrix (1 : ℤ) 0 N := by
  ext r i
  simp [coefficientInclusionMatrix, linearPolynomialMulMatrix]

theorem cast_int_matrix_mul {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    castIntMatrix 𝔽 (s * t) = castIntMatrix 𝔽 s * castIntMatrix 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem map_coeff_inclusion_le_succ_space (G : PolynomialFiberRankData M) (N : ℕ) :
    (G.S N).map (castIntMatrix 𝔽 (coefficientInclusionMatrix N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (castIntMatrix 𝔽 (linearPolynomialMulMatrix (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.eval_kernel_eq_linear_factor_image N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (castIntMatrix 𝔽 (linearPolynomialMulMatrix (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.eval_kernel_eq_linear_factor_image N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : castIntMatrix 𝔽 (coefficientInclusionMatrix N (N + 1)) = castIntMatrix 𝔽 (linearPolynomialMulMatrix (1 : ℤ) 1 N) - castIntMatrix 𝔽 (linearPolynomialMulMatrix (1 : ℤ) 0 N) := by
    rw [coeff_inclusion_eq_factor_difference]
    ext r i
    simp [castIntMatrix]
  rw [hc]
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [generated_subspace_action_sub_apply]
  exact (G.S (N + 1)).1.sub_mem (h1 (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩)) (h0 (SubspaceSystem.Sub.mem_subspace_map.2 ⟨x, hx, rfl⟩))

/-- The image of an earlier coefficient subspace under zero padding lies in each later coefficient subspace. -/
theorem map_coeff_inclusion_le_later_space (G : PolynomialFiberRankData M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (castIntMatrix 𝔽 (coefficientInclusionMatrix J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : castIntMatrix 𝔽 (coefficientInclusionMatrix J J) = 1 := by
      rw [coeff_inclusion_self_eq_identity]
      ext r i
      simp [castIntMatrix, Matrix.one_apply]
    rw [h1, SubspaceSystem.Sub.subspace_map_one]
  | succ N hNewRowCountBound ih =>
    rw [coeff_inclusion_succ_eq_mul hNewRowCountBound, cast_int_matrix_mul, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
    exact (SubspaceSystem.Sub.subspace_map_mono _ ih).trans (map_coeff_inclusion_le_succ_space G N)

theorem restrict_digit_interval_mono {S S' : M.Sub ι} (h : S ≤ S') : restrictToDigitInterval b n E S ≤ restrictToDigitInterval b n E S' :=
  inf_le_inf_left _ ((ClosedSubspaceSystem.shift_le_shift_iff_closed (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.localSubspaceOrderHom.monotone h))

/-- The monic remainder image has relative rank at least the shift times the expected rank of the remainder space minus its defect. -/
theorem rem_image_rel_ge_rank_sub_defect (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (G : PolynomialFiberRankData M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((restrictToDigitInterval b n E (G.S (k + J))).map (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J)))
        (T.approx_tensor_pow s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := monic_division_matrix_identities v P J k
  have hle : restrictToDigitInterval b n E (G.S J) ≤ (restrictToDigitInterval b n E (G.S (k + J))).map (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J)) := by
    calc restrictToDigitInterval b n E (G.S J)
        = ((restrictToDigitInterval b n E (G.S J)).map (coefficientInclusionMatrix J (k + J))).map (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J)) := by
          rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, hRI, SubspaceSystem.Sub.subspace_map_one]
      _ ≤ (restrictToDigitInterval b n E ((G.S J).map (castIntMatrix 𝔽 (coefficientInclusionMatrix J (k + J))))).map
            (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J)) :=
          SubspaceSystem.Sub.subspace_map_mono _ (map_restrict_digit_interval_le b hE hn _ _)
      _ ≤ (restrictToDigitInterval b n E (G.S (k + J))).map (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J)) :=
          SubspaceSystem.Sub.subspace_map_mono _ (restrict_digit_interval_mono b (map_coeff_inclusion_le_later_space G J (k + J) (by omega)))
  have hUniformPointwiseBound : ENNReal.ofReal (s * RankedSubspaceSystem.subspaceRank (G.S J)) ≤
      T.rel ((restrictToDigitInterval b n E (G.S (k + J))).map (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J))) (T.approx_tensor_pow s (n.pow (Fin J))) := by
    rw [← restriction_rel_shift_pow_eq_rank b hE hn hon hLatticeLeShiftedBase (G.S J) hs]
    exact Shukta.RelativeRankTheory.rel_le_rel_of_left_le _ hle _
  have hUniformUpperOrConvexity : T.rel ((restrictToDigitInterval b n E (G.S (k + J))).map (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J)))
      (T.approx_tensor_pow s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (restrictToDigitInterval b n E ((G.S (k + J)).map
      (castIntMatrix 𝔽 (monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J))))) (T.approx_tensor_pow s (n.pow (Fin J)))) ?_ ?_
    · rw [restriction_rel_shift_pow_eq_rank b hE hn hon hLatticeLeShiftedBase _ hs]
      exact ENNReal.ofReal_ne_top
    · exact Shukta.RelativeRankTheory.rel_le_rel_of_left_le _ (map_restrict_digit_interval_le b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * RankedSubspaceSystem.subspaceRank (G.S J) := mul_le_mul_of_nonneg_left (G.rank_lower_bound_by_defect J) hs
    _ ≤ (ENNReal.ofReal (s * RankedSubspaceSystem.subspaceRank (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono hUniformUpperOrConvexity hUniformPointwiseBound

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta

variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι]

/-- Enlarging the comparison subspace decreases the relative rank of its intersection against its shift under the stated finiteness condition. -/
theorem rel_inf_shift_antitone_of_finite {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (hBudgetSlack : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.approx_tensor_pow s B') ≤ T.rel (R ⊓ B) (T.approx_tensor_pow s B) := by
  have hIntersectSmallerClosed : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have hIntersectLargerClosed : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have hGroupedBoxOrProfile : T.approx_tensor_pow s B ≤ B := T.shift_le_self_of_nonneg s hs B hB
  have hShiftedLargerSubspaceLeSelf : T.approx_tensor_pow s B' ≤ B' := T.shift_le_self_of_nonneg s hs B' hB'
  have hTargetStepLe : T.approx_tensor_pow s B ≤ T.approx_tensor_pow s B' := (ClosedSubspaceSystem.shift_le_shift_iff_closed s hB hB').2 hBudgetSlack
  have hAggregateEquality : R ≤ T.approx_tensor_pow (-s) R := by
    have h := ClosedSubspaceSystem.shift_anti_closed (S := R) (show -s ≤ 0 by linarith) hR
    rwa [ClosedSubspaceSystem.shift_zero_closed hR] at h
  have hR' : T.approx_tensor_pow s (T.approx_tensor_pow (-s) R) = R := by
    rw [← ClosedSubspaceSystem.shift_add_closed s (-s) hR, add_neg_cancel, ClosedSubspaceSystem.shift_zero_closed hR]
  have sublatticeSetEquiv : R ⊓ T.approx_tensor_pow s B' = T.approx_tensor_pow s (T.approx_tensor_pow (-s) R ⊓ B') := by
    rw [ClosedSubspaceSystem.shift_inf_closed s (T.shift_mem_closed _ R hR) hB', hR']
  have hIntersectionComparison : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.rel_eq_rel_inf_right (R ⊓ B') B, inf_assoc, inf_eq_right.2 hBudgetSlack]
  have hComplementaryIdentity : T.rel (R ⊓ B) (R ⊓ T.approx_tensor_pow s B) = T.rel (R ⊓ B) (T.approx_tensor_pow s B) := by
    rw [← T.rel_eq_rel_inf_right (R ⊓ B) (T.approx_tensor_pow s B), inf_assoc, inf_eq_right.2 hGroupedBoxOrProfile]
  have hDerivedCompatibility : T.rel (R ⊓ B') (R ⊓ T.approx_tensor_pow s B') = T.rel (R ⊓ B') (T.approx_tensor_pow s B') := by
    rw [← T.rel_eq_rel_inf_right (R ⊓ B') (T.approx_tensor_pow s B'), inf_assoc, inf_eq_right.2 hShiftedLargerSubspaceLeSelf]
  have hFourthComparison : T.rel (R ⊓ T.approx_tensor_pow s B') (R ⊓ T.approx_tensor_pow s B) = T.rel (R ⊓ T.approx_tensor_pow s B') (T.approx_tensor_pow s B) := by
    rw [← T.rel_eq_rel_inf_right (R ⊓ T.approx_tensor_pow s B') (T.approx_tensor_pow s B), inf_assoc, inf_eq_right.2 hTargetStepLe]
  have hAuxiliaryInequality : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.approx_tensor_pow s B') (T.approx_tensor_pow s B) := by
    rw [sublatticeSetEquiv, ClosedSubspaceSystem.rel_shift_closed_eq s ((T.C ι).inf_mem (T.shift_mem_closed _ R hR) hB') hB]
    exact Shukta.RelativeRankTheory.rel_le_rel_of_left_le _ (inf_le_inf_right B' hAggregateEquality) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.approx_tensor_pow s B)
    (inf_le_inf_left R hGroupedBoxOrProfile) (inf_le_inf_left R hBudgetSlack)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.approx_tensor_pow s B') (C := R ⊓ T.approx_tensor_pow s B)
    (inf_le_inf_left R hTargetStepLe) (inf_le_inf_left R hShiftedLargerSubspaceLeSelf)
  rw [hIntersectionComparison, hComplementaryIdentity] at h1
  rw [hDerivedCompatibility, hFourthComparison] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.approx_tensor_pow s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.approx_tensor_pow s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Polynomial

theorem off_diagonal_node_product_eq_factorial (j m : ℕ) :
    ∏ l ∈ Finset.range (j + m + 1), (if l = j then (1 : ℤ) else (j : ℤ) - l) =
      (j.factorial : ℤ) * ((-1) ^ m * (m.factorial : ℤ)) := by
  rw [show j + m + 1 = j + (m + 1) by ring, Finset.prod_range_add, Finset.prod_range_succ']
  have h1 : ∏ x ∈ Finset.range j, (if x = j then (1 : ℤ) else (j : ℤ) - x) = (j.factorial : ℤ) := by
    rw [Finset.prod_congr rfl (g := fun x => (((j - 1 - x : ℕ) : ℤ) + 1))]
    · rw [Finset.prod_range_reflect (fun x => ((x : ℤ) + 1)) j]
      exact_mod_cast Finset.prod_range_add_one_eq_factorial j
    · intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [ite_eq_right (by omega)]
      push_cast [show x ≤ j - 1 by omega, show 1 ≤ j by omega]
      ring
  have h2 : ∏ x ∈ Finset.range m,
      (if j + (x + 1) = j then (1 : ℤ) else (j : ℤ) - ((j + (x + 1) : ℕ) : ℤ)) =
        (-1) ^ m * (m.factorial : ℤ) := by
    have hx : ∀ x ∈ Finset.range m,
        (if j + (x + 1) = j then (1 : ℤ) else (j : ℤ) - ((j + (x + 1) : ℕ) : ℤ)) =
          (-1 : ℤ) * ((x : ℤ) + 1) := by
      intro x _
      rw [ite_eq_right (by omega)]
      push_cast
      ring
    rw [Finset.prod_congr rfl hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast Finset.prod_range_add_one_eq_factorial m
  rw [h1, h2]
  simp

/-- The square progression evaluation matrix has an integral left inverse up to its common interpolation denominator. -/
theorem exists_integral_vandermonde_left_inv (v : ℤ) {P : ℕ} (hP : 0 < P) (J : ℕ) :
    ∃ L : Matrix (Fin J) (Fin J) ℤ, L * arithmeticProgressionEvalMatrix v P J J = ((vandermondeDenominator P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ) := by
  rcases J with _ | n
  · exact ⟨1, Subsingleton.elim _ _⟩
  classical
  let u : Fin (n + 1) → ℤ := fun l => v + (P : ℤ) * (l : ℕ)
  let q : Fin (n + 1) → ℤ[X] := fun j => ∏ l ∈ Finset.univ.erase j, (X - C (u l))
  let d : Fin (n + 1) → ℤ := fun j => (-1) ^ (n - (j : ℕ)) * ((n.choose j : ℕ) : ℤ)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => d j * (q j).coeff i
  have hc0 : ((vandermondeDenominator P (n + 1) : ℕ) : ℤ) ≠ 0 := by
    have : vandermondeDenominator P (n + 1) ≠ 0 := by
      unfold vandermondeDenominator
      exact mul_ne_zero (pow_ne_zero _ hP.ne') (Nat.factorial_ne_zero _)
    exact_mod_cast this
  suffices hVandermondeRightInverseIdentity : arithmeticProgressionEvalMatrix v P (n + 1) (n + 1) * M = ((vandermondeDenominator P (n + 1) : ℕ) : ℤ) • 1 by
    refine ⟨M, ?_⟩
    have hMatrixDetNeZero : M.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hVandermondeRightInverseIdentity
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h1
      exact pow_ne_zero _ hc0 h1.symm
    have key : (M * arithmeticProgressionEvalMatrix v P (n + 1) (n + 1) - ((vandermondeDenominator P (n + 1) : ℕ) : ℤ) • 1) * M = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hVandermondeRightInverseIdentity, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, sub_self]
    have hRelativeRankComparison := congrArg (fun X => X * M.adjugate) key
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.zero_mul, Matrix.mul_smul,
      Matrix.mul_one] at hRelativeRankComparison
    exact sub_eq_zero.mp ((smul_eq_zero.mp hRelativeRankComparison).resolve_left hMatrixDetNeZero)
  ext k j
  have hWitnessQuantitativeBound : (q j).natDegree < n + 1 := by
    refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun l _ => natDegree_X_sub_C_le (u l))) ?_
    simp [Finset.card_erase_of_mem]
  have hsum : ∑ i : Fin (n + 1), d j * (q j).coeff i * u k ^ (i : ℕ) = d j * (q j).eval (u k) := by
    rw [eval_eq_sum_range' hWitnessQuantitativeBound, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => d j * ((q j).coeff i * u k ^ i))]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have heval : (q j).eval (u k) = ∏ l ∈ Finset.univ.erase j, (u k - u l) := by
    simp [q, eval_prod]
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [M, Matrix.of_apply]
  change ∑ i : Fin (n + 1), u k ^ (i : ℕ) * (d j * (q j).coeff i) = _
  rw [show ∑ i : Fin (n + 1), u k ^ (i : ℕ) * (d j * (q j).coeff i) = ∑ i : Fin (n + 1), d j * (q j).coeff i * u k ^ (i : ℕ) from
    Finset.sum_congr rfl (fun i _ => by ring), hsum, heval]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, mul_one]
    have hfac : ∏ l ∈ Finset.univ.erase j, (u j - u l) =
        (P : ℤ) ^ n * ∏ l ∈ Finset.univ.erase j, ((j : ℕ) - ((l : ℕ) : ℤ)) := by
      have hx : ∀ l ∈ Finset.univ.erase j, u j - u l = (P : ℤ) * ((j : ℕ) - ((l : ℕ) : ℤ)) := by
        intro l _
        simp only [u]
        ring
      rw [Finset.prod_congr rfl hx,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have hProductEstimate : ∏ l ∈ Finset.univ.erase j, ((j : ℕ) - ((l : ℕ) : ℤ)) =
        ((j : ℕ).factorial : ℤ) * ((-1) ^ (n - (j : ℕ)) * ((n - (j : ℕ)).factorial : ℤ)) := by
      have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
      rw [← off_diagonal_node_product_eq_factorial, show (j : ℕ) + (n - (j : ℕ)) + 1 = n + 1 by omega,
        ← Fin.prod_univ_eq_prod_range (fun l => if l = (j : ℕ) then (1 : ℤ) else (j : ℕ) - (l : ℤ)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, one_mul]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      rw [ite_eq_right]
      intro h
      exact (Finset.mem_erase.mp hl).1 (Fin.ext h)
    rw [hfac, hProductEstimate]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
    have hc : ((n.choose j : ℕ) : ℤ) * ((j : ℕ).factorial : ℤ) * ((n - (j : ℕ)).factorial : ℤ) =
        (n.factorial : ℤ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hs : ((-1 : ℤ) ^ (n - (j : ℕ))) * (-1) ^ (n - (j : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    simp only [d, vandermondeDenominator, Nat.add_sub_cancel]
    push_cast
    linear_combination ((P : ℤ) ^ n * (n.choose j : ℤ) * ((j : ℕ).factorial : ℤ) *
      ((n - (j : ℕ)).factorial : ℤ)) * hs + (P : ℤ) ^ n * hc
  · rw [ite_eq_right (Ne.symm hjk), mul_zero]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := k) ?_ (sub_self _))
    exact Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ _⟩

/-- The interpolation denominator has p-adic valuation at most twice the number of nodes, with valuation zero for one node. -/
theorem padic_val_vandermonde_denom_le {P : ℕ} (hP : P.Prime) (J : ℕ) :
    padicValNat P (vandermondeDenominator P J) ≤ 2 * J ∧ padicValNat P (vandermondeDenominator P 1) = 0 := by
  have := Fact.mk hP
  refine ⟨?_, by simp [vandermondeDenominator]⟩
  have hfac : padicValNat P (J - 1).factorial ≤ J - 1 := by
    have h := sub_one_mul_padicValNat_factorial (p := P) (J - 1)
    have h2 : 1 ≤ P - 1 := by have := hP.two_le; omega
    have h3 : (P - 1) * padicValNat P (J - 1).factorial ≤ J - 1 := by rw [h]; omega
    nlinarith
  unfold vandermondeDenominator
  rw [padicValNat.mul (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _), padicValNat.prime_pow]
  omega

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem eval_matrix_pullback_le_node_pullback {T : ClosedSubspaceSystem} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).pullbackTensorValuation (arithmeticProgressionEvalMatrix v P J N) ≤ U.pullbackTensorValuation (homogeneousEvaluationMatrix ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro x hx
  rw [SubspaceSystem.Sub.mem_subspace_pullback, SubspaceSystem.Sub.mem_subspace_coordinate_power] at hx
  rw [SubspaceSystem.Sub.mem_subspace_pullback]
  convert hx j using 1
  funext _
  simp [generated_subspace_action_apply, homogeneousEvaluationMatrix, arithmeticProgressionEvalMatrix]

/-- The nodewise pullback bounds combine into a bound in the pullback under the full evaluation matrix. -/
theorem le_eval_pullback_of_le_each_node {T : ClosedSubspaceSystem} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.pullbackTensorValuation (homogeneousEvaluationMatrix ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).pullbackTensorValuation (arithmeticProgressionEvalMatrix v P J N) := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro x hx
  rw [SubspaceSystem.Sub.mem_subspace_pullback, SubspaceSystem.Sub.mem_subspace_coordinate_power]
  intro j
  have hj := (SubspaceSystem.Sub.subspace_le_iff_coe_le.mp (h j)) hx
  rw [SubspaceSystem.Sub.mem_subspace_pullback] at hj
  convert hj using 1
  funext _
  simp [generated_subspace_action_apply, homogeneousEvaluationMatrix, arithmeticProgressionEvalMatrix]

theorem rel_finset_inf_le_sum_rel {T : ClosedSubspaceSystem} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.rel_eq_rel_inf_right A ⊤, inf_top_eq, Shukta.RelativeRankTheory.rel_same_eq_zero]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          Shukta.RelativeRankTheory.rel_triangle_bound _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.rel_eq_rel_inf_right]
          · have h := Shukta.RelativeRankTheory.rel_inf_inf_le _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem shift_sq_mul_rel_le_dist_sq {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (hBranchBudgetLe : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.approx_tensor_pow s n).pullbackTensorValuation e) :
    T.rel (Γ.map e) (T.approx_tensor_pow s n) + T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation e) ≤ T.rel (Γ.map e) (T.approx_tensor_pow (2 * s) n) := by
  have hFiniteRestrictedSum : n ∈ T.C Unit := T.lattice_le_closed Unit hn
  have hle : T.approx_tensor_pow (2 * s) n ≤ T.approx_tensor_pow s n := ClosedSubspaceSystem.shift_anti_closed (by linarith) hFiniteRestrictedSum
  have hAdditivityLaw := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.approx_tensor_pow s n) (C := Γ.map e ⊓ T.approx_tensor_pow (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have hIntersectionComparison : T.rel (Γ.map e ⊓ T.approx_tensor_pow s n) (Γ.map e ⊓ T.approx_tensor_pow (2 * s) n) =
      T.rel (Γ.map e ⊓ T.approx_tensor_pow s n) (T.approx_tensor_pow (2 * s) n) := by
    rw [← T.rel_eq_rel_inf_right (Γ.map e ⊓ T.approx_tensor_pow s n) (T.approx_tensor_pow (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.rel_eq_rel_inf_right, T.rel_eq_rel_inf_right, hIntersectionComparison] at hAdditivityLaw
  rw [hAdditivityLaw, ← Shukta.RelativeRankTheory.rel_matrix_map_eq_comap]
  gcongr
  exact Shukta.RelativeRankTheory.rel_le_rel_of_left_le _ (le_inf (SubspaceSystem.Sub.subspace_map_mono e hBranchBudgetLe) (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.2 he)) _

/-- Over the progression, the sum of evaluation defect increments when the shift doubles is at most the shift times the rank defect. -/
theorem sum_eval_defect_doubling_le {P : ℕ} (hP : P.Prime) (hAdmissibleFactors : T.IsPadicScalingAt P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (G : PolynomialFiberRankData M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (vandermondeDenominator P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (matrixDefectLogSum b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - matrixDefectLogSum b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (vandermondeDenominator P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have hFiniteRestrictedSum : n ∈ T.C Unit := T.lattice_le_closed Unit hn
  have hNodePowerClosed : n.pow (Fin J) ∈ T.C (Fin J) := ClosedSubspaceSystem.coordinate_power_mem_system hFiniteRestrictedSum
  have hNodePowerIsLattice : n.pow (Fin J) ∈ T.L (Fin J) := ClosedSubspaceSystem.pow_mem_lattice_of_mem hn
  set Γ := restrictToDigitInterval b n E (G.S (k + J)) with hRestrictedCoeffSpaceDef
  have hΓ : Γ ∈ T.C (Fin (k + J)) := inf_shift_o_pow_mem_L b hn _
  have hRestrictedCoeffSpaceLePower : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := arithmeticProgressionEvalMatrix v P J J with hAuxiliaryConstructionDef
  set reducedVandermonde := monicRemainderMatrix (finiteNodeMultiplicityProduct v P J) J (k + J) with hRemainderMatrixDef
  have hDigitInputVectorUniform : arithmeticProgressionEvalMatrix v P J (k + J) = V * reducedVandermonde := eval_matrix_eq_vandermonde_mul_rem v P J k
  set Ps := T.approx_tensor_pow s (n.pow (Fin J)) with hShiftedNodeLatticeDef
  set hRemainingCoordinateBounds := T.approx_tensor_pow (2 * s) (n.pow (Fin J)) with hDoubleShiftNodeLatticeDef
  have hShiftedNodePowerClosed : Ps ∈ T.C (Fin J) := T.shift_mem_closed _ _ hNodePowerClosed
  have hDoubleShiftNodePowerClosed : hRemainingCoordinateBounds ∈ T.C (Fin J) := T.shift_mem_closed _ _ hNodePowerClosed
  have hShiftedNodePowerEqPowerShift : Ps = (T.approx_tensor_pow s n).pow (Fin J) := ClosedSubspaceSystem.shift_pow_closed s hFiniteRestrictedSum
  have hDoubleShiftCommutesWithPower : hRemainingCoordinateBounds = (T.approx_tensor_pow (2 * s) n).pow (Fin J) := ClosedSubspaceSystem.shift_pow_closed (2 * s) hFiniteRestrictedSum
  set Γ' := Γ ⊓ Ps.pullbackTensorValuation (arithmeticProgressionEvalMatrix v P J (k + J)) with hEvalConstrainedSpaceDef
  set R := Γ.map reducedVandermonde with hCutoffDefinition
  have hR : R ∈ T.C (Fin J) := T.map_mem_closed reducedVandermonde Γ hΓ
  have hStructuralCompatibility : R ≤ n.pow (Fin J) := (SubspaceSystem.Sub.subspace_map_mono reducedVandermonde hRestrictedCoeffSpaceLePower).trans (SubspaceSystem.Sub.matrix_map_pow_le reducedVandermonde n)
  set B := n.pow (Fin J) ⊓ Ps.pullbackTensorValuation V with hFirstTermDef
  have hB : B ∈ T.C (Fin J) := T.inf_comap_mem_closed V _ hNodePowerClosed Ps hShiftedNodePowerClosed
  have hIntersectSmallerClosed : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have hShiftedNodePowerLeIntersection : Ps ≤ B := le_inf (T.shift_le_self_of_nonneg s hs _ hNodePowerClosed)
    (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 (by rw [hShiftedNodePowerEqPowerShift]; exact SubspaceSystem.Sub.matrix_map_pow_le V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (Shukta.ShiftedRankCalculus.relative_rank_ne_top hNodePowerClosed (ClosedSubspaceSystem.shift_mem_lattice s hNodePowerIsLattice)) ?_
    exact Shukta.RelativeRankTheory.rel_le_of_le_of_ge _ inf_le_right hShiftedNodePowerLeIntersection
  set X := (R ⊓ B) ⊓ hRemainingCoordinateBounds.pullbackTensorValuation V with hGrowthVariableDef
  have hXC : X ∈ T.C (Fin J) := T.inf_comap_mem_closed V _ hIntersectSmallerClosed hRemainingCoordinateBounds hDoubleShiftNodePowerClosed
  have hConstrainedImageLeShiftedPower : X ≤ Ps := by
    obtain ⟨L, hL⟩ := exists_integral_vandermonde_left_inv v hP.pos J
    have hc : ((vandermondeDenominator P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((vandermondeDenominator P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ hRemainingCoordinateBounds := by
      rw [← hL, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
      refine (SubspaceSystem.Sub.subspace_map_mono L (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.2 inf_le_right)).trans ?_
      rw [hDoubleShiftCommutesWithPower]
      exact SubspaceSystem.Sub.matrix_map_pow_le L _
    rw [hAdmissibleFactors X hXC _ hc] at h1
    have statusFlagWeight : padicValInt P ((vandermondeDenominator P J : ℕ) : ℤ) = padicValNat P (vandermondeDenominator P J) :=
      padicValInt.of_nat
    rw [statusFlagWeight] at h1
    have e2 : hRemainingCoordinateBounds = T.approx_tensor_pow (padicValNat P (vandermondeDenominator P J) : ℝ)
        (T.approx_tensor_pow (2 * s - padicValNat P (vandermondeDenominator P J)) (n.pow (Fin J))) := by
      rw [hDoubleShiftNodeLatticeDef, ← ClosedSubspaceSystem.shift_add_closed _ _ hNodePowerClosed]
      congr 1
      ring
    rw [e2, ClosedSubspaceSystem.shift_le_shift_iff_closed _ hXC (T.shift_mem_closed _ _ hNodePowerClosed)] at h1
    exact h1.trans (ClosedSubspaceSystem.shift_anti_closed (by linarith) hNodePowerClosed)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => homogeneousEvaluationMatrix ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with hRemainderImageDef
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j)) := by
    have hActionCompatibility : Γ'.map reducedVandermonde = R ⊓ B := by
      rw [hEvalConstrainedSpaceDef, hDigitInputVectorUniform, ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, SubspaceSystem.Sub.subspace_inf_pullback_map, hFirstTermDef, ← inf_assoc, inf_eq_left.2 hStructuralCompatibility]
    have hShiftedIntersectionFormula : T.approx_tensor_pow s B = Ps ⊓ hRemainingCoordinateBounds.pullbackTensorValuation V := by
      rw [hFirstTermDef, ClosedSubspaceSystem.shift_inf_comap_closed s V hNodePowerClosed hShiftedNodePowerClosed, hShiftedNodeLatticeDef, hDoubleShiftNodeLatticeDef, ← ClosedSubspaceSystem.shift_add_closed _ _ hNodePowerClosed, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.approx_tensor_pow s (n.pow (Fin J))) := by rw [inf_eq_left.2 hStructuralCompatibility]
      _ ≤ T.rel (R ⊓ B) (T.approx_tensor_pow s B) := rel_inf_shift_antitone_of_finite hR hB hNodePowerClosed inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (hRemainingCoordinateBounds.pullbackTensorValuation V) := by
          refine Shukta.RelativeRankTheory.rel_eq_of_inf_eq _ ?_
          rw [hShiftedIntersectionFormula]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf hConstrainedImageLeShiftedPower inf_le_right))
      _ = T.rel Γ' ((hRemainingCoordinateBounds.pullbackTensorValuation V).pullbackTensorValuation reducedVandermonde) := by rw [← hActionCompatibility, Shukta.RelativeRankTheory.rel_matrix_map_eq_comap]
      _ = T.rel Γ' (hRemainingCoordinateBounds.pullbackTensorValuation (arithmeticProgressionEvalMatrix v P J (k + J))) := by rw [SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, hDigitInputVectorUniform]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j)) := by
          refine Shukta.RelativeRankTheory.rel_le_rel_of_right_ge _ _ ?_
          rw [hDoubleShiftCommutesWithPower]
          exact le_eval_pullback_of_le_each_node _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j)) := rel_finset_inf_le_sum_rel _ _ _
  have hPrimaryStepRepresentation : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.approx_tensor_pow s n) + T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.approx_tensor_pow (2 * s) n) := fun j =>
    shift_sq_mul_rel_le_dist_sq hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [hShiftedNodePowerEqPowerShift]; exact eval_matrix_pullback_le_node_pullback _ v P J (k + J) j))
  have hNodeEvalRelativeRanksFinite : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.approx_tensor_pow t n) ≠ ⊤ := fun j t =>
    Shukta.ShiftedRankCalculus.relative_rank_ne_top (T.map_mem_closed _ _ hΓ) (ClosedSubspaceSystem.shift_mem_lattice t hn)
  have hNodeKernelRelativeRanksFinite : ∀ j : Fin J, T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (hNodeEvalRelativeRanksFinite j (2 * s)) (le_trans le_add_self (hPrimaryStepRepresentation j))
  have hRealMeasureMass : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.approx_tensor_pow s n)).toReal +
      (T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.approx_tensor_pow (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (hNodeEvalRelativeRanksFinite j s) (hNodeKernelRelativeRanksFinite j)]
    exact ENNReal.toReal_mono (hNodeEvalRelativeRanksFinite j _) (hPrimaryStepRepresentation j)
  have hSumMinBound : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hNodeKernelRelativeRanksFinite j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => hNodeKernelRelativeRanksFinite j)) hsum
  have hRemainderImageRelLowerBound := rem_image_rel_ge_rank_sub_defect b hE hn hon hLatticeLeShiftedBase G v hP.pos J k hs
  have hPointwiseRewrite : ∀ j : Fin J, matrixDefectLogSum b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - matrixDefectLogSum b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j))).toReal := by
    intro j
    have h := hRealMeasureMass j
    simp only [matrixDefectLogSum, lam]
    rw [← hRestrictedCoeffSpaceDef]
    change _ - (T.rel (Γ.map (ev j)) (T.approx_tensor_pow (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.approx_tensor_pow s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (matrixDefectLogSum b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - matrixDefectLogSum b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j))).toReal) := Finset.sum_le_sum fun j _ => hPointwiseRewrite j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.approx_tensor_pow (2 * s) n).pullbackTensorValuation (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := hRemainderImageRelLowerBound
        nlinarith

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem} (b : IntegralSubspaceLift M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem single_node_rem_matrix_eq_eval (u : ℤ) (P N : ℕ) :
    monicRemainderMatrix (finiteNodeMultiplicityProduct u P 1) 1 N = reindexMatrix ℤ (fun _ : Fin 1 => ()) * homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : finiteNodeMultiplicityProduct u P 1 = Polynomial.X - Polynomial.C u := by
    simp [finiteNodeMultiplicityProduct]
  have hr : (r : ℕ) = 0 := by omega
  simp only [monicRemainderMatrix, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, reindexMatrix, homogeneousEvaluationMatrix]

theorem lattice_pow_fin_one_eq_reindex (n : T.Sub Unit) : n.pow (Fin 1) = n.map (reindexMatrix ℤ (fun _ : Fin 1 => ())) := by
  have hEF : reindexMatrix ℤ (fun _ : Fin 1 => ()) * reindexMatrix ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, reindexMatrix]
  have hFE : reindexMatrix ℤ (fun _ : Unit => (0 : Fin 1)) * reindexMatrix ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, reindexMatrix]
  rw [SubspaceSystem.Sub.subspace_map_eq_pullback_inverse hEF hFE, SubspaceSystem.Sub.subspace_pow_eq_inf_pullbacks]
  simp

/-- The evaluation defect at shift two is at most twice the rank defect for a coefficient space of positive length. -/
theorem eval_defect_shift_two_le {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (G : PolynomialFiberRankData M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    matrixDefectLogSum b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hRemainderImageRelLowerBound := rem_image_rel_ge_rank_sub_defect b hE hn hon hLatticeLeShiftedBase G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.lattice_le_closed Unit hn
  have hFE : reindexMatrix ℤ (fun _ : Unit => (0 : Fin 1)) * reindexMatrix ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, reindexMatrix]
  have hConstructionWitness : lam b n E G (k + 1) u 2 =
      (T.rel ((restrictToDigitInterval b n E (G.S (k + 1))).map (monicRemainderMatrix (finiteNodeMultiplicityProduct u P 1) 1 (k + 1)))
        (T.approx_tensor_pow 2 (n.pow (Fin 1)))).toReal := by
    rw [single_node_rem_matrix_eq_eval, ← SubspaceSystem.Sub.subspace_map_map_eq_mul, lattice_pow_fin_one_eq_reindex, ClosedSubspaceSystem.shift_map_closed 2 _ hC,
      rel_matrix_map_of_left_inverse _ _ hFE]
    rfl
  unfold matrixDefectLogSum
  rw [hConstructionWitness]
  push_cast at hRemainderImageRelLowerBound
  linarith

theorem sum_range_mul_eq_sum_blocks (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

/-- The sum of the evaluation defect increments at one dyadic step is bounded by the progression size times twice the rank defect. -/
theorem sum_dyadic_eval_defect_increment_le {P : ℕ} (hP : P.Prime) (hAdmissibleFactors : T.IsPadicScalingAt P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (G : PolynomialFiberRankData M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (hIndexLtGridTop : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (matrixDefectLogSum b n E G N (v + P * j) (2 ^ (i + 1)) - matrixDefectLogSum b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, shift_scale_tendsto_atTop⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [shift_scale_tendsto_atTop, ← pow_add]; congr 1; omega
  have hNewRowCountBound : J ≤ N := shift_scale_tendsto_atTop ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have hIndexPowerRelation : 2 * J = 2 ^ i := by
    rw [shift_scale_tendsto_atTop, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (vandermondeDenominator P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (padic_val_vandermonde_denom_le hP J).1
    have h2 : padicValNat P (vandermondeDenominator P J) ≤ 2 ^ i := hIndexPowerRelation ▸ h1
    exact_mod_cast h2
  rw [hsplit, sum_range_mul_eq_sum_blocks]
  have hPlacedEqualityTensorValuation : ∀ m : ℕ, ∑ r : Fin J,
      (matrixDefectLogSum b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        matrixDefectLogSum b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := sum_eval_defect_doubling_le b hP hAdmissibleFactors hE hn hon hLatticeLeShiftedBase G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel hNewRowCountBound] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have hPointwiseRewrite : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [hPointwiseRewrite, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => hPlacedEqualityTensorValuation m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hIndexLtGridTop]

/-- Bounds the total evaluation defect at the terminal dyadic shift across a progression by the number of nodes times the explicit rank-defect bound. -/
theorem sum_dyadic_eval_defect_le {P : ℕ} (hP : P.Prime) (hAdmissibleFactors : T.IsPadicScalingAt P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hLatticeLeShiftedBase : n ≤ T.approx_tensor_pow (-E) T.o) (G : PolynomialFiberRankData M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), matrixDefectLogSum b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), matrixDefectLogSum b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using eval_defect_shift_two_le b hP.pos hE hn hon hLatticeLeShiftedBase G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := sum_dyadic_eval_defect_increment_le b hP hAdmissibleFactors hE hn hon hLatticeLeShiftedBase G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), matrixDefectLogSum b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), matrixDefectLogSum b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (matrixDefectLogSum b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - matrixDefectLogSum b n E G N (v + P * j) (2 ^ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have := ih (by omega)
      push_cast
      linarith
  have hK2 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := key K le_rfl
  rw [hK2] at this
  linarith

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} {T : ClosedSubspaceSystem}

/-- The sum of fiber degrees along one progression is bounded by the sum along another progression of the same length plus the explicit defect. -/
theorem sum_fiber_degrees_progression_le (b : IntegralSubspaceLift M T) (G : PolynomialFiberRankData M) {P : ℕ} (hP : P.Prime) (hAdmissibleFactors : T.IsPadicScalingAt P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.IsBoundedByBaseShifts x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.latticeDegree (b.localSubspaceOrderHom (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.latticeDegree (b.localSubspaceOrderHom (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have hBaseIsLattice : T.o ∈ T.L Unit := by
    have := T.base_pow_mem_lattice Unit
    rwa [ClosedSubspaceSystem.subspace_pow_unit_eq] at this
  have hBaseMemC : T.o ∈ T.C Unit := T.lattice_le_closed Unit hBaseIsLattice
  have hxC : x ∈ T.C Unit := T.lattice_le_closed Unit hx
  have hLatBound : T.approx_tensor_pow (-φ) x ∈ T.L Unit := ClosedSubspaceSystem.shift_mem_lattice _ hx
  have hon : T.o ≤ T.approx_tensor_pow (-φ) x := by
    have h1 : T.approx_tensor_pow (-φ) (T.approx_tensor_pow φ T.o) ≤ T.approx_tensor_pow (-φ) x :=
      (ClosedSubspaceSystem.shift_le_shift_iff_closed (-φ) (T.shift_mem_closed _ _ hBaseMemC) hxC).2 hxb.1
    rwa [← ClosedSubspaceSystem.shift_add_closed _ _ hBaseMemC, neg_add_cancel, ClosedSubspaceSystem.shift_zero_closed hBaseMemC] at h1
  have hLatticeLeShiftedBase : T.approx_tensor_pow (-φ) x ≤ T.approx_tensor_pow (-(2 ^ (K + 1))) T.o := by
    have h2 : T.approx_tensor_pow (-φ) x ≤ T.approx_tensor_pow (-φ) (T.approx_tensor_pow (-φ) T.o) :=
      (ClosedSubspaceSystem.shift_le_shift_iff_closed (-φ) hxC (T.shift_mem_closed _ _ hBaseMemC)).2 hxb.2
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ hBaseMemC] at h2
    exact h2.trans (ClosedSubspaceSystem.shift_anti_closed (by linarith) hBaseMemC)
  have hPairEq : T.o ≤ T.approx_tensor_pow (-(2 ^ (K + 1))) T.o := by
    have h3 := ClosedSubspaceSystem.shift_anti_closed (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) hBaseMemC
    rwa [ClosedSubspaceSystem.shift_zero_closed hBaseMemC] at h3
  have key : ∀ j : ℕ, T.latticeDegree (b.localSubspaceOrderHom (G.fib (v₀ + P * j))) x ≤
      T.latticeDegree (b.localSubspaceOrderHom (G.fib (v₁ + P * j))) x +
        matrixDefectLogSum b (T.approx_tensor_pow (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        matrixDefectLogSum b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (fiber_degree_between_rank_increments b hE hLatBound hon hLatticeLeShiftedBase G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (fiber_degree_between_rank_increments b hE hLatBound hon hLatticeLeShiftedBase G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := ClosedSubspaceSystem.lattice_degree_shift_lattice_add (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := ClosedSubspaceSystem.lattice_degree_shift_lattice_add (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.rank_evaluation_fiber_eq_asymptotic] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := sum_dyadic_eval_defect_le b hP hAdmissibleFactors hE hLatBound hon hLatticeLeShiftedBase G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := sum_dyadic_eval_defect_le b hP hAdmissibleFactors hE hBaseIsLattice le_rfl hPairEq G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

/-- Returns the coefficients of the quotient when a polynomial is divided by the linear factor for the selected node. -/
def linearFactorQuotientMatrix {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
/-- Sends a coefficient vector to the constant polynomial given by its evaluation at the specified node. -/
def evaluationProjectionMatrix {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

/-- The linear-factor multiplication and quotient matrices, together with the evaluation projection, give the identity matrix. -/
theorem linear_factor_division_matrix_identity {A : Type} [CommRing A] (a : A) (N : ℕ) :
    linearPolynomialMulMatrix (1 : A) (-a) N * linearFactorQuotientMatrix a N + evaluationProjectionMatrix a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, linearPolynomialMulMatrix, linearFactorQuotientMatrix, evaluationProjectionMatrix, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem evaluation_matrix_mul_linear_matrix {A : Type} [CommRing A] (a : A) (N : ℕ) :
    homogeneousEvaluationMatrix (a, 1) (N + 1) * linearPolynomialMulMatrix (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, linearPolynomialMulMatrix, homogeneousEvaluationMatrix, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem projection_action_eq_zero_of_eval_zero {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : generated_subspace_action W (homogeneousEvaluationMatrix (a, 1) (N + 1)) x = 0) : generated_subspace_action W (evaluationProjectionMatrix a N) x = 0 := by
  funext i
  rw [generated_subspace_action_apply, Pi.zero_apply]
  have h := congrFun hx ()
  rw [generated_subspace_action_apply, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [evaluationProjectionMatrix, homogeneousEvaluationMatrix, hi] using h
  · simp [evaluationProjectionMatrix, hi]

theorem cast_int_binary_eval_matrix {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    castIntMatrix 𝔽 (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N) = homogeneousEvaluationMatrix ((u : 𝔽), 1) N := by
  ext _ i
  simp [castIntMatrix, homogeneousEvaluationMatrix]

theorem cast_int_linear_mul_matrix {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    castIntMatrix 𝔽 (linearPolynomialMulMatrix (1 : ℤ) (-u) N) = linearPolynomialMulMatrix (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [castIntMatrix, linearPolynomialMulMatrix, Matrix.map_apply]
  split_ifs <;> simp

theorem coeff_rank_increment_le_fiber_rank {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (𝔟 : SaturatedGradedFamily M) (N : ℕ) :
    RankedSubspaceSystem.subspaceRank (𝔟.b (N + 1)) - RankedSubspaceSystem.subspaceRank (𝔟.b N) ≤ 𝔟.endomorphismRank := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => RankedSubspaceSystem.subspaceRank (𝔟.b (e + 1)) - RankedSubspaceSystem.subspaceRank (𝔟.b e) := by
    intro m n hmn
    simp only [← SaturatedGradedFamily.rank_evaluation_step_eq_rank_increment 𝔟 hp]
    exact RankedSubspaceSystem.strictMono_subspace_rank.monotone (SaturatedGradedFamily.evaluation_images_monotone 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.tendsto_rank_increment_to_asymptotic N

theorem zero_coeff_space_rank_le_zero {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (𝔟 : SaturatedGradedFamily M) : RankedSubspaceSystem.subspaceRank (𝔟.b 0) ≤ 0 := by
  have h := RankedSubspaceSystem.strictMono_subspace_rank.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank] at h
  simpa using h

theorem coeff_rank_le_linear {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (𝔟 : SaturatedGradedFamily M) (N : ℕ) :
    RankedSubspaceSystem.subspaceRank (𝔟.b N) ≤ N * 𝔟.endomorphismRank := by
  induction N with
  | zero => simpa using zero_coeff_space_rank_le_zero 𝔟
  | succ n ih =>
    have h := coeff_rank_increment_le_fiber_rank 𝔟 n
    push_cast
    linarith

theorem coeff_rank_ge_linear_sub_defect {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) (N : ℕ) :
    N * 𝔟.endomorphismRank - 𝔟.degreeDefect ≤ RankedSubspaceSystem.subspaceRank (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (𝔟.b N) ≤ 𝔟.degreeDefect := le_ciSup h N
  linarith

/-- The intersection of the successor coefficient space with the evaluation kernel is the linear-factor image of the predecessor space. -/
theorem coeff_space_eval_kernel_eq_factor_image {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (𝔟 : SaturatedGradedFamily M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).pullbackTensorValuation (castIntMatrix 𝔽 (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (castIntMatrix 𝔽 (linearPolynomialMulMatrix (1 : ℤ) (-u) N)) := by
  rw [cast_int_binary_eval_matrix, cast_int_linear_mul_matrix]
  apply le_antisymm
  · rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).pullbackTensorValuation (homogeneousEvaluationMatrix ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← SubspaceSystem.Sub.coe_subspace_inf]
      exact hx
    obtain ⟨hxS, hMemEvaluationKernel⟩ := Submodule.mem_inf.mp hx2
    have hxe := SubspaceSystem.Sub.mem_subspace_pullback.mp hMemEvaluationKernel
    rw [SubspaceSystem.Sub.coe_subspace_bot, Submodule.mem_bot] at hxe
    have hContractionStep := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : generated_subspace_action M.W (linearPolynomialMulMatrix (1 : 𝔽) (-(u : 𝔽)) N * linearFactorQuotientMatrix (u : 𝔽) N + evaluationProjectionMatrix (u : 𝔽) N) x = x := by
      rw [linear_factor_division_matrix_identity]
      simp
    rw [generated_subspace_action_add, LinearMap.add_apply, projection_action_eq_zero_of_eval_zero _ _ x hxe, add_zero, ← generated_action_apply_apply_eq_mul] at key
    refine SubspaceSystem.Sub.mem_subspace_map.mpr ⟨_, ?_, key⟩
    rw [← hContractionStep]
    refine SubspaceSystem.Sub.mem_subspace_pullback.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, evaluation_matrix_mul_linear_matrix, SubspaceSystem.Sub.subspace_pullback_zero]
    exact le_top

theorem eval_image_le_polynomial_fiber {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (𝔟 : SaturatedGradedFamily M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (castIntMatrix 𝔽 (homogeneousEvaluationMatrix ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.evaluationFiber ((u : 𝔽), 1) := by
  rw [cast_int_binary_eval_matrix]
  exact le_iSup (fun e => (𝔟.b e).map (homogeneousEvaluationMatrix ((u : 𝔽), 1) e)) N

/-- A bounded rank defect for the polynomial construction yields coefficient and evaluation fiber data satisfying the uniform rank identities. -/
theorem exists_polynomial_fiber_rank_data {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    ∃ G : PolynomialFiberRankData M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.evaluationFiber ((u : 𝔽), 1)) ∧ G.rk = 𝔟.endomorphismRank ∧ G.dg = 𝔟.degreeDefect :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.evaluationFiber ((u : 𝔽), 1)
     rk := 𝔟.endomorphismRank
     dg := 𝔟.degreeDefect
     level_rank_le_mul_asymptotic_rank := coeff_rank_le_linear 𝔟
     rank_lower_bound_by_defect := coeff_rank_ge_linear_sub_defect 𝔟 h
     succ_rank_sub_rank_le := coeff_rank_increment_le_fiber_rank 𝔟
     eval_kernel_eq_linear_factor_image := coeff_space_eval_kernel_eq_factor_image 𝔟
     eventually_forall_nat_le := eval_image_le_polynomial_fiber 𝔟
     rank_evaluation_fiber_eq_asymptotic := fun _ => SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem algebra_map_int_matrix_eq_cast {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (toshiftedReference t : Matrix κ ι O) : Matrix κ ι 𝔽) = castIntMatrix 𝔽 t := by
  ext i j
  simp [toF, toshiftedReference, castIntMatrix]

/-- A prime-local subspace system supplies an integral lift that agrees with its local subspace order homomorphism. -/
theorem exists_integral_subspace_lift_of_place {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : RankedSubspaceSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : ShuktaAnalysis.Field.PrimeLocalScalarExtension 𝔽 O M P 𝔓) :
    ∃ ib : IntegralSubspaceLift M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.localSubspaceOrderHom S = B.localSubspaceOrderHom S := by
  refine ⟨{ localSubspaceOrderHom := B.localSubspaceOrderHom, pure := B.local_image_pure_and_rank_eq, bot := ?_, degree_direct_sum_of_generated := B.localization_preserves_direct_sum, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.local_image_pure_and_rank_eq (⊥ : M.Sub ι)
    rw [RankedSubspaceSystem.subspace_rank_bot] at h
    exact (ClosedSubspaceSystem.IsSaturatedSubspace.saturated_eq_of_le_of_rank_le ClosedSubspaceSystem.isSaturated_bot_and_rank_zero.1 h.1 bot_le (by rw [h.2, ClosedSubspaceSystem.isSaturated_bot_and_rank_zero.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.localization_inf_comap (toshiftedReference t) S S'
    rw [algebra_map_int_matrix_eq_cast, B.iso_preserves_int_comap, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.local_matrix_image_le (toshiftedReference t) S
    rw [algebra_map_int_matrix_eq_cast, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field.EvenOddDecomposition
open Shukta Shukta.PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}

/-- The place pairing sum on one integer progression is at most that on another progression plus the explicit degree-defect term. -/
theorem sum_place_pairing_progression_le (v : FiltrationLift (M.Sub Unit)) (ib : IntegralSubspaceLift M v.T)
    (hib : ∀ S : M.Sub Unit, ib.localSubspaceOrderHom S = v.localSubspaceOrderHom S) {P : ℕ} (hP : P.Prime) (hAdmissibleFactors : v.T.IsPadicScalingAt P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toShiftedLatticeSystem.X) (hx : v.integerMatrixDegreeDefect x = 0) {φ : ℝ} (hxb : v.T.IsBoundedByBaseShifts x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : FiniteGradedFamilyFiltration M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.evaluationFiber (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.evaluationFiber (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.degreeDefect) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have hComponentIdentity : v.T.toShiftedLatticeSystem.integerMatrixDegreeDefect x.pt.1 = 0 := hx
  have hPrimaryStepRepresentation : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.evaluationFiber p).step a = (h.step a).evaluationFiber p := fun p a =>
    IsValuedFiltration.filtration_action_step2 _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.evaluationFiber p).step).Finite := fun p =>
    (h.fin.image fun B => B.evaluationFiber p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (hPrimaryStepRepresentation p a).symm⟩)
  have hNonnegOrNonzero : v.T.latticeDegree (v.localSubspaceOrderHom ⊥) x.pt.1 = 0 := by
    rw [FiltrationLift.local_subspace_map_bot]
    exact ClosedSubspaceSystem.lattice_degree_bot hxL
  have hCostLeHiTPow : v.T.latticeDegree (v.localSubspaceOrderHom ⊤) x.pt.1 = 0 := by
    rw [FiltrationLift.local_subspace_map_top]
    have h4 := ClosedSubspaceSystem.lattice_degree_base_pow (ι := Unit) hxL
    rw [ClosedSubspaceSystem.subspace_pow_unit_eq] at h4
    rw [h4, hComponentIdentity]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.latticeDegree (v.localSubspaceOrderHom ((h.evaluationFiber p).step a)) x.pt.1 :=
    fun p => by
      have h5 := FiltrationDegreeTheory.integrable_centered_degree_finite_range (f := fun S => v.T.latticeDegree (v.localSubspaceOrderHom S) x.pt.1) hNonnegOrNonzero (hfin p)
      simpa [hCostLeHiTPow] using h5
  have hLocalPairingIntegral : ∀ p : 𝔽 × 𝔽, v.b (h.evaluationFiber p) x = ∫ a, v.T.latticeDegree (v.localSubspaceOrderHom ((h.evaluationFiber p).step a)) x.pt.1 := fun p =>
    v.busemann_eq_integral_on_degree_zero _ (hfin p) x hx
  have hPointwiseRewrite : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.latticeDegree (v.localSubspaceOrderHom ((h.evaluationFiber (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.latticeDegree (v.localSubspaceOrderHom ((h.evaluationFiber (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).degreeDefect := by
    intro a
    obtain ⟨G, -, hGf, -, hOriginalTagsValid⟩ := exists_polynomial_fiber_rank_data (h.step a) (h.deg a)
    have hTerminalRelation := sum_fiber_degrees_progression_le ib G hP hAdmissibleFactors hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, hOriginalTagsValid] at hTerminalRelation
    simp only [hPrimaryStepRepresentation]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).degreeDefect) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).degreeDefect := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (PolynomialFiltrations.FractionalDegreeApproximation.integrable_finite_filtration_degree h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => hPointwiseRewrite a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.evaluationFiber (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.latticeDegree (v.localSubspaceOrderHom ((h.evaluationFiber (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => hLocalPairingIntegral _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.evaluationFiber (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.latticeDegree (v.localSubspaceOrderHom ((h.evaluationFiber (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => hLocalPairingIntegral _
  have hDiagonalOrDecayFormula : h.degreeDefect = ∫ a, (h.step a).degreeDefect := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.degreeDefect) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).degreeDefect := by rw [hDiagonalOrDecayFormula]; ring
  rw [e0, e1]
  linarith

/-- Selects a point from each progression whose place pairings satisfy the comparison with the logarithmic defect allowance. -/
theorem exists_progression_pairing_comparison (v : FiltrationLift (M.Sub Unit)) (ib : IntegralSubspaceLift M v.T)
    (hib : ∀ S : M.Sub Unit, ib.localSubspaceOrderHom S = v.localSubspaceOrderHom S) {P : ℕ} (hP : P.Prime) (hAdmissibleFactors : v.T.IsPadicScalingAt P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toShiftedLatticeSystem.X) (hx : v.integerMatrixDegreeDefect x = 0) {φ : ℝ} (hxb : v.T.IsBoundedByBaseShifts x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : FiniteGradedFamilyFiltration M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.evaluationFiber (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.evaluationFiber (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.degreeDefect := by
  classical
  have hs := sum_place_pairing_progression_le v ib hib hP hAdmissibleFactors hK x hx hxb hφ h v₀ v₁
  have hSideCondition : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, hBeyondThreshold, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.evaluationFiber (((v₀ + P * j : ℤ) : 𝔽), 1)) x) hSideCondition
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.evaluationFiber (((v₁ + P * j : ℤ) : 𝔽), 1)) x) hSideCondition
  refine ⟨j₀, Finset.mem_range.1 hBeyondThreshold, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have hFirstCoordinateCase := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hFirstCoordinateCase l1
  have shift_scale_tendsto_atTop : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc shift_scale_tendsto_atTop
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.evaluationFiber (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.degreeDefect) =
      2 ^ (K - 1) * v.b (h.evaluationFiber (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.degreeDefect) :=
    mul_add _ _ _
  linarith

end ShuktaAnalysis.Field.EvenOddDecomposition
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

/-- Two filtrations satisfying the local replication condition have zero defect pairing at the place. -/
theorem place_defect_pairing_eq_zero (p : LiftedFiltration L) {u x : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) (hx : IsFiniteSupportFiltrationImage h x) :
    integratedDegreeDefect (h.toPlaceEmbedding p) u x = 0 := by
  have hu0 := hu.slope_moment_zero
  have hx0 := hx.slope_moment_zero
  have hiso := hu.normalizationIso (isometric_place_embedding_on_partitions h) p hx
  have hb := ((h.toPlaceEmbedding p).centered_lift_pairing_and_dist_bounds u x).2 ((h.toPlaceEmbedding p).centeredFiltrationLift x) ((h.toPlaceEmbedding p).centered_lift_metric_and_slope x x).2.1
  rw [(h.toPlaceEmbedding p).dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hu0, center_eq_self_of_slope_moment_zero hx0, dist_comm, hiso, MetricCone.dist_sq_eq_norm_sq_sub_pairing] at hb
  have hnn := reduction_rank_gain_nonneg (h.toPlaceEmbedding p) hu0 hx0
  unfold integratedDegreeDefect at hnn ⊢
  linarith

/-- Equality after convolution with a common filtration gives a place-pairing inequality under the stated compatibility and zero-offset conditions. -/
theorem place_pairing_le_of_box_eq (p : LiftedFiltration L) {x x' T T' Λ : h.W.M.F} (hx : IsFiniteSupportFiltrationImage h x) (hx' : IsFiniteSupportFiltrationImage h x')
    (hT : IsFiniteSupportFiltrationImage h T) (hT' : IsFiniteSupportFiltrationImage h T') (hPreservedCondition : ValuedFiltration.IsOppositeFiltration T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : ValuedFiltration.IsSplitAlongFiltration T T' x') (hTestFiltrationCompatible : ValuedFiltration.IsSplitAlongFiltration T T' Λ) (hΛ : Λ.slopeMoment = 0) :
    (h.toPlaceEmbedding p).b Λ ((h.toPlaceEmbedding p).centeredFiltrationLift x) ≤ (h.toPlaceEmbedding p).b Λ ((h.toPlaceEmbedding p).centeredFiltrationLift x') := by
  have hx0 := hx.slope_moment_zero
  have hComparisonInputOffsetZero := hx'.slope_moment_zero
  have hTargetNonzero := hT.slope_moment_zero
  have hDualInputOffsetZero := hT'.slope_moment_zero
  have hd := place_defect_pairing_eq_zero p hT hx
  have h1 := dist_lift_geodesic_le_of_defect (h.toPlaceEmbedding p) hΛ hx0 hTargetNonzero
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : ValuedFiltration.IsSplitAlongFiltration T T' (x' ⊞₂ T) := hPreservedCondition.is_split_along_box hkx hPreservedCondition.is_split_along_opposite_left
  have hip : conePairing (x' ⊞₂ T) T' + conePairing (x' ⊞₂ T) T = 0 := by
    have := (hPreservedCondition.is_split_along_iff_pairing_sum_zero (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_box_add, hComparisonInputOffsetZero, hTargetNonzero, add_zero]
  have hsum : T' ⊞₂ T = 0 := hPreservedCondition.symm
  have h2 := centered_lift_pairing_bound (h.toPlaceEmbedding p) hm hDualInputOffsetZero hTargetNonzero hΛ hsum (hT'.centered_lifts_opposite_of_finite_support (isometric_place_embedding_on_partitions h) p hT) hip
  rw [hPreservedCondition.box_box_opposite_cancel hkx] at h2
  have hOffBlockCompatibility := (hPreservedCondition.is_split_along_iff_pairing_sum_zero Λ).1 hTestFiltrationCompatible
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.UniformCoordinatePairs
open Shukta Shukta.DigitFiltrations

theorem uniform_pair_of_distinct_coordinates {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, DigitSampleSpace → Γ γ) (hX : IsLocallyUniform fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : IsLocallyUniform (commonRefinement (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := DigitProbabilityLemmas.locally_uniform_comp_equiv hX e
  exact DigitProbabilityLemmas.locally_uniform_fst_of_pair (E' := fun o => (e fun γ => X γ o).2) h

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.UniformCoordinatePairs
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ShearErrorArithmetic
open ShuktaAnalysis

theorem four_entropy_error_le_half_inv {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (hWeightNonneg : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    entropyMismatchRadius τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hTimeScalePos : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hWeightNonneg hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos hTimeScalePos 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul hTimeScalePos.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos hTimeScalePos 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos hTimeScalePos 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos hTimeScalePos 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ hSummationOrLowerBound (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos hTimeScalePos 375).le
    positivity
  unfold entropyMismatchRadius
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem log_one_add_sum_le_add_log {comparisonBase T β P u : ℝ} (hComparisonBaseGeHundred : 100 ≤ comparisonBase) (hT : T = comparisonBase ^ 30) (hβ : 1 ≤ β)
    (hLogIntegralScaleBound : Real.log β ≤ T) (hP : 1 ≤ P) (hApproximationBound : P ≤ comparisonBase) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ comparisonBase := by linarith
  have hComparisonBasePos : 0 < comparisonBase := by linarith
  have hStrictNondegeneracy : 0 < β := by linarith
  have hComparisonBaseScaleBound : comparisonBase ≤ T := by rw [hT]; exact le_self_pow₀ hSummationOrLowerBound (by norm_num)
  have hTargetNonzero : 0 < T := by linarith
  have hTermwiseComparison : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ comparisonBase * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hSummationOrLowerBound hβ) hTermwiseComparison
  have hu' : u ≤ 8 * (comparisonBase * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * comparisonBase * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hStrictNondegeneracy.le) (sq_nonneg T)
      _ = 8 * (comparisonBase * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * comparisonBase * β * T ^ 2 := by linarith
  have log_node_abs_le_sq : Real.log (1 + u) ≤ Real.log (16 * comparisonBase * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * comparisonBase * β * T ^ 2) = Real.log (16 * comparisonBase) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) hComparisonBasePos) hStrictNondegeneracy).ne' (pow_pos hTargetNonzero 2).ne',
      Real.log_mul (mul_pos (by norm_num) hComparisonBasePos).ne' hStrictNondegeneracy.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * comparisonBase) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * comparisonBase by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hTargetNonzero
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

/-- Bounds the logarithm of the scaled window between zero and the logarithm of beta times the comparison base to power sixty-one. -/
theorem log_window_nonneg_and_le {comparisonBase T β : ℝ} (hComparisonBaseGeHundred : 100 ≤ comparisonBase) (hT : T = comparisonBase ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * comparisonBase ^ 61) := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ comparisonBase := by linarith
  have hTermwiseComparison : T ^ 2 = comparisonBase ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * comparisonBase ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ hSummationOrLowerBound)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [hTermwiseComparison]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ comparisonBase by linarith) (le_trans zero_le_one hY)
  rw [hTermwiseComparison]
  linarith

/-- Bounds the shear wrap ratio by both a quarter of the tolerance and the inverse-thousandth power of the comparison base. -/
theorem shear_wrap_ratio_le_two_errors {comparisonBase T β τ d P u Γ q q' : ℝ} {c : ℕ} (hComparisonBaseGeHundred : 100 ≤ comparisonBase) (hT : T = comparisonBase ^ 30) (hc : 1000 ≤ c)
    (hScalePowLeBeta : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ comparisonBase) (hP : 1 ≤ P) (hApproximationBound : P ≤ comparisonBase) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * comparisonBase) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (comparisonBase ^ 1000)⁻¹ := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ comparisonBase := by linarith
  have hComparisonBasePos : 0 < comparisonBase := by linarith
  have hCorrespondenceTransfer : comparisonBase ≤ T := by rw [hT]; exact le_self_pow₀ hSummationOrLowerBound (by norm_num)
  have hScaleProductUpperBound : (1 : ℝ) ≤ T := by linarith
  have hTargetNonzero : 0 < T := by linarith
  have hScalePow1000LeBeta : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ hScaleProductUpperBound hc) hScalePowLeBeta
  have hOneLeScale : 1 ≤ β := le_trans (one_le_pow₀ hScaleProductUpperBound) hScalePow1000LeBeta
  have hStrictNondegeneracy : 0 < β := by linarith
  have hRoundingPowerNonzero : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos hStrictNondegeneracy hComparisonBasePos) 3) hΓ
  have hu' : u ≤ 8 * comparisonBase * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hStrictNondegeneracy.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ hRoundingPowerNonzero (pow_pos hStrictNondegeneracy 2)]
    calc d * u * β ^ 2 ≤ comparisonBase * (8 * comparisonBase * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 hComparisonBasePos.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * comparisonBase ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * comparisonBase ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)) (pow_pos hStrictNondegeneracy 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * comparisonBase) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have hScalarSignOrAnnihilation : 0 < q' * Γ := mul_pos h hRoundingPowerNonzero
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hDenominatorCondition hu0) hq') hScalarSignOrAnnihilation hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ hScaleProductUpperBound (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := hScalePow1000LeBeta
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos hStrictNondegeneracy 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 hStrictNondegeneracy.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have hPositiveMargin : 8 * T ^ 2 * comparisonBase ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = comparisonBase ^ 1000 * comparisonBase ^ 20 := by rw [hT]; ring
    have b : 8 ≤ comparisonBase ^ 20 := le_trans (by linarith) (le_self_pow₀ hSummationOrLowerBound (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ hScaleProductUpperBound (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos hComparisonBasePos 1000).le
    have hBaseErrorPowerLeScalePower : 8 * comparisonBase ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * comparisonBase ^ 1000 = T ^ 2 * (8 * comparisonBase ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left hBaseErrorPowerLeScalePower (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (comparisonBase ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos hStrictNondegeneracy 2) (pow_pos hComparisonBasePos 1000)]
    have := le_self_pow₀ hOneLeScale (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ShearErrorArithmetic
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- For a finite section, the slope pairing minus its defect is bounded above by the pairing with any fiber. -/
theorem slope_sub_defect_le_fiber_pairing (s w : OnePoint K) (z : M.F) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) :
    CompletedFamilyFiltration.asymptoticJetPairing s z ξ - ξ.degreeDefect ≤ conePairing (ξ.evaluationFiber w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := two_pairings_sub_degree_le_inner p hb.symm z 0 hξ
  rw [CompletedFamilyFiltration.completed_filtration_pairing_zero, MetricCone.box_zero_right] at h
  have h2 := CompletedFamilyFiltration.inner_le_eval_inner ξ (CompletedFamilyFiltration.constantLift _ z) w
  rw [CompletedFamilyFiltration.eval_const_filtration] at h2
  linarith

end ShuktaAnalysis.Field.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- Combines a lower zero-slope bound, a fiber pairing bound, and a defect bound to control the mass gap. -/
theorem mass_gap_le_slope_and_pairing_errors (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : FrobeniusFamilyFiltration p M} (hfin : hb.HasFiniteFiltrationDegree)
    {D o o' massGapLowerBound slopeAllowance S : ℝ} (h0 : D - o ≤ CompletedFamilyFiltration.asymptoticJetPairing ((0 : K) : OnePoint K) (t • F) hb + slopeAllowance)
    (hw : conePairing (hb.evaluationFiber w) F ≤ o') (hDiagonalOrDecayFormula : hb.degreeDefect + S ≤ D + o) (hS : massGapLowerBound ≤ S) :
    massGapLowerBound ≤ slopeAllowance + 2 * o + t * o' := by
  have h1 := slope_sub_defect_le_fiber_pairing p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : conePairing (hb.evaluationFiber w) (t • F) = t * conePairing (hb.evaluationFiber w) F := cone_pairing_smul_right _ _ _
  have h3 : (t : ℝ) * conePairing (hb.evaluationFiber w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end ShuktaAnalysis.Field.FrobeniusPairingEstimates
end
end
end
