module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Windows.InterpolationScales
public import Mathlib

/-! Controls residue probabilities and entropy errors for shifted integral basis sampling boxes in the short-window triple construction. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Rounds down the ideal-norm root multiplied by the inverse two-hundredth power of the scale. -/
def fieldSamplingBoxWidth Y S := ⌊w.idealNormRoot Y * S⁻¹ ^ 200⌋₊

/-- Sums the modular splitting error and the basis-size-weighted errors from local translations and prime-power reduction. -/
def fieldTripleMismatchBudget (S : ℝ) (P n Y N' : ℕ) :=
  4 * TripleWindowEstimates.originEvaluationDefectSum P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

/-- Converts the field triple mismatch budget into an entropy radius for the field tensor sample space. -/
def fieldTripleEntropyRadius (S : ℝ) (P n Y N' : ℕ) :=
  2 * entropyMismatchRadius (w.fieldTripleMismatchBudget S P n Y N') (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N') + 2)

/-- Bounds the relative boundary loss from translating a basis-coordinate sampling grid by a local perturbation. -/
def gridTranslationError Y S :=
  (Fintype.card w.D : ℝ) * w.fieldConstant * S⁻¹ ^ 300 * w.idealNormRoot Y / w.fieldSamplingBoxWidth Y S

set_option maxHeartbeats 800000 in
/-- Derives the field-specific width, size, and error estimates for the short-window triple construction. -/
theorem field_triple_window_numeric_bounds {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S)
    (hc1 : 100 ≤ w.fieldConstant) (hDerivedBoundOrVanishing : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (hWindowBaseLtPrime : Y < P)
    (hPrimeLeShortWindowEnd : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) + 1 ≤ S) ∧
    (1 ≤ w.fieldSamplingBoxWidth Y S ∧ k ≤ w.fieldSamplingBoxWidth Y S ∧ 2 * w.fieldSamplingBoxWidth Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y ∧ (2 * w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S) ^ Fintype.card w.D < P ∧ 2 * w.fieldConstant * w.idealNormRoot Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ TripleWindowEstimates.originEvaluationDefectSum P n N' ∧ TripleWindowEstimates.originEvaluationDefectSum P n N' ≤ 1 / 8 ∧
      TripleWindowEstimates.originEvaluationDefectSum P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.fieldTripleMismatchBudget S P n Y N' ∧ w.fieldTripleMismatchBudget S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.fieldTripleEntropyRadius S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (TripleWindowEstimates.tripleProjectionError S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.fieldTripleEntropyRadius S P n Y N' + TripleWindowEstimates.reciprocalBlockError S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.gridTranslationError Y S ∧ w.gridTranslationError Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.gridTranslationError Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.fieldSamplingBoxWidth Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.fieldSamplingBoxWidth Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have hEvaluationRewrite : w.fieldSamplingBoxWidth Y S = ⌊w.idealNormRoot Y * S⁻¹ ^ 200⌋₊ := rfl
  have hCombinedMismatchFormula : w.fieldTripleMismatchBudget S P n Y N' = 4 * TripleWindowEstimates.originEvaluationDefectSum P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.fieldTripleEntropyRadius S P n Y N' = 2 * Real.sqrt (3 * w.fieldTripleMismatchBudget S P n Y N' ^ ((3 : ℝ) / 4) +
      w.fieldTripleMismatchBudget S P n Y N' * (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N') + 2)) := rfl
  have hGridTranslationErrorDef : w.gridTranslationError Y S = (Fintype.card w.D : ℝ) * w.fieldConstant * S⁻¹ ^ 300 * w.idealNormRoot Y / w.fieldSamplingBoxWidth Y S := rfl
  have sublatticeSetEquiv : w.tripleFiberCard Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have scaleCutoff : w.idealNormRoot Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold idealNormRoot
                                                                                    rw [one_div]
  generalize w.fieldTripleEntropyRadius S P n Y N' = η at *
  generalize w.gridTranslationError Y S = ζ at *
  generalize w.fieldTripleMismatchBudget S P n Y N' = τ at *
  generalize w.fieldSamplingBoxWidth Y S = H at *
  generalize w.tripleFiberCard Y N' = M at *
  generalize w.idealNormRoot Y = r at *
  generalize w.fieldConstant = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hDenominatorCondition : (1 : ℝ) ≤ d := by exact_mod_cast hDerivedBoundOrVanishing
  have hFieldDegreeNeZero : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' := hSd.trans hk
  have hExtendedConstraint : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hCastLower : (1 : ℝ) ≤ k := by linarith
  have hAlmostEverywhereCondition : 1 ≤ t := by linarith
  have hOneLeBlockScaleProduct := one_le_mul_of_one_le_of_one_le hCastLower hAlmostEverywhereCondition
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ hOneLeBlockScaleProduct (by omega)).trans hY
  have hDegreeAdjustedInvPowLe : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hSd
  have hPrimeLeEnlargedWindow : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    hPrimeLeShortWindowEnd.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hLocalComponentIdentity : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hOneLeBlockScaleProduct) hY'
  have hLowerEndpoint : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have hLogArgumentGeOne : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg hLowerEndpoint
  have hLogModulusBudget : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left hLogArgumentGeOne hDenominatorCondition) hlq
  obtain ⟨⟨firstCoordinate, hResidueModulusGeTwo, hUpperEstimate, fourVertexTensor, hSizeEstimate, hFourVertexResidualBound, -⟩, -, ⟨hWindowBaseGeTwo, hAuxModulusGeTwo, -, hWindowScaleLower⟩, ⟨hPrimePowerLeAuxModulus, hNextPrimePowerLeModulus, hBaseMismatchNonneg, hResidueErrorLeEighth, hResidueErrorLeInvScale, -, -⟩,
    ⟨hScalarProjectionErrorLe, -, hScalarProjectionBudget, hReciprocalBlockBudget⟩, -, -⟩ := TripleWindowEstimates.triple_window_numeric_bounds hS ht' hk' hY' hWindowBaseLtPrime hPrimeLeEnlargedWindow hq hLogModulusBudget
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at hDegreeAdjustedInvPowLe hPrimeLeEnlargedWindow hResidueErrorLeInvScale hScalarProjectionErrorLe hScalarProjectionBudget hReciprocalBlockBudget hEvaluationRewrite hCombinedMismatchFormula hGridTranslationErrorDef ⊢
  have hFirstIdentity : S * u = 1 := by rw [← hu]
                                        exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by aesop
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b ↦ by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, hFirstIdentity, one_pow, one_mul]
  have hScaleMulInvSuccPow : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b ↦ by
    have := key 1 b
    rwa [pow_one] at this
  have hUniformUpperOrConvexity : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := by bound
  have hInvScalePowLeOne : ∀ m : ℕ, u ^ m ≤ 1 := fun m ↦ pow_le_one₀ hu0.le (by linarith)
  have hMappedStepMeasurable : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e ↦ by
    rw [pow_add]
    bound
  have hc0 : 0 ≤ c := by linarith
  have hWitnessProperty : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hBasisSizeLeScale : (d : ℝ) ≤ S := hd.trans hWitnessProperty
  obtain ⟨⟨val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time, first_stage_work_le_setup_cost, hHouseNormBoundLtPrime, setup_cost_le_two_pow_time⟩, hSizeComparedToOne, hFourthPowerBudgetLeWidth, hWindowRootInvPowLeBoxWidth, hr0, hScalePowThousandLeWindow⟩ :=
    FieldWindowNumericBounds.exists_scale_budget hS hu hc hc1 hDerivedBoundOrVanishing ht hk hY hWindowBaseLtPrime scaleCutoff hEvaluationRewrite
  have hYStrict : (0 : ℝ) < Y := by linarith
  have hScaleInvPowMulEqOne : S ^ 800 * u ^ 800 = 1 := by simp_all
  have hFourthPowerInvCancel : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, hScaleInvPowMulEqOne, mul_one]
  have hRescaledFourthPowerBudget := mul_le_mul_of_nonneg_right hFourthPowerBudgetLeWidth (pow_nonneg hu0.le 800)
  have hImageMonotone : (Y : ℝ) < P := by exact_mod_cast hWindowBaseLtPrime
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [hInvScalePowLeOne 300]) hYStrict.le
    linarith
  have hOneLeDoubleWindowBase : (1 : ℝ) ≤ 2 * Y := by linarith
  have hScalarSignOrAnnihilation : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq
    rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' hYStrict
  have hDoubleBaseLeSixtyFourPow : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    bound
  have hWidthLowerBound : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have hOneLeDoubleBasePow : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ hOneLeDoubleWindowBase
  have hPrimePowerComparison : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have hScalarNeZero : (0 : ℝ) < N' := by
    simp_all
  have hScaledWindowGeOne : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by simp_all
    have := mul_le_mul_of_nonneg_right hScalePowThousandLeWindow (pow_nonneg hu0.le 1000)
    linarith
  have hReductionErrorLeInvThousand : TripleWindowEstimates.originEvaluationDefectSum P n N' ≤ u ^ 1000 := by
    unfold TripleWindowEstimates.originEvaluationDefectSum
    rw [div_le_iff₀ hScalarNeZero]
    have e2 := mul_le_mul hDoubleBaseLeSixtyFourPow hPrimePowerComparison (by positivity) (by positivity)
    have hFirstDerivedBound := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) hScaledWindowGeOne
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have hComplexTermsNonneg : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ hScalarSignOrAnnihilation]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      bound
    have hSecondDerivedBound := mul_le_mul_of_nonneg_left hScaledWindowGeOne hScalarNeZero.le
    linarith
  have hRoutedLoadUpper : Y * M ≤ (Y * N') ^ d := by rw [sublatticeSetEquiv]
                                                     exact Nat.mul_div_le _ _
  have hNormalizedMeasureIdentification : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos (by exact_mod_cast hRoutedLoadUpper)
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨hWeightNonneg, hMismatchLeInvPow190, hη⟩ := FieldWindowNumericBounds.mismatch_and_entropy_radius_bounds hS hu hc hc1 hd hBaseMismatchNonneg hReductionErrorLeInvThousand (by positivity) hComplexTermsNonneg hNormalizedMeasureIdentification hCombinedMismatchFormula eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]
    exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]
    exact inv_anti₀ (pow_pos hS0 300) ht'
  have hReciprocalBlockErrorLe : TripleWindowEstimates.reciprocalBlockError S k ≤ 20 * u ^ 298 := by
    unfold TripleWindowEstimates.reciprocalBlockError
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have window_error_nonneg : 0 ≤ ζ := by
    bound
  have hζ : ζ ≤ u ^ 30 := by
    rw [hGridTranslationErrorDef, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]
                                         exact mul_le_mul hBasisSizeLeScale hWitnessProperty hc0 hS0.le
    have hDimensionConstantInvPowLe : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      simp_all
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul hDimensionConstantInvPowLe hWindowRootInvPowLeBoxWidth (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have hFirstDerivedBound := hUniformUpperOrConvexity 31 98 (by norm_num)
    have hSecondDerivedBound : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hMappedStepMeasurable 30 1
    have hOutputRelation : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30
                                     linarith) (by linarith)
    rw [e1]
    linarith
  have three_le_node_count : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have hFirstDerivedBound : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hCastLower (by norm_num)
    linarith
  have hCombinedErrorEstimate : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := hUniformUpperOrConvexity 31 300 (by norm_num)
      have e2 := hUniformUpperOrConvexity 31 800 (by norm_num)
      have hFirstDerivedBound : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hMappedStepMeasurable 30 1
      have hSecondDerivedBound := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have hFirstDerivedBound : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := hMappedStepMeasurable 16 10
    have hSecondDerivedBound := pow_pos hu0 16
    linarith
  have hBlockBoundaryErrorLe : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have hSecondaryComparison : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have hFirstDerivedBound : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hCastLower (by norm_num)
      have hSecondDerivedBound : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hCastLower (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right hSecondaryComparison (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := hUniformUpperOrConvexity 10 798 (by norm_num)
    have hFirstDerivedBound : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := hMappedStepMeasurable 8 2
    have hSecondDerivedBound := pow_pos hu0 8
    linarith
  refine ⟨⟨firstCoordinate, hResidueModulusGeTwo, hUpperEstimate, fourVertexTensor, hSizeEstimate, hFourVertexResidualBound, ?_⟩, ⟨val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time, first_stage_work_le_setup_cost, hHouseNormBoundLtPrime, setup_cost_le_two_pow_time, hDegreeAdjustedInvPowLe⟩, ⟨hWindowBaseGeTwo, hAuxModulusGeTwo, hWindowScaleLower⟩,
    ⟨hPrimePowerLeAuxModulus, hNextPrimePowerLeModulus, hBaseMismatchNonneg, hResidueErrorLeEighth, hResidueErrorLeInvScale, hWeightNonneg, hMismatchLeInvPow190, ?_⟩, ⟨hScalarProjectionErrorLe, ?_, hScalarProjectionBudget, hReciprocalBlockBudget⟩, ⟨window_error_nonneg, hζ⟩, hCombinedErrorEstimate, hBlockBoundaryErrorLe⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := hMappedStepMeasurable 70 3
    have := pow_pos hu0 70
    linarith
  · have e1 := hUniformUpperOrConvexity 61 73 (by norm_num)
    have e2 := hUniformUpperOrConvexity 61 298 (by norm_num)
    have hFirstDerivedBound : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := hMappedStepMeasurable 60 1
    have hOutputRelation : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have hBasisOrProductIdentity := pow_pos hu0 60
    rw [hOutputRelation]
    linarith

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.TranslatedBoxSums

theorem abs_sum_sub_shift_one_le (f : ℤ → ℝ) {C} (hf : ∀ x, |f x| ≤ C) n a :
    |∑ k ∈ Finset.range n, f (k + a) - ∑ k ∈ Finset.range n, f (k + (a + 1))| ≤ 2 * C := by
  have h : ∑ k ∈ Finset.range n, f (k + (a + 1)) - ∑ k ∈ Finset.range n, f (k + a) =
      f (n + a) - f a := by
    rw [← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun k : ℕ ↦ f ((k : ℤ) + a)) n
    grind
  grind

theorem abs_sum_sub_int_shift_le n {C} s :
    ∀ f : ℤ → ℝ, (∀ x, |f x| ≤ C) →
      |∑ k ∈ Finset.range n, f k - ∑ k ∈ Finset.range n, f (k + s)| ≤ 2 * C * |(s : ℝ)| := by
  refine Int.induction_on s ?_ ?_ ?_
  · simp
  · intro m ih f hf
    have h1 := ih f hf
    have h2 := abs_sum_sub_shift_one_le f hf n m
    have hm1 : |(((m : ℤ) + 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast
      grind
    have hm0 : |((m : ℤ) : ℝ)| = (m : ℝ) := by
      simp
    rw [hm1]
    rw [hm0] at h1
    grind
  · intro m ih f hf
    have h1 := ih f hf
    have h2 := abs_sum_sub_shift_one_le f hf n (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, abs_sub_comm] at h2
    have hm1 : |((-(m : ℤ) - 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast
      grind
    have hm0 : |((-(m : ℤ) : ℤ) : ℝ)| = (m : ℝ) := by
      simp
    rw [hm1]
    rw [hm0] at h1
    calc _ ≤ _ := abs_sub_le _ (∑ k ∈ Finset.range n, f ((k : ℤ) + -(m : ℤ))) _
      _ ≤ 2 * C * m + 2 * C := add_le_add h1 h2
      _ = 2 * C * ((m : ℝ) + 1) := by ring

/-- A single-coordinate translation changes a bounded box sum by at most twice the bound times the shift length and the cross-sectional size. -/
theorem abs_box_sum_sub_single_shift_le {D : Type} [Fintype D] [DecidableEq D] H'
    (g : (D → ℤ) → ℝ) {C} (hg : ∀ x, |g x| ≤ C) a s :
    |∑ j : D → Fin H', g (fun c ↦ (j c : ℤ)) -
        ∑ j : D → Fin H', g ((fun c ↦ (j c : ℤ)) + Pi.single a s)| ≤
      2 * C * |(s : ℝ)| * (H' : ℝ) ^ (Fintype.card D - 1) := by
  let X : ({c // c ≠ a} → Fin H') → ℤ → D → ℤ := fun r m c ↦
    if h : c = a then m else ((r ⟨c, h⟩ : ℕ) : ℤ)
  have hQuantityNonneg : ∀ (k : Fin H') r,
      (fun c ↦ (((Equiv.funSplitAt a (Fin H')).symm (k, r) c : ℕ) : ℤ)) = X r (k : ℕ) := by
    aesop
  have hX1 : ∀ r (m : ℤ), X r m + Pi.single a s = X r (m + s) := by
    intro r m
    funext c
    by_cases h : c = a
    · subst h
      simp [X]
    · simp [X, h]
  have split : ∀ F : (D → ℤ) → ℝ, ∑ j : D → Fin H', F (fun c ↦ (j c : ℤ)) =
      ∑ r : {c // c ≠ a} → Fin H', ∑ k : Fin H', F (X r (k : ℕ)) := by
    intro F
    rw [← (Equiv.funSplitAt a (Fin H')).symm.sum_comp, Fintype.sum_prod_type_right]
    simp_all
  rw [split (fun x ↦ g (x + (Pi.single a s : D → ℤ))), split g, ← Finset.sum_sub_distrib]
  simp only [hX1]
  have inner : ∀ r, |∑ k : Fin H', g (X r ((k : ℕ) : ℤ)) -
      ∑ k : Fin H', g (X r (((k : ℕ) : ℤ) + s))| ≤ 2 * C * |(s : ℝ)| := by
    intro r
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ g (X r (m : ℤ))),
      Fin.sum_univ_eq_sum_range (fun m ↦ g (X r ((m : ℤ) + s)))]
    exact abs_sum_sub_int_shift_le H' s (fun m ↦ g (X r m)) (fun _ ↦ hg _)
  have hcard : Fintype.card ({c // c ≠ a} → Fin H') = H' ^ (Fintype.card D - 1) := by
    simp
  calc _ ≤ ∑ r, |∑ k : Fin H', g (X r ((k : ℕ) : ℤ)) - ∑ k : Fin H', g (X r (((k : ℕ) : ℤ) + s))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : {c // c ≠ a} → Fin H', 2 * C * |(s : ℝ)| := by bound
    _ = 2 * C * |(s : ℝ)| * (H' : ℝ) ^ (Fintype.card D - 1) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        grind

/-- Translation changes a bounded box sum by at most twice the bound times the sum of absolute shifts and the cross-sectional size. -/
theorem abs_box_sum_sub_translate_le {D : Type} [Fintype D] [DecidableEq D] H' (g : (D → ℤ) → ℝ) {C}
    (hg : ∀ x, |g x| ≤ C) (t : D → ℤ) :
    |∑ j : D → Fin H', g (fun c ↦ (j c : ℤ)) - ∑ j : D → Fin H', g (fun c ↦ (j c : ℤ) + t c)| ≤
      2 * C * (∑ c, |(t c : ℝ)|) * (H' : ℝ) ^ (Fintype.card D - 1) := by
  have key : ∀ S : Finset D, |∑ j : D → Fin H', g (fun c ↦ (j c : ℤ)) -
      ∑ j : D → Fin H', g ((fun c ↦ (j c : ℤ)) + ∑ c ∈ S, Pi.single c (t c))| ≤
        2 * C * (∑ c ∈ S, |(t c : ℝ)|) * (H' : ℝ) ^ (Fintype.card D - 1) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simp
    · intro a S ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h2 := abs_box_sum_sub_single_shift_le H' (fun x ↦ g (x + ∑ c ∈ S, Pi.single c (t c)))
        (fun x ↦ hg _) a (t a)
      simp [← add_assoc]
      grind
  have := key Finset.univ
  rw [Finset.univ_sum_single] at this
  simpa

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.TranslatedBoxSums
end
open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Forms an integral sampling point whose basis coefficients run from one through the sampling-box width. -/
def basisSamplingBoxPoint (β : L ≃ₐ[ℚ] L) {H'} (j : w.D → Fin H') := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.binaryFormBasisPolynomial β c

/-- Pairs a Boolean tag with the integral point indexed by the given basis-coordinate sample. -/
def taggedBasisBoxPoint (β : L ≃ₐ[ℚ] L) {H'} (θ : Bool × (w.D → Fin H')) := (θ.1, w.basisSamplingBoxPoint β θ.2)

/-- Tags an unshifted integral sampling point with false. -/
def unshiftedBasisBoxPoint (β : L ≃ₐ[ℚ] L) {H'} (j : w.D → Fin H') := (false, w.basisSamplingBoxPoint β j)

end ShuktaAnalyticData

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ}
  (T : w.TripleDivisorWitness ω Y ζ)

/-- Tags a basis sample with true and adds the local perturbation to the integral point. -/
def shiftedBasisBoxPoint (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.basisSamplingBoxPoint β j + T.u P)

/-- Collects the normalized residues of all Boolean-tagged sampling points. -/
def taggedGridResidues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') ↦ ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P)

/-- Given enough unused residues, a finite set of the prescribed size exists disjoint from the tagged grid residues. -/
theorem exists_finset_disjoint_grid_residues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.taggedGridResidues β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.taggedGridResidues β P n H') := by
  have hc : k ≤ (Finset.univ \ T.taggedGridResidues β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', hUnusedResiduesSubset, hUnusedResiduesCard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', hUnusedResiduesCard, Finset.disjoint_left.2 fun x hx hm ↦ (Finset.mem_sdiff.1 (hUnusedResiduesSubset hx)).2 hm⟩

open Classical in
/-- Chooses a residue set of the required size disjoint from the tagged grid when sufficient room is available. -/
def unusedGridResidues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) n H' k :=
  if h : (T.taggedGridResidues β P n H').card + k ≤ (P : ℕ) then (T.exists_finset_disjoint_grid_residues β P n H' k h).choose else ∅

/-- If the prime exceeds the tagged grid size bound by the required amount, the chosen set has the desired cardinality and avoids all grid residues. -/
theorem unused_grid_residues_card_and_avoid (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) n H' k
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.unusedGridResidues β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P) ∉ T.unusedGridResidues β P n H' k := by
  have card_tagged_grid_residues_le : (T.taggedGridResidues β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
    refine Finset.card_image_le.trans ?_
    simp
  have h' : (T.taggedGridResidues β P n H').card + k ≤ (P : ℕ) := by
    have := card_tagged_grid_residues_le
    omega
  have hoff : T.unusedGridResidues β P n H' k = (T.exists_finset_disjoint_grid_residues β P n H' k h').choose := by
    unfold unusedGridResidues
    simp_all
  obtain ⟨h1, h2⟩ := (T.exists_finset_disjoint_grid_residues β P n H' k h').choose_spec
  refine ⟨by simp_all, fun θ hθ ↦ ?_⟩
  rw [hoff] at hθ
  exact Finset.disjoint_left.1 h2 hθ (by
    unfold taggedGridResidues
    simp)

/-- Comparing tagged grid samples with their locally shifted versions costs at most the uniform function bound times the grid translation error. -/
theorem expect_tagged_grid_le_shifted_expect (β : L ≃ₐ[ℚ] L) {S} {P : Nat.Primes} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.fieldConstant ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (hParameterLowerBound : 1 ≤ w.fieldSamplingBoxWidth Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S)), f (w.taggedBasisBoxPoint β θ) ≤
      𝔼 j : w.D → Fin (w.fieldSamplingBoxWidth Y S), (f (w.unshiftedBasisBoxPoint β j) + f (T.shiftedBasisBoxPoint β P j)) / 2 + C * w.gridTranslationError Y S := by
  have hd := Fintype.card_pos_iff.2 (w.binaryFormBasisPolynomial β).index_nonempty
  have hC := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hr0 : 0 ≤ w.idealNormRoot Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold gridTranslationError
  set H' := w.fieldSamplingBoxWidth Y S with hSamplingBoxWidthDef
  have hCastBoxWidthGeOne : (1 : ℝ) ≤ H' := by simp_all
  have window_width_pos : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c ↦ (w.binaryFormBasisPolynomial β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x ↦ f (true, ∑ c, (x c + 1) • w.binaryFormBasisPolynomial β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.basisSamplingBoxPoint β j) = g (fun c ↦ (j c : ℤ)) := by
    bound
  have e2 : ∀ j : w.D → Fin H', f (T.shiftedBasisBoxPoint β P j) = g (fun c ↦ (j c : ℤ) + t c) := by
    intro j
    simp only [shiftedBasisBoxPoint, basisSamplingBoxPoint]
    conv_lhs => rw [← (w.binaryFormBasisPolynomial β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    grind
  have hConvolutionClosed := TranslatedBoxSums.abs_box_sum_sub_translate_le H' g (fun x ↦ hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.fieldConstant * (S⁻¹ ^ 300 * w.idealNormRoot Y)) := by
    have hu := T.local_perturbation_house_le P hP
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.fieldConstant * (S⁻¹ ^ 300 * w.idealNormRoot Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.uniform_field_degree_estimates.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right hζ hr0)) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.taggedBasisBoxPoint β θ) =
      (∑ j : w.D → Fin H', g (fun c ↦ (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.unshiftedBasisBoxPoint β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [taggedBasisBoxPoint, unshiftedBasisBoxPoint, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    simp
  have hR : 𝔼 j : w.D → Fin H', (f (w.unshiftedBasisBoxPoint β j) + f (T.shiftedBasisBoxPoint β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.unshiftedBasisBoxPoint β j) + ∑ j : w.D → Fin H', g (fun c ↦ (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    grind
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.unshiftedBasisBoxPoint β j)
  set B := ∑ j : w.D → Fin H', g (fun c ↦ (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c ↦ (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set integerWindowGridPoint := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    grind
  have habs := (le_abs_self _).trans hConvolutionClosed
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have hComplementaryIdentity : (B - B') / (2 * (H' * M)) ≤ C * integerWindowGridPoint / H' := by
    rw [div_le_div_iff₀ (by positivity) window_width_pos]
    nlinarith
  have hDerivedCompatibility : C * integerWindowGridPoint / H' ≤ C * ((Fintype.card w.D : ℝ) * w.fieldConstant * S⁻¹ ^ 300 * w.idealNormRoot Y / H') := by
    rw [mul_div_assoc]
    bound
  linarith

private theorem basis_repr_sampling_box_point β {H'} (j : w.D → Fin H') (c : w.D) :
    (w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := congrFun ((w.binaryFormBasisPolynomial β).repr_sum_self _) c

open Classical in
/-- A residue fiber of the normalized tagged sampling grid occupies at most the reciprocal of the sampling-box width. -/
theorem normalized_grid_residue_fiber_le (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (hParameterLowerBound : 1 ≤ H') (hc : 1 ≤ w.fieldConstant) (hSamplingBoxNormLtPrime : (2 * w.fieldConstant ^ 3 * H') ^ Fintype.card w.D < P) c :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') ↦ ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have hSelectedWitnessCondition := hIn hP
  have hd := Fintype.card_pos_iff.2 (w.binaryFormBasisPolynomial β).index_nonempty
  have hCastBoxWidthGeOne : (1 : ℝ) ≤ H' := by exact_mod_cast hParameterLowerBound
  have hc3 : 1 ≤ w.fieldConstant ^ 3 := one_le_pow₀ hc
  have hcc : w.fieldConstant ≤ w.fieldConstant ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.fieldConstant ^ 3 * H' := by nlinarith
  have hHouseBaseLeDegreePow : 2 * w.fieldConstant ^ 3 * H' ≤ (2 * w.fieldConstant ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have hMultiplierLtPrime : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.fieldConstant ≤ 2 * w.fieldConstant ^ 3 * H' := by nlinarith
    linarith [T.divisor_multiplier_le_field_constant]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β (b, j)) : ℤ) : ZMod P) = ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' hExtensionProperty
    have hι : w.ι P hSelectedWitnessCondition (T.chartTransformedFamily (w.taggedBasisBoxPoint β (b, j))) = w.ι P hSelectedWitnessCondition (T.chartTransformedFamily (w.taggedBasisBoxPoint β (b, j'))) := by
      rw [T.window_coefficient_residue_factor hIn hP hn, T.window_coefficient_residue_factor hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (primeFieldAlgClosure P)) hExtensionProperty
      simpa
    have transportSlotNode : T.chartTransformedFamily (w.taggedBasisBoxPoint β (b, j)) - T.chartTransformedFamily (w.taggedBasisBoxPoint β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j') := by
      cases b <;> simp only [chartTransformedFamily, taggedBasisBoxPoint, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P hSelectedWitnessCondition ((T.m₀ : 𝓞 L) * (w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j')) = 0 := by
      grind
    by_contra hSideCondition
    have hdvd := w.prime_dvd_norm_of_residue_zero hSelectedWitnessCondition (by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.residue_embedding_eq_zero_iff_level_one hSelectedWitnessCondition, w.prime_power_residue_natCast hSelectedWitnessCondition] at h
        have hUnitDiagVal := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at hUnitDiagVal
        have := Nat.le_of_dvd T.divisor_multiplier_pos hUnitDiagVal
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.residue_embedding_eq_zero_iff_level_one hSelectedWitnessCondition _).1 h)
    have hDifferenceDegreeLe : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd (Algebra.norm_ne_zero_iff.2 (by
      intro h0
      apply hSideCondition
      funext c
      apply Fin.ext
      have := congrArg (fun v ↦ (w.binaryFormBasisPolynomial β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, basis_repr_sampling_box_point, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega))
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have hBasisCoordinateEstimate : ∀ c, |(((w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, basis_repr_sampling_box_point, basis_repr_sampling_box_point]
      have h1 : ((j c : ℕ) : ℝ) < H' := by simp
      have h2 : ((j' c : ℕ) : ℝ) < H' := by simp
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hHouseEstimate : NumberField.house ((w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j' : 𝓞 L) : L) ≤ 2 * w.fieldConstant ^ 3 * H' := by
      have h1 := (w.uniform_field_degree_estimates.house β (w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j')).2
      have h2 : w.fieldConstant * ∑ c, |(((w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j') c : ℤ) : ℝ)| ≤ w.fieldConstant * (w.fieldConstant * H') :=
        mul_le_mul_of_nonneg_left (by
      calc ∑ c, |(((w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            by bound
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.fieldConstant * H' := mul_le_mul_of_nonneg_right w.uniform_field_degree_estimates.generated_integral_le_generic_pairing (by linarith)) (by linarith)
      nlinarith
    have hPowerOrMembershipBound := pow_le_pow_left₀ (NumberField.house_nonneg _) hHouseEstimate (Fintype.card w.D)
    have hN := abs_norm_span_singleton_le_house_pow (w.binaryFormBasisPolynomial β) (w.basisSamplingBoxPoint β j - w.basisSamplingBoxPoint β j')
    linarith
  have hPowerOrMembershipBound : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ hCastBoxWidthGeOne (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') ↦
      ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast (by
    have hIntersectionComparison : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      grind
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := hIntersectionComparison true
    have := hIntersectionComparison false
    omega)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
open Shukta Shukta.DigitFiltrations

/-- A conditional map with uniformly bounded event excess has a uniform replacement independent of the side factor and with mismatch at most that excess. -/
theorem exists_uniform_indep_conditional_output {Γ Δ Θ ρ} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W} {X : DigitSampleSpace → Δ} {Z : DigitSampleSpace → Θ} (hW : Loc W) (hX : IsLocallyUniform X) (hi : Indep X W) (integerNodeProjectiveConv : IsDeterminedBy Z W)
    (G : Γ → Δ → ρ) {τ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x ↦ G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : DigitSampleSpace → ρ, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun o ↦ E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have hSideVariableLocal : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h ↦ integerNodeProjectiveConv x y (hI h)⟩
  have hV := DigitProbability.loc_map_pair hW hX.1 G
  refine DigitProbability.exists_fresh_conditional_sampler hSideVariableLocal hV fun A ↦ ?_
  have key : ∀ w : Γ, uniformEventProb (fun o ↦ (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, uniformEventProb fun o ↦ (Z o, c) ∈ A ∧ W o = w) + τ * uniformEventProb (fun o ↦ W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨hOppositeFlagPair, hDistinguishedFiltrationZero⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r ↦ (Z hOppositeFlagPair, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z hOppositeFlagPair := fun o ho ↦ integerNodeProjectiveConv o hOppositeFlagPair (ho.trans hDistinguishedFiltrationZero.symm)
      have h1 : uniformEventProb (fun o ↦ (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          uniformEventProb (fun o ↦ G w (X o) ∈ S ∧ W o = w) := by
        grind
      have h2 :=
        DigitProbability.eventProb_indep_and_value_eq_mul hi (fun x ↦ G w x ∈ S) w
      have h3 : uniformEventProb (fun o ↦ G w (X o) ∈ S) =
          ((Finset.univ.filter fun x ↦ G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [DigitProbability.eventProb_uniform_eq_indicator_average hX (fun x ↦ G w x ∈ S), Fintype.expect_eq_sum_div_card]
        simp_all
      have h4 : ∀ c : ρ, uniformEventProb (fun o ↦ (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then uniformEventProb (fun o ↦ W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · grind
        · simp only [hc, ↓reduceIte]
          apply DigitProbability.eventProb_eq_zero_of_forall_not
          aesop
      have h5 : (𝔼 c : ρ, uniformEventProb fun o ↦ (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * uniformEventProb (fun o ↦ W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := DigitProbability.uniform_event_prob_nonneg (fun o ↦ W o = w)
      calc ((Finset.univ.filter fun x ↦ G w x ∈ S).card : ℝ) / Fintype.card Δ * uniformEventProb (fun o ↦ W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * uniformEventProb (fun o ↦ W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * uniformEventProb (fun o ↦ W o = w) + τ * uniformEventProb (fun o ↦ W o = w) := by ring
    simp_all [uniformEventProb]
  have hFixedOutputEventLocal := fun c ↦
    DigitProbability.loc_map_pair hSideVariableLocal (DigitProbability.local_const_variable c) fun a b ↦ (a, b) ∈ A
  rw [DigitProbability.eventProb_eq_sum_of_finite_values (DigitProbability.loc_map_pair hSideVariableLocal hV fun a b ↦ (a, b) ∈ A) hW (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)]
  have hC := fun c ↦
    DigitProbability.eventProb_eq_sum_of_finite_values (hFixedOutputEventLocal c) hW (fun _ ↦ Finset.mem_univ _)
  have hBaseChangeRel : ∑ w, uniformEventProb (fun o ↦ W o = w) = 1 := by
    have h := DigitProbability.eventProb_eq_sum_of_finite_values (A := fun _ ↦ True) (DigitProbability.local_const_variable True) hW (s := Finset.univ)
      (fun _ ↦ Finset.mem_univ _)
    rw [DigitProbability.eventProb_true] at h
    simp_all
  calc ∑ w, uniformEventProb (fun o ↦ (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, uniformEventProb fun o ↦ (Z o, c) ∈ A ∧ W o = w) + τ * uniformEventProb (fun o ↦ W o = w)) :=
        Finset.sum_le_sum fun w _ ↦ key w
    _ = (𝔼 c : ρ, uniformEventProb fun o ↦ (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hBaseChangeRel, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
end
open MeasureTheory
open scoped BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

private theorem lift_modular_coords_add_single {O} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℤ O) {q} x j (z : ZMod q) :
    liftModularBasisVector b (x + Pi.single j z) = liftModularBasisVector b x + (((x j + z).val : ℤ) - ((x j).val : ℤ)) • b j := by
  unfold liftModularBasisVector
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [sub_smul]
  · simp_all
  simp

private theorem dvd_val_add_sub_val {q Y : ℕ} [NeZero q] (hModulusBudgetOrDivisibility : Y ∣ q) (a z : ZMod q) (hz : Y ∣ z.val) :
    (Y : ℤ) ∣ ((a + z).val : ℤ) - (a.val : ℤ) := by
  rw [ZMod.val_add]
  have h' : (((a.val + z.val) % q : ℕ) : ℤ) + (q : ℤ) * ((a.val + z.val) / q : ℕ) = a.val + z.val := by
    exact_mod_cast (Nat.mod_add_div (a.val + z.val) q)
  have e : (((a.val + z.val) % q : ℕ) : ℤ) - (a.val : ℤ) =
      (z.val : ℤ) - (q : ℤ) * ((a.val + z.val) / q : ℕ) := by
    linarith
  rw [e]
  exact dvd_sub (Int.natCast_dvd_natCast.2 hz) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hModulusBudgetOrDivisibility) _)

private theorem add_mul_mod_mul_eq {Y N' r s} (hr : r < Y) (hN : 0 < N') :
    (r + Y * s) % (Y * N') = r + Y * (s % N') := by
  have h := Nat.mod_add_div s N'
  have e : r + Y * s = (r + Y * (s % N')) + (Y * N') * (s / N') := by
    nlinarith
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hk := Nat.mod_lt s hN
  nlinarith

/-- A progression with unit step hits a residue set at most its cardinality times one plus the length-to-modulus ratio. -/
private theorem card_affine_residue_event_le {m N' : ℕ} [NeZero m] [NeZero N'] c v (statusFlagWeight : IsUnit v)
    (S : Finset (ZMod m)) :
    ((Finset.univ.filter fun t : ZMod N' ↦ c + ((t.val : ℕ) : ZMod m) * v ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / m + 1) := by
  classical
  have hBaseChangeRel : ∀ z : ZMod m,
      ((Finset.univ.filter fun t : ZMod N' ↦ ((t.val : ℕ) : ZMod m) = z).card : ℝ) ≤ (N' : ℝ) / m + 1 := by
    intro z
    have hle : (Finset.univ.filter fun t : ZMod N' ↦ ((t.val : ℕ) : ZMod m) = z).card ≤
        (Finset.range (N' / m + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ t.val / m) ?_ ?_
      · intro t _
        simp 
        have := Nat.div_le_div_right (c := m) (ZMod.val_lt t).le
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hx hy
        have hxy' : x.val / m = y.val / m := hxy
        have hIndexedEstimate := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hx.trans hy.symm)
        have h1 := Nat.div_add_mod x.val m
        have h2 := Nat.div_add_mod y.val m
        exact ZMod.val_injective _ (by simp_all)
    rw [Finset.card_range] at hle
    have h3 : ((N' / m : ℕ) : ℝ) ≤ (N' : ℝ) / m := Nat.cast_div_le
    calc _ ≤ ((N' / m + 1 : ℕ) : ℝ) := by gcongr
      _ ≤ _ := by simp_all
  calc _ ≤ ((S.biUnion fun z ↦ Finset.univ.filter fun t : ZMod N' ↦
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑statusFlagWeight.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨_, ht, ?_⟩
    rw [add_sub_cancel_left]
    rw [mul_assoc, statusFlagWeight.mul_val_inv, mul_one])
    _ ≤ ∑ z ∈ S, ((Finset.univ.filter fun t : ZMod N' ↦
          ((t.val : ℕ) : ZMod m) = (z - c) * ↑statusFlagWeight.unit⁻¹).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, ((N' : ℝ) / m + 1) := by bound
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem card_filter_add_right_eq {G : Type} [AddGroup G] [Fintype G] [DecidableEq G] (R : G → Prop)
    [DecidablePred R] g :
    (Finset.univ.filter fun t ↦ R (t + g)).card = (Finset.univ.filter R).card := by
  refine Finset.card_bij (fun t _ ↦ t + g) ?_ ?_ ?_
  · simp
  · simp
  · intro y hy
    exact ⟨y - g, by simp_all, by simp⟩

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}

/-- The residue law along a fixed ideal coset has event probability at most uniform mass plus the prime power divided by the auxiliary modulus. -/
theorem window_coset_residue_prob_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    [NeZero (w.tripleFiberCard Y N')] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (hImageMonotone : Y < (P : ℕ))
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] a s (S : Finset (ZMod ((P : ℕ) ^ n))) :
    ((Finset.univ.filter fun t ↦
        w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' (a, t))) - s ∈ S).card : ℝ) / Fintype.card (ZMod (w.tripleFiberCard Y N')) ≤
      (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  have hψ : ∀ a a' x x', liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' (a, x)) - liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' (a', x')) ∈ T.𝔞 ↔
      a = a' := (T.exists_equiv_ideal_coset_coordinates β N').choose_spec
  obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hP β n
  obtain ⟨C, hC⟩ : ∃ C : Finset (modularBasisCoordinates w.D (Y * N')),
      C = Finset.univ.filter fun x ↦ ((T.windowBump β N').symm x).1 = a := ⟨_, rfl⟩
  have hCosetMemIffFirstCoordinate : ∀ x, x ∈ C ↔ ((T.windowBump β N').symm x).1 = a := by
    intro x
    rw [hC]
    simp
  have hCosetMemIffLiftSubMem : ∀ x, x ∈ C ↔ liftModularBasisVector (w.binaryFormBasisPolynomial β) x - liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' (a, 0)) ∈ T.𝔞 := by
    intro x
    have h := hψ ((T.windowBump β N').symm x).1 a ((T.windowBump β N').symm x).2 0
    simp_all
  have hFilteredFiberCountComparison : ∀ (R : modularBasisCoordinates w.D (Y * N') → Prop) [DecidablePred R],
      (Finset.univ.filter fun t ↦ R (T.windowBump β N' (a, t))).card = (C.filter R).card := by
    intro R _
    refine Finset.card_bij (fun t _ ↦ T.windowBump β N' (a, t)) ?_ ?_ ?_
    · simp_all
    · simp
    grind
  have hCosetFiberCard : (C.card : ℝ) = w.tripleFiberCard Y N' := by
    have h := hFilteredFiberCountComparison (fun _ ↦ True)
    simp_all
  have hIdealNormMemIdeal : ((Y : ℕ) : 𝓞 L) ∈ T.𝔞 := by
    have h := Ideal.absNorm_mem T.𝔞
    rwa [T.absNorm_eq] at h
  obtain ⟨e, he⟩ : ∃ e : ZMod N' → modularBasisCoordinates w.D (Y * N'),
      e = fun t ↦ Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := ⟨_, rfl⟩
  have het : ∀ t, e t = Pi.single j ((t.val * Y : ℕ) : ZMod (Y * N')) := fun t ↦ by rw [he]
  have hinv : ∀ x t, liftModularBasisVector (w.binaryFormBasisPolynomial β) (x + e t) - liftModularBasisVector (w.binaryFormBasisPolynomial β) x ∈ T.𝔞 := by
    intro x t
    rw [het, lift_modular_coords_add_single, add_sub_cancel_left]
    have hd : (Y : ℤ) ∣ (((x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val : ℤ) - ((x j).val : ℤ)) := by
      apply dvd_val_add_sub_val (dvd_mul_right Y N')
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (dvd_mul_right Y N')).2 (dvd_mul_left Y t.val)
    obtain ⟨k, hk⟩ := hd
    rw [hk, zsmul_eq_mul]
    push_cast
    exact T.𝔞.mul_mem_right _ (T.𝔞.mul_mem_right _ hIdealNormMemIdeal)
  have hCosetMemTranslateIff : ∀ x t, x + e t ∈ C ↔ x ∈ C := by
    intro x t
    rw [hCosetMemIffLiftSubMem, hCosetMemIffLiftSubMem]
    constructor
    · intro h
      have h' := T.𝔞.sub_mem h (hinv x t)
      rwa [sub_sub_sub_cancel_left] at h'
    · intro h
      have h' := T.𝔞.add_mem (hinv x t) h
      rwa [sub_add_sub_cancel] at h'
  have hshift : ∀ t, (C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (x + e t)) - s ∈ S).card =
      (C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) - s ∈ S).card := by
    intro t
    refine Finset.card_bij (fun x _ ↦ x + e t) ?_ ?_ ?_
    · simp_all
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨y - e t, ?_, sub_add_cancel y (e t)⟩
      simp only [Finset.mem_filter, sub_add_cancel]
      exact ⟨(hCosetMemTranslateIff (y - e t) t).1 (by rw [sub_add_cancel]
                                                       exact hy.1), hy.2⟩
  have hsum : (N' : ℝ) * (C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) - s ∈ S).card =
      ∑ x ∈ C, ((Finset.univ.filter fun t : ZMod N' ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (x + e t)) - s ∈ S).card : ℝ) := by
    have h : ∑ t : ZMod N', ((C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (x + e t)) - s ∈ S).card : ℝ) =
        (N' : ℝ) * (C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) - s ∈ S).card := by
      simp_all
    rw [← h]
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hcop :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt (NeZero.pos Y) hImageMonotone))
  have hWindowBaseResidueUnit :=
    (ZMod.isUnit_iff_coprime Y ((P : ℕ) ^ n)).2 (Nat.Coprime.pow_right n hcop)
  obtain ⟨u, hu⟩ : ∃ u, u = w.readIndexedCoordinate P n (w.binaryFormBasisPolynomial β j) := ⟨_, rfl⟩
  obtain ⟨v, hComponentIdentity⟩ : ∃ v : ZMod ((P : ℕ) ^ n), v = (Y : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
  have statusFlagWeight : IsUnit v := by
    simp_all
  have hPointwiseRewrite : ∀ x, ((Finset.univ.filter fun t : ZMod N' ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (x + e t)) - s ∈ S).card : ℝ) ≤
      S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1) := by
    intro x
    obtain ⟨r, hRemainderFormula⟩ : ∃ r, r = (x j).val % Y := ⟨_, rfl⟩
    obtain ⟨s0, hQuotientOrIndexSetDef⟩ : ∃ s0, s0 = (x j).val / Y := ⟨_, rfl⟩
    have hFactorArityBound : (x j).val = r + Y * s0 := by
      rw [hRemainderFormula, hQuotientOrIndexSetDef]
      exact (Nat.mod_add_div _ _).symm
    have hr := hRemainderFormula ▸ Nat.mod_lt _ (NeZero.pos Y)
    have hs0 := hQuotientOrIndexSetDef ▸ Nat.div_lt_of_lt_mul (ZMod.val_lt _)
    obtain ⟨c0, hc0⟩ : ∃ c0 : ZMod ((P : ℕ) ^ n),
        c0 = w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) - s - ((Y * s0 : ℕ) : ZMod ((P : ℕ) ^ n)) * u := ⟨_, rfl⟩
    have key : ∀ t : ZMod N', w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (x + e t)) - s ∈ S ↔
        c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S := by
      intro t
      have rayClassCharacterData : (x j + ((t.val * Y : ℕ) : ZMod (Y * N'))).val = r + Y * (t + (s0 : ZMod N')).val := by
        rw [ZMod.val_add (x j), ZMod.val_natCast, Nat.add_mod_mod, ZMod.val_add t, ZMod.val_cast_of_lt hs0, hFactorArityBound,
          show r + Y * s0 + t.val * Y = r + Y * (t.val + s0) by ring]
        exact add_mul_mod_mul_eq hr (NeZero.pos N')
      have hrd : w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (x + e t)) - s =
          c0 + (((t + (s0 : ZMod N')).val : ℕ) : ZMod ((P : ℕ) ^ n)) * v := by
        rw [het, lift_modular_coords_add_single, map_add, map_zsmul, rayClassCharacterData, hFactorArityBound, zsmul_eq_mul, hc0, hComponentIdentity, hu]
        push_cast
        ring
      rw [hrd]
    rw [Finset.filter_congr (fun t _ ↦ key t)]
    have h := card_filter_add_right_eq (fun t : ZMod N' ↦ c0 + ((t.val : ℕ) : ZMod ((P : ℕ) ^ n)) * v ∈ S)
      (s0 : ZMod N')
    rw [h]
    exact card_affine_residue_event_le c0 v statusFlagWeight S
  have hM : (0 : ℝ) < w.tripleFiberCard Y N' := by exact_mod_cast NeZero.pos _
  have hScalarNeZero : (0 : ℝ) < N' := by exact_mod_cast NeZero.pos _
  have hm0 : (0 : ℝ) < ((P : ℕ) ^ n : ℕ) := by exact_mod_cast NeZero.pos _
  have hBranchFiberMembership : (S.card : ℝ) ≤ ((P : ℕ) ^ n : ℕ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card] at h
    exact_mod_cast h
  have hbound : (N' : ℝ) * (C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) - s ∈ S).card ≤
      (w.tripleFiberCard Y N' : ℝ) * (S.card * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := by
    rw [hsum]
    calc _ ≤ ∑ _x ∈ C, ((S.card : ℝ) * ((N' : ℝ) / ((P : ℕ) ^ n : ℕ) + 1)) := Finset.sum_le_sum fun x _ ↦ hPointwiseRewrite x
      _ = _ := by simp_all
  have hF : ((Finset.univ.filter fun t ↦
      w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (T.windowBump β N' (a, t))) - s ∈ S).card : ℝ) =
      (C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) - s ∈ S).card := by
    grind
  rw [hF, ZMod.card, ZMod.card, div_le_iff₀ hM]
  have hPrimePowerCastOrFactorEq : (((P : ℕ) : ℝ) ^ n) = (((P : ℕ) ^ n : ℕ) : ℝ) := by push_cast
                                                                                       rfl
  rw [hPrimePowerCastOrFactorEq]
  generalize ((C.filter fun x ↦ w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) x) - s ∈ S).card : ℝ) = K at hbound ⊢
  generalize (((P : ℕ) ^ n : ℕ) : ℝ) = m at hbound hBranchFiberMembership hm0 ⊢
  generalize (S.card : ℝ) = c at hbound hBranchFiberMembership ⊢
  generalize (w.tripleFiberCard Y N' : ℝ) = M at hbound hM ⊢
  have branchPlace : M * (c * ((N' : ℝ) / m + 1)) = (M * (c / m + c / N')) * N' := by
    field_simp
  rw [branchPlace] at hbound
  have h2 : K ≤ M * (c / m + c / N') := by
    nlinarith
  have h3 := div_le_div_of_nonneg_right hBranchFiberMembership hScalarNeZero.le
  nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ConditionalResidueCoupling
end
end
end
