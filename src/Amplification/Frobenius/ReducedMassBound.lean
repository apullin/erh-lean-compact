module

public import Amplification.Frobenius.ShiftStepBounds
public import Amplification.Frobenius.ResiduePatching
public import NumberFieldTransfer.Sampling.RandomizedRadixLifts
public import Amplification.Windows.InterpolationScales
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.WeightedProfileSums
public import DigitFiltration.Equivariance.PrimePowerActions
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Windows.AnalyticSetup
public import Amplification.Lifts.ShiftedStepProfiles
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Fourier.ShiftEnergy
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import Amplification.Galois.TwistedCarryCoupling
public import Amplification.Galois.ShearPaths
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Frobenius.CoordinateBlockPairings

/-! Bounds a coordinate profile mass by the pairing of its reduced realization up to an explicit inverse-power error. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem compatible_block_of_sample_factor {Γ Δ} {B : DigitBlock} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : B.IsLocalOffBlock Z) (h' : IsDeterminedBy Z' Z) :
    B.IsLocalOffBlock Z' :=
  ⟨h.1.local_of_determined_by h', fun a b hab ↦ h' a b (h.2 hab)⟩

theorem swapped_sample_pair_factors_through {Γ Δ : Type} (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy (commonRefinement Z' Z) (commonRefinement Z Z') := fun a b h ↦ by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [commonRefinement, h1, h2]

open Function Prod ValuedFiltration ResiduePreservingResampling FiniteDigitModels in
/-- The coordinate profile mass minus the inverse-fourth-power error is bounded by the reduced realization paired against its residue partition. -/
theorem profile_mass_le_reduced_pairing (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α), IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) → ∀ α : κ,
      logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - sc.T ^ (-4 : ℤ) ≤
        conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (fixedEntryIndex α))) := by
  obtain ⟨c₀, hc₀⟩ := exists_indep_lift_with_same_residue hH
  refine ⟨max c₀ 1, fun c hc cF w sc g comparisonBase σ p κ _ _ K N _ hN hStageModulusControl fixedEntryIndex hL α ↦ ?_⟩
  classical
  haveI : w.W.IsDense := w.toNumberFieldLocalShuktaData.extended_filtered_system_is_dense
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := exists_resampling_moduli_with_bounds K (le_trans (le_max_right _ _) hc) (hStageModulusControl α)
    (by linarith [sc.digit_base_log_and_length_bounds.1])
  obtain ⟨hSeqDefectEq, hOu, hSummandBaseCompatibility⟩ := locally_uniform_pair_iff.mp (uniform_coordinate_partition α hL)
  obtain ⟨m, R, hEventualFamilyBound, hNodeRadiusEq, hKernelCondition, hm⟩ := exists_indep_residue_fiber_index K hΓ (hStageModulusControl α) hSeqDefectEq
  have hPickAdjoint := fun a b h ↦ by
    have h' : Setoid.ker (fixedEntryIndex α) a b := h
    rw [← hKernelCondition] at h'
    exact h'
  have hUniformApproxWitness := fun a b h ↦ congrArg fst (hPickAdjoint a b h)
  have hRadiusLeX := fun a b h ↦ congrArg snd (hPickAdjoint a b h)
  have hResidueAndNoiseIndepOtherCoordinates :=
    hSummandBaseCompatibility.mono hPickAdjoint (fun _ _ h ↦ h)
  have h2 := (Indep.box_assoc_on_compatible_points (hResidueAndNoiseIndepOtherCoordinates.symm.mono (fun _ _ h ↦ h) (swapped_sample_pair_factors_through _ _)) hNodeRadiusEq.symm).1
  have hResidueIndepExternal :=
    h2.symm.mono (fun _ _ h ↦ h) (swapped_sample_pair_factors_through _ _)
  obtain ⟨L₀, hResampledCoordinateUniform, hReplacementResidueEqOriginal, hResampledCoordinateIndepExternal, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g comparisonBase σ p κ K α N hN hStageModulusControl fixedEntryIndex hL R hEventualFamilyBound.1 hResidueIndepExternal
  have hFiberNoiseIndepOtherCoordinates := hSummandBaseCompatibility.mono hRadiusLeX (fun _ _ h ↦ h)
  have hRescaledBudget := (Indep.box_assoc_on_compatible_points hResampledCoordinateIndepExternal hFiberNoiseIndepOtherCoordinates).2
  obtain ⟨fiberNoiseBlock, hNoiseBlockRepresentsFiber, hNoiseBlockCompatibleJointSample⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hEventualFamilyBound hRescaledBudget
  have hResampledOtherSamplesRelation :=
    hResampledCoordinateIndepExternal.mono (fun _ _ h ↦ h) (fun a b h ↦ congrArg snd h)
  have hU' :=
    uniform_of_fiberwise_coordinate_update fixedEntryIndex α (locally_uniform_pair_iff.mpr ⟨hResampledCoordinateUniform, hOu, hResampledOtherSamplesRelation⟩)
  have hEvaluationPointOffNodes : fiberNoiseBlock.IsLocalOffBlock (fun o β ↦ update fixedEntryIndex α L₀ β o) := compatible_block_of_sample_factor hNoiseBlockCompatibleJointSample (fun a b h ↦ by
    have h1 : L₀ a = L₀ b := congrArg fst h
    have h2 : ∀ β (hβ : β ≠ α), fixedEntryIndex β a = fixedEntryIndex β b := fun β hβ ↦ congrFun (congrArg snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [update_self]
      exact h1
    · simp only [update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨hReferenceFamilyFlatOrBound, hDualWeightPairing⟩ := context_realization_off_block_pairing K N hN (update fixedEntryIndex α L₀) hU' fiberNoiseBlock hEvaluationPointOffNodes
  obtain ⟨coordinateSampleBlock, hCoordinateBlockRepresentsSample, hCoordinateBlockCompatibleOtherSamples⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hSeqDefectEq hSummandBaseCompatibility
  have hOriginalRealizationBlockCompatible := context_realization_compatible_block K N hN fixedEntryIndex hL α coordinateSampleBlock hCoordinateBlockRepresentsSample hCoordinateBlockCompatibleOtherSamples
  have hStepSuccLeI : fiberNoiseBlock.top w.W = kernelPartitionFiltration w.W R := by unfold DigitBlock.top kernelPartitionFiltration; rw [hNoiseBlockRepresentsFiber]
  have hLogScaleLowerBound : coordinateSampleBlock.top w.W = kernelPartitionFiltration w.W (fixedEntryIndex α) := by unfold DigitBlock.top kernelPartitionFiltration; rw [hCoordinateBlockRepresentsSample]
  have hReducedCoordinateLocal : Loc (reduceModularSample p (fixedEntryIndex α)) := hSeqDefectEq.1.local_of_determined_by hUniformApproxWitness
  have hCoordinatePartitionEqResidueBoxNoise : kernelPartitionFiltration w.W (fixedEntryIndex α) = kernelPartitionFiltration w.W (reduceModularSample p (fixedEntryIndex α)) ⊞₂ fiberNoiseBlock.top w.W := by
    rw [hStepSuccLeI, ← (partition_joint_eq_box_of_indep (W := w.W) hNodeRadiusEq).1]
    unfold kernelPartitionFiltration
    rw [hKernelCondition]
  have hLeadingTermCondition : IsDeterminedBy (reduceModularSample p (fixedEntryIndex α)) (fun o ↦ (L₀ o, fun β : {β // β ≠ α} ↦ fixedEntryIndex β o)) := by
    rw [← hReplacementResidueEqOriginal]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg fst h
    simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, h1]
  have hNoiseBlockCompatibleResidue : fiberNoiseBlock.IsLocalOffBlock (reduceModularSample p (fixedEntryIndex α)) := compatible_block_of_sample_factor hNoiseBlockCompatibleJointSample hLeadingTermCondition
  have hDomOrthOne : IsSplitAlongFiltration (fiberNoiseBlock.top w.W) (fiberNoiseBlock.negateInput w.W) (kernelPartitionFiltration w.W (reduceModularSample p (fixedEntryIndex α))) :=
    (embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData fiberNoiseBlock (IsFiniteSupportFiltrationImage.replication_bound (finite_support_image_of_local_expansion hReducedCoordinateLocal)) (IsFixedOverVariable.complCoordPartition (partitionFiltration_fixed_by_stabilizer hReducedCoordinateLocal) hNoiseBlockCompatibleResidue)).1
  have hScaleProductBound : IsSplitAlongFiltration (fiberNoiseBlock.top w.W) (fiberNoiseBlock.negateInput w.W) (fiberNoiseBlock.top w.W) := by
    have hon := block_support_of_input_fixed (W := w.W) hNoiseBlockRepresentsFiber (partitionFiltration_fixed_by_stabilizer hEventualFamilyBound.1)
    rw [← hStepSuccLeI] at hon
    exact block_compatible_of_finite_support w.toNumberFieldLocalShuktaData fiberNoiseBlock hon
  have hNodeCountLeX : IsSplitAlongFiltration (fiberNoiseBlock.top w.W) (fiberNoiseBlock.negateInput w.W) (kernelPartitionFiltration w.W (fixedEntryIndex α)) := by
    rw [hCoordinatePartitionEqResidueBoxNoise]
    exact block_compatible_box_add w.toNumberFieldLocalShuktaData fiberNoiseBlock hDomOrthOne hScaleProductBound
  have hPreservedCondition := block_top_and_opposite w.toNumberFieldLocalShuktaData fiberNoiseBlock
  have hDistAfterCommonBox : kernelPartitionFiltration w.W (fixedEntryIndex α) ⊞₂ fiberNoiseBlock.negateInput w.W = kernelPartitionFiltration w.W (reduceModularSample p (fixedEntryIndex α)) := by
    rw [hCoordinatePartitionEqResidueBoxNoise]
    exact hPreservedCondition.box_box_opposite_cancel hDomOrthOne
  have hrR : IsOppositeFiltration (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) (w.reduceFiltration p (fiberNoiseBlock.top w.W)) := by
    have h := reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p fiberNoiseBlock 1
    simp only [one_smul] at h
    exact h.symm
  have hNoiseDualReplicable : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (fiberNoiseBlock.negateInput w.W) := finite_support_image_negate_input fiberNoiseBlock
  have hNoiseBlockTopReplicable : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (fiberNoiseBlock.top w.W) := by rw [hStepSuccLeI]; exact finite_support_image_of_local_expansion hEventualFamilyBound.1
  have hNoiseDualBoxTopEqZero : fiberNoiseBlock.negateInput w.W ⊞₂ fiberNoiseBlock.top w.W = 0 := block_complement_box_top_zero fiberNoiseBlock
  obtain ⟨-, -, hResiduePairingWithNoiseAfterReduction⟩ := reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p hNoiseDualReplicable hNoiseBlockTopReplicable hPreservedCondition.symm hNoiseDualBoxTopEqZero hNodeCountLeX.symm hrR
  have hReducedResiduePartitionFormula : kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (fixedEntryIndex α)) =
      w.reduceFiltration p (kernelPartitionFiltration w.W (fixedEntryIndex α)) ⊞₂ w.reduceFiltration p (fiberNoiseBlock.negateInput w.W) := by
    rw [← rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hReducedCoordinateLocal, ← hDistAfterCommonBox, hResiduePairingWithNoiseAfterReduction]
  have hDualPushMeanZero : coordinateSampleBlock.top w.W ⊞₂ coordinateSampleBlock.negateInput w.W = 0 := by rw [cone_box_comm]; exact block_complement_box_top_zero coordinateSampleBlock
  have hCoordinateBlockTopReplicable : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (coordinateSampleBlock.top w.W) := by rw [hLogScaleLowerBound]; exact finite_support_image_of_local_expansion hSeqDefectEq.1
  have hReducedCoordinateBlockDualPair : IsOppositeFiltration (w.reduceFiltration p (coordinateSampleBlock.top w.W)) (w.reduceFiltration p (coordinateSampleBlock.negateInput w.W)) := by
    have h := reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p coordinateSampleBlock 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, hCoordinatePairingAfterReduction, -⟩ := reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p hCoordinateBlockTopReplicable (finite_support_image_negate_input coordinateSampleBlock) (block_top_and_opposite w.toNumberFieldLocalShuktaData coordinateSampleBlock) hDualPushMeanZero hOriginalRealizationBlockCompatible hReducedCoordinateBlockDualPair
  have hSummationOrLowerBound : logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - (sc.T ^ 5)⁻¹ ≤
      conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (w.reduceFiltration p (kernelPartitionFiltration w.W (fixedEntryIndex α))) := by
    rw [← hLogScaleLowerBound, hCoordinatePairingAfterReduction, hLogScaleLowerBound]
    exact profile_mass_le_coordinate_pairing K N hN fixedEntryIndex hL α
  obtain ⟨-, hZeroPairingOrReductionStep, -⟩ := reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p hNoiseDualReplicable hNoiseBlockTopReplicable hPreservedCondition.symm hNoiseDualBoxTopEqZero hReferenceFamilyFlatOrBound.symm hrR
  have hReducedUpdatedNoiseDualPairingZero : conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (update fixedEntryIndex α L₀))) (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) = 0 := by
    rw [hZeroPairingOrReductionStep, cone_pairing_comm]
    exact hDualWeightPairing
  have hHundredLeTime : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.outer_scale_ge_hundred (le_self_pow₀ (by linarith [K.outer_scale_ge_hundred]) (by norm_num))
  have hComparisonBaseGeHundred : comparisonBase ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.outer_scale_ge_hundred]) (by norm_num)
  have hLogMultiplicityUpper : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ comparisonBase := (hStageModulusControl α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have hNormPreservation : radialNorm (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) ≤ sc.T := by
    rw [reduce_block_opposite_eq w.toNumberFieldLocalShuktaData p fiberNoiseBlock, (opposite_box_norm_pairing_dist (DigitBlock.opposite_pairs (W := w.A.res p.1.P) fiberNoiseBlock)).1]
    have htop : fiberNoiseBlock.top (w.A.res p.1.P) = kernelPartitionFiltration (w.A.res p.1.P) R := by unfold DigitBlock.top kernelPartitionFiltration; rw [hNoiseBlockRepresentsFiber]
    have hsq : radialNorm (fiberNoiseBlock.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, norm_sq_partitionFiltration hEventualFamilyBound.1, hEventualFamilyBound.H, Fintype.card_fin]
      exact hLogMultiplicityUpper
    have h0 := radial_norm_nonneg (fiberNoiseBlock.top (w.A.res p.1.P))
    nlinarith
  have hlip := MetricCone.cone_pairing_sub_le_norm_mul_dist (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (update fixedEntryIndex α L₀)))
    (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex))
  rw [cone_pairing_comm (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (update fixedEntryIndex α L₀))), hReducedUpdatedNoiseDualPairingZero] at hlip
  have hProductEstimate : radialNorm (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) *
      dist (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (update fixedEntryIndex α L₀))) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul hNormPreservation hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) := by
    rw [cone_pairing_comm]
    linarith
  have hTimeScalePos : 0 < sc.T := by linarith
  have hPowerNormalization : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hDistanceBudgetMulScaleEq : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have hOutputRelation : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have hSecondDerivedBound : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [hOutputRelation, hSecondDerivedBound]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [hReducedResiduePartitionFormula]
  calc logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - sc.T ^ (-4 : ℤ)
      ≤ (logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [hPowerNormalization, hDistanceBudgetMulScaleEq]; linarith
    _ ≤ conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (w.reduceFiltration p (kernelPartitionFiltration w.W (fixedEntryIndex α))) +
          conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (w.reduceFiltration p (fiberNoiseBlock.negateInput w.W)) := add_le_add hSummationOrLowerBound hb
    _ ≤ _ := pairing_sum_le_pairing_box _ _ _

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
