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

open Function Prod ValuedFiltration ResiduePreservingResampling FiniteDigitModels in
/-- The coordinate profile mass minus the inverse-fourth-power error is bounded by the reduced realization paired against its residue partition. -/
theorem profile_mass_le_reduced_pairing (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α), IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) → ∀ α : κ,
      logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - sc.T ^ (-4 : ℤ) ≤
        conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (fixedEntryIndex α))) := by
  open DigitProbabilityLemmas FrobeniusShiftComparison.SpliceComplements ResidueSubtractionPairing in
  obtain ⟨c₀, hc₀⟩ := exists_indep_lift_with_same_residue hH
  refine ⟨c₀ + 1, fun c hc cF w sc g comparisonBase σ p κ _ _ K N _ hN hS X hL α ↦ ?_⟩
  have := w.extended_filtered_system_is_dense
  obtain ⟨hX, hE, hXE⟩ := locally_uniform_pair_iff.1 (uniform_coordinate_partition α hL)
  obtain ⟨m, R, hR, hρR, hk, hm⟩ := exists_indep_residue_fiber_index K (exists_resampling_moduli_with_bounds K (by omega) (hS α) (by linarith [sc.seven_le_upperY])).choose_spec.choose_spec.2.2.2.1 (hS α) hX
  have hRE := hXE.mono hk.ge (determined_by_refl _)
  obtain ⟨L₀, hL₀, hρ, hI, hdist⟩ := hc₀ c (by omega) cF w sc g comparisonBase σ p κ K α N hN hS X hL R hR.1
    ((hRE.symm.box_assoc_on_compatible_points hρR).2.mono (determined_by_refl _) fun _ _ ↦ congrArg Prod.swap)
  obtain ⟨B, hB, hBo⟩ := hR.exists_lift_of_slice_tuple_mem_up (hI.box_assoc_on_compatible_points (hRE.mono (FiniteDigitModels.determined_by_pair_right _ _) (determined_by_refl _))).2
  have hO := block_top_and_opposite w.toNumberFieldLocalShuktaData B
  have hD := DigitBlock.compatible_of_generated_away_block (W := w.W)
    ((partitionFiltration_fixed_by_stabilizer hρR.1).complCoordPartition (block_compatible_of_factors_through hBo (hρ ▸ fun _ _ h ↦ reduce_sample_eq_of_value_eq p _ (congrArg fst h))))
  have hT := sc.hundred_le_scale
  set T := sc.T
  have hNorm : radialNorm (w.reduceFiltration p (B.negateInput w.W)) ≤ T := by
    rw [(w.reduceFiltration_mean_eq p _).2, (opposite_box_norm_pairing_dist hO).1]
    nlinarith [radial_norm_nonneg (B.top w.W), show radialNorm (B.top w.W) ^ 2 ≤ T by
      rw [hB.top, norm_sq_partitionFiltration hR.1, hR.H, Fintype.card_fin]
      linarith [K.T_eq, le_self_pow₀ (K.outer_scale_ge_hundred.trans' (by norm_num)) (by norm_num : 30 ≠ 0), (hS α).2.2.2, (Real.log_le_log (by simpa using (R default).pos) hm).trans_eq (Real.log_pow _ _)]]
  rw [← rational_filtration_pairing_bound _ p hρR.1, ← hO.box_box_opposite_cancel hD, (reduce_compatible_box_and_pairing _ p (finite_support_image_negate_input B)
    (by rw [hB.top]; exact finite_support_image_of_local_expansion hR.1) hO.symm hO.symm (hO.is_split_along_box hD hO.is_split_along_opposite_left).symm
    (by simpa using (reduced_scaled_block_pair_is_opposite _ p B 1).symm)).2.2, hB.top,
    ← (partition_joint_eq_box_of_indep hρR).1, kernelPartitionFiltration, hk, ← kernelPartitionFiltration]
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  unfold NumberFieldLocalShuktaData.reduceFiltration at hdist hNorm ⊢
  linarith [(profile_mass_le_coordinate_pairing K N hN X hL α).trans ((w.res p).reduceFiltration_norm_eq _ _),
    ((cone_pairing_comm _ _).trans (context_realization_off_block_pairing K N hN (update X α L₀) (uniform_of_fiberwise_coordinate_update X α
      (locally_uniform_pair_iff.2 ⟨hL₀, hE, hI.mono (determined_by_refl _) (FiniteDigitModels.determined_by_pair_right _ _)⟩)) B
      (block_compatible_of_factors_through hBo fun a b h ↦ by
        funext β
        rcases eq_or_ne β α with rfl | hβ
        · simpa using congrArg fst h
        · simpa [hβ] using congrFun (congrArg snd h) ⟨β, hβ⟩)).2).symm.trans_le ((w.res p).reduceFiltration_norm_eq _ _),
    (ShuktaAnalysis.cone_pairing_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul hdist hNorm (radial_norm_nonneg _) (dist_nonneg.trans hdist)),
    show (T ^ 5)⁻¹ + 6 * (4 * T ^ (-9 : ℤ)) * T ≤ T ^ (-4 : ℤ) by
      field_simp; nlinarith only [pow_le_pow_left₀ (by norm_num) hT 3, hT]]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
