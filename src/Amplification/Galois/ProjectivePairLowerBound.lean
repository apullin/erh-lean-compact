module

public import Amplification.Galois.StepTruncationTransfer
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Lifts.ShiftedStepProfiles

/-! Transfers a lower bound from total logarithmic valuation to projective pairings with a loss controlled by the approximation error. -/

@[expose] public section

open scoped NNReal
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations MetricCone

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) {sc : DigitApproximationScales}

set_option maxHeartbeats 800000 in
/-- The projective approximation controls the loss in the pairing lower bound derived from the total log valuation. -/
theorem HasApproximateProjectivePair.pairing_lower_bound_of_projective_pair {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X) :
    |conePairing (J.Y X) (kernelPartitionFiltration w.W X) - logTotalValuation sc.n a| ≤ 100 * sc.e * sc.T := by
  have := sc.errorParam_le_one_div_hundred
  cases sc
  expose_names
  have := le_trans hundred_le_scale scale_le_size_bound
  let x := J.Y X
  let z := kernelPartitionFiltration w.W X

  -- The cutoff estimate lets us use T itself as a bound on the partition norm.
  have hz : radialNorm z ≤ T := by
    apply le_of_sq_le_sq
    simp [z, norm_sq_partitionFiltration hX.1, hX.H]
    all_goals nlinarith [J.log_modulus_le_budget]

  -- If the claim fails, every good reduction shortens the distance by at least 14e.
  -- Transferring that bound back adds only 13e, a contradiction.
  by_contra bad
  refine' not_le_of_gt _ (dist_le_of_most_reductions_close w (η := dist x z - 14 * e)
    (J.approx X hX)
    (pairing_bound_of_scaled_comparison w (kernel_partition_admissible_of_local hX.1)
      _ entropy_drop_pos _ hz)
    entropy_drop_pos _ _ _ _ J.prime_support_in_coordinates
    (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (J.names X hX) _ _)
    (ProjectivePairScaleBounds.projective_budget_le_of_cutoff_bounds
      hundred_le_scale scale_le_size_bound entropy_drop_pos error_le_scale_bound
      weight_normalizer_ge_error_ratio _ le_rfl _ le_rfl _ hc _ _ rfl rfl))
  rw [mul_div_cancel₀, Real.sqrt_sq]
  any_goals positivity
  any_goals linarith! [card_basis_index_le_field_constant w]
  bound

  intro P hP hQ
  contrapose! bad
  have hcoord := J.prime_support_in_coordinates hP
  cases' J.projective_pair_dist_le_on_special_fiber w hX hP hQ with E fiber
  have := le_trans (abs_pairing_sub_le_norm_mul_dist (reducedSubspaceHom w P z) ..)
    (mul_le_mul_of_nonneg_left fiber.1 dist_nonneg)

  -- Reduction preserves both radial norms, so the pairing changes by half
  -- the difference of the squared distances.
  have := J.radial_norm_le_support_radius w hX
  have := abs_dist_sub_le x 0 z
  have := dist_reduced_subspace_hom_le w P x z
  simp_all [conePairing, reduced_subspace_hom_mean_norm w hcoord,
    ← reduced_subspace_hom_partition w hcoord hX.1]
  simp_all [dist_comm, z, kernelPartitionFiltration, radialNorm, abs_le, mul_div_assoc]
  constructor
  all_goals
    nlinarith [show e / T ≤ e by bound,
      show √T < T by
        simp
        linarith]

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
