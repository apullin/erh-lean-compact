module

public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Lifts.ShiftedStepProfiles
public import Amplification.Galois.StepTruncationTransfer
public import Amplification.Galois.ProjectivePairLowerBound
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Profiles.FiberFieldExpansion
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import ShuktaDegree.AdelicConstruction
public import Amplification.Windows.InterpolationScales
public import Shukta.AnalyticPrerequisites

/-! Uses finite probes and projective scale bounds to control local point families and transfer prime-weighted convolution errors to global distance bounds. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) {sc : DigitApproximationScales}

theorem ShuktaAnalyticData.exists_projective_comparison_of_profile (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a} (ha : IsBoundedDecreasingDigitProfile n a) {E} (hE : IsLocallyUniform E) (B : DigitBlock) :
    -Cone.totalValuation P n a ≤ conePairing (w.toRationalShuktaData.specialFiberDigitFiltration P n a E) (B.negateInput (w.A.res P)) :=
  w.toRationalShuktaData.exists_projective_comparison_of_profile P hP ha hE B

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_comparison_error_le {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) {X} (hX : IsLocallyUniform X) (B : DigitBlock) :
    sc.ω.HasSmallExceptionalPrimeWeight sc.e fun P ↦ dist (w.reducedSubspaceHom P (J.Y X)) (w.reducedSubspaceHom P (B.negateInput w.W)) ≤
      sc.e + √((radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a) := by
  have hN := J.names X hX
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp := J.prime_support_in_coordinates (Finset.mem_coe.2 hP)
  obtain ⟨E, hLeadingTermCondition⟩ := w.exists_approx_uniform_reduction hSp (n := sc.n) (β := β) hX
  have hE : w.IsApproximateUniformReduction P sc.n sc.τ E (fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)) := by
    refine IsApproximateUniformReduction.mono hLeadingTermCondition ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hWindowBaseLtPrime := (sc.has_bounded_filtration_support P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have hPrimePowerComparison : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hWindowBaseLtPrime _
    have hConvolutionClosed := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
    have hYStrict := le_trans (by positivity) hPrimePowerComparison
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.reducedSubspaceHom P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have hReductionComparison : w.reducedSubspaceHom P (B.negateInput w.W) = B.negateInput (w.A.res P) := by
    unfold DigitBlock.negateInput
    rw [w.reduced_subspace_hom_renaming hSp, w.reduced_subspace_hom_support_compl hSp]
  have hnB : radialNorm (B.negateInput (w.A.res P)) = radialNorm (B.negateInput w.W) := by
    rw [← hReductionComparison]; exact (w.reduced_subspace_hom_mean_norm hSp _).2
  rw [hReductionComparison]
  have h7 := sc.ω.seven_le_supported_prime P hP
  have hTotalValuationComparison : Cone.totalValuation P sc.n a = logTotalValuation sc.n a :=
    log_modulus_bound_of_projective_cutoff w.explicit_digit_interval_criteria P J.prefixAggregate.1 J.supp (sc.has_bounded_filtration_support P hP).1
  have hpos : -logTotalValuation sc.n a ≤ conePairing c (B.negateInput (w.A.res P)) := by
    subst hc
    have h := w.exists_projective_comparison_of_profile P h7 J.prefixAggregate (IsApproximateUniformReduction.unitIntervalMeasure hE) B
    rw [hTotalValuationComparison] at h
    exact h
  have hnc : radialNorm c ≤ radialNorm (J.Y X) + sc.e := by
    have hDistanceComparison := dist_triangle c (w.reducedSubspaceHom P (J.Y X)) 0
    have hNormalizationStep : dist c (w.reducedSubspaceHom P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : radialNorm c = dist c 0 := rfl
    have hr0 : radialNorm (w.reducedSubspaceHom P (J.Y X)) = dist (w.reducedSubspaceHom P (J.Y X)) 0 := rfl
    have hr : radialNorm (w.reducedSubspaceHom P (J.Y X)) = radialNorm (J.Y X) := (w.reduced_subspace_hom_mean_norm hSp _).2
    linarith
  have hdc : dist c (B.negateInput (w.A.res P)) ≤
      √((radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_pairing, hnB]
    have h0 := radial_norm_nonneg c
    nlinarith
  calc dist (w.reducedSubspaceHom P (J.Y X)) (B.negateInput (w.A.res P))
      ≤ dist (w.reducedSubspaceHom P (J.Y X)) c + dist c (B.negateInput (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a) :=
        add_le_add h1 hdc

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ProjectivePairScaleBounds
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrations.DigitProbability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Real in
set_option maxHeartbeats 800000 in
/-- The scale and cutoff bounds give a distance estimate for the projective approximation. -/
theorem projective_dist_le_of_scale_bounds (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X) (B : DigitBlock)
    (hB : radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -logTotalValuation sc.n a - 100 * sc.e * sc.T ^ 2 ≤ conePairing (J.Y X) (B.negateInput w.W) := by
  have hT := sc.hundred_le_scale
  have hTopPowFourLeG := sc.scale_le_size_bound
  have he := sc.entropy_drop_pos
  have he1 := sc.error_le_scale_bound
  have hTargetNonzero : 0 < sc.T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hTimeErrorComparison : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTargetNonzero] at he1
  have hErrorLeHundredth : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTargetNonzero (by norm_num)]; linarith)
  have hLevelCastBound : sc.e ≤ 1 := by linarith
  have hnn :=
    (opposite_box_norm_pairing_dist (DigitBlock.opposite_pairs (W := w.W) B)).1
  have hN : radialNorm (B.negateInput w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := radial_norm_nonneg (B.top w.W)
    nlinarith
  have hScalarNeZero : 0 ≤ radialNorm (B.negateInput w.W) := radial_norm_nonneg _
  have hFa := dist_scaled_comparison_le_of_error w B hSummationOrLowerBound he hLevelCastBound hN
  have hProjectiveLiftExists := J.approx X hX
  have hM := J.projective_comparison_error_le w hX B
  have hGridRadiusPos : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hConstantLeThreshold := hc
  have hd := le_trans w.card_basis_index_le_field_constant hConstantLeThreshold
  have hSampleOrCouplingBound := projective_budget_le_of_cutoff_bounds (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hTopPowFourLeG he he1 sc.weight_normalizer_ge_error_ratio hGridRadiusPos le_rfl
    hTargetNonzero.le le_rfl (by linarith [w.card_basis_index_pos.le, w.card_basis_index_le_field_constant]) hConstantLeThreshold (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hTotalPositive : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have hFailureOrResidueRatioLe := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.fieldConstant * (sc.T + 1) +
      w.fieldConstant * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.exists_approximate_projective_pair hProjectiveLiftExists hFa he hS1 hS2 hK0 sc.ω J.prime_support_in_coordinates hM hFailureOrResidueRatioLe
  have hPositiveMargin : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have hProjectiveCutoffDenomNe : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hProjectiveCutoffDenomNe]]
    exact sqrt_sq he.le
  rw [hPositiveMargin] at key
  have hNormNonzeroOrSign : 0 ≤ logTotalValuation sc.n a := by
    unfold logTotalValuation
    refine Finset.sum_nonneg fun m _ ↦ setIntegral_nonneg measurableSet_Ioi fun μ hμ ↦ ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hSupportingCondition : 0 ≤ radialNorm (J.Y X) := radial_norm_nonneg _
  have hA := J.radial_norm_le_support_radius w hX
  have hsq := sq_sqrt hTargetNonzero.le
  have hTenLeSqrtTime : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hT
  have hSqrtTimeLeTimeDivTen : √sc.T ≤ sc.T / 10 := by nlinarith
  have hRoutedLoadUpper : logTotalValuation sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.pairing_lower_bound_of_projective_pair w hc hX
    have hSecondEntropyBound : H X ≤ sc.T := by
      have h1 := entropy_le_log_fintype_card hX.1
      rw [w.card_modular_basis_coordinates, Nat.cast_pow, log_pow] at h1
      exact h1.trans J.log_modulus_le_budget
    have hLineNormSq : radialNorm (kernelPartitionFiltration w.W X) ^ 2 = H X := norm_sq_partitionFiltration hX.1
    have hInputPartitionNormLeScale : radialNorm (kernelPartitionFiltration w.W X) ≤ √sc.T := by
      apply le_sqrt_of_sq_le; linarith
    have hip : conePairing (J.Y X) (kernelPartitionFiltration w.W X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (conePairing (J.Y X) (kernelPartitionFiltration w.W X))
      have hcs' := abs_cone_pairing_le_mul_norm (J.Y X) (kernelPartitionFiltration w.W X)
      have hProductEstimate :=
        mul_le_mul hA hInputPartitionNormLeScale (radial_norm_nonneg _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have hScaleLowerBound : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a) with hQuotientOrIndexSetDef
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hComplexSumBound : s ^ 2 = (radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a :=
    sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [hNormNonzeroOrSign]))
  have hDerivedScaleLower : s ≤ 2 * sc.T := by
    have hPerturbedInputNormSqLe : (radialNorm (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, hLevelCastBound]) 2
    have hTwoSqrtTimeAddOneSq : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : radialNorm (B.negateInput w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hScalarNeZero hN 2
    have hArithmeticRewrite : (radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have hCorrespondenceTransfer : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [hPerturbedInputNormSqLe, hTwoSqrtTimeAddOneSq, hN2, hRoutedLoadUpper, hSqrtTimeLeTimeDivTen]
    rw [hQuotientOrIndexSetDef, show 2 * sc.T = √((2 * sc.T) ^ 2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt hArithmeticRewrite
  have hPointwiseFormula : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have hApproximationRadiusSqEq : s ^ 2 = radialNorm (J.Y X) ^ 2 + 2 * (radialNorm (J.Y X) * sc.e) + sc.e * sc.e +
      radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a := by rw [hComplexSumBound]; ring
  have h1 : radialNorm (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hDerivedScaleLower he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hErrorLeHundredth he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtTimeLeTimeDivTen he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left hSummationOrLowerBound hTargetNonzero.le; linarith) he.le
    linarith
  have hTerminalRelation : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left hSummationOrLowerBound he.le
    linarith
  have hErrorTimeNonneg : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, hPointwiseFormula, hApproximationRadiusSqEq, h1, h2, h3, h4, h5, hTerminalRelation, hErrorTimeNonneg, e1, e2]


end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ProjectivePairScaleBounds
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrations.DigitProbability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) {sc : DigitApproximationScales}

/-- The approximate projective pair controls the distance for the convolved partition filtration. -/
theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_dist_le_for_partition_box {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X) :
    |conePairing (J.Y X) (kernelPartitionFiltration w.W X) - logTotalValuation sc.n a| ≤ 100 * sc.e * sc.T := J.pairing_lower_bound_of_projective_pair w hc hX

open Real in
/-- The comparison with the partition convolution transfers the pairing estimate to the approximate projective pair. -/
theorem ShuktaAnalyticData.HasApproximateProjectivePair.pairing_bound_for_projective_box {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ conePairing (J.Y X) (kernelPartitionFiltration w.W Z) := by
  have hT := sc.hundred_le_scale
  have hTopPowFourLeG := sc.scale_le_size_bound
  have he := sc.entropy_drop_pos
  have he1 := sc.error_le_scale_bound
  have hTargetNonzero : 0 < sc.T := by linarith
  have hTimeErrorComparison : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTargetNonzero] at he1
  have hErrorLeHundredth : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTargetNonzero (by norm_num)]; linarith)
  have hLevelCastBound : sc.e ≤ 1 := by linarith
  have hsq := sq_sqrt hTargetNonzero.le
  have hTenLeSqrtTime : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hT
  have hScaleComparisonBound : 1 ≤ √sc.T := by linarith
  have hSqrtTimeLeTimeDivTen : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := scaled_comparison_norm_le w integerNodeProjectiveConv hScaleComparisonBound he hLevelCastBound hN2
  rw [hsq] at hFa
  have hProjectiveLiftExists := J.approx X hX
  have hM := J.radial_norm_le_of_projective_pair w hX integerNodeProjectiveConv
  have hGridRadiusPos : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hEnlargedCutoffUpper : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have hConstantLeThreshold := hc
  have hd := le_trans w.card_basis_index_le_field_constant hConstantLeThreshold
  have hSqrtOrPowerScaleRelation : √sc.T ≤ sc.T := by nlinarith
  have hSampleOrCouplingBound := ProjectivePairScaleBounds.projective_budget_le_of_cutoff_bounds (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hTopPowFourLeG he he1 sc.weight_normalizer_ge_error_ratio hGridRadiusPos hEnlargedCutoffUpper
    (sqrt_nonneg _) hSqrtOrPowerScaleRelation (by linarith [w.card_basis_index_pos.le, w.card_basis_index_le_field_constant]) hConstantLeThreshold (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hTotalPositive : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have hFailureOrResidueRatioLe := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.fieldConstant * (√sc.T + 1) +
      w.fieldConstant * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.exists_approximate_projective_pair hProjectiveLiftExists hFa he hS1 hS2 hK0 sc.ω J.prime_support_in_coordinates hM hFailureOrResidueRatioLe
  have hPositiveMargin : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have hProjectiveCutoffDenomNe : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hProjectiveCutoffDenomNe]]
    exact sqrt_sq he.le
  have hNodeFrameOrNormIdentity : radialNorm (kernelPartitionFiltration w.W Z) ^ 2 = H Z := norm_sq_partitionFiltration integerNodeProjectiveConv
  rw [hPositiveMargin, hNodeFrameOrNormIdentity] at key
  have hSupportingCondition : 0 ≤ radialNorm (J.Y X) := radial_norm_nonneg _
  have hA := J.radial_norm_le_support_radius w hX
  have hOriginOrSign : 0 ≤ H Z := by rw [← hNodeFrameOrNormIdentity]; positivity
  have hComplexSumBound : √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (radialNorm (J.Y X) + sc.e) ^ 2 + H Z :=
    sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) := sqrt_nonneg _
  have hPerturbedInputNormSqLe : (radialNorm (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, hLevelCastBound]) 2
  have hTwoSqrtTimeAddOneSq : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have hDerivedScaleLower : √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have hArithmeticRewrite : (radialNorm (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have hThreeSqrtTimeSq : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [hThreeSqrtTimeSq]
      linarith only [hPerturbedInputNormSqLe, hTwoSqrtTimeAddOneSq, hH, hSqrtTimeLeTimeDivTen, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt hArithmeticRewrite
  have hPointwiseFormula : (sc.e + √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have hApproximationRadiusSqEq : √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      radialNorm (J.Y X) ^ 2 + 2 * (radialNorm (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [hComplexSumBound]; ring
  have h1 : radialNorm (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hDerivedScaleLower he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hErrorLeHundredth he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtTimeLeTimeDivTen he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have hErrorTimeNonneg : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, hPointwiseFormula, hApproximationRadiusSqEq, h1, h2, h3, h4, h5, hErrorTimeNonneg]

/-- The input norm and the entropy of the additional partition bound the squared comparison radius. -/
theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_radius_sq_le_of_entropy {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) (B : DigitBlock)
    (hB : radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -logTotalValuation sc.n a - 100 * sc.e * sc.T ^ 2 ≤ conePairing (J.Y X) (B.negateInput w.W) := ProjectivePairScaleBounds.projective_dist_le_of_scale_bounds w J hc hX B hB

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
@[expose] public section

open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Finset Real in
/-- The individual probe estimates imply the summed bound for each local point family. -/
theorem local_point_sum_le_of_probe_bounds {σ} s {N : ℕ} (hs : s.card ≤ N) (p : σ → w.W.M.F)
    (hp0 : ∀ i ∈ s, (p i).slopeMoment = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.HasNearbyRationalFiltration (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (∑ i ∈ s, B i + N * w.fieldConstant * S * log (2 * S / δ)) ∧
      dist v (finsetBoxFold s p) ≤ E ∧ ∀ ν : w.PrimeLocalPointFamily,
        w.localPointAdjustedFiltrationDegree ν v ≤ ∑ i ∈ s, (B i - digitBoxSum ν (p i)) + N * w.fieldConstant * S * log (2 * S / δ) +
          E * w.weightedLocalPointDistance ν := by
  classical
  have data_const_le_T : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hLeadingTermCondition : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  let limitMeasure : w.PrimeLocalPointFamily := ⟨∅, fun _ ↦ ShiftedLatticeFiltration.o, fun q ↦ (w.toPlaceEmbedding q).defect_base_pow_eq_zero⟩
  have hReplicationNormalization : ∀ y : w.W.M.F, w.localPointAdjustedFiltrationDegree limitMeasure y = w.numberFieldFiltrationDegree y := fun y ↦ by simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, limitMeasure]
  rcases s.eq_empty_or_nonempty with rfl | hSideCondition
  · have hK : 0 ≤ (N : ℝ) * w.fieldConstant * S * log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have hCubicGrowthBound : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ log (2 * S / δ) := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [sum_empty] at hLeadingTermCondition ⊢
    refine ⟨0, (Ext.IsRat.inducedConstruction (h := w.toExt)).mono (by linarith) (by linarith), ?_, fun ν ↦ ?_⟩
    · simp [finsetBoxFold]
      linarith
    · rw [finite_support_bound_of_reindexing]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (filtration_bound_of_equivariant_arrow ν)
      linarith
  · have hN1 := le_trans (card_pos.mpr hSideCondition) hs
    have hSampleCountComparison : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hCubicGrowthBound : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ w.fieldConstant * S * log (2 * S / δ) :=
      mul_nonneg (mul_nonneg data_const_le_T hS0) (log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.W.M.F, w.IsFinitelyGeneratedFiltration q ∧ IsBoundedGridFiltration q δ (R + 2) ∧ w.numberFieldFiltrationDegree q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.slopeMoment| ≤ 2 * δ := fun i hi ↦ exists_supported_vector_of_rank_bound w (hp i hi) hδ hδ1
    choose! q hq using key
    have hFiniteReindexingSpecification := finite_reindexing_with_uniform_bound w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.W.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f ↦ by
      rw [List.map_map]
      exact sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using hSideCondition.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = finsetBoxFold s q := rfl
    rw [hy, hlen] at hFiniteReindexingSpecification
    obtain ⟨hfin, hReindexedFiltrationControl, hUniformLocalPointEstimate⟩ := hFiniteReindexingSpecification
    have hIntegratedFormula : |(finsetBoxFold s q).slopeMoment| ≤ 2 * N * δ := by
      rw [digit_filtration_sum_compat]
      calc |∑ i ∈ s, (q i).slopeMoment| ≤ ∑ i ∈ s, |(q i).slopeMoment| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := sum_le_sum fun i hi ↦ (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have hSelectedPointEstimate : dist (finsetBoxFold s q) (finsetBoxFold s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (finsetBoxFold s q) (finsetBoxFold s p) ≤ ∑ i ∈ s, dist (q i) (p i) := dist_finset_box_fold_le_sum s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := sum_le_sum fun i hi ↦ (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          ring
    have hPointwiseLocalProbeBound : ∀ ν : w.PrimeLocalPointFamily, ∀ i ∈ s,
        w.localPointAdjustedFiltrationDegree ν (q i) ≤ B i - digitBoxSum ν (p i) + (e i + 2 * δ) * w.weightedLocalPointDistance ν := by
      intro ν i hi
      have h1 := (abs_le.mp (rank_bound_of_equivariant_arrow ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (filtration_bound_of_equivariant_arrow ν)
      have h3 := (hq i hi).2.2.1
      rw [sum_rank_error_le_of_reindexing]
      linarith
    have hm := hReindexedFiltrationControl hne'
    have hr : HasBoundedSlopeRange (finsetBoxFold s q) S := HasBoundedSlopeRange.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
    have hTwiceRadiusSqPos : 2 * N * δ ≤ S := by rw [hS]; nlinarith
    have h4 :=
      mul_le_mul_of_nonneg_right hcard hK
    refine ⟨(finsetBoxFold s q).centerBySlopeMoment, (Ext.IsRat.centerBySlopeMoment hfin hr).mono (by linarith) ?_, ?_, fun ν ↦ ?_⟩
    · have h := hUniformLocalPointEstimate limitMeasure
      rw [hsum] at h
      simp only [hReplicationNormalization] at h
      have h2 := sum_le_sum fun i hi ↦ (hq i hi).2.2.1
      nlinarith
    · calc dist (finsetBoxFold s q).centerBySlopeMoment (finsetBoxFold s p) ≤ dist (finsetBoxFold s q).centerBySlopeMoment (finsetBoxFold s q) + dist (finsetBoxFold s q) (finsetBoxFold s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [uniform_rank_bound_of_finite_probes, hE]
          nlinarith
    · rw [local_probe_sum_le_of_finite_support]
      have h := hUniformLocalPointEstimate ν
      rw [hsum] at h
      have h2 :=
        sum_le_sum fun i hi ↦ hPointwiseLocalProbeBound ν i hi
      rw [sum_add_distrib, ← sum_mul] at h2
      have scalarExtensionGaloisAction := filtration_bound_of_equivariant_arrow ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * w.weightedLocalPointDistance ν ≤ E * w.weightedLocalPointDistance ν := by
        refine mul_le_mul_of_nonneg_right ?_ scalarExtensionGaloisAction
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, hE]
        nlinarith
      nlinarith

open Real IsBoundedGridFiltration in
/-- A finite set of probes gives filtration control and a summed estimate for prime local point families. -/
theorem exists_finite_probe_bound {w₁ p : w.W.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : w.IsRat w₁ R₁ B₁) (hp0 : p.slopeMoment = 0)
    (hp : w.HasNearbyRationalFiltration p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (B₁ + B + w.fieldConstant * S * log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : w.PrimeLocalPointFamily,
        w.localPointAdjustedFiltrationDegree ν v ≤ w.localPointAdjustedFiltrationDegree ν w₁ + B - digitBoxSum ν p + w.fieldConstant * S * log (2 * S / δ) + E * w.weightedLocalPointDistance ν := by
  have data_const_le_T : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  let limitMeasure : w.PrimeLocalPointFamily := ⟨∅, fun _ ↦ ShiftedLatticeFiltration.o, fun q ↦ (w.toPlaceEmbedding q).defect_base_pow_eq_zero⟩
  have hReplicationNormalization : ∀ y : w.W.M.F, w.localPointAdjustedFiltrationDegree limitMeasure y = w.numberFieldFiltrationDegree y := fun y ↦ by simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, limitMeasure]
  have hw₁ : w.HasNearbyRationalFiltration w₁ R₁ (w.numberFieldFiltrationDegree w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, hInsertedIndexMem, hVectorSupportBound, hInsertedVectorErrorBound⟩ := exists_supported_vector_of_rank_bound w hw₁ hδ hδ1
  obtain ⟨b, hb, hComponentRegularity, hDenseIndexMem, hComparisonUpperBound, hDenseVectorErrorBound⟩ := exists_supported_vector_of_rank_bound w hp hδ hδ1
  have hFactorAdmissibility : R₁ + 2 ≤ S := by linarith
  have hPointwiseUpperBound : R + 2 ≤ S := by linarith
  have hK : 0 ≤ w.fieldConstant * S * log (2 * S / δ) :=
    mul_nonneg (mul_nonneg data_const_le_T (by linarith)) (log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have hConvolutionClosed := fun ν ↦ by
    have h := w.uniform_field_degree_estimates.box a b δ S hδ (by linarith) ha hb (mono' ham hFactorAdmissibility) (mono' hComponentRegularity hPointwiseUpperBound) ν ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero] at h
    exact h
  have hIntegratedFormula : |(a ⊞₂ b).slopeMoment| ≤ 4 * δ := by
    rw [ValuedFiltration.slope_moment_box_add]
    calc |a.slopeMoment + b.slopeMoment| ≤ |a.slopeMoment| + |b.slopeMoment| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have hFirstGrowthConstantNonneg := h₁.ht
  have hm := box hδ ham hComponentRegularity
  have hr : HasBoundedSlopeRange (a ⊞₂ b) S := HasBoundedSlopeRange.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
  refine ⟨(a ⊞₂ b).centerBySlopeMoment, (Ext.IsRat.centerBySlopeMoment (w.pairing_add_inner_le_pairing_box ha hb) hr).mono (by linarith) ?_, ?_, fun ν ↦ ?_⟩
  · have h := hConvolutionClosed limitMeasure
    simp only [hReplicationNormalization] at h
    linarith
  · calc dist (a ⊞₂ b).centerBySlopeMoment (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).centerBySlopeMoment (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [uniform_rank_bound_of_finite_probes]
          exact add_le_add hIntegratedFormula (dist_box_le_sum_dist a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [local_probe_sum_le_of_finite_support]
    have h := hConvolutionClosed ν
    have scalarExtensionGaloisAction := filtration_bound_of_equivariant_arrow ν
    have hFirstConstraint := (abs_le.mp (rank_bound_of_equivariant_arrow ν a w₁)).1
    have hb1 := (abs_le.mp (rank_bound_of_equivariant_arrow ν b p)).1
    have hSecondConstraint := mul_le_mul_of_nonneg_right hVectorSupportBound scalarExtensionGaloisAction
    have hb2 := mul_le_mul_of_nonneg_right hComparisonUpperBound scalarExtensionGaloisAction
    have hComplexTermsNonneg : (0 + 2 * δ + (e + 2 * δ)) * w.weightedLocalPointDistance ν ≤ E * w.weightedLocalPointDistance ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) scalarExtensionGaloisAction
    simp only [sum_rank_error_le_of_reindexing] at h ⊢
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Bounds H / (K * Λ) by 1 / 10 from polynomial scale inequalities in t. -/
private theorem div_mul_lambda_le_one_tenth {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 5)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have hPositiveOrNonneg : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg hPositiveOrNonneg.le 4)
    linarith
  have hSixteenQuotientLe : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg hPositiveOrNonneg.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have hSecondComponentCondition : (10 : ℝ) ^ 17 ≤ t ^ 11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 11)
  have hErrorScaleNonneg := mul_le_mul_of_nonneg_right hc (pow_nonneg hPositiveOrNonneg.le 5)
  have hThresholdMulNormalizerPos := lt_of_lt_of_le (pow_pos hPositiveOrNonneg 16) hSixteenQuotientLe
  rw [div_le_iff₀ hThresholdMulNormalizerPos]
  have : 10 ^ 16 * t ^ 5 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 5 * 10 = 10 ^ 17 * t ^ 5 := by ring
      _ ≤ t ^ 11 * t ^ 5 := mul_le_mul_of_nonneg_right hSecondComponentCondition (pow_nonneg hPositiveOrNonneg.le 5)
      _ = t ^ 16 := by ring
  nlinarith

/-- Bounds the reduced-subspace box-convolution defect of two filtrations using nearby approximations. -/
theorem ShuktaAnalyticData.reducedSubspaceHom_box_defect_le (P : Nat.Primes) {x f y z : w.W.M.F} {a b c} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.reducedSubspaceHom P (y ⊞₂ z)) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) ≤ c) :
    dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.dist_reduced_subspace_hom_le_dist P _ _) (le_trans (dist_box_le_sum_dist _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 :=
    le_trans (dist_box_le_sum_dist _ _ _ _)
      (add_le_add (le_trans (w.dist_reduced_subspace_hom_le_dist P _ _) hy) (le_trans (w.dist_reduced_subspace_hom_le_dist P _ _) hz))
  calc dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f)
      ≤ dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P (y ⊞₂ z)) +
          dist (w.reducedSubspaceHom P (y ⊞₂ z)) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) +
          dist (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

open Real PrimeWeightDistribution in
/-- Transfers a prime-weighted distance bound between reduced box convolutions to a global box-convolution distance bound. -/
theorem ShuktaAnalyticData.dist_box_le_of_prime_weight_dist_box (sc : DigitApproximationScales) (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc.T) {x x' f : w.W.M.F}
    {logGrowthCutoff firstWeightBound stabilityMargin : ℝ} (hx : w.HasNearbyRationalFiltration x sc.G sc.G sc.e) (hx' : w.HasNearbyRationalFiltration x' sc.G sc.G sc.e) (hNonnegOrNonzero : f.slopeMoment = 0)
    (hf : w.HasNearbyRationalFiltration f logGrowthCutoff firstWeightBound sc.e) (hOneLeRf : 1 ≤ logGrowthCutoff) (hLogGrowthCutoffLe : logGrowthCutoff ≤ 10 * (sc.G / sc.e)) (hBfNonneg : 0 ≤ firstWeightBound)
    (hBf : firstWeightBound ≤ 3000 * w.fieldConstant * sc.G)
    (h : sc.ω.HasSmallExceptionalPrimeWeight (1 / 2) fun P ↦
      dist (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f) (w.reducedSubspaceHom P x' ⊞₂ w.reducedSubspaceHom P f) ≤ stabilityMargin) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ stabilityMargin + 20 * sc.e := by
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hTopPowFourLeG := sc.scale_le_size_bound
  have hTimeErrorComparison := sc.error_le_scale_bound
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans hTimeErrorComparison (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG := le_trans hT hTopPowFourLeG
  have hΛ := sc.weight_normalizer_ge_error_ratio
  obtain ⟨t, hScaleDependentThresholdDef⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← hScaleDependentThresholdDef] at hΛ
  have hRfLeTenT : logGrowthCutoff ≤ 10 * t := by rw [hScaleDependentThresholdDef]; exact hLogGrowthCutoffLe
  have hTPow4LeG : t * sc.e = sc.G := by rw [hScaleDependentThresholdDef, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [hScaleDependentThresholdDef, le_div_iff₀ he]; nlinarith
  have hLimitOrRankUpper : sc.G ≤ t := by rw [hScaleDependentThresholdDef, le_div_iff₀ he]; nlinarith
  have hAlmostEverywhereCondition : 1 ≤ t * sc.e := by rw [hTPow4LeG]; linarith
  have hPositiveOrNonneg : 0 < t := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨D, hCardDEq⟩ : ∃ D : ℝ, D = (Fintype.card w.D : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hCardDEq]; positivity
  have hContinuity : D ≤ w.fieldConstant := by rw [hCardDEq]; exact w.card_basis_index_le_field_constant
  have hc0 := le_trans hD0 hContinuity
  have hct : w.fieldConstant ≤ t := by linarith
  have hRestrictionWitness : D ≤ t := le_trans hContinuity hct
  have hSubspaceProductMem : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg hPositiveOrNonneg.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have hSRpowQuarterLeExp : t ≤ t ^ 4 := by
    have h1 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 3 := mul_le_mul_of_nonneg_left h1 hPositiveOrNonneg.le
      _ = t ^ 4 := by ring
  have hTSqLeTPow4 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hApproximationBudgetLe : firstWeightBound ≤ 3000 * t ^ 2 := by
    have : w.fieldConstant * sc.G ≤ t * t := mul_le_mul hct hLimitOrRankUpper (by linarith) hPositiveOrNonneg.le
    nlinarith only [this, hBf]
  obtain ⟨δ, hDeltaEq⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hDeltaEq]; positivity
  have hδ1 : δ ≤ 1 := by rw [hDeltaEq]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [hDeltaEq]; linarith
  have hEnlargedRangeLe : logGrowthCutoff + 2 * δ ≤ 11 * t := by rw [hDeltaEq]; linarith [hRfLeTenT]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.exists_nearby_pair_with_good_reductions hx hf hδ hS1 hEnlargedRangeLe
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.exists_nearby_pair_with_good_reductions hx' hf hδ hS1 hEnlargedRangeLe
  obtain ⟨K₁, hK1Def⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [hK1Def]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hK1ScaleEqDeltaSq : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [hK1Def]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, hDeltaEq]; nlinarith
  have hLogTermNonneg : 0 ≤ sc.G + firstWeightBound + w.fieldConstant * (11 * t) * (2 * (11 * t) / δ) := by
    have : 0 ≤ w.fieldConstant * (11 * t) * (2 * (11 * t) / δ) := by positivity
    linarith
  have hH₁ : D * (sc.G + firstWeightBound + w.fieldConstant * (11 * t) * (2 * (11 * t) / δ)) ≤ 10 ^ 5 * t ^ 5 := by
    have h1 : w.fieldConstant * (11 * t) * (2 * (11 * t) / δ) ≤ t * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hq (by positivity) (by positivity)
    have h2 : sc.G + firstWeightBound + w.fieldConstant * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 5 * t ^ 4 := by
      nlinarith only [h1, hLimitOrRankUpper, hSRpowQuarterLeExp, hApproximationBudgetLe, hTSqLeTPow4, hPositiveOrNonneg]
    calc D * (sc.G + firstWeightBound + w.fieldConstant * (11 * t) * (2 * (11 * t) / δ)) ≤ t * (10 ^ 5 * t ^ 4) :=
          mul_le_mul hRestrictionWitness h2 hLogTermNonneg hPositiveOrNonneg.le
      _ = 10 ^ 5 * t ^ 5 := by ring
  have hOneLeK1MulTPow4 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [hK1Def, hDeltaEq, ← hTPow4LeG]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have hGSqLowerOrLePow : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul hGSqLowerOrLePow ht (by norm_num) (by positivity)]
  have hs₁ := div_mul_lambda_le_one_tenth ht (by norm_num) hH₁ hOneLeK1MulTPow4 hΛ
  have hProjectionGoodPrimeEstimate : sc.ω.HasSmallExceptionalPrimeWeight (1 / 2 + D * (sc.G + firstWeightBound + w.fieldConstant * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      D * (sc.G + firstWeightBound + w.fieldConstant * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P ↦
        dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P (x' ⊞₂ f)) ≤ stabilityMargin + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω hω K₁ hK₁
    have m₂ := hm₂ sc.ω hω K₁ hK₁
    rw [← hCardDEq] at m₁ m₂
    refine HasSmallExceptionalPrimeWeight.mono sc.ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [hK1ScaleEqDeltaSq] at hP₁ hP₂
    have d₁ := w.reducedSubspaceHom_box_defect_le P hy₁ hz₁ (c := δ)
      (by have := sqrt_le_sqrt hP₁; rwa [sqrt_sq dist_nonneg, sqrt_sq hδ.le] at this)
    have d₂ := w.reducedSubspaceHom_box_defect_le P hy₂ hz₂ (c := δ)
      (by have := sqrt_le_sqrt hP₂; rwa [sqrt_sq dist_nonneg, sqrt_sq hδ.le] at this)
    calc dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P (x' ⊞₂ f))
        ≤ dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f) +
            dist (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f) (w.reducedSubspaceHom P x' ⊞₂ w.reducedSubspaceHom P f) +
            dist (w.reducedSubspaceHom P x' ⊞₂ w.reducedSubspaceHom P f) (w.reducedSubspaceHom P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + stabilityMargin +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.reducedSubspaceHom P x' ⊞₂ w.reducedSubspaceHom P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = stabilityMargin + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, hRatYx, hyx⟩ := id hx
  obtain ⟨yx', hRatYxPrime, hyx'⟩ := id hx'
  have hIntegrandFormula : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := exists_finite_probe_bound w hRatYx hNonnegOrNonzero hf hδ hδ1 hIntegrandFormula hOneLeRf rfl rfl
  obtain ⟨u', hu', hDistUPrime, -⟩ := exists_finite_probe_bound w hRatYxPrime hNonnegOrNonzero hf hδ hδ1 hIntegrandFormula hOneLeRf rfl rfl
  have hA : w.HasNearbyRationalFiltration (x ⊞₂ f) (2 * (sc.G + logGrowthCutoff + 4))
      (sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (dist_box_le_sum_dist _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.HasNearbyRationalFiltration (x' ⊞₂ f) (2 * (sc.G + logGrowthCutoff + 4))
      (sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add hDistUPrime (dist_box_le_sum_dist _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + logGrowthCutoff + 4 ≤ 12 * t := by linarith [hRfLeTenT]
  have hSuccessiveOrder : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left hAlmostEverywhereCondition hPositiveOrNonneg.le
  have hLogArgumentGeOne : 0 ≤ log (2 * (sc.G + logGrowthCutoff + 4) / δ) :=
    log_nonneg (by rw [le_div_iff₀ hδ, hDeltaEq]; linarith)
  have log_node_abs_le_sq : log (2 * (sc.G + logGrowthCutoff + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (log_le_sub_one_of_pos (div_pos (by linarith) hδ))
      (by rw [sub_le_iff_le_add, div_le_iff₀ hδ, hDeltaEq]; nlinarith only [hSuccessiveOrder, hS₂, hPositiveOrNonneg, he])
  have hEntropyEstimate : sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ) ≤ 10 ^ 5 * t ^ 4 := by
    have h1 : w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ) ≤ t * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul hct hS₂ (by linarith) hPositiveOrNonneg.le) log_node_abs_le_sq hLogArgumentGeOne (by positivity)
    nlinarith only [h1, hLimitOrRankUpper, hSRpowQuarterLeExp, hApproximationBudgetLe, hTSqLeTPow4, hPositiveOrNonneg]
  have hThirdFamilyOrRadiusBound : 2 * (sc.G + logGrowthCutoff + 4) + 2 * δ ≤ 25 * t := by rw [hDeltaEq]; linarith
  obtain ⟨K₃, hK3Def⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [hK3Def]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hK3ScaleEqDeltaSq : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [hK3Def]; field_simp
  have hRatioFiftyTDivDeltaLe : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, hDeltaEq]; linarith only [hSuccessiveOrder]
  have hSumLogTermNonneg : 0 ≤ (sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) +
      (sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) +
      w.fieldConstant * (25 * t) * (2 * (25 * t) / δ) := by
    have h1 : 0 ≤ w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) hLogArgumentGeOne
    have h2 : 0 ≤ w.fieldConstant * (25 * t) * (2 * (25 * t) / δ) := by positivity
    linarith
  have hH3Bound : D * ((sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) +
      (sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) +
      w.fieldConstant * (25 * t) * (2 * (25 * t) / δ)) ≤ 10 ^ 6 * t ^ 5 := by
    have h1 : w.fieldConstant * (25 * t) * (2 * (25 * t) / δ) ≤ t * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hRatioFiftyTDivDeltaLe (by positivity) (by positivity)
    have h2 : (sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) +
        (sc.G + firstWeightBound + w.fieldConstant * (sc.G + logGrowthCutoff + 4) * log (2 * (sc.G + logGrowthCutoff + 4) / δ)) +
        w.fieldConstant * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 6 * t ^ 4 := by
      nlinarith only [h1, hEntropyEstimate, hPositiveOrNonneg]
    calc _ ≤ t * (10 ^ 6 * t ^ 4) := mul_le_mul hRestrictionWitness h2 hSumLogTermNonneg hPositiveOrNonneg.le
      _ = 10 ^ 6 * t ^ 5 := by ring
  have hGroupVolumeUpper : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have hOneLeK3MulTPow4 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [hK3Def, hDeltaEq, ← hTPow4LeG]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul hGroupVolumeUpper ht (by norm_num) (by positivity)]
  have hs₃ := div_mul_lambda_le_one_tenth ht (by norm_num) hH3Bound hOneLeK3MulTPow4 hΛ
  have key := w.dist_le_of_most_reductions_close hA hA' hδ hThirdFamilyOrRadiusBound hThirdFamilyOrRadiusBound hK₃ sc.ω hω hProjectionGoodPrimeEstimate
    (by rw [← hCardDEq]; linarith)
  rw [hK3ScaleEqDeltaSq, sqrt_sq hδ.le] at key
  rw [hDeltaEq] at key
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Fintype Nat ShuktaAnalyticData DigitProbability in
/-- Constructs a uniform ZMod (P^n) variable independent of Z approximating both X and its shifted modular coordinates. -/
theorem exists_mod_prime_pow_shift_approx (w : ShuktaAnalyticData L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X)
    {Δ} {Z : DigitSampleSpace → Δ} (hXZ : Indep X Z) (idxType : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (card w.D : ℝ) * (basisCoeffMaxAbs (w.binaryFormBasisPolynomial β) (idxType c) : ℝ) ≤ b) {P : Primes} (hP : P ∈ w.CoordinateSubspace)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform E ∧ Indep E Z ∧
      uniformEventProb (fun o ↦ E o ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      uniformEventProb (fun o ↦ E o + w.readIndexedCoordinate P n (idxType (Z o)) ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β (w.translateBasisVariable β X (idxType ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, hAuxiliaryUniform⟩ := exists_approx_uniform_reduction w hP (n := n) (β := β) hX
  obtain ⟨E, hJointUniformResidues, hRestrictedFamilyUniform, hCouplingDisagreementBound⟩ := DigitFiltrationStabilizerProjection.exists_uniform_coupling_indep_of_pair (V := fun o ↦ w.readIndexedCoordinate P n (w.liftBasisVariable β X o)) hXZ
    (fun ω ω' h ↦ by simp only [liftBasisVariable, h]) hAuxiliaryUniform.1
  have hInputContextIndep := indep_of_left_factor (Y := E) hRestrictedFamilyUniform (fun ω ω' h ↦ congrArg Prod.fst h)
  have hE := le_trans hCouplingDisagreementBound hAuxiliaryUniform.2
  refine ⟨E, hJointUniformResidues, hInputContextIndep, hE, ?_⟩
  obtain ⟨hOppositeFlagPair⟩ : Nonempty DigitSampleSpace := inferInstance
  have hd : (0 : ℝ) < card w.D := by exact_mod_cast w.card_basis_index_pos
  have hb := le_trans (by positivity) (hκ (Z hOppositeFlagPair))
  have hB : ∀ o, basisCoeffMaxAbs (w.binaryFormBasisPolynomial β) ((idxType ∘ Z) o) ≤ ⌊b / card w.D⌋₊ := fun o ↦
    le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have hChosenWitnessMem : (card w.D : ℝ) * (⌊b / card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := floor_le (div_nonneg hb hd.le)
    calc (card w.D : ℝ) * (⌊b / card w.D⌋₊ : ℕ) ≤ card w.D * (b / card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := prob_lift_translate_ne_add_le (w.binaryFormBasisPolynomial β) hX (t := idxType ∘ Z)
    (indep_of_right_factor (Y := idxType ∘ Z) hXZ (fun ω ω' h ↦ by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right hChosenWitnessMem (cast_nonneg q))
  refine le_trans (eventProb_le_add_of_covered (B := fun o ↦ E o ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β X o))
    (C := fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (translateModularCoords (w.binaryFormBasisPolynomial β) (X o) ((idxType ∘ Z) o)) ≠ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o) + (idxType ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [liftBasisVariable, translateBasisVariable, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.prime_power_residue_eq_tower_hom hP, map_add]


end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
