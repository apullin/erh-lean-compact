module

public import Amplification.Frobenius.ShiftStepBounds
public import Amplification.Frobenius.ResidueSpliceBounds
public import Amplification.Frobenius.ResiduePatching
public import NumberFieldTransfer.Sampling.RandomizedRadixLifts
public import Amplification.Galois.ShearPaths
public import Amplification.Frobenius.StageRealizations
public import Amplification.Galois.ThetaWitnesses
public import Amplification.Galois.TwistedCarryCoupling
import DigitFiltration.Probability.PartitionComplements
import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Probability.SampleSpaces
public import NumberFieldTransfer.Frobenius.RoundedModuli
public import NumberFieldTransfer.Nodes.LevelTransitions
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import Amplification.Frobenius.AdjustedDegreeAssembly
public import DigitFiltration.Probability.FreshBlockSampling
import NumberFieldTransfer.Scalars.PrimeComponents
public import Amplification.Lifts.CenteredComparisons
public import Filtration.Partition.GaussianPairLaws
public import NumberFieldTransfer.Nodes.RandomTupleMixing
public import Amplification.Galois.ThetaTableAssembly
public import Amplification.Galois.IndicatorLiftBootstrap
public import Amplification.Galois.TiledProfileAssembly
public import Chebotarev.WeightedPrimeGridEstimate
public import ZeroFree.LaplaceContinuation
public import ZeroFree.FrobeniusGridCriterion
public import PrimeEstimate.TiledWindowSums
public import Shukta.RationalExistence
public import Chebotarev.SplitPrimeClusters
public import NumberFieldTransfer.Scalars.IntegralCoordinates

/-! Frobenius pairing estimates and telescoping comparisons, assembled into the main zero-free theorem: for every number field K, (s - 1) * dedekindZeta K s has a zero-free holomorphic continuation to Re s > 1/2. -/

section
@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ShiftErrorArithmetic

theorem mul_le_pow_add_of_bounds {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ShiftErrorArithmetic

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftStep

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType] {N : ℕ} [NeZero N]
  {coordinateModuli : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {C : Type} [Fintype C] [DecidableEq C] {p : LiftedFiltration L}
  (S : FrobeniusShiftStep w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p)

section

open Shukta MetricCone IteratedFrobeniusPullback RescaledSlopeBounds NNReal Real NumberField FrobeniusSwapErrors ResidueSlopeData
open PolynomialFiltrations hiding toRealCoordinates
open Field.FrobeniusPairingEstimates hiding forward_point_twist_zero

/-- The first section transformed by the Frobenius action iterated one less than the residue degree. -/
def iteratedFrobeniusSection : CompletedFamilyFiltration (primeClosureFrobeniusAction p.1.P) (w.A.res p.1.P).M :=
  (CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction p.1.P) (M := (w.A.res p.1.P).M))^[liftedResidueDegree p - 1] S.D.normalizedLocalDivisor

namespace FrobeniusScaling

include S in
theorem hundred_le_scale : 100 ≤ sc.T := sc.hundred_le_scale

include S in
theorem one_le_beta_of_pairing_data : 1 ≤ g.β := by
  apply le_trans _ S.D.scale_capacity_bound.1.2.2.2.1
  bound [hundred_le_scale S]

include S in
theorem frobenius_factor_le_scale_T : inverseFrobeniusExponent p ≤ sc.T := by
  rcases ResidueParameterLog.log_residue_card_eq_log_parameter_add p with ⟨h, e⟩
  have := Nonempty.intro S.D.c₀
  apply le_trans _ S.D.card_le
  rw [← log_le_log_iff (by positivity) (by positivity), ← S.D.card_eq, e]
  simp [log_natCast_nonneg]

theorem slope_pairing_frobenius_pullback (s : OnePoint (primeFieldAlgClosure p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    CompletedFamilyFiltration.asymptoticJetPairing s (r • z) S.iteratedFrobeniusSection =
      inverseFrobeniusExponent p * CompletedFamilyFiltration.asymptoticJetPairing ((primeClosureFrobeniusAction p.1.P).up (liftedResidueDegree p - 1) s) ((r / frobeniusFactorNNReal p) • z) S.D.normalizedLocalDivisor :=
  level_pairing_eq_scaled_value ..

theorem frobenius_up_point_eq (hτ : S.D.shearProfileData.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.shearProfileData.τ • a) ^ ((p.1.P : ℕ) ^ (liftedResidueDegree p - 1)) = p.1.ι a) (v : C) :
    (primeClosureFrobeniusAction p.1.P).up (liftedResidueDegree p - 1) (S.E.toRealCoordinates v) = S.D.toRealCoordinates v := by
  simp [toRealCoordinates, IteratedFrobeniusPullback.frobenius_up_point_eq, hQ, hτ, S.residue_representatives_eq]

theorem point_fiber_semiperimeter_zero : S.D.toRealCoordinates S.D.c₀ = ((0 : primeFieldAlgClosure p.1.P) : OnePoint (primeFieldAlgClosure p.1.P)) := by
  simp [toRealCoordinates, S.D.zero_representative_eq]

end FrobeniusScaling

open FrobeniusScaling

/-- Establishes the required section bounds after Frobenius pullback with the upper slope multiplied by the Frobenius factor. -/
theorem slope_bounds_iterated_frobenius (hτ : S.D.shearProfileData.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.shearProfileData.τ • a) ^ ((p.1.P : ℕ) ^ (liftedResidueDegree p - 1)) = p.1.ι a) (tripleWindowVariable : ℝ≥0)
    (hLocalRealizationWitness : (tripleWindowVariable : ℝ) ≤ S.D.lo) (hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.IsShiftPairingWitness S.iteratedFrobeniusSection tripleWindowVariable (inverseFrobeniusExponent p * S.D.hi).toNNReal S.D.baseAndLeftProfileMass S.D.distinguishedProfileMass := by
  set D := S.D
  have baseBound := S.outer_scale_ge_hundred
  have scaleBound := hundred_le_scale S
  have betaPos := g.base_scale_pos
  have factorBound := one_le_frobenius_factor p
  have factorPos := lt_of_lt_of_le zero_lt_one factorBound
  have slopeError := mul_slope_error_le_beta_zpow_neg140 baseBound S.T_eq betaPos factorPos.le (frobenius_factor_le_scale_T S)
  have houseBound v := log_one_add_le_sq_of_pow62 scaleBound (house_nonneg _) (D.pi_house_le_bound v)
  have coeHi := coe_toNNReal _ (le_trans zero_le_one (one_le_mul_of_one_le_of_one_le factorBound hhi))
  refine' ⟨has_finite_degree _ D.has_finite_degree, _, _, _, _, _⟩
  · rcases S.base_sections_realize_shear D.c₀ with ⟨V, hV, hp, hx⟩
    erw [realization_norm_eq]
    grw [D.reduced_norm_sq_le_of_shear_profile _ (D.off _) (houseBound _) _ hV hp _ hx,
      add_one_mul_T_neg8_le_scale_neg200 baseBound S.T_eq (radial_norm_nonneg _) S.norm_sq_base_section_le]
    rfl
  · erw [S.right_samples_eq, slope_pairing_frobenius_pullback, frobenius_up_infty, coeHi,
      degree_eq_iSup_approximation_degree _ D.has_finite_degree, ← mul_sub]
    grw [← D.right_mass_le_infty_slope_sub_defect]
    all_goals simp [← coe_le_coe, coe_frobenius_factor_nnreal, coeHi, factorPos.ne']
    unfold o shiftPairingError
    all_goals linarith [D.valuation_capacity_bound]
  rotate_left 2
  · erw [cone_pairing_iterate_frobenius, coeHi]
    grw [← D.neg_side_mass_le_dual_block_pairing _ S.hB]
    rw [mul_sub, mul_neg, neg_mul, sub_le_sub_iff_left]
    apply le_trans _ slopeError
    unfold o
    field_simp
    exact D.valuation_capacity_bound
  -- Both residue estimates use the same pullback and cancellation.
  all_goals
    intro v
    simp only [slope_pairing_frobenius_pullback, frobenius_up_point_eq S hτ hQ,
      S.left_tuple_samples_eq, movedBoxCoordinate, S.X_eq, S.right_samples_eq, S.residue_representatives_eq]
    rcases S.base_sections_realize_shear v with ⟨V, hV, hp, hx⟩
    first
    | grw [Φ, ← D.norm_sq_le_residue_slope_add_error _ (D.off v) (houseBound v) _ rfl _ hV hp _ hx]
    | grw (transparency := default) [← D.left_mass_le_slope_at_residue]
  all_goals
    push_cast
    simp (disch := positivity) only [D, S.base_section_norm_eq_at_zero v,
      mul_sub, coe_frobenius_factor_nnreal, ← mul_assoc, mul_div_cancel₀ _ factorPos.ne',
      δ, coe_toNNReal, S.base_profile_scale_eq_beta]
  · exact sub_le_sub_left slopeError _
  · exact le_trans (div_le_self tripleWindowVariable.2 factorBound) hLocalRealizationWitness
  · erw [sub_le_sub_iff_left, mul_assoc]
    exact scaled_lo_mul_error_le_beta_zpow baseBound S.T_eq betaPos tripleWindowVariable.2
      hFiniteProbeScaleLeBetaBaseSq (radial_norm_nonneg _) S.norm_sq_base_section_le
  · grw [div_le_self (by positivity) factorBound, hFiniteProbeScaleLeBetaBaseSq]
    field_simp
    bound

/-- Bounds the Frobenius section pairing by the reduced base pairing plus an inverse power error under the slope separation hypotheses. -/
theorem frobenius_pairing_le_reduced_add_error (hτ : S.D.shearProfileData.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.shearProfileData.τ • a) ^ ((p.1.P : ℕ) ^ (liftedResidueDegree p - 1)) = p.1.ι a)
    (hη : S.comparisonBase⁻¹ ≤ g.η) (hLogarithmicWidthBound : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * inverseFrobeniusExponent p)
    (hParameterAtMostOne : 1 ≤ Real.exp (-g.η) * S.D.lo * inverseFrobeniusExponent p) (hDecayedFrobLoLeBetaCube : Real.exp (-g.η) * S.D.lo * inverseFrobeniusExponent p ≤ g.β * S.comparisonBase ^ 3) :
    conePairing S.iteratedFrobeniusSection S.E.normalizedLocalDivisor ≤ conePairing (w.reduceFiltration p S.u') (S.Φ S.D.c₀) + S.comparisonBase ^ (-31 : ℤ) := by
  set D := S.D
  set E := S.E
  set v := D.c₀
  have baseBound := S.outer_scale_ge_hundred
  have scaleBound := hundred_le_scale S
  have betaPos := g.base_scale_pos
  have factorBound := one_le_frobenius_factor p
  have factorPos := lt_of_lt_of_le zero_lt_one factorBound
  have loBound := D.half_scale_le_lower_endpoint
  have loMulNonneg := mul_nonneg (le_trans betaPos.le loBound) factorPos.le
  let θ := NNReal.mk _ (exp_nonneg (-g.η))
  let t := NNReal.mk _ (le_trans zero_le_one hParameterAtMostOne)
  have thetaLt : θ < 1 := exp_lt_one_iff.2 (neg_neg_of_pos g.log_step_pos)
  have gapPos := tsub_pos_of_lt thetaLt
  rcases S.base_sections_realize_shear v with ⟨V, hV, hp, hx⟩
  have houseBound := log_one_add_le_sq_of_pow62 scaleBound (house_nonneg _) (D.pi_house_le_bound v)
  have offNodes := D.off v
  have normNonneg := radial_norm_nonneg (S.Φ v)
  have errorNonneg := S.realization_error_nonneg
  have innerBound := mul_le_mul_of_nonneg_left S.inner_base_source_le t.coe_nonneg
  have dual := mul_le_mul_of_nonneg_left S.updated_source_dual_pairing_ge t.coe_nonneg
  erw [← cone_pairing_smul_right] at innerBound dual
  rw [cone_pairing_comm] at innerBound
  rw [mul_neg] at dual
  let j := liftedResidueDegree p - 1
  have fiberBound := D.dist_residue_fiber_le_of_shear _ offNodes houseBound _ rfl _ hV hp _ hx
  rw [point_fiber_semiperimeter_zero S, ← forward_point_twist_zero j, ← evaluationFiber] at fiberBound
  -- Interpolate at zero using the scale (1 - θ)β.
  have pairing := valuationFiltrationPairingSum _ _ θ ((1 - θ) * NNReal.mk _ betaPos.le) (exp_pos _) thetaLt (mul_pos gapPos betaPos)
    (o := D.lo * inverseFrobeniusExponent p * S.realizationError + inverseFrobeniusExponent p * D.o +
      g.β * (radialNorm (S.Φ v) + 1) * sc.T ^ (-8 : ℤ))
    (by
      erw [smul_smul, slope_pairing_frobenius_pullback, forward_point_twist_zero]
      grw [← D.slope_pairing_zero]
      all_goals simp [coe_frobenius_factor_nnreal, t, θ, factorPos.ne', mul_assoc]
      rw [← add_assoc]
      exact le_add_of_le_of_nonneg (by linarith) (by positivity))
    (by
      erw [mul_div_cancel_left₀ _ gapPos.ne', slope_pairing_frobenius_pullback,
        forward_point_twist_zero, ← point_fiber_semiperimeter_zero S]
      grw [← D.norm_sq_le_residue_slope_add_error _ offNodes houseBound _ rfl _ hV hp _ hx]
      all_goals simp [mul_sub, coe_frobenius_factor_nnreal, ← mul_assoc, mul_div_cancel₀ _ factorPos.ne',
        Φ, D, S.base_profile_scale_eq_beta]
      · unfold o
        exact le_add_of_nonneg_right (by positivity)
      · bound)
    innerBound fiberBound
  rw [sub_sub] at pairing
  have opposite := FrobeniusScaling.smul_box_eq_zero_of_box_eq_zero S.source_block_reduced_dual_pair t
  have splitAlong := is_split_along_smul S.base_section_source_compatible t
  erw [reduce_block_top_eq, S.hBX.top] at opposite splitAlong
  have normBound := D.reduced_norm_sq_le_of_shear_profile _ offNodes houseBound _ hV hp _ hx
  rw [← realization_norm_eq j] at normBound
  have slope := E.neg_error_le_zero_slope_sub_defect t hParameterAtMostOne hθ (by
    apply le_trans hDecayedFrobLoLeBetaCube
    rw [S.T_eq, ← pow_mul]
    bound)
  rw [S.X_eq] at slope
  have distE := E.swapped_filtration_dist_infty_le S.target_infty_order_le _ S.updated_section_realizes_swap
  -- Apply the swap estimate and cancel the common pairing.
  refine' le_of_mul_le_mul_left
    ((swap _ _ _ _ opposite splitAlong pairing normBound E.has_finite_degree slope distE dual).trans _) (mul_pos gapPos betaPos)
  rw [mul_add _ (conePairing ..), add_sub_assoc, add_assoc _ (_ - _), add_assoc]
  apply add_le_add_right
  refine' frobenius_swap_error_le_eps_zpow baseBound S.T_eq (one_le_beta_of_pairing_data S) _ t.2 hDecayedFrobLoLeBetaCube
    (radial_norm_nonneg _) _ normNonneg _ (radial_norm_nonneg _) _ (dist_nonneg.trans distE) _
    errorNonneg S.realization_error_le_inv_pow_five factorPos.le _ loMulNonneg _ rfl (by positivity) le_rfl _ le_rfl
  · push_cast [NNReal.coe_sub thetaLt.le]
    exact beta_div_twice_base_le_exp_gap (by linarith) hη hLogarithmicWidthBound betaPos.le
  · rw [radial_norm_smul, pow_succ, ← mul_assoc]
    gcongr
    · exact radial_norm_nonneg _
    · assumption
    · nlinarith only [baseBound, S.norm_sq_source_sample_le]
  · exact le_of_sq_le_sq (by linarith [S.norm_sq_base_section_le]) (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    have sqBound := S.norm_sq_updated_section_le
    apply le_trans (E.reduced_norm_sq_le_of_swapped_profile _ S.updated_section_realizes_swap)
    grw [add_one_mul_T_neg8_le_scale_neg200 baseBound S.T_eq (radial_norm_nonneg _) sqBound, sqBound]
    field_simp
    rw [← le_sub_iff_add_le']
    ring_nf
    bound
  · exact frobenius_sqrt_error_le_nine_zpow scaleBound (one_le_beta_of_pairing_data S) E.shearProfileData.beta_le_scale
      (by rw [E.cur.hk]; positivity)
  rotate_left 2
  · unfold o
    apply add_nonneg (by positivity)
    exact mul_nonneg (radial_norm_nonneg _) (le_trans dist_nonneg fiberBound)
  apply le_of_mul_le_mul_left _ betaPos
  all_goals nlinarith only [loMulNonneg, hDecayedFrobLoLeBetaCube, g.log_step_le_one_fiftieth,
    add_one_le_exp (-g.η), factorPos, loBound]

end

open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

/-- The right partition and the finite representative partition convolve to the reduced top of the joint block. -/
theorem infty_and_finite_probes_box_eq_top (v : C) :
    S.E.residuePartitionFiltration S.E.Y ⊞₂ S.E.residuePartitionFiltration (fun o => (S.E.movedBoxCoordinate v o, S.E.shearProfileData.T₀ o)) = w.reduceFiltration p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.left_tuple_samples_eq, ← S.right_samples_eq] at hB
  obtain ⟨hX, hAuxiliaryJointUniform, hBaseIndepSideTuples⟩ := locally_uniform_pair_iff.1 S.E.shearProfileData.unitIntervalMeasure
  obtain ⟨hTargetNonzero, -, hLeftTupleIndepRightTuple⟩ := locally_uniform_pair_iff.1 hAuxiliaryJointUniform
  have hE : IsLocallyUniform (commonRefinement S.E.shearProfileData.X S.E.shearProfileData.T₀) := locally_uniform_pair_iff.2 ⟨hX, hTargetNonzero, hBaseIndepSideTuples.mono (DigitProbabilityLemmas.determined_by_refl _) (DigitProbabilityLemmas.determined_by_pair_left _ _)⟩
  have hBaseLeftTupleIndepRightTuple : Indep (commonRefinement S.E.shearProfileData.X S.E.shearProfileData.T₀) S.E.shearProfileData.T₁ := (Indep.box_assoc_on_compatible_points hBaseIndepSideTuples hLeftTupleIndepRightTuple).1
  have hTransformedSampleLaw : Indep (commonRefinement S.E.shearProfileData.X S.E.shearProfileData.T₀) S.E.Y :=
    hBaseLeftTupleIndepRightTuple.mono (DigitProbabilityLemmas.determined_by_refl _) (S.E.shearProfileData.inr_factors_through_T1 ())
  obtain ⟨-, hSubgradBound⟩ := Indep.shearTransform hE hTransformedSampleLaw fun y =>
    Equiv.prodCongr (Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) N (S.E.ul v * liftModularBasisVector (w.binaryFormBasisPolynomial 1) y))) (Equiv.refl FirstLabelType)
  have hind : Indep S.E.Y (commonRefinement (S.E.movedBoxCoordinate v) S.E.shearProfileData.T₀) := hSubgradBound.symm
  have hSlopeFamilyProperties := (partition_joint_eq_box_of_indep (W := w.A.res p.1.P) hind).1
  have hc : kernelPartitionFiltration (w.A.res p.1.P) (commonRefinement S.E.Y (commonRefinement (S.E.movedBoxCoordinate v) S.E.shearProfileData.T₀)) =
      kernelPartitionFiltration (w.A.res p.1.P) fun o => (S.E.shearProfileData.X o, S.E.shearProfileData.T₀ o, S.E.Y o) := by
    apply partitionFiltration_eq_of_mutual_factor
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [commonRefinement, ResidueSlopeData.movedBoxCoordinate, ShuktaAnalyticData.translateBasisVariable, ShuktaAnalyticData.liftBasisVariable, h1, h2, h3]
    · intro o o' h
      simp only [commonRefinement, Prod.mk.injEq] at h
      obtain ⟨hY, hShearedSampleFormula, hT⟩ := h
      simp only [ResidueSlopeData.movedBoxCoordinate, ShuktaAnalyticData.translateBasisVariable, ShuktaAnalyticData.liftBasisVariable, translateModularCoords, hY] at hShearedSampleFormula
      simp only [add_left_inj] at hShearedSampleFormula
      simp only [hShearedSampleFormula, hT, hY]
  have hr : w.reduceFiltration p (S.B.top w.W) = kernelPartitionFiltration (w.A.res p.1.P) fun o => (S.E.shearProfileData.X o, S.E.shearProfileData.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hB.localExpansion
  rw [hr, ← hc, hSlopeFamilyProperties]


set_option maxHeartbeats 800000 in
/-- The base and placed sections pair by at most the pairing of their witnesses plus the inverse-thirty-first-power error. -/
theorem base_placed_pairing_le_witness_pairing (ζ : CompletedFamilyFiltration (primeClosureFrobeniusAction p.1.P) (w.A.res p.1.P).M) (tripleWindowVariable HI : ℝ≥0) (baseAndLeftProfileMass distinguishedProfileMass : ℝ)
    (shift_scale_tendsto_atTop : S.IsShiftPairingWitness ζ tripleWindowVariable HI baseAndLeftProfileMass distinguishedProfileMass) (hBetaLeFiniteProbeScale : g.β ≤ tripleWindowVariable) (hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2)
    (hFiniteProbeEqTargetProfileScale : (tripleWindowVariable : ℝ) = S.E.shearProfileData.MatchesOrbitActivity) (hFiniteProbeScaleLeTargetLower : (tripleWindowVariable : ℝ) ≤ S.E.lo) (hInfinityScaleGeOne : 1 ≤ HI) (hTargetUpperLeInfinityScale : S.E.hi ≤ HI)
    (hInfinityScaleLeBetaScaleSq : (HI : ℝ) ≤ g.β * sc.T ^ 2) (hInfinityScaleLeBetaBaseCube : (HI : ℝ) ≤ g.β * S.comparisonBase ^ 3) (hInfinityScaleLeHalfFiniteTotal : (HI : ℝ) ≤ Fintype.card C * tripleWindowVariable / 2) :
    conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing ζ S.E.normalizedLocalDivisor + S.comparisonBase ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨hIdealNeBot, hSourceProbeNormSqBound, hJ1, hJ2, hScaledSourceSectionSlopeLower, hWitnessJointDualPairingLower⟩ := shift_scale_tendsto_atTop
  have hHundredLeTime : (100 : ℝ) ≤ S.comparisonBase := S.outer_scale_ge_hundred
  have hTargetNonzero : 0 < S.comparisonBase := by linarith
  have hStrictNondegeneracy : 0 < g.β := g.base_scale_pos
  have hOneLeScale := FrobeniusScaling.one_le_beta_of_pairing_data S
  have hFiniteProbeScaleSign : (0 : ℝ) ≤ tripleWindowVariable := tripleWindowVariable.2
  have hInfinityScaleNonneg : (0 : ℝ) ≤ HI := HI.2
  have hFiniteProbeScalePos : 0 < tripleWindowVariable := by exact_mod_cast hStrictNondegeneracy.trans_le hBetaLeFiniteProbeScale
  have hInfinityScalePos : 0 < HI := lt_of_lt_of_le one_pos hInfinityScaleGeOne
  have hMeshLeRadius : ((S.δ : ℝ≥0) : ℝ) = S.comparisonBase ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := Real.toNNReal_le_one.2 (zpow_le_one_of_nonpos₀ (by linarith) (by norm_num))
  have hShiftPairingErrorNonneg : 0 ≤ S.shiftPairingError := by unfold shiftPairingError; positivity
  have ho₁ : (0 : ℝ) ≤ S.comparisonBase ^ (-200 : ℤ) := by positivity
  have hPairingErrorIdentity : S.E.o = 20 * g.β * S.comparisonBase ^ (-600 : ℤ) := by
    unfold ResidueSlopeData.o; rw [S.T_eq, ThirtiethPowerBounds.zpow_thirtieth_power]; norm_num
  have hUniformCoreExistence : 20 * S.comparisonBase ^ (-600 : ℤ) + S.comparisonBase ^ (-142 : ℤ) ≤ S.comparisonBase ^ (-140 : ℤ) := by
    have := ThirtiethPowerBounds.zpow_le_div_hundred_of_succ_le hHundredLeTime (show (-600 : ℤ) + 1 ≤ -140 by norm_num)
    have := ThirtiethPowerBounds.zpow_le_div_hundred_of_succ_le hHundredLeTime (show (-142 : ℤ) + 1 ≤ -140 by norm_num)
    have : 0 ≤ S.comparisonBase ^ (-140 : ℤ) := by positivity
    linarith
  have e2 : S.comparisonBase ^ 2 * S.comparisonBase ^ (-145 : ℤ) = S.comparisonBase ^ (-143 : ℤ) := by
    rw [← zpow_natCast, ShiftErrorArithmetic.mul_le_pow_add_of_bounds hTargetNonzero]; norm_num
  have hFirstDerivedBound : S.comparisonBase ^ 3 * S.comparisonBase ^ (-145 : ℤ) = S.comparisonBase ^ (-142 : ℤ) := by
    rw [← zpow_natCast, ShiftErrorArithmetic.mul_le_pow_add_of_bounds hTargetNonzero]; norm_num
  have hSecondComponentAbsBounds : S.comparisonBase ^ 2 * S.comparisonBase ^ (-200 : ℤ) = S.comparisonBase ^ (-198 : ℤ) := by
    rw [← zpow_natCast, ShiftErrorArithmetic.mul_le_pow_add_of_bounds hTargetNonzero]; norm_num
  have hShiftPairingErrorFormula : S.shiftPairingError = g.β * S.comparisonBase ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.toRealCoordinates := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨hNonnegativeOrCompatible, hleft⟩ : ∃ hNonnegativeOrCompatible : OnePoint (primeFieldAlgClosure p.1.P) → C, ∀ v, hNonnegativeOrCompatible (S.E.toRealCoordinates v) = v :=
    ⟨Function.invFun S.E.toRealCoordinates, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (primeFieldAlgClosure p.1.P)) := Finset.univ.image S.E.toRealCoordinates with hAuxiliaryConstructionDef
  have hInfinityOutsideResidueSet : (OnePoint.infty : OnePoint (primeFieldAlgClosure p.1.P)) ∉ V := by
    simp [hAuxiliaryConstructionDef, ResidueSlopeData.toRealCoordinates]
  have hcard : V.card = Fintype.card C := by
    rw [hAuxiliaryConstructionDef, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have hInfinityScaleLeHalfResidueTotal : (HI : ℝ) ≤ V.card * tripleWindowVariable / 2 := by rw [hcard]; exact hInfinityScaleLeHalfFiniteTotal
  have hoff : ∀ v v', S.E.shearProfileData.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.residue_representatives_eq] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v => ThirtiethPowerBounds.log_one_add_le_sq_of_le_pow62 sc.hundred_le_scale (NumberField.house_nonneg _) (S.D.pi_house_le_bound v)
  have hCombinedPairingErrorsLeShiftError : 20 * (g.β * S.comparisonBase ^ (-600 : ℤ)) + g.β * S.comparisonBase ^ (-142 : ℤ) ≤ g.β * S.comparisonBase ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left hUniformCoreExistence hStrictNondegeneracy.le
    linarith
  have hBetaBaseNegPow143Le142 : g.β * S.comparisonBase ^ (-143 : ℤ) ≤ g.β * S.comparisonBase ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith) (by norm_num)) hStrictNondegeneracy.le
  have hBetaBaseNegPow198Le142 : g.β * S.comparisonBase ^ (-198 : ℤ) ≤ g.β * S.comparisonBase ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith) (by norm_num)) hStrictNondegeneracy.le
  have hInverseScaleControl : 0 ≤ g.β * S.comparisonBase ^ (-600 : ℤ) := by positivity
  have hBetaBaseNegPow142Nonneg : 0 ≤ g.β * S.comparisonBase ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ radialNorm (w.reduceFiltration p (S.us S.D.c₀)) := dist_nonneg
  have hs := ThirtiethPowerBounds.add_one_mul_pow30_neg8_le_zpow_neg200 hHundredLeTime hx0 S.norm_sq_placed_section_le
  have hRateMulNNonneg : radialNorm S.E.normalizedLocalDivisor ^ 2 ≤ S.placedSectionNormSq + S.comparisonBase ^ (-200 : ℤ) := by
    obtain ⟨V₀, hOpenNeighborhood, hpr, hStructureIdentity⟩ := S.placed_sections_realize_shear S.D.c₀
    have h := S.E.reduced_norm_sq_le_of_shear_profile (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ hOpenNeighborhood hpr _ hStructureIdentity
    rw [S.T_eq] at h
    unfold FrobeniusShiftStep.placedSectionNormSq FrobeniusShiftStep.u
    linarith
  have hModLeQ2 : 0 ≤ S.E.distinguishedProfileMass := by
    unfold ResidueSlopeData.distinguishedProfileMass logTotalValuation
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hnum := shift_error_terms_le_base_neg_pow (nN := S.baseSectionNormSq) (placedSectionNormSq := S.placedSectionNormSq) hHundredLeTime hOneLeScale hBetaLeFiniteProbeScale (sq_nonneg _) S.norm_sq_base_section_le (sq_nonneg _) S.norm_sq_placed_section_le
  refine (ShuktaAnalysis.Field.FrobeniusPairingEstimates.pairing_le_of_finite_slope_probes (K := primeFieldAlgClosure p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V hInfinityOutsideResidueSet hq tripleWindowVariable HI S.δ
    hFiniteProbeScalePos hInfinityScalePos hInfinityScaleLeHalfResidueTotal hδ hδ1 hShiftPairingErrorNonneg ho₁ (T := w.reduceFiltration p (S.B.top w.W)) (T' := w.reduceFiltration p (S.B.negateInput w.W))
    (infinityProbeFiltration := S.E.residuePartitionFiltration S.E.Y) S.joint_block_reduced_dual_pair (fun z => S.E.residuePartitionFiltration fun o => (S.E.movedBoxCoordinate (hNonnegativeOrCompatible z) o, S.E.shearProfileData.T₀ o))
    (fun z => S.Φ (hNonnegativeOrCompatible z)) (fun z => S.u (hNonnegativeOrCompatible z)) ?_ baseAndLeftProfileMass distinguishedProfileMass S.baseSectionNormSq S.placedSectionNormSq (conePairing (S.Φ S.D.c₀) (S.u S.D.c₀)) ?_ ?_ ?_
    (ξ := ζ) (η := S.E.normalizedLocalDivisor) hIdealNeBot S.E.has_finite_degree hSourceProbeNormSqBound hRateMulNNonneg hJ1 ?_ ?_ ?_ ?_ ?_ hWitnessJointDualPairingLower ?_).trans ?_
  any_goals (intro z hz; obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz; simp only [hleft])
  · exact infty_and_finite_probes_box_eq_top S v
  · simp only [FrobeniusShiftStep.Φ, FrobeniusShiftStep.baseSectionNormSq, S.base_section_norm_eq_at_zero v]
  · simp only [FrobeniusShiftStep.u, FrobeniusShiftStep.placedSectionNormSq, S.placed_section_norm_eq_at_zero v]
  · exact le_of_eq (S.cone_pairing_eq_joint_moment v).symm
  · refine le_trans ?_ (S.E.right_mass_le_infty_slope_sub_defect HI hInfinityScaleGeOne hTargetUpperLeInfinityScale hInfinityScaleLeBetaScaleSq)
    have : (0 : ℝ) ≤ HI * S.E.distinguishedProfileMass := mul_nonneg hInfinityScaleNonneg hModLeQ2
    rw [hShiftPairingErrorFormula]
    linarith
  · exact hJ2 v
  · refine le_trans ?_ (S.E.left_mass_le_slope_at_residue v tripleWindowVariable hFiniteProbeScaleLeTargetLower)
    have h1 : (tripleWindowVariable : ℝ) * S.placedSectionNormSq ≤ tripleWindowVariable * (S.E.baseAndLeftProfileMass + S.realizationError) := mul_le_mul_of_nonneg_left S.norm_sq_placed_le_target_mass_add hFiniteProbeScaleSign
    have h2 : (tripleWindowVariable : ℝ) * S.realizationError ≤ g.β * S.comparisonBase ^ 2 * S.comparisonBase ^ (-145 : ℤ) :=
      mul_le_mul hFiniteProbeScaleLeBetaBaseSq S.realization_error_le_inv_pow_five S.realization_error_nonneg (by positivity)
    rw [mul_assoc, e2] at h2
    rw [hShiftPairingErrorFormula]
    linarith
  · exact hScaledSourceSectionSlopeLower v
  · obtain ⟨V₁, hV₁, hPlacedShearMismatchProb, hPlacedShearProfileRealized⟩ := S.placed_sections_realize_shear v
    have h := S.E.norm_sq_le_residue_slope_add_error (S.D.ul v) (hoff v) (hh v) v (by rw [S.residue_representatives_eq]) V₁ hV₁ hPlacedShearMismatchProb (S.us v) hPlacedShearProfileRealized tripleWindowVariable hFiniteProbeEqTargetProfileScale.le
    rw [S.placed_section_norm_eq_at_zero v, S.T_eq] at h
    refine le_trans ?_ h
    have h3 : (tripleWindowVariable : ℝ) * ((radialNorm (w.reduceFiltration p (S.us S.D.c₀)) + 1) * (S.comparisonBase ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.comparisonBase ^ 2 * S.comparisonBase ^ (-200 : ℤ) := mul_le_mul hFiniteProbeScaleLeBetaBaseSq hs (by positivity) (by positivity)
    rw [mul_assoc, hSecondComponentAbsBounds] at h3
    unfold FrobeniusShiftStep.placedSectionNormSq FrobeniusShiftStep.u
    rw [hShiftPairingErrorFormula]
    linarith
  · have hB' : S.B.Is fun o => (S.E.shearProfileData.X o, S.E.shearProfileData.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.left_tuple_samples_eq, S.right_samples_eq]; exact S.hB
    have h := S.E.neg_side_mass_le_dual_block_pairing S.B hB'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hInfinityScaleNonneg)
    have hm := mul_le_mul_of_nonneg_left S.target_mass_le_norm_sq_placed_add hInfinityScaleNonneg
    have hTargetSlopeErrorNonneg : 0 ≤ S.E.o := by rw [hPairingErrorIdentity]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ hInfinityScaleLeBetaScaleSq (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right hTargetSlopeErrorNonneg hr
    have h3 : (HI : ℝ) * S.realizationError ≤ g.β * S.comparisonBase ^ 3 * S.comparisonBase ^ (-145 : ℤ) :=
      mul_le_mul hInfinityScaleLeBetaBaseCube S.realization_error_le_inv_pow_five S.realization_error_nonneg (by positivity)
    rw [mul_assoc, hFirstDerivedBound] at h3
    unfold FrobeniusShiftStep.placedSectionNormSq FrobeniusShiftStep.u
    rw [hShiftPairingErrorFormula]
    linarith
  rw [hMeshLeRadius, hShiftPairingErrorFormula]
  show conePairing ζ S.E.normalizedLocalDivisor + S.comparisonBase ^ (-40 : ℤ) * (S.baseSectionNormSq + S.placedSectionNormSq) / 2 + 12 * (g.β * S.comparisonBase ^ (-140 : ℤ)) / ((S.comparisonBase ^ (-40 : ℤ)) ^ 2 * tripleWindowVariable) +
    2 * S.comparisonBase ^ (-200 : ℤ) / S.comparisonBase ^ (-40 : ℤ) ≤ conePairing ζ S.E.normalizedLocalDivisor + S.comparisonBase ^ (-31 : ℤ)
  linarith

/-- The logarithmic house of each section coefficient is bounded by the square of the scale. -/
theorem log_one_add_house_ul_le_sq (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  ThirtiethPowerBounds.log_one_add_le_sq_of_le_pow62 sc.hundred_le_scale (NumberField.house_nonneg _) (S.D.pi_house_le_bound v)

/-- The squared radial norm of the first section is bounded by its reference quantity plus an inverse power error. -/
theorem section_norm_sq_le_phi_add_error : radialNorm S.D.normalizedLocalDivisor ^ 2 ≤ S.baseSectionNormSq + S.comparisonBase ^ (-200 : ℤ) := by
  obtain ⟨V₀, hOpenNeighborhood, hpr, hStructureIdentity⟩ := S.base_sections_realize_shear S.D.c₀
  have h1 := S.D.reduced_norm_sq_le_of_shear_profile (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (log_one_add_house_ul_le_sq S S.D.c₀) V₀ hOpenNeighborhood hpr _ hStructureIdentity
  have h2 := ThirtiethPowerBounds.add_one_mul_pow30_neg8_le_zpow_neg200 S.outer_scale_ge_hundred (radial_norm_nonneg _) S.norm_sq_base_section_le
  rw [S.T_eq] at h1
  simp only [FrobeniusShiftStep.baseSectionNormSq, FrobeniusShiftStep.Φ]
  linarith

/-- Establishes the section bounds for equal Galois twists and admissible lower and upper slope cutoffs. -/
theorem slope_bounds_of_equal_twists (hτ : S.E.shearProfileData.τ = S.D.shearProfileData.τ) (tripleWindowVariable HI : ℝ≥0) (hLocalRealizationWitness : (tripleWindowVariable : ℝ) ≤ S.D.lo)
    (hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2) (hInfinityScaleGeOne : 1 ≤ HI) (hDHiLeCutoff : S.D.hi ≤ HI)
    (hInfinityScaleLeBetaScaleSq : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.IsShiftPairingWitness S.D.normalizedLocalDivisor tripleWindowVariable HI S.D.baseAndLeftProfileMass S.D.distinguishedProfileMass := by
  have hβ := g.base_scale_pos
  have hT := S.outer_scale_ge_hundred
  have hTargetNonzero : 0 < S.comparisonBase := by linarith
  have hPointwiseRewrite : ∀ v, S.E.toRealCoordinates v = S.D.toRealCoordinates v := by
    intro v; simp only [ResidueSlopeData.toRealCoordinates, hτ, S.residue_representatives_eq]
  have hShearedSampleFormula : ∀ v, S.E.movedBoxCoordinate v = S.D.movedBoxCoordinate v := by
    intro v; simp only [ResidueSlopeData.movedBoxCoordinate, S.X_eq, S.residue_representatives_eq, S.right_samples_eq]
  have ho : S.D.o ≤ S.shiftPairingError := by
    simp only [ResidueSlopeData.o, FrobeniusShiftStep.shiftPairingError]; rw [S.T_eq]; exact ThirtiethPowerBounds.slope_error_pow30_le_beta_zpow_neg140 hT hβ.le
  have hWitnessCondition : 0 ≤ S.D.o := by simp only [ResidueSlopeData.o]; have := sc.T; positivity
  unfold FrobeniusShiftStep.IsShiftPairingWitness
  refine ⟨S.D.has_finite_degree, section_norm_sq_le_phi_add_error S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.right_mass_le_infty_slope_sub_defect HI hInfinityScaleGeOne hDHiLeCutoff hInfinityScaleLeBetaScaleSq
    rw [S.right_samples_eq]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.left_mass_le_slope_at_residue v tripleWindowVariable hLocalRealizationWitness
    rw [hPointwiseRewrite v, hShearedSampleFormula v, S.left_tuple_samples_eq]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, hOpenNeighborhood, hpr, hStructureIdentity⟩ := S.base_sections_realize_shear v
    have hStepContEps : ((S.δ * tripleWindowVariable : ℝ≥0) : ℝ) = S.comparisonBase ^ (-40 : ℤ) * tripleWindowVariable := by
      simp only [FrobeniusShiftStep.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg hTargetNonzero.le _)]
    have hDeltaMulLoLeBeta : ((S.δ * tripleWindowVariable : ℝ≥0) : ℝ) ≤ g.β := by
      rw [hStepContEps]; exact ThirtiethPowerBounds.zpow_neg40_mul_lo_le_beta hT hβ.le tripleWindowVariable.2 hFiniteProbeScaleLeBetaBaseSq
    have hDeltaMulLoLeDLimit : ((S.δ * tripleWindowVariable : ℝ≥0) : ℝ) ≤ S.D.shearProfileData.MatchesOrbitActivity := by rw [S.base_profile_scale_eq_beta]; exact hDeltaMulLoLeBeta
    have h1 := S.D.norm_sq_le_residue_slope_add_error (S.D.ul v) (S.D.off v) (log_one_add_house_ul_le_sq S v) v rfl V₀ hOpenNeighborhood hpr _ hStructureIdentity (S.δ * tripleWindowVariable) hDeltaMulLoLeDLimit
    rw [hPointwiseRewrite v]
    refine le_trans ?_ h1
    rw [S.base_section_norm_eq_at_zero v, S.T_eq]
    have h2 := ThirtiethPowerBounds.mul_add_one_decay_le_beta_zpow_neg140 hT (NNReal.coe_nonneg _) hDeltaMulLoLeBeta (radial_norm_nonneg _) S.norm_sq_base_section_le
    simp only [FrobeniusShiftStep.baseSectionNormSq, FrobeniusShiftStep.Φ, FrobeniusShiftStep.shiftPairingError]
    linarith
  · have h1 := S.D.neg_side_mass_le_dual_block_pairing S.B S.hB
    have hInfinityScaleNonneg : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right hInfinityScaleLeBetaScaleSq (div_nonneg hWitnessCondition hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 hInfinityScaleNonneg
    linarith

set_option maxHeartbeats 800000 in
/-- Bounds the pairing of equally twisted sections by the reduced base pairing plus an inverse power error. -/
theorem pairing_le_reduced_add_of_equal_twists (hτ : S.E.shearProfileData.τ = S.D.shearProfileData.τ) (hη : S.comparisonBase⁻¹ ≤ g.η) (hLogarithmicWidthBound : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (hParameterAtMostOne : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (hTargetLowerEndpointEq : S.E.lo ≤ g.β * S.comparisonBase ^ 3) :
    conePairing S.E.normalizedLocalDivisor S.D.normalizedLocalDivisor ≤ conePairing (S.Φ S.D.c₀) (w.reduceFiltration p S.u') + S.comparisonBase ^ (-31 : ℤ) := by
  have hβ := g.base_scale_pos
  have hT := S.outer_scale_ge_hundred
  have hTargetNonzero : 0 < S.comparisonBase := by linarith
  have hEtaPos : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr hTargetNonzero) hη
  have hPositiveMultiplicity : 0 ≤ S.E.lo := le_trans hβ.le S.E.half_scale_le_lower_endpoint
  have hPositiveExponentialTerm : 0 < Real.exp (-g.η) := Real.exp_pos _
  have hExpNegEtaLtOne : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, hCutoffScaleRelation⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, hPositiveExponentialTerm.le⟩, rfl⟩
  obtain ⟨windowLowerEndpointNNReal, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, hPositiveMultiplicity⟩, rfl⟩
  obtain ⟨betaNNReal, hBetaPowerComparison⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have hParameterPositive : 0 < θ := by rw [← NNReal.coe_pos, hCutoffScaleRelation]; exact hPositiveExponentialTerm
  have hMixingParameterLtOne : θ < 1 := by rw [← NNReal.coe_lt_coe, hCutoffScaleRelation, NNReal.coe_one]; exact hExpNegEtaLtOne
  have hOneSubThetaNNPos : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt hMixingParameterLtOne
  have hBetaNNRealPos : 0 < betaNNReal := by rw [← NNReal.coe_pos, hBetaPowerComparison]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * windowLowerEndpointNNReal := ⟨_, rfl⟩
  obtain ⟨ε, hEpsEqOneSubThetaMul⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * betaNNReal := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hEpsEqOneSubThetaMul]; exact mul_pos hOneSubThetaNNPos hBetaNNRealPos
  have hc : ε / (1 - θ) = betaNNReal := by rw [hEpsEqOneSubThetaMul, mul_div_cancel_left₀ _ hOneSubThetaNNPos.ne']
  have hEpsCoeEqDecayGap : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [hEpsEqOneSubThetaMul, NNReal.coe_mul, NNReal.coe_sub hMixingParameterLtOne.le, NNReal.coe_one, hCutoffScaleRelation, hBetaPowerComparison]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, hCutoffScaleRelation, hloc]
  have hPositiveOrNonneg : (0 : ℝ) ≤ t := t.2
  have hStepLeLo : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.comparisonBase ^ 3 := hStepLeLo.trans hTargetLowerEndpointEq
  have hIntegralExchangeOrNonneg : g.β * S.comparisonBase ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, hFEqDPartition⟩ : ∃ F, F = S.D.residuePartitionFiltration S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, hApproximationIdentity⟩ : ∃ y, y = w.reduceFiltration p S.u' := ⟨_, rfl⟩
  have hEF : S.E.residuePartitionFiltration S.E.Y = F := by rw [hFEqDPartition, S.right_samples_eq]
  have hOr := S.target_infty_order_le
  obtain ⟨Or, hOrderControl⟩ : ∃ Or, Or = S.E.infinityOrderBound (6 * S.E.localProfileTolerance * √sc.T) := ⟨_, rfl⟩
  rw [← hOrderControl] at hOr
  have hIndexPos : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have hWitnessEstimate := S.E.shearProfileData.beta_le_scale
  have hNormScaleNonneg : 0 < S.E.shearProfileData.MatchesOrbitActivity := lt_of_lt_of_le hβ hWitnessEstimate
  have hPairingTPos : 0 < sc.T := by rw [S.T_eq]; positivity
  have hOrderBoundNonneg : 0 ≤ Or := by
    rw [hOrderControl]; simp only [ResidueSlopeData.infinityOrderBound, ResidueSlopeData.localProfileTolerance]; positivity
  have hRealizationErrorLeInvPowFive := S.realization_error_nonneg
  have hny := radial_norm_nonneg y
  have hPairingErrorIdentity : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have hEErrorEqFourNegNine : S.E.localProfileTolerance = 4 * sc.T ^ (-9 : ℤ) := rfl
  have hDErrorEqFourNegNine : S.D.localProfileTolerance = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨swapLoss, hSwapLossEq⟩ : ∃ swapLoss : ℝ, swapLoss = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.shearProfileData.MatchesOrbitActivity) +
      S.E.lo * S.realizationError + g.β * (radialNorm y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.shearProfileData.MatchesOrbitActivity ^ 2) := ⟨_, rfl⟩
  have hUniformPointwiseBound := S.E.base_mass_infty_slope_bound hOr windowLowerEndpointNNReal hloc.le
  rw [hEF] at hUniformPointwiseBound
  have hRepresentationSmul : θ⁻¹ • (t • F) = windowLowerEndpointNNReal • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ hParameterPositive.ne']
  have hg1 : (t : ℝ) * (S.E.baseProfileMass + S.realizationError) / θ - swapLoss ≤ CompletedFamilyFiltration.asymptoticJetPairing OnePoint.infty (θ⁻¹ • (t • F)) S.E.normalizedLocalDivisor := by
    rw [hRepresentationSmul]
    refine le_trans ?_ hUniformPointwiseBound
    have hSplitScaleNeZero : (θ : ℝ) ≠ 0 := by rw [hCutoffScaleRelation]; exact hPositiveExponentialTerm.ne'
    have e1 : (t : ℝ) * (S.E.baseProfileMass + S.realizationError) / θ = windowLowerEndpointNNReal * (S.E.baseProfileMass + S.realizationError) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (radialNorm y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.shearProfileData.MatchesOrbitActivity ^ 2) := by positivity
    rw [hSwapLossEq, ← hPairingErrorIdentity]
    nlinarith
  have hLocalPairingEstimate := S.E.swapped_norm_sq_le_infty_slope hOr S.u' S.updated_section_realizes_swap (ε / (1 - θ)) (by rw [hc, hBetaPowerComparison]; exact hWitnessEstimate)
  rw [← hApproximationIdentity] at hLocalPairingEstimate
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * radialNorm y ^ 2 - swapLoss ≤
      CompletedFamilyFiltration.asymptoticJetPairing OnePoint.infty ((ε / (1 - θ)) • y) S.E.normalizedLocalDivisor := by
    refine le_trans ?_ hLocalPairingEstimate
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, hBetaPowerComparison]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.shearProfileData.MatchesOrbitActivity) := by positivity
    have : 0 ≤ S.E.lo * S.realizationError := mul_nonneg hPositiveMultiplicity hRealizationErrorLeInvPowFive
    rw [hSwapLossEq]
    linarith
  have hg3 : conePairing (t • F) y ≤ (t : ℝ) * (S.E.baseProfileMass + S.realizationError) := by
    rw [cone_pairing_smul_left, cone_pairing_comm, hApproximationIdentity, hFEqDPartition]
    exact mul_le_mul_of_nonneg_left S.inner_updated_target_le hPositiveOrNonneg
  have hESlopeResidualBound := S.E.swapped_filtration_dist_infty_le hOr S.u' S.updated_section_realizes_swap
  rw [← hApproximationIdentity] at hESlopeResidualBound
  have hPairingComparison := ShuktaAnalysis.Field.FrobeniusPairingEstimates.valuationFiltrationPairingSum _ OnePoint.infty θ ε hParameterPositive hMixingParameterLtOne hε0 hg1 hg2 hg3 hESlopeResidualBound
  have hFEqReducedTop : F = w.reduceFiltration p (S.targetBlock.top w.W) := by
    rw [reduce_block_top_eq, hFEqDPartition]; exact S.target_block_represents_sample.top.symm
  have hReducedSectionsBoxZero : ValuedFiltration.IsOppositeFiltration (w.reduceFiltration p (S.targetBlock.top w.W)) (w.reduceFiltration p (S.targetBlock.negateInput w.W)) := by
    have h := reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p S.targetBlock 1
    rwa [one_smul, one_smul] at h
  have hPreservedCondition : ValuedFiltration.IsOppositeFiltration (t • F) (t • w.reduceFiltration p (S.targetBlock.negateInput w.W)) := by
    rw [hFEqReducedTop]; exact hReducedSectionsBoxZero.smul t
  have hk : ValuedFiltration.IsSplitAlongFiltration (t • F) (t • w.reduceFiltration p (S.targetBlock.negateInput w.W)) y := by
    rw [hFEqReducedTop, hApproximationIdentity]; exact ValuedFiltration.IsOppositeFiltration.is_split_along_scale_pair hReducedSectionsBoxZero S.updated_section_target_compatible t
  have hζ := S.E.reduced_norm_sq_le_of_swapped_profile S.u' S.updated_section_realizes_swap
  rw [← hApproximationIdentity] at hζ
  have hDInfinitySlopeBound := S.D.right_mass_le_infty_slope_sub_defect t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact hParameterAtMostOne)
    (by rw [htc]; exact hθ) (htT.trans hIntegralExchangeOrNonneg)
  rw [← hFEqDPartition] at hDInfinitySlopeBound
  obtain ⟨V₀, hOpenNeighborhood, hpr, hStructureIdentity⟩ := S.base_sections_realize_shear S.D.c₀
  have hFiberCardOrComparison := S.D.dist_residue_fiber_le_of_shear (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (log_one_add_house_ul_le_sq S S.D.c₀) S.D.c₀ rfl V₀ hOpenNeighborhood hpr _ hStructureIdentity
  have hβ' : -((t : ℝ) * (S.D.distinguishedProfileMass + S.realizationError)) ≤ conePairing (S.Φ S.D.c₀) (t • w.reduceFiltration p (S.targetBlock.negateInput w.W)) := by
    rw [cone_pairing_smul_right]
    have h := mul_le_mul_of_nonneg_left S.negY hPositiveOrNonneg
    unfold FrobeniusShiftStep.Φ
    linarith
  rw [sub_sub] at hPairingComparison
  have hNormSqLePairing := ShuktaAnalysis.Field.FrobeniusPairingEstimates.swap _ OnePoint.infty (S.D.toRealCoordinates S.D.c₀) ε hPreservedCondition hk hPairingComparison hζ S.D.has_finite_degree hDInfinitySlopeBound hFiberCardOrComparison hβ'
  have hω : radialNorm S.D.normalizedLocalDivisor ^ 2 ≤ S.comparisonBase ^ 6 + 1 := by
    have h1 := section_norm_sq_le_phi_add_error S
    have h2 : S.comparisonBase ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.baseSectionNormSq ≤ S.comparisonBase ^ 6 := S.norm_sq_base_section_le
    linarith
  have hBetaDivTwiceScaleLeEps : g.β / (2 * S.comparisonBase) ≤ ε := by rw [hEpsCoeEqDecayGap]; exact beta_div_twice_base_le_exp_gap hTargetNonzero hη hLogarithmicWidthBound hβ.le
  have hErrorUpper : (ε : ℝ) ≤ g.β := by rw [hEpsCoeEqDecayGap]; nlinarith
  have hnum := EqualTwistSwapErrors.same_twist_swap_error_le_eps_zpow (T := sc.T) (MatchesOrbitActivity := S.E.shearProfileData.MatchesOrbitActivity) (k := S.E.cur.k) (lo := S.E.lo) (realizationError := S.realizationError)
    (ny := radialNorm y) (hPartitionComparison := radialNorm F) (partnerNorm := radialNorm S.D.normalizedLocalDivisor) (Or := Or) hT S.T_eq hβ hWitnessEstimate hIndexPos
    (by rw [hOrderControl]; rfl) hBetaDivTwiceScaleLeEps hErrorUpper hPositiveOrNonneg htT hPositiveMultiplicity hTargetLowerEndpointEq hRealizationErrorLeInvPowFive S.realization_error_le_inv_pow_five hny (by rw [hApproximationIdentity]; exact S.norm_sq_updated_section_le)
    (radial_norm_nonneg _) (by rw [hFEqDPartition]; exact S.norm_sq_target_sample_le) (radial_norm_nonneg _) hω
  rw [radial_norm_smul] at hNormSqLePairing
  rw [← hSwapLossEq] at hnum
  rw [hDErrorEqFourNegNine, hEErrorEqFourNegNine] at hNormSqLePairing
  have hEpsMulSwapPairingLe : (ε : ℝ) * conePairing S.E.normalizedLocalDivisor S.D.normalizedLocalDivisor ≤ ε * conePairing (w.reduceFiltration p (S.xs S.D.c₀)) y + t * (S.D.distinguishedProfileMass + S.realizationError) -
      (t * S.D.distinguishedProfileMass - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * radialNorm F + ε * radialNorm y) +
      radialNorm S.D.normalizedLocalDivisor * √((ε : ℝ) ^ 2 * ((radialNorm y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (swapLoss + t * radialNorm F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.shearProfileData.MatchesOrbitActivity))) := hNormSqLePairing
  have hfin : (ε : ℝ) * conePairing S.E.normalizedLocalDivisor S.D.normalizedLocalDivisor ≤ ε * (conePairing (S.Φ S.D.c₀) y + S.comparisonBase ^ (-31 : ℤ)) := by
    clear * - hEpsMulSwapPairingLe hnum
    unfold FrobeniusShiftStep.Φ
    linarith
  rw [← hApproximationIdentity]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftStep

open MeasureTheory

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SelectedTupleUniformity

open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

theorem valuation_contraction_comparison {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : DigitSampleSpace → (A × B) × C}
    (h : IsLocallyUniform Z) (f : B → A) : IsLocallyUniform (commonRefinement (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : IsLocallyUniform (commonRefinement (commonRefinement (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv h e
  exact DigitProbabilityLemmas.locally_uniform_fst_of_pair h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

/-- Indexes a fresh target, one distinguished selected position, and the remaining selected positions using two nested option types. -/
def selectedPairIndex (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem selected_pair_index_injective {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (selectedPairIndex pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [selectedPairIndex, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

/-- A jointly uniform family remains uniform when regrouped into a selected coordinate, a fresh target, and the remaining selected coordinates. -/
theorem uniform_pair_and_remaining_selected (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates D (coordinateModuli γ)) (h : IsLocallyUniform (fun o γ => X γ o)) :
    IsLocallyUniform (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli (selectedPairIndex pos α₀ y) (selected_pair_index_injective hpos hy) X h
  let e : (∀ β, modularBasisCoordinates D (coordinateModuli (selectedPairIndex pos α₀ y β))) ≃
      ((modularBasisCoordinates D (coordinateModuli (pos α₀)) × modularBasisCoordinates D (coordinateModuli y)) × ∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (coordinateModuli (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv h1 e

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SelectedTupleUniformity

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateContraction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


section
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ} {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError}
  {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi'} {sourceAutomorphism : L ≃ₐ[ℚ] L}

theorem FrobeniusComparisonData.target_infty_order_le (hH : HasStepDigitPatternLifts L) (hc : (reduced_shear_pairing_le_error hH).choose ≤ c) (EncodedInteraction : FrobeniusComparisonData I sourceAutomorphism) (q : ℕ) (hq : 2 * scaleRankCutoff sc g ≤ q) :
    (w.res p).integratedReductionOrder EncodedInteraction.E.cur.D.divisorFiltration OnePoint.infty q ≤ EncodedInteraction.E.infinityOrderBound (6 * EncodedInteraction.E.localProfileTolerance * √sc.T) := by
  have hx0 : pos α₀ = x := I.selected_position_eq_source
  subst hx0
  have hHundredLeTime : 100 ≤ sc.T := sc.hundred_le_scale
  have hTargetNonzero : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card EncodedInteraction.C := by
    have hSideCondition : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr hSideCondition
    have hpos : 0 < Fintype.card EncodedInteraction.C := Fintype.card_pos_iff.mpr ⟨EncodedInteraction.D.c₀⟩
    have h1 := EncodedInteraction.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC EncodedInteraction.D.c₀
  have hu : p.1.ι (EncodedInteraction.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : EncodedInteraction.E.shearProfileData.τ = σ := EncodedInteraction.hE.1
    have key : p.1.ι (EncodedInteraction.E.shearProfileData.τ • EncodedInteraction.E.ul w₀) = p.1.ι (EncodedInteraction.E.shearProfileData.τ • EncodedInteraction.E.ul EncodedInteraction.E.c₀) := by
      rw [hτ, K.frob, K.frob, EncodedInteraction.E.zero_representative_eq, EncodedInteraction.residue_representatives_eq, h0, map_zero]
    have := EncodedInteraction.E.inj key
    rw [EncodedInteraction.zero_representatives_eq] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((EncodedInteraction.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    ThirtiethPowerBounds.log_one_add_le_sq_of_le_pow62 hHundredLeTime (NumberField.house_nonneg _) (EncodedInteraction.D.pi_house_le_bound w₀)
  have hDX : EncodedInteraction.D.shearProfileData.X = X (pos α₀) := EncodedInteraction.hD.2.2.1
  have hDecompositionComponent : EncodedInteraction.D.shearProfileData.U (.inr ()) = X y := EncodedInteraction.hD.2.2.2.2.2.1
  have hUniformApproxWitness : EncodedInteraction.E.shearProfileData.X = X (pos α₀) := EncodedInteraction.hE.2.2.1
  have hT := SelectedTupleUniformity.uniform_pair_and_remaining_selected coordinateModuli I.positions_injective (α₀ := α₀) I.target_outside_selected_range X I.unitIntervalMeasure
  have hUpperStepLower : IsLocallyUniform (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w₀) (pos α.1) o),
      EncodedInteraction.D.shearProfileData.X o, EncodedInteraction.D.Y o)) := by
    have h := DigitProbabilityLemmas.locally_uniform_comp_equiv hT (Equiv.prodComm _ _)
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.positions_injective.ne α.2) _ _
    simp only [e1, ResidueSlopeData.Y, hDX, hDecompositionComponent]
    exact h
  have hUpdatedSelectedSamplesUniform : IsLocallyUniform (fun t α => Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w₀) (pos α) t) := by
    have hb := SelectedTupleUniformity.valuation_contraction_comparison hT
      (fun b => reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli (pos α₀)) (EncodedInteraction.D.ul w₀ * liftModularBasisVector (w.binaryFormBasisPolynomial 1) b))
    have hShearedSampleFormula : EncodedInteraction.D.movedBoxCoordinate w₀ = fun o => X (pos α₀) o + reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli (pos α₀)) (EncodedInteraction.D.ul w₀ * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X y o)) := by
      funext o
      simp only [ResidueSlopeData.movedBoxCoordinate, ResidueSlopeData.Y, hDX, hDecompositionComponent]
      rfl
    have hb' : IsLocallyUniform (commonRefinement (EncodedInteraction.D.movedBoxCoordinate w₀) (ResiduePreservingResampling.externalCoordinates (fun α => X (pos α)) α₀)) := by
      rw [hShearedSampleFormula]; exact hb
    have h2 := ResiduePreservingResampling.uniform_of_fiberwise_coordinate_update (fun α => X (pos α)) α₀ hb'
    have hFunctionEquality := Function.update_comp_eq_of_injective' X I.positions_injective α₀ (EncodedInteraction.D.movedBoxCoordinate w₀)
    have he : (fun t α => Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (EncodedInteraction.D.movedBoxCoordinate w₀) α t := by
      funext t α; exact congrFun (congrFun hFunctionEquality α) t
    rw [he]; exact h2
  have hus : EncodedInteraction.placedShearSection w₀ = K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w₀) (pos α)) := EncodedInteraction.placed_realization_eq_context_section _ hUpdatedSelectedSamplesUniform
  have hfo := (reduced_shear_pairing_le_error hH).choose_spec c hc cF w sc g comparisonBase σ p κ K α₀ (fun α => coordinateModuli (pos α))
    (K.projective_family_moduli_of_admissible fun α => I.ok.2 (pos α)) I.selected_moduli_admissible (fun α => Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w₀) (pos α))
    (coordinateModuli y) EncodedInteraction.D.shearProfileData.X EncodedInteraction.D.Y I.target_modulus_admissible (by exact_mod_cast I.ratio) hUpperStepLower (EncodedInteraction.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : conePairing (w.reduceFiltration p (EncodedInteraction.placedShearSection w₀)) (EncodedInteraction.E.residuePartitionFiltration EncodedInteraction.E.shearProfileData.X) ≤ 6 * EncodedInteraction.E.localProfileTolerance * √sc.T := by
    rw [hus, hUniformApproxWitness, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * EncodedInteraction.E.localProfileTolerance * √sc.T := by
    have hArithmeticRewrite := zpow_nonneg hTargetNonzero.le (-9 : ℤ)
    unfold ResidueSlopeData.localProfileTolerance
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hArithmeticRewrite)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, hOpenNeighborhood, hpr, hxn⟩ := EncodedInteraction.placed_shear_realizes_target_profile w₀
  have hShearLiftMismatchProbLe : uniformEventProb (fun o => V₀ o ≠ EncodedInteraction.E.shearProfileData.V none o + EncodedInteraction.E.ul w₀ * EncodedInteraction.E.shearProfileData.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [EncodedInteraction.residue_representatives_eq]; exact hpr
  exact EncodedInteraction.E.infty_order_le_of_source_pairing w₀ V₀ hOpenNeighborhood hShearLiftMismatchProbLe (EncodedInteraction.placedShearSection w₀) hxn _ hθ₀ hθ q hq

/-- Packages a pre-step structure FrobeniusComparisonData together with its upper bound into a full shift step FrobeniusShiftStep. -/
theorem FrobeniusComparisonData.to_shift_step_of_upper_bound (EncodedInteraction : FrobeniusComparisonData I sourceAutomorphism)
    (target_infty_order_le : ∀ q, 2 * scaleRankCutoff sc g ≤ q →
      (w.res p).integratedReductionOrder EncodedInteraction.E.cur.D.divisorFiltration OnePoint.infty q ≤ EncodedInteraction.E.infinityOrderBound (6 * EncodedInteraction.E.localProfileTolerance * √sc.T)) :
    ∃ S : FrobeniusShiftStep w sc g c (RemainingCoordinates x y) (OtherModularCoordinates w coordinateModuli x y) (modularBasisCoordinates w.D (coordinateModuli y)) (coordinateModuli x) (contractedSideFactor coordinateModuli x y) EncodedInteraction.C p,
      S.D = EncodedInteraction.D ∧ S.E = EncodedInteraction.E ∧ S.comparisonBase = comparisonBase ∧ S.xs = EncodedInteraction.baseShearSection ∧ S.us = EncodedInteraction.placedShearSection ∧ S.u' = EncodedInteraction.u' := by
  obtain ⟨B, sourceBlock, targetBlock, hB, hBX, target_block_represents_sample, updated_source_dual_pairing_ge, negY, joint_block_reduced_dual_pair, source_block_reduced_dual_pair, target_block_reduced_dual_pair, updated_section_target_compatible, base_section_source_compatible⟩ := EncodedInteraction.exists_comparison_blocks_with_pairings
  obtain ⟨-, hSourceScaleEqBeta, hXD, hSourceLeftTupleFormula, -, hSourceRightSampleFormula, -, -⟩ := EncodedInteraction.hD
  obtain ⟨-, -, hXE, hTargetLeftTupleFormula, -, hYE, -, -⟩ := EncodedInteraction.hE
  have hT : (0 : ℝ) < comparisonBase := lt_of_lt_of_le (by norm_num) K.outer_scale_ge_hundred
  refine ⟨⟨EncodedInteraction.D, EncodedInteraction.E, hXE.trans hXD.symm, hYE.trans hSourceRightSampleFormula.symm, hTargetLeftTupleFormula.trans hSourceLeftTupleFormula.symm, EncodedInteraction.residue_representatives_eq, EncodedInteraction.zero_representatives_eq, hSourceScaleEqBeta, comparisonBase, K.outer_scale_ge_hundred, K.T_eq, B, hB, sourceBlock, hBX, targetBlock, target_block_represents_sample, EncodedInteraction.baseShearSection, EncodedInteraction.base_shear_realizes_source_profile, EncodedInteraction.placedShearSection, EncodedInteraction.placed_shear_realizes_target_profile, EncodedInteraction.u', EncodedInteraction.updated_section_realizes_swapped_profile, EncodedInteraction.base_section_norm_eq_at_zero, EncodedInteraction.placed_section_norm_eq_at_zero, EncodedInteraction.cone_pairing_eq_joint_moment, EncodedInteraction.norm_sq_base_section_le, EncodedInteraction.norm_sq_placed_section_le, EncodedInteraction.norm_sq_updated_section_le, comparisonBase ^ (-145 : ℤ), by positivity, le_rfl, EncodedInteraction.abs_norm_sq_updated_sub_placed_le, EncodedInteraction.norm_sq_placed_le_target_mass_add, EncodedInteraction.target_mass_le_norm_sq_placed_add, EncodedInteraction.inner_base_source_le, EncodedInteraction.inner_updated_target_le, updated_source_dual_pairing_ge, negY, joint_block_reduced_dual_pair, source_block_reduced_dual_pair, target_block_reduced_dual_pair, updated_section_target_compatible, base_section_source_compatible, EncodedInteraction.target_single_mass_le, EncodedInteraction.norm_sq_source_sample_le, EncodedInteraction.norm_sq_target_sample_le, target_infty_order_le⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩


end

/-- Collects the scale, beta, Frobenius factor and grid spacing bounds supplied by the pairing data. -/
theorem pairing_scale_beta_frobenius_eta_bounds {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (hc : 1 ≤ c) :
    100 ≤ comparisonBase ∧ 2 ≤ g.β ∧ 1 ≤ inverseFrobeniusExponent p ∧ inverseFrobeniusExponent p ≤ comparisonBase ∧ comparisonBase⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.outer_scale_ge_hundred
  have := sc.hundred_le_scale
  have hβ : sc.T ^ c ≤ g.β := K.scale_capacity_bound.1.2.2.2.1
  have hIntermediateComparison : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hP1 : (1 : ℝ) ≤ (liftedRationalPrime p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : liftedResidueDegree p ≤ Fintype.card w.D := by
    rw [show Fintype.card w.D = Module.finrank ℚ L by exact_mod_cast w.toNumberFieldLocalShuktaData.basis_card_cast_eq_finrank]
    exact (residue_norm_prime_pow_and_degree p).2.2
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.log_step_pos, g.log_step_le_one_fiftieth.trans (by norm_num)⟩
  calc inverseFrobeniusExponent p = (liftedRationalPrime p : ℝ) ^ (liftedResidueDegree p - 1) := rfl
    _ ≤ (liftedRationalPrime p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ comparisonBase := K.prime_pow_basis_card_le_scale


/-- Provides a uniform threshold for the coordinate pairing comparison, either via Frobenius pullback or with equal Galois twists. -/
theorem exists_coordinate_bound (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) X x y lo hi pos α₀ lo' hi' (I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi'),
      (IsProfileDropAtAutomorphism (g := g) a x y 1 lo hi ∧ lo ≤ lo' ∧ inverseFrobeniusExponent p * hi ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p * lo / 2 ∧ hi' ≤ Real.exp (-g.η) * lo * inverseFrobeniusExponent p) ∨
      (IsProfileDropAtAutomorphism (g := g) a x y σ lo hi ∧ hi ≤ Real.exp (-g.η) * lo' ∧ hi' ≤ hi * inverseFrobeniusExponent p ∧ hi * inverseFrobeniusExponent p ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p * lo / 2) →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X))
               (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible fun α => I.ok.2 (pos α))
                 fun α => X (pos α))) ≤
        conePairing (w.reduceFiltration p (Λ.toRealCoordinates X))
          (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (Function.update pos α₀ y α)) (K.projective_family_moduli_of_admissible fun α => I.ok.2 _)
            fun α => X (Function.update pos α₀ y α))) + comparisonBase ^ (-30 : ℤ) := by
  obtain ⟨c₁, hc₁, hCD⟩ := exists_identity_to_frob_comparison_data hH
  obtain ⟨c₃, -, hCD'⟩ := exists_same_aut_comparison_data hH
  refine ⟨max c₁ (max c₃ (reduced_shear_pairing_le_error hH).choose), le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X x y lo hi pos α₀ lo' hi' I hW
  have hScalePowLeLo := I.half_scale_le_lower_endpoint
  have hEndpointsOrdered := I.lo_le
  have hhi := I.valuation_capacity_bound
  obtain ⟨hHundredLeTime, hExponentOrBudgetBound, hQHeightPos, hLevelGadgetBounds, hInvScaleLeEta, hEtaPos, hLogarithmicWidthBound⟩ := pairing_scale_beta_frobenius_eta_bounds K (by omega)
  have hPositiveMultiplicity : 0 ≤ lo := by linarith
  have hEndpointUpperComparison : 2 ≤ lo := by linarith
  have hHiBound : 2 ≤ hi := by linarith
  have hTargetNonzero : 0 < comparisonBase := by linarith
  have hWeightNonnegative : 0 ≤ inverseFrobeniusExponent p := by linarith
  have hShiftScaleLowerComparison : comparisonBase ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hStrictNondegeneracy : 0 ≤ g.β := by linarith
  have hFrobHiLeBetaCube : inverseFrobeniusExponent p * hi ≤ g.β * comparisonBase ^ 3 := by
    calc inverseFrobeniusExponent p * hi ≤ comparisonBase * (g.β * comparisonBase ^ 2) := mul_le_mul hLevelGadgetBounds hhi (by linarith) hTargetNonzero.le
      _ = g.β * comparisonBase ^ 3 := by ring
  set tripleWindowVariable : ℝ≥0 := lo.toNNReal
  have hLocalRealizationWitness : (tripleWindowVariable : ℝ) = lo := Real.coe_toNNReal _ hPositiveMultiplicity
  rcases hW with ⟨hSourceStepWindowData, hLowerSlopeSeparation, hq, hUpperEndpointDef⟩ | ⟨hSourceStepWindowData, hFrobSlopeSeparation, hUpperEndpointDef, hq⟩
  on_goal 1 =>
    obtain ⟨E, hSourceLowerEndpointEq, hSourceUpperEndpointEq, hTargetLowerEndpointEq, hTargetUpperEndpointEq⟩ :=
      hCD c (by omega) cF hcF w sc g comparisonBase σ p κ K ν coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi' I hSourceStepWindowData hLowerSlopeSeparation hq hUpperEndpointDef
  on_goal 2 =>
    obtain ⟨E, hSourceLowerEndpointEq, hSourceUpperEndpointEq, hTargetLowerEndpointEq, hTargetUpperEndpointEq⟩ :=
      hCD' c (by omega) cF hcF w sc g comparisonBase σ p κ K ν coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi' I hSourceStepWindowData hFrobSlopeSeparation hUpperEndpointDef hq
  all_goals
    obtain ⟨S, hSD, hSE, hT, hxs, hus, hu'⟩ := E.to_shift_step_of_upper_bound (E.target_infty_order_le hH (by omega))
  all_goals have hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2 := by rw [hLocalRealizationWitness, hT]; linarith
  on_goal 1 =>
    have hDTwistEq : S.D.shearProfileData.τ = 1 := by rw [hSD]; exact E.hD.1
    have hQ : ∀ a : 𝓞 L, p.1.ι (S.E.shearProfileData.τ • a) ^ ((p.1.P : ℕ) ^ (liftedResidueDegree p - 1)) = p.1.ι a := by
      intro b; rw [hSE, E.hE.1]; exact (residue_eq_frob_pow_inverse p K.frob b).symm
    have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hEtaPos.le)
    have hFortyNineFiftiethsLeDecay : 49 / 50 ≤ Real.exp (-g.η) := by
      have := Real.add_one_le_exp (-g.η); linarith [g.log_step_le_one_fiftieth]
    have shift_scale_tendsto_atTop := S.slope_bounds_iterated_frobenius hDTwistEq hQ tripleWindowVariable (by rw [hLocalRealizationWitness, hSD, hSourceLowerEndpointEq]) hFiniteProbeScaleLeBetaBaseSq (by rw [hSD, hSourceUpperEndpointEq]; linarith)
    rw [show S.D.hi = hi by rw [hSD, hSourceUpperEndpointEq]] at shift_scale_tendsto_atTop
    set HI : ℝ≥0 := (inverseFrobeniusExponent p * hi).toNNReal
    have hFirstDigitEntropy : (HI : ℝ) = inverseFrobeniusExponent p * hi := Real.coe_toNNReal _ (mul_nonneg hWeightNonnegative (by linarith))
    have hInfinityScaleGeOne : 1 ≤ HI := by
      rw [← NNReal.coe_le_coe, hFirstDigitEntropy, NNReal.coe_one]; exact one_le_mul_of_one_le_of_one_le hQHeightPos (by linarith)
    have hShiftUpper : Real.exp (-g.η) * lo * inverseFrobeniusExponent p ≤ inverseFrobeniusExponent p * hi := by
      calc Real.exp (-g.η) * lo * inverseFrobeniusExponent p ≤ 1 * hi * inverseFrobeniusExponent p :=
            mul_le_mul_of_nonneg_right (mul_le_mul hem hEndpointsOrdered hPositiveMultiplicity zero_le_one) hWeightNonnegative
        _ = inverseFrobeniusExponent p * hi := by ring
    have hSectionPairingComparison := S.base_placed_pairing_le_witness_pairing S.iteratedFrobeniusSection tripleWindowVariable HI S.D.baseAndLeftProfileMass S.D.distinguishedProfileMass shift_scale_tendsto_atTop (by rw [hLocalRealizationWitness]; exact hScalePowLeLo) hFiniteProbeScaleLeBetaBaseSq (by rw [hLocalRealizationWitness, hSE, E.hE.2.1])
      (by rw [hLocalRealizationWitness, hSE, hTargetLowerEndpointEq]; exact hLowerSlopeSeparation) hInfinityScaleGeOne
      (by rw [hFirstDigitEntropy, hSE, hTargetUpperEndpointEq]; exact hUpperEndpointDef.trans hShiftUpper)
      (by rw [hFirstDigitEntropy]; exact hFrobHiLeBetaCube.trans (mul_le_mul_of_nonneg_left hShiftScaleLowerComparison hStrictNondegeneracy)) (by rw [hFirstDigitEntropy, hT]; exact hFrobHiLeBetaCube)
      (by rw [hFirstDigitEntropy, hLocalRealizationWitness, E.residue_index_card_eq_prime_pow]; exact_mod_cast hq)
    have hswap := S.frobenius_pairing_le_reduced_add_error hDTwistEq hQ (by rw [hT]; exact hInvScaleLeEta) hLogarithmicWidthBound (by rw [hSD, hSE, hTargetUpperEndpointEq, hSourceLowerEndpointEq]; exact hUpperEndpointDef)
      (by
        rw [hSD, hSourceLowerEndpointEq]
        have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith only [hFortyNineFiftiethsLeDecay, hEndpointUpperComparison]
        exact one_le_mul_of_one_le_of_one_le h1 hQHeightPos)
      (by
        rw [hSD, hSourceLowerEndpointEq, hT]
        calc Real.exp (-g.η) * lo * inverseFrobeniusExponent p ≤ 1 * (g.β * comparisonBase ^ 2) * comparisonBase :=
              mul_le_mul (mul_le_mul hem (hEndpointsOrdered.trans hhi) hPositiveMultiplicity zero_le_one) hLevelGadgetBounds hWeightNonnegative (by positivity)
          _ = g.β * comparisonBase ^ 3 := by ring)
    have hcomm := MetricCone.cone_pairing_comm (w.reduceFiltration p S.u') (S.Φ S.D.c₀)
  on_goal 2 =>
    have hτ : S.E.shearProfileData.τ = S.D.shearProfileData.τ := by rw [hSD, hSE, E.hD.1, E.hE.1]
    have hPointwiseFormula : 1 ≤ Real.exp g.η := Real.one_le_exp hEtaPos.le
    have hExpEtaLeScale : Real.exp g.η ≤ comparisonBase :=
      (Real.exp_le_exp.mpr hLogarithmicWidthBound).trans (by linarith [Real.exp_one_lt_d9])
    set HI : ℝ≥0 := (inverseFrobeniusExponent p * hi).toNNReal
    have hFirstDigitEntropy : (HI : ℝ) = inverseFrobeniusExponent p * hi := Real.coe_toNNReal _ (mul_nonneg hWeightNonnegative (by linarith))
    have hInfinityScaleGeOne : 1 ≤ HI := by
      rw [← NNReal.coe_le_coe, hFirstDigitEntropy, NNReal.coe_one]; exact one_le_mul_of_one_le_of_one_le hQHeightPos (by linarith)
    have shift_scale_tendsto_atTop := S.slope_bounds_of_equal_twists hτ tripleWindowVariable HI (by rw [hLocalRealizationWitness, hSD, hSourceLowerEndpointEq]) hFiniteProbeScaleLeBetaBaseSq hInfinityScaleGeOne
      (by rw [hFirstDigitEntropy, hSD, hSourceUpperEndpointEq]; exact le_mul_of_one_le_left (by linarith) hQHeightPos)
      (by rw [hFirstDigitEntropy]; exact hFrobHiLeBetaCube.trans (mul_le_mul_of_nonneg_left hShiftScaleLowerComparison hStrictNondegeneracy))
    have hSectionPairingComparison := S.base_placed_pairing_le_witness_pairing S.D.normalizedLocalDivisor tripleWindowVariable HI S.D.baseAndLeftProfileMass S.D.distinguishedProfileMass shift_scale_tendsto_atTop (by rw [hLocalRealizationWitness]; exact hScalePowLeLo) hFiniteProbeScaleLeBetaBaseSq (by rw [hLocalRealizationWitness, hSE, E.hE.2.1])
      (by rw [hLocalRealizationWitness, hSE, hTargetLowerEndpointEq]; exact hEndpointsOrdered.trans (le_mul_of_one_le_left (by linarith) hPointwiseFormula)) hInfinityScaleGeOne
      (by rw [hFirstDigitEntropy, hSE, hTargetUpperEndpointEq, mul_comm]; exact hUpperEndpointDef)
      (by rw [hFirstDigitEntropy]; exact hFrobHiLeBetaCube.trans (mul_le_mul_of_nonneg_left hShiftScaleLowerComparison hStrictNondegeneracy)) (by rw [hFirstDigitEntropy, hT]; exact hFrobHiLeBetaCube)
      (by rw [hFirstDigitEntropy, hLocalRealizationWitness, E.residue_index_card_eq_prime_pow, mul_comm (inverseFrobeniusExponent p) hi]; exact_mod_cast hq)
    have hswap := S.pairing_le_reduced_add_of_equal_twists hτ (by rw [hT]; exact hInvScaleLeEta) hLogarithmicWidthBound
      (by rw [hSD, hSE, hSourceUpperEndpointEq, hTargetLowerEndpointEq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
      (by rw [hSE, hTargetLowerEndpointEq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
      (by
        rw [hSE, hTargetLowerEndpointEq, hT]
        calc Real.exp g.η * hi ≤ comparisonBase * (g.β * comparisonBase ^ 2) := mul_le_mul hExpEtaLeScale hhi (by linarith) hTargetNonzero.le
          _ = g.β * comparisonBase ^ 3 := by ring)
    have hcomm := MetricCone.cone_pairing_comm S.D.normalizedLocalDivisor S.E.normalizedLocalDivisor
  all_goals
    have h2 := twice_base_neg_pow_le_succ_zpow (comparisonBase := comparisonBase) (by linarith)
    have key : conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing (S.Φ S.D.c₀) (w.reduceFiltration p S.u') + comparisonBase ^ (-30 : ℤ) := by
      rw [hT] at hSectionPairingComparison hswap; linarith
    simpa only [FrobeniusShiftStep.Φ, FrobeniusShiftStep.u, hxs, hus, hSD, hu', E.base_section_zero_eq_realization, E.placed_section_zero_eq_context, E.updated_section_eq_context_update] using key


/-- Extracts equality of labels α = α' from equality of slot indices at the same prime. -/
theorem slotIndex_eq_right {κ : Type} {Ps : Finset (LiftedFiltration L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (frobeniusStageIndex p j α : FrobeniusStageIndex κ Ps n) = frobeniusStageIndex p j' α') : α = α' := by
  unfold frobeniusStageIndex at h
  split_ifs at h <;> simp_all

/-- Evaluates the slot index map to its explicit Sum.inr form whenever j ≠ 0. -/
theorem slotIndex_eq_inr_of_ne_zero {κ : Type} {Ps : Finset (LiftedFiltration L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (frobeniusStageIndex p j α : FrobeniusStageIndex κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem slotIndex_ne {κ : Type} {Ps : Finset (LiftedFiltration L)} {n : ℕ} (p : Ps) {j j' : ℕ} (h0 : j ≠ 0) (h : j < j') (h' : j' ≤ 2 * n + 1) (a b : κ) :
    (frobeniusStageIndex p j a : FrobeniusStageIndex κ Ps n) ≠ frobeniusStageIndex p j' b := by
  rw [slotIndex_eq_inr_of_ne_zero p h0, slotIndex_eq_inr_of_ne_zero p (by omega)]
  intro e
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem slotIndex_two_mul_add_one {κ : Type} {Ps : Finset (LiftedFiltration L)} {n : ℕ} (p : Ps) (a : κ) :
    (frobeniusStageIndex p (2 * n + 1) a : FrobeniusStageIndex κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [frobeniusStageIndex, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

/-- Telescoping bound F a ≤ F b + card κ * ε from single-coordinate update inequalities. -/
theorem le_add_card_mul_of_update_step {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

/-- Telescoping bound G n ≤ G (n + k) + k * ε from single-step inequalities G j ≤ G (j + 1) + ε. -/
theorem le_add_nat_mul_of_succ_step (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

/-- Derives P ^ (f - 1) * x ≤ P ^ f * y / 2 from 4 * x / P ≤ y and 1 ≤ f. -/
theorem pow_pred_mul_le_half (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem pow_pred_mul_exp_le_half (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (hSixteenQuotientLe : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  refine pow_pred_mul_le_half _ _ P f (by positivity) hf hP ?_
  rw [div_le_iff₀ hP, show t * η = a * η + (t - a) * η by ring, Real.exp_add]
  nlinarith [Real.exp_pos ((t - a) * η), mul_pos hβ (Real.exp_pos (a * η))]

/-- Shows that multiplying the (i + 1)-th grid level by exp (-g.η) recovers the i-th grid level. -/
theorem exp_neg_eta_mul_gridLevel_succ (g : IsScaledIntegral) (i : ℕ) : Real.exp (-g.η) * scaledGridLevel g (i + 1) = scaledGridLevel g i := by
  unfold scaledGridLevel
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

open Classical in
/-- Chains single-step shifts from slot sc.n to slot 2 * sc.n + 1, bounding the inner-product increase. -/
theorem inner_prod_mid_le_last_add (hH : HasStepDigitPatternLifts L) : ∃ localPairingThreshold : ℕ, 10 ≤ localPairingThreshold ∧ ∀ c₂ : ℕ, localPairingThreshold ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
      σ ≠ 1 →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero; ∀ p (hp : p ∈ Ps),
      conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples))
               (w.reduceFiltration p ((U.ctx p hp).U.projectiveFamilyBoxSum _ ((U.ctx p hp).projective_family_moduli_of_admissible fun α => (U.stage_profiles_admissible p hp).2 _)
                 fun α => U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ sc.n α))) ≤
        conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples))
          (w.reduceFiltration p ((U.ctx p hp).U.projectiveFamilyBoxSum _ ((U.ctx p hp).projective_family_moduli_of_admissible fun α => (U.stage_profiles_admissible p hp).2 _)
            fun α => U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨hIntegralScalingOrCountBound, hLogErrorTermLe, hA⟩ := exists_coordinate_bound hH
  refine ⟨hIntegralScalingOrCountBound, by omega, ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := exists_admissible_tower_stage_moduli (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := exists_tower_successive_modulus_gap (L := L) c₂ cF
  obtain ⟨hTransportedIdentity, h3⟩ := exists_tower_step_window_threshold (L := L) c₂ cF
  obtain ⟨fourCycleCellLabels, h4⟩ := LevelSystemEstimates.exists_level_system_pairing_estimate hH c₂ cF
  refine ⟨c1 + c2 + hTransportedIdentity + fourCycleCellLabels, ?_⟩
  intro c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.stageModulusNeZero
  have hGeodesicComparison := h4 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U
  have hContextWeightsAdmissible := U.stage_profiles_admissible p hp
  have hAuxiliaryWitnessSpec : (U.ctx p hp).iA = iA := U.context_anchor_indices_eq p hp
  have hSourceStepWindowData := h3 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.one_le_digit_depth
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hGridSpacingBound : Real.exp (g.K * g.η) ≤ sc.T := hyp.scale_capacity_bound.1.2.2.1
  have hf := ResidueDegreeFacts.one_le_residue_degree p
  have hPrimeCastPos : (0 : ℝ) < liftedRationalPrime p := by exact_mod_cast p.1.P.2.pos
  have hQHeightPos : (1 : ℝ) ≤ inverseFrobeniusExponent p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : IsLocallyUniform (fun o γ => U.lv.extendedSamples γ o) := (Shukta.DigitFiltrations.FiniteDigitModels.uniform_product_marginals_indep U.lv.extended_samples_uniform_with_side).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have hStageModulusAdmissible : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).IsStrongFrobeniusModulus (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [slotIndex_eq_inr_of_ne_zero _ hk]
    exact h1 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp α _
  have hGridLevelLeBetaTSq : ∀ i, i ≤ g.K → scaledGridLevel g i ≤ g.β * sc.T ^ 2 := fun i hi =>
    (gridLevel_mono g hi).trans (mul_le_mul_of_nonneg_left (hGridSpacingBound.trans (by nlinarith)) g.base_scale_pos.le)
  have hSixteenQuotientLe : ∀ α : κ, (16 : ℝ) ≤ liftedRationalPrime p := by
    intro α
    have h := (hyp.natPrimeFactorSet p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((tileEnd α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.log_step_pos.le)
    linarith
  let F : (κ → FrobeniusStageIndex κ Ps sc.n) → ℝ := fun pos =>
    conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples))
      (w.reduceFiltration p ((U.ctx p hp).U.projectiveFamilyBoxSum (fun α => frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).projective_family_moduli_of_admissible fun α => hContextWeightsAdmissible.2 (pos α)) fun α => U.lv.extendedSamples (pos α)))
  have hUniformWitnessBound : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => frobeniusStageIndex ⟨p, hp⟩ j α) ≤
        F (fun α => frobeniusStageIndex ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply le_add_card_mul_of_update_step
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := slotIndex_ne (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩ hj0 j.lt_succ_self (by omega) α₀ α₀
    have hinj : Function.Injective (fun α => if α ∈ M then frobeniusStageIndex ⟨p, hp⟩ (j + 1) α
        else (frobeniusStageIndex ⟨p, hp⟩ j α : FrobeniusStageIndex κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact slotIndex_eq_right _ h
    have hy : (frobeniusStageIndex ⟨p, hp⟩ (j + 1) α₀ : FrobeniusStageIndex κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        frobeniusStageIndex ⟨p, hp⟩ (j + 1) α else (frobeniusStageIndex ⟨p, hp⟩ j α : FrobeniusStageIndex κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact slotIndex_eq_right _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hTotalPositive : ∀ α, (U.ctx p hp).IsStrongFrobeniusModulus (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        frobeniusStageIndex ⟨p, hp⟩ (j + 1) α else (frobeniusStageIndex ⟨p, hp⟩ j α : FrobeniusStageIndex κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact hStageModulusAdmissible (j + 1) (by omega) (by omega) α
      · exact hStageModulusAdmissible j hj0 (by omega) α
    have hΓ : (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have hBinaryProfileBounds : ∀ m μ, (residueWindowProfile (extendScaleGrid g sc.T) ((U.ctx p hp).iA α₀) (inverseFrobeniusExponent p) m μ : ℝ) ≠ 0 →
        scaledGridLevel g (iA α₀ + 1) ≤ μ ∧ μ ≤ scaledGridLevel g (iA α₀) * inverseFrobeniusExponent p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (residue_window_profile_bounds (extendScaleGrid g sc.T) ((U.ctx p hp).iA α₀) hQHeightPos).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [hAuxiliaryWitnessSpec] at hP
      exact ⟨hP.1.le, hP.2⟩
    have hPositiveMultiplicity : 0 ≤ scaledGridLevel g (iA α₀) := le_trans g.base_scale_pos.le (beta_le_scaled_grid_level g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (by omega) cF hcF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ (U.ctx p hp)
        (FrobeniusStageIndex κ Ps sc.n) (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) _ U.lv.Λ U.lv.extendedSamples
        (frobeniusStageIndex ⟨p, hp⟩ sc.n α₀) (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 1) α₀) (scaledGridLevel g (iA α₀)) (scaledGridLevel g (tileEnd α₀)) _ α₀ _ _
        ⟨le_rfl, hContextWeightsAdmissible, hGeodesicComparison.1, hunif, hGeodesicComparison.2,
        hxy, hσ, (beta_le_scaled_grid_level g _), (gridLevel_mono g (hyp.tiles α₀).1),
        (hGridLevelLeBetaTSq _ (hyp.tiles α₀).2),
        (hStageModulusAdmissible _ hj0 (by omega) α₀), (hStageModulusAdmissible _ (by omega) (by omega) α₀), hΓ,
        hinj, hTotalPositive, (by simp [hα₀]), hy, hBinaryProfileBounds⟩ (.inl ⟨(hSourceStepWindowData α₀).2.1,
        (gridLevel_mono g (Nat.le_succ _)),
        (by
          have := pow_pred_mul_exp_le_half g.β g.η (iA α₀) (tileEnd α₀) (liftedRationalPrime p) (liftedResidueDegree p) g.base_scale_pos hf hPrimeCastPos
            ((hyp.natPrimeFactorSet p hp).2.2.2 α₀)
          unfold scaledGridLevel inverseFrobeniusExponent
          exact this),
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))⟩)
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (hSourceStepWindowData α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have hPolynomialLower : 4 ≤ liftedRationalPrime p := by
        have := hSixteenQuotientLe α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ liftedRationalPrime p)
      have hNotLtLowerIdx := shear_split_grid_level_bounds g (iA α₀) (liftedRationalPrime p) hPolynomialLower
      have := hA c₂ (by omega) cF hcF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ (U.ctx p hp)
        (FrobeniusStageIndex κ Ps sc.n) (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) _ U.lv.Λ U.lv.extendedSamples
        (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 1 + r) α₀) (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (scaledGridLevel g (shearSplitIndex g (iA α₀) (liftedRationalPrime p))) (scaledGridLevel g (iA α₀)) _ α₀ _ _
        ⟨le_rfl, hContextWeightsAdmissible, hGeodesicComparison.1, hunif, hGeodesicComparison.2,
        hxy, hσ, (beta_le_scaled_grid_level g _), (gridLevel_mono g (Nat.sub_le _ _)),
        (hGridLevelLeBetaTSq _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2)),
        (hStageModulusAdmissible _ hj0 (by omega) α₀), (hStageModulusAdmissible _ (by omega) (by omega) α₀), hΓ,
        hinj, hTotalPositive, (by simp [hα₀]), hy, hBinaryProfileBounds⟩ (.inr ⟨hO,
        (le_of_eq (exp_neg_eta_mul_gridLevel_succ g (iA α₀)).symm),
        (mul_le_of_le_one_right (mul_nonneg hPositiveMultiplicity (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.log_step_pos, (extendScaleGrid g sc.T).log_step_pos]))),
        (by
          have := pow_pred_mul_le_half (scaledGridLevel g (iA α₀)) (scaledGridLevel g (shearSplitIndex g (iA α₀) (liftedRationalPrime p))) (liftedRationalPrime p) (liftedResidueDegree p)
            hPositiveMultiplicity hf hPrimeCastPos hNotLtLowerIdx.1
          unfold inverseFrobeniusExponent
          rw [mul_comm (scaledGridLevel g (iA α₀))]
          exact this)⟩)
      rw [hε] at this
      exact this
  have hch := le_add_nat_mul_of_succ_step (fun j => F (fun α => frobeniusStageIndex ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ hUniformWitnessBound
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

namespace CoordinatePatching

theorem evaluation_eq_of_moduli_eq_heq {w : ShuktaAnalyticData L} {projectiveScale : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {componentProfiles : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.ApproximateProjectivePairFamily projectiveScale σ κ componentProfiles β c) {N₁ N₂ : κ → ℕ} (h₁ : U.IsNonnegSquareIntegrable N₁)
    (h₂ : U.IsNonnegSquareIntegrable N₂) {X₁ : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N₁ α)} {X₂ : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.projectiveFamilyBoxSum N₁ h₁ X₁ = U.projectiveFamilyBoxSum N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem lift_cast_modular_sample (w : ShuktaAnalyticData L) {n n' : ℕ} (e : n = n') {A : DigitSampleSpace → modularBasisCoordinates w.D n}
    {B : DigitSampleSpace → modularBasisCoordinates w.D n'} (h : HEq A B) : w.liftBasisVariable 1 A = w.liftBasisVariable 1 B := by
  subst e
  cases h
  rfl

theorem mixed_sample_heq_of_mem (w : ShuktaAnalyticData L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (patchModularSamples w S Y Y' α) (Y' α) := by
  unfold patchModularSamples
  split
  · exact cast_heq _ _
  · contradiction

theorem mixed_sample_heq_of_not_mem (w : ShuktaAnalyticData L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (patchModularSamples w S Y Y' α) (Y α) := by
  unfold patchModularSamples
  split
  · contradiction
  · exact cast_heq _ _

/-- Bounds the distance between reduced evaluations by accumulating the errors from individual modular coordinate replacements. -/
theorem dist_reductions_le_of_mixed_shifts (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.IsFrobeniusModulus (N α)) (hN' : ∀ α, K.IsFrobeniusModulus (N' α))
      (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N' α)) (extraModulus : κ → ℕ) [∀ α, NeZero (extraModulus α)]
      (Z : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (extraModulus α)), (∀ α, K.IsFrobeniusModulus (extraModulus α)) → (∀ α, extraModulus α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → IsLocallyUniform (fun o => ((fun α => patchModularSamples w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, IsLocallyUniform (fun o α => patchModularSamples w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, uniformEventProb (fun o => w.liftBasisVariable 1 (Y' α) o ≠ w.liftBasisVariable 1 (Y α) o + m * w.liftBasisVariable 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N' (K.projective_family_moduli_of_admissible hN') Y')) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N (K.projective_family_moduli_of_admissible hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := dist_reduced_frame_le_of_residue_zero hH
  refine ⟨c₂, fun c hc cF w sc g comparisonBase σ p κ _ _ K N N' _ _ hN hN' Y Y' extraModulus _ Z hSlopeDivisionFormula hAuxModulusMulGammaLeTwice hSecondDigitUniform hUniformFrame m hm hLogHouseLeScaleSq hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.IsFrobeniusModulus (patchModuli S N N' α) := fun S α => by
    unfold patchModuli
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (patchModuli S N N') (K.projective_family_moduli_of_admissible (hS S)) (patchModularSamples w S Y Y')))
        (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N (K.projective_family_moduli_of_admissible hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [evaluation_eq_of_moduli_eq_heq K.U (K.projective_family_moduli_of_admissible (hS ∅)) (K.projective_family_moduli_of_admissible hN)
        (funext fun α => by simp [patchModuli])
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact mixed_sample_heq_of_not_mem w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have hPrimaryStepRepresentation := hc₂ c hc cF w sc g comparisonBase σ p κ K a (patchModuli S N N') (patchModuli (insert a S) N N')
        (K.projective_family_moduli_of_admissible (hS S)) (K.projective_family_moduli_of_admissible (hS _)) (hS S) (hS _)
        (fun α hα => by simp [patchModuli, hα]) (patchModularSamples w S Y Y') (patchModularSamples w (insert a S) Y Y')
        (fun α hα => by
          by_cases hAlphaMemS : α ∈ S
          · exact (mixed_sample_heq_of_mem w Y Y' (Finset.mem_insert_of_mem hAlphaMemS)).trans
              (mixed_sample_heq_of_mem w Y Y' hAlphaMemS).symm
          · exact (mixed_sample_heq_of_not_mem w Y Y' (by simp [hα, hAlphaMemS])).trans
              (mixed_sample_heq_of_not_mem w Y Y' hAlphaMemS).symm)
        (extraModulus a) (Z a) (hSlopeDivisionFormula a) (by simpa [patchModuli, ha] using hAuxModulusMulGammaLeTwice a) (hSecondDigitUniform S a ha) (hUniformFrame _) m hm hLogHouseLeScaleSq
        (by
          rw [lift_cast_modular_sample w (by simp [patchModuli]) (mixed_sample_heq_of_mem w Y Y' (Finset.mem_insert_self a S)),
            lift_cast_modular_sample w (by simp [patchModuli, ha]) (mixed_sample_heq_of_not_mem w Y Y' ha)]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (patchModuli S N N') (K.projective_family_moduli_of_admissible (hS S))
              (patchModularSamples w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add hPrimaryStepRepresentation ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [evaluation_eq_of_moduli_eq_heq K.U (K.projective_family_moduli_of_admissible (hS _)) (K.projective_family_moduli_of_admissible hN')
    (funext fun α => by simp [patchModuli])
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact mixed_sample_heq_of_mem w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end CoordinatePatching

theorem terminal_stage_part_eq_zero (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError),
    ∀ X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun o γ => X γ o) →
    ∀ (pos rankProfile : κ → ν), Function.Injective pos → Function.Injective rankProfile → (∀ α β, pos α ≠ rankProfile β) →
      (∀ α, Λ.part (rankProfile α) = 0) →
    ∀ s : ℕ, liftedRationalPrime p ∣ s → (∀ α, s ∣ coordinateModuli (pos α) ∧ s ∣ coordinateModuli (rankProfile α)) →
    ∀ (hpos : ∀ α, K.IsFrobeniusModulus (coordinateModuli (pos α))) (hft : ∀ α, K.IsFrobeniusModulus (coordinateModuli (rankProfile α))),
      (∀ α, K.IsFrobeniusModulus (coordinateModuli (pos α) / s)) → (∀ α, ((coordinateModuli (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * coordinateModuli (rankProfile α)) →
      (∀ α, (coordinateModuli (rankProfile α) : ℝ) * K.Γ ≤ coordinateModuli (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsLocallyUniform (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) fun α => X (rankProfile α))) ≤
        conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) fun α => X (pos α)))
                 (w.reduceFiltration p (Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * radialNorm (w.reduceFiltration p (Λ.toRealCoordinates X)) := by
  obtain ⟨c₂, hc₂⟩ := CoordinatePatching.dist_reductions_le_of_mixed_shifts hH
  refine ⟨c₂, ?_⟩
  intro c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X hX pos rankProfile hSourcePositionsInjective hTargetPositionsInjective hdisj hVanishing s hPs
    hs hpos hft hIterationScaleProductBound hQuotientGapReal hTargetMulGammaLeSource ω _ W hInputSideIndep hShiftDivisorDvdOmega
  haveI : ∀ α, NeZero (coordinateModuli (pos α) / s) := fun α => ⟨(hIterationScaleProductBound α).1⟩
  obtain ⟨X₀, Z, hUniformInputExists, hMixedUniformWithNextQuotient, hSpliceConfigEq, hpr⟩ := CoordinatePatching.exists_uniform_shift_coupling w coordinateModuli X pos rankProfile hSourcePositionsInjective hTargetPositionsInjective hdisj s hs ω W hInputSideIndep hShiftDivisorDvdOmega
  have hconj : conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) fun α => X (rankProfile α))) =
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) X₀)) := by
    classical
    have hEachCoordinateUniform : ∀ γ, IsLocallyUniform (X γ) := (locally_uniform_pi_iff.1 hX).1
    let S := {γ : ν // γ ∉ Set.range rankProfile}
    let f : (∀ γ, modularBasisCoordinates w.D (coordinateModuli γ)) → (∀ γ : S, modularBasisCoordinates w.D (coordinateModuli γ.1)) × (∀ α, modularBasisCoordinates w.D (coordinateModuli (rankProfile α))) :=
      fun x => (fun γ => x γ.1, fun α => x (rankProfile α))
    have hcast : ∀ (b : ∀ α, modularBasisCoordinates w.D (coordinateModuli (rankProfile α))) (α α' : κ) (e : rankProfile α' = rankProfile α),
        cast (congrArg (fun γ => modularBasisCoordinates w.D (coordinateModuli γ)) e) (b α') = b α := by
      intro b α α' e
      obtain rfl := hTargetPositionsInjective e
      rfl
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        funext γ
        by_cases h : γ ∈ Set.range rankProfile
        · obtain ⟨α, rfl⟩ := h
          exact congrFun (congrArg Prod.snd hxy) α
        · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
      · rintro ⟨a', b⟩
        refine ⟨fun γ => if h : γ ∈ Set.range rankProfile then
            cast (congrArg (fun γ => modularBasisCoordinates w.D (coordinateModuli γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
        refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
        · simp only [f, dif_neg γ.2]
          rfl
        · have h : rankProfile α ∈ Set.range rankProfile := ⟨α, rfl⟩
          simp only [f, dif_pos h]
          exact hcast b α _ h.choose_spec
    let hEquivariantPointFormula := Equiv.ofBijective f hf
    have hAB : IsLocallyUniform (commonRefinement (fun o (γ : S) => X γ.1 o) (fun o α => X (rankProfile α) o)) :=
      DigitProbabilityLemmas.locally_uniform_comp_equiv hX hEquivariantPointFormula
    let e2 := (hEquivariantPointFormula.prodCongr (Equiv.refl (∀ α, modularBasisCoordinates w.D (coordinateModuli (rankProfile α))))).trans
      ((Equiv.prodAssoc _ _ _).trans
        (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
    have hComplementFreshSelectedUniform : IsLocallyUniform (commonRefinement (commonRefinement (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (rankProfile α) o)) :=
      DigitProbabilityLemmas.locally_uniform_comp_equiv hUniformInputExists e2
    obtain ⟨k, hCountScaleRelation, hExponentLeCap⟩ := IsLocallyUniform.exists_rename_pair_of_same_law hAB (IsLocallyUniform.joint_uniform_fst hComplementFreshSelectedUniform)
    have hoff : ∀ γ, γ ∉ Set.range rankProfile → renameDigits k (X γ) = X γ := fun γ h =>
      funext fun o => congrFun (congrFun hCountScaleRelation o) ⟨γ, h⟩
    have hActionSendsSelectedToFresh : ∀ α, renameDigits k (X (rankProfile α)) = X₀ α := fun α => funext fun o => congrFun (congrFun hExponentLeCap o) α
    have hPointwiseRewrite : k • Λ.toRealCoordinates X = Λ.toRealCoordinates X := by
      rw [ShearEquivariance.smul_weight_realization_eq Λ X (fun γ => renameDigits k (X γ)) hEachCoordinateUniform k (fun γ => rfl)]
      unfold ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates
      congr 1
      funext γ
      by_cases h : γ ∈ Set.range rankProfile
      · obtain ⟨α, rfl⟩ := h
        simp [hVanishing α]
      · exact congrArg (Λ.part γ) (hoff γ h)
    have hActionOnSelectedEvaluation : k • K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) (fun α => X (rankProfile α)) =
        K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) X₀ := by
      unfold ShuktaAnalyticData.ApproximateProjectivePairFamily.projectiveFamilyBoxSum
      rw [smul_finset_box_fold]
      congr 1
      funext α
      rw [(K.U.projectivePairAtModulus α _ _ _).eqv k _ (hEachCoordinateUniform (rankProfile α)), hActionSendsSelectedToFresh α]
    have hReductionComparison : ∀ y : w.W.M.F, w.reduceFiltration p (k • y) = k • w.reduceFiltration p y := fun y => NumberFieldLocalShuktaData.reduceFiltration_dist_eq _ _ k y
    rw [← pairing_smul_eq k (w.reduceFiltration p (Λ.toRealCoordinates X)), ← hReductionComparison, ← hReductionComparison, hPointwiseRewrite, hActionOnSelectedEvaluation]
  have hshift := CoordinatePatching.pairing_shift_eq_pairing_sub_shift K Λ X pos hSourcePositionsInjective hpos ω W hInputSideIndep
  have hQuotientGapNat : ∀ α, coordinateModuli (pos α) / s * K.Γ ≤ 2 * coordinateModuli (rankProfile α) := fun α => by exact_mod_cast hQuotientGapReal α
  have hT : sc.T = comparisonBase ^ 30 := K.T_eq
  have hComparisonBaseGeHundred : (100 : ℝ) ≤ comparisonBase := K.outer_scale_ge_hundred
  have hInvBetaLeTolerance : g.β⁻¹ ≤ sc.τ := K.scale_capacity_bound.1.1.2
  have hScalePowLeBeta : sc.T ^ c ≤ g.β := K.scale_capacity_bound.1.2.2.2.1
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have hOneLeScale : (1 : ℝ) ≤ g.β := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hP2 : 2 ≤ liftedRationalPrime p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ comparisonBase := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (liftedRationalPrime p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.prime_pow_basis_card_le_scale]
  have hΓ : (g.β * comparisonBase) ^ 3 ≤ (K.Γ : ℝ) := K.cube_scale_le_rounding_parameter
  have hτ : ∀ α, Fintype.card w.D * (coordinateModuli (rankProfile α) : ℝ) / coordinateModuli (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < coordinateModuli (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hTargetModulusNonneg : (0 : ℝ) ≤ coordinateModuli (rankProfile α) := by positivity
    rw [div_le_iff₀ hq]
    have hBetaMulScaleGeOne : g.β * comparisonBase ≥ 100 := by nlinarith
    have hPositiveScaleFactor : (g.β * comparisonBase) ^ 3 ≥ 4 * g.β * comparisonBase := by
      have : (g.β * comparisonBase) ^ 3 = (g.β * comparisonBase) * (g.β * comparisonBase) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < comparisonBase)]
    have hτ' : 4 * comparisonBase ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * comparisonBase) = 4 * comparisonBase := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * comparisonBase) ≤ sc.τ * K.Γ :=
        mul_le_mul hInvBetaLeTolerance (hPositiveScaleFactor.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have hNormOrOrbitWitness := hTargetMulGammaLeSource α
    have hWeightNonneg : 0 ≤ sc.τ := le_trans (by positivity) hInvBetaLeTolerance
    nlinarith [mul_le_mul_of_nonneg_left hNormOrOrbitWitness hWeightNonneg, mul_le_mul_of_nonneg_right hd hTargetModulusNonneg]
  have hchain : dist (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) (CoordinatePatching.subtractAuxiliarySample w X pos W)))
      (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc cF w sc g comparisonBase σ p κ K (fun α => coordinateModuli (rankProfile α)) (fun α => coordinateModuli (pos α)) hft hpos X₀
        (CoordinatePatching.subtractAuxiliarySample w X pos W) (fun α => coordinateModuli (pos α) / s) Z hIterationScaleProductBound hQuotientGapNat hMixedUniformWithNextQuotient hSpliceConfigEq 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc cF w sc g comparisonBase σ p κ K (fun α => coordinateModuli (rankProfile α)) (fun α => coordinateModuli (pos α)) hft hpos X₀
        (CoordinatePatching.subtractAuxiliarySample w X pos W) (fun α => coordinateModuli (pos α) / s) Z hIterationScaleProductBound hQuotientGapNat hMixedUniformWithNextQuotient hSpliceConfigEq (s : 𝓞 L) ?_ ?_ fun α => (hpr α).trans (hτ α)
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (primeFieldAlgClosure p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ coordinateModuli (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have hLowerEndpoint : (1 : ℝ) ≤ coordinateModuli (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have hDerivedBoundOrVanishing : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.binaryFormBasisPolynomial 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have hLogModulusLeTime : Real.log (coordinateModuli (pos α₁)) ≤ comparisonBase := by
          have h0 : 0 ≤ Real.log (coordinateModuli (pos α₁)) := Real.log_nonneg hLowerEndpoint
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * coordinateModuli (pos α₁) := by
          have : (s : ℝ) ≤ coordinateModuli (pos α₁) := by exact_mod_cast hsq
          linarith
        have hAuxTermNonneg : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * coordinateModuli (pos α₁)) :=
              Real.log_le_log hAuxTermNonneg hle
          _ = Real.log 2 + Real.log (coordinateModuli (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + comparisonBase := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              rw [hT, ← pow_mul]
              nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ comparisonBase) (by norm_num : 2 ≤ 30 * 2)]
  rw [hconj, hshift, cone_pairing_comm _ (w.reduceFiltration p (Λ.toRealCoordinates X))]
  have hab := abs_pairing_sub_le_norm_mul_dist (w.reduceFiltration p (Λ.toRealCoordinates X)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) X₀))
    (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) (CoordinatePatching.subtractAuxiliarySample w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ radialNorm (w.reduceFiltration p (Λ.toRealCoordinates X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

/-- Restricting a uniform dependent family along an injection preserves uniformity. -/
theorem uniform_reindex_dependent_of_injective {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {fixedEntryIndex : ∀ γ, DigitSampleSpace → C γ} (h : IsLocallyUniform fun o γ => fixedEntryIndex γ o) {f : κ → ι} (hf : Function.Injective f) :
    IsLocallyUniform fun o α => fixedEntryIndex (f α) o := by
  classical
  have h₀ := DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := DigitProbabilityLemmas.locally_uniform_fst_of_pair h₀
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)


theorem LevelCardinalityBounds.card_mul_inv_T_pow_five_le (sc : DigitApproximationScales) {T₂ N E : ℝ} {k : ℕ} (h2 : T₂ = sc.T ^ 30) (hk : (k : ℝ) ≤ sc.T)
    (hE : E = (sc.n + 1) * k * (sc.T ^ 30)⁻¹ + 2 * k * (4 * T₂ ^ (-9 : ℤ)) * N) (hScalarNeZero : 0 ≤ N) (hN2 : N ^ 2 ≤ sc.T ^ 6) :
    sc.T * √(2 * E + T₂ ^ (-10 : ℤ)) + T₂ ^ (-10 : ℤ) + k * T₂ ^ (-4 : ℤ) ≤ sc.T ^ (-10 : ℤ) := by
  subst hE h2
  set T := sc.T with hTransportTermDef
  have hHundredLeTime : (100 : ℝ) ≤ T := sc.hundred_le_scale
  have hTargetNonzero : 0 < T := by linarith
  have hIndexPos : (0 : ℝ) ≤ k := by positivity
  have hn : (sc.n : ℝ) ≤ T := sc.cast_levels_le_scaleT
  have hCardNatPos : (0 : ℝ) ≤ sc.n := by positivity
  have hN : N ≤ T ^ 3 := by nlinarith [pow_nonneg hTargetNonzero.le 3]
  set a : ℝ := T⁻¹ with hDecayRateDef
  have ha0 : 0 < a := inv_pos.mpr hTargetNonzero
  have hAuxiliaryGrowthCondition : T * a = 1 := mul_inv_cancel₀ hTargetNonzero.ne'
  have hFirstConstraint : a ≤ 1 / 100 := by
    rw [hDecayRateDef, one_div]; exact inv_anti₀ (by norm_num) hHundredLeTime
  have hInverseBaseLeOne : a ≤ 1 := by linarith
  have hz : ∀ m : ℕ, (T ^ 30) ^ (-(m : ℤ)) = a ^ (30 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, ← pow_mul, hDecayRateDef, inv_pow]
  have hProductExpansion : (T ^ 30) ^ (-9 : ℤ) = a ^ 270 := hz 9
  have hCoordinateIdentity : (T ^ 30) ^ (-10 : ℤ) = a ^ 300 := hz 10
  have hSecondDerivedBound : (T ^ 30) ^ (-4 : ℤ) = a ^ 120 := hz 4
  have hScalePowerRewrite : (T ^ 30)⁻¹ = a ^ 30 := by rw [hDecayRateDef, inv_pow]
  have hStepGadgetOrPowEq : T ^ (-10 : ℤ) = a ^ 10 := by
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, hDecayRateDef, inv_pow]
  rw [hProductExpansion, hCoordinateIdentity, hSecondDerivedBound, hScalePowerRewrite, hStepGadgetOrPowEq]
  have hle : ∀ i j : ℕ, i ≤ j → a ^ j ≤ a ^ i := fun i j hij => pow_le_pow_of_le_one ha0.le hInverseBaseLeOne hij
  have h1 : ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ 2 * a ^ 28 := by
    calc ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ (2 * T) * T * a ^ 30 := by
          gcongr
          linarith
      _ = 2 * (T * a) ^ 2 * a ^ 28 := by ring
      _ = 2 * a ^ 28 := by rw [hAuxiliaryGrowthCondition]; ring
  have h2 : 2 * k * (4 * a ^ 270) * N ≤ a ^ 28 := by
    calc 2 * k * (4 * a ^ 270) * N ≤ 2 * T * (4 * a ^ 270) * T ^ 3 := by gcongr
      _ = 8 * (T * a) ^ 4 * (a ^ 28 * a ^ 238) := by ring
      _ ≤ 8 * 1 * (a ^ 28 * a ^ 1) := by
          rw [hAuxiliaryGrowthCondition, one_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle 1 238 (by norm_num)) (by positivity))
            (by norm_num)
      _ ≤ a ^ 28 := by
          have : 0 ≤ a ^ 28 := by positivity
          rw [pow_one]; nlinarith
  have h3 : a ^ 300 ≤ a ^ 28 := hle 28 300 (by norm_num)
  have hA : 2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300 ≤ (3 * a ^ 14) ^ 2 := by
    have : (3 * a ^ 14) ^ 2 = 9 * a ^ 28 := by ring
    have : 0 ≤ a ^ 28 := by positivity
    nlinarith
  have hS : √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 14 :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hTS : T * √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 13 := by
    calc _ ≤ T * (3 * a ^ 14) := by gcongr
      _ = 3 * (T * a) * a ^ 13 := by ring
      _ = 3 * a ^ 13 := by rw [hAuxiliaryGrowthCondition]; ring
  have h4 : a ^ 300 ≤ a ^ 13 := hle 13 300 (by norm_num)
  have h5 : k * a ^ 120 ≤ a ^ 13 := by
    calc k * a ^ 120 ≤ T * a ^ 120 := by gcongr
      _ = (T * a) * a ^ 119 := by ring
      _ = a ^ 119 := by rw [hAuxiliaryGrowthCondition]; ring
      _ ≤ a ^ 13 := hle 13 119 (by norm_num)
  have hTerminalRelation : 5 * a ^ 13 ≤ a ^ 10 := by
    have e : a ^ 13 = a ^ 10 * a ^ 3 := by ring
    have : a ^ 3 ≤ a ^ 1 := hle 1 3 (by norm_num)
    have : 0 ≤ a ^ 10 := by positivity
    rw [e, pow_one] at *
    nlinarith
  linarith

theorem LevelWeightEstimates.defect_le_of_distance_drop (sc : DigitApproximationScales) {β m C N : ℝ} (hβ : sc.T ^ 10 ≤ β) (hm : m ≤ β * sc.T) (hC : C ≤ N) (h0 : 0 ≤ N) (h2 : N ^ 2 ≤ sc.T ^ 6) :
    m * sc.T ^ (-10 : ℤ) + 2 * C ≤ β / (4 * sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_scale
  have hT0 : (0 : ℝ) ≤ sc.T := by linarith
  have h3 : N ≤ sc.T ^ 3 := by nlinarith [pow_nonneg hT0 3]
  have h4 : 16 * sc.T ^ 4 ≤ sc.T ^ 10 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 6, pow_nonneg hT0 4]
  have h8 : 8 * sc.T ^ 2 ≤ sc.T ^ 10 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 8, pow_nonneg hT0 2]
  have hA : m * sc.T ^ (-10 : ℤ) ≤ β / (8 * sc.T) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 8 * sc.T), mul_le_mul_of_nonneg_left h8 (le_trans (by positivity) hβ)]
  have hB : 2 * C ≤ β / (8 * sc.T) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hC.trans h3) hT0]
  have : β / (8 * sc.T) + β / (8 * sc.T) = β / (4 * sc.T) := by field_simp; ring
  linarith

open Classical in
/-- Establishes the main prime-fiber upper bound for a non-identity Galois automorphism σ ≠ 1. -/
theorem prime_fiber_nonid_main_bound (hH : HasStepDigitPatternLifts L) : ∃ localPairingThreshold : ℕ, 10 ≤ localPairingThreshold ∧ ∀ c₂ : ℕ, localPairingThreshold ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
      σ ≠ 1 →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero; ∀ p (hp : p ∈ Ps),
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
          ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α => U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := inner_prod_mid_le_last_add hH
  obtain ⟨a₂, h₂⟩ := terminal_stage_part_eq_zero hH
  obtain ⟨a₃, ha₃, h₃⟩ := exists_tensor_power_slice_ge hH
  obtain ⟨a₄, h₄⟩ := sum_profile_mass_le_residue_splice hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have hAuxiliaryNumericBound : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := exists_tower_endpoint_modulus_bounds (L := L) c₂ cF
  obtain ⟨b₃, hPrimeComparisonForLargeC⟩ := exists_tower_aux_modulus_small (L := L) c₂ cF hAuxiliaryNumericBound
  obtain ⟨b₄, hLevelComparisonForLargeC⟩ := exists_tower_card_le_scale_pow_four (L := L) c₂ cF hAuxiliaryNumericBound
  obtain ⟨levelNormThreshold, hLevelNormForLargeC⟩ := exists_tower_norm_preservation_threshold (L := L) c₂ cF hAuxiliaryNumericBound
  obtain ⟨b₆, hPrimeSlotBoundForLargeC⟩ := exists_admissible_tower_stage_moduli (L := L) c₂ cF
  refine ⟨b₁ + b₂ + b₃ + b₄ + levelNormThreshold + b₆ + 10, ?_⟩
  intro c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.stageModulusNeZero
  have hn : 1 ≤ sc.n := sc.one_le_digit_depth
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → FrobeniusStageIndex κ Ps sc.n := fun α => frobeniusStageIndex P sc.n α with hpos
  set rankProfile : κ → FrobeniusStageIndex κ Ps sc.n := fun α => frobeniusStageIndex P (2 * sc.n + 1) α with hft
  have hMiddleSlotsInjective : Function.Injective pos := fun _ _ => slotIndex_eq_right P
  have hLastSlotsInjective : Function.Injective rankProfile := fun _ _ => slotIndex_eq_right P
  have hdisj : ∀ a b, pos a ≠ rankProfile b := slotIndex_ne P (by omega) (by omega) le_rfl
  have hStepEstimate : ∀ a, U.lv.Λ.part (rankProfile a) = 0 := fun a => by
    rw [show rankProfile a = _ from slotIndex_two_mul_add_one P a]
    exact U.lv.terminal_stage_part_eq_zero P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp a
  have hHundredLeTime : (100 : ℝ) ≤ sc.T := K.outer_scale_ge_hundred
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
  have hScalePowLeBeta : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.scale_capacity_bound.1.2.2.2.1
  have hStrictNondegeneracy : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < frobeniusRoundingThreshold g sc.T := by
    unfold frobeniusRoundingThreshold
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ liftedRationalPrime p := (p.1.P).2.two_le
  have hPrimePowerDivisibilityBounds := ceiling_prime_power_bounds hP2 hx
  have hRoundingPowerNonzero : 0 < ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) := by
    have : (0 : ℝ) < ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) := by linarith [hPrimePowerDivisibilityBounds.1]
    exact_mod_cast this
  set s₀ := roundingBlockSize (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n with hs₀
  set ω := successorBlockModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n with hω
  have hPs : liftedRationalPrime p ∣ s₀ := by
    simp only [hs₀, roundingBlockSize]
    exact dvd_pow hPrimePowerDivisibilityBounds.2.2 (by omega)
  have hShiftDivisorDvdOmega : s₀ ∣ ω := by
    simp only [hs₀, hω, successorBlockModulus]
    exact dvd_mul_right _ _
  have hPartnerWeightNonneg : ω ≠ 0 := by
    simp only [hω, successorBlockModulus, roundingBlockSize]
    positivity
  haveI : NeZero ω := ⟨hPartnerWeightNonneg⟩
  have hInputFallbackIndep : IsLocallyUniform (fun o γ => U.lv.extendedSamples γ o) := DigitProbabilityLemmas.locally_uniform_fst_of_pair U.lv.extended_samples_uniform_with_side
  obtain ⟨E, hE, hI⟩ := Shukta.DigitFiltrations.exists_uniform_indep_of_local (κ → modularBasisCoordinates w.D ω) hInputFallbackIndep.1
  obtain ⟨W, hW⟩ : ∃ W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω, IsLocallyUniform (fun o => ((fun γ => U.lv.extendedSamples γ o), (fun α => W α o))) :=
    ⟨fun α o => E o α, locally_uniform_pair_iff.2 ⟨hInputFallbackIndep, hE, hI.symm⟩⟩
  have hGeodesicComparison := hLevelComparisonForLargeC c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U
  have hnr := hLevelNormForLargeC c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U
  have hMiddleSlotModuliValid : ∀ α, K.IsFrobeniusModulus (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have hLastSlotModuliValid : ∀ α, K.IsFrobeniusModulus (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (rankProfile α)) := fun α => (hF α).2.2.2.2.2.1
  have hStageModulusAdmissible : ∀ α, K.IsStrongFrobeniusModulus (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    rw [show pos α = _ from slotIndex_eq_inr_of_ne_zero P (by omega) α]
    exact hPrimeSlotBoundForLargeC c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (hPrimeComparisonForLargeC c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ K (FrobeniusStageIndex κ Ps sc.n)
    (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ U.lv.extendedSamples hInputFallbackIndep pos rankProfile hMiddleSlotsInjective hLastSlotsInjective hdisj hStepEstimate s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    hMiddleSlotModuliValid hLastSlotModuliValid (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW hShiftDivisorDvdOmega
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set primeWeightCap : ℝ≥0 := Finset.univ.sup s' with hMaxWeightEqSup
  set t : κ → ℝ≥0 := fun α => s' α / primeWeightCap with ht'
  have hle : ∀ α, s' α ≤ primeWeightCap := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = primeWeightCap • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : primeWeightCap = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have hMaxWeightLeScaledBeta : (primeWeightCap : ℝ) ≤ g.β * sc.T :=
    (NNReal.coe_le_coe.mpr (Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2)).trans_eq (Real.coe_toNNReal _ (by positivity))
  set u := w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α => frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (pos α)) (K.projective_family_moduli_of_admissible hMiddleSlotModuliValid)
    fun α => U.lv.extendedSamples (pos α)) with hu
  set hOppositeFlagPair : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * radialNorm (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)) with hDistinguishedFiltrationZero
  have hChainErrorNonneg : 0 ≤ hOppositeFlagPair := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have hArithmeticRewrite : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ radialNorm (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)) := dist_nonneg
    positivity
  have hchain : conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)) u ≤
      conePairing u (w.reduceFiltration p (U.lv.Λ.toRealCoordinates (shiftSelectedModularSamples w U.lv.extendedSamples pos W))) + hOppositeFlagPair := by
    have := e1; have := e2; simp only [hDistinguishedFiltrationZero]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (logTotalValuation 1 (residueWindowProfile (extendScaleGrid g sc.T) (K.iA α) (inverseFrobeniusExponent p)) -
    U.sc₂.T ^ (-4 : ℤ)) with hPlacedPairingLowerBound
  have hMiddleSlotsUniform : IsLocallyUniform (fun o α => U.lv.extendedSamples (pos α) o) := uniform_reindex_dependent_of_injective (fixedEntryIndex := fun γ => U.lv.extendedSamples γ) hInputFallbackIndep hMiddleSlotsInjective
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ K
    (fun α => frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (pos α)) (K.projective_family_moduli_of_admissible hMiddleSlotModuliValid) hStageModulusAdmissible
    (fun α => U.lv.extendedSamples (pos α)) hMiddleSlotsUniform t ht
  have hFirstDerivedBound := h₃ c₂ (by omega) cF hcF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ K (FrobeniusStageIndex κ Ps sc.n)
    (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.stage_profiles_admissible p hp)
    hGeodesicComparison U.lv.extendedSamples hInputFallbackIndep hnr pos hMiddleSlotsInjective (K.projective_family_moduli_of_admissible hMiddleSlotModuliValid) ω W hW (hPs.trans hShiftDivisorDvdOmega) hom u (Or.inr rfl) t ht hOppositeFlagPair υ
    hChainErrorNonneg hchain hM
  have hR := ResidueParameterLog.log_residue_card_eq_log_parameter_add p
  have hRequiredEstimate := LevelCardinalityBounds.card_mul_inv_T_pow_five_le sc U.inner.1.2.2.2.2 hyp.card hDistinguishedFiltrationZero (radial_norm_nonneg _)
    (by rw [(ShuktaAnalysis.Field.NumberFieldLocalShuktaData.reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) p _).2]; exact hnr)
  have hCrossBlockCase := LevelWeightEstimates.defect_le_of_distance_drop sc ((pow_le_pow_right₀ (by linarith) (by omega)).trans hyp.scale_capacity_bound.1.2.2.2.1) hMaxWeightLeScaledBeta
    (ValuedFiltration.centered_norm_le_norm (RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass) _) (radial_norm_nonneg _) hnr
  have hTotalValuationComparison : ∀ α, Real.log (inverseFrobeniusExponent p) - 3 * g.η ≤
      logTotalValuation 1 (residueWindowProfile (extendScaleGrid g sc.T) (K.iA α) (inverseFrobeniusExponent p)) := fun α =>
    (residue_window_profile_bounds (extendScaleGrid g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)) (fiberResidueSplice w p U.lv.extendedSamples pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [hPlacedPairingLowerBound, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (hTotalValuationComparison α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := FrobeniusPairingComparison.local_residue_splice_pairing_upper w p (fun α => U.lv.extendedSamples (pos α)) hMiddleSlotsUniform (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) s' t primeWeightCap hst
  have hScaledSumIdentity : (primeWeightCap : ℝ) * ∑ α, (t α : ℝ) * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ primeWeightCap := NNReal.coe_nonneg primeWeightCap
  calc _ ≤ (primeWeightCap : ℝ) * conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)) (fiberResidueSplice w p U.lv.extendedSamples pos t) +
          2 * radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples).centerBySlopeMoment := hB
    _ ≤ (primeWeightCap : ℝ) * (∑ α, (t α : ℝ) * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples).centerBySlopeMoment := by gcongr
    _ = ∑ α, s α p * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) +
          ((primeWeightCap : ℝ) * sc.T ^ (-10 : ℤ) + 2 * radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples).centerBySlopeMoment) := by
      rw [mul_add, hScaledSumIdentity]; ring
    _ ≤ _ := by linarith

/-- Auxiliary logarithmic bound 80 * log (β * T ^ 61) ≤ 200 * log (β * T) for T ≥ 100 and β ≥ T ^ 39. -/
theorem eighty_log_beta_mul_pow_le {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have hTargetNonzero : 0 < T := by linarith
  have hStrictNondegeneracy : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hSmallerPowerLeScale : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul hStrictNondegeneracy.ne' (by positivity), Real.log_mul hStrictNondegeneracy.ne' hTargetNonzero.ne', Real.log_pow]
  push_cast
  linarith

/-- Auxiliary inequality k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) when k, n ≤ T and T ≥ 100. -/
theorem mul_inv_pow_fifty_le_div_two_T {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (hIndexPos : 0 ≤ k) (hk : k ≤ T) (hCardNatPos : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have h0 : 0 < T := by linarith
  have h47 : 2 ≤ T ^ 47 := by linarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num : 47 ≠ 0)]
  rw [show k * (n * (β * (T ^ 50)⁻¹)) = k * n * β / T ^ 50 by ring, div_le_div_iff₀ (pow_pos h0 50) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hk hn hCardNatPos h0.le) (mul_nonneg hβ (by linarith : (0 : ℝ) ≤ 2 * T)),
    mul_le_mul_of_nonneg_left h47 (mul_nonneg hβ (pow_nonneg h0.le 3))]

open Classical in
/-- Proves the prime-fiber upper bound for every prime p ∈ Ps in a level-system witness U. -/
theorem prime_fiber_bound_of_level_system (hH : HasStepDigitPatternLifts L) : ∃ localPairingThreshold : ℕ, 10 ≤ localPairingThreshold ∧ ∀ c₂ : ℕ, localPairingThreshold ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero; ∀ p (hp : p ∈ Ps),
      frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤ frobeniusPairingError sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := exists_identity_place_pairing_bound hH
  obtain ⟨a₂, -, h₂⟩ := exists_nontrivial_place_pairing_bound hH
  obtain ⟨a₃, -, h₃⟩ := prime_fiber_nonid_main_bound hH
  refine ⟨a₁ + a₂ + a₃, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (by omega) cF hcF
  obtain ⟨b₃, hPrimeComparisonForLargeC⟩ := h₃ c₂ (by omega) cF hcF
  refine ⟨39 + b₁ + b₂ + b₃, ?_⟩
  intro c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hyp U
  by_cases hσ : σ = 1
  · exact hb₁ c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := PrimeFiberBoxSums.prime_fiber_comparison_of_level_data hyp U p hp
  have e2 := hb₂ c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp hσ U p hp
  have hFirstDerivedBound := hPrimeComparisonForLargeC c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.hundred_le_scale
  have hBetaGeScalePowThirtyNine : sc.T ^ 39 ≤ g.β := (pow_le_pow_right₀ (by linarith) (by omega)).trans hyp.scale_capacity_bound.1.2.2.2.1
  have hStrictNondegeneracy : 0 ≤ g.β := g.base_scale_pos.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have log_node_abs_le_sq := eighty_log_beta_mul_pow_le hT hBetaGeScalePowThirtyNine
  have hRequiredEstimate := mul_inv_pow_fifty_le_div_two_T hT hStrictNondegeneracy (by positivity) hyp.card (by positivity) sc.cast_levels_le_scaleT
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * scaledGridLevel g (iA α) / (liftedRationalPrime p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * scaledGridLevel g (iA α) / (liftedRationalPrime p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [scaledGridLevel, liftedRationalPrime]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) hRequiredEstimate
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right log_node_abs_le_sq (by positivity)
  have hR : frobeniusPairingError sc g iA Θ s p = ∑ α, s α p * (Real.log (liftedRationalPrime p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [frobeniusPairingError, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [liftedRationalPrime]
    ring
  have hTargetNonzero : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hTargetNonzero]
    nlinarith [mul_pos hTargetNonzero hTargetNonzero]
  rw [hR]
  linarith

/-- Proves the prime-fiber upper-bound package HasFrobeniusDigitShiftEstimate L from hH. -/
theorem prime_fiber_upper_package_of_hyp (hH : HasStepDigitPatternLifts L) : HasFrobeniusDigitShiftEstimate L := by
  obtain ⟨c₂, hc₂, hcap⟩ := prime_fiber_bound_of_level_system hH
  obtain ⟨cF, hcF, hScaledSetEquality⟩ := exists_frobenius_pairing_data hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := hScaledSetEquality cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g hScaleIntegralRegime hInvOuterScaleLeGridSpacing σ κ _ _ hcard iA tileEnd hTileIndexBounds S hDirectionFixed hOriginalBoxDepthBound hbelow q _ hStageModulusControl J Θ _ _ _ hLogCardOrPrimeSumBound X V hunif Ps
    hprimes s hPrimeWeightConditions
  have hyp : IsFrobeniusPairingInput w (max c₁ c₃) sc g σ iA tileEnd S q X V Ps s :=
    ⟨hScaleIntegralRegime, hInvOuterScaleLeGridSpacing, hcard, hTileIndexBounds, hDirectionFixed, hOriginalBoxDepthBound, hbelow, hStageModulusControl, hLogCardOrPrimeSumBound, hunif, hprimes, hPrimeWeightConditions⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U
  exact ⟨U.lv.correctionSampleType, U.lv.correctionSampleFintype, U.lv.correctionSampleDecidableEq, U.lv.Z, U.lv.BucketPayloadArray, U.lv.unitIntervalMeasure, U.lv.replication_bound, U.lv.fix, U.lv.radial_norm_le_support_radius, U.lv.approx,
    fun p hp => htop p hp⟩

end FrobeniusPairingEstimates

/-- Derives the δ-margin zero-free estimate for a Galois number field L/ℚ for all 0 < δ < 1/2 from unbounded Shukta witnesses. -/
theorem zero_free_margin_of_unbounded_witnesses (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : HasUnboundedShuktaWitnesses L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HasTruncatedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ := by
  have hPrimeMixingPackage : intervalMixingProfile L := theta_entries_of_node_construction (prime_system_mixing_theorem (L := L))
  have hScaleCapacityHyp : HasIntervalIndicatorEntries L := indicator_entries_of_theta_entries hPrimeMixingPackage
  have hReductionCompatSpec : HasStepDigitPatternLifts L := grid_lifts_of_indicator_lifts (indicator_lifts_of_interval_entries L hScaleCapacityHyp)
  have hTiledProfilePackage : HasEquivariantProfileDecomposition L := tiled_profile_package_of_hyps hScaleCapacityHyp (single_level_entries_of_theta_entries L hPrimeMixingPackage) hPrimeMixingPackage
  intro δ total_error_nonneg hδ
  exact chebotarev_asymptotic_estimate (L := L) hw hReductionCompatSpec hTiledProfilePackage (nfold_prime_coupling_package_of_hyp (L := L) hReductionCompatSpec) (step_box_shear_package_of_hyp (L := L) hReductionCompatSpec)
    (FrobeniusPairingEstimates.prime_fiber_upper_package_of_hyp (L := L) hReductionCompatSpec) δ total_error_nonneg hδ

/-- Deduces zero-freeness of (s - 1) * dedekindZeta K s on Re(s) > 1/2 for all number fields K from the global arithmetic Shukta hypotheses. -/
theorem dedekind_zeta_zero_free_of_shukta (h : ArithmeticShuktaHypotheses) : AllDedekindZetaZeroFreeAboveHalf :=
  all_zeta_zero_free_of_frobenius_grid fun L _ _ _ δ total_error_nonneg hδ =>
    weighted_prime_grid_of_truncated_grid (arith_frob_share_distribution L) total_error_nonneg hδ.le
      (zero_free_margin_of_unbounded_witnesses L (exists_unbounded_shukta_witnesses h L) δ total_error_nonneg hδ)

/-- Unconditionally proves the global arithmetic Shukta hypothesis package by assembling existence, degree bounds, local data, and base change. -/
theorem shukta_hypotheses_satisfied : ArithmeticShuktaHypotheses :=
  ⟨ShuktaAnalysis.exists_frobenius_invariant_shukta, ShuktaAnalysis.rational_shukta_input.degree, ShuktaAnalysis.rational_shukta_input.degree_bounds_at_two_thousand, ShuktaAnalysis.rational_shukta_input.explicit_digit_interval_criteria,
    ShuktaAnalysis.Field.has_compatible_number_field_extensions ShuktaAnalysis.rational_shukta_input.degree⟩

/-- Unconditional theorem that for every number field K, (s - 1) * dedekindZeta K s extends to a zero-free holomorphic function on Re(s) > 1/2. -/
theorem _root_.ShuktaAnalysis.dedekind_zeta_zero_free_above_half : ShuktaAnalysis.AllDedekindZetaZeroFreeAboveHalf :=
  dedekind_zeta_zero_free_of_shukta shukta_hypotheses_satisfied

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
