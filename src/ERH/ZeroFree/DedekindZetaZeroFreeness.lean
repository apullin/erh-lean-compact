module

public import ERH.Amplification.FrobeniusShiftPairingBounds
public import ERH.Chebotarev.WeightedChebotarevEstimates
public import ERH.ZeroFree.FrobeniusZeroFreeCriterion

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ShiftErrorArithmetic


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
theorem one_le_beta_of_pairing_data : 1 ≤ g.β := by
  apply le_trans _ S.D.scale_capacity_bound.1.2.2.2.1
  bound [sc.hundred_le_scale]

end FrobeniusScaling

open FrobeniusScaling

/-- The squared radial norm of the first section is bounded by its reference quantity plus an inverse power error. -/
theorem section_norm_sq_le_phi_add_error : radialNorm S.D.normalizedLocalDivisor ^ 2 ≤ S.baseSectionNormSq + S.comparisonBase ^ (-200 : ℤ) := by
  obtain ⟨V, hV, hp, h⟩ := S.base_sections_realize_shear S.D.c₀
  refine (S.D.reduced_norm_sq_le_of_shear_profile _ (S.D.off _) (S.D.log_house_le _) V hV hp _ h).trans ?_
  exact add_le_add_right (add_one_mul_T_neg8_le_scale_neg200 S.outer_scale_ge_hundred S.T_eq
    (radial_norm_nonneg _) S.norm_sq_base_section_le) _


/-- Establishes the required section bounds after Frobenius pullback with the upper slope multiplied by the Frobenius factor. -/
theorem slope_bounds_iterated_frobenius (hτ : S.D.shearProfileData.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.shearProfileData.τ • a) ^ ((p.1.P : ℕ) ^ (liftedResidueDegree p - 1)) = p.1.ι a) (tripleWindowVariable : ℝ≥0)
    (hLocalRealizationWitness : (tripleWindowVariable : ℝ) ≤ S.D.lo) (hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.IsShiftPairingWitness S.iteratedFrobeniusSection tripleWindowVariable (inverseFrobeniusExponent p * S.D.hi).toNNReal S.D.baseAndLeftProfileMass S.D.distinguishedProfileMass := by
  have pull := level_pairing_eq_scaled_value (liftedResidueDegree p - 1) S.D.normalizedLocalDivisor
  simp only [← iteratedFrobeniusSection.eq_def, ← liftedRationalPrime.eq_def, ← inverseFrobeniusExponent.eq_def,
    ← frobeniusFactorNNReal.eq_def] at pull
  have hup (v : C) :
      (primeClosureFrobeniusAction p.1.P).up (liftedResidueDegree p - 1) (S.E.toRealCoordinates v) = S.D.toRealCoordinates v := by
    simp [toRealCoordinates, frobenius_up_point_eq, hQ, hτ, S.residue_representatives_eq]
  set D := S.D
  have baseBound := S.outer_scale_ge_hundred
  have scaleBound := sc.hundred_le_scale
  have betaPos := g.base_scale_pos
  have factorBound := one_le_frobenius_factor p
  have factorPos := lt_of_lt_of_le zero_lt_one factorBound
  have hfactor : inverseFrobeniusExponent p ≤ sc.T := by
    obtain ⟨h, e⟩ := ResidueParameterLog.log_residue_card_eq_log_parameter_add p
    have := Nonempty.intro D.c₀
    apply le_trans _ D.card_le
    rw [← log_le_log_iff (by positivity) (by positivity), ← D.card_eq, e]
    simp [log_natCast_nonneg]
  have slopeError := mul_slope_error_le_beta_zpow_neg140 baseBound S.T_eq betaPos factorPos.le hfactor
  have coeHi := coe_toNNReal _ (le_trans zero_le_one (one_le_mul_of_one_le_of_one_le factorBound hhi))
  refine' ⟨has_finite_degree _ D.has_finite_degree, _, _, _, _, _⟩
  · erw [realization_norm_eq]
    exact section_norm_sq_le_phi_add_error S
  · erw [S.right_samples_eq, pull, frobenius_up_infty, coeHi,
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
    simp only [pull, hup,
      S.left_tuple_samples_eq, movedBoxCoordinate, S.X_eq, S.right_samples_eq, S.residue_representatives_eq]
    rcases S.base_sections_realize_shear v with ⟨V, hV, hp, hx⟩
    first
    | grw [Φ, ← D.norm_sq_le_residue_slope_add_error _ (D.off v) (D.log_house_le v) _ rfl _ hV hp _ hx]
    | grw (transparency := default) [← D.left_mass_le_slope_at_residue]
  all_goals
    push_cast
    simp (disch := positivity) only [D, S.base_section_norm_eq_at_zero v,
      mul_sub, coe_frobenius_factor_nnreal, ← mul_assoc, mul_div_cancel₀ _ factorPos.ne',
      δ, coe_toNNReal, S.base_profile_scale_eq_beta]
  · bound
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
    (hη : S.comparisonBase⁻¹ ≤ g.η) (hLogarithmicWidthBound : g.η ≤ 1) (hθ : S.E.hi ≤ exp (-g.η) * S.D.lo * inverseFrobeniusExponent p)
    (hParameterAtMostOne : 1 ≤ exp (-g.η) * S.D.lo * inverseFrobeniusExponent p) (hDecayedFrobLoLeBetaCube : exp (-g.η) * S.D.lo * inverseFrobeniusExponent p ≤ g.β * S.comparisonBase ^ 3) :
    conePairing S.iteratedFrobeniusSection S.E.normalizedLocalDivisor ≤ conePairing (w.reduceFiltration p S.u') (S.Φ S.D.c₀) + S.comparisonBase ^ (-31 : ℤ) := by
  have pull := level_pairing_eq_scaled_value (liftedResidueDegree p - 1) S.D.normalizedLocalDivisor
  simp only [← iteratedFrobeniusSection.eq_def, ← liftedRationalPrime.eq_def, ← inverseFrobeniusExponent.eq_def,
    ← frobeniusFactorNNReal.eq_def] at pull
  set D := S.D
  set E := S.E
  set v := D.c₀
  have baseBound := S.outer_scale_ge_hundred
  have scaleBound := sc.hundred_le_scale
  have betaPos := g.base_scale_pos
  have hBeta := one_le_beta_of_pairing_data S
  have factorBound := one_le_frobenius_factor p
  have factorPos := lt_of_lt_of_le zero_lt_one factorBound
  have loBound := D.half_scale_le_lower_endpoint
  have loMulNonneg := mul_nonneg (le_trans betaPos.le loBound) factorPos.le
  let θ := NNReal.mk _ (exp_nonneg (-g.η))
  let t := NNReal.mk _ (le_trans zero_le_one hParameterAtMostOne)
  have thetaLt : θ < 1 := exp_lt_one_iff.2 (neg_neg_of_pos g.log_step_pos)
  have gapPos := tsub_pos_of_lt thetaLt
  rcases S.base_sections_realize_shear v with ⟨V, hV, hp, hx⟩
  have offNodes := D.off v
  have normNonneg := radial_norm_nonneg (S.Φ v)
  have errorNonneg := S.realization_error_nonneg
  have innerBound := mul_le_mul_of_nonneg_left S.inner_base_source_le t.coe_nonneg
  have dual := mul_le_mul_of_nonneg_left S.updated_source_dual_pairing_ge t.coe_nonneg
  erw [← cone_pairing_smul_right] at innerBound dual
  rw [cone_pairing_comm] at innerBound
  rw [mul_neg] at dual
  let j := liftedResidueDegree p - 1
  have fiberBound := D.dist_residue_fiber_le_of_shear _ offNodes (S.D.log_house_le v) _ rfl _ hV hp _ hx
  rw [D.zero_coordinate, ← forward_point_twist_zero j, ← evaluationFiber] at fiberBound
  -- Interpolate at zero using the scale (1 - θ)β.
  have pairing := valuationFiltrationPairingSum _ _ θ ((1 - θ) * NNReal.mk _ betaPos.le) (exp_pos _) thetaLt (mul_pos gapPos betaPos)
    (o := D.lo * inverseFrobeniusExponent p * S.realizationError + inverseFrobeniusExponent p * D.o +
      g.β * (radialNorm (S.Φ v) + 1) * sc.T ^ (-8 : ℤ))
    (by
      erw [smul_smul, pull, forward_point_twist_zero]
      grw [← D.slope_pairing_zero]
      all_goals simp [coe_frobenius_factor_nnreal, t, θ, factorPos.ne', mul_assoc]
      rw [← add_assoc]
      exact le_add_of_le_of_nonneg (by linarith) (by positivity))
    (by
      erw [mul_div_cancel_left₀ _ gapPos.ne', pull,
        forward_point_twist_zero, ← D.zero_coordinate]
      grw [← D.norm_sq_le_residue_slope_add_error _ offNodes (S.D.log_house_le v) _ rfl _ hV hp _ hx]
      all_goals simp [mul_sub, coe_frobenius_factor_nnreal, ← mul_assoc, mul_div_cancel₀ _ factorPos.ne',
        Φ, D, S.base_profile_scale_eq_beta]
      · unfold o
        exact le_add_of_nonneg_right (by positivity)
      bound)
    innerBound fiberBound
  rw [sub_sub] at pairing
  have opposite := FrobeniusScaling.smul_box_eq_zero_of_box_eq_zero S.source_block_reduced_dual_pair t
  have splitAlong := is_split_along_smul S.base_section_source_compatible t
  erw [reduce_block_top_eq, S.hBX.top] at opposite splitAlong
  have normBound := D.reduced_norm_sq_le_of_shear_profile _ offNodes (S.D.log_house_le v) _ hV hp _ hx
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
  refine' frobenius_swap_error_le_eps_zpow baseBound S.T_eq hBeta _ t.2 hDecayedFrobLoLeBetaCube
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
  · exact frobenius_sqrt_error_le_nine_zpow scaleBound hBeta E.shearProfileData.beta_le_scale
      (by rw [E.cur.hk]
          positivity)
  rotate_left 2
  · unfold o
    apply add_nonneg (by positivity)
    exact mul_nonneg (radial_norm_nonneg _) (le_trans dist_nonneg fiberBound)
  apply le_of_mul_le_mul_left _ betaPos
  all_goals nlinarith only [loMulNonneg, hDecayedFrobLoLeBetaCube, g.log_step_le_one_fiftieth,
    add_one_le_exp (-g.η), factorPos, loBound]

end

open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

open DigitProbabilityLemmas in
/-- The right partition and the finite representative partition convolve to the reduced top of the joint block. -/
theorem infty_and_finite_probes_box_eq_top (v : C) :
    S.E.residuePartitionFiltration S.E.Y ⊞₂ S.E.residuePartitionFiltration (fun o ↦ (S.E.movedBoxCoordinate v o, S.E.shearProfileData.T₀ o)) = w.reduceFiltration p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.left_tuple_samples_eq, ← S.right_samples_eq] at hB
  let E := S.E.shearProfileData
  have h := locally_uniform_comp_equiv E.unitIntervalMeasure (Equiv.prodAssoc _ _ _).symm
  have hi := h.indep_generated_of_disjoint_supports.mono (determined_by_refl _) (E.inr_factors_through_T1 ())
  have hind :=
    (hi.shearTransform h.joint_uniform_fst fun y ↦ Equiv.prodCongr
      (Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) N (S.E.ul v * liftModularBasisVector (w.binaryFormBasisPolynomial 1) y)))
      (.refl _)).2.symm
  have hSlopeFamilyProperties := (partition_joint_eq_box_of_indep (W := w.A.res p.1.P) hind).1
  have hc : kernelPartitionFiltration (w.A.res p.1.P) (commonRefinement S.E.Y (commonRefinement (S.E.movedBoxCoordinate v) S.E.shearProfileData.T₀)) =
      kernelPartitionFiltration (w.A.res p.1.P) fun o ↦ (S.E.shearProfileData.X o, S.E.shearProfileData.T₀ o, S.E.Y o) := by
    apply partitionFiltration_eq_of_mutual_factor <;> intro o o' h <;>
      simp_all [commonRefinement, ResidueSlopeData.movedBoxCoordinate, ShuktaAnalyticData.translateBasisVariable,
        ShuktaAnalyticData.liftBasisVariable, translateModularCoords]
    simpa [h.1] using h.2.1
  have hr : w.reduceFiltration p (S.B.top w.W) = kernelPartitionFiltration (w.A.res p.1.P) fun o ↦ (S.E.shearProfileData.X o, S.E.shearProfileData.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hB.localExpansion
  exact hSlopeFamilyProperties.symm.trans (hc.trans hr.symm)


open Finset Function in
set_option maxHeartbeats 800000 in
/-- The base and placed sections pair by at most the pairing of their witnesses plus the inverse-thirty-first-power error. -/
theorem base_placed_pairing_le_witness_pairing (ζ : CompletedFamilyFiltration (primeClosureFrobeniusAction p.1.P) (w.A.res p.1.P).M) (tripleWindowVariable HI : ℝ≥0) (baseAndLeftProfileMass distinguishedProfileMass : ℝ)
    (shift_scale_tendsto_atTop : S.IsShiftPairingWitness ζ tripleWindowVariable HI baseAndLeftProfileMass distinguishedProfileMass) (hBetaLeFiniteProbeScale : g.β ≤ tripleWindowVariable) (hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2)
    (hFiniteProbeEqTargetProfileScale : (tripleWindowVariable : ℝ) = S.E.shearProfileData.MatchesOrbitActivity) (hFiniteProbeScaleLeTargetLower : (tripleWindowVariable : ℝ) ≤ S.E.lo) (hInfinityScaleGeOne : 1 ≤ HI) (hTargetUpperLeInfinityScale : S.E.hi ≤ HI)
    (hInfinityScaleLeBetaScaleSq : (HI : ℝ) ≤ g.β * sc.T ^ 2) (hInfinityScaleLeBetaBaseCube : (HI : ℝ) ≤ g.β * S.comparisonBase ^ 3) (hInfinityScaleLeHalfFiniteTotal : (HI : ℝ) ≤ Fintype.card C * tripleWindowVariable / 2) :
    conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing ζ S.E.normalizedLocalDivisor + S.comparisonBase ^ (-31 : ℤ) := by
  classical
  set B := S.comparisonBase with eB
  let E := S.E
  let v0 := S.D.c₀
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨v0⟩
  obtain ⟨hIdealNeBot, hSourceProbeNormSqBound, hJ1, hJ2, hScaledSourceSectionSlopeLower, hWitnessJointDualPairingLower⟩ := shift_scale_tendsto_atTop
  have hHundredLeTime := S.outer_scale_ge_hundred
  have hTargetNonzero : 0 < B := by linarith
  have hStrictNondegeneracy := g.base_scale_pos
  have hOneLeScale := FrobeniusScaling.one_le_beta_of_pairing_data S
  have hInfinityScaleNonneg : (0 : ℝ) ≤ HI := HI.2
  have hFiniteProbeScalePos : 0 < tripleWindowVariable := by linarith
  have hInfinityScalePos := lt_of_lt_of_le one_pos hInfinityScaleGeOne
  have hMeshLeRadius : ((S.δ : ℝ≥0) : ℝ) = B ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hDelta : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hDelta1 : S.δ ≤ 1 := Real.toNNReal_le_one.2 (zpow_le_one_of_nonpos₀ (by linarith) (by norm_num))
  have hShiftPairingErrorNonneg : 0 ≤ S.shiftPairingError := by unfold shiftPairingError
                                                                positivity
  have ho1 : (0 : ℝ) ≤ B ^ (-200 : ℤ) := by positivity
  have hinj : Injective E.toRealCoordinates := fun a b h ↦ E.inj (OnePoint.coe_injective h)
  let pick := invFun E.toRealCoordinates
  have hleft (v : C) : invFun E.toRealCoordinates (E.toRealCoordinates v) = v :=
    leftInverse_invFun hinj v
  let V := univ.image E.toRealCoordinates
  have hInfinityOutsideResidueSet : (OnePoint.infty : OnePoint (primeFieldAlgClosure p.1.P)) ∉ V := by
    simp [V, ResidueSlopeData.toRealCoordinates]
  have hcard : V.card = Fintype.card C := by simp [V, card_image_of_injective _ hinj]
  have hq := hcard ▸ Fintype.card_pos
  have hInfinityScaleLeHalfResidueTotal := hcard.symm ▸ hInfinityScaleLeHalfFiniteTotal
  have hoff : ∀ v v', E.shearProfileData.τ • S.D.ul v ≠ (E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := E.off v v'
    rwa [S.residue_representatives_eq] at this
  have hO : E.o + g.β * B ^ (-142 : ℤ) ≤ S.shiftPairingError := by
    have z (a : ℤ) (h : a + 1 ≤ -140) := ThirtiethPowerBounds.zpow_le_div_hundred_of_succ_le hHundredLeTime h
    simp only [ResidueSlopeData.o, shiftPairingError, S.T_eq, ← eB, ThirtiethPowerBounds.zpow_thirtieth_power, Int.reduceMul]
    nlinarith only [z (-600) (by decide), z (-142) (by decide), hStrictNondegeneracy,
      show 0 ≤ B ^ (-140 : ℤ) by positivity]
  have hz (n : ℕ) (k : ℤ) (hk : n + k ≤ -142) :
      g.β * B ^ n * B ^ k ≤ S.shiftPairingError - E.o := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hTargetNonzero.ne']
    linarith only [hO, mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith : 1 ≤ B) hk) hStrictNondegeneracy.le]
  have hO0 : 0 ≤ E.o := by unfold ResidueSlopeData.o; positivity
  have hO' : E.o ≤ S.shiftPairingError := by
    linarith only [hO, show 0 ≤ g.β * B ^ (-142 : ℤ) by positivity]
  have hs := ThirtiethPowerBounds.add_one_mul_pow30_neg8_le_zpow_neg200 hHundredLeTime (radial_norm_nonneg _) S.norm_sq_placed_section_le
  obtain ⟨V0, hV0, hp0, hx0⟩ := S.placed_sections_realize_shear v0
  have h := E.reduced_norm_sq_le_of_shear_profile _ (hoff _) (S.D.log_house_le _) V0 hV0 hp0 _ hx0
  rw [S.T_eq, ← eB] at h
  have hRateMulNNonneg := h.trans (add_le_add_right hs _)
  have hModLeQ2 : 0 ≤ E.distinguishedProfileMass := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hnum := shift_error_terms_le_base_neg_pow (nN := S.baseSectionNormSq) (placedSectionNormSq := S.placedSectionNormSq) hHundredLeTime hOneLeScale hBetaLeFiniteProbeScale (sq_nonneg _) S.norm_sq_base_section_le (sq_nonneg _) S.norm_sq_placed_section_le
  refine (FrobeniusPairingEstimates.pairing_le_of_finite_slope_probes (K := primeFieldAlgClosure p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V hInfinityOutsideResidueSet hq tripleWindowVariable HI S.δ
    hFiniteProbeScalePos hInfinityScalePos hInfinityScaleLeHalfResidueTotal hDelta hDelta1 hShiftPairingErrorNonneg ho1 (T := w.reduceFiltration p (S.B.top w.W)) (T' := w.reduceFiltration p (S.B.negateInput w.W))
    (infinityProbeFiltration := E.residuePartitionFiltration E.Y) S.joint_block_reduced_dual_pair (fun z => E.residuePartitionFiltration fun o => (E.movedBoxCoordinate (pick z) o, E.shearProfileData.T₀ o))
    (fun z => S.Φ (pick z)) (fun z => S.u (pick z)) ?_ baseAndLeftProfileMass distinguishedProfileMass S.baseSectionNormSq S.placedSectionNormSq (conePairing (S.Φ v0) (S.u v0)) ?_ ?_ ?_
    (ξ := ζ) (η := E.normalizedLocalDivisor) hIdealNeBot E.has_finite_degree hSourceProbeNormSqBound hRateMulNNonneg hJ1 ?_ ?_ ?_ ?_ ?_ hWitnessJointDualPairingLower ?_).trans ?_
  any_goals (intro z hm
             obtain ⟨v, -, rfl⟩ := mem_image.1 (show z ∈ univ.image E.toRealCoordinates from hm)
             simp only [pick, hleft])
  · exact infty_and_finite_probes_box_eq_top S v
  · simp only [Φ, baseSectionNormSq, S.base_section_norm_eq_at_zero v]
  · simp only [u, placedSectionNormSq, S.placed_section_norm_eq_at_zero v]
  · exact le_of_eq (S.cone_pairing_eq_joint_moment v).symm
  · refine le_trans ?_ (E.right_mass_le_infty_slope_sub_defect HI hInfinityScaleGeOne hTargetUpperLeInfinityScale hInfinityScaleLeBetaScaleSq)
    linarith only [hO', mul_nonneg hInfinityScaleNonneg hModLeQ2]
  · exact hJ2 v
  · refine le_trans ?_ (E.left_mass_le_slope_at_residue v tripleWindowVariable hFiniteProbeScaleLeTargetLower)
    have h1 : (tripleWindowVariable : ℝ) * S.placedSectionNormSq ≤ tripleWindowVariable * (E.baseAndLeftProfileMass + S.realizationError) := mul_le_mul_of_nonneg_left S.norm_sq_placed_le_target_mass_add tripleWindowVariable.2
    have h2 := mul_le_mul hFiniteProbeScaleLeBetaBaseSq S.realization_error_le_inv_pow_five S.realization_error_nonneg (by positivity)
    linarith only [h1, hO0, h2.trans (hz 2 (-145) (by decide))]
  · exact hScaledSourceSectionSlopeLower v
  · obtain ⟨V1, hV1, hPlacedShearMismatchProb, hPlacedShearProfileRealized⟩ := S.placed_sections_realize_shear v
    have h := E.norm_sq_le_residue_slope_add_error (S.D.ul v) (hoff v) (S.D.log_house_le v) v (by rw [S.residue_representatives_eq]) V1 hV1 hPlacedShearMismatchProb (S.us v) hPlacedShearProfileRealized tripleWindowVariable hFiniteProbeEqTargetProfileScale.le
    rw [S.placed_section_norm_eq_at_zero v, S.T_eq, ← eB] at h
    refine le_trans ?_ h
    have := radial_norm_nonneg (w.reduceFiltration p (S.us v0))
    have h3 := mul_le_mul hFiniteProbeScaleLeBetaBaseSq hs (by positivity) (by positivity)
    unfold placedSectionNormSq u
    linarith only [hO0, h3.trans (hz 2 (-200) (by decide))]
  · have h := E.neg_side_mass_le_dual_block_pairing S.B (by
      rw [S.X_eq, S.left_tuple_samples_eq, S.right_samples_eq]
      exact S.hB)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hInfinityScaleNonneg)
    have hm := mul_le_mul_of_nonneg_left S.target_mass_le_norm_sq_placed_add hInfinityScaleNonneg
    have h2 : (HI : ℝ) * (E.o / (g.β * sc.T ^ 2)) ≤ E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      bound
    have h3 := mul_le_mul hInfinityScaleLeBetaBaseCube S.realization_error_le_inv_pow_five S.realization_error_nonneg (by positivity)
    unfold placedSectionNormSq u
    linarith only [hm, h2, h3.trans (hz 3 (-145) (by decide))]
  rw [hMeshLeRadius, shiftPairingError, ← eB]
  simp only [add_assoc] at hnum ⊢
  exact add_le_add_right hnum _

/-- Establishes the section bounds for equal Galois twists and admissible lower and upper slope cutoffs. -/
theorem slope_bounds_of_equal_twists (hτ : S.E.shearProfileData.τ = S.D.shearProfileData.τ) (tripleWindowVariable HI : ℝ≥0) (hLocalRealizationWitness : (tripleWindowVariable : ℝ) ≤ S.D.lo)
    (hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2) (hInfinityScaleGeOne : 1 ≤ HI) (hDHiLeCutoff : S.D.hi ≤ HI)
    (hInfinityScaleLeBetaScaleSq : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.IsShiftPairingWitness S.D.normalizedLocalDivisor tripleWindowVariable HI S.D.baseAndLeftProfileMass S.D.distinguishedProfileMass := by
  let D := S.D
  let E := S.E
  have hβ := g.base_scale_pos
  have hT := S.outer_scale_ge_hundred
  have hTargetNonzero : 0 < S.comparisonBase := by linarith
  have hrewrite (v : C) : E.toRealCoordinates v = D.toRealCoordinates v ∧ E.movedBoxCoordinate v = D.movedBoxCoordinate v := by
    simp [E, D, ResidueSlopeData.toRealCoordinates, ResidueSlopeData.movedBoxCoordinate,
      hτ, S.X_eq, S.residue_representatives_eq, S.right_samples_eq]
  have ho : D.o ≤ S.shiftPairingError := by
    simp [ResidueSlopeData.o]
    rw [S.T_eq]
    exact ThirtiethPowerBounds.slope_error_pow30_le_beta_zpow_neg140 hT hβ.le
  have hWitnessCondition : 0 ≤ D.o := by
    simp [ResidueSlopeData.o]
    positivity
  refine ⟨D.has_finite_degree, section_norm_sq_le_phi_add_error S, ?_, ?_, ?_, ?_⟩
  · have h1 := D.right_mass_le_infty_slope_sub_defect HI hInfinityScaleGeOne hDHiLeCutoff hInfinityScaleLeBetaScaleSq
    rw [S.right_samples_eq]
    linarith
  · intro v
    have h1 := D.left_mass_le_slope_at_residue v tripleWindowVariable hLocalRealizationWitness
    rw [(hrewrite v).1, (hrewrite v).2, S.left_tuple_samples_eq]
    linarith
  · intro v
    obtain ⟨V0, hOpenNeighborhood, hpr, hStructureIdentity⟩ := S.base_sections_realize_shear v
    have hStepContEps : ((S.δ * tripleWindowVariable : ℝ≥0) : ℝ) = S.comparisonBase ^ (-40 : ℤ) * tripleWindowVariable := by
      simp only [δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg hTargetNonzero.le _)]
    have hDeltaMulLoLeBeta : ((S.δ * tripleWindowVariable : ℝ≥0) : ℝ) ≤ g.β := by
      rw [hStepContEps]
      exact ThirtiethPowerBounds.zpow_neg40_mul_lo_le_beta hT hβ.le tripleWindowVariable.2 hFiniteProbeScaleLeBetaBaseSq
    have h1 := D.norm_sq_le_residue_slope_add_error (D.ul v) (D.off v) (D.log_house_le v) v rfl V0 hOpenNeighborhood hpr _ hStructureIdentity (S.δ * tripleWindowVariable) (by rwa [S.base_profile_scale_eq_beta])
    rw [(hrewrite v).1]
    refine le_trans ?_ h1
    rw [S.base_section_norm_eq_at_zero v, S.T_eq]
    have h2 := ThirtiethPowerBounds.mul_add_one_decay_le_beta_zpow_neg140 hT (NNReal.coe_nonneg _) hDeltaMulLoLeBeta (radial_norm_nonneg _) S.norm_sq_base_section_le
    bound
  · have h1 := D.neg_side_mass_le_dual_block_pairing S.B S.hB
    have hpos : 0 < g.β * sc.T ^ 2 := by linarith
    have h2 : (HI : ℝ) * (D.o / (g.β * sc.T ^ 2)) ≤ D.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      bound
    nlinarith

open Real ResidueSlopeData in
set_option maxHeartbeats 800000 in
/-- Bounds the pairing of equally twisted sections by the reduced base pairing plus an inverse power error. -/
theorem pairing_le_reduced_add_of_equal_twists (hτ : S.E.shearProfileData.τ = S.D.shearProfileData.τ) (hη : S.comparisonBase⁻¹ ≤ g.η) (hLogarithmicWidthBound : g.η ≤ 1)
    (hθ : S.D.hi ≤ exp (-g.η) * S.E.lo) (hParameterAtMostOne : 1 ≤ exp (-g.η) * S.E.lo)
    (hTargetLowerEndpointEq : S.E.lo ≤ g.β * S.comparisonBase ^ 3) :
    conePairing S.E.normalizedLocalDivisor S.D.normalizedLocalDivisor ≤ conePairing (S.Φ S.D.c₀) (w.reduceFiltration p S.u') + S.comparisonBase ^ (-31 : ℤ) := by
  let D := S.D
  let E := S.E
  let B := S.comparisonBase
  have hBeta := g.base_scale_pos
  have hT := S.outer_scale_ge_hundred
  have hTargetNonzero : 0 < B := by linarith
  have hlo := hBeta.le.trans E.half_scale_le_lower_endpoint
  let θ : ℝ≥0 := ⟨_, (exp_pos (-g.η)).le⟩
  let l : ℝ≥0 := ⟨_, hlo⟩
  let β : ℝ≥0 := ⟨_, hBeta.le⟩
  have hTheta0 : 0 < θ := exp_pos _
  have hlt : θ < 1 := exp_lt_one_iff.2 (neg_neg_of_pos g.log_step_pos)
  have hgap := tsub_pos_of_lt hlt
  let t := θ * l
  let ε := (1 - θ) * β
  have hEps0 : 0 < ε := mul_pos hgap hBeta
  have hEps : (ε : ℝ) = (1 - exp (-g.η)) * g.β := by
    simp only [ε, NNReal.coe_mul, NNReal.coe_sub hlt.le, NNReal.coe_one]; rfl
  have htc : (t : ℝ) = exp (-g.η) * E.lo := rfl
  have htT : (t : ℝ) ≤ g.β * B ^ 3 := by
    rw [htc]
    exact (mul_le_of_le_one_left hlo hlt.le).trans hTargetLowerEndpointEq
  let F := D.residuePartitionFiltration D.Y
  let y := w.reduceFiltration p S.u'
  have hEF : E.residuePartitionFiltration E.Y = F := by rw [S.right_samples_eq]
  let Or := E.infinityOrderBound (6 * E.localProfileTolerance * √sc.T)
  have hOr := S.target_infty_order_le
  change ∀ q, _ → _ ≤ Or at hOr
  have hA := E.activity_pos
  have hk := E.index_pos
  have hTp : 0 < sc.T := by linarith [sc.hundred_le_scale]
  have hO : 0 ≤ Or := by
    simp [Or, infinityOrderBound, localProfileTolerance]
    positivity
  let swapLoss := E.o + Or / (E.cur.k * E.shearProfileData.MatchesOrbitActivity) +
      E.lo * S.realizationError + g.β * (radialNorm y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (E.cur.k * E.shearProfileData.MatchesOrbitActivity ^ 2)
  have hPairingComparison := FrobeniusPairingEstimates.valuationFiltrationPairingSum _ OnePoint.infty θ ε hTheta0 hlt hEps0
    (o := swapLoss) (m := (t : ℝ) * (E.baseProfileMass + S.realizationError))
    (by
      rw [smul_smul, show t = θ * l from rfl, inv_mul_cancel_left₀ hTheta0.ne']
      have h := E.base_mass_infty_slope_bound hOr l le_rfl
      rw [hEF] at h
      refine le_trans ?_ h
      change (t : ℝ) * _ / exp (-g.η) - _ ≤ _
      rw [htc, mul_assoc, mul_div_cancel_left₀ _ (exp_pos _).ne']
      have h1 : 0 ≤ g.β * (radialNorm y + 1) * sc.T ^ (-8 : ℤ) := by have := radial_norm_nonneg y; positivity
      have h2 : 0 ≤ g.β * Or / (E.cur.k * E.shearProfileData.MatchesOrbitActivity ^ 2) := by positivity
      rw [show (l : ℝ) = E.lo from rfl]
      dsimp only [swapLoss]
      linarith)
    (by
      rw [show ε / (1 - θ) = β from mul_div_cancel_left₀ _ hgap.ne']
      refine le_trans ?_ (E.swapped_norm_sq_le_infty_slope hOr _ S.updated_section_realizes_swap β E.shearProfileData.beta_le_scale)
      have h1 : 0 ≤ E.o := by unfold o; positivity
      have h2 : 0 ≤ Or / (E.cur.k * E.shearProfileData.MatchesOrbitActivity) := by positivity
      rw [show (β : ℝ) = g.β from rfl]
      dsimp only [swapLoss, y]
      linarith [mul_nonneg hlo S.realization_error_nonneg])
    (by rw [cone_pairing_smul_left, cone_pairing_comm]; exact mul_le_mul_of_nonneg_left S.inner_updated_target_le t.2)
    (E.swapped_filtration_dist_infty_le hOr S.u' S.updated_section_realizes_swap)
  have hFEqReducedTop : F = w.reduceFiltration p (S.targetBlock.top w.W) := by
    rw [reduce_block_top_eq]
    exact S.target_block_represents_sample.top.symm
  have hop := S.target_block_reduced_dual_pair.smul t
  have hsplit := FrobeniusScaling.is_split_along_smul S.updated_section_target_compatible t
  rw [← hFEqReducedTop] at hop hsplit
  have hZeta := E.reduced_norm_sq_le_of_swapped_profile S.u' S.updated_section_realizes_swap
  have hDInfinitySlopeBound := D.right_mass_le_infty_slope_sub_defect t (by linarith)
    (by linarith) (htT.trans (by rw [S.T_eq, ← pow_mul]; bound))
  obtain ⟨V, hV, hp, hx⟩ := S.base_sections_realize_shear D.c₀
  have hFiber := D.dist_residue_fiber_le_of_shear _ (D.off _) (D.log_house_le _) _ rfl V hV hp _ hx
  have hBeta' : -((t : ℝ) * (D.distinguishedProfileMass + S.realizationError)) ≤ conePairing (S.Φ D.c₀) (t • w.reduceFiltration p (S.targetBlock.negateInput w.W)) := by
    rw [cone_pairing_smul_right]
    have h := mul_le_mul_of_nonneg_left S.negY t.2
    rwa [mul_neg] at h
  rw [sub_sub] at hPairingComparison
  have hNormSqLePairing := FrobeniusPairingEstimates.swap _ OnePoint.infty (D.toRealCoordinates D.c₀) ε hop hsplit hPairingComparison hZeta D.has_finite_degree hDInfinitySlopeBound hFiber hBeta'
  have hOmega := (section_norm_sq_le_phi_add_error S).trans (add_le_add S.norm_sq_base_section_le
    (zpow_le_one_of_nonpos₀ (by linarith) (by decide)))
  have hnum := EqualTwistSwapErrors.same_twist_swap_error_le_eps_zpow
    (ny := radialNorm y) (hPartitionComparison := radialNorm F) (partnerNorm := radialNorm D.normalizedLocalDivisor)
    (Or := Or) (ε := ε) hT S.T_eq hBeta E.shearProfileData.beta_le_scale hk.le rfl
    (by rw [hEps]; exact beta_div_twice_base_le_exp_gap hTargetNonzero hη hLogarithmicWidthBound hBeta.le)
    (by rw [hEps]; nlinarith [exp_pos (-g.η)]) t.2 htT hlo hTargetLowerEndpointEq
    S.realization_error_nonneg S.realization_error_le_inv_pow_five (radial_norm_nonneg _) S.norm_sq_updated_section_le
    (radial_norm_nonneg _) S.norm_sq_target_sample_le (radial_norm_nonneg _) hOmega
  rw [radial_norm_smul] at hNormSqLePairing
  apply le_of_mul_le_mul_left _ (show 0 < (ε : ℝ) from hEps0)
  unfold Φ
  simp only [Or, y, swapLoss, o, localProfileTolerance] at hNormSqLePairing hnum ⊢
  linarith! only [hNormSqLePairing, hnum]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftStep

open MeasureTheory

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SelectedTupleUniformity

open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

open Set Equiv in
/-- A jointly uniform family remains uniform when regrouped into a selected coordinate, a fresh target, and the remaining selected coordinates. -/
theorem uniform_pair_and_remaining_selected (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates D (coordinateModuli γ)) (h : IsLocallyUniform (fun o γ ↦ X γ o)) :
    IsLocallyUniform (fun o ↦ ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} ↦ X (pos α.1) o)) := by
  let f : Option (Option {α // α ≠ α₀}) → ν := fun a ↦ a.elim y (·.elim (pos α₀) (fun α ↦ pos α.1))
  have hf : Function.Injective f := by
    rintro (_ | _ | a) (_ | _ | b) hab <;> simp only [f, Option.elim] at hab <;> grind [Function.Injective]
  have h1 := PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli f hf X h
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv h1
    (piOptionEquivProd.trans ((prodCongr (.refl _) piOptionEquivProd).trans
      ((prodAssoc _ _ _).symm.trans (prodCongr (prodComm _ _) (.refl _)))))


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
  have hx0 := I.selected_position_eq_source
  subst hx0
  have hHundredLeTime := sc.hundred_le_scale
  obtain ⟨w0, hw0⟩ := Fintype.exists_ne_of_one_lt_card (by
    rw [EncodedInteraction.residue_index_card_eq_prime_pow]
    exact one_lt_pow₀ p.1.P.2.one_lt (Nat.ne_zero_of_lt (ResidueDegreeFacts.one_le_residue_degree p))) EncodedInteraction.D.c₀
  have hu : p.1.ι (EncodedInteraction.D.ul w0) ≠ 0 := by
    intro h0
    have hTwist := EncodedInteraction.hE.1
    apply hw0
    rw [← EncodedInteraction.zero_representatives_eq]
    apply EncodedInteraction.E.inj
    dsimp only
    rw [hTwist, K.frob, K.frob, EncodedInteraction.E.zero_representative_eq, EncodedInteraction.residue_representatives_eq, h0, map_zero]
  have hDX := EncodedInteraction.hD.2.2.1
  have hDecompositionComponent := EncodedInteraction.hD.2.2.2.2.2.1
  have hUniformApproxWitness := EncodedInteraction.hE.2.2.1

  let Y := Function.update X (pos α₀) (EncodedInteraction.D.movedBoxCoordinate w0)
  let N α := coordinateModuli (pos α)
  let A α := Y (pos α)
  let D := EncodedInteraction.D
  have hU : IsLocallyUniform (fun o ↦ ((fun α : { α // α ≠ α₀ } ↦ A α o), D.shearProfileData.X o, D.Y o)) := by
    have h := SelectedTupleUniformity.uniform_pair_and_remaining_selected coordinateModuli I.positions_injective (α₀ := α₀)
      I.target_outside_selected_range X I.unitIntervalMeasure
    have e (α : {α // α ≠ α₀}) : A α = X (pos α) :=
      Function.update_of_ne (I.positions_injective.ne α.2) _ _
    simp only [e, D, ResidueSlopeData.Y, hDX, hDecompositionComponent]
    exact DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.prodComm _ _)
  have hm : A α₀ = w.translateBasisVariable 1 D.shearProfileData.X (fun o ↦ D.ul w0 * w.liftBasisVariable 1 D.Y o) := by
    simp [A, Y, D, ResidueSlopeData.movedBoxCoordinate]
  obtain ⟨r, hr⟩ := EncodedInteraction.exists_action_eq_shear_update w0
  have hus := EncodedInteraction.placed_realization_eq_context_section Y (by
    simp only [Y, ← hr]
    exact (PatchedFamilyEstimates.uniform_family_comp_injective _ _ I.positions_injective _ I.unitIntervalMeasure).renameDigits r)
  have hfo := (reduced_shear_pairing_le_error hH).choose_spec c hc cF w sc g comparisonBase σ p κ K α₀ N
    (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 (pos α)) I.selected_moduli_admissible A
    (coordinateModuli y) D.shearProfileData.X D.Y I.target_modulus_admissible (by exact_mod_cast I.ratio) hU (D.ul w0) hu (D.log_house_le w0) hm
  have hTheta0 : 0 ≤ 6 * EncodedInteraction.E.localProfileTolerance * √sc.T := by
    unfold ResidueSlopeData.localProfileTolerance
    have : 0 < sc.T := by linarith
    positivity
  obtain ⟨V₀, hOpenNeighborhood, hpr, hxn⟩ := EncodedInteraction.placed_shear_realizes_target_profile w0
  exact EncodedInteraction.E.infty_order_le_of_source_pairing w0 V₀ hOpenNeighborhood (by
    rw [EncodedInteraction.residue_representatives_eq]
    exact hpr) (EncodedInteraction.placedShearSection w0) hxn _ hTheta0 (by
    change conePairing (w.reduceFiltration p (EncodedInteraction.placedRealization.toRealCoordinates Y)) _ ≤ _
    rw [hus, hUniformApproxWitness, ← hDX]
    exact hfo) q hq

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

open Fintype Real in
/-- Provides a uniform threshold for the coordinate pairing comparison, either via Frobenius pullback or with equal Galois twists. -/
theorem exists_coordinate_bound (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) X x y lo hi pos α₀ lo' hi' (I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi'),
      (IsProfileDropAtAutomorphism (g := g) a x y 1 lo hi ∧ lo ≤ lo' ∧ inverseFrobeniusExponent p * hi ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p * lo / 2 ∧ hi' ≤ exp (-g.η) * lo * inverseFrobeniusExponent p) ∨
      (IsProfileDropAtAutomorphism (g := g) a x y σ lo hi ∧ hi ≤ exp (-g.η) * lo' ∧ hi' ≤ hi * inverseFrobeniusExponent p ∧ hi * inverseFrobeniusExponent p ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p * lo / 2) →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X))
               (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 (pos α))
                 fun α ↦ X (pos α))) ≤
        conePairing (w.reduceFiltration p (Λ.toRealCoordinates X))
          (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (Function.update pos α₀ y α)) (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 _)
            fun α ↦ X (Function.update pos α₀ y α))) + comparisonBase ^ (-30 : ℤ) := by
  obtain ⟨c1, hc1, H⟩ := FrobeniusComparisonConstruction.exists_comparison_data_of_source_aut hH
  refine ⟨max c1 (reduced_shear_pairing_le_error hH).choose, le_max_of_le_left hc1, ?_⟩
  intro c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X x y lo hi pos a0 lo' hi' I hW
  have hScalePowLeLo := I.half_scale_le_lower_endpoint
  have hEndpointsOrdered := I.lo_le
  have hhi := I.valuation_capacity_bound
  have hHundredLeTime := K.outer_scale_ge_hundred
  have hT0 := sc.hundred_le_scale
  have hExponentOrBudgetBound : 2 ≤ g.β := by
    have := (le_self_pow₀ (by linarith : 1 ≤ sc.T) (by omega : c ≠ 0)).trans K.scale_capacity_bound.1.2.2.2.1
    linarith
  obtain ⟨-, hQHeightPos, hLevelGadgetBounds, -⟩ := FrobeniusComparisonConstruction.shift_parameters_le_cube K
  have hInvScaleLeEta := K.eta
  have hEtaPos := g.log_step_pos
  have hLogarithmicWidthBound := g.log_step_le_one_fiftieth.trans (by norm_num : (1 : ℝ) / 50 ≤ 1)

  have hPositiveMultiplicity : 0 ≤ lo := by linarith
  have hEndpointUpperComparison : 2 ≤ lo := by linarith
  have hWeightNonnegative := zero_le_one.trans hQHeightPos
  have hShiftScaleLowerComparison : comparisonBase ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hStrictNondegeneracy : 0 ≤ g.β := by linarith
  have hFrobHiLeBetaCube : inverseFrobeniusExponent p * hi ≤ g.β * comparisonBase ^ 3 := by
    nlinarith
  set tripleWindowVariable : ℝ≥0 := lo.toNNReal
  have hLocalRealizationWitness := coe_toNNReal _ hPositiveMultiplicity
  set HI : ℝ≥0 := (inverseFrobeniusExponent p * hi).toNNReal
  have hHI := coe_toNNReal (inverseFrobeniusExponent p * hi) (mul_nonneg hWeightNonnegative (by linarith))
  have hHI1 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hHI]
    bound
  have hHI3 := hHI.trans_le hFrobHiLeBetaCube
  have hHI2 := hHI3.trans (mul_le_mul_of_nonneg_left hShiftScaleLowerComparison hStrictNondegeneracy)
  rcases hW with ⟨hSourceStepWindowData, hLowerSlopeSeparation, hq, hUpperEndpointDef⟩ | ⟨hSourceStepWindowData, hFrobSlopeSeparation, hUpperEndpointDef, hq⟩
  on_goal 1 =>
    obtain ⟨E, hSourceLowerEndpointEq, hSourceUpperEndpointEq, hTargetLowerEndpointEq, hTargetUpperEndpointEq⟩ :=
      have h := mul_le_of_le_one_left hPositiveMultiplicity (exp_le_one_iff.2 (neg_nonpos.2 hEtaPos.le))
      H c (by omega) cF hcF K I 1 (Or.inr rfl) hSourceStepWindowData ((le_mul_of_one_le_left (hPositiveMultiplicity.trans hEndpointsOrdered) hQHeightPos).trans hq) lo' (hScalePowLeLo.trans hLowerSlopeSeparation) le_rfl hLowerSlopeSeparation
        (hUpperEndpointDef.trans (mul_le_mul_of_nonneg_right (h.trans hLowerSlopeSeparation) hWeightNonnegative)) (hUpperEndpointDef.trans (mul_le_mul_of_nonneg_right (h.trans hEndpointsOrdered) hWeightNonnegative))
  on_goal 2 =>
    have he := le_mul_of_one_le_left (hPositiveMultiplicity.trans hEndpointsOrdered) (one_le_exp hEtaPos.le)
    have hE : exp g.η * hi ≤ lo' := by
      have := mul_le_mul_of_nonneg_left hFrobSlopeSeparation (exp_pos g.η).le
      rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
    obtain ⟨E, hSourceLowerEndpointEq, hSourceUpperEndpointEq, hTargetLowerEndpointEq, hTargetUpperEndpointEq⟩ :=
      H c (by omega) cF hcF K I σ (Or.inl rfl) hSourceStepWindowData ((le_mul_of_one_le_right (hPositiveMultiplicity.trans hEndpointsOrdered) hQHeightPos).trans hq) (exp g.η * hi) (hScalePowLeLo.trans (hEndpointsOrdered.trans he)) hE
        (hEndpointsOrdered.trans (he.trans hE)) (hUpperEndpointDef.trans (mul_le_mul_of_nonneg_right he hWeightNonnegative)) hUpperEndpointDef
  all_goals
    obtain ⟨S, hSD, hSE, hT, hxs, hus, hu'⟩ := E.to_shift_step_of_upper_bound (E.target_infty_order_le hH (by omega))
  all_goals
    have hFiniteProbeScaleLeBetaBaseSq : (tripleWindowVariable : ℝ) ≤ g.β * S.comparisonBase ^ 2 := by
      rw [hLocalRealizationWitness, hT]
      exact hEndpointsOrdered.trans hhi
    have hl : (tripleWindowVariable : ℝ) ≤ S.D.lo := by rw [hLocalRealizationWitness, hSD, hSourceLowerEndpointEq]
    have he : (tripleWindowVariable : ℝ) = S.E.shearProfileData.MatchesOrbitActivity := by
      rw [hLocalRealizationWitness, hSE, E.hE.2.1]
  all_goals
    have htotal : (HI : ℝ) ≤ Fintype.card E.C * tripleWindowVariable / 2 := by
      rw [hHI, hLocalRealizationWitness, E.residue_index_card_eq_prime_pow]
      simpa [mul_comm hi (inverseFrobeniusExponent p)] using hq
    have hEta := hT.symm ▸ hInvScaleLeEta
  on_goal 1 =>
    have hDTwistEq := hSD.symm ▸ E.hD.1
    have hQ : ∀ a : 𝓞 L, p.1.ι (S.E.shearProfileData.τ • a) ^ ((p.1.P : ℕ) ^ (liftedResidueDegree p - 1)) = p.1.ι a := by
      intro b
      rw [hSE, E.hE.1]
      exact (residue_eq_frob_pow_inverse p K.frob b).symm
    have hem := exp_le_one_iff.mpr (neg_nonpos.mpr hEtaPos.le)
    have hFortyNineFiftiethsLeDecay : 49 / 50 ≤ exp (-g.η) := by
      have := add_one_le_exp (-g.η)
      linarith [g.log_step_le_one_fiftieth]
    let ζ := S.iteratedFrobeniusSection
    have hw := S.slope_bounds_iterated_frobenius hDTwistEq hQ tripleWindowVariable hl hFiniteProbeScaleLeBetaBaseSq
      (by rw [hSD, hSourceUpperEndpointEq]; linarith)
    rw [hSD, hSourceUpperEndpointEq] at hw
    have hShiftUpper : exp (-g.η) * lo * inverseFrobeniusExponent p ≤ inverseFrobeniusExponent p * hi := by
      rw [mul_comm (inverseFrobeniusExponent p)]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hPositiveMultiplicity hem).trans hEndpointsOrdered) hWeightNonnegative
    have htargetLo : (tripleWindowVariable : ℝ) ≤ S.E.lo := by
      rwa [hLocalRealizationWitness, hSE, hTargetLowerEndpointEq]
    have htargetHi : S.E.hi ≤ HI := by
      rw [hHI, hSE, hTargetUpperEndpointEq]
      linarith
    have hswap := S.frobenius_pairing_le_reduced_add_error hDTwistEq hQ hEta hLogarithmicWidthBound
      (by rw [hSD, hSE, hTargetUpperEndpointEq, hSourceLowerEndpointEq]; simpa)
      (by
        rw [hSD, hSourceLowerEndpointEq]
        exact one_le_mul_of_one_le_of_one_le (by nlinarith only [hFortyNineFiftiethsLeDecay, hEndpointUpperComparison]) hQHeightPos)
      (by
        rw [hSD, hSourceLowerEndpointEq, hT]
        linarith)
    have hcomm := cone_pairing_comm (w.reduceFiltration p S.u') (S.Φ S.D.c₀)
  on_goal 2 =>
    have hTwist : S.E.shearProfileData.τ = S.D.shearProfileData.τ := by rw [hSD, hSE, E.hD.1, E.hE.1]
    have hPointwiseFormula := one_le_exp hEtaPos.le
    have hExpEtaLeScale : exp g.η ≤ comparisonBase :=
      (exp_le_exp.mpr hLogarithmicWidthBound).trans (by linarith [exp_one_lt_d9])
    let ζ := S.D.normalizedLocalDivisor
    have hw := S.slope_bounds_of_equal_twists hTwist tripleWindowVariable HI hl hFiniteProbeScaleLeBetaBaseSq hHI1
      (by
        rw [hHI, hSD, hSourceUpperEndpointEq]
        exact le_mul_of_one_le_left (by linarith) hQHeightPos) hHI2
    have htargetLo : (tripleWindowVariable : ℝ) ≤ S.E.lo := by
      rw [hLocalRealizationWitness, hSE, hTargetLowerEndpointEq]
      exact hEndpointsOrdered.trans (le_mul_of_one_le_left (by linarith) hPointwiseFormula)
    have htargetHi : S.E.hi ≤ HI := by
      rwa [hHI, hSE, hTargetUpperEndpointEq, mul_comm]
    have hcancel : exp (-g.η) * S.E.lo = hi := by
      rw [hSE, hTargetLowerEndpointEq, exp_neg, inv_mul_cancel_left₀ (exp_pos _).ne']
    have hswap := S.pairing_le_reduced_add_of_equal_twists hTwist hEta hLogarithmicWidthBound
      (by rw [hSD, hSourceUpperEndpointEq, hcancel]) (by rw [hcancel]; linarith)
      (by
        rw [hSE, hTargetLowerEndpointEq, hT]
        calc exp g.η * hi ≤ comparisonBase * (g.β * comparisonBase ^ 2) := by bound
          _ = g.β * comparisonBase ^ 3 := by ring)
    have hcomm := cone_pairing_comm S.D.normalizedLocalDivisor S.E.normalizedLocalDivisor
  all_goals
    have hSectionPairingComparison := S.base_placed_pairing_le_witness_pairing ζ tripleWindowVariable HI _ _ hw
      (by linarith) hFiniteProbeScaleLeBetaBaseSq he htargetLo hHI1 htargetHi hHI2 (hT.symm ▸ hHI3) htotal
    have h2 := twice_base_neg_pow_le_succ_zpow (comparisonBase := comparisonBase) (by linarith)
    have key : conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing (S.Φ S.D.c₀) (w.reduceFiltration p S.u') + comparisonBase ^ (-30 : ℤ) := by
      rw [hT] at hSectionPairingComparison hswap
      linarith
    simpa only [FrobeniusShiftStep.Φ, FrobeniusShiftStep.u, hxs, hus, hSD, hu', E.base_section_zero_eq_realization, E.placed_section_zero_eq_context, E.updated_section_eq_context_update] using key


theorem slotIndex_two_mul_add_one {κ : Type} {Ps : Finset (LiftedFiltration L)} {n : ℕ} (p : Ps) (a : κ) :
    (frobeniusStageIndex p (2 * n + 1) a : FrobeniusStageIndex κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [frobeniusStageIndex]
  aesop

/-- Telescoping bound F a ≤ F b + card κ * ε from single-coordinate update inequalities. -/
theorem le_add_card_mul_of_update_step {κ : Type} [Fintype κ] [DecidableEq κ] (F : Finset κ → ℝ) (ε : ℝ)
    (h : ∀ a S, a ∉ S → F S ≤ F (insert a S) + ε) :
    F ∅ ≤ F Finset.univ + Fintype.card κ * ε := by
  suffices ∀ S : Finset κ, F ∅ ≤ F S + S.card * ε by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have := h a S ha
    rw [Finset.card_insert_of_notMem ha]
    grind

/-- Derives P ^ (f - 1) * x ≤ P ^ f * y / 2 from 4 * x / P ≤ y and 1 ≤ f. -/
theorem pow_pred_mul_le_half {x y P : ℝ} {f : ℕ} (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  rw [show P ^ f = P ^ (f - 1) * P by rw [← pow_succ, Nat.sub_add_cancel hf]]
  nlinarith [(div_le_iff₀ hP).1 h, pow_nonneg hP.le (f - 1)]

namespace CoordinatePatching

theorem lift_cast_modular_sample (w : ShuktaAnalyticData L) {n n' : ℕ} (e : n = n') {A : DigitSampleSpace → modularBasisCoordinates w.D n}
    {B : DigitSampleSpace → modularBasisCoordinates w.D n'} (h : HEq A B) : w.liftBasisVariable 1 A = w.liftBasisVariable 1 B := by
  aesop

/-- Bounds the distance between reduced evaluations by accumulating the errors from individual modular coordinate replacements. -/
theorem dist_reductions_le_of_mixed_shifts (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.IsFrobeniusModulus (N α)) (hN' : ∀ α, K.IsFrobeniusModulus (N' α))
      (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N' α)) (extraModulus : κ → ℕ) [∀ α, NeZero (extraModulus α)]
      (Z : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (extraModulus α)), (∀ α, K.IsFrobeniusModulus (extraModulus α)) → (∀ α, extraModulus α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → IsLocallyUniform (fun o ↦ ((fun α ↦ patchModularSamples w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, IsLocallyUniform (fun o α ↦ patchModularSamples w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, uniformEventProb (fun o ↦ w.liftBasisVariable 1 (Y' α) o ≠ w.liftBasisVariable 1 (Y α) o + m * w.liftBasisVariable 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N' (K.projective_family_moduli_of_admissible hN') Y')) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N (K.projective_family_moduli_of_admissible hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c2, hc2⟩ := dist_reduced_frame_le_of_residue_zero hH
  refine ⟨c2, fun c hc cF w sc g comparisonBase σ p κ _ _ K N N' _ _ hN hN' Y Y' extraModulus _ Z hSlopeDivisionFormula hAuxModulusMulGammaLeTwice hSecondDigitUniform hUniformFrame m hm hLogHouseLeScaleSq hY ↦ ?_⟩
  let M := fun S ↦ patchModuli S N N'
  let V := fun S ↦ patchModularSamples w S Y Y'
  have hS (S : Finset κ) (α : κ) : K.IsFrobeniusModulus (M S α) := by
    dsimp [M, patchModuli]
    split_ifs <;> first | exact hN _ | exact hN' _
  let F (n : κ → ℕ) (hn : ∀ α, K.IsFrobeniusModulus (n α))
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (n α)) :=
    w.reduceFiltration p (K.U.projectiveFamilyBoxSum n (K.projective_family_moduli_of_admissible hn) X)
  let G S := F (M S) (hS S) (V S)
  have heval (S) (n : κ → ℕ) (hn) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (n α))
      (hm : ∀ α, M S α = n α) (hx : ∀ α, HEq (V S α) (X α)) : G S = F n hn X := by
    cases funext hm
    have h := funext fun α ↦ eq_of_heq (hx α)
    subst X
    rfl
  let ε := 2 * (4 * sc.T ^ (-9 : ℤ))
  have key := le_add_card_mul_of_update_step (fun S ↦ dist (G Finset.univ) (G S)) ε (by
      intro a S ha
      have hPrimaryStepRepresentation := hc2 c hc cF w sc g comparisonBase σ p κ K a (M S) (M (insert a S))
        (K.projective_family_moduli_of_admissible (hS S)) (K.projective_family_moduli_of_admissible (hS _)) (hS S) (hS _)
        (fun α hα ↦ by simp [M, patchModuli, hα]) (V S) (V (insert a S))
        (fun α hα ↦ by
          by_cases h : α ∈ S <;> simp [V, patchModularSamples, h, hα])
        (extraModulus a) (Z a) (hSlopeDivisionFormula a) (by simpa [M, patchModuli, ha] using hAuxModulusMulGammaLeTwice a) (hSecondDigitUniform S a ha) (hUniformFrame _) m hm hLogHouseLeScaleSq
        (by
          have h1 : w.liftBasisVariable 1 (V (insert a S) a) = w.liftBasisVariable 1 (Y' a) :=
            lift_cast_modular_sample w (by simp [M, patchModuli]) (by simp [V, patchModularSamples])
          have h2 : w.liftBasisVariable 1 (V S a) = w.liftBasisVariable 1 (Y a) :=
            lift_cast_modular_sample w (by simp [patchModuli, ha]) (by simp [V, patchModularSamples, ha])
          erw [h1, h2]
          exact hY a)

      exact (dist_triangle _ (G (insert a S)) _).trans (add_le_add_right hPrimaryStepRepresentation _))
  rw [dist_self, zero_add] at key
  rw [heval ∅ N hN Y (fun _ ↦ rfl) (by intro; simp [V, patchModularSamples]),
    heval Finset.univ N' hN' Y' (by intro; simp [M, patchModuli]) (by intro; simp [V, patchModularSamples])] at key
  exact key

end CoordinatePatching

open Fintype in
theorem terminal_stage_part_eq_zero (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError),
    ∀ X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun o γ ↦ X γ o) →
    ∀ (pos rankProfile : κ → ν), Function.Injective pos → Function.Injective rankProfile → (∀ α β, pos α ≠ rankProfile β) →
      (∀ α, Λ.part (rankProfile α) = 0) →
    ∀ s : ℕ, liftedRationalPrime p ∣ s → (∀ α, s ∣ coordinateModuli (pos α) ∧ s ∣ coordinateModuli (rankProfile α)) →
    ∀ (hpos : ∀ α, K.IsFrobeniusModulus (coordinateModuli (pos α))) (hft : ∀ α, K.IsFrobeniusModulus (coordinateModuli (rankProfile α))),
      (∀ α, K.IsFrobeniusModulus (coordinateModuli (pos α) / s)) → (∀ α, ((coordinateModuli (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * coordinateModuli (rankProfile α)) →
      (∀ α, (coordinateModuli (rankProfile α) : ℝ) * K.Γ ≤ coordinateModuli (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o))) → s ∣ ω →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (rankProfile α)) (K.projective_family_moduli_of_admissible hft) fun α ↦ X (rankProfile α))) ≤
        conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) fun α ↦ X (pos α)))
                 (w.reduceFiltration p (Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W))) +
          2 * card κ * (4 * sc.T ^ (-9 : ℤ)) * radialNorm (w.reduceFiltration p (Λ.toRealCoordinates X)) := by
  obtain ⟨c2, hc2⟩ := CoordinatePatching.dist_reductions_le_of_mixed_shifts hH
  refine ⟨c2, ?_⟩
  intro c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X hX pos rankProfile hSourcePositionsInjective hTargetPositionsInjective hdisj hVanishing s hPs
    hs hpos hft hIterationScaleProductBound hQuotientGapReal hTargetMulGammaLeSource ω _ W hInputSideIndep hShiftDivisorDvdOmega
  haveI : ∀ α, NeZero (coordinateModuli (pos α) / s) := fun α ↦ ⟨(hIterationScaleProductBound α).1⟩
  obtain ⟨X0, Z, hUniformInputExists, hMixedUniformWithNextQuotient, hSpliceConfigEq, hpr⟩ := CoordinatePatching.exists_uniform_shift_coupling w coordinateModuli X pos rankProfile hSourcePositionsInjective hTargetPositionsInjective hdisj s hs ω W hInputSideIndep hShiftDivisorDvdOmega
  let A := w.reduceFiltration p (Λ.toRealCoordinates X)
  let B := K.U.projectiveFamilyBoxSum _ (K.projective_family_moduli_of_admissible hft)
  let C := w.reduceFiltration p (B X0)
  let Y := CoordinatePatching.subtractAuxiliarySample w X pos W
  let D := w.reduceFiltration p (K.U.projectiveFamilyBoxSum _ (K.projective_family_moduli_of_admissible hpos) Y)
  let Q := w.reduceFiltration p (B fun α ↦ X (rankProfile α))
  have hconj : conePairing A Q = conePairing A C := by
    classical
    have hEachCoordinateUniform := (locally_uniform_pi_iff.1 hX).1
    let M γ := modularBasisCoordinates w.D (coordinateModuli γ)
    let e := Equiv.ofInjective rankProfile hTargetPositionsInjective
    let f := (Equiv.piEquivPiSubtypeProd (fun γ ↦ γ ∈ Set.range rankProfile) M).trans
      (((Equiv.piCongrLeft (fun γ ↦ M γ.1) e).symm.prodCongr (.refl _)).trans (Equiv.prodComm _ _))
    let e2 := (f.prodCongr (.refl (∀ α, M (rankProfile α)))).trans
      ⟨fun x ↦ ((x.1.1, x.2), x.1.2), fun x ↦ ((x.1.1, x.2), x.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    obtain ⟨k, hk, hk'⟩ := IsLocallyUniform.exists_rename_pair_of_same_law
      (DigitProbabilityLemmas.locally_uniform_comp_equiv hX f)
      (IsLocallyUniform.joint_uniform_fst (DigitProbabilityLemmas.locally_uniform_comp_equiv hUniformInputExists e2))
    have hPointwiseRewrite : k • Λ.toRealCoordinates X = Λ.toRealCoordinates X := by
      rw [ShearEquivariance.smul_weight_realization_eq Λ X (fun γ ↦ renameDigits k (X γ)) hEachCoordinateUniform k (fun γ ↦ rfl)]
      unfold ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates
      congr 1
      funext γ
      by_cases h : γ ∈ Set.range rankProfile
      · obtain ⟨α, rfl⟩ := h
        simp [hVanishing α]
      · exact congrArg (Λ.part γ) (funext fun o ↦ congrFun (congrFun hk o) ⟨γ, h⟩)
    have hActionOnSelectedEvaluation : k • B (fun α ↦ X (rankProfile α)) = B X0 := by
      simp only [B, ShuktaAnalyticData.ApproximateProjectivePairFamily.projectiveFamilyBoxSum]
      rw [smul_finset_box_fold]
      congr 1
      funext α
      rw [(K.U.projectivePairAtModulus α _ _ _).eqv k _ (hEachCoordinateUniform (rankProfile α))]
      exact congrArg _ (funext fun o ↦ congrFun (congrFun hk' o) α)
    dsimp only [A, C, Q]
    have red (y : w.W.M.F) : w.reduceFiltration p (k • y) = k • w.reduceFiltration p y :=
      NumberFieldLocalShuktaData.reduceFiltration_dist_eq _ _ k y
    rw [← pairing_smul_eq k, ← red, ← red, hPointwiseRewrite, hActionOnSelectedEvaluation]
  have hshift := CoordinatePatching.pairing_shift_eq_pairing_sub_shift K Λ X pos hSourcePositionsInjective hpos ω W hInputSideIndep
  have hQuotientGapNat := fun α ↦ by exact_mod_cast hQuotientGapReal α
  have hT := K.T_eq
  have hComparisonBaseGeHundred := K.outer_scale_ge_hundred
  have hInvBetaLeTolerance := K.scale_capacity_bound.1.1.2
  have hScalePowLeBeta := K.scale_capacity_bound.1.2.2.2.1
  have hT1 := sc.hundred_le_scale
  have hBeta := (one_le_pow₀ (by linarith)).trans hScalePowLeBeta
  have hd : (card w.D : ℝ) ≤ comparisonBase := K.prime_pow_basis_card_le_scale.trans' (by
    exact_mod_cast (Nat.lt_pow_self p.1.P.2.two_le (n := card w.D)).le)
  have hGamma := K.cube_scale_le_rounding_parameter
  have hB : 4 ≤ g.β * comparisonBase := by nlinarith
  have hTwistGamma : 4 * comparisonBase ≤ sc.τ * K.Γ := by
    have h : 4 * g.β * comparisonBase ≤ (g.β * comparisonBase) ^ 3 := by
      nlinarith [sq_nonneg (g.β * comparisonBase), mul_nonneg (sub_nonneg.2 hB) (sq_nonneg (g.β * comparisonBase))]
    calc 4 * comparisonBase = g.β⁻¹ * (4 * g.β * comparisonBase) := by field_simp
      _ ≤ sc.τ * K.Γ := mul_le_mul hInvBetaLeTolerance (h.trans hGamma) (by positivity) sc.mismatch_tolerance_pos.le
  have hTwist : ∀ α, card w.D * (coordinateModuli (rankProfile α) : ℝ) / coordinateModuli (pos α) ≤ sc.τ / 4 := by
    intro α
    rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos _))]
    have hn := Nat.cast_nonneg (α := ℝ) (coordinateModuli (rankProfile α))
    nlinarith only [mul_le_mul_of_nonneg_right hd hn, mul_le_mul_of_nonneg_right hTwistGamma hn,
      mul_le_mul_of_nonneg_left (hTargetMulGammaLeSource α) sc.mismatch_tolerance_pos.le]
  have hchain : dist D C ≤ card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a1⟩⟩
    · simp [D, C, B, ShuktaAnalyticData.ApproximateProjectivePairFamily.projectiveFamilyBoxSum]
    · refine hc2 c hc cF w sc g comparisonBase σ p κ K (fun α ↦ coordinateModuli (rankProfile α)) (fun α ↦ coordinateModuli (pos α)) hft hpos X0
        Y (fun α ↦ coordinateModuli (pos α) / s) Z hIterationScaleProductBound hQuotientGapNat hMixedUniformWithNextQuotient hSpliceConfigEq (s : 𝓞 L) ?_ ?_ fun α ↦ (hpr α).trans (hTwist α)
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (primeFieldAlgClosure p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow p.1.P.2.ne_zero
      · have hh : NumberField.house (((s : 𝓞 L) : L)) = s := by
          simpa using NumberField.house_intCast (K := L) (s : ℤ)
        rw [hh]
        have hs' : (s : ℝ) ≤ coordinateModuli (pos a1) :=
          Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos _) (hs a1).1)
        have hq : (1 : ℝ) ≤ coordinateModuli (pos a1) := by exact_mod_cast NeZero.pos (coordinateModuli (pos a1))
        have h := (Real.log_le_log (by positivity) (show 1 + (s : ℝ) ≤ 2 * coordinateModuli (pos a1) by linarith)).trans_eq
          (Real.log_mul (by norm_num) (by positivity))
        have hd : (1 : ℝ) ≤ card w.D := by exact_mod_cast w.card_basis_index_pos
        nlinarith [Real.log_nonneg hq, Real.log_two_lt_d9, (hpos a1).2.2,
          show comparisonBase ^ 2 ≤ sc.T ^ 2 by rw [hT, ← pow_mul]; bound]
  rw [hconj, hshift, cone_pairing_comm _ A]
  have hab := (abs_pairing_sub_le_norm_mul_dist A C D).trans
    (mul_le_mul_of_nonneg_left (dist_comm D C ▸ hchain) (radial_norm_nonneg A))
  nlinarith only [le_abs_self (conePairing A C - conePairing A D), hab]

open DigitProbabilityLemmas ThirtiethPowerBounds in
theorem LevelCardinalityBounds.card_mul_inv_T_pow_five_le (sc : DigitApproximationScales) {T₂ N E : ℝ} {k : ℕ} (h2 : T₂ = sc.T ^ 30) (hk : (k : ℝ) ≤ sc.T)
    (hE : E = (sc.n + 1) * k * (sc.T ^ 30)⁻¹ + 2 * k * (4 * T₂ ^ (-9 : ℤ)) * N) (hScalarNeZero : 0 ≤ N) (hN2 : N ^ 2 ≤ sc.T ^ 6) :
    sc.T * √(2 * E + T₂ ^ (-10 : ℤ)) + T₂ ^ (-10 : ℤ) + k * T₂ ^ (-4 : ℤ) ≤ sc.T ^ (-10 : ℤ) := by
  subst hE h2
  set T := sc.T
  have hT := sc.hundred_le_scale
  have ht : 0 < T := by linarith
  have hN : N ≤ T ^ 3 := by nlinarith [pow_nonneg ht.le 3]
  have z (a b : ℤ) (h : a < b) := zpow_le_div_hundred_of_succ_le hT (show a + 1 ≤ b by omega)
  have m (q : ℕ) (a : ℤ) : T ^ q * T ^ a = T ^ ((q : ℤ) + a) := by
    rw [zpow_add₀ ht.ne', zpow_natCast]
  have m1 (a : ℤ) : T * T ^ a = T ^ (1 + a) := by rw [zpow_add₀ ht.ne', zpow_one]
  simp only [zpow_thirtieth_power, Int.reduceMul]
  set E := ((sc.n : ℝ) + 1) * k * (T ^ 30)⁻¹ + 2 * k * (4 * T ^ (-270 : ℤ)) * N
  have he : E ≤ 2 * T ^ (-28 : ℤ) + 8 * T ^ (-266 : ℤ) := calc
    _ ≤ 2 * T * T * T ^ (-30 : ℤ) + 2 * T * (4 * T ^ (-270 : ℤ)) * T ^ 3 := by
      dsimp only [E]
      simp only [zpow_neg, zpow_ofNat]
      have hn : (sc.n : ℝ) + 1 ≤ 2 * T := by linarith [sc.cast_levels_le_scaleT]
      gcongr
    _ = _ := by
      rw [show 2 * T * T * T ^ (-30 : ℤ) = 2 * (T ^ 2 * T ^ (-30 : ℤ)) by ring,
        show 2 * T * (4 * T ^ (-270 : ℤ)) * T ^ 3 = 8 * (T ^ 4 * T ^ (-270 : ℤ)) by ring, m, m]
      rfl
  have hs : √(2 * E + T ^ (-300 : ℤ)) ≤ 3 * T ^ (-14 : ℤ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow]
    change _ ≤ 3 ^ 2 * (T ^ (-14 : ℤ)) ^ (2 : ℤ)
    rw [← zpow_mul]
    change _ ≤ 3 ^ 2 * T ^ (-28 : ℤ)
    linarith only [he, z (-266) (-28) (by decide), z (-300) (-28) (by decide),
      show 0 ≤ T ^ (-28 : ℤ) by positivity]
  have h4 := mul_le_mul_of_nonneg_left hs ht.le
  have h5 := mul_le_mul_of_nonneg_right hk (show 0 ≤ T ^ (-120 : ℤ) by positivity)
  rw [mul_left_comm T, m1] at h4
  rw [m1] at h5
  simp only [Int.reduceAdd] at h4 h5
  linarith only [h4, h5, z (-300) (-10) (by decide), z (-119) (-10) (by decide),
    z (-13) (-10) (by decide), show 0 ≤ T ^ (-10 : ℤ) by positivity]

theorem LevelWeightEstimates.defect_le_of_distance_drop (sc : DigitApproximationScales) {β m C N : ℝ} (hβ : sc.T ^ 10 ≤ β) (hm : m ≤ β * sc.T) (hC : C ≤ N) (h0 : 0 ≤ N) (h2 : N ^ 2 ≤ sc.T ^ 6) :
    m * sc.T ^ (-10 : ℤ) + 2 * C ≤ β / (4 * sc.T) := by
  set T := sc.T
  have hT := sc.hundred_le_scale
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have h3 : N ≤ T ^ 3 := by nlinarith [pow_nonneg hT0 3]
  have h4 : 16 * T ^ 4 ≤ T ^ 10 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 6, pow_nonneg hT0 4]
  have h8 : 8 * T ^ 2 ≤ T ^ 10 := by nlinarith
  have hA : m * T ^ (-10 : ℤ) ≤ β / (8 * T) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hB : 2 * C ≤ β / (8 * T) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact (add_le_add hA hB).trans_eq (by ring)

open Real in
/-- Auxiliary logarithmic bound 80 * log (β * T ^ 61) ≤ 200 * log (β * T) for T ≥ 100 and β ≥ T ^ 39. -/
theorem eighty_log_beta_mul_pow_le {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * log (β * T ^ 61) ≤ 200 * log (β * T) := by
  have hTargetNonzero : 0 < T := by linarith
  have hStrictNondegeneracy := lt_of_lt_of_le (by positivity) hβ
  have hSmallerPowerLeScale : 39 * log T ≤ log β := by
    have := log_le_log (by positivity) hβ
    simp_all
  rw [log_mul hStrictNondegeneracy.ne' (by positivity), log_mul hStrictNondegeneracy.ne' hTargetNonzero.ne', log_pow]
  grind

/-- Auxiliary inequality k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) when k, n ≤ T and T ≥ 100. -/
theorem mul_inv_pow_fifty_le_div_two_T {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (hIndexPos : 0 ≤ k) (hk : k ≤ T) (hCardNatPos : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have h0 : 0 < T := by linarith
  have h47 : 2 ≤ T ^ 47 := by linarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by decide : 47 ≠ 0)]
  calc
    _ ≤ T * (T * (β * (T ^ 50)⁻¹)) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h47 (mul_nonneg hβ (pow_nonneg h0.le 3))]


section

variable {w : ShuktaAnalyticData L} {c c2 cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tileEnd : κ → ℕ} {S : κ → StepBoxUnion g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate)} {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)] {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)} {V : ∀ α, DigitSampleSpace → Θ α} {Ps : Finset (LiftedFiltration L)}
  {s : κ → LiftedFiltration L → ℝ} (hyp : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (U : FrobeniusPairingData w c c2 cF sc g σ iA tileEnd S q J X V Ps)
  (hH : HasStepDigitPatternLifts L)
include hyp

open Classical Sum Real in
/-- The assembled Frobenius data give the local preliminary pairing estimates at the selected lifted place. -/
theorem frobenius_pairing_preparatory_bounds (p : LiftedFiltration L) :
    letI := U.lv.stageModulusNeZero
    frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p X fun α ↦ (s α p).toNNReal)) +
        ∑ α, s α p * log (Fintype.card (Θ α)) := by
  let lv := U.lv
  letI := lv.stageModulusNeZero
  have hJ := lv.extended_samples_uniform_with_side
  obtain ⟨hU, hV, hWV⟩ := locally_uniform_pair_iff.1 hJ
  have hΛ := realization_admissible lv.Λ hU
  let E α := reduceModularSample p (X α)
  have hE α : IsDeterminedBy (E α) (fun o γ ↦ lv.extendedSamples γ o) := fun o o' e ↦
    congrArg (fun x ↦ reduceModularSample p (fun _ ↦ x) o)
      (by simpa only [lv.extended_samples_inl_eq] using! congrFun e (inl α))
  have hI :=
    jointly_indep_comp (locally_uniform_pi_iff.1 hyp.unitIntervalMeasure).2
      fun _ x ↦ (reduceModularSample p (fun _ ↦ x.1) default, x.2)
  let W₁ o γ := lv.extendedSamples γ o
  let Λ := lv.Λ.toRealCoordinates lv.extendedSamples
  let m α := (s α p).toNNReal
  let P {Δ : Type} := kernelPartitionFiltration w.W (Γ := Δ)
  let v := w.toPlaceEmbedding p
  let b y z := v.b y (v.centeredFiltrationLift z)
  let z := spliceConfig w.W (fun α ↦ commonRefinement (E α) (V α)) m
  let cost := ∑ α, (m α : ℝ) * Real.log (Fintype.card (Θ α))
  suffices H : b (Λ ⊞₂ P (fun o α ↦ V α o)) z ≤ b Λ (spliceConfig w.W E m) + cost by
    unfold frobeniusLocalPairing residueSampleSplice
    rw [← lv.realization_eq_original_box_correction]
    simpa only [cost, m, coe_toNNReal _ (hyp.weights _ _).1] using! H
  classical
  let h := w.toNumberFieldLocalShuktaData
  obtain ⟨hVU, hVI⟩ := locally_uniform_pi_iff.1 hV
  have hVf (α : κ) : IsDeterminedBy (V α) (fun o α ↦ V α o) := fun _ _ e ↦ congrFun e α
  have hi (α : κ) := hWV.mono (hE α) (hVf α)
  refine le_trans (b := b Λ z + _) ?_ (add_le_add ?_ le_rfl)
  · haveI := h.toExt.extended_filtered_system_is_dense
    obtain ⟨B, hB, hOff⟩ := hV.exists_lift_of_slice_tuple_mem_up hWV.symm
    let t := B.top w.W
    let u := B.negateInput w.W
    have ht : t = P (fun o α ↦ V α o) := hB.top
    have opp := DigitBlock.opposite_pairs (W := w.W) B
    have ft : IsFiniteSupportFiltrationImage h t := ht ▸ finite_support_image_of_local_expansion hB.localExpansion
    have fu := finite_support_image_negate_input (h := h) B
    have hu0 := fu.slope_moment_zero
    have hΛ' : ValuedFiltration.IsSplitAlongFiltration t u Λ :=
      DigitBlock.compatible_of_generated_away_block (hΛ.2.complCoordPartition hOff)
    have hab := centered_box_lift_comparison v (x := Λ ⊞₂ t)
      (by simp [ValuedFiltration.slope_moment_box_add, Λ, hΛ.1.slopeMoment, ft.slope_moment_zero]) hu0 ft.slope_moment_zero opp.symm
      (fu.centered_lifts_opposite_of_finite_support (isometric_place_embedding_on_partitions h) p ft)
      (opp.to_param_constraints (opp.is_split_along_box hΛ' opp.is_split_along_opposite_left)).symm
      (GaussianPlaceApproximation.embedded_matrix_degree_defect_zero v z)
    rw [opp.box_box_opposite_cancel hΛ'] at hab
    have hb : conePairing u z ≤ b u z := sub_nonneg.1
      (reduction_rank_gain_nonneg v hu0 (SpliceCentering.splice_config_mean_eq_zero w.W hI.1 m))
    have hcost : -cost ≤ conePairing u z := by
      refine le_trans ?_ (DigitFiltrations.pairing_finset_box_fold u Finset.univ _)
      simp_rw [cost, ← Finset.sum_neg_distrib, cone_pairing_smul_right, ← mul_neg]
      gcongr with α
      change -Real.log _ ≤ conePairing u (kernelPartitionFiltration w.W (commonRefinement (E α) (V α)))
      rw [(partition_joint_eq_box_of_indep (W := w.W) (hi α)).1]
      have hzero := pairing_block_away_eq_zero (B.replication_bound (W := w.W)).2 B.finitely_supported_top.2
        (((partitionFiltration_fixed_by_stabilizer (hi α).1).mono (hE α)).complCoordPartition hOff)
      have hp := opp.pairing_opposite_eq_neg (DigitBlock.compatible_of_block_supported
        (((partitionFiltration_fixed_by_stabilizer (W := w.W) (hVU α).1).mono (hVf α)).on hB.ge))
      rw [cone_pairing_comm _ t, cone_pairing_comm _ u, ht] at hp
      simp only [P, pairing_partition_of_factors_through hV.1 (hVf α), (hVU α).H] at hp
      linarith only [pairing_sum_le_pairing_box u (P (E α)) (P (V α)), hzero, hp]
    rw [← ht]
    dsimp only [b] at *
    linarith only [hcost, hab, hb]
  · have hr := (isBoxSubcone_replicationBound_fixed (h := h) W₁).finsetBoxFold (s := Finset.univ)
      fun α _ ↦ smul_partFiltration2_mem_fixed_cone hWV.1 (hE α) (m α)
    dsimp only [b]
    rw [show z = _ from splice_joint_eq_box_of_indep (h := h) E V hI hi m, cone_box_comm]
    simpa [finset_box_sum_const_zero, spliceConfig] using
      placePairing_finsetBox_partition_le (h := h) (isometric_place_embedding_on_partitions h) p hVI hWV.symm
      (r := spliceConfig w.W E m) hr.2 hr.1 hΛ.1 (V := fun _ ↦ W₁) (v := fun _ ↦ 0)
      (fun α ↦ (isBoxSubcone_replicationBound_fixed (h := h) (V α)).zero)
      (fun _ ↦ (fixed_over_variable_is_closed_cone _).1.zero) hVU
      (fun α ↦ (indep_coordinate_digits_of_ne hJ.swap α).mono
        (fun _ _ e ↦ e) (fun _ _ e ↦ congrArg (fun x ↦ (x.2, x)) e))
      (fun _ _ _ e ↦ e) (fun _ ↦ hΛ.2.mono fun _ _ ↦ congrArg Prod.fst) m

/-- The tower hypotheses bound the basis size and its controlling parameter and ensure that the integral scale is at least one. -/
theorem capacity_basis_and_scale_bounds :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  have hd := w.card_basis_index_le_field_constant
  have hC := w.uniform_field_degree_estimates.hundred
  have hT := hyp.scale_capacity_bound.2.2.2
  have h1 : (1 : ℝ) ≤ w.fieldConstant := by linarith
  refine ⟨(one_le_pow₀ (by linarith [sc.hundred_le_scale])).trans hyp.scale_capacity_bound.1.2.2.2.1,
    hd.trans ((le_self_pow₀ h1 (by decide)).trans hT), ?_⟩
  linarith [mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2) (hC.trans (le_self_pow₀ h1 (by decide : 8 ≠ 0))) (by norm_num) (by positivity)]

open Classical Finset in
/-- The tower index type has at most the fourth power of the scale elements and the realization has squared norm at most its sixth power. -/
theorem tower_bounds : letI := U.lv.stageModulusNeZero;
      (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ^ 2 ≤ sc.T ^ 6 := by
  letI := U.lv.stageModulusNeZero
  have hU := U.lv.extended_samples_uniform_with_side.joint_uniform_fst
  refine ⟨hyp.card_a2.trans (half_le_self (by positivity)), ?_⟩
  rw [(IsFiniteStepPresentation.GradedSubspaceFamily.realization_split_norm_sq_eq _ _ hU).2.2.2]
  refine (sum_le_card_nsmul _ _ (sc.T ^ 2) fun γ _ ↦ ?_).trans ?_
  · have hyp' := U.lv.Λ.radial_norm_sq_eq_weighted_rank_sum γ _ ((locally_uniform_pi_iff.1 hU).1 γ)
    rw [U.inner.1.2.1, U.inner.1.2.2.2.1] at hyp'
    exact hyp'.trans (component_rank_budget w sc hyp.scale_capacity_bound.2.2.2)
  · rw [card_univ, nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hyp.card_a2 (sq_nonneg sc.T)]

open Nat Fintype in
/-- The auxiliary prime-power modulus times the basis size fits the per-coordinate probability budget. -/
theorem tower_aux_small (hc : 20 ≤ c) p (hp : p ∈ Ps) α :
      (card w.D : ℝ) * (successorBlockModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  obtain ⟨hBeta, hdT, -⟩ := capacity_basis_and_scale_bounds hyp
  obtain ⟨-, -, ⟨-, hTau, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (card w.D : ℝ)
  have hT := sc.hundred_le_scale
  have hBeta0 := g.base_scale_pos
  set B : ℝ := g.β * sc.T
  have hTB := le_mul_of_one_le_left (by linarith) hBeta
  have hBetaB := le_mul_of_one_le_right hBeta0.le (by linarith)
  obtain ⟨_, _, _, hG4, hG⟩ := TowerStageArithmetic.tower_modulus_base_bounds
    (U.ctx p hp) hBeta (U.context_rounding_parameter_eq p hp)
  set G := ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) with hGamma
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(GridLiftEstimates.prime_scale_and_order_bounds sc).1])
  have := Nat.mul_le_mul_right (n + 1) hc
  have hB5 : 5 ≤ B := by linarith
  have hCoeff : 4 * d * g.β + 1 ≤ B ^ 3 := by
    have hyp : d * g.β ≤ B ^ 2 := by
      rw [pow_two]
      gcongr
      exact hdT.trans hTB
    nlinarith [mul_le_mul_of_nonneg_right hB5 (sq_nonneg B)]
  have hcap (i : ℕ) (hi : 4 * i + 3 ≤ c * (n + 1)) :
      (4 * d * g.β + 1) * (G : ℝ) ^ i ≤ q α := by
    calc _ ≤ B ^ 3 * (B ^ 4) ^ i := by gcongr
      _ = B ^ (4 * i + 3) := by rw [← pow_mul, pow_add, mul_comm]
      _ ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ (by linarith) hi
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hY).trans (hyp.side α)
  have hTauBeta := (inv_le_iff_one_le_mul₀ hBeta0).1 hTau
  have finish {k M : ℝ} (hk : 0 ≤ k) (hkM : 4 * d * g.β * k ≤ M) :
      d * k ≤ U.sc₂.τ * M / 4 := by
    linarith [mul_le_mul_of_nonneg_left hTauBeta (show 0 ≤ d * k by positivity),
      mul_le_mul_of_nonneg_left hkM ((inv_nonneg.mpr hBeta0.le).trans hTau)]
  refine ⟨?_, ?_⟩
  · rw [TowerStageArithmetic.stage_modulus_eq_of_positive_index g sc.T sc.n q ⟨p, hp⟩ α sc.one_le_digit_depth (by omega)]
    have hb := (rounded_modulus_scaled_bounds (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) n (q α) n).2
    simp only [roundingBlockSize, cast_pow, ← pow_add] at hb
    rw [← hGamma, show n + 3 + n = 2 * n + 3 by omega] at hb
    simp only [successorBlockModulus, roundingBlockSize, cast_pow, ← pow_succ, ← hGamma, ← hn]
    refine finish (by positivity) (le_of_mul_le_mul_right (a := (G : ℝ) ^ n) ?_ (by positivity))
    rw [mul_assoc, ← pow_add, show n + 3 + 1 + n = 2 * n + 4 by omega]
    linarith only [hb, hcap (2 * n + 4) (by omega),
      pow_le_pow_right₀ hG1 (show 2 * n + 3 ≤ 2 * n + 4 by omega)]
  · rw [U.context_rounding_parameter_eq p hp, ← hGamma]
    have hbnd := hcap 1 (by omega)
    simp only [pow_one] at hbnd
    exact finish (by linarith) (by linarith)

open Sum in
/-- Each positive tower-stage modulus satisfies the strong local admissibility condition. -/
theorem tower_strong (hc : 30 * (cF + 1) + 40 ≤ c) p (hp : p ∈ Ps) α (j : Fin (2 * sc.n + 1)) :
    (U.ctx p hp).IsStrongFrobeniusModulus (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (inr (⟨p, hp⟩, α, j))) := by
  have hb := (capacity_basis_and_scale_bounds hyp).1
  let K := U.ctx p hp
  obtain ⟨-, -, hT, hG, hg⟩ := TowerStageArithmetic.tower_modulus_base_bounds K hb (U.context_rounding_parameter_eq p hp)
  obtain ⟨h0, -, hl⟩ := (U.stage_profiles_admissible p hp).2 (inr (⟨p, hp⟩, α, j))
  obtain ⟨-, hn, hY, hTe, -⟩ := K.projective_scale_parameters_eq
  obtain ⟨⟨-, hn2, -, hy, ht⟩, -⟩ := U.inner
  refine ⟨h0, ?_, ?_, hl⟩ <;>
    simp only [U.context_rounding_parameter_eq p hp, frobeniusStageModulus, Sum.elim_inr]
  · unfold roundedStageModulus roundingBlockSize
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · rw [hn, hY, hTe, hn2, hy, ht, Real.rpow_natCast]
    let B := g.β * sc.T
    have hB := hT.trans (le_mul_of_one_le_left (by linarith) hb)
    have hY1 : 1 ≤ sc.Y := by linarith [sc.seven_le_upperY]
    refine required_a2 (j := j.val + 1) hB (one_le_pow₀ hY1) (by exact_mod_cast hg) hG
      (by omega) hc ?_ (hyp.side α) ?_
    · have hf : (g.β * sc.T ^ 30) ^ cF ≤ B ^ (30 * cF) := by
        rw [pow_mul]
        apply pow_le_pow_left₀ (by positivity)
        dsimp [B]
        rw [mul_pow]
        gcongr
        exact le_self_pow₀ hb (by decide)
      calc
        _ ≤ sc.Y ^ sc.n * B ^ (30 * cF) * (B ^ 4) ^ 4 := by gcongr; exact hf
        _ = sc.Y ^ sc.n * B ^ (30 * cF + 16) := by rw [← pow_mul, mul_assoc, ← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
    · simpa only [roundingBlockSize, Nat.cast_pow] using
        (rounded_modulus_scaled_bounds (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n (q α) (j.val + 1)).2

/-- Successive tower moduli satisfy the required separation bound at each selected place. -/
theorem tower_gap p (hp : p ∈ Ps) α j (hj : j ≤ 2 * sc.n) :
    frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ j α) := by
  have hs i := TowerStageArithmetic.stage_modulus_eq_of_positive_index (j := i) g sc.T sc.n q ⟨p, hp⟩ α
  rw [U.context_rounding_parameter_eq p hp, hs (j + 1) (by omega) (by omega)]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simpa [frobeniusStageIndex, frobeniusStageModulus] using (rounded_modulus_scaled_bounds (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n (q α) 1).1
  · rw [hs j h1 (by omega)]
    exact rounded_modulus_succ_mul_le _ _ _ _ _

/-- The initial and terminal tower moduli satisfy the endpoint comparison estimates. -/
theorem tower_endpoints (hc : 30 * (cF + 1) + 40 ≤ c) p (hp : p ∈ Ps) α :
        let s₀ := roundingBlockSize (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n
        let ω := successorBlockModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n
        let middleStageModulusReal := frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ sc.n α)
        let Nf := frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ (2 * sc.n + 1) α)
        liftedRationalPrime p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ middleStageModulusReal ∧ s₀ ∣ Nf ∧ (U.ctx p hp).IsFrobeniusModulus middleStageModulusReal ∧ (U.ctx p hp).IsFrobeniusModulus Nf ∧
          (U.ctx p hp).IsFrobeniusModulus (middleStageModulusReal / s₀) ∧ middleStageModulusReal / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ middleStageModulusReal := by
  dsimp only
  let K := U.ctx p hp
  let P := liftedRationalPrime p
  let x := frobeniusRoundingThreshold g sc.T
  let n := sc.n
  let j := 2 * n + 1
  let r := ceilingPrimePower P x
  let B := roundingBlockSize P x n
  let stage := roundedStageModulus P x n (q α)
  let quotient := fun i ↦ q α / (B * r ^ i)
  have hstage (i : ℕ) : stage i = B * quotient i := rfl
  have hn := sc.one_le_digit_depth
  obtain ⟨hp2, hx, -, -, hr⟩ := TowerStageArithmetic.tower_modulus_base_bounds K
    (capacity_basis_and_scale_bounds hyp).1 (U.context_rounding_parameter_eq p hp)
  have hB : 0 < B := pow_pos hr _
  have hStrong := tower_strong hyp U hc p hp α ⟨2 * n, by omega⟩
  change K.IsStrongFrobeniusModulus (stage j) at hStrong
  have hFp := K.modulus_admissible_of_strong hStrong
  obtain ⟨hf0, -, hcap, -⟩ := hStrong
  rw [U.context_rounding_parameter_eq p hp] at hcap
  have hq : 0 < quotient j := by
    simpa [hstage, hB.ne', Nat.pos_iff_ne_zero] using hf0
  have hb : B * r ^ n * r ^ (n + 1) = B * r ^ j := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have hratio := TowerStageArithmetic.tower_trimmed_modulus_bounds (d := B * r ^ n)
    (pow_pos hr (n + 1)) (show 0 < q α / (B * r ^ n * r ^ (n + 1)) by rwa [hb])
  rw [hb] at hratio
  have hscale : (r ^ (n + 1) * quotient j) * r ^ 2 = stage j := by
    rw [hstage, mul_right_comm, ← pow_add]
    rfl

  have hs i := TowerStageArithmetic.stage_modulus_eq_of_positive_index (j := i) g sc.T n q ⟨p, hp⟩ α
  have hSp := (U.stage_profiles_admissible p hp).2 (frobeniusStageIndex ⟨p, hp⟩ n α)
  rw [hs n hn (by omega)] at hSp ⊢
  rw [hs j (by omega) le_rfl,
    U.context_rounding_parameter_eq p hp,
    show stage n / B = quotient n by rw [hstage, Nat.mul_div_cancel_left _ hB]]
  obtain ⟨hd, ho, hrd⟩ := rounded_moduli_divisibility P x n (q α) n
  refine ⟨(ceiling_prime_power_bounds hp2 hx).2.2.trans hrd, ho, hd,
    (rounded_moduli_divisibility P x n (q α) j).1, hSp, hFp, ?_, ?_, ?_⟩
  · have hnq := (Nat.mul_pos (pow_pos hr (n + 1)) hq).trans_le hratio.1
    refine ⟨hnq.ne', ?_, ?_⟩
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hle : (stage j : ℝ) ≤ (quotient n : ℝ) * (r : ℝ) ^ 2 := by
        exact_mod_cast (hscale.ge.trans (Nat.mul_le_mul_right _ hratio.1))
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (r : ℝ) ^ 2)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 2 ≤ 4)) ?_).trans (hcap.trans hle)
      have := K.projectiveScale.seven_le_upperY
      have := K.projectiveScale.hundred_le_scale
      have := g.base_scale_pos
      positivity
    · exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hnq)
        (by exact_mod_cast Nat.le_mul_of_pos_left (quotient n) hB)) (Nat.cast_nonneg _)).trans hSp.2.2
  · calc quotient n * r ≤ 2 * (r ^ (n + 1) * quotient j) * r ^ 2 :=
          Nat.mul_le_mul hratio.2 (by simpa using Nat.pow_le_pow_right hr (by decide : 1 ≤ 2))
      _ = 2 * stage j := by rw [mul_assoc, hscale]
  · refine (rounded_modulus_succ_mul_le P x n (q α) (2 * n)).trans ?_
    change B * quotient (2 * n) ≤ B * quotient n
    dsimp [quotient]
    gcongr
    omega

open TowerStageArithmetic in
/-- For a nontrivial automorphism, the tower profiles satisfy the step-window conditions along the stages. -/
theorem tower_windows p (hp : p ∈ Ps) (hSigma : σ ≠ 1) α :
        (∀ j < sc.n, IsProfileDropAtAutomorphism (g := extendScaleGrid g sc.T) (frobeniusStageProfile g σ sc.n iA tileEnd S)
          (frobeniusStageIndex ⟨p, hp⟩ j α) (frobeniusStageIndex ⟨p, hp⟩ (j + 1) α) σ g.β (scaledGridLevel g (shearSplitIndex g (iA α) (liftedRationalPrime p)))) ∧
        IsProfileDropAtAutomorphism (g := extendScaleGrid g sc.T) (frobeniusStageProfile g σ sc.n iA tileEnd S)
          (frobeniusStageIndex ⟨p, hp⟩ sc.n α) (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 1) α) 1 (scaledGridLevel g (iA α)) (scaledGridLevel g (tileEnd α)) ∧
        ∀ r < sc.n, IsProfileDropAtAutomorphism (g := extendScaleGrid g sc.T) (frobeniusStageProfile g σ sc.n iA tileEnd S)
          (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 1 + r) α) (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (scaledGridLevel g (shearSplitIndex g (iA α) (liftedRationalPrime p))) (scaledGridLevel g (iA α)) := by
  let f := shearSplitIndex g (iA α) (liftedRationalPrime p)
  refine ⟨fun j hj ↦ ?_, ?_, fun r hr ↦ ?_⟩ <;>
    refine rescaled_step_window_of_stage_profiles hSigma (by omega) (by omega) ?_
  · exact shear_path_low_step_drop g hSigma sc.n (iA α) (tileEnd α) f (S α) hj
  · exact shear_path_anchor_step_drop g hSigma sc.n (iA α) (tileEnd α) f (S α) (hyp.depth α)
  · exact shear_path_high_step_drop g hSigma sc.n (iA α) (tileEnd α) f (S α) (hyp.below α) hr

open Classical Real FrobeniusPairingComparison Sum in
/-- For the identity automorphism, the place pairing bound holds for the prescribed weight family. -/
theorem identity_place_pairing_bound (hc2 : (exists_tensor_power_slice_ge hH).choose ≤ c2) (hcF : c2 ≤ cF) (hc : 20 ≤ c) (hsig : σ = 1) p (hp : p ∈ Ps) :
    frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤ frobeniusPairingError sc g iA Θ s p := by
  letI := U.lv.stageModulusNeZero
  have hT := sc.hundred_le_scale
  let T := sc.T
  let b0 := g.β
  have h1 : (1 : ℝ) ≤ T := by linarith
  have hb := g.base_scale_pos
  have hb' : T ^ 10 ≤ b0 := (pow_le_pow_right₀ h1 (by omega)).trans hyp.scale_capacity_bound.1.2.2.2.1
  have hE : T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [U.inner.1.2.2.2.2, two_mul, zpow_neg, zpow_ofNat, ← pow_mul]
    refine add_le_add ?_ $ inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))
    rw [mul_comm, ← le_div_iff₀ (by positivity), sqrt_le_left (by positivity), div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have : b0 * T * (2 * (T ^ 3)⁻¹) + 2 * T ^ 3 ≤ b0 / T := by
    field_simp
    nlinarith [pow_le_pow_right₀ h1 (show 5 ≤ 10 by decide)]
  have hX := (locally_uniform_pi_iff (E := fun α o ↦ (X α o, V α o))).1 hyp.unitIntervalMeasure
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = g.β * sc.T := ⟨⟨_, by positivity⟩, rfl⟩
  have hm0 := ne_of_gt $ NNReal.coe_pos.1 (by rw [hm]
                                              positivity)
  have hst : (fun α ↦ (s α p).toNNReal) = m • fun α ↦ (s α p).toNNReal / m := funext fun α ↦ (mul_div_cancel₀ _ hm0).symm
  set K := U.ctx p hp
  have hReindexedProfileFormula := U.stage_profiles_admissible p hp
  have hSeqDefectEq := (locally_uniform_pair_iff.1 U.lv.extended_samples_uniform_with_side).1
  obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
  haveI : NeZero K.Γ := ⟨by rw [hk]
                            exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E₀, hE₀, hI₀⟩ := exists_uniform_indep_of_local (κ → modularBasisCoordinates w.D K.Γ) hSeqDefectEq.1
  have hL := (exists_tensor_power_slice_ge hH).choose_spec.2 c2 hc2 cF hcF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ K (FrobeniusStageIndex κ Ps sc.n)
    (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) _ U.lv.Λ le_rfl hReindexedProfileFormula (tower_bounds hyp U).1 U.lv.extendedSamples hSeqDefectEq (tower_bounds hyp U).2
    inl inl_injective (K.projective_family_moduli_of_admissible fun α ↦ hReindexedProfileFormula.2 (inl α)) K.Γ (fun α o ↦ E₀ o α) (locally_uniform_pair_iff.2 ⟨hSeqDefectEq, hE₀, hI₀.symm⟩) (hk ▸ dvd_pow_self _ fun h0 ↦ by
    have h := K.cube_scale_le_rounding_parameter
    rw [hk, h0, pow_zero, Nat.cast_one] at h
    have := (CoordinateContraction.scale_and_basis_bounds_of_context K).1
    have := K.outer_scale_ge_hundred
    linarith [one_lt_pow₀ (by nlinarith : (1 : ℝ) < (extendScaleGrid g sc.T).β * sc.T) (by norm_num : 3 ≠ 0)]) (fun α ↦ (tower_aux_small hyp U hc p hp α).2) 0 (Or.inl rfl) (fun α ↦ (s α p).toNNReal / m) (fun α ↦
    div_le_one_of_le₀ (toNNReal_le_iff_le_coe.2 (hm ▸ (hyp.weights α p).2)) (by positivity)) 0 0 le_rfl (by simp) (by simp)
  simp only [sub_zero, mul_zero, zero_add] at hL
  have hE' : ∀ t, fiberResidueSplice w p U.lv.extendedSamples Sum.inl t = spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (X α)) t :=
    fun t ↦ congrArg (spliceConfig (w.A.res p.1.P) · t) (funext fun α ↦ by rw [U.lv.extended_samples_inl_eq]
                                                                           rfl)
  rw [hE', residue_quotient_card_eq_prime p fun a ↦ by simpa [hsig] using (hyp.natPrimeFactorSet p hp).1 a] at hL
  have hsum : (m : ℝ) * ∑ α, (((s α p).toNNReal / m : ℝ≥0) : ℝ) * log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [← mul_assoc, ← NNReal.coe_mul, mul_div_cancel₀ _ hm0, coe_toNNReal _ (hyp.weights α p).1]
  have hy : radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples).centerBySlopeMoment ≤ sc.T ^ 3 :=
    (ValuedFiltration.centered_norm_le_norm (RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass) _).trans
      (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith [(tower_bounds hyp U).2]))
  simp [frobeniusPairingError, mul_add, Finset.sum_add_distrib]
  have hZ : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * log (g.β * sc.T) * g.β * exp (iA α * g.η) / (p.1.P : ℕ)) :=
    Finset.sum_nonneg fun α _ ↦ by
      have := (hyp.weights α p).1
      have := g.log_step_pos
      have := log_nonneg $ one_le_mul_of_one_le_of_one_le ((one_le_pow₀ h1).trans hb') h1
      positivity
  rw [Finset.sum_add_distrib] at hZ
  linarith [frobenius_pairing_preparatory_bounds hyp U p,
    local_residue_splice_pairing_upper w p X (locally_uniform_pi_iff.2 ⟨fun α ↦ (hX.1 α).joint_uniform_fst,
      jointly_indep_comp hX.2 fun α x ↦ x.1⟩) (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) _ _ _ hst,
    mul_le_mul_of_nonneg_left hL m.coe_nonneg, mul_le_mul hm.le hE (by positivity) (by positivity)]

open Classical in
/-- For a nontrivial automorphism, the place pairing bound follows by comparison through the coordinate tower. -/
theorem nontrivial_place_pairing_bound (hc2 : (limitComparison hH).choose ≤ c2) (hcF : c2 ≤ cF) (hc : 30 * (cF + 1) + 40 ≤ c) (hsig : σ ≠ 1) p (hp : p ∈ Ps) :
    letI := U.lv.stageModulusNeZero;
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
          ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ 0 α)) fun α ↦ (s α p).toNNReal)) ≤
        (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
          ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ sc.n α)) fun α ↦ (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * scaledGridLevel g (iA α) / (liftedRationalPrime p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨h1000, hL⟩ := (limitComparison hH).choose_spec
  letI := U.lv.stageModulusNeZero
  have hT := (U.ctx p hp).outer_scale_ge_hundred
  have hb := g.base_scale_pos
  let P : Ps := by bound
  let st : κ → ℝ≥0 := fun α ↦ (s α p).toNNReal
  let F : (κ → FrobeniusStageIndex κ Ps sc.n) → ℝ := fun pos ↦
    (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) (localResidueSplicePoint w p U.lv.extendedSamples pos st)
  let E := fun a ↦ 5 * scaledGridLevel g (iA a) / (liftedRationalPrime p : ℝ)
  let Q : κ → ℝ := fun α ↦ 16 * Real.log (g.β * sc.T ^ 61) * (E α) +
    g.β * (sc.T ^ 50)⁻¹
  have h0 := le_add_of_stage_updates P F Q 0 sc.n fun j _ hj a M ha ↦ by
    obtain ⟨hinj, hpa, hy, hupd⟩ := mixed_stage_update (P := P) (by omega : j < 2 * sc.n + 1) ha
    have h0 : 0 ≤ E a := by unfold E scaledGridLevel
                            positivity
    have hW' := step_window_of_tower_transition (b := E a) ((tower_windows hyp p hp hsig a).1 j (by omega)) (by
      rcases Nat.eq_zero_or_pos (shearSplitIndex g (iA a) (liftedRationalPrime p)) with h | h
      · left
        rw [h]
        simp [scaledGridLevel]
      · refine .inr ((shear_split_grid_level_bounds g (iA a) (liftedRationalPrime p) ?_).2 h)
        have := (hyp.natPrimeFactorSet p hp).2.2.2 a
        have := Real.one_le_exp $ mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles a).1)) g.log_step_pos.le
        exact_mod_cast (by linarith : (4 : ℝ) ≤ liftedRationalPrime p))
    have hd := hL c2 (by omega) cF hcF _ _ _ _ _ _ _ (U.ctx p hp) _ _ _ _ U.lv.Λ le_rfl (U.stage_profiles_admissible p hp)
      (tower_bounds hyp U).1 U.lv.extendedSamples U.lv.extended_samples_uniform_with_side.joint_uniform_fst (tower_bounds hyp U).2
      (frobeniusStageIndex P j a) (frobeniusStageIndex P (j + 1) a) g.β _ (E a)
      (fun h ↦ absurd (frob_stage_index_inj (by omega) (by omega) h).1 (by omega)) hsig (by
        have h3 := (U.ctx p hp).scale_capacity_bound.1.2.2.2.1
        rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
        exact (pow_le_pow_right₀ (by linarith) (by omega)).trans h3) hW' le_rfl le_rfl h0
      (tower_strong hyp U hc p hp a _) (by exact_mod_cast tower_gap hyp U p hp a j (by omega))
      ((U.stage_profiles_admissible p hp).2 _).2.2 _ hinj a hpa hy st (fun α ↦ max_le (hyp.weights α p).2 (mul_nonneg hb.le (by linarith)))
    rw [show (extendScaleGrid g sc.T).β = g.β from rfl, zpow_neg, zpow_ofNat, hupd] at hd
    linarith
  rw [zero_add] at h0
  rw [← Finset.mul_sum]
  simpa

open Real Classical Real Function in
/-- Chains single-step shifts from slot sc.n to slot 2 * sc.n + 1, bounding the inner-product increase. -/
theorem inner_prod_mid_le_last_add (hc2 : (exists_coordinate_bound hH).choose ≤ c2) (hcF : c2 ≤ cF) (hc : 30 * (cF + 1) + 40 ≤ c) (hσ : σ ≠ 1) p (hp : p ∈ Ps) :
    letI := U.lv.stageModulusNeZero;
      conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples))
               (w.reduceFiltration p ((U.ctx p hp).U.projectiveFamilyBoxSum _ ((U.ctx p hp).projective_family_moduli_of_admissible fun α ↦ (U.stage_profiles_admissible p hp).2 _)
                 fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ sc.n α))) ≤
        conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples))
          (w.reduceFiltration p ((U.ctx p hp).U.projectiveFamilyBoxSum _ ((U.ctx p hp).projective_family_moduli_of_admissible fun α ↦ (U.stage_profiles_admissible p hp).2 _)
            fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by
  have hA := (exists_coordinate_bound hH).choose_spec.2
  letI := U.lv.stageModulusNeZero
  have hGeodesicComparison := tower_bounds hyp U
  have hContextWeightsAdmissible := U.stage_profiles_admissible p hp
  have hAuxiliaryWitnessSpec := U.context_anchor_indices_eq p hp
  have hSourceStepWindowData := tower_windows hyp p hp hσ
  have hn1 := sc.one_le_digit_depth
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hGridSpacingBound := hyp.scale_capacity_bound.1.2.2.1
  have hf := ResidueDegreeFacts.one_le_residue_degree p
  have hPrimeCastPos : (0 : ℝ) < liftedRationalPrime p := by exact_mod_cast p.1.P.2.pos
  have hQHeightPos := (ResidueParameterLog.log_residue_card_eq_log_parameter_add p).1
  have hunif := DigitProbabilityLemmas.locally_uniform_fst_of_pair U.lv.extended_samples_uniform_with_side
  let K := U.ctx p hp
  let P : Ps := ⟨p, hp⟩
  let idx j (α : κ) : FrobeniusStageIndex κ Ps sc.n := frobeniusStageIndex P j α
  let N := frobeniusStageModulus (Ps := Ps) g sc.T sc.n q
  have hM (k : ℕ) (hk : k ≠ 0) (α : κ) : K.IsStrongFrobeniusModulus (N (idx k α)) := by
    dsimp only [N, idx]
    rw [frobeniusStageIndex, if_neg hk]
    exact tower_strong hyp U hc p hp α _
  have hGridLevelLeBetaTSq : ∀ i, i ≤ g.K → scaledGridLevel g i ≤ g.β * sc.T ^ 2 := fun i hi ↦
    (gridLevel_mono g hi).trans (mul_le_mul_of_nonneg_left (hGridSpacingBound.trans (by nlinarith)) g.base_scale_pos.le)
  let F (pos : κ → FrobeniusStageIndex κ Ps sc.n) :=
    conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples))
      (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ N (pos α))
        (K.projective_family_moduli_of_admissible fun α ↦ hContextWeightsAdmissible.2 (pos α)) fun α ↦ U.lv.extendedSamples (pos α)))
  have hch := le_add_of_stage_updates P F (fun _ ↦ sc.T ^ (-30 : ℤ)) sc.n (sc.n + 1) fun j hj1 hj2 a0 M ha0 ↦ by
      obtain ⟨hinj, hpa, hy, e⟩ := mixed_stage_update (P := P) (by omega : j < 2 * sc.n + 1) ha0
      let pos := mixedStage (n := sc.n) P j M
      rw [← e]
      have hj0 : j ≠ 0 := by omega
      have hxy : idx j a0 ≠ idx (j + 1) a0 := fun h ↦ j.lt_succ_self.ne (frob_stage_index_inj (by omega) (by omega) h).1
      have hTotalPositive (α) : K.IsStrongFrobeniusModulus (N (pos α)) := by
        dsimp only [pos, mixedStage]
        split_ifs <;> exact hM _ (by omega) _
      have hGamma : (N (idx (j + 1) a0) : ℝ) * K.Γ ≤ N (idx j a0) := by
        exact_mod_cast tower_gap hyp U p hp a0 j (by omega)
      have hBinaryProfileBounds : ∀ m μ, (residueWindowProfile (extendScaleGrid g sc.T) (K.iA a0) (inverseFrobeniusExponent p) m μ : ℝ) ≠ 0 →
          scaledGridLevel g (iA a0 + 1) ≤ μ ∧ μ ≤ scaledGridLevel g (iA a0) * inverseFrobeniusExponent p * exp (-g.η) := by
        intro m μ hm
        have hP := (residue_window_profile_bounds (extendScaleGrid g sc.T) (K.iA a0) hQHeightPos).2.2.2 m μ
          (by exact_mod_cast hm)
        rw [hAuxiliaryWitnessSpec] at hP
        bound
      have hPositiveMultiplicity : 0 ≤ scaledGridLevel g (iA a0) := le_trans g.base_scale_pos.le (beta_le_scaled_grid_level g _)
      let l := if j = sc.n then iA a0 else shearSplitIndex g (iA a0) (liftedRationalPrime p)
      let u := if j = sc.n then tileEnd a0 else iA a0
      have hlu : l ≤ u := by
        dsimp [l, u, shearSplitIndex]
        split_ifs <;> first | exact (hyp.tiles a0).1 | exact Nat.sub_le _ _
      have hu : u ≤ g.K := by
        dsimp [u]
        split_ifs
        · exact (hyp.tiles a0).2
        · exact (hyp.tiles a0).1.trans (hyp.tiles a0).2
      refine hA c2 hc2 cF hcF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ K
        _ N (frobeniusStageProfile g σ sc.n iA tileEnd S) _ U.lv.Λ U.lv.extendedSamples
        (idx j a0) (idx (j + 1) a0) (scaledGridLevel g l) (scaledGridLevel g u) pos a0 _ _
        ⟨le_rfl, hContextWeightsAdmissible, hGeodesicComparison.1, hunif, hGeodesicComparison.2,
          hxy, hσ, beta_le_scaled_grid_level g _, gridLevel_mono g hlu, hGridLevelLeBetaTSq _ hu,
          hM j hj0 a0, hM (j + 1) (by omega) a0,
          hGamma, hinj, hTotalPositive, hpa, hy, hBinaryProfileBounds⟩ ?_
      by_cases hj : j = sc.n
      · subst j
        simp only [l, u, if_pos rfl]
        refine .inl ⟨(hSourceStepWindowData a0).2.1, gridLevel_mono g (Nat.le_succ _), ?_, le_of_eq (by change _ = exp (-g.η) * _ * _; ring)⟩
        refine pow_pred_mul_le_half (g.base_scale_pos.le.trans (beta_le_scaled_grid_level g _)) hf hPrimeCastPos ?_
        unfold scaledGridLevel
        rw [div_le_iff₀ hPrimeCastPos, show (tileEnd a0 : ℝ) * g.η =
          iA a0 * g.η + (tileEnd a0 - (iA a0 : ℝ)) * g.η by ring, exp_add]
        nlinarith [(hyp.natPrimeFactorSet p hp).2.2.2 a0, mul_pos g.base_scale_pos (exp_pos (iA a0 * g.η))]
      · obtain ⟨r, rfl⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
        simp only [l, u, if_neg hj]
        have hO := (hSourceStepWindowData a0).2.2 r (by omega)
        rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by omega] at hO
        have hsplit := shear_split_grid_level_bounds g (iA a0) (liftedRationalPrime p) (by
          have h := (hyp.natPrimeFactorSet p hp).2.2.2 a0
          have := one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles a0).1)) g.log_step_pos.le)
          exact_mod_cast (by linarith : (4 : ℝ) ≤ liftedRationalPrime p))
        refine .inr ⟨hO, le_of_eq (by
          change _ = exp (-g.η) * _
          unfold scaledGridLevel
          rw [mul_left_comm, ← exp_add]
          push_cast
          ring_nf),
          mul_le_of_le_one_right (mul_nonneg hPositiveMultiplicity (by linarith))
            (exp_le_one_iff.2 (by linarith [g.log_step_pos, (extendScaleGrid g sc.T).log_step_pos])), ?_⟩
        rw [mul_comm]
        exact pow_pred_mul_le_half hPositiveMultiplicity hf hPrimeCastPos hsplit.1
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zpow_neg, zpow_ofNat] at hch
  push_cast at hch
  change F (frobeniusStageIndex P sc.n) ≤ F (frobeniusStageIndex P (2 * sc.n + 1)) + _
  linarith

open Classical Real Finset in
/-- Establishes the main prime-fiber upper bound for a non-identity Galois automorphism σ ≠ 1. -/
theorem prime_fiber_nonid_main_bound (hc2 : (exists_coordinate_bound hH).choose + (terminal_stage_part_eq_zero hH).choose + (exists_tensor_power_slice_ge hH).choose + (sum_profile_mass_le_residue_splice hH).choose ≤ c2) (hcF : c2 ≤ cF) (hc : 30 * cF + 70 ≤ c) (hσ : σ ≠ 1) p (hp : p ∈ Ps) :
    letI := U.lv.stageModulusNeZero;
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
          ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ sc.n α)) fun α ↦ (s α p).toNNReal)) ≤
        ∑ α, s α p * (log (liftedRationalPrime p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  have h2_ := (terminal_stage_part_eq_zero hH).choose_spec
  have h3 := (exists_tensor_power_slice_ge hH).choose_spec.2
  have h4 := (sum_profile_mass_le_residue_splice hH).choose_spec
  haveI := U.lv.stageModulusNeZero
  have hn := sc.one_le_digit_depth
  let P : Ps := ⟨p, hp⟩
  let K := U.ctx p hp
  let N := frobeniusStageModulus (Ps := Ps) g sc.T sc.n q
  let E := U.lv.extendedSamples
  let A := U.lv.Λ.toRealCoordinates E
  let z := w.reduceFiltration p A
  let sc' := U.sc₂
  let B := sc'.T
  let F := U.lv.Λ
  let I := extendScaleGrid g sc.T
  let a := frobeniusStageProfile (Ps := Ps) g σ sc.n iA tileEnd S
  let d := (Fintype.card κ : ℝ)
  let pos : κ → FrobeniusStageIndex κ Ps sc.n := frobeniusStageIndex P sc.n
  let rankProfile : κ → FrobeniusStageIndex κ Ps sc.n := frobeniusStageIndex P (2 * sc.n + 1)
  have hMiddleSlotsInjective : Function.Injective pos := fun _ _ h ↦ (frob_stage_index_inj (by omega) (by omega) h).2
  have hLastSlotsInjective : Function.Injective rankProfile := fun _ _ h ↦ (frob_stage_index_inj le_rfl le_rfl h).2
  have hdisj : ∀ a b, pos a ≠ rankProfile b := fun _ _ h ↦ by
    have := (frob_stage_index_inj (by omega) le_rfl h).1
    omega
  have hStepEstimate : ∀ a, F.part (rankProfile a) = 0 := fun a ↦ by
    rw [show rankProfile a = _ from slotIndex_two_mul_add_one P a]
    exact U.lv.terminal_stage_part_eq_zero P a
  have hF := tower_endpoints hyp U (by omega) p hp
  obtain ⟨hP, hx, hT, -, hr⟩ := TowerStageArithmetic.tower_modulus_base_bounds K
    (capacity_basis_and_scale_bounds hyp).1 (U.context_rounding_parameter_eq p hp)
  let s0 := roundingBlockSize (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n
  let ω := successorBlockModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n
  have hs : liftedRationalPrime p ∣ s0 := dvd_pow (ceiling_prime_power_bounds hP hx).2.2 (by omega)
  have hOmega : s0 ∣ ω := dvd_mul_right _ _
  haveI : NeZero ω := ⟨(mul_pos (pow_pos hr _) hr).ne'⟩
  have hInputFallbackIndep := DigitProbabilityLemmas.locally_uniform_fst_of_pair U.lv.extended_samples_uniform_with_side
  obtain ⟨W₀, hE, hI⟩ := exists_uniform_indep_of_local (κ → modularBasisCoordinates w.D ω) hInputFallbackIndep.1
  let W α o := W₀ o α
  have hW := locally_uniform_pair_iff.2 ⟨hInputFallbackIndep, hE, hI.symm⟩
  obtain ⟨hGeodesicComparison, hnr⟩ := tower_bounds hyp U
  dsimp only at hF
  simp only [forall_and] at hF
  obtain ⟨-, -, hmid, hlast, hpos, hft, hdiv, hgap, hΓ⟩ := hF
  let M α := N (pos α)
  let Apos α := E (pos α)
  let hm := K.projective_family_moduli_of_admissible hpos
  have hStageModulusAdmissible := fun α => by
    change K.IsStrongFrobeniusModulus (N (frobeniusStageIndex P sc.n α))
    rw [frobeniusStageIndex, if_neg (by omega : sc.n ≠ 0)]
    exact tower_strong hyp U (by omega) p hp α _
  have hom := fun α => (tower_aux_small hyp U (by omega) p hp α).1
  have e1 := inner_prod_mid_le_last_add hyp U hH (by omega) hcF (by omega) hσ p hp
  have e2 := h2_ c2 (by omega) cF hcF w sc' I sc.T σ p κ K _ N a ((B ^ 5)⁻¹) F E hInputFallbackIndep pos rankProfile hMiddleSlotsInjective hLastSlotsInjective hdisj hStepEstimate s0 hs (fun α => ⟨hmid α, hlast α⟩)
    hpos hft hdiv (fun α => by exact_mod_cast hgap α) (fun α => by exact_mod_cast hΓ α) ω W hW hOmega
  let s' α := (s α p).toNNReal
  have hBeta := g.base_scale_pos
  let m := (g.β * sc.T).toNNReal
  let t α := s' α / m
  have hm0 : 0 < m := toNNReal_pos.2 (by positivity)
  have hm' : (m : ℝ) = g.β * sc.T := coe_toNNReal _ (by positivity)
  have ht (α) := (div_le_one₀ hm0).2 (toNNReal_le_toNNReal (hyp.weights α p).2)
  have hst : s' = m • t := by
    funext α
    exact (mul_div_cancel₀ _ hm0.ne').symm
  let u := w.reduceFiltration p (K.U.projectiveFamilyBoxSum M hm Apos)
  set hOppositeFlagPair : ℝ := (sc.n + 1) * d * (sc.T ^ 30)⁻¹ +
    2 * d * (4 * B ^ (-9 : ℤ)) * radialNorm z with hDistinguishedFiltrationZero
  have hChainErrorNonneg : 0 ≤ hOppositeFlagPair := by
    have hB : 0 ≤ B := by linarith [sc'.hundred_le_scale]
    have := radial_norm_nonneg z
    positivity
  have hchain : conePairing z u ≤
      conePairing u (w.reduceFiltration p (F.toRealCoordinates (shiftSelectedModularSamples w E pos W))) + hOppositeFlagPair := by
    linarith! only [e1, e2]
  let f α := logTotalValuation 1 (contextBinaryProfiles K α)
  let υ : ℝ := ∑ α, (t α : ℝ) * (f α - B ^ (-4 : ℤ))
  have hMiddleSlotsUniform := PatchedFamilyEstimates.uniform_family_comp_injective _ pos hMiddleSlotsInjective _ hInputFallbackIndep
  have hM := h4 c2 (by omega) cF w sc' I sc.T σ p κ K
    M hm hStageModulusAdmissible Apos hMiddleSlotsUniform t ht
  have hFirstDerivedBound := h3 c2 (by omega) cF hcF w sc' I sc.T σ p κ K _ N a ((B ^ 5)⁻¹) F le_rfl (U.stage_profiles_admissible p hp)
    hGeodesicComparison E hInputFallbackIndep hnr pos hMiddleSlotsInjective hm ω W hW (hs.trans hOmega) hom u (Or.inr rfl) t ht hOppositeFlagPair υ
    hChainErrorNonneg hchain hM
  obtain ⟨hR, he⟩ := ResidueParameterLog.log_residue_card_eq_log_parameter_add p
  have hRequiredEstimate := LevelCardinalityBounds.card_mul_inv_T_pow_five_le sc K.T_eq hyp.card hDistinguishedFiltrationZero (radial_norm_nonneg _)
    (by rw [(NumberFieldLocalShuktaData.reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) p _).2]
        exact hnr)
  have hCrossBlockCase := LevelWeightEstimates.defect_le_of_distance_drop sc ((pow_le_pow_right₀ (by linarith) (by omega)).trans hyp.scale_capacity_bound.1.2.2.2.1) hm'.le
    (ValuedFiltration.centered_norm_le_norm (RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass) _) (radial_norm_nonneg _) hnr
  let r := log (liftedRationalPrime p : ℝ) + 3 * g.η
  have he0 : (0 : ℝ) ≤ B ^ (-4 : ℤ) := by positivity
  have hIp : conePairing z (fiberResidueSplice w p E pos t) ≤
      ∑ α, (t α : ℝ) * r + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * r + d * B ^ (-4 : ℤ) := by
      dsimp only [υ, d]
      rw [he, ← sum_sub_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun α _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left
        (residue_window_profile_bounds I (K.iA α) hR).1 (t α).2
      have h2 := mul_le_of_le_one_left he0 (ht α)
      dsimp only [r, f, contextBinaryProfiles]
      linarith! only [h1, h2]
    linarith
  have hB := FrobeniusPairingComparison.local_residue_splice_pairing_upper w p Apos hMiddleSlotsUniform A s' t m hst
  have hScaledSumIdentity : (m : ℝ) * ∑ α, (t α : ℝ) * r =
      ∑ α, s α p * r := by
    rw [mul_sum]
    refine sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, s', coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have := mul_le_mul_of_nonneg_left hIp m.2
  linarith! [hB, hScaledSumIdentity]

open Classical Real Finset in
/-- Proves the prime-fiber upper bound for every prime p ∈ Ps in a level-system witness U. -/
theorem prime_fiber_bound_of_level_system (hc2 : (limitComparison hH).choose + (exists_coordinate_bound hH).choose + (terminal_stage_part_eq_zero hH).choose + (exists_tensor_power_slice_ge hH).choose + (sum_profile_mass_le_residue_splice hH).choose ≤ c2) (hcF : c2 ≤ cF) (hc : 30 * cF + 70 ≤ c) p (hp : p ∈ Ps) :
    frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤ frobeniusPairingError sc g iA Θ s p := by
  by_cases hσ : σ = 1
  · exact identity_place_pairing_bound hyp U hH (by omega) hcF (by omega) hσ p hp
  letI := U.lv.stageModulusNeZero
  have e1 : frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤ (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
      ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ 0 α)) fun α ↦ (s α p).toNNReal)) + ∑ α, s α p * log (Fintype.card (Θ α)) := by
    rw [show (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ 0 α)) = X from funext U.lv.extended_samples_inl_eq]
    exact frobenius_pairing_preparatory_bounds hyp U p
  have e2 := nontrivial_place_pairing_bound hyp U hH (by omega) hcF (by omega) hσ p hp
  have hFirstDerivedBound := prime_fiber_nonid_main_bound hyp U hH (by omega) hcF hc hσ p hp
  set T := sc.T
  set b := g.β
  have hT := sc.hundred_le_scale
  have hBetaGeScalePowThirtyNine : T ^ 39 ≤ b := (pow_le_pow_right₀ (by linarith) (by omega)).trans hyp.scale_capacity_bound.1.2.2.2.1
  have hStrictNondegeneracy := g.base_scale_pos.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have log_node_abs_le_sq := eighty_log_beta_mul_pow_le hT hBetaGeScalePowThirtyNine
  have hRequiredEstimate := mul_inv_pow_fifty_le_div_two_T hT hStrictNondegeneracy (by positivity) hyp.card (by positivity) sc.cast_levels_le_scaleT
  let A (α : κ) := 200 * sc.n * log (b * T) * b * exp (iA α * g.η) / (p.1.P : ℕ)
  have hD : ∑ α, (sc.n : ℝ) * (16 * log (b * T ^ 61) * (5 * scaledGridLevel g (iA α) / (liftedRationalPrime p : ℝ)) +
      b * (T ^ 50)⁻¹) ≤ (∑ α, A α) + b / (2 * T) := by
    simp only [mul_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    refine add_le_add (sum_le_sum fun α _ ↦ ?_) hRequiredEstimate
    have h := mul_le_mul_of_nonneg_right log_node_abs_le_sq
      (by positivity : 0 ≤ sc.n * (b * exp (iA α * g.η)) / (p.1.P : ℕ))
    dsimp only [A]
    unfold scaledGridLevel
    convert h using 1 <;> ring
  have hR : frobeniusPairingError sc g iA Θ s p = (∑ α, s α p * (log (liftedRationalPrime p : ℝ) + 3 * g.η)) +
      (∑ α, s α p * log (Fintype.card (Θ α))) + (∑ α, A α) + b / T := by
    simp only [A, frobeniusPairingError, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun α _ ↦ by ring
  have hTargetNonzero : 0 < T := by linarith
  have hq : b / (4 * T) + b / (2 * T) ≤ b / T := by
    field_simp
    linarith
  linarith

end

/-- Proves the prime-fiber upper-bound package HasFrobeniusDigitShiftEstimate L from hH. -/
theorem prime_fiber_upper_package_of_hyp (hH : HasStepDigitPatternLifts L) : HasFrobeniusDigitShiftEstimate L := by
  have := (limitComparison hH).choose_spec.1
  obtain ⟨cF, hcF, hScaledSetEquality⟩ := exists_frobenius_pairing_data hH ((limitComparison hH).choose + (exists_coordinate_bound hH).choose + (terminal_stage_part_eq_zero hH).choose + (exists_tensor_power_slice_ge hH).choose + (sum_profile_mass_le_residue_splice hH).choose) (by omega)
  obtain ⟨c3, hc3⟩ := hScaledSetEquality cF le_rfl
  refine ⟨max (30 * cF + 70) c3, ?_⟩
  intro w sc g hScaleIntegralRegime hInvOuterScaleLeGridSpacing σ κ _ _ hcard iA tileEnd hTileIndexBounds S hDirectionFixed hOriginalBoxDepthBound hbelow q _ hStageModulusControl J Θ _ _ _ hLogCardOrPrimeSumBound X V hunif Ps
    hprimes s hPrimeWeightConditions
  have hyp : IsFrobeniusPairingInput w (max (30 * cF + 70) c3) sc g σ iA tileEnd S q X V Ps s :=
    ⟨hScaleIntegralRegime, hInvOuterScaleLeGridSpacing, hcard, hTileIndexBounds, hDirectionFixed, hOriginalBoxDepthBound, hbelow, hStageModulusControl, hLogCardOrPrimeSumBound, hunif, hprimes, hPrimeWeightConditions⟩
  obtain ⟨U⟩ := hc3 _ (le_max_right _ _) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp
  exact ⟨U.lv.correctionSampleType, U.lv.correctionSampleFintype, U.lv.correctionSampleDecidableEq, U.lv.Z, U.lv.BucketPayloadArray, U.lv.unitIntervalMeasure, U.lv.replication_bound, U.lv.fix, U.lv.radial_norm_le_support_radius, U.lv.approx,
    fun p hp ↦ prime_fiber_bound_of_level_system hyp U hH le_rfl hcF (le_max_left _ _) p hp⟩

end FrobeniusPairingEstimates

/-- Derives the δ-margin zero-free estimate for a Galois number field L/ℚ for all 0 < δ < 1/2 from unbounded Shukta witnesses. -/
theorem zero_free_margin_of_unbounded_witnesses (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : HasUnboundedShuktaWitnesses L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → HasTruncatedPrimeGridEstimate (arithmeticFrobeniusShare L) (completelySplitPrimeSet L) δ := by
  have hPrimeMixingPackage := theta_entries_of_node_construction (prime_system_mixing_theorem (L := L))
  have hScaleCapacityHyp := indicator_entries_of_theta_entries hPrimeMixingPackage
  have hReductionCompatSpec := grid_lifts_of_indicator_lifts (indicator_lifts_of_interval_entries L hScaleCapacityHyp)
  intro δ total_error_nonneg hδ
  exact chebotarev_asymptotic_estimate (L := L) hw hReductionCompatSpec (tiled_profile_package_of_hyps hScaleCapacityHyp (single_level_entries_of_theta_entries L hPrimeMixingPackage) hPrimeMixingPackage) (nfold_prime_coupling_package_of_hyp (L := L) hReductionCompatSpec) (step_box_shear_package_of_hyp (L := L) hReductionCompatSpec)
    (FrobeniusPairingEstimates.prime_fiber_upper_package_of_hyp (L := L) hReductionCompatSpec) δ total_error_nonneg hδ

/-- Deduces zero-freeness of (s - 1) * dedekindZeta K s on Re(s) > 1/2 for all number fields K from the global arithmetic Shukta hypotheses. -/
theorem dedekind_zeta_zero_free_of_shukta (h : ArithmeticShuktaHypotheses) : AllDedekindZetaZeroFreeAboveHalf :=
  all_zeta_zero_free_of_frobenius_grid fun L _ _ _ δ total_error_nonneg hδ ↦
    weighted_prime_grid_of_truncated_grid (arith_frob_share_distribution L) total_error_nonneg hδ.le
      (zero_free_margin_of_unbounded_witnesses L (exists_unbounded_shukta_witnesses h L) δ total_error_nonneg hδ)

open ShuktaAnalysis in
/-- Unconditionally proves the global arithmetic Shukta hypothesis package by assembling existence, degree bounds, local data, and base change. -/
theorem shukta_hypotheses_satisfied : ArithmeticShuktaHypotheses :=
  ⟨exists_frobenius_invariant_shukta, rational_shukta_input.degree, rational_shukta_input.degree_bounds_at_two_thousand, rational_shukta_input.explicit_digit_interval_criteria,
    Field.has_compatible_number_field_extensions rational_shukta_input.degree⟩

/-- Unconditional theorem that for every number field K, (s - 1) * dedekindZeta K s extends to a zero-free holomorphic function on Re(s) > 1/2. -/
theorem _root_.ShuktaAnalysis.dedekind_zeta_zero_free_above_half : ShuktaAnalysis.AllDedekindZetaZeroFreeAboveHalf :=
  dedekind_zeta_zero_free_of_shukta shukta_hypotheses_satisfied

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
