module

public import Shukta.DigitFiltration.FourierProfileDerivativeBounds
public import ERH.Amplification.SplitPrimeSampling
public import ERH.Amplification.ThetaQuadraticContraction
public import ERH.Amplification.NodeInterpolationScales
public import ERH.PrimeEstimate.QuarticPrimeDiscrepancy
public import ERH.PrimeEstimate.QuarticWindowDiscretization
public import Shukta.DigitFiltration.FractionalProjectiveSteps
import Shukta.DigitFiltration.OrthogonalDigitDecompositions
public import Shukta.DigitFiltration.DigitWindowTowerLimits
public import Shukta.DigitFiltration.QuarticDigitBoxEstimates

/-! Bounds summed node pairings by profile gap energy, controls gains from inserted nodes, and estimates theta-step and prime-window trimming errors under shear and modular coupling. -/

section
@[expose] public section

open scoped NNReal
noncomputable section
namespace ShuktaAnalysis
open Shukta DigitFiltrations DigitFiltrationSynthesis MetricCone PolynomialFiltrations Cone ShiftDigitProfiles ShiftProfilePairing
open DigitProfilePairing DigitProfileIntegration IsBoundedMeasurableWeight Finset MeasureTheory FiniteGradedFamilyFiltration CompletedFamilyFiltration RestrictedDigitIntegrals ProjectiveDigit ShiftedLatticeFiltration DigitProbability FlatWindowPairing Matrix Real

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

/-- Integrates half the difference of squared node gap aggregates for the scaled error-adjusted profiles. -/
def scaledNodeGapEnergy (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p,
    (1 / 2 : ℝ) * (((scaledLimitDigitScore N (fun _ i ν ↦ t.toNNReal * (upperEnvelopeDigitProfile t lam e om n i ν - lowerEnvelopeDigitProfile t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((scaledDiagonalScore N (fun _ i ν ↦ t.toNNReal * (upperEnvelopeDigitProfile t lam e om n i ν - lowerEnvelopeDigitProfile t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂logDigitMeasure p

theorem profile_pairing_symm n a b : limitTowerPairing p n a b = limitTowerPairing p n b a := by
  simp [limitTowerPairing, digit_weight_pairing_comm]

theorem profile_pairing_add_left {n a b c} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c) :
    limitTowerPairing p n (fun i μ ↦ a i μ + b i μ) c = limitTowerPairing p n a c + limitTowerPairing p n b c := by
  unfold limitTowerPairing
  rw [← sum_add_distrib]
  congr!
  erw [restrict_digit_interval_add]
  apply_rules [digit_weight_pairing_add_left, is_small_bias_of_profile_slice]

/-- For ordered profiles the sum of their squared norms is half the sum of the squared norm of their sum and difference. -/
theorem digit_pairing_parallelogram_of_le {n F G} (hF : IsBoundedDecreasingDigitProfile n F) (hG : IsBoundedDecreasingDigitProfile n G)
    (hGF : ∀ m, ∀ μ ∈ openDigitInterval p, G m μ ≤ F m μ) :
    limitTowerPairing p n F F + limitTowerPairing p n G G = limitTowerPairing p n (F + G) (F + G) / 2 + limitTowerPairing p n (F - G) (F - G) / 2 := by
  simp [limitTowerPairing, sum_div, ← sum_add_distrib]
  congr 1 with m
  rcases (prefixAggregate hF m).subtractProfiles (prefixAggregate hG m) with ⟨hd, hdb⟩
  simp (disch := apply_rules [IsSupportedDigitWeight.add, is_small_bias_of_profile_slice, is_small_bias_restrict_of_bounded])
    [restrict_digit_interval_add, restrict_digit_add_tsub_of_le (hGF m),
      digit_weight_pairing_add_left, supported_digit_weight_pairing_add_right]
  ring

/-- The sum of node pairings over a disjoint finite node set is controlled by profile energy and comparison errors. -/
theorem sum_node_pairing_le_energy_bound (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om)
    {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M} (hM : 1 ≤ M)
    (hComparisonProfileEnergyLe : limitTowerPairing p n (pS t lam e om n) (pS t lam e om n) + limitTowerPairing p n (lowerShiftDigitProfile t lam e om n) (lowerShiftDigitProfile t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : FrobeniusFamilyFiltration p W.M) (hw : w.HasFiniteFiltrationDegree) :
    ∑ v ∈ N, (CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput v) w - t * conePairing T.β.η w) - w.degreeDefect ≤
      radialNorm w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) +
        limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)) + scaledNodeGapEnergy N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  subst k
  rcases shift_envelopes_bounded_decreasing h with ⟨hp, hq, hu, hv⟩
  rcases shift_averages_bounded_decreasing h with ⟨ha, hb⟩
  rcases le_of_lt $ long_scale_pos h with hl

  -- Compare the complex kernel X with the scaled approximation Y.
  rcases prime_point_complex_kernel_properties N $
    t.toNNReal • projectiveDigitPair exteriorLabel n _ _ firstDigitInput secondDigitInput with H
  set X := primePointComplexFourierKernel N _
  let Y := lam.toNNReal • T.β.η
  rcases H.le w hw with hObjective
  rcases le_trans (T.upper_kernel_slope_lower_bound N hNN rfl (projectiveLinearDigit firstDigitInput secondDigitInput) (projectiveComplementDigit firstDigitInput secondDigitInput)
    fun v _ ↦ ⟨_, (projective_frame_matrix_is_unit _ v).map detMonoidHom, by simp [projective_frame_matrix_rows]; use 1; simp⟩) $ H.le _ T.β.has_finite_degree with hSlope
  rcases cone_pairing_sub_le_norm_mul_dist w X Y with hPairing
  rcases dist_sq_eq_norm_sq_sub_pairing X Y with hDist

  -- The norm is independent of the evaluation point. Reserve 2ε₁ for the slope error.
  rcases projective_assembly_norm_sq exteriorLabel hp hq hDualEntire default with hx
  set x := radialNorm $ projectiveDigitPair exteriorLabel ..
  rcases le_trans (pow_le_pow_left₀ (radial_norm_nonneg _)
    (le_trans (dist_triangle ..) $ add_le_add_left (T.β.prime_point_eval_dist_le default) x) 2) $
      show _ ≤ x ^ 2 + (10 * M - 2) * ε₁ by nlinarith [two_mul_le_add_sq x 1] with hNorm

  -- Split the kernel energy into the two Fourier profiles and the gap term.
  rcases fun _ ↦ bounded_decreasing_profile_smul hu t.toNNReal with upper
  rcases fun _ ↦ bounded_decreasing_profile_smul hv t.toNNReal with lower
  rcases fun _ i μ hm ↦
    (digit_profile_pairs_interlace h i $ projective_grid_center_pos hW hm).2.1.imp (mul_le_mul' le_rfl) (mul_le_mul' le_rfl) with interlace
  rcases real_kernel_norm_sq_le_profile_energy exteriorLabel upper lower
    (interlace · · · · |>.1) hDualEntire
    (indep_const_of_local hDualEntire.1)
    (fun _ _ ↦ zero_fixed_by_stabilizer _) default with E
  simp [↓← fourier_profile_energy_split hW upper lower interlace, fiber_zero_family, digit_pairing_parallelogram_of_le
      (upper_fourier_profile_bounded_decreasing hW upper lower interlace)
      (lower_fourier_profile_bounded_decreasing hW upper lower interlace)
      (fourier_profiles_interleave hW upper lower interlace · · · |>.1)] at E

  -- Apply the parallelogram identity at each digit, then identify the sum and difference.
  rcases E.trans_eq $ congrArg (· + _) $ .trans (by
      congr 2
      all_goals
        apply sum_congr rfl
        simp
        intro m hm
        apply restricted_digit_pairing_congr_mul
        intro μ u
        dsimp
      · simp [↓fourier_profiles_add_eq_input_mass upper lower interlace m μ u,
          h.long_scale_eq_count_mul_short, toNNReal_mul]
        ring
      · erw [fourier_profiles_sub_eq_diagonal_score upper lower interlace m μ u,
          finite_node_gap_eq_scaled_profile hW h N rfl m hm u]
    ) $ profile_pairing_sum_sq_identity hW h with hKernel

  -- Expand the profile pairings so the mixed terms cancel.
  simp (disch := apply_rules [bounded_decreasing_digit_profile_add])
    [scaledNodeGapEnergy, fourierProfileEnergyGap, integral_const_mul, mul_sum, mul_tsub,
      backwardShiftDigitAverage, forwardShiftDigitAverage, ↓profile_pairing_add_left,
      profile_pairing_symm n _ fun i μ ↦ _ + _, profile_pairing_symm,
      ← prime_point_complex_kernel_eval, projective_assembly_smul_profiles _ hu hv _ hDualEntire,
      hx, Y, radial_norm_smul, cone_pairing_comm, ↓cone_pairing_smul_right,
      norm_completed_filtration_eval, divisorDegree, ← mul_assoc, ← h.long_scale_eq_count_mul_short] at *
  linarith! [two_mul_le_add_sq (radialNorm w) $ dist X Y,
    mul_le_mul_of_nonneg_left hNorm $ sq_nonneg lam, mul_le_mul_of_nonneg_left hSlope hl]

end ShuktaAnalysis
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ} {e : ℝ} {I₀ : Finset RichIndex}

theorem prime_point_embedding_at_zero :
    primePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg _ (map_zero _)

omit [W.IsDense] in
theorem node_box_zero_eq_pair_assembly a c E₁ E₂ :
    projectiveDigitPair exteriorLabel n a c E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = assemblePrimePowerDigitFiltration exteriorLabel n a E₁ ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c E₂ := by
  simp [projectiveDigitPair, indexedStep, projectiveLinearDigit, projectiveComplementDigit]

theorem exists_sum_complement_block g : (⟨g, I₀⟩ : DigitBlock).negateInput W = g • digitSupportComplement W I₀ := rfl

open ShiftedProfileRecurrence in
theorem to_nnreal_half_add_error (he : 0 ≤ e) : (halfPlusError e).toNNReal = 1 / 2 + e.toNNReal := by
  ext; simp [halfPlusError, he]

variable (exteriorLabel)

open CompletedFamilyFiltration Function Real Finset in
/-- The evaluation of the perturbed projective convolution is close to the target digit-profile box under the comparison estimates. -/
theorem dist_eval_to_target_profile_box {t lam e GadgetRegister : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om)
    {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n))
    (hF : ∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedOverFiniteDigits (y v))
    (B : OnePoint (ZMod p) → DigitBlock) (z : OnePoint (ZMod p) → W.M.F) {η} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L v) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' v)) ⊞₂ y v) ⊞₂
      (ShiftedProfileRecurrence.halfPlusError e).toNNReal • (B v).negateInput W)) ≤ t * η)
    {M} (hM : 1 ≤ M) (hMb : limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((primePointComplexFourierKernel N z).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • projectiveDigitPair exteriorLabel n (backwardShiftDigitAverage t lam e om) (forwardShiftDigitAverage e om) firstDigitInput secondDigitInput ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (radialNorm (primePointComplexFourierKernel N z) ^ 2 - lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) +
        limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  obtain rfl := h.long_scale_eq_count_mul_short
  have ht := h.interval_scale_pos
  have hl := DigitProfileIntegration.long_scale_pos h
  obtain ⟨h0, h1⟩ : 0 ≤ ShiftedProfileRecurrence.halfPlusError e ∧ ShiftedProfileRecurrence.halfPlusError e ≤ 1 := by unfold ShiftedProfileRecurrence.halfPlusError; constructor <;> linarith [h.entropy_drop_pos, h.error_le_scale_bound]
  obtain ⟨ha, hc⟩ := shift_averages_bounded_decreasing h
  have hnb := FiniteGradedFamilyFiltration.projective_assembly_norm_sq exteriorLabel ha hc hDualEntire (0 : ZMod p)
  rw [← backwardShiftDigitAverage, ← forwardShiftDigitAverage] at hnb
  have hb := T.base_kernel_slope_lower_bound N hNN hN L L' hF
  have hx := (dist_scale_cone_points _ _ _).trans_le (mul_le_mul_of_nonneg_left (T.b.prime_point_eval_dist_le (0 : ZMod p)) (k * t).toNNReal.2)
  rw [← evaluation_fiber_smul_of_ne_zero] at hx
  have hξ := (norm_completed_filtration_eval _ _).symm.trans_le ((IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add (radial_norm_smul _ _).le hx))
  simp only [primePointComplexFourierKernel, eval_projective_support_eq_section, ← hnb] at hb ⊢
  set s := radialNorm (projectiveDigitPair exteriorLabel ..)
  set R := primePointEmbedding (K := PrimeFieldClosure p) p
  have hS : ∀ X : _ → _, divisorDegree (N.map R) X T.b.η - ∑ v ∈ N.map R, t * ShiftedProfileRecurrence.halfPlusError e * (totalValuation p n (backwardShiftDigitAverage t (k * t) e om) + totalValuation p n (forwardShiftDigitAverage e om) + δ) ≤ divisorDegree (N.map R) (fun v ↦ (X v ⊞₂ t.toNNReal • y (invFun R v)) ⊞₂ t.toNNReal • (ShiftedProfileRecurrence.halfPlusError e).toNNReal • (B (invFun R v)).negateInput W) T.b.η := by
    intro X
    unfold divisorDegree
    rw [sub_right_comm, ← sum_sub_distrib]
    simp only [sum_map, leftInverse_invFun R.injective _]
    gcongr with u hu
    grw [← slope_pairing_add_le_box, ← slope_pairing_add_le_box]
    simp [const_filtration_smul, cone_pairing_smul_left, ht.le, h0]
    nlinarith [T.b.pos _ (hy u hu), T.b.neg (B u), mul_nonneg ht.le h0]
  have key := projective_conv_dist_sq_le_pairing_gap p _ (fun v ↦ z (invFun R v)) _ (T.b.has_finite_degree.smul _) _ _ ((mul_le_mul_of_nonneg_left ((sub_le_sub_right hb _).trans (hS _)) (NNReal.coe_nonneg _)).trans_eq (filtration_objective_smul _ _ _ _).symm) ((pow_le_pow_left₀ (radial_norm_nonneg _) hξ 2).trans_eq (add_sub_cancel _ _).symm) (forall_mem_map.2 fun u hu => by simpa [leftInverse_invFun R.injective _, smul_box_distrib] using hz u hu) hx
  simp [hl.le, hN] at key hξ
  nlinarith [mul_le_mul_of_nonneg_left hξ (mul_nonneg hl.le hη), mul_le_mul_of_nonneg_left (show 2 + ε₁ + s ≤ 10 * M by linarith [two_mul_le_add_sq s 1]) (add_nonneg hη hε₀), mul_le_of_le_one_left hδ₀ h1, pow_pos hl 2]
end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry

/-- Takes the pointwise arithmetic mean of two digit profiles. -/
def averageDigitProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem bounded_decreasing_profile_const_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp 
    bound
  · simp 
    bound
  simp_all

theorem bounded_profile_average {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) :
    IsBoundedDecreasingDigitProfile n (averageDigitProfile a c) := by
  obtain ⟨ham, ⟨A, hA⟩, hVectorSupportBound, hProfileSupportedBelowLength⟩ := ha
  obtain ⟨hSecondBasisCoordinateEq, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (hSecondBasisCoordinateEq m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold averageDigitProfile
    bound
  · unfold averageDigitProfile
    bound
  · funext μ
    simp_all [averageDigitProfile]

section ShuktaAnalyticData
variable (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem multidigit_assembly_eq_core_image {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    E :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P hP) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox ShuktaAnalyticData.specialFiberDigitFiltration
  simp [dif_pos hP]
  rw [level_slice_finset_box_sum]

/-- When the second profile is dominated by the first, shearing the second coordinate preserves the paired assembly. -/
theorem pair_assembly_ordered_shear_eq {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.assembleDigitBox P n ![a, c] ![E₀, E₁] := by
  rw [multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP]
  congr 1
  have hA : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) := by
    simp_all
  convert (Cone.digit_box_eq_of_dominated_shear (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simp_all) β χ hE) using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem pair_assembly_swap_coordinates (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![F₀, F₁] = w.assembleDigitBox P n ![c, a] ![F₁, F₀] := by
  unfold ShuktaAnalyticData.assembleDigitBox
  rw [fin_two_filtration_convolution, fin_two_filtration_convolution]
  exact cone_box_comm _ _

/-- The half-weighted box sum of a pair assembly and its profile swap is the assembly with both profiles averaged. -/
theorem half_box_swapped_pair_eq_average {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {F : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hF : IsLocallyUniform fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![c, a] F =
      w.assembleDigitBox P n ![averageDigitProfile a c, averageDigitProfile a c] F := by
  have hA : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) := by
    simp_all
  have hB : ∀ α, IsBoundedDecreasingDigitProfile n (![c, a] α) := by
    simp_all
  rw [multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP, ← Core.core_map_smul, ← Core.core_map_smul, ← Core.core_map_box,
    ← Cone.assemble_digit_box_smul (w.sys P hP) hA _ hF, ← Cone.assemble_digit_box_smul (w.sys P hP) hB _ hF]
  rw [← (Cone.assemble_digit_box_add (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => bounded_decreasing_profile_const_smul (hA α) _) (fun α => bounded_decreasing_profile_const_smul (hB α) _) hF)]
  congr 2
  funext α i μ
  fin_cases α <;> simp [averageDigitProfile] <;> ring

end ShuktaAnalyticData


end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry


theorem fin_two_family_eq_pair {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

/-- Adds a unit multiple of the second coordinate to the first and negates the second coordinate. -/
def add_scaled_second_neg_equiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

/-- Keeps the first coordinate and replaces the second by the first plus a unit multiple of the second. -/
def firstAddScaledSecondEquiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]




end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]




end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem ShuktaAnalyticData.multidigit_assembly_as_core_level_slice (w : ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h7) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox
  rw [level_slice_finset_box_sum]
  simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]

/-- Joint uniformity of a family on a sum type gives uniformity of both subfamilies and independence between them. -/
theorem uniform_sum_family_split {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α => Sum.elim E E' α o) :
    IsLocallyUniform (fun o α => E α o) ∧ IsLocallyUniform (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}

/-- A partition projection discards the assembly of the extra coordinates when they are independent of the partition and retained coordinates. -/
theorem project_sum_assembly_drop_indep {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α))
    (hA' : ∀ α, IsBoundedDecreasingDigitProfile n (A' α)) {E : σ → DigitSampleSpace → ZMod (p ^ n)} {E' : σ' → DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform fun o α => Sum.elim E E' α o) {Γ : Type} {V : DigitSampleSpace → Γ}
    (hi : Indep (fun o α => E' α o) (commonRefinement V fun o α => E α o)) :
    projFixedOverVariable V (Cone.assembleDigitBox exteriorLabel n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      projFixedOverVariable V (Cone.assembleDigitBox exteriorLabel n A fun o α => E α o) := by
  obtain ⟨hE, hPointwiseCompatibility, -⟩ := uniform_sum_family_split hU
  rw [Cone.assemble_digit_box_sum_index exteriorLabel (by
    simp_all) hU, MetricCone.cone_box_comm]
  exact proj_box_eq_proj_right_of_indep hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.digit_box_replication_family exteriorLabel hA').replication_bound _ hPointwiseCompatibility)
    (Cone.digit_box_stabilizer_fixed exteriorLabel hA' hPointwiseCompatibility) ((Cone.digit_box_stabilizer_fixed exteriorLabel hA hE).mono fun ω ω' h => congrArg Prod.snd h)


end Core

theorem projection_sampling_error_le_inv_sq {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hNormOrOrbitWitness : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      by simp_all
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    nlinarith
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hNormOrOrbitWitness)]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by grind
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have hPositiveOrNonneg := inv_pos.2 hS0
  have hAlmostEverywhereCondition : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]
                                                        bound
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one hPositiveOrNonneg.le (by linarith) (by norm_num)) hAlmostEverywhereCondition
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  linarith


/-- Regular scale parameters imply the listed growth, inverse-power, sample-size, and prime-weight bounds. -/
theorem regular_scale_numeric_bounds {ω : PrimeWeightDistribution} {S G : ℝ} (h : ShiftScaleData ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, hFirstWitnessProperty, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hScalePowersLeGrowth : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ (by linarith) hk) hFirstWitnessProperty
  have hBaseScaleLeGrowth : S ≤ G := by simpa using hScalePowersLeGrowth 1 (by norm_num)
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hMeasurableRepresentativeEq : G ≤ G ^ 2 := by nlinarith
  have hTwiceNinthPowerLeTenth : 2 * S ^ 9 ≤ S ^ 10 := by
    nlinarith [pow_pos hS0 9]
  refine ⟨hS0, hIntegrandFormula, by nlinarith, ?_, le_trans (hScalePowersLeGrowth 3 (by norm_num)) hMeasurableRepresentativeEq, by nlinarith,
    le_trans (by
    nlinarith [pow_pos hS0 20]) (le_trans (hScalePowersLeGrowth 21 (by norm_num)) hMeasurableRepresentativeEq), ?_⟩
  · have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp (by grind)
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hIntegrandFormula (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem uniform_sampling_error_le_inv_scale {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have hNormOrOrbitWitness : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    bound
  have hsq := lt_of_lt_of_le (by positivity) hNormOrOrbitWitness
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have hTerminalRelation : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    nlinarith
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have hPositiveOrNonneg := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one hPositiveOrNonneg.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by ring
  linarith

/-- A uniform penalty on exceptional primes increases the weighted sum by at most that penalty times the exceptional weight bound. -/
theorem weighted_sum_add_exception_penalty_le (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.HasSmallExceptionalPrimeWeight ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    field_simp
  have hExceptionalPrimeEstimate : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp_all
          · simp [mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left (by
    unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ) hC
  rw [hsum, ω.prime_weights_sum_one, mul_one]
  linarith

theorem uniform_dependent_pair_fst {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → DigitSampleSpace → Γ α}
    {Q : (α : σ) → DigitSampleSpace → Δ α} (h : IsLocallyUniform fun o α => (E α o, Q α o)) : IsLocallyUniform fun o α => E α o :=
  DigitProbabilityLemmas.locally_uniform_fst_of_pair (E := fun o α => E α o) (E' := fun o α => Q α o)
    (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem uniform_sum_family_of_indep {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α => E α o) (h' : IsLocallyUniform fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : IsLocallyUniform fun o α => Sum.elim E E' α o := by
  convert (DigitProbabilityLemmas.locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm) using 1
  aesop



end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas
namespace PairedProfileSymmetry

/-- Identifies the two indices of Fin two with the two summands of a sum of unit types. -/
def finTwoUnitSumEquiv : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl


end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ThetaStepEstimates
open Shukta Shukta.DigitFiltrations MetricCone







theorem log_shift_radius_le_two_hundred_sq {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have hScalePositive : 0 < σ := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul hScalePositive.ne' (by positivity), Real.log_pow]
    simp
  have hls := Real.log_le_sub_one_of_pos hScalePositive
  nlinarith




private lemma scale_power_absorption_bounds {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hSecondDerivedBound : S ^ 4 = S * S ^ 3 := by ring
  have hScalePowerComparison := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [hSecondDerivedBound]
    bound
  nlinarith

/-- The cubed growth parameter controls the tolerances, height, total range and degree required for the shifted node construction. -/
theorem shift_parameters_le_cube {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G)
    (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (hScaledSizeComparison : Real.log Hn ≤ S) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G)
    (ht₀ : 1 ≤ t₀) (node_count_mul_scale_le_prime : k * t₀ = lam) (hLambdaLeG : lam ≤ G) (hFourLeShiftRadius : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, hFirstComponentRelation, hSecondComponentBound, hThousandLeScalePower⟩ := scale_power_absorption_bounds hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hScalePowTenBound : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hFirstWitnessProperty
  have hFourthLeTenth : S ^ 4 ≤ S ^ 10 := by nlinarith
  have hIntegrandFormula : (1 : ℝ) ≤ G := by linarith
  have hRequiredSideCondition : (0 : ℝ) < G := by linarith
  have hGLeCube : G ≤ G ^ 3 := by bound
  have hGroupVolumeUpper : 100 * G ≤ G ^ 2 := by
    nlinarith
  have hCubeEqMulSq : G ^ 3 = G * G ^ 2 := by ring
  have hGrowthLogNonneg := Real.log_nonneg hIntegrandFormula
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    bound
  · bound
  · nlinarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      by nlinarith
    rw [hCubeEqMulSq]
    exact mul_le_mul hLambdaLeG (by
      linarith) (by positivity) hRequiredSideCondition.le



/-- The scale separation hypotheses control the averaging loss, exceptional prime weight, approximation error and resulting range. -/
theorem theta_step_error_bounds {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (hInitialStepLeLambda : t₀ ≤ lam) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G) (hErrorRadiusGeFour : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with hScalarArgumentDef
  have hx0 : 0 < x := by simp_all
  have hx : x ≤ 1 / 100 := by
    rw [hScalarArgumentDef, ← one_div]
    bound
  have hScaleMulInvEqOne : S * x = 1 := by grind
  have hScalePowFiftyBound : 0 < S ^ 50 := by positivity
  have hRequiredSideCondition : 0 < G := lt_of_lt_of_le hScalePowFiftyBound hFirstWitnessProperty
  have hIntegrability : G⁻¹ ≤ x ^ 50 := by
    rw [hScalarArgumentDef, inv_pow]
    bound
  have hInvGNonneg : 0 ≤ G⁻¹ := by positivity
  have hFourthPowerScaleComparison : 0 < S ^ 4 := by positivity
  have hPositiveOrNonneg : 0 < t₀ := lt_of_lt_of_le hFourthPowerScaleComparison ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [hScalarArgumentDef, inv_pow]
    bound
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ hPositiveOrNonneg hInitialStepLeLambda).trans hti
  have hIntersectionBasisIndependent : 0 ≤ lam⁻¹ := by bound
  have hPowerBudgetComparison : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      simp_all
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      by bound
    have h4 : S ^ 7 * x ^ 8 = x := by
      grind
    grind
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have hKMulInvGLeOne : k * G⁻¹ ≤ 1 := by
        bound
      nlinarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have hInverseNinthPowerBound : 0 < x ^ 9 := by positivity
      have hExponentFortyComparison : x ^ 40 ≤ 1 := by bound
      have hPowFortyOneBound : x ^ 41 ≤ x := by
        nlinarith
      nlinarith
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      nlinarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      grind
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := by simp_all
      linarith
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := by bound
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := by bound
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  linarith


end ShuktaAnalysis.ThetaStepEstimates
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace IsSplitCodimOne


variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]


private theorem uniform_event_prob_mono {A B : DigitSampleSpace → Prop} (h : ∀ o, A o → B o) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono fun o ho => h o ho

private theorem event_prob_or_le_add (A B : DigitSampleSpace → Prop) : uniformEventProb (fun o => A o ∨ B o) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le {ω | A ω} {ω | B ω}















theorem uniform_prob_ne_triangle {Γ : Type} (A B C : DigitSampleSpace → Γ) :
    uniformEventProb (fun o => A o ≠ C o) ≤ uniformEventProb (fun o => A o ≠ B o) + uniformEventProb (fun o => C o ≠ B o) := by
  refine le_trans (uniform_event_prob_mono (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (event_prob_or_le_add _ _)
  grind


end IsSplitCodimOne
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]










end ShuktaAnalysis
end
end
end
section
@[expose] public section
noncomputable section

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open ShuktaAnalysis.StepBoxUnion

/-- Packages asymptotic parameter inequalities governing the prime-window amplification and step-box approximation regime. -/
structure PrimeWindowRegime (κ : ℕ) (ω : PrimeWeightDistribution) (g : IsScaledIntegral) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  weight_regularity : ShiftScaleData ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  log_bound_ge_two_hundred : 200 ≤ ℓ
  log_bound_pow_le_mesh : (200 * ℓ) ^ κ ≤ m
  exponent_ge_ten : 10 ≤ κ
  mesh_pow_le_scale : (m : ℝ) ^ (40 * κ) ≤ S
  log_scale_le_log_bound : Real.log S ≤ ℓ
  log_budget_le_log_bound : Real.log G ≤ ℓ
  log_prime_le_log_bound : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.HasShortIntervalPrimeSupport Y (S ^ κ)⁻¹
  window_scale_pow_le_cutoff : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  window_scale_pow_le_total_weight : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  window_top_pow_four_le_budget : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  scale_grid_span_pow_le_beta : (S * g.gridRatioPower L) ^ κ ≤ g.β
  scale_pow_le_arity : S ^ κ ≤ k
  two_mul_band_le_arity_grid : 2 * (m * wd) ≤ k * g.gridEndpoint L
  arity_mul_mesh_sq_le_grid_span : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.gridRatioPower L
  six_mul_top_le_grid_product : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.gridRatioPower L * g.gridEndpoint L
  arity_scale_pow_le_beta : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  half_width_le_window_log_width : g.gridEndpoint L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  log_step_le_one_fiftieth : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  mesh_pow_six_le_two_pow : (m : ℝ) ^ 6 ≤ 2 ^ h
  two_pow_channels_le : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  one_le_lower_index : 1 ≤ L

/-- States that modulus q is large enough for n-level prime shifts and satisfies the logarithmic upper bound. -/
def IsAdmissibleShiftModulus (κ : ℕ) (ω : PrimeWeightDistribution) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

/-- Computes the normalized window scale for band index B. -/
def bandNormalizedScale (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  boxIntercept B * boxScale (stepBandLimit m) * r * wd / (2 * B)

/-- Sums weighted logarithmic weak-reduction contributions across all step bands from 2 to m/4 - 1. -/
def bandLogReductionSum (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (stepBandLimit m), Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
    AdjacentProfileAveraging.geometricIteration (triangularSlopeExpression k (bandNormalizedScale m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (core_existence_of_weak_reduction B) i

end ShuktaAnalysis

namespace ShuktaAnalysis
namespace RegimeBounds

section RegimeArithmetic
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem regime_basic (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    1 ≤ S ∧ (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ 1 ≤ g.gridRatioPower L := by
  have := le_self_pow₀ (by linarith [hScaleControls.log_bound_ge_two_hundred] : 1 ≤ 200 * ℓ) (show κ ≠ 0 by have := hScaleControls.exponent_ge_ten; omega)
  exact ⟨by linarith [hScaleControls.weight_regularity.1], by linarith [hScaleControls.m_ge],
    by linarith [hScaleControls.log_bound_pow_le_mesh, hScaleControls.log_bound_ge_two_hundred], Real.one_le_exp (by bound [g.log_step_pos])⟩

theorem scale_pow_ten_le_width (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  obtain ⟨hs, hm, -, hg⟩ := regime_basic hScaleControls
  have hw := hScaleControls.half_width_le_window_log_width
  simp only [IsScaledIntegral.gridEndpoint, mul_assoc] at hw
  calc
    _ ≤ S ^ κ := pow_le_pow_right₀ hs hScaleControls.exponent_ge_ten
    _ ≤ (S * g.gridRatioPower L) ^ κ := by bound
    _ ≤ g.β := hScaleControls.scale_grid_span_pow_le_beta
    _ ≤ _ := le_trans (by bound [g.base_scale_pos.le]) hw

/-- Derives ShiftData and the prime-power lower bound from an admissible shift modulus. -/
theorem shift_data_of_admissible_modulus (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ShiftData ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hs := hScaleControls.weight_regularity.1
  obtain ⟨hs1, hm, hL, -⟩ := regime_basic hScaleControls
  set x := (m : ℝ)
  have hk := hScaleControls.exponent_ge_ten
  have hl := hScaleControls.log_bound_ge_two_hundred
  set X := 4 * (x ^ 2 * wd) * S
  have hw := scale_pow_ten_le_width hScaleControls
  have hw0 := (by positivity : 0 ≤ S ^ 10).trans hw
  have hX : S ^ 10 ≤ X := hw.trans (by
    dsimp [X]
    rw [← mul_assoc, mul_right_comm _ wd, mul_comm _ wd]
    bound)
  have hb : 8 * S ^ 40 ≤ X ^ κ := calc
    _ ≤ S ^ 41 := by
      have : (8 : ℝ) ≤ S := by linarith
      linear_combination S ^ 40 * this
    _ ≤ (S ^ 10) ^ κ := by rw [← pow_mul]; gcongr; omega
    _ ≤ _ := by gcongr
  have hlog : Real.log q ≤ S := by
    have : x ^ 3 ≤ x ^ (40 * κ) := by gcongr; omega
    have : x * ℓ ^ 2 ≤ x * x ^ 2 := by gcongr
    linarith [hq.2, hScaleControls.mesh_pow_le_scale]
  have hp : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    rw [mul_assoc, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (hq.1 P hP)
  refine ⟨fun _ => ⟨hlog, fun P hP => ?_⟩, hp⟩
  apply le_trans _ (hp P hP)
  gcongr <;> norm_num

theorem admissible_shift_modulus_mono (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd n q) : IsAdmissibleShiftModulus κ' ω m ℓ S wd n q := by
  obtain ⟨hs, hm, -⟩ := regime_basic hScaleControls
  have hw := (one_le_pow₀ hs).trans (scale_pow_ten_le_width hScaleControls)
  exact ⟨fun P hP => le_trans (by gcongr; bound) (hq.1 P hP), hq.2⟩

theorem admissible_shift_modulus_level_one (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q) : IsAdmissibleShiftModulus κ ω m ℓ S wd 1 q := by
  have hm : 10 ^ 6 ≤ m := by exact_mod_cast hScaleControls.m_ge
  have := hScaleControls.weight_regularity.1
  have hw := (by positivity : 0 ≤ S ^ 10).trans (scale_pow_ten_le_width hScaleControls)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_le
  gcongr
  omega

/-- Establishes five quantitative error-budget inequalities for multi-channel approximation in the prime-window regime. -/
theorem channel_error_budget_bounds (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  obtain ⟨hS1, hx1, hlx, -⟩ := regime_basic hScaleControls
  set x := (m : ℝ)
  set a : ℝ := 2 ^ h
  let u := (x ^ 24)⁻¹
  have hx : (10 : ℝ) ^ 6 ≤ x := hScaleControls.m_ge
  have hk := hScaleControls.exponent_ge_ten
  have hl := hScaleControls.log_bound_ge_two_hundred
  have ha1 : a ≤ 2 * x ^ 6 := hScaleControls.two_pow_channels_le
  set A := a * (x ^ 30)⁻¹
  set B := a ^ 2 * (x ^ 38)⁻¹
  have ha2 := pow_le_pow_left₀ (by positivity) ha1 2
  obtain ⟨ha, hb⟩ : A ≤ 2 * u ∧ B ≤ 4 * u := by
    constructor <;> dsimp [A, B, u] <;> field_simp <;>
      linarith [pow_le_pow_right₀ hx1 (by decide : 12 ≤ 14)]
  have he' : e ≤ u := he.trans (inv_anti₀ (by positivity) (by gcongr; norm_num))
  have hs : S⁻¹ ≤ u :=
    inv_anti₀ (by positivity) ((pow_le_pow_right₀ hx1 (by omega)).trans hScaleControls.mesh_pow_le_scale)
  have hu1 : u ≤ 100⁻¹ :=
    inv_anti₀ (by norm_num) ((by linarith : 100 ≤ x).trans (le_self_pow₀ hx1 (by decide)))
  simp only [div_eq_mul_inv, one_mul, inv_pow, ← pow_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> try linarith
  let E := 2 * A + B + 7 * S⁻¹ + e
  have hE' : E ≤ 16 * u := by linarith
  have hstep : (10 : ℝ) ^ 4 * a ^ 2 * E * (2 * x * ℓ) ≤ (x ^ 4)⁻¹ / 2 := calc
    _ ≤ 10 ^ 4 * (2 * x ^ 6) ^ 2 * (16 * u) * (2 * x * x) := by gcongr
    _ ≤ _ := by
      have := pow_le_pow_left₀ (by norm_num) hx 6
      dsimp [u]
      field_simp
      linarith
  linear_combination a ^ 2 * hstep

/-- Bounds the combined multi-channel degree budgets below G and their square below the total prime weight. -/
theorem channel_budget_le_total_weight (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  obtain ⟨hs, hx, -, hg⟩ := regime_basic hScaleControls
  set x := (m : ℝ)
  set a : ℝ := 2 ^ h
  set logBase := 200 * ℓ
  set p := logBase ^ κ
  have hk := hScaleControls.exponent_ge_ten
  have hl := hScaleControls.log_bound_ge_two_hundred
  have hl1 : 1 ≤ logBase := by linarith
  have ha2 : a ^ 2 ≤ 4 * x ^ 12 := by
    linarith only [pow_le_pow_left₀ (by positivity) hScaleControls.two_pow_channels_le 2]
  have hks : S ^ 4 ≤ (k : ℝ) := (pow_le_pow_right₀ hs (by omega)).trans hScaleControls.scale_pow_le_arity
  have hk1 := (one_le_pow₀ hs).trans hks
  have hwg := hScaleControls.half_width_le_window_log_width
  simp only [IsScaledIntegral.gridEndpoint, mul_assoc] at hwg
  have hws : S ^ 31 ≤ wd := calc
    _ ≤ (S ^ 4) ^ κ := by rw [← pow_mul]; gcongr; omega
    _ = 1 * (S ^ 4 * 1) ^ κ := by simp
    _ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ := by gcongr
    _ ≤ g.β := hScaleControls.arity_scale_pow_le_beta
    _ ≤ _ := le_trans (by bound [g.base_scale_pos.le]) hwg
  have hw := (one_le_pow₀ hs).trans hws
  have hwd : x ^ 16 ≤ wd := (pow_le_pow_right₀ hx (by omega)).trans <|
    hScaleControls.mesh_pow_le_scale.trans <| (le_self_pow₀ hs (by decide)).trans hws
  have hD : 256 * wd ^ 2 ≤ G := by
    have : wd ^ 4 ≤ (x ^ 2 * wd) ^ 4 := by gcongr; rw [mul_comm]; bound
    linarith [pow_le_pow_right₀ hw (by decide : 2 ≤ 4),
      hScaleControls.window_top_pow_four_le_budget]
  rw [pow_add]
  set c := logBase ^ 3
  have hpmax : p ≤ x := hScaleControls.log_bound_pow_le_mesh
  have hcmax : c ≤ x := (pow_le_pow_right₀ hl1 (by omega)).trans hpmax
  have hc : 11 ≤ c :=
    (by linarith : (11 : ℝ) ≤ logBase).trans (le_self_pow₀ hl1 (by decide))
  let v := a ^ 2 * (x * wd)
  let b := v * (x * p)
  have hC : b * c ≤ 4 * wd ^ 2 := calc
    _ ≤ (4 * x ^ 12) * (x * wd) * (x * x) * x := by dsimp [b, v]; gcongr
    _ ≤ _ := by linear_combination (4 * wd) * hwd
  have hB : b ≤ 4 * wd ^ 2 := (le_mul_of_one_le_right (by positivity) (by linarith)).trans hC
  have hM : v ≤ b := by dsimp [b, p]; bound
  have hW : wd ≤ v := by
    dsimp [v, a]
    rw [← mul_assoc, mul_comm _ wd]
    bound
  have hw2 : wd ≤ wd ^ 2 := le_self_pow₀ hw (by decide)
  have hS30 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hs (by decide)
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ b by positivity)]
  · calc
      _ ≤ G ^ 2 := by
        gcongr
        linarith
      _ ≤ G ^ 1000 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := hScaleControls.weight_regularity.2.2.2

end RegimeArithmetic

end RegimeBounds

theorem PrimeWindowRegime.mono {κ κ' : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    PrimeWindowRegime κ ω g L m h k Y ℓ S G wd := by
  obtain ⟨hS, hm, -, hp⟩ := RegimeBounds.regime_basic hR
  have hSp := one_le_mul_of_one_le_of_one_le hS hp
  have hkS := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hS).trans hR.scale_pow_le_arity) hS
  have hj : 1 ≤ g.gridEndpoint L :=
    one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hSp).trans hR.scale_grid_span_pow_le_beta) hp
  have hw := (one_le_pow₀ hS).trans (RegimeBounds.scale_pow_ten_le_width hR)
  have hb : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    nlinarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm) hw]
  have hl : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.log_bound_ge_two_hundred]
  exact { hR with
    exponent_ge_ten := hκ
    log_bound_pow_le_mesh := hR.log_bound_pow_le_mesh.trans' (by gcongr)
    mesh_pow_le_scale := hR.mesh_pow_le_scale.trans' (by gcongr <;> omega)
    thin := fun P hP => (hR.thin P hP).imp_right (·.trans (by gcongr))
    window_scale_pow_le_cutoff := hR.window_scale_pow_le_cutoff.trans' (by gcongr)
    window_scale_pow_le_total_weight := hR.window_scale_pow_le_total_weight.trans' (by gcongr)
    scale_grid_span_pow_le_beta := hR.scale_grid_span_pow_le_beta.trans' (by gcongr)
    scale_pow_le_arity := hR.scale_pow_le_arity.trans' (by gcongr)
    arity_scale_pow_le_beta := hR.arity_scale_pow_le_beta.trans' (by gcongr)
    half_width_le_window_log_width := hR.half_width_le_window_log_width.trans' (by gcongr <;> omega) }

end ShuktaAnalysis

namespace ShuktaAnalysis.FiniteResidueProbabilities
open MeasureTheory
open scoped BigOperators
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

/-- Applies psi to X mod s below threshold s * u and falls back to F above it. -/
def uniformModCoupling {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : DigitSampleSpace → ZMod r) (F : DigitSampleSpace → Γ) : DigitSampleSpace → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem dependsOn_uniform_mod_coupling {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : DigitSampleSpace → ZMod r} {F : DigitSampleSpace → Γ}
    {I J : Finset RichIndex} (hX : DependsOn X ↑I) (hF : DependsOn F ↑J) :
    DependsOn (uniformModCoupling s u ψ X F) ↑(I ∪ J) := by
  intro x y h
  simp only [uniformModCoupling, hX fun i hi => h i (Finset.mem_union_left _ hi),
    hF fun i hi => h i (Finset.mem_union_right _ hi)]

/-- Shows that the rejection-coupled modular reduction variable is uniformly distributed. -/
theorem uniform_mod_coupling_is_uniform {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (hThirdDirectionNe : s * u ≤ r) {ψ : ℕ → Γ} (hp : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : DigitSampleSpace → ZMod r} {F : DigitSampleSpace → Γ} (hX : IsLocallyUniform X) (hF : IsLocallyUniform F) (hSecondDecodeError : Indep X F) :
    IsLocallyUniform (uniformModCoupling s u ψ X F) := by
  have hloc := hX.1.commonRefinement hF.1
  have hs0 : 0 < s := hs ▸ Fintype.card_pos_iff.2 ⟨F fun _ => 0⟩
  refine ⟨hloc.local_of_determined_by fun ω w h => by simp_all [commonRefinement, uniformModCoupling], fun c => ?_⟩
  obtain ⟨v0, hv0, hPsiValEq, huniq⟩ := hp c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.local_of_determined_by fun ω w h => by simp_all [commonRefinement]
  rw [fin_prob_congr (B := fun ω => ((X ω).val < s * u ∧ (X ω).val % s = v0) ∨ s * u ≤ (X ω).val ∧ F ω = c) fun ω => ?_,
    uniform_event_prob_disjoint_union hB fun ω h h' => by omega, modular_approximation_bound hX (fun v => v < s * u ∧ v % s = v0),
    show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v0) =
      (Finset.range (s * u)).filter (fun v => v % s = v0) by ext v; simp; omega, card_range_mod_eq_of_mul hv0,
    event_prob_mul_of_indep hSecondDecodeError (fun x => s * u ≤ x.val) (· = c), uniform_prob_zmod_val_ge hX hThirdDirectionNe,
    hF.2 c, hs, Nat.cast_sub hThirdDirectionNe]
  · field_simp [NeZero.ne r, hs0.ne']
    push_cast
    ring
  simp only [uniformModCoupling]
  split_ifs with h
  · simp only [h, true_and, not_le.2 h, false_and, or_false]
    exact ⟨huniq _ (Nat.mod_lt _ hs0), fun e => e ▸ hPsiValEq⟩
  · simp [h, not_lt.1 h]

end ShuktaAnalysis.FiniteResidueProbabilities

namespace ShuktaAnalysis
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas ShuktaAnalysis.FiniteResidueProbabilities

/-- Splits a uniform mod-q variable into sqrt(q)-scale components with coupled low-modulus approximations. -/
theorem exists_sqrt_modulus_splitting {q b k q₀ q' : ℕ} [NeZero q] [NeZero q₀] [NeZero q'] (hb : 2 ≤ b) (hbq : b ^ 4 ≤ q)
    (hq₀ : q₀ = Nat.sqrt q * b) (hq' : q' = q / Nat.sqrt q) {L : DigitSampleSpace → ZMod q} (hL : IsLocallyUniform L) :
    ∃ (X : DigitSampleSpace → ZMod q₀) (Y : DigitSampleSpace → ZMod q'), IsLocallyUniform (commonRefinement X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ b → ∃ E E₀ : DigitSampleSpace → ZMod m,
        IsLocallyUniform (commonRefinement E E₀) ∧ Indep E₀ (commonRefinement (liftModularBasisVector L) E) ∧
        uniformEventProb (fun ω => E ω ≠ reduceIntVariable m (liftModularBasisVector L) ω) ≤ (m : ℝ) / q ∧
        uniformEventProb (fun ω => E₀ ω ≠ reduceIntVariable m (liftModularBasisVector Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → uniformEventProb (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          reduceIntVariable m (liftModularBasisVector (shiftBy X fun ω' => -(v : ℤ) * liftModularBasisVector Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q with hAuxiliaryCutoffDef
  have hBaseSqLeSqrt : b ^ 2 ≤ Q := Nat.le_sqrt.2 (by nlinarith)
  have hBaseLeQ : b ≤ Q := le_trans (by nlinarith) hBaseSqLeSqrt
  have hProjectorSquare : Q * Q ≤ q := Nat.sqrt_le q
  have hSqrtLeQuot : Q ≤ q' := hq' ▸ (Nat.le_div_iff_mul_le (by omega)).2 hProjectorSquare
  have hSqrtMulQuotLe : Q * q' ≤ q := hq' ▸ Nat.mul_div_le q Q
  have hQuotLeTwoSqrt : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    have := Nat.lt_succ_sqrt q
    rw [← hAuxiliaryCutoffDef, Nat.succ_eq_add_one] at this
    nlinarith
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, coordSetC, hScalarImageClosed, hCUniform, hCDepSupport⟩ := exists_fresh_uniform_block (ZMod b) I
  have hApproximationErrorLe := depends_on_of_realizes_base_block hCDepSupport
  obtain ⟨tagInvariantSpliceProduct, hWeightedVarianceTerm, hDerivedBoundOrVanishing, hFallbackABUnif, hFallbackABSupport⟩ := exists_fresh_uniform_block (ZMod Q × ZMod q') (I ∪ coordSetC)
  have hFallbackABDep := depends_on_of_realizes_base_block hFallbackABSupport
  have hReducedNodeDistLe := Finset.disjoint_union_left.1 hDerivedBoundOrVanishing
  let divModPairMap := fun v : ℕ => (((v % Q : ℕ) : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  let AB := uniformModCoupling (Q * q') 1 divModPairMap L tagInvariantSpliceProduct
  have hABUniform : IsLocallyUniform AB := uniform_mod_coupling_is_uniform (by simp [ZMod.card]) (by simpa using hSqrtMulQuotLe) (by
      rintro ⟨a, valuationTableBits⟩
      have ha := ZMod.val_lt a
      refine ⟨a.val + Q * valuationTableBits.val, by nlinarith [Nat.mul_le_mul_left Q (ZMod.val_lt valuationTableBits)], ?_, ?_⟩
      · simp [divModPairMap, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by omega : 0 < Q),
          Nat.div_eq_of_lt ha]
      · rintro v' hv' ⟨⟩
        rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul hv'), Nat.mod_add_div]) hL hFallbackABUnif
    (indep_of_disjoint_coordinate_support hI hFallbackABDep hReducedNodeDistLe.1)
  have hABDependsOn : DependsOn AB _ := dependsOn_uniform_mod_coupling hI hFallbackABDep
  let A := fun ω => (AB ω).1
  let B := fun ω => (AB ω).2
  let X := fun ω => (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y := fun ω => B ω - (((C ω).val : ℕ) : ZMod q')
  have hABCPairUnif : IsLocallyUniform (commonRefinement AB C) := locally_uniform_pair_iff.2 ⟨hABUniform, hCUniform, indep_of_disjoint_coordinate_support hABDependsOn hApproximationErrorLe (Finset.disjoint_union_left.2 ⟨hScalarImageClosed, hReducedNodeDistLe.2.symm⟩)⟩
  have hlt : ∀ (a : ZMod Q) (c : ZMod b), a.val + Q * c.val < q₀ := fun a c => by
    rw [hq₀]
    nlinarith [ZMod.val_lt a, Nat.mul_le_mul_left Q (ZMod.val_lt c)]
  let G := fun x : (ZMod Q × ZMod q') × ZMod b =>
    (((x.1.1.val + Q * x.2.val : ℕ) : ZMod q₀), x.1.2 - ((x.2.val : ℕ) : ZMod q'))
  refine ⟨X, Y, locally_uniform_comp_equiv hABCPairUnif (Equiv.ofBijective G ((Fintype.bijective_iff_surjective_and_card G).2 ⟨by
      rintro ⟨x, y⟩
      have := Nat.div_lt_of_lt_mul (hq₀ ▸ x.val_lt : x.val < Q * b)
      refine ⟨(((x.val : ZMod Q), y + ((x.val / Q : ℕ) : ZMod q')), (x.val / Q : ℕ)), ?_⟩
      simp only [G, ZMod.val_natCast, Nat.mod_eq_of_lt this, Nat.mod_add_div, ZMod.natCast_zmod_val, add_sub_cancel_right], by
    simp only [Fintype.card_prod, ZMod.card, hq₀]
    ring⟩)), ?_⟩
  intro m _ hmb
  have hm0 := NeZero.pos m
  obtain ⟨PositiveSubspaceTerm, coordSetFE, hLowerDigitsReconstruct, hFallbackEUnif, hFallbackEDep⟩ := exists_fresh_uniform_block (ZMod m) (I ∪ coordSetC ∪ hWeightedVarianceTerm)
  have hFallbackEDepends := depends_on_of_realizes_base_block hFallbackEDep
  obtain ⟨FC, JD, hSeparatingWitness, hFallbackCUnif, hFallbackCSupport⟩ := exists_fresh_uniform_block (ZMod m) (I ∪ coordSetC ∪ hWeightedVarianceTerm ∪ coordSetFE)
  have hFallbackCDep := depends_on_of_realizes_base_block hFallbackCSupport
  have hPsiSpec : ∀ c : ZMod m, ∃ v, v < m ∧ (v : ZMod m) = c ∧ ∀ v', v' < m → (v' : ZMod m) = c → v' = v :=
    fun c => ⟨c.val, c.val_lt, c.natCast_zmod_val, fun v' hv' e => by rw [← e, ZMod.val_cast_of_lt hv']⟩
  let E := uniformModCoupling m (q / m) Nat.cast L PositiveSubspaceTerm
  let coupledCMod := uniformModCoupling m (b / m) Nat.cast C FC
  let E0 := fun ω => (((B ω).val : ℕ) : ZMod m) - coupledCMod ω
  have hCoupledCModUnif : IsLocallyUniform coupledCMod := uniform_mod_coupling_is_uniform (ZMod.card m) (Nat.mul_div_le b m) hPsiSpec hCUniform hFallbackCUnif
    (indep_of_disjoint_coordinate_support hApproximationErrorLe hFallbackCDep (Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) hSeparatingWitness))
  have hEDependsOn : DependsOn E _ := dependsOn_uniform_mod_coupling hI hFallbackEDepends
  have hCoupledCModDep : DependsOn coupledCMod _ := dependsOn_uniform_mod_coupling hApproximationErrorLe hFallbackCDep
  let Z := fun ω => ((liftModularBasisVector L ω, E ω), B ω)
  have hSlopeRegularity : DependsOn Z ↑(I ∪ coordSetFE ∪ hWeightedVarianceTerm) := by
    intro x y h
    simp only [Z, liftModularBasisVector, B, hI fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)),
      hEDependsOn fun i hi => h i (Finset.mem_union_left _ hi), hABDependsOn fun i hi => h i (by simp at hi ⊢; tauto)]
  have hSubgradBound := Indep.shearTransform hCoupledCModUnif (indep_of_disjoint_coordinate_support hCoupledCModDep hSlopeRegularity (by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, disjoint_comm] at *
    tauto)) fun z => Equiv.subLeft (z.2.val : ZMod m)
  refine ⟨E, E0, locally_uniform_pair_iff.2 ⟨uniform_mod_coupling_is_uniform (ZMod.card m) (Nat.mul_div_le q m) hPsiSpec hL hFallbackEUnif
    (indep_of_disjoint_coordinate_support hI hFallbackEDepends (Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) hLowerDigitsReconstruct)), hSubgradBound.1,
    (Indep.mono hSubgradBound.2 (determined_by_refl E0) fun ω w h => congrArg (fun z => z.1.2) h).symm⟩,
    Indep.mono hSubgradBound.2 (determined_by_refl E0) fun ω w h => congrArg Prod.fst h, ?_⟩
  have hLE : ∀ ω, (L ω).val < m * (q / m) → E ω = ((L ω).val : ZMod m) := by
    intro ω h
    simp only [E, uniformModCoupling, if_pos h, ZMod.natCast_mod]
  have hCoupledCModEq : ∀ ω, (C ω).val < m * (b / m) → coupledCMod ω = ((C ω).val : ZMod m) := by
    intro ω h
    simp only [coupledCMod, uniformModCoupling, if_pos h, ZMod.natCast_mod]
  have hY : ∀ ω, (C ω).val ≤ (B ω).val → liftModularBasisVector Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    intro ω h
    have e : Y ω = (((B ω).val - (C ω).val : ℕ) : ZMod q') := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    simp only [liftModularBasisVector]
    rw [e, ZMod.val_cast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt _))]
  have hModulusPositive := NeZero.pos q
  have hNonzeroSizeLowerBound : 0 < b := by omega
  have hProbLTailSqrt : uniformEventProb (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [uniform_prob_zmod_val_ge hL hSqrtMulQuotLe]
    apply cast_div_le_div_of_nat_cross_mul hModulusPositive hNonzeroSizeLowerBound
    have h1 : q - Q * q' < Q := by
      rw [hq', ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt _ (by omega)
    nlinarith [Nat.mul_le_mul_right b h1.le, Nat.mul_le_mul_left Q hBaseLeQ, Nat.le_mul_of_pos_left q hm0]
  have hTail : ∀ {r : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r}, IsLocallyUniform X →
      uniformEventProb (fun ω => m * (r / m) ≤ (X ω).val) ≤ (m : ℝ) / r := fun hX => by
    rw [uniform_prob_zmod_val_ge hX (Nat.mul_div_le _ m)]
    exact cast_div_le_div_of_nat_cross_mul (NeZero.pos _) (NeZero.pos _) (Nat.mul_le_mul_right _ (by rw [← Nat.mod_eq_sub_mul_div]; exact (Nat.mod_lt _ hm0).le))
  have hDivModLeDivBase : (m : ℝ) / q ≤ (m : ℝ) / b :=
    cast_div_le_div_of_nat_cross_mul hModulusPositive hNonzeroSizeLowerBound (Nat.mul_le_mul_left _ (by nlinarith : b ≤ q))
  have hProbBLtC : uniformEventProb (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (uniform_event_prob_mono2 fun ω h => h.trans (ZMod.val_lt _)).trans ?_
    rw [uniform_prob_zmod_val_lt (locally_uniform_snd_of_pair (E := A) (E' := B) hABUniform) (hBaseLeQ.trans hSqrtLeQuot)]
    apply cast_div_le_div_of_nat_cross_mul (NeZero.pos _) hNonzeroSizeLowerBound
    nlinarith [Nat.le_mul_of_pos_left q' hm0]
  have hProbCLtTwoK : uniformEventProb (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · simp [uniform_prob_zmod_val_lt hCUniform h]
    · refine (finite_entropy_formula _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast hNonzeroSizeLowerBound)]
      norm_cast
      omega
  have hDivBaseNonneg : 0 ≤ (m : ℝ) / b := by positivity
  refine ⟨?_, ?_, fun v statusFlagWeight => ?_⟩
  · refine (uniform_event_prob_mono2 fun ω h => ?_).trans (hTail hL)
    by_contra! hc
    exact h (by rw [hLE ω hc]; simp [reduceIntVariable, liftModularBasisVector])
  · refine (uniform_event_prob_mono2 fun ω h => ?_).trans (((uniform_event_prob_union_le _ _).trans (add_le_add hProbBLtC (hTail hCUniform))).trans ?_)
    · by_contra! hc
      refine h ?_
      simp only [E0, reduceIntVariable]
      rw [hCoupledCModEq ω hc.2, hY ω hc.1, Int.cast_natCast, Nat.cast_sub hc.1]
    · simp only [mul_div_assoc]
      linarith
  refine (uniform_event_prob_mono2 fun ω h => ?_).trans
    (((uniform_event_prob_union_le _ _).trans (add_le_add ((uniform_event_prob_union_le _ _).trans
      (add_le_add ((uniform_event_prob_union_le _ _).trans (add_le_add ((uniform_event_prob_union_le _ _).trans
        (add_le_add hProbLTailSqrt (hTail hL))) (hTail hCUniform))) hProbBLtC)) hProbCLtTwoK)).trans ?_)
  · by_contra! hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    refine h ?_
    have hl : (L ω).val = (A ω).val + Q * (B ω).val := by
      have h' : (L ω).val < Q * q' * 1 := by simpa using h1
      simp only [A, B, AB, uniformModCoupling, if_pos h', Nat.mod_eq_of_lt h1, divModPairMap]
      rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul h1)]
      exact (Nat.mod_add_div _ _).symm
    have hBValLtQuot := ZMod.val_lt (B ω)
    have hCoordinateErrorBound : v * ((B ω).val - (C ω).val) ≤ (A ω).val + Q * (C ω).val := by
      nlinarith [Nat.mul_le_mul statusFlagWeight (show (B ω).val - (C ω).val ≤ 2 * Q by omega), Nat.mul_le_mul_left Q h5]
    have hSubgradBound : shiftBy X (fun w => -(v : ℤ) * liftModularBasisVector Y w) ω =
        (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod q₀) := by
      show X ω + ((-(v : ℤ) * liftModularBasisVector Y ω : ℤ) : ZMod q₀) = _
      rw [hY ω h4, Nat.cast_sub hCoordinateErrorBound]
      simp only [X]
      push_cast
      ring
    show _ = (((shiftBy X _ ω).val : ℤ) : ZMod m)
    rw [hSubgradBound, ZMod.val_cast_of_lt ((Nat.sub_le _ _).trans_lt (hlt (A ω) (C ω))), Int.cast_natCast, hLE ω h2]
    simp only [E0]
    rw [hCoupledCModEq ω h3, hl, Nat.cast_sub hCoordinateErrorBound, Nat.cast_mul, Nat.cast_sub h4]
    push_cast
    ring
  · simp only [add_div, mul_div_assoc]
    linarith

open MeasureTheory

theorem trimmed_weight_indicator (k : ℕ) (s : Set ℝ) (f : ℝ → ℝ≥0) :
    dampedDigitWeight k (s.indicator f) = s.indicator (dampedDigitWeight k f) := by
  funext μ
  by_cases h : μ ∈ s <;> simp [dampedDigitWeight, h]

theorem restrict_digit_interval_div_eq_smul (p : ℕ) (γ : ℝ → ℝ≥0) (c : ℝ≥0) : restrictToDigitInterval p (fun μ => γ μ / c) = c⁻¹ • restrictToDigitInterval p γ := by
  funext μ
  by_cases h : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p <;> simp [restrictToDigitInterval, h, div_eq_inv_mul]

theorem measurable_trimmed_weight (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (dampedDigitWeight k f) := by
  unfold dampedDigitWeight
  exact (hf.sub (measurable_real_toNNReal.div_const _)).max (hf.div_const _)

theorem trimmed_weight_le (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : dampedDigitWeight k f μ ≤ f μ :=
  max_le tsub_le_self (NNReal.half_le_self _)

theorem trimmed_weight_eq_zero_of_eq_zero {k : ℕ} {f : ℝ → ℝ≥0} {μ : ℝ} (h : f μ = 0) : dampedDigitWeight k f μ = 0 :=
  le_antisymm (h ▸ trimmed_weight_le k f μ) bot_le

theorem isDigitWeight_of_measurable_le {p : ℕ} {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    IsDigitWeight p γ :=
  ⟨hγ, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB μ⟩⟩

theorem measurable_piecewise_fst_threshold {p : ℕ} (hDigitIntervalMeasurable : Shukta.DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0}
    (hγ : Measurable γ) : Measurable (restrictToDigitInterval p γ) := by
  unfold restrictToDigitInterval
  rw [hDigitIntervalMeasurable]
  exact hγ.indicator measurableSet_Ioo

theorem integrable_bounded_supported_weight {γ : ℝ → ℝ≥0} (hg : Measurable γ) {l : ℝ} (hWeightLeL : ∀ μ, (γ μ : ℝ) ≤ l)
    (hsupp : ∀ μ, γ μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) : Integrable fun μ => (γ μ : ℝ) := by
  refine (Measure.integrableOn_of_bounded (M := l) (by simp) hg.coe_nnreal_real.aestronglyMeasurable
    (.of_forall fun μ => by simpa [Real.norm_eq_abs] using hWeightLeL μ) : IntegrableOn _ (Set.Icc 1 (2 * l))).integrable_of_forall_notMem_eq_zero
    fun μ hx => not_not.1 fun h => hx (hsupp μ fun h0 => h (by simp [h0]))

/-- Replaces the restricted trimmed-weight deficit integral on [1, p) by the full real-line difference. -/
theorem integral_trimmed_restricted_sub_eq {p : ℕ} (hDigitIntervalMeasurable : Shukta.DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) (k : ℕ) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l))
    (hBarycenterTranslationEq : 2 * l < p) :
    ∫ μ in Set.Ico (1 : ℝ) p, (2 * (dampedDigitWeight k (restrictToDigitInterval p f) μ : ℝ) - restrictToDigitInterval p f μ) =
      2 * (∫ μ, (dampedDigitWeight k f μ : ℝ)) - ∫ μ, (f μ : ℝ) := by
  have hDigitPairRegularity : Integrable fun μ => (dampedDigitWeight k f μ : ℝ) :=
    integrable_bounded_supported_weight (measurable_trimmed_weight k hf) (fun μ => le_trans (by exact_mod_cast trimmed_weight_le k f μ) (hfl μ))
      fun μ h => hsupp μ fun h0 => h (trimmed_weight_eq_zero_of_eq_zero h0)
  calc _ = ∫ μ in Set.Ioo (1 : ℝ) p, (2 * (dampedDigitWeight k (restrictToDigitInterval p f) μ : ℝ) - restrictToDigitInterval p f μ) :=
        setIntegral_congr_set Ioo_ae_eq_Ico.symm
    _ = ∫ μ in Set.Ioo (1 : ℝ) p, (2 * (dampedDigitWeight k f μ : ℝ) - f μ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun μ hx => ?_
        simp only [restrictToDigitInterval, hDigitIntervalMeasurable, trimmed_weight_indicator, Set.indicator_of_mem hx]
    _ = _ := by
        rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hx => ?_,
          integral_sub (hDigitPairRegularity.const_mul 2) (integrable_bounded_supported_weight hf hfl hsupp), integral_const_mul]
        have h0 : f μ = 0 := not_not.1 fun h => hx ⟨(hsupp μ h).1, by linarith [(hsupp μ h).2]⟩
        simp [h0, trimmed_weight_eq_zero_of_eq_zero h0]

/-- Bounds the log-measure L2 norm squared of a restricted supported digit weight by 4 * l^2. -/
theorem integral_sq_restricted_weight_le {p : ℕ} (hDigitIntervalMeasurable : Shukta.DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) :
    ∫ μ, (restrictToDigitInterval p f μ : ℝ) ^ 2 ∂logDigitMeasure p ≤ 4 * l ^ 2 := by
  have hF : ∀ μ, (restrictToDigitInterval p f μ : ℝ) ≤ f μ := fun μ => by
    unfold restrictToDigitInterval
    exact_mod_cast Set.indicator_le_self _ _ μ
  unfold logDigitMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hle : ∀ μ, (ENNReal.ofReal μ⁻¹).toReal • (restrictToDigitInterval p f μ : ℝ) ^ 2 ≤
      (Set.Icc 1 (2 * l)).indicator (fun _ => l) μ := by
    intro μ
    by_cases h0 : f μ = 0
    · rw [show (restrictToDigitInterval p f μ : ℝ) = 0 from le_antisymm (by simpa [h0] using hF μ) (NNReal.coe_nonneg _), zero_pow two_ne_zero, smul_zero]
      exact Set.indicator_nonneg (fun _ _ => by linarith) μ
    · have hx := hsupp μ h0
      have hx0 : 0 < μ := by linarith [hx.1]
      rw [Set.indicator_of_mem hx, ENNReal.toReal_ofReal (inv_nonneg.2 hx0.le), smul_eq_mul, inv_mul_le_iff₀ hx0]
      nlinarith [(hF μ).trans (hfμ μ hx0.le), (hF μ).trans (hfl μ), NNReal.coe_nonneg (restrictToDigitInterval p f μ)]
  refine (integral_mono_of_nonneg (.of_forall fun μ => by positivity) ((integrable_const l).indicator measurableSet_Icc)
    (.of_forall hle)).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
  have h1 : ((volume : Measure ℝ).restrict (Set.Ico 1 (p : ℝ))).real (Set.Icc 1 (2 * l)) ≤ (volume : Measure ℝ).real (Set.Icc 1 (2 * l)) :=
    ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
  rw [Real.volume_real_Icc, max_eq_left (by linarith)] at h1
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ l)]

end ShuktaAnalysis

namespace ShuktaAnalysis.DigitWeightTrim
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone ProjectiveDigit

theorem trimmed_weight_le (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : dampedDigitWeight k f μ ≤ f μ :=
  ShuktaAnalysis.trimmed_weight_le k f μ

variable {p : ℕ} [Fact p.Prime]

theorem is_digit_weight_trimmed (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) : IsDigitWeight p (dampedDigitWeight k f) := by
  refine ⟨measurable_trimmed_weight k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hx, rfl⟩; exact (trimmed_weight_le k f μ).trans (hC ⟨μ, hx, rfl⟩)⟩

theorem trimmed_weight_quadratic_identity (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hx : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - dampedDigitWeight k f μ) * (2 * (dampedDigitWeight k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (dampedDigitWeight k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  unfold dampedDigitWeight
  rcases le_total (f μ - Real.toNNReal μ / k) (f μ / 2) with h | h
  · rw [max_eq_right h]
    push_cast
    ring
  rw [max_eq_left h]
  by_cases hle : Real.toNNReal μ / k ≤ f μ
  · rw [NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hx.le]
    field_simp
    ring
  rw [tsub_eq_zero_of_le (le_of_not_ge hle)] at h ⊢
  simp [show f μ = 0 by simpa using h]


/-- Expresses the quadratic pairing deficit of the trimmed digit weight as a Lebesgue integral over [1, p). -/
theorem trimmed_weight_pairing_deficit_eq (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * dampedDigitWeight k f μ ∂logDigitMeasure p) -
        (k : ℝ) ^ 2 * (∫ μ, (dampedDigitWeight k f μ : ℝ) ^ 2 ∂logDigitMeasure p + ∫ μ, ((f - dampedDigitWeight k f) μ : ℝ) ^ 2 ∂logDigitMeasure p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (dampedDigitWeight k f μ : ℝ) - f μ) := by
  have he := is_digit_weight_trimmed k hf
  have hr := hf.subtractProfiles he.1
  have h0 := Shukta.DigitFiltrationSynthesis.ProjectorDecomposition.log_measure_compl_interval (p := p)
  have finite_alphabet_instance : Integrable (fun μ => (f μ : ℝ) * dampedDigitWeight k f μ) (logDigitMeasure p) := ProjectiveDigit.integrable_slope_product hf he h0
  have alphabet_auxiliary_instance : Integrable (fun μ => (dampedDigitWeight k f μ : ℝ) ^ 2) (logDigitMeasure p) := by
    simpa [sq] using ProjectiveDigit.integrable_slope_product he he h0
  have fintype_source_slots : Integrable (fun μ => ((f - dampedDigitWeight k f) μ : ℝ) ^ 2) (logDigitMeasure p) := by
    simpa [sq] using ProjectiveDigit.integrable_slope_product hr hr h0
  have statusSide : Integrable (fun a => (k : ℝ) ^ 2 * ((dampedDigitWeight k f a : ℝ) ^ 2 + ((f - dampedDigitWeight k f) a : ℝ) ^ 2))
      (logDigitMeasure p) := (alphabet_auxiliary_instance.add fintype_source_slots).const_mul _
  rw [← integral_add alphabet_auxiliary_instance fintype_source_slots, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((finite_alphabet_instance.const_mul _).const_mul _) statusSide, integral_logDigitMeasure_eq_Ico, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hx => ?_
  have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
  have hsub : ((f - dampedDigitWeight k f) μ : ℝ) = f μ - dampedDigitWeight k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (trimmed_weight_le k f μ)]
  simp only [hsub]
  field_simp
  linear_combination trimmed_weight_quadratic_identity k f hx0

section DigitFiltrationModel
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M)

theorem projective_line_vector_std_eq : projectiveLineVector p (e p 0) (e p 1) = projectiveDigitVector := by
  funext v
  cases v <;> rfl

theorem linear_independent_std_digit_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  simpa [projectiveDigitVector] using linearIndependent_projective_lines (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty 0)

theorem dist_field_le_B {σ : ℝ → OnePoint (ZMod p)} {a : ℝ → ℝ≥0} {b : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (h : IsAdmissiblePartitionPair σ a b) {X : ℝ} (hX : 0 ≤ X) (hm : B.m.real Set.univ = Real.log p)
    (hb : ∀ μ ∈ Set.Ico (1 : ℝ) p, fieldNormDensity (a μ) (fun t => b t μ) ≤ X ^ 2) :
    dist (field B a b) 0 ≤ X * √(Real.log p) := by
  have hsq := IsAdmissiblePartitionPair.norm_sq_field_eq_integral B h
  unfold radialNorm at hsq
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg X), hsq, ← hm]
  refine Real.sqrt_le_sqrt ?_
  have := integral_mono_of_nonneg (.of_forall fun μ => (by simp only [fieldNormDensity]; positivity :
    0 ≤ fieldNormDensity (a μ) (fun t => b t μ))) (integrable_const (X ^ 2))
    ((ae_mem_fundamental_interval (DigitFiltrationModel.measure_compl_digit_interval B)).mono hb)
  simpa [integral_const, mul_comm] using this

/-- Approximates the Fourier kernel of a digit weight by the scaled convolution of its trimmed and residual parts. -/
theorem dist_fourier_kernel_trimmed_split (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f)
    (hfx : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hWeightZeroAboveHi : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (realPlaceFourierKernel p N (windowLogLinearForm B f) s) ((N.card : ℝ≥0) • (windowLogLinearForm B (dampedDigitWeight N.card f) s ⊞₂
      windowLogLinearForm B (f - dampedDigitWeight N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  set A := {μ | 2 * μ ≤ k * (f μ : ℝ)}
  have hs : MeasurableSet A := measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.1.coe_nnreal_real)
  set F1 := A.indicator f
  set f2 := Aᶜ.indicator f
  have h1 : IsDigitWeight p F1 := hf.nonneg_memLp_indicator hs
  have h2 : IsDigitWeight p f2 := hf.nonneg_memLp_indicator hs.compl
  have hw : ∀ μ, F1 μ * f2 μ = 0 ∧ dampedDigitWeight k f μ = dampedDigitWeight k F1 μ + dampedDigitWeight k f2 μ ∧
      (f - dampedDigitWeight k f) μ = (F1 - dampedDigitWeight k F1) μ + (f2 - dampedDigitWeight k f2) μ := fun μ => by
    by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [F1, f2, A, h, dampedDigitWeight]
  have he1 := is_digit_weight_trimmed k h1
  have he2 := is_digit_weight_trimmed k h2
  have hr1 := h1.subtractProfiles he1.1
  have hr2 := h2.subtractProfiles he2.1
  have h := DigitFiltrationModel.fiber_projective_add_of_disjoint B linear_independent_std_digit_pair h1 h2 (fun μ => (hw μ).1) N s
  rw [show F1 + f2 = f from Set.indicator_self_add_compl _ _, projective_line_vector_std_eq] at h
  have htarget : windowLogLinearForm B (dampedDigitWeight k f) s ⊞₂ windowLogLinearForm B (f - dampedDigitWeight k f) OnePoint.infty =
      (windowLogLinearForm B (dampedDigitWeight k (F1)) s ⊞₂ windowLogLinearForm B (F1 - dampedDigitWeight k (F1)) OnePoint.infty) ⊞₂
        (windowLogLinearForm B (dampedDigitWeight k (f2)) s ⊞₂ windowLogLinearForm B (f2 - dampedDigitWeight k (f2)) OnePoint.infty) := by
    rw [box_four_lines_eq_box_add_weights B he1 hr1 he2 hr2 (OnePoint.coe_ne_infty s)]
    congr 1
    · exact F_congr_on_measure_support B (is_digit_weight_trimmed k hf) (he1.add he2) (projective_vector_ne_zero _) fun μ _ => (hw μ).2.1
    · exact F_congr_on_measure_support B (hf.subtractProfiles (is_digit_weight_trimmed k hf).1) (hr1.add hr2) (projective_vector_ne_zero _) fun μ _ => (hw μ).2.2
  rw [h, htarget, smul_box_distrib]
  refine (dist_box_le_sum_dist _ _ _ _).trans ((add_le_add (dist_le_zero.2 ?_) ?_).trans_eq (zero_add _))
  · have hb : ∀ μ, 2 * μ ≤ k * (f μ : ℝ) → F1 μ = f μ := fun μ h =>
      Set.indicator_of_mem (s := A) h f
    have h0 : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → F1 μ = 0 := fun μ h =>
      Set.indicator_of_notMem (s := A) h f
    have hc := DigitFiltrationModel.fiber_eq_two_lines_of_weight_range B linear_independent_std_digit_pair h1 N
      (fun μ hx => (em (2 * μ ≤ k * (f μ : ℝ))).symm.imp (h0 μ) fun h => by rw [hb μ h]; exact ⟨h, hfx μ hx⟩)
      (OnePoint.coe_ne_infty s)
    rw [projective_line_vector_std_eq] at hc
    rw [hc, smul_box_distrib, ← DigitFiltrationModel.vector_smul_invariant B he1 _ (projective_vector_ne_zero _),
      ← DigitFiltrationModel.vector_smul_invariant B hr1 _ (projective_vector_ne_zero _)]
    have hT : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) → (dampedDigitWeight k (F1) μ : ℝ) = f μ - μ / k := by
      intro μ hx h
      have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
        rw [div_le_div_iff₀ hk0 two_pos]
        linarith
      have hle : Real.toNNReal μ / k ≤ f μ := by
        rw [← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hx.le]
        linarith [(f μ).2]
      simp only [dampedDigitWeight, hb μ h]
      rw [NNReal.coe_max, NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hx.le]
      exact max_eq_left (by linarith)
    congr 1
    · refine F_congr_on_measure_support B (h1.smul _ |>.subtractProfiles measurable_real_toNNReal) (he1.smul _) (projective_vector_ne_zero _) fun μ hx => ?_
      have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
      by_cases h : 2 * μ ≤ k * (f μ : ℝ)
      · apply NNReal.eq
        have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * F1 μ := by
          rw [← NNReal.coe_le_coe, hb μ h]
          push_cast [Real.coe_toNNReal _ hx0.le]
          linarith
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [NNReal.coe_sub hle]
        push_cast [Real.coe_toNNReal _ hx0.le]
        rw [hT μ hx0 h, hb μ h]
        field_simp
      · simp [h0 μ h, dampedDigitWeight]
    · refine F_congr_on_measure_support B ((IsDigitWeight.identityHom).nonneg_memLp_indicator ?_) (hr1.smul _) (projective_vector_ne_zero _) fun μ hx => ?_
      · exact (h1.1 (measurableSet_singleton 0)).compl
      have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
      by_cases h : 2 * μ ≤ k * (f μ : ℝ)
      · have hne : F1 μ ≠ 0 := by
          rw [hb μ h]
          rintro h0
          simp [h0] at h
          linarith
        apply NNReal.eq
        rw [Set.indicator_of_mem (show μ ∈ {μ | F1 μ ≠ 0} from hne)]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast [NNReal.coe_sub (trimmed_weight_le k _ μ), Real.coe_toNNReal _ hx0.le]
        rw [hT μ hx0 h, hb μ h]
        field_simp
        ring
      · simp [h0 μ h, dampedDigitWeight]
  · have hA := admissible_fiber_field N s h2
    set a := hom (baseTower N) f2 with ha
    set b := fun t => hom (scaledMidpointDistance N s t) f2 with hbd
    set h2'' : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f2 with hh2
    have hh2' : IsDigitWeight p h2'' := h2.smul _
    set g2 : ℝ → ℝ≥0 := (k : ℝ≥0) • h2'' with hg2
    have hg2' : IsDigitWeight p g2 := hh2'.smul _
    set D : ℝ → ℝ≥0 := fun μ => uniformLimitScore N (f2 μ / Real.toNNReal μ) with hD
    set X : ℝ := hi * (k / p) with hXd
    have hX : 0 ≤ X := by positivity
    have hM : ∀ μ, f2 μ = 0 ∨ (f2 μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
      intro μ
      by_cases h : 2 * μ ≤ k * (f μ : ℝ)
      · exact .inl (Set.indicator_of_notMem (s := Aᶜ) (by simpa [A] using h) f)
      · exact .inr ⟨Set.indicator_of_mem (s := Aᶜ) h f, by linarith [not_le.1 h]⟩
    have hR : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
      intro μ hx
      have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
      by_cases hz : f2 μ = 0
      · simp [hD, hz, residual_zero_weight, hX]
      obtain ⟨hfe, hlt⟩ := (hM μ).resolve_left hz
      refine mul_le_mul (not_lt.1 fun hc => hz (hfe.trans (hWeightZeroAboveHi μ hx hc)))
        (ShuktaAnalysis.ProjectiveNodeScores.uniform_limit_score_le_card_div_prime N hk ?_) (D μ).2 hhi
      rw [coe_div_toNNReal_of_nonneg hx0.le, hfe, ← mul_div_assoc, div_le_iff₀ hx0]
      linarith
    have hale : ∀ μ, a μ ≤ g2 μ := by
      intro μ
      rcases le_or_gt μ 0 with hx | hx
      · simp [ha, hom, Real.toNNReal_of_nonpos hx]
      rw [← NNReal.coe_le_coe, ha, coe_hom_of_nonneg hx.le, coe_base_coefficient, coe_div_toNNReal_of_nonneg hx.le]
      simp only [hg2, hh2, Pi.smul_apply, smul_eq_mul]
      push_cast
      have hD0 : (0 : ℝ) ≤ uniformLimitScore N (f2 μ / Real.toNNReal μ) := (uniformLimitScore N _).2
      have : μ * (((k : ℝ) * (f2 μ / μ) - uniformLimitScore N (f2 μ / Real.toNNReal μ)) / 2) =
          (k * f2 μ - μ * uniformLimitScore N (f2 μ / Real.toNNReal μ)) / 2 := by field_simp
      rw [this]
      nlinarith [hx]
    set c : ℝ → ℝ≥0 := g2 - a with hcd
    have hAA : IsAdmissiblePartitionPair (fiberDirection N s f2) a 0 :=
      ⟨hA.base, fun _ => IsDigitWeight.const 0, fun t μ h => (h rfl).elim⟩
    have hAB : IsAdmissiblePartitionPair (fiberDirection N s f2) 0 b :=
      ⟨IsDigitWeight.const 0, hA.scaledMidpointDistance, hA.supp⟩
    have hAC : IsAdmissiblePartitionPair (fiberDirection N s f2) c 0 :=
      ⟨hg2'.subtractProfiles hA.base.1, fun _ => IsDigitWeight.const 0, fun t μ h => (h rfl).elim⟩
    have hFAB : field B a b = field B a 0 ⊞₂ field B 0 b := by
      simpa using IsAdmissiblePartitionPair.field_add_weights_eq_box B hAA hAB
    have hFAC : field B g2 0 = field B a 0 ⊞₂ field B c 0 := by
      have h := IsAdmissiblePartitionPair.field_add_weights_eq_box B hAA hAC
      rwa [show a + c = g2 from funext fun μ => add_tsub_cancel_of_le (hale μ), add_zero] at h
    have hV : field B g2 0 = V B g2 := by
      unfold field
      have hz : (finsetBoxFold Finset.univ fun t => windowLogLinearForm B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
        FiniteDigitModels.filtration_convolution_eq_zero fun t _ => F_eq_zero_of_eq_zero_on_interval B (IsDigitWeight.const 0) (projective_vector_ne_zero t) (fun _ _ => rfl)
      rw [hz, box_zero_right]
    have hT' : ∀ μ, dampedDigitWeight k f2 μ = h2'' μ ∧ (f2 - dampedDigitWeight k f2) μ = h2'' μ := by
      intro μ
      rcases hM μ with h0 | ⟨hfe, hlt⟩
      · simp [dampedDigitWeight, h0, hh2]
      have hx0 : 0 ≤ μ := by nlinarith [mul_nonneg hk0.le (f μ).2]
      have he : dampedDigitWeight k f2 μ = f2 μ / 2 := max_eq_right (by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hx0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos hk0]
          linarith
        linarith)
      refine ⟨by rw [he]; simp [hh2, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f2 μ).2)]
      simp [hh2]
      ring
    have hT : (k : ℝ≥0) • (windowLogLinearForm B (dampedDigitWeight k f2) s ⊞₂ windowLogLinearForm B (f2 - dampedDigitWeight k f2) OnePoint.infty) = V B g2 := by
      rw [show f2 - dampedDigitWeight k f2 = h2'' from funext fun μ => (hT' μ).2, show dampedDigitWeight k f2 = h2'' from funext fun μ => (hT' μ).1,
        smul_box_distrib, ← DigitFiltrationModel.vector_smul_invariant B hh2' _ (projective_vector_ne_zero _),
        ← DigitFiltrationModel.vector_smul_invariant B hh2' _ (projective_vector_ne_zero _)]
      exact (plane_pair_eq_box_of_ne B hg2' (OnePoint.coe_ne_infty s)).1.symm
    rw [fiber_projective_lines_eq_field B N _ h2, hT]
    show dist (field B a b) (V B g2) ≤ _
    rw [hFAB, ← hV, hFAC]
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    refine (dist_triangle_right (field B 0 b) (field B c 0) 0).trans ((add_le_add (dist_field_le_B B hAB hX hm fun μ hx => ?_)
      (dist_field_le_B B hAC hX hm fun μ hx => ?_)).trans_eq (by rw [hXd]; ring))
    · classical
      have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
      have hsum : fieldNormDensity ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if uniformLimitMap N (f2 μ / Real.toNNReal μ) s = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [hbd, hom, scaledMidpointDistance, hD]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hx0.le] <;> ring
        simp only [fieldNormDensity, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (mul_nonneg hx0.le (D μ).2) (hR μ hx) 2
    · have hden : fieldNormDensity (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [fieldNormDensity, sq]
      have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
      have hcv : (c μ : ℝ) = μ * D μ / 2 := by
        simp only [hcd, Pi.sub_apply]
        rw [NNReal.coe_sub (hale μ), ha, coe_hom_of_nonneg hx0.le, coe_base_coefficient, coe_div_toNNReal_of_nonneg hx0.le]
        simp only [hg2, hh2, hD, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
      rw [hden, hcv]
      nlinarith [mul_nonneg hx0.le (D μ).2, hR μ hx]

end DigitFiltrationModel

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

theorem has_initial_support_projective_vec (v : OnePoint (ZMod p)) : HasInitialDigitSupport p 2 (projectiveDigitVector v) := by
  intro i hi
  cases v with
  | infty => have := Finsupp.support_single_subset hi; simp_all
  | coe c =>
    rcases Finset.mem_union.1 (Finsupp.support_add hi) with h | h
    · have := Finsupp.support_single_subset h; simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h); simp_all

/-- Constructs a projective digit filtration model matching a uniform pair of ZMod p variables. -/
theorem exists_digit_model_for_pair {e1x e2x : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e1x e2x)) :
    ∃ B : DigitFiltrationModel p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, IsDigitWeight p γ → (∀ c : ZMod p, ProjectiveDigit.windowLogLinearForm B γ c = D.specialFiberSingleDigitFiltration γ fun ω => e1x ω + c * e2x ω) ∧
        ProjectiveDigit.windowLogLinearForm B γ OnePoint.infty = D.specialFiberSingleDigitFiltration γ e2x := by
  set E := ![e1x, e2x] with hEnergyDef
  have hE : IsLocallyUniform fun ω α => E α ω := by
    convert he.comp (equal_fiber_sizes_of_equiv (finTwoArrowEquiv (ZMod p)).symm) using 1
    funext ω α
    fin_cases α <;> simp [hEnergyDef, finTwoArrowEquiv]
  obtain ⟨BatchIndex, hBlockOrProdBound⟩ := IsLocallyUniform.exists_block_of_uniform hE
  obtain ⟨B, profile_le_max_bound, hF, -, -⟩ := D.exists_digitModel_of_uniform_frame hE hBlockOrProdBound
  refine ⟨B, by rw [profile_le_max_bound]; exact D.digit_measure_finite_support_mass.2.2, fun γ hg => ⟨fun c => ?_, ?_⟩⟩
  all_goals
    rw [ProjectiveDigit.windowLogLinearForm, hF γ _ hg (projective_vector_ne_zero _) (has_initial_support_projective_vec _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, projectiveDigitVector, e, hEnergyDef, Finsupp.single_apply]

end ShuktaAnalysis.DigitWeightTrim

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime]

variable {W : PrimeFiberFilteredSystem p}

/-- Bounds the distance between an evaluated shear node family and a core-lifted convolution by coordinate distances. -/
theorem dist_shear_node_eval_core_le_sum (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : PolynomialFiltrations.DivisorFiltrationData W.M k)
    (hg : ∀ v, E.g v = castIntMatrix _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).evaluationFiber ((s : PrimeFieldClosure p), 1)) (c.levelSliceRel (integerNodeProjectiveConv p (DigitWindowLifts.chartTransformedFamily k) x s)) ≤
      ∑ v, dist (E.z v) (c.levelSliceRel (x v)) := by
  have hc := DigitWindowLifts.interpolation_node_injective (PrimeFieldClosure p) p hkp
  have h : c.levelSliceRel (integerNodeProjectiveConv p (DigitWindowLifts.chartTransformedFamily k) x s) = integerNodeProjectiveConv p (DigitWindowLifts.chartTransformedFamily k) (fun v => c.levelSliceRel (x v)) s :=
    (map_integer_node_projective_conv p hc c.φ (c.subspaceRank Unit) x s).symm
  rw [← integer_node_conv_eq_frame_eval p hc W.mass E (fun v => (hg v).trans (DigitWindowLifts.cast_shear_matrix_eq_node_matrix (PrimeFieldClosure p) v)) s, h]
  exact integer_node_conv_dist_le_sum p hc _ _ s

end ShuktaAnalysis


namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

/-- Equivalence identifying ZMod (p ^ 1) with ZMod p via the zeroth base-p digit. -/
def zmodPowOneEquiv (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := zmodBaseDigit p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    simp only [zmodBaseDigit, pow_zero, Nat.div_one, ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    simp only [zmodBaseDigit, pow_zero, Nat.div_one, ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem zero_digit_sub_nat_mul (a b : ZMod (p ^ 1)) (c : ℕ) :
    zmodBaseDigit p 0 (a - (c : ZMod (p ^ 1)) * b) = zmodBaseDigit p 0 a - (c : ZMod p) * zmodBaseDigit p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  simp [zmodBaseDigit, ZMod.natCast_val, ZMod.cast_sub hd, ZMod.cast_mul hd, ZMod.cast_natCast hd]

theorem uniform_digit_of_lt_length {E : DigitSampleSpace → ZMod (p ^ 1)} (h : IsLocallyUniform E) : IsLocallyUniform (zmodBaseDigit p 0 ∘ E) :=
  locally_uniform_comp_equiv h (zmodPowOneEquiv p)

theorem joint_uniform_digit_pair {E E₀ : DigitSampleSpace → ZMod (p ^ 1)} (h : IsLocallyUniform (commonRefinement E E₀)) :
    IsLocallyUniform (commonRefinement (zmodBaseDigit p 0 ∘ E) (zmodBaseDigit p 0 ∘ E₀)) :=
  locally_uniform_comp_equiv h ((zmodPowOneEquiv p).prodCongr (zmodPowOneEquiv p))

theorem joint_uniform_add_left {a b : DigitSampleSpace → ZMod p} (h : IsLocallyUniform (commonRefinement a b)) (c : ZMod p) :
    IsLocallyUniform (commonRefinement (fun ω => a ω - c * b ω) b) :=
  locally_uniform_comp_equiv h ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩

end ShuktaAnalysis

namespace ShuktaAnalysis.SingleDigitPairing
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

theorem cone_pairing_shear_digit_eq_zero {e1 e2 : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e1 e2)) (c : ZMod p)
    {γ g' : ℝ → ℝ≥0} (hg : IsDigitWeight p γ) (hg' : IsDigitWeight p g') :
    conePairing (D.specialFiberSingleDigitFiltration γ fun ω => e1 ω + c * e2 ω) (D.specialFiberSingleDigitFiltration g' e2) = 0 := by
  obtain ⟨B, -, hl⟩ := DigitWeightTrim.exists_digit_model_for_pair D he
  have h := ProjectiveDigit.pairing_line_line_eq_integral_ite B hg hg' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hg).1, (hl g' hg').2] at h
  simp [h]

end ShuktaAnalysis.SingleDigitPairing

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

/-- Bounds the approximate shear-node evaluations and their pairing-minus-norm deficit at a prime fiber. -/
theorem local_shear_pairing_sub_norm_sq_le {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W) (D : SingleDigitFiltrationSystem c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂logDigitMeasure p ≤ 4 * l ^ 2)
    (hScaledPairingBound : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e₁ e₂))
    (z : Fin k → W.M.F) (E' : PolynomialFiltrations.DivisorFiltrationData W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = castIntMatrix _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (hExtensionAtNodes : ∀ v : Fin k, dist (z v) (c.levelSliceRel (D.specialFiberSingleDigitFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).evaluationFiber ((Q : PrimeFieldClosure p), 1)) ≤ 1)
    (statusFlagWeight : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).evaluationFiber (((-((v : ℕ) : ℤ) : ℤ) : PrimeFieldClosure p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.levelSliceRel (D.specialFiberSingleDigitFiltration (dampedDigitWeight k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.specialFiberSingleDigitFiltration (f - dampedDigitWeight k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, conePairing (z v) (h (-((v : ℕ) : ℤ))) - radialNorm (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (dampedDigitWeight k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hCastLower : (1 : ℝ) ≤ k := by norm_cast; omega
  have hf' := DigitWeightTrim.is_digit_weight_trimmed k hf
  have hr := hf.subtractProfiles hf'.1
  have hm : D.m = logDigitMeasure p := D.digit_measure_eq_logDigitMeasure (hk.trans hkp)
  obtain ⟨T, hT⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.specialFiberSingleDigitFiltration (dampedDigitWeight k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.specialFiberSingleDigitFiltration (f - dampedDigitWeight k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  have hL : ∀ s : ℤ, dist ((E'.h W.mass).evaluationFiber ((s : PrimeFieldClosure p), 1)) ((k : ℝ≥0) • c.levelSliceRel (T s)) ≤ k * δ + 1 := fun s => by
    refine (dist_triangle _ _ _).trans (add_le_add ((dist_shear_node_eval_core_le_sum c hkp E' hg s fun v =>
      D.specialFiberSingleDigitFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω).trans ?_) ?_)
    · rw [hz]
      exact (Finset.sum_le_sum fun v _ => hExtensionAtNodes v).trans_eq (by simp)
    · obtain ⟨B, hmB, hl⟩ := DigitWeightTrim.exists_digit_model_for_pair D he
      have hN := InvariantSplitWitness.standard_triple_card (DigitWindowLifts.interpolation_node_injective (ZMod p) p hkp)
      rw [hT, ← c.core_map_smul, c.isometry_core_filtration_map.dist_eq,
        InvariantSplitWitness.node_conv_eq_fourier_kernel (w := ProjectiveDigit.windowLogLinearForm B f) fun i => ?_, ← (hl _ hf').1, ← (hl _ hr).2]
      · have := DigitWeightTrim.dist_fourier_kernel_trimmed_split B (InvariantSplitWitness.standardTriple p (DigitWindowLifts.chartTransformedFamily k)) (by omega) (s : ZMod p) hmB hf (fun μ hx => hfμ μ (by linarith [hx.1]))
          (by linarith : (0 : ℝ) ≤ 2 * l) (fun μ _ hx => not_not.1 fun h0 => by linarith [(hsupp μ h0).2])
        rw [hN] at this
        exact (this.trans_eq (by ring)).trans hScaledPairingBound
      show ProjectiveDigit.windowLogLinearForm B f ((((DigitWindowLifts.chartTransformedFamily k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
      rw [(hl f hf).1]
      congr 1
      funext ω
      simp only [DigitWindowLifts.chartTransformedFamily]
      push_cast
      ring
  have hdv := fun v : Fin k => (dist_triangle _ _ _).trans (add_le_add (statusFlagWeight v) (hL _))
  have hQd := (dist_triangle _ _ _).trans (add_le_add hQ (hL Q))
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [← hT]
    rcases Finset.mem_insert.1 hs with rfl | hs
    · linarith
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [hdv v]
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) → Integrable (fun μ => (g μ : ℝ) ^ 2) (logDigitMeasure p) :=
    fun g hgm hgf => Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (.of_forall fun μ => by
        have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hfl μ, (g μ).2])
  have i1 := hint _ hf'.1 (DigitWeightTrim.trimmed_weight_le k f)
  have i2 := hint _ hr.1 fun μ => (tsub_le_self : f μ - dampedDigitWeight k f μ ≤ f μ)
  have hN : ∀ s, radialNorm (T s) ^ 2 =
      ∫ μ, (dampedDigitWeight k f μ : ℝ) ^ 2 ∂logDigitMeasure p + ∫ μ, ((f - dampedDigitWeight k f) μ : ℝ) ^ 2 ∂logDigitMeasure p := fun s => by
    have hu := he.joint_uniform_add_fiberwise fun x => (s : ZMod p) * x
    rw [hT, radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self, D.cone_pairing_eq_joint_moment hf' hf' hu.joint_uniform_fst,
      D.cone_pairing_eq_joint_moment hr hr hu.snd, SingleDigitPairing.cone_pairing_shear_digit_eq_zero D he _ hf' hr, hm]
    simp only [sq, mul_zero, add_zero]
  have hsq : ∀ s, radialNorm (T s) ^ 2 ≤ 4 * l ^ 2 := fun s => by
    rw [hN, ← integral_add i1 i2]
    refine (integral_mono (i1.add i2) (hint f hf.1 fun _ => le_rfl) fun μ => ?_).trans hf2
    have h1 := DigitWeightTrim.trimmed_weight_le k f μ
    have h2 : (dampedDigitWeight k f μ : ℝ) ≤ f μ := by exact_mod_cast h1
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub h1]
    nlinarith [(dampedDigitWeight k f μ).2]
  have hYn : ∀ s, radialNorm ((k : ℝ≥0) • c.levelSliceRel (T s)) = k * radialNorm (T s) := fun s => by
    rw [radial_norm_smul, (c.core_map_preserves_pairing_norm _ 0).2, NNReal.coe_natCast]
  have hYle : ∀ s, radialNorm ((k : ℝ≥0) • c.levelSliceRel (T s)) ≤ k * (2 * l) := fun s =>
    (hYn s).trans_le (mul_le_mul_of_nonneg_left (by nlinarith [radial_norm_nonneg (T s), hsq s]) (by positivity))
  have hX : ∀ v : Fin k, radialNorm (c.levelSliceRel (D.specialFiberSingleDigitFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := fun v => by
    have := D.cone_pairing_eq_joint_moment hf hf (joint_uniform_add_left he ((v : ℕ) : ZMod p)).joint_uniform_fst
    rw [cone_pairing_self, hm] at this
    simp only [← sq] at this
    rw [(c.core_map_preserves_pairing_norm _ 0).2]
    nlinarith [radial_norm_nonneg (D.specialFiberSingleDigitFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)]
  have hXY : ∀ v : Fin k, conePairing (c.levelSliceRel (D.specialFiberSingleDigitFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.levelSliceRel (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * dampedDigitWeight k f μ) ∂logDigitMeasure p := fun v => by
    have hu := he.joint_uniform_add_fiberwise fun x => (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * x
    obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.uniform_fin_two_tuple_of_pair
    have h1 := hmem f 0 hf
    have h2 := hmem _ 0 hf'
    have h3 := hmem _ 1 hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
    rw [cone_pairing_smul_right, (c.core_map_preserves_pairing_norm _ _).1, show (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω by funext; push_cast; ring, hT,
      hK.add _ h2 _ h3 _ h1, D.cone_pairing_eq_joint_moment hf hf' hu.joint_uniform_fst, SingleDigitPairing.cone_pairing_shear_digit_eq_zero D he _ hf hr, add_zero, hm, NNReal.coe_natCast]
  have gen : ∀ (a b X Y : W.M.F) (I : ℝ), conePairing X Y = I → dist a X ≤ δ → dist b Y ≤ 1 + (k * δ + 1) →
      radialNorm X ≤ 2 * l → radialNorm Y ≤ k * (2 * l) → conePairing a b ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro a b X Y I hI h1 h2 h3 h4
    have e1 := cone_pairing_sub_le_norm_mul_dist a b Y
    have e2 := cone_pairing_sub_le_norm_mul_dist Y a X
    rw [cone_pairing_comm Y a, cone_pairing_comm Y X] at e2
    have : radialNorm a ≤ 2 * l + δ := by
      unfold radialNorm at h3 ⊢
      linarith [dist_triangle a X 0]
    linarith [mul_le_mul this h2 dist_nonneg (by linarith), mul_le_mul h4 h1 dist_nonneg (by positivity)]
  have hSum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => gen _ _ _ _ _ (hXY v) (hExtensionAtNodes v) (hdv v) (hX v) (hYle _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  have hQn : radialNorm ((k : ℝ≥0) • c.levelSliceRel (T Q)) - radialNorm (h Q) ≤ k * δ + 2 := by
    unfold radialNorm
    linarith [dist_triangle ((k : ℝ≥0) • c.levelSliceRel (T Q)) (h Q) 0, dist_comm (h Q) ((k : ℝ≥0) • c.levelSliceRel (T Q))]
  have hDef := DigitWeightTrim.trimmed_weight_pairing_deficit_eq k hf
  rw [← hN Q, ← mul_pow, ← hYn] at hDef
  have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by linarith
  have hU : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l) hδ, sq_nonneg δ]
  linarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ k * (2 * l + δ)), mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 2 * (k * (2 * l))),
    mul_le_mul_of_nonneg_left hU (sq_nonneg (k : ℝ)), mul_le_mul_of_nonneg_left (hYle Q) (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2)),
    mul_le_mul_of_nonneg_left hQn (radial_norm_nonneg ((k : ℝ≥0) • c.levelSliceRel (T Q))),
    sq_nonneg (radialNorm ((k : ℝ≥0) • c.levelSliceRel (T Q)) - radialNorm (h Q))]

open Shukta.DigitFiltrations.ProjectiveDigit

variable {p : ℕ} [Fact p.Prime]

theorem uniform_limit_score_zpow_mul (N : Finset (OnePoint (ZMod p))) (i : ℤ) (ω : ℝ≥0) :
    uniformLimitScore N ((p : ℝ≥0) ^ i * ω) = (p : ℝ≥0) ^ i * uniformLimitScore N ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have H (n : ℕ) : ∀ ω, uniformLimitScore N ((p : ℝ≥0) ^ n * ω) = (p : ℝ≥0) ^ n * uniformLimitScore N ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro ω
      rw [pow_succ', mul_assoc, mul_assoc, ← ih]
      exact (limit_score_and_map_prime_mul N fun _ => (p : ℝ≥0) ^ n * ω).1
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using H n ω
  · have h := H n ((p : ℝ≥0) ^ (-(n : ℤ)) * ω)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]

theorem uniform_limit_score_tent_bounds (hp : 7 ≤ p) {ω : ℝ≥0} {i : ℤ} (h1xx : 2 * (p : ℝ) ^ i < 3 * ω)
    (h2xx : 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i) :
    (uniformLimitScore (projectiveTestNodes p) ω : ℝ) ≤ 3 * ω - 2 * (p : ℝ) ^ i ∧ (uniformLimitScore (projectiveTestNodes p) ω : ℝ) ≤ 4 * (p : ℝ) ^ i - 3 * ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  obtain ⟨om', rfl⟩ : ∃ om', ω = (p : ℝ≥0) ^ i * om' :=
    ⟨((p : ℝ≥0) ^ i)⁻¹ * ω, by rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero i hp0), one_mul]⟩
  rw [uniform_limit_score_zpow_mul]
  push_cast at *
  have h3 : 2 < 3 * (om' : ℝ) := by nlinarith
  have h4 : 3 * (om' : ℝ) < 4 := by nlinarith
  rw [(middle_regime_residual hp h3 h4 OnePoint.infty).1]
  constructor <;> nlinarith [min_le_left (3 * (om' : ℝ) - 2) (4 - 3 * om'), min_le_right (3 * (om' : ℝ) - 2) (4 - 3 * om')]

/-- Bounds the averaged limit score below l * (2 - eta/2) outside the truncation window. -/
theorem window_score_le_off_truncation (hp : 7 ≤ p) {η l μ : ℝ} (hEtaPos : 0 < η) (het : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ l * (1 - η / 4)) (hhi : l * (1 + η / 2) ≤ p) (hmu1x : 1 ≤ μ) (hmupx : μ < p) (hmuxx : μ ∉ truncateAtLevel η l) {ω : ℝ≥0}
    (hMuMulOmegaBound : μ * ω ≤ l) : μ * ((3 * ω + uniformLimitScore (projectiveTestNodes p) ω) / 2) ≤ l * (2 - η / 2) := by
  have hmu0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h1x, h2x⟩ := hw
    obtain ⟨d1, d2⟩ := uniform_limit_score_tent_bounds hp h1x h2x
    have m1 := mul_le_mul_of_nonneg_left d1 hmu0
    have hAuxiliaryIdentity := mul_le_mul_of_nonneg_left d2 hmu0
    by_contra! hcon
    have hlt : μ * (p : ℝ) ^ i < l * (1 + η / 2) := by linarith
    have hgt : l * (1 - η / 4) < μ * (p : ℝ) ^ i := by linarith
    rcases lt_trichotomy i 0 with hGradedIndep | rfl | hGradedIndep
    · have h3 : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_neg_one] at h3
      have : μ * (p : ℝ)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; exact hmupx
      linarith [mul_le_mul_of_nonneg_left h3 hmu0]
    · simp only [zpow_zero, mul_one] at hlt hgt
      exact hmuxx ⟨hgt, hlt⟩
    · have h3 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_one] at h3
      nlinarith [mul_le_mul_of_nonneg_left h3 hmu0]
  · have h5 : 5 * (uniformLimitScore (projectiveTestNodes p) ω : ℝ) ≤ 3 * ω := by
      exact_mod_cast five_mul_three_limit_le_three_mul _ ω (three_point_card hp) fun i h => hw ⟨i, h⟩
    nlinarith [mul_le_mul_of_nonneg_left h5 hmu0, mul_le_mul_of_nonneg_left het hl.le]



end ShuktaAnalysis

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

namespace ShiftedLatticeFiltration
/-- Rescales a normalized profile e to scale l via mu -> l * e(mu / l). -/
def rescaleWeight (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem trimmed_weight_rescale {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    dampedDigitWeight k (rescaleWeight l e) = rescaleWeight l (dampedDigitWeight k e) := by
  funext μ
  simp only [dampedDigitWeight, rescaleWeight]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem rescale_weight_div_self {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : rescaleWeight l e μ / l.toNNReal = e (μ / l) := by
  unfold rescaleWeight
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem integral_rescale_weight {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (rescaleWeight l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (rescaleWeight l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [rescaleWeight, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem trimmed_weight_le (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : dampedDigitWeight k e x ≤ e x :=
  ShuktaAnalysis.trimmed_weight_le k e x

theorem measurable_trimmed_weight (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (dampedDigitWeight k e) :=
  ShuktaAnalysis.measurable_trimmed_weight k he
end ShiftedLatticeFiltration

open Shukta.DigitFiltrations.ProjectiveDigit in
/-- Decomposes the three-node convolution of a plateau weight into a window-bump filtration and a residual filtration. -/
theorem exists_window_bump_conv_split {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W) (hp : 7 ≤ p)
    {η l : ℝ} (hEtaPos : 0 < η) (het : η ≤ 1 / 5) (hl2 : 2 ≤ l) (hlp : 2 * l ≤ p)
    {U : ℝ → ℝ≥0} (hU : IsDigitWeight p U) (hSecondDigitUniform : ∀ μ, U μ ≤ 1) (hLimitTruncationCompatibility : ∀ μ ∈ truncateAtLevel η l, U μ = 1) :
    ∃ gammaMain ga2 : ℝ → ℝ≥0, Measurable gammaMain ∧ Measurable ga2 ∧ (∀ μ, (gammaMain μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (ga2 μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), gammaMain μ - thetaSeries η l = windowBump η l μ) ∧
      ∀ e1x e2x : DigitSampleSpace → ZMod p, IsLocallyUniform (commonRefinement e1x e2x) →
        integerNodeProjectiveConv p (fun i => ((standardTripleLabels i : ℕ) : ℤ)) (fun v => D.specialFiberSingleDigitFiltration (l.toNNReal • U) fun ω => e1x ω + ((standardTripleLabels v : ℕ) : ZMod p) * e2x ω) 6 =
          D.specialFiberSingleDigitFiltration gammaMain (fun ω => e1x ω + 6 * e2x ω) ⊞₂ D.specialFiberSingleDigitFiltration ga2 (fun ω => e1x ω + 2 * e2x ω) := by
  classical
  have hl : 0 < l := by linarith
  set N : Finset (OnePoint (ZMod p)) := projectiveTestNodes p with hN
  set hPairingOrBasisIdentity : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p))
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p))
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with hCoordinateChangeDef
  have hga : IsDigitWeight p γ := hU.smul _
  have hcard : N.card = 3 := three_point_card hp
  set a : ℝ → ℝ≥0 := hom (baseTower N) γ with hBaseTermDef
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (scaledMidpointDistance N hPairingOrBasisIdentity t) γ with hSecondaryTermDef
  have ha : IsDigitWeight p a := (zero_lipschitz_base_coefficient N).isDigitWeight_hom hga
  have hb : ∀ t, IsDigitWeight p (b t) := fun t => (zero_lipschitz_direction_coefficient N hPairingOrBasisIdentity t).isDigitWeight_hom hga
  have hWeightLeL : ∀ μ, (γ μ : ℝ) ≤ l := fun μ => by
    simp only [hCoordinateChangeDef, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(U μ).2, (show (U μ : ℝ) ≤ 1 by exact_mod_cast hSecondDigitUniform μ)]
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - uniformLimitScore N (γ μ / μ.toNNReal)) / 2) +
        μ * (scaledMidpointDistance N hPairingOrBasisIdentity t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hmu t
    simp only [Pi.add_apply, NNReal.coe_add, hBaseTermDef, hSecondaryTermDef, coe_hom_of_nonneg hmu.le,
      coe_base_coefficient, hcard]
    push_cast
    ring
  have hNodeWeightLeScore : ∀ t ω, (scaledMidpointDistance N hPairingOrBasisIdentity t ω : ℝ) ≤ uniformLimitScore N ω := fun t ω => by
    unfold scaledMidpointDistance
    split_ifs <;> simp
  have hScoreLeThreeOmega : ∀ ω : ℝ≥0, (uniformLimitScore N ω : ℝ) ≤ 3 * ω := fun ω => by
    have := residual_le_card_mul_weight N ω
    rw [hcard] at this
    exact_mod_cast this
  have hMuMulDivEq : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := fun μ hmu => by
    rw [coe_div_toNNReal_of_nonneg hmu.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := fun t μ => by
    rcases le_or_gt μ 0 with hmu | hmu
    · simp [hBaseTermDef, hSecondaryTermDef, hom, Real.toNNReal_of_nonpos hmu]
      nlinarith
    · rw [hsum μ hmu t]
      linarith [hMuMulDivEq μ hmu, hWeightLeL μ, mul_le_mul_of_nonneg_left (hNodeWeightLeScore t (γ μ / μ.toNNReal)) hmu.le,
        mul_le_mul_of_nonneg_left (hScoreLeThreeOmega (γ μ / μ.toNNReal)) hmu.le]
  refine ⟨a + b hPairingOrBasisIdentity, a + b t2, (ha.add (hb hPairingOrBasisIdentity)).1, (ha.add (hb t2)).1, hbound _, hbound _, ?_, ?_⟩
  · rintro μ ⟨hmu1, hmup⟩
    have hmu0 : 0 < μ := by linarith
    have statusFlagWeight := hsum μ hmu0 hPairingOrBasisIdentity
    have hMuMulOmegaBound := hMuMulDivEq μ hmu0
    set ω : ℝ≥0 := γ μ / μ.toNNReal
    have hth : (thetaSeries η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ truncateAtLevel η l
    · have hMuMulOmegaEqL : μ * (ω : ℝ) = l := by
        rw [hMuMulOmegaBound]; simp [hCoordinateChangeDef, hLimitTruncationCompatibility μ hw, Real.coe_toNNReal _ hl.le]
      obtain ⟨h1, h2⟩ : l * (1 - η / 4) < μ ∧ μ < l * (1 + η / 2) := hw
      have m1 := mul_le_mul_of_nonneg_left het hl.le
      have h3 : 2 < 3 * (ω : ℝ) := by nlinarith
      have h4 : 3 * (ω : ℝ) < 4 := by nlinarith
      have hW : μ * ((3 * ω + uniformLimitScore (projectiveTestNodes p) ω) / 2) = min (3 * l - μ) (2 * μ) := by
        rw [(middle_regime_residual hp h3 h4 OnePoint.infty).1, ← min_add_add_left,
          ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2), mul_min_of_nonneg _ _ hmu0.le]
        congr 1
        · linear_combination 3 * hMuMulOmegaEqL
        · ring
      have profile_gap_bounds : (scaledMidpointDistance N hPairingOrBasisIdentity hPairingOrBasisIdentity ω : ℝ) = uniformLimitScore N ω := by
        unfold scaledMidpointDistance; rw [if_pos (middle_regime_residual hp h3 h4 _).2]
      have rayClassCharacterData : ((a + b hPairingOrBasisIdentity) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [statusFlagWeight, profile_gap_bounds, ← hW]; ring
      have hDepthLeOutside : thetaSeries η l ≤ (a + b hPairingOrBasisIdentity) μ := by
        rw [← NNReal.coe_le_coe, hth, rayClassCharacterData]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub hDepthLeOutside, hth, rayClassCharacterData, windowBump, lo, windowUpperEndpoint,
        Real.coe_toNNReal _ (le_min (by nlinarith) (by nlinarith)), ← min_sub_sub_right]
      congr 1 <;> ring
    · have hps : windowBump η l μ = 0 := by
        unfold windowBump
        apply Real.toNNReal_of_nonpos
        simp only [truncateAtLevel, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hps, tsub_eq_zero_iff_le, ← NNReal.coe_le_coe, hth, statusFlagWeight]
      have hle := window_score_le_off_truncation hp hEtaPos het hl (by nlinarith) (by nlinarith) hmu1 hmup hw (ω := ω) (by rw [hMuMulOmegaBound]; exact hWeightLeL μ)
      rw [← hN] at hle
      nlinarith [mul_le_mul_of_nonneg_left (hNodeWeightLeScore hPairingOrBasisIdentity ω) hmu0.le]
  · intro e1x e2x he
    obtain ⟨B, -, hl⟩ := DigitWeightTrim.exists_digit_model_for_pair D he
    have h0 : ∀ u, u ≠ hPairingOrBasisIdentity → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [hSecondaryTermDef, hom]
      rw [(three_point_split_directions hp _).2 u hu1 hu2, mul_zero]
    calc _ = realPlaceFourierKernel p (InvariantSplitWitness.standardTriple p fun i => ((standardTripleLabels i : ℕ) : ℤ)) (windowLogLinearForm B γ)
            (InvariantSplitWitness.chartTransformedFamily p 6) := InvariantSplitWitness.node_conv_eq_fourier_kernel (fun i => by
              simpa only [InvariantSplitWitness.chartTransformedFamily, Int.cast_natCast] using (hl γ hga).1 ((standardTripleLabels i : ℕ) : ZMod p)) 6
      _ = realPlaceFourierKernel p N (windowLogLinearForm B γ) hPairingOrBasisIdentity := by
            rw [InvariantSplitWitness.standard_triple_eq_test_nodes]; simp only [InvariantSplitWitness.chartTransformedFamily, Int.cast_ofNat]; rfl
      _ = field B a b := fiber_projective_lines_eq_field _ N hPairingOrBasisIdentity hga
      _ = windowLogLinearForm B (a + b hPairingOrBasisIdentity) hPairingOrBasisIdentity ⊞₂ windowLogLinearForm B (a + b t2) t2 :=
            (admissible_fiber_field N hPairingOrBasisIdentity hga).field_eq_two_lines_of_support _ (six_ne_two_projective hp) h0
      _ = _ := congrArg₂ (· ⊞₂ ·) ((hl _ (ha.add (hb hPairingOrBasisIdentity))).1 6) ((hl _ (ha.add (hb t2))).1 2)

/-- Defines the normalized asymmetric tent function supported on [1 - eta/4, 1 + eta/2]. -/
def normalizedWindowTent (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem normalized_window_tent_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ normalizedWindowTent η x :=
  div_nonneg (le_max_right _ _) hη.le

theorem normalized_window_tent_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : normalizedWindowTent η x ≤ 1 / 2 := by
  rw [normalizedWindowTent, div_le_iff₀ hη]
  apply max_le <;> linarith [min_le_left (1 + η / 2 - x) (2 * x - 2 + η / 2), min_le_right (1 + η / 2 - x) (2 * x - 2 + η / 2)]

theorem window_bump_eq_scaled_tent {η l : ℝ} (het : 0 < η) (hl : 0 < l) (μ : ℝ) :
    (DigitFiltrations.windowBump η l μ : ℝ) = η * l * normalizedWindowTent η (μ / l) := by
  unfold DigitFiltrations.windowBump normalizedWindowTent DigitFiltrations.windowUpperEndpoint DigitFiltrations.lo
  rw [Real.coe_toNNReal']
  have e1 : l * (1 + η / 2) - μ = l * (1 + η / 2 - μ / l) := by field_simp
  have e2 : 2 * μ - 2 * (l * (1 - η / 4)) = l * (2 * (μ / l) - 2 + η / 2) := by field_simp; ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ hl.le]
  have hFirstDerivedBound : max (l * min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 =
      l * max (min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 := by
    rw [mul_max_of_nonneg _ _ hl.le, mul_zero]
  rw [hFirstDerivedBound]
  field_simp

theorem restricted_div_sub_threshold_eq {p : ℕ} (hDigitIntervalMeasurable : Shukta.DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (hEtaLeFifth : η ≤ 1 / 5) (hl : 2 ≤ l) (hBarycenterTranslationEq : 2 * l ≤ p) {gammaMain : ℝ → ℝ≥0}
    (hTerminalRelation : ∀ μ ∈ Set.Ico 1 (p : ℝ), gammaMain μ - DigitFiltrations.thetaSeries η l = DigitFiltrations.windowBump η l μ) (μ : ℝ) :
    restrictToDigitInterval p gammaMain μ / l.toNNReal - (2 - η / 2).toNNReal = (η * normalizedWindowTent η (μ / l)).toNNReal := by
  have hPositiveLimitOrScale : 0 < l := by linarith
  by_cases hmu : μ ∈ Set.Ioo 1 (p : ℝ)
  · rw [restrictToDigitInterval, hDigitIntervalMeasurable, Set.indicator_of_mem hmu]
    have hr := congrArg NNReal.toReal (hTerminalRelation μ ⟨hmu.1.le, hmu.2⟩)
    simp only [NNReal.coe_sub_def, DigitFiltrations.thetaSeries] at hr
    rw [window_bump_eq_scaled_tent hη hPositiveLimitOrScale μ, Real.coe_toNNReal _ (mul_nonneg hPositiveLimitOrScale.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ hPositiveLimitOrScale.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (normalized_window_tent_nonneg hη _))]
    rw [show (gammaMain μ : ℝ) / l - (2 - η / 2) = ((gammaMain μ : ℝ) - l * (2 - η / 2)) / l by field_simp,
      ← zero_div l, max_div_div_right hPositiveLimitOrScale.le, hr]
    field_simp
  · rw [restrictToDigitInterval, hDigitIntervalMeasurable, Set.indicator_of_notMem hmu, zero_div, zero_tsub, normalizedWindowTent, max_eq_right, zero_div, mul_zero, Real.toNNReal_zero]
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hmu
    rcases hmu with h | h
    · exact (min_le_right _ _).trans (by linarith [(div_le_iff₀ hPositiveLimitOrScale).2 (show μ ≤ 1 / 2 * l by linarith)])
    · exact (min_le_left _ _).trans (by linarith [(le_div_iff₀ hPositiveLimitOrScale).2 (show 2 * l ≤ μ by linarith)])

/-- Produces the window-bump and residual weights realizing the three-node convolution at a prime fiber. -/
theorem ShuktaAnalyticData.exists_analytic_window_bump_split (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hDigitIntervalMeasurable : Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (hEtaPos : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (hPrimeLowerByL : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (hMeasurableCells : Measurable U) (hSecondDigitUniform : ∀ μ, U μ ≤ 1)
    (hLimitTruncationCompatibility : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ gammaMain γ₂ : ℝ → ℝ≥0, Measurable gammaMain ∧ Measurable γ₂ ∧ (∀ μ, (gammaMain μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), gammaMain μ - DigitFiltrations.thetaSeries η l = DigitFiltrations.windowBump η l μ) ∧
      ∀ e₁ e₂ : DigitSampleSpace → ZMod (P : ℕ), IsLocallyUniform (commonRefinement e₁ e₂) →
        integerNodeProjectiveConv (P : ℕ) (fun i => ((standardTripleLabels i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.specialFiberSingleDigitFiltration P U fun ω => e₁ ω + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.singleDigitFiberSlice P gammaMain (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.singleDigitFiberSlice P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set U' : ℝ → ℝ≥0 := restrictToDigitInterval (P : ℕ) U with hU'
  have hRestrictedULeOne : ∀ μ, U' μ ≤ 1 := fun μ => Set.indicator_apply_le' (fun _ => hSecondDigitUniform μ) fun _ => zero_le_one
  have hRestrictedUWeight : IsDigitWeight (P : ℕ) U' :=
    isDigitWeight_of_measurable_le (measurable_piecewise_fst_threshold hDigitIntervalMeasurable hMeasurableCells) hRestrictedULeOne
  have hRestrictedUEqOne : ∀ μ ∈ DigitFiltrations.truncateAtLevel η l, U' μ = 1 := fun μ hmu => by
    obtain ⟨h1, h2⟩ : l * (1 - η / 4) < μ ∧ μ < l * (1 + η / 2) := hmu
    rw [hU', restrictToDigitInterval, hDigitIntervalMeasurable, Set.indicator_of_mem (show μ ∈ Set.Ioo 1 ((P : ℕ) : ℝ) from ⟨by nlinarith, by nlinarith⟩)]
    exact hLimitTruncationCompatibility μ ⟨by nlinarith, by nlinarith⟩
  obtain ⟨gammaMain, γ₂, hGammaMainMeas, hFirstIndexLowerBound, hGammaMainLeThreeL, h2b, hTerminalRelation, hSupportHomIdentity⟩ :=
    exists_window_bump_conv_split (w.digits P) hP hEtaPos hη hl hPrimeLowerByL hRestrictedUWeight hRestrictedULeOne hRestrictedUEqOne
  refine ⟨gammaMain, γ₂, hGammaMainMeas, hFirstIndexLowerBound, hGammaMainLeThreeL, h2b, hTerminalRelation, fun e₁ e₂ he => ?_⟩
  have node_prime_approx : ∀ c : ZMod (P : ℕ), l.toNNReal • w.specialFiberSingleDigitFiltration P U (fun ω => e₁ ω + c * e₂ ω) =
      (w.core P).levelSliceRel ((w.digits P).specialFiberSingleDigitFiltration (l.toNNReal • U') (fun ω => e₁ ω + c * e₂ ω)) := fun c => by
    unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration
    rw [(w.digits P).smul hRestrictedUWeight (he.joint_uniform_add_fiberwise fun x => c * x).joint_uniform_fst, (w.core P).core_map_smul]
  simp_rw [node_prime_approx]
  unfold Core.levelSliceRel
  rw [map_integer_node_projective_conv, hSupportHomIdentity e₁ e₂ he]
  · unfold ShuktaAnalyticData.singleDigitFiberSlice
    exact (w.core P).core_map_box _ _
  · exact standard_triple_labels_injective hP

theorem ShuktaAnalyticData.smul_special_fiber_div_eq_scaled (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hDigitIntervalMeasurable : Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : IsDigitWeight (P : ℕ) γ) (hSecondSubtractedDigitWeights : IsDigitWeight (P : ℕ) (restrictToDigitInterval (P : ℕ) γ)) {e : DigitSampleSpace → ZMod (P : ℕ)} (he : IsLocallyUniform e) :
    l.toNNReal • w.specialFiberSingleDigitFiltration P (fun μ => restrictToDigitInterval (P : ℕ) γ μ / l.toNNReal) e = w.singleDigitFiberSlice P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcc : restrictToDigitInterval (P : ℕ) (fun μ => restrictToDigitInterval (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • restrictToDigitInterval (P : ℕ) γ := by
    rw [restrict_digit_interval_div_eq_smul]
    simp [restrictToDigitInterval, Set.indicator_indicator]
  unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration ShuktaAnalyticData.singleDigitFiberSlice
  rw [hcc, (w.digits P).smul hSecondSubtractedDigitWeights he, (w.core P).core_map_smul, smul_smul, mul_inv_cancel₀ (by simpa using hl), one_smul]
  refine congrArg _ ((w.digits P).congr hSecondSubtractedDigitWeights hγ he ?_)
  have h1 : (w.digits P).m {1} = 0 := by
    rw [(w.digits P).digit_measure_eq_logDigitMeasure (by omega)]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  refine measure_mono_null (fun μ hmu => ?_) (measure_union_null h1 (w.digits P).digit_measure_finite_support_mass.2.1)
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  exact hmu (by simp only [Set.mem_setOf_eq, restrictToDigitInterval, hDigitIntervalMeasurable, Set.indicator_of_mem (show μ ∈ Set.Ioo 1 ((P : ℕ) : ℝ) from ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩)])

def binomialLayer (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem min_dyadic_slice_double_eq_even (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (binomialLayer (2 * θ) j x) θ = binomialLayer θ (2 * j) x := by
  unfold binomialLayer
  apply NNReal.eq
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith [θ.2, x.2]

theorem sub_dyadic_slice_double_eq_odd (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : binomialLayer (2 * θ) j x - θ = binomialLayer θ (2 * j + 1) x := by
  unfold binomialLayer
  apply NNReal.eq
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith [θ.2, x.2]

theorem rescaled_dyadic_slice_eq_ramp {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * binomialLayer (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold binomialLayer
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) ≤ 2 ^ h / Θ := by positivity
  rw [max_eq_left hΘ.le, max_eq_left h2, mul_min_of_nonneg _ _ h2, mul_max_of_nonneg _ _ h2]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem centered_val_inf_le_map (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : binomialLayer t j x ≤ t := min_le_left _ _

theorem IsBoundedDecreasingDigitProfile.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : IsBoundedDecreasingDigitProfile n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hUniformFamilyEstimate, hz⟩ := ha
  exact ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (hUniformFamilyEstimate m μ), fun m hm' => funext fun μ => by simp [hz m hm', hg0]⟩

theorem IsBoundedDecreasingDigitProfile.min_threshold {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun m μ => min (a m μ) θ :=
  ha.comp (g := (min · θ)) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const) (by simp)

theorem IsBoundedDecreasingDigitProfile.sub_threshold {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun m μ => a m μ - θ :=
  ha.comp (g := (· - θ)) (fun _ _ h => tsub_le_tsub_right h _) (measurable_id.sub_const _) (by simp)

theorem IsBoundedDecreasingDigitProfile.binomialLayer {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (j : ℕ) :
    IsBoundedDecreasingDigitProfile n fun m μ => binomialLayer t j (a m μ) :=
  ha.comp (g := fun x => min t (x - j * t)) (fun _ _ h => min_le_min le_rfl (tsub_le_tsub_right h _))
    (measurable_const.min (measurable_id.sub_const _)) (by simp)

theorem IsBoundedDecreasingDigitProfile.const_mul_of_profile_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (c : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun m μ => c * a m μ :=
  ha.comp (g := (c * ·)) (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (measurable_const.mul measurable_id) (by simp)

namespace SmoothedDigitProfiles
theorem log_digit_measure_Icc_le (p : ℕ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    logDigitMeasure p (Set.Icc A B) ≤ ENNReal.ofReal (Real.log (B / A)) := by
  rw [logDigitMeasure, withDensity_apply _ measurableSet_Icc]
  calc _ ≤ ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ := lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
    _ = ENNReal.ofReal (∫ x in Set.Icc A B, x⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hA hx.1).ne').integrableOn_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact inv_nonneg.mpr (hA.le.trans hx.1)
    _ = ENNReal.ofReal (Real.log (B / A)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB,
          integral_inv_of_pos hA (hA.trans_le hAB)]

theorem digit_error_le_log_integral {p : ℕ} [Fact p.Prime] {f g : ℝ → ℝ≥0} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hfg : ∀ μ, |(f μ : ℝ) - g μ| ≤ δ) (hsupp : ∀ μ, f μ ≠ g μ → μ ∈ Set.Icc A B) :
    Shukta.DigitFiltrationSynthesis.digitWeightDistSq p (restrictToDigitInterval p f) (restrictToDigitInterval p g) ≤ δ ^ 2 * Real.log (B / A) := by
  unfold Shukta.DigitFiltrationSynthesis.digitWeightDistSq
  have hPointwiseRewrite : ∀ μ, (((restrictToDigitInterval p f μ : ℝ≥0) : ℝ) - (restrictToDigitInterval p g μ : ℝ≥0)) ^ 2 ≤
      (Set.Icc A B).indicator (fun _ => δ ^ 2) μ := by
    intro μ
    have h0 : 0 ≤ (Set.Icc A B).indicator (fun _ => δ ^ 2) μ := Set.indicator_nonneg (fun _ _ => sq_nonneg δ) μ
    unfold restrictToDigitInterval
    by_cases hI : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p
    · simp only [Set.indicator_of_mem hI]
      by_cases hfg' : f μ = g μ
      · simpa [hfg'] using h0
      · rw [Set.indicator_of_mem (hsupp μ hfg'), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg μ) 2
    · simpa [hI] using h0
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const ((log_digit_measure_Icc_le p hA hAB).trans_lt ENNReal.ofReal_lt_top).ne)) (.of_forall hPointwiseRewrite)).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hA).mpr hAB))
    (log_digit_measure_Icc_le p hA hAB)) (sq_nonneg δ)).trans_eq (mul_comm _ _)
end SmoothedDigitProfiles

end ShuktaAnalysis

namespace ShuktaAnalysis
open MeasureTheory
open scoped BigOperators NNReal
local notation "kTW" => (1 / 20 : ℝ)

namespace TiledWindowApprox

/-- Identifies the zero-level step profile on an index range with the indicator of the corresponding exponential interval. -/
theorem step_profile_zero_eq_indicator_Ioc (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    g.intervalBlockDigitProfile i₀ i₁ 0 μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator 1 μ := by
  have hm : Monotone fun x : ℝ => g.β * Real.exp (x * g.η) := fun a b h => by
    have := g.base_scale_pos
    have := g.log_step_pos
    dsimp only
    gcongr
  induction i₁, h using Nat.le_induction with
  | base => simp [IsScaledIntegral.intervalBlockDigitProfile]
  | succ n hn ih =>
    have hs : g.intervalBlockDigitProfile i₀ (n + 1) 0 μ = g.intervalBlockDigitProfile i₀ n 0 μ + (g.encodedInput n).indicator 1 μ := by
      simp [IsScaledIntegral.intervalBlockDigitProfile, Finset.sum_Ico_succ_top hn]
    rw [hs, ih, IsScaledIntegral.encodedInput, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    have hu := congrFun (Set.indicator_union_of_disjoint
      (Set.Ioc_disjoint_Ioc_of_le (le_refl (g.β * Real.exp (n * g.η))) (a := g.β * Real.exp (i₀ * g.η))
        (d := g.β * Real.exp ((n + 1 : ℕ) * g.η))) (1 : ℝ → ℝ≥0)) μ
    rw [← hu, Set.Ioc_union_Ioc_eq_Ioc (hm (by exact_mod_cast hn)) (hm (by simp))]

theorem sq_sub_le_sub_add_abs_sub {a I S : ℝ} (ha : a ≤ 1) (hI : I = 0 ∨ I = 1) (hS : S = 0 ∨ S = 1) (hIndLeVal : I ≤ a) :
    (a - S) ^ 2 ≤ (a - I) + |I - S| := by
  rcases hI with rfl | rfl <;> rcases hS with rfl | rfl <;> norm_num <;> nlinarith

/-- Bounds the difference between two shifted interval indicators by indicators of the endpoint discrepancy intervals. -/
theorem abs_sub_interval_indicator_le {u U v V μ : ℝ} {c : Prop} [Decidable c] (hLowerULe : u ≤ U) (hUpperVLe : v ≤ V)
    (hc : c ↔ u ≤ μ ∧ μ < v) :
    |(if c then (1 : ℝ) else 0) - (if U < μ ∧ μ ≤ V then 1 else 0)| ≤
      (if u ≤ μ ∧ μ ≤ U then 1 else 0) + (if v ≤ μ ∧ μ ≤ V then 1 else 0) := by
  rw [abs_sub_le_iff]
  simp only [hc]
  split_ifs <;> grind

theorem le_floor_log_div_iff {betaP h μ : ℝ} (hbe : 0 < betaP) (hh : 0 < h) (hmuxx : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / betaP) / h⌋ ↔ betaP * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hmuxx hbe), le_div_iff₀ hbe,
    mul_comm (Real.exp _)]

theorem floor_log_div_lt_iff {betaP h μ : ℝ} (hbe : 0 < betaP) (hh : 0 < h) (hmuxx : 0 < μ) (s : ℤ) :
    ⌊Real.log (μ / betaP) / h⌋ < s ↔ μ < betaP * Real.exp (s * h) := by
  rw [← not_le, le_floor_log_div_iff hbe hh hmuxx, not_le]

theorem exp_le_ten_ninths_of_le {x : ℝ} (hx : x ≤ 1 / 10) : Real.exp x ≤ 10 / 9 := by
  rw [← inv_inv (Real.exp x), ← Real.exp_neg]
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) (by linarith [Real.add_one_le_exp (-x)])).trans_eq (by norm_num)

theorem nine_tenths_le_exp_of_ge {x : ℝ} (hx : -(1 / 10) ≤ x) : 9 / 10 ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]


variable {e : ℝ → ℝ} {stepH betaP : ℝ}

theorem kernel_radius_mul_step_le (hh : 0 < stepH) : (kernelSupportRadius kTW stepH : ℝ) * stepH ≤ 1 / 20 + stepH := by
  have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)) hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  exact h2.le

/-- Characterizes each split-level superlevel set of a tiled window as a half-open exponential interval with bounded integer endpoints. -/
theorem exists_level_endpoints_tiled_window (he : IsTiledWindowKernel kTW e) (hh : 0 < stepH) (hh' : stepH ≤ 1 / 40000) (hbe'x : 0 < betaP)
    {jA jB : ℤ} (profile_gap_bounds : jA + kernelSupportRadius kTW stepH < jB - kernelSupportRadius kTW stepH) {A α : ℕ}
    (halx : α < A) :
    ∃ p q : ℤ, jA - kernelSupportRadius kTW stepH ≤ p ∧ p ≤ jA + kernelSupportRadius kTW stepH ∧
      jB - kernelSupportRadius kTW stepH ≤ q ∧ q ≤ jB + kernelSupportRadius kTW stepH ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * tiledWindowProfile e kTW stepH betaP jA jB μ ↔
        betaP * Real.exp (p * stepH) ≤ μ ∧ μ < betaP * Real.exp (q * stepH)) := by
  have hA : (0 : ℝ) < A := Nat.cast_pos.2 (Nat.zero_lt_of_lt halx)
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := exists_level_set_interval_of_plateau (F := discreteTiledWindow e kTW stepH jA jB)
    (lo := jA - kernelSupportRadius kTW stepH) (hi := jB + kernelSupportRadius kTW stepH) profile_gap_bounds (by omega)
    (fun t ht => TiledWindowSupport.tiled_window_eq_zero_of_outside he (by norm_num) (by norm_num) hh (.inl ht))
    (fun t ht => TiledWindowSupport.tiled_window_eq_zero_of_outside he (by norm_num) (by norm_num) hh (.inr ht))
    (fun t h h' => discrete_window_eq_one_on_core he (by norm_num) (by norm_num) hh (by norm_num; linarith) ⟨h, h'⟩)
    (discrete_window_monotoneOn he (by norm_num) (by norm_num) hh jA jB)
    (discrete_window_antitoneOn he (by norm_num) (by norm_num) hh jA jB)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast halx)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hmux => ?_⟩
  rw [tiledWindowProfile, if_pos hmux, ← le_floor_log_div_iff hbe'x hh hmux p, ← floor_log_div_lt_iff hbe'x hh hmux q, ← h5,
    div_le_iff₀' hA]

/-- Shows that strictly fractional values of a tiled window occur only inside its left or right transition band. -/
theorem mem_transition_bands_tiled_window (he : IsTiledWindowKernel kTW e) (hh : 0 < stepH) (hh' : stepH ≤ 1 / 40000) (hbe'x : 0 < betaP)
    (jA jB : ℤ) {μ : ℝ} (hmuxx : 0 < μ) (h0 : 0 < tiledWindowProfile e kTW stepH betaP jA jB μ)
    (h1 : tiledWindowProfile e kTW stepH betaP jA jB μ < 1) :
    (betaP * Real.exp (((jA - kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH) ≤ μ ∧
        μ < betaP * Real.exp (((jA + kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH)) ∨
      (betaP * Real.exp (((jB - kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH) ≤ μ ∧
        μ < betaP * Real.exp (((jB + kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH)) := by
  rw [tiledWindowProfile, if_pos hmuxx] at h0 h1
  simp only [← le_floor_log_div_iff hbe'x hh hmuxx, ← floor_log_div_lt_iff hbe'x hh hmuxx]
  have := mt (TiledWindowSupport.tiled_window_eq_zero_of_outside he (by norm_num) (by norm_num) hh) h0.ne'
  have := mt (discrete_window_eq_one_on_core he (by norm_num) (by norm_num) hh (by norm_num; linarith)) h1.ne
  rw [Set.mem_Ico] at this
  omega

/-- Expresses the prefix tiled window on [0, j2) as one minus the complementary tiled window on [j2, j3). -/
theorem tiled_window_zero_eq_one_sub (he : IsTiledWindowKernel kTW e) (hh : 0 < stepH) (hh' : stepH ≤ 1 / 40000) (hbe'x : 0 < betaP)
    {jA jB : ℤ} (hj2x : 0 ≤ jA) (hj23 : jA ≤ jB) {μ : ℝ} (hmuxx : 0 < μ)
    (hlo : betaP * Real.exp (((kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH) ≤ μ)
    (hhi : μ < betaP * Real.exp (((jB - kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH)) :
    tiledWindowProfile e kTW stepH betaP 0 jA μ = 1 - tiledWindowProfile e kTW stepH betaP jA jB μ := by
  rw [← le_floor_log_div_iff hbe'x hh hmuxx] at hlo
  rw [← floor_log_div_lt_iff hbe'x hh hmuxx] at hhi
  simp only [tiledWindowProfile, if_pos hmuxx]
  rw [eq_sub_iff_add_eq, discrete_window_add_adjacent hj2x hj23]
  exact discrete_window_eq_one_on_core he (by norm_num) (by norm_num) hh (by norm_num; linarith) ⟨by omega, by omega⟩


/-- Bounds a perturbed exponential scale factor within factors of 9/10 and 10/9 of the nominal value. -/
theorem mul_exp_mem_nine_tenths_ten_ninths {betaP L s X : ℝ} (hbe'x : 0 < betaP) (hX : betaP * Real.exp L = X) (h1 : L - 1 / 10 ≤ s)
    (h2 : s ≤ L + 1 / 10) : 9 / 10 * X ≤ betaP * Real.exp s ∧ betaP * Real.exp s ≤ 10 / 9 * X := by
  subst hX
  rw [show s = L + (s - L) by ring, Real.exp_add]
  have := mul_pos hbe'x (Real.exp_pos L)
  exact ⟨by nlinarith [nine_tenths_le_exp_of_ge (show -(1 / 10) ≤ s - L by linarith)],
    by nlinarith [exp_le_ten_ninths_of_le (show s - L ≤ 1 / 10 by linarith)]⟩

theorem log_sub_le_log_of_le_mul {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y < x * Real.exp η) :
    Real.log y - Real.log x ≤ η := by
  have := Real.log_lt_log hy h
  rw [Real.log_mul hx.ne' (Real.exp_pos η).ne', Real.log_exp] at this
  linarith


variable {A : ℕ} {φ : ℝ → ℝ} {pA qA pB qB : ℝ}

theorem measurable_evaluation_profile (g : IsScaledIntegral) (i t : ℕ) :
    Measurable (fun μ => ((g.intervalBlockDigitProfile i t 0 μ : ℝ≥0) : ℝ)) :=
  (Finset.measurable_sum (Finset.Ico i t) fun k _ => measurable_one.indicator (s := g.encodedInput k) measurableSet_Ioc).coe_nnreal_real

theorem sum_l2_band_le {S : Set ℝ} (hS : MeasurableSet S) (hS0 : ∀ μ ∈ S, 0 < μ) {F : ℕ → ℝ → ℝ}
    (hF : ∀ α, Measurable (F α)) (hF0 : ∀ α μ, 0 ≤ F α μ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (hc : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (pA ≤ μ ∧ μ ≤ qA) ∨ (pB ≤ μ ∧ μ ≤ qB))
    (hP1 : 0 < pA) (hP2 : 0 < pB) (h1xx : pA ≤ qA) (h2xx : pB ≤ qB) {u U v V : ℕ → ℝ} {θ : ℝ}
    (hu : ∀ α < A, 0 < u α ∧ u α ≤ U α) (hv : ∀ α < A, 0 < v α ∧ v α ≤ V α)
    (hthx : ∀ α < A, Real.log (U α) - Real.log (u α) + (Real.log (V α) - Real.log (v α)) ≤ θ)
    (hpt : ∀ α < A, ∀ μ ∈ S, F α μ ≤ (basePoint A α (φ μ) - if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) +
      ((if u α ≤ μ ∧ μ ≤ U α then 1 else 0) + if v α ≤ μ ∧ μ ≤ V α then 1 else 0)) :
    ∑ α ∈ Finset.range A, ∫ μ in S, F α μ / μ ≤
      (Real.log qA - Real.log pA) + (Real.log qB - Real.log pB) + A * θ := by
  have hI : ∀ {P Q : ℝ}, 0 < P → P ≤ Q → 0 ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) ∧
      Integrable ((Set.Icc P Q).indicator fun μ : ℝ => 1 / μ) ∧
      ∫ μ, (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ = Real.log Q - Real.log P := fun {P Q} hP hPQ =>
    ⟨Set.indicator_nonneg fun x hx => one_div_nonneg.2 (hP.le.trans hx.1),
      (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Set.Icc P Q) => (hP.trans_le hx.1).ne').integrableOn_Icc.integrable_indicator
        measurableSet_Icc, by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hPQ,
        integral_one_div_of_pos hP (hP.trans_le hPQ), Real.log_div (hP.trans_le hPQ).ne' hP.ne']⟩
  obtain ⟨a0, a1, a2⟩ := hI hP1 h1xx
  obtain ⟨b0, b1, b2⟩ := hI hP2 h2xx
  have hJ := fun α (hal : α ∈ Finset.range A) => And.intro ((hu α (Finset.mem_range.1 hal)).elim hI)
    ((hv α (Finset.mem_range.1 hal)).elim hI)
  have hK := fun α (hal : α ∈ Finset.range A) => (hJ α hal).1.2.1.add (hJ α hal).2.2.1
  have hG := (a1.add b1).add (integrable_finset_sum _ hK)
  have h2 : ∀ μ ∈ S, ∑ α ∈ Finset.range A, F α μ / μ ≤ (Set.Icc pA qA).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc pB qB).indicator (fun μ : ℝ => 1 / μ) μ + ∑ α ∈ Finset.range A,
        ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) := by
    intro μ hmux
    simp only [single_digit_eq_moved_base_F, ← add_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (hS0 μ hmux).le
    have := Finset.sum_le_sum fun α hal => hpt α (Finset.mem_range.1 hal) μ hmux
    rw [Finset.sum_add_distrib] at this
    linarith [(sum_ramp_slice_sub_step_le_interior A (hx μ)).trans (show _ ≤ (if pA ≤ μ ∧ μ ≤ qA then (1 : ℝ) else 0) +
      if pB ≤ μ ∧ μ ≤ qB then 1 else 0 by have := hc μ (hS0 μ hmux); split_ifs <;> grind)]
  have hq : ∀ α μ, μ ∈ S → 0 ≤ F α μ / μ := fun α μ hmux => div_nonneg (hF0 α μ) (hS0 μ hmux).le
  have hfi : ∀ α ∈ Finset.range A, IntegrableOn (fun μ => F α μ / μ) S := fun α hal =>
    hG.integrableOn.mono' ((hF α).div measurable_id).aestronglyMeasurable ((ae_restrict_iff' hS).2 (.of_forall fun μ hmux => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq α μ hmux)]
      exact (Finset.single_le_sum (fun β _ => hq β μ hmux) hal).trans (h2 μ hmux)))
  rw [← integral_finset_sum _ hfi]
  refine (setIntegral_mono_on (integrable_finset_sum _ hfi) hG.integrableOn hS h2).trans ((setIntegral_le_integral hG
    (.of_forall fun μ => add_nonneg (add_nonneg (a0 μ) (b0 μ))
      (Finset.sum_nonneg fun α hal => add_nonneg ((hJ α hal).1.1 μ) ((hJ α hal).2.1 μ)))).trans ?_)
  rw [integral_add' (a1.add b1) (integrable_finset_sum _ hK), integral_add' a1 b1, integral_finset_sum _ hK, a2, b2]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ θ fun α hal => ?_).trans_eq (by simp)
  rw [integral_add' (hJ α hal).1.2.1 (hJ α hal).2.2.1, (hJ α hal).1.2.2, (hJ α hal).2.2.2]
  exact hthx α (Finset.mem_range.1 hal)

/-- Bounds A times the integral of a bounded function by the sum of its snapped grid upper endpoints plus support width. -/
theorem mul_integral_le_sum_grid_upper (g : IsScaledIntegral) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1) (h0 : ∀ μ, μ ≤ 0 → φ μ = 0)
    {W : ℝ} (hPowLeAvailableWidth : 0 ≤ W) (hW : ∀ μ, 0 < μ → 0 < φ μ → μ ≤ W) (u v : ℕ → ℝ) (tileEnd : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (tileEnd α * g.η)) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (tileEnd α * g.η) + W := by
  have hb := g.base_scale_pos
  have hD : ∀ V : ℝ, 0 ≤ V → Integrable ((Set.Icc 0 V).indicator fun _ : ℝ => (1 : ℝ)) ∧
      ∫ μ, (Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ)) μ = V := fun V hV =>
    ⟨continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc, by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hV, smul_eq_mul, mul_one,
        sub_zero]⟩
  have hi := fun α (_ : α ∈ Finset.range A) => (hD (g.β * Real.exp (tileEnd α * g.η)) (by positivity)).1
  have hG := (integrable_finset_sum _ hi).add (hD W hPowLeAvailableWidth).1
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun μ => mul_nonneg A.cast_nonneg (hx μ).1) hG.integrableOn
    (.of_forall fun μ => ?_)).trans ((setIntegral_le_integral hG (.of_forall fun μ => ?_)).trans_eq ?_)
  · simp only [Pi.add_apply, Set.indicator_apply, Set.mem_Icc]
    by_cases hmux : 0 < μ
    · have hs := sum_ramp_slice_sub_step_le_interior A (hx μ)
      rw [Finset.sum_sub_distrib, sum_ramp_slice_eq_mul A (hx μ)] at hs
      have := Finset.sum_le_sum fun α (hal : α ∈ Finset.range A) =>
        show (if (α : ℝ) + 1 ≤ A * φ μ then (1 : ℝ) else 0) ≤
          if 0 ≤ μ ∧ μ ≤ g.β * Real.exp (tileEnd α * g.η) then 1 else 0 by
        have := hV α (Finset.mem_range.1 hal)
        have := hI α (Finset.mem_range.1 hal) μ hmux
        grind
      have : (if 0 < φ μ ∧ φ μ < 1 then (1 : ℝ) else 0) ≤ if 0 ≤ μ ∧ μ ≤ W then 1 else 0 := by
        have := hW μ hmux
        grind
      linarith
    · rw [h0 μ (not_lt.1 hmux), mul_zero]
      positivity
  · simp only [Pi.zero_apply, Pi.add_apply, Set.indicator_apply]
    positivity
  · rw [integral_add' (integrable_finset_sum _ hi) (hD W hPowLeAvailableWidth).1, integral_finset_sum _ hi,
      (hD W hPowLeAvailableWidth).2]
    exact congrArg (· + W) (Finset.sum_congr rfl fun α _ => (hD _ (by positivity)).2)



end TiledWindowApprox

open TiledWindowApprox in
/-- Constructs complementary tiled window profiles and snapped exponential grid endpoints with controlled logarithmic L2 approximation errors. -/
theorem exists_snapped_tiled_window_approx {e : ℝ → ℝ} (he : IsTiledWindowKernel (1 / 20) e) (g : IsScaledIntegral) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (hBeyondThreshold : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let be' : ℝ := j₀ / 2
    let j2x : ℤ := ⌊Real.log (M / be') / h₀⌋
    let j3x : ℤ := ⌊Real.log (a / be') / h₀⌋
    let prefixWindow : ℝ → ℝ := tiledWindowProfile e (1 / 20) h₀ be' 0 j2x
    let mainWindow : ℝ → ℝ := tiledWindowProfile e (1 / 20) h₀ be' j2x j3x
    ∃ (iA tileEnd : ℕ → ℕ),
      (∀ α < A, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (tileEnd α * g.η) ∧ g.β * Real.exp (tileEnd α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (basePoint A α (mainWindow μ) - g.intervalBlockDigitProfile (iA α) (tileEnd α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), mainWindow μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (tileEnd α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (basePoint A (A - 1 - α) (prefixWindow μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → prefixWindow μ = 0 := by
  intro h₀ be' j2x j3x prefixWindow mainWindow
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := inv_pos.2 (by positivity)
  have hh' : h₀ ≤ 1 / 40000 := (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hm' 40)).trans (by norm_num)
  have hbe' : 0 < be' := half_pos hBeyondThreshold
  have hJ : j₀ = 2 * be' := by show j₀ = 2 * (j₀ / 2); ring
  have hM0 : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have hb := g.base_scale_pos
  have het0 := g.log_step_pos
  have hrh := kernel_radius_mul_step_le hh
  have hj2 : (j2x : ℝ) * h₀ ≤ Real.log (M / be') := (le_div_iff₀ hh).1 (Int.floor_le _)
  have hj2' : Real.log (M / be') < (j2x + 1) * h₀ := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
  have hj3 : (j3x : ℝ) * h₀ ≤ Real.log (a / be') := (le_div_iff₀ hh).1 (Int.floor_le _)
  have hj3' : Real.log (a / be') < (j3x + 1) * h₀ := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
  have profile_gap_bounds : j2x + (kernelSupportRadius kTW h₀ : ℤ) < j3x - kernelSupportRadius kTW h₀ := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hM0)
    have : (a / M)⁻¹ ≤ 1 / 8 := by rw [inv_div, div_le_iff₀ ha0]; linarith
    rw [show a / be' = a / M * (M / be') by field_simp, Real.log_mul (by positivity) (by positivity)] at hj3'
    by_contra! hc
    have := mul_le_mul_of_nonneg_right ((Int.cast_le (R := ℝ)).2 hc) hh.le
    push_cast at this
    linarith
  have hB : ∀ X : ℝ, 0 < X → ∀ j s : ℤ, j * h₀ ≤ Real.log (X / be') → Real.log (X / be') < (j + 1) * h₀ →
      j - (kernelSupportRadius kTW h₀ : ℤ) ≤ s → s ≤ j + kernelSupportRadius kTW h₀ →
      9 / 10 * X ≤ be' * Real.exp (s * h₀) ∧ be' * Real.exp (s * h₀) ≤ 10 / 9 * X := by
    intro X hX j s h1 h2 h3 h4
    have := mul_le_mul_of_nonneg_right (show (j : ℝ) - kernelSupportRadius kTW h₀ ≤ s by exact_mod_cast h3) hh.le
    have := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ j + kernelSupportRadius kTW h₀ by exact_mod_cast h4) hh.le
    exact mul_exp_mem_nine_tenths_ten_ninths (L := Real.log (X / be')) hbe'
      (by rw [Real.exp_log (div_pos hX hbe')]; field_simp) (by linarith) (by linarith)
  have hmono : ∀ s t : ℤ, s ≤ t → be' * Real.exp (s * h₀) ≤ be' * Real.exp (t * h₀) := fun s t hst => by
    gcongr <;> exact_mod_cast hst
  choose! p q hpq using fun α (hal : α < A) => exists_level_endpoints_tiled_window he hh hh' hbe' profile_gap_bounds hal
  have hu := fun α (hal : α < A) => hB M hM0 j2x _ hj2 hj2' (hpq α hal).1 (hpq α hal).2.1
  have hv := fun α (hal : α < A) => hB a ha0 j3x _ hj3 hj3' (hpq α hal).2.2.1 (hpq α hal).2.2.2.1
  have hU := fun α (hal : α < A) => exp_ceil_log_grid_bounds hb (le_trans (by linarith) (hu α hal).1) het0
  have hV := fun α (hal : α < A) => exp_ceil_log_grid_bounds hb (le_trans (by linarith) (hv α hal).1) het0
  have hE := fun α (hal : α < A) => ceil_log_div_mono hb (lt_of_lt_of_le (by linarith) (hu α hal).1)
    ((hu α hal).2.trans (le_trans (by linarith) (hv α hal).1)) het0
  have hI := fun α (hal : α < A) => (hpq α hal).2.2.2.2
  have hx : ∀ μ, tiledWindowProfile e kTW h₀ be' j2x j3x μ ∈ Set.Icc 0 1 := fun μ => by
    unfold tiledWindowProfile
    split_ifs
    exacts [discrete_window_mem_Icc he (by norm_num) (by norm_num) hh (by linarith) _ _ _, ⟨le_rfl, zero_le_one⟩]
  have hF := fun μ (hmux : (0 : ℝ) < μ) h0 h1 => (mem_transition_bands_tiled_window he hh hh' hbe' j2x j3x hmux h0 h1).imp
    (And.imp_right le_of_lt) (And.imp_right le_of_lt)
  have hAet : 0 ≤ A * g.η := by positivity
  refine ⟨_, _, fun α hal => ⟨hE α hal, ?_⟩, ?_, ?_, ?_, fun μ hmux => ?_⟩
  · obtain ⟨h1, h2⟩ := hu α hal
    obtain ⟨h3, h4⟩ := hv α hal
    obtain ⟨h5, h6⟩ := hU α hal
    obtain ⟨h7, h8⟩ := hV α hal
    refine ⟨ceil_log_div_le_of_le_exp hb (by linarith) het0 (by linarith), ?_, ?_, ?_, ?_⟩ <;> norm_num only <;>
      linarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos g.η).le, mul_le_mul_of_nonneg_right h4 (Real.exp_pos g.η).le,
        mul_pos hM0 (Real.exp_pos g.η), mul_pos ha0 (Real.exp_pos g.η)]
  · refine (sum_l2_band_le measurableSet_Ioi (fun μ h => h) (fun α => (((continuous_ramp_slice A α).measurable.comp
      (measurable_tiled_window _ _ _ _ _ _)).sub (measurable_evaluation_profile g _ _)).pow_const 2) (fun α μ => sq_nonneg _)
      hx hF (by positivity) (by positivity) (hmono _ _ (by omega)) (hmono _ _ (by omega))
      (fun α hal => ⟨by linarith [(hu α hal).1], (hU α hal).1⟩) (fun α hal => ⟨by linarith [(hv α hal).1], (hV α hal).1⟩) (θ := 2 * g.η)
      (fun α hal => by linarith [log_sub_le_log_of_le_mul (by linarith [(hu α hal).1]) (by positivity) (hU α hal).2,
        log_sub_le_log_of_le_mul (by linarith [(hv α hal).1]) (by positivity) (hV α hal).2]) fun α hal μ hmux => ?_).trans ?_
    · simp only [Pi.sub_apply, Function.comp_apply, step_profile_zero_eq_indicator_Ioc g (hE α hal) μ, Set.indicator_apply,
        Set.mem_Ioc, apply_ite NNReal.toReal, Pi.one_apply, NNReal.coe_one, NNReal.coe_zero]
      refine (sq_sub_le_sub_add_abs_sub (ramp_slice_le_one A α _) ?_ ?_ (step_indicator_le_ramp_slice A α _)).trans ?_
      · split_ifs <;> simp
      · split_ifs <;> simp
      linarith [abs_sub_interval_indicator_le (hU α hal).1 (hV α hal).1 (hI α hal μ hmux)]
    simp only [Real.log_mul hbe'.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    linarith
  · exact mul_integral_le_sum_grid_upper g hx (fun μ hmux => if_neg (not_lt.2 hmux)) (by linarith)
      (fun μ hmux h0 => not_lt.1 fun hc => h0.ne' <| (if_pos hmux).trans <| TiledWindowSupport.tiled_window_eq_zero_of_outside he
        (by norm_num) (by norm_num) hh <| .inr <| (le_floor_log_div_iff hbe' hh hmux _).2 <| by
          linarith [(hB a ha0 j3x _ hj3 hj3' (by omega) le_rfl).2]) _ _ _ hI fun α hal => (hV α hal).1
  · refine (sum_l2_band_le measurableSet_Ioi (fun μ h => hBeyondThreshold.trans h) (fun α => (((continuous_ramp_slice A (A - 1 - α)).measurable.comp
      (measurable_tiled_window _ _ _ _ _ _)).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2)
      (fun α μ => sq_nonneg _) hx hF (by positivity) (by positivity) (hmono _ _ (by omega)) (hmono _ _ (by omega))
      (fun α hal => ⟨by linarith [(hu α hal).1], (hU α hal).1⟩) (fun _ _ => ⟨one_pos, le_rfl⟩) (θ := g.η)
      (fun α hal => by linarith [log_sub_le_log_of_le_mul (by linarith [(hu α hal).1]) (by positivity) (hU α hal).2])
      fun α hal μ (hmux : j₀ < μ) => ?_).trans ?_
    · have hmu0x : 0 < μ := hBeyondThreshold.trans hmux
      have h5 := hI α hal μ hmu0x
      have h6 := step_indicator_le_ramp_slice A α (tiledWindowProfile e kTW h₀ be' j2x j3x μ)
      have h7 := mul_le_of_le_one_left (h6.trans' (by positivity))
        (ramp_slice_le_one A α (tiledWindowProfile e kTW h₀ be' j2x j3x μ))
      simp only [Pi.sub_apply, Function.comp_apply]
      by_cases hR : μ < 9 / 10 * a
      · rw [tiled_window_zero_eq_one_sub he hh hh' hbe' (jA := j2x) (jB := j3x) (Int.floor_nonneg.2 (div_nonneg (Real.log_nonneg
          ((one_le_div hbe').2 (by linarith))) hh.le)) (by omega) hmu0x
          ((mul_le_mul_of_nonneg_left (exp_le_ten_ninths_of_le (by push_cast; linarith)) hbe'.le).trans (by linarith))
          (by linarith [(hB a ha0 j3x _ hj3 hj3' le_rfl (by omega)).1]), eq_sub_of_add_eq' (ramp_slice_add_complement hal _)]
        simp only [h5, hR.trans_le (hv α hal).1, and_true] at h6 ⊢
        split_ifs at h6 ⊢ <;> first | linarith [(hU α hal).1] | tauto
      · have := (hU α hal).2.trans_le (show _ ≤ μ by linarith [mul_le_mul (hu α hal).2 (exp_le_ten_ninths_of_le (x := g.η)
          (by linarith [g.log_step_le_one_fiftieth])) (Real.exp_pos _).le (by linarith)])
        rw [show tiledWindowProfile e kTW h₀ be' 0 j2x μ = 0 from (if_pos hmu0x).trans <|
          TiledWindowSupport.tiled_window_eq_zero_of_outside he (by norm_num) (by norm_num) hh <| .inr <|
          (le_floor_log_div_iff hbe' hh hmu0x _).2 <| by linarith [(hB M hM0 j2x _ hj2 hj2' (by omega) le_rfl).2],
          ramp_slice_zero, if_neg (not_le.2 this), sub_zero, sq, zero_mul]
        split_ifs at h6 ⊢ <;> linarith
    · simp only [Real.log_mul hbe'.ne' (Real.exp_pos _).ne', Real.log_exp]
      push_cast
      linarith
  · exact if h : 0 < μ then (if_pos h).trans <| TiledWindowSupport.tiled_window_eq_zero_of_outside he (by norm_num)
      (by norm_num) hh <| .inl <| (floor_log_div_lt_iff hbe' hh h _).2 <| lt_of_lt_of_le (by linarith)
        (mul_le_mul_of_nonneg_left (nine_tenths_le_exp_of_ge (by push_cast; linarith)) hbe'.le) else if_neg h

end ShuktaAnalysis

end
end
end
end
