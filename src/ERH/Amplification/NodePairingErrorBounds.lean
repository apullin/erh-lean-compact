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
  ∑ m ∈ range n, ∫ μ in openDigitInterval p,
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
    ∑ v ∈ N, (asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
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

open CompletedFamilyFiltration Function Real Finset ShiftedProfileRecurrence in
/-- The evaluation of the perturbed projective convolution is close to the target digit-profile box under the comparison estimates. -/
theorem dist_eval_to_target_profile_box {t lam e GadgetRegister : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om)
    {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n))
    (hF : ∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedOverFiniteDigits (y v))
    (B : OnePoint (ZMod p) → DigitBlock) (z : OnePoint (ZMod p) → W.M.F) {η} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L v) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' v)) ⊞₂ y v) ⊞₂
      (halfPlusError e).toNNReal • (B v).negateInput W)) ≤ t * η)
    {M} (hM : 1 ≤ M) (hMb : limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((primePointComplexFourierKernel N z).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • projectiveDigitPair exteriorLabel n (backwardShiftDigitAverage t lam e om) (forwardShiftDigitAverage e om) firstDigitInput secondDigitInput ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (radialNorm (primePointComplexFourierKernel N z) ^ 2 - lam ^ 2 * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) +
        limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  obtain rfl := h.long_scale_eq_count_mul_short
  have ht := h.interval_scale_pos
  have hl := DigitProfileIntegration.long_scale_pos h
  obtain ⟨h0, h1⟩ : 0 ≤ halfPlusError e ∧ halfPlusError e ≤ 1 := by unfold halfPlusError; constructor <;> linarith [h.entropy_drop_pos, h.error_le_scale_bound]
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
  have hS : ∀ X : _ → _, divisorDegree (N.map R) X T.b.η - ∑ v ∈ N.map R, t * halfPlusError e * (totalValuation p n (backwardShiftDigitAverage t (k * t) e om) + totalValuation p n (forwardShiftDigitAverage e om) + δ) ≤ divisorDegree (N.map R) (fun v ↦ (X v ⊞₂ t.toNNReal • y (invFun R v)) ⊞₂ t.toNNReal • (halfPlusError e).toNNReal • (B (invFun R v)).negateInput W) T.b.η := by
    intro X
    unfold divisorDegree
    rw [sub_right_comm, ← sum_sub_distrib]
    simp only [sum_map, leftInverse_invFun R.injective _]
    gcongr with u hu
    grw [← slope_pairing_add_le_box, ← slope_pairing_add_le_box]
    simp [const_filtration_smul, cone_pairing_smul_left, ht.le, h0]
    nlinarith [T.b.pos _ (hy u hu), T.b.neg (B u), mul_nonneg ht.le h0]
  have key := projective_conv_dist_sq_le_pairing_gap p _ (fun v ↦ z (invFun R v)) _ (T.b.has_finite_degree.smul _) _ _ ((mul_le_mul_of_nonneg_left ((sub_le_sub_right hb _).trans (hS _)) (NNReal.coe_nonneg _)).trans_eq (filtration_objective_smul _ _ _ _).symm) ((pow_le_pow_left₀ (radial_norm_nonneg _) hξ 2).trans_eq (add_sub_cancel _ _).symm) (forall_mem_map.2 fun u hu ↦ by simpa [leftInverse_invFun R.injective _, smul_box_distrib] using hz u hu) hx
  simp [hl.le, hN] at key hξ
  nlinarith [mul_le_mul_of_nonneg_left hξ (mul_nonneg hl.le hη), mul_le_mul_of_nonneg_left (show 2 + ε₁ + s ≤ 10 * M by linarith [two_mul_le_add_sq s 1]) (add_nonneg hη hε₀), mul_le_of_le_one_left hδ₀ h1, pow_pos hl 2]
end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry

/-- Takes the pointwise arithmetic mean of two digit profiles. -/
def averageDigitProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ ↦ (a i μ + c i μ) / 2

theorem bounded_profile_average {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) :
    IsBoundedDecreasingDigitProfile n (averageDigitProfile a c) := by
  convert (ha.add hc).smul ((2 : ℝ≥0)⁻¹) using 1
  funext i μ
  exact div_eq_inv_mul ..

section ShuktaAnalyticData
variable (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

/-- When the second profile is dominated by the first, shearing the second coordinate preserves the paired assembly. -/
theorem pair_assembly_ordered_shear_eq {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α ↦ ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![E₀, fun o ↦ (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.assembleDigitBox P n ![a, c] ![E₀, E₁] := by
  simp only [w.multidigit_assembly_eq_core_image P hP]
  congr 1
  have hA : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) := by
    simp_all
  convert (Cone.digit_box_eq_of_dominated_shear (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ ↦ by simp_all) β χ hE) using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem pair_assembly_swap_coordinates (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![F₀, F₁] = w.assembleDigitBox P n ![c, a] ![F₁, F₀] := by
  unfold ShuktaAnalyticData.assembleDigitBox
  rw [fin_two_filtration_convolution, fin_two_filtration_convolution]
  exact cone_box_comm _ _

open Core in
/-- The half-weighted box sum of a pair assembly and its profile swap is the assembly with both profiles averaged. -/
theorem half_box_swapped_pair_eq_average {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {F : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hF : IsLocallyUniform fun o α ↦ F α o) :
    (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![c, a] F =
      w.assembleDigitBox P n ![averageDigitProfile a c, averageDigitProfile a c] F := by
  have ha' : ∀ i, IsBoundedDecreasingDigitProfile n (![a, c] i) := by simp_all
  have hc' : ∀ i, IsBoundedDecreasingDigitProfile n (![c, a] i) := by simp_all
  rw [← w.assemble_digit_box_smul P hP ha' (1 / 2) hF, ← w.assemble_digit_box_smul P hP hc' (1 / 2) hF,
    ← w.assemble_digit_box_add P hP (a := (1 / 2 : ℝ≥0) • ![a, c]) (b := (1 / 2 : ℝ≥0) • ![c, a])
      (fun i ↦ (ha' i).smul _) (fun i ↦ (hc' i).smul _) hF]
  congr 1
  funext i j μ
  fin_cases i <;> simp [averageDigitProfile] <;> ring

end ShuktaAnalyticData


end PairedProfileSymmetry
end ShuktaAnalysis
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
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]




end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem ShuktaAnalyticData.multidigit_assembly_as_core_level_slice (w : ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h7) n a fun o α ↦ E α o) := w.multidigit_assembly_eq_core_image P h7 a E

/-- Joint uniformity of a family on a sum type gives uniformity of both subfamilies and independence between them. -/
theorem uniform_sum_family_split {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α ↦ Sum.elim E E' α o) :
    IsLocallyUniform (fun o α ↦ E α o) ∧ IsLocallyUniform (fun o α ↦ E' α o) ∧ Indep (fun o α ↦ E α o) (fun o α ↦ E' α o) :=
  locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}

open Cone in
/-- A partition projection discards the assembly of the extra coordinates when they are independent of the partition and retained coordinates. -/
theorem project_sum_assembly_drop_indep {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α))
    (hA' : ∀ α, IsBoundedDecreasingDigitProfile n (A' α)) {E : σ → DigitSampleSpace → ZMod (p ^ n)} {E' : σ' → DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform fun o α ↦ Sum.elim E E' α o) {Γ : Type} {V : DigitSampleSpace → Γ}
    (hi : Indep (fun o α ↦ E' α o) (commonRefinement V fun o α ↦ E α o)) :
    projFixedOverVariable V (assembleDigitBox exteriorLabel n (Sum.elim A A') fun o α ↦ Sum.elim E E' α o) =
      projFixedOverVariable V (assembleDigitBox exteriorLabel n A fun o α ↦ E α o) := by
  obtain ⟨hE, hPointwiseCompatibility, -⟩ := uniform_sum_family_split hU
  rw [assemble_digit_box_sum_index exteriorLabel (by
    simp_all) hU, cone_box_comm]
  exact proj_box_eq_proj_right_of_indep hi (fun ω ω' h ↦ congrArg Prod.fst h) ((digit_box_replication_family exteriorLabel hA').replication_bound _ hPointwiseCompatibility)
    (digit_box_stabilizer_fixed exteriorLabel hA' hPointwiseCompatibility) ((digit_box_stabilizer_fixed exteriorLabel hA hE).mono fun ω ω' h ↦ congrArg Prod.snd h)


end Core

open Real in
theorem projection_sampling_error_le_inv_sq {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have h0 : 0 < S := by linarith
  have hs : 4 * S ^ 5 ≤ sqrt (N * (S⁻¹ ^ 9 / 2)) := le_sqrt_of_sq_le (by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show 32 ≤ S by linarith) (pow_nonneg h0.le 19)])
  have hd : 2 * S ^ 3 / sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hs)]
    calc
      _ = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hx : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hS
  have hp {n : ℕ} (h : 3 ≤ n) : S⁻¹ ^ n ≤ S⁻¹ ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) h
  nlinarith [hp (show 3 ≤ 4 by decide), hp (show 3 ≤ 9 by decide), mul_le_mul_of_nonneg_right hx (sq_nonneg S⁻¹)]


/-- Regular scale parameters imply the listed growth, inverse-power, sample-size, and prime-weight bounds. -/
theorem regular_scale_numeric_bounds {ω : PrimeWeightDistribution} {S G : ℝ} (h : ShiftScaleData ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hs, hg, -, hΛ⟩ := h
  have hs0 : 0 < S := by linarith
  have hp {n : ℕ} (hn : n ≤ 50) : S ^ n ≤ G :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ S) hn).trans hg
  have hSG : S ≤ G := by simpa using hp (by decide : 1 ≤ 50)
  have hg1 : 1 ≤ G := by linarith
  have hg2 := le_self_pow₀ hg1 (by decide : 2 ≠ 0)
  have hm {n : ℕ} (hn : n < 50) : 2 * S ^ n ≤ G ^ 2 := by
    refine le_trans ?_ ((hp hn).trans hg2)
    rw [pow_succ']
    gcongr
    linarith
  refine ⟨hs0, hg1, by nlinarith, ?_, (hp (by decide)).trans hg2, by nlinarith, hm (by decide), ?_⟩
  · rw [inv_pow, ← one_div, div_div, mul_comm]
    exact one_div_le_one_div_of_le (by positivity) (hm (by decide))
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hg1 (by decide : 2 * 140 ≤ 1000)).trans hΛ

open Real in
theorem uniform_sampling_error_le_inv_scale {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / sqrt N ≤ 1 / S := by
  have h0 : 0 < S := by linarith
  have hs : S ^ 10 ≤ sqrt N := le_sqrt_of_sq_le (by rwa [← pow_mul])
  have h1 : 2 * S ^ 3 / sqrt N ≤ S⁻¹ / 2 := by
    rw [← one_div, div_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hs) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ S by linarith) (pow_nonneg h0.le 4),
      pow_le_pow_right₀ (by linarith : 1 ≤ S) (show 5 ≤ 10 by decide)]
  rw [one_div]
  linarith [pow_le_of_le_one (by positivity : 0 ≤ S⁻¹) (by bound) (by decide : 9 ≠ 0)]

open Finset in
/-- A uniform penalty on exceptional primes increases the weighted sum by at most that penalty times the exceptional weight bound. -/
theorem weighted_sum_add_exception_penalty_le (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.HasSmallExceptionalPrimeWeight ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, ω.prime_weights_sum_one, one_mul]
  gcongr
  simpa only [sum_mul, sum_filter, ite_not, mul_ite, mul_zero, ite_mul, zero_mul, mul_comm ε C] using
    mul_le_mul_of_nonneg_right (show _ ≤ ε from hQ) hC

theorem uniform_dependent_pair_fst {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → DigitSampleSpace → Γ α}
    {Q : (α : σ) → DigitSampleSpace → Δ α} (h : IsLocallyUniform fun o α ↦ (E α o, Q α o)) : IsLocallyUniform fun o α ↦ E α o :=
  DigitProbabilityLemmas.locally_uniform_fst_of_pair (E := fun o α ↦ E α o) (E' := fun o α ↦ Q α o)
    (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem uniform_sum_family_of_indep {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α ↦ E α o) (h' : IsLocallyUniform fun o α ↦ E' α o)
    (hi : Indep (fun o α ↦ E α o) (fun o α ↦ E' α o)) : IsLocallyUniform fun o α ↦ Sum.elim E E' α o := by
  convert (DigitProbabilityLemmas.locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm) using 1
  aesop



end ShuktaAnalysis
end
end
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
  invFun := Sum.elim (fun _ ↦ 0) fun _ ↦ 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl


end PairedProfileSymmetry
end ShuktaAnalysis
namespace ShuktaAnalysis.ThetaStepEstimates
open Shukta Shukta.DigitFiltrations MetricCone







open Real in
theorem log_shift_radius_le_two_hundred_sq {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hRegularGrowthScaleBound : log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) :
    40 * σ * (1 + log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have hσ0 : 0 < σ := by linarith
  rw [log_mul hσ0.ne' (by positivity)]
  norm_num [log_pow]
  nlinarith [log_le_sub_one_of_pos hσ0]




open Real in
/-- The cubed growth parameter controls the tolerances, height, total range and degree required for the shifted node construction. -/
theorem shift_parameters_le_cube {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G)
    (hRegularGrowthScaleBound : log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (hScaledSizeComparison : log Hn ≤ S) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G)
    (ht₀ : 1 ≤ t₀) (node_count_mul_scale_le_prime : k * t₀ = lam) (hLambdaLeG : lam ≤ G) (hFourLeShiftRadius : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * log G) ≤ G ^ 3 := by
  have hs : 0 < S := by linarith
  have hm (n : ℕ) := mul_le_mul_of_nonneg_right hS (pow_nonneg hs.le n)
  have h2 := hm 1
  have h3 := hm 2
  have h4 := hm 3
  have h10 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS 5) (pow_nonneg hs.le 5)
  have hS1 : 1 ≤ S := by linarith
  have hScalePowTenBound := (pow_le_pow_right₀ hS1 (by decide : 10 ≤ 50)).trans hFirstWitnessProperty
  have hFourthLeTenth := pow_le_pow_right₀ hS1 (by decide : 4 ≤ 10)
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hRequiredSideCondition : 0 < G := by linarith
  have hGLeCube := le_self_pow₀ hIntegrandFormula (by decide : 3 ≠ 0)
  have hGroupVolumeUpper : 100 * G ≤ G ^ 2 := by nlinarith
  have hGrowthLogNonneg := log_nonneg hIntegrandFormula
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    bound
  · bound
  · nlinarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      by nlinarith
    rw [pow_succ' G 2]
    exact mul_le_mul hLambdaLeG (by
      linarith) (by positivity) hRequiredSideCondition.le



/-- The scale separation hypotheses control the averaging loss, exceptional prime weight, approximation error and resulting range. -/
theorem theta_step_error_bounds {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (hInitialStepLeLambda : t₀ ≤ lam) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G) (hErrorRadiusGeFour : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hs : 0 < S := by linarith
  have hs1 : 1 ≤ S := by linarith
  have hg : 0 < G := lt_of_lt_of_le (by positivity) hFirstWitnessProperty
  have ht : 0 < t₀ := lt_of_lt_of_le (by positivity) ht₀
  set x := S⁻¹
  have hx0 : 0 < x := inv_pos.2 hs
  have hx : x ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hS
  have hp {m n : ℕ} (h : m ≤ n) : x ^ n ≤ x ^ m := pow_le_pow_of_le_one hx0.le (by linarith) h
  have hinv {n : ℕ} {a : ℝ} (ha : S ^ n ≤ a) : a⁻¹ ≤ x ^ n := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ha
  have h10 := hinv ((pow_le_pow_right₀ hs1 (by decide : 10 ≤ 50)).trans hFirstWitnessProperty)
  have hi := hinv ht₀
  have h7 : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have hm (n : ℕ) := mul_le_mul_of_nonneg_right hS (pow_nonneg hs.le n)
    nlinarith [hm 1, hm 2, hm 3, pow_le_pow_right₀ hs1 (show 4 ≤ 7 by decide)]
  refine ⟨?_, ?_, ?_, by linarith⟩
  · calc
      _ ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 := by gcongr
      _ ≤ S ^ 7 * x ^ 8 := by gcongr; linarith
      _ = _ := by dsimp [x]; field_simp
  · have hkg : k * G⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hg]; exact hNodeCountLeG
    have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by nlinarith only [mul_le_mul_of_nonneg_right hkg (inv_nonneg.2 hg.le)]
    nlinarith [mul_le_mul_of_nonneg_right hx (pow_nonneg hx0.le 9)]
  · have hG4 : G⁻¹ ^ 2 ≤ x ^ 4 :=
      (pow_le_pow_left₀ (by positivity) h10 2).trans (by rw [← pow_mul]; exact hp (by decide))
    have hl := ht.trans_le hInitialStepLeLambda
    have hL := (mul_le_of_le_one_right (inv_nonneg.2 hl.le) (show x ^ 10 ≤ 1 by bound)).trans
      (hinv (ht₀.trans hInitialStepLeLambda))
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 7 * x ^ 2 by nlinarith)]


end ShuktaAnalysis.ThetaStepEstimates
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace IsSplitCodimOne


variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]


theorem uniform_prob_ne_triangle {Γ : Type} (A B C : DigitSampleSpace → Γ) :
    uniformEventProb (fun o ↦ A o ≠ C o) ≤ uniformEventProb (fun o ↦ A o ≠ B o) + uniformEventProb (fun o ↦ C o ≠ B o) := by
  apply DigitProbability.eventProb_le_add_of_covered
  grind


end IsSplitCodimOne
end ShuktaAnalysis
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

open Real in
/-- Packages asymptotic parameter inequalities governing the prime-window amplification and step-box approximation regime. -/
structure PrimeWindowRegime (κ : ℕ) (ω : PrimeWeightDistribution) (g : IsScaledIntegral) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  weight_regularity : ShiftScaleData ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  log_bound_ge_two_hundred : 200 ≤ ℓ
  log_bound_pow_le_mesh : (200 * ℓ) ^ κ ≤ m
  exponent_ge_ten : 10 ≤ κ
  mesh_pow_le_scale : (m : ℝ) ^ (40 * κ) ≤ S
  log_scale_le_log_bound : log S ≤ ℓ
  log_budget_le_log_bound : log G ≤ ℓ
  log_prime_le_log_bound : ∀ P ∈ ω.S, log P ≤ ℓ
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
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * exp (g.K * g.η)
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
  obtain ⟨hs, hm, hl, -⟩ := regime_basic hScaleControls
  have hk := hScaleControls.exponent_ge_ten
  have hw := scale_pow_ten_le_width hScaleControls
  have hX : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := hw.trans (by
    rw [← mul_assoc, mul_right_comm _ wd, mul_comm _ wd]
    have hw0 := (pow_nonneg (show 0 ≤ S by linarith) 10).trans hw
    bound [show (1 : ℝ) ≤ 4 by norm_num])
  have h8 : (8 : ℝ) ≤ S := by linarith [hScaleControls.weight_regularity.1]
  have hb : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := calc
    _ ≤ S ^ 41 := by rw [pow_succ' S 40]; gcongr
    _ ≤ (S ^ 10) ^ κ := by rw [← pow_mul]; gcongr; omega
    _ ≤ _ := by gcongr
  have hp (P : Nat.Primes) (hP : P ∈ ω.S) : 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    rw [mul_assoc, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (hq.1 P hP)
  refine ⟨fun _ ↦ ⟨?_, fun P hP ↦ le_trans (by gcongr <;> norm_num) (hp P hP)⟩, hp⟩
  refine hq.2.trans ((?_ : _ ≤ (m : ℝ) ^ 3).trans
    ((pow_le_pow_right₀ hm (by omega)).trans hScaleControls.mesh_pow_le_scale))
  rw [pow_succ' (m : ℝ) 2]
  gcongr <;> linarith [hScaleControls.log_bound_ge_two_hundred]

theorem admissible_shift_modulus_mono (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd n q) : IsAdmissibleShiftModulus κ' ω m ℓ S wd n q := by
  obtain ⟨hs, hm, -⟩ := regime_basic hScaleControls
  have hw := (one_le_pow₀ hs).trans (scale_pow_ten_le_width hScaleControls)
  exact ⟨fun P hP ↦ le_trans (by gcongr; bound) (hq.1 P hP), hq.2⟩

theorem admissible_shift_modulus_level_one (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q) : IsAdmissibleShiftModulus κ ω m ℓ S wd 1 q := by
  have hm : 10 ^ 6 ≤ m := by exact_mod_cast hScaleControls.m_ge
  have := hScaleControls.weight_regularity.1
  have hw := (by positivity : 0 ≤ S ^ 10).trans (scale_pow_ten_le_width hScaleControls)
  refine ⟨fun P hP ↦ le_trans ?_ (hq.1 P hP), hq.2⟩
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
  have hx := hScaleControls.m_ge
  have hk := hScaleControls.exponent_ge_ten
  have hl := hScaleControls.log_bound_ge_two_hundred
  have ha1 := hScaleControls.two_pow_channels_le
  set A := a * (x ^ 30)⁻¹
  set B := a ^ 2 * (x ^ 38)⁻¹
  have ha2 := pow_le_pow_left₀ (by positivity) ha1 2
  obtain ⟨ha, hb⟩ : A ≤ 2 * u ∧ B ≤ 4 * u := by
    constructor <;> dsimp [A, B, u] <;> field_simp <;>
      linarith [pow_le_pow_right₀ hx1 (by decide : 12 ≤ 14)]
  have hInv {q : ℝ} (hq : x ^ 24 ≤ q) : q⁻¹ ≤ u := inv_anti₀ (by positivity) hq
  have he' := he.trans (hInv (pow_le_pow_right₀ hx1 (by decide)))
  have hs := hInv ((pow_le_pow_right₀ hx1 (by omega)).trans hScaleControls.mesh_pow_le_scale)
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
    _ ≤ _ := (le_mul_of_one_le_right g.base_scale_pos.le (by bound)).trans hwg
  have hw := (one_le_pow₀ hs).trans hws
  have hwd : x ^ 16 ≤ wd := (pow_le_pow_right₀ hx (by omega)).trans <|
    hScaleControls.mesh_pow_le_scale.trans <| (le_self_pow₀ hs (by decide)).trans hws
  have hD : 256 * wd ^ 2 ≤ G := by
    have : wd ^ 4 ≤ (x ^ 2 * wd) ^ 4 := by gcongr; rw [mul_comm]; bound
    linarith [pow_le_pow_right₀ hw (by decide : 2 ≤ 4),
      hScaleControls.window_top_pow_four_le_budget]
  rw [pow_add]
  set c := logBase ^ 3
  have hpmax := hScaleControls.log_bound_pow_le_mesh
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
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by bound)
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
  have hj :=
    one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hSp).trans hR.scale_grid_span_pow_le_beta) hp
  have hw := (one_le_pow₀ hS).trans (RegimeBounds.scale_pow_ten_le_width hR)
  have hb : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    bound
  have hl : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.log_bound_ge_two_hundred]
  have ht := hR.thin
  have hβ := hR.scale_grid_span_pow_le_beta
  have hk := hR.arity_scale_pow_le_beta
  cases hR
  constructor <;> first
  | assumption
  | exact fun P hP ↦ (ht P hP).imp_right (·.trans (by gcongr))
  | exact hβ.trans' (by gcongr)
  | exact hk.trans' (by gcongr)
  | apply le_trans ?_ (by assumption)
    gcongr

end ShuktaAnalysis

namespace ShuktaAnalysis.FiniteResidueProbabilities
open MeasureTheory
open scoped BigOperators
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

/-- Applies psi to X mod s below threshold s * u and falls back to F above it. -/
def uniformModCoupling {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : DigitSampleSpace → ZMod r) (F : DigitSampleSpace → Γ) : DigitSampleSpace → Γ :=
  fun ω ↦ if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

/-- Shows that the rejection-coupled modular reduction variable is uniformly distributed. -/
theorem uniform_mod_coupling_is_uniform {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ]
    (hru : s * u ≤ r) {ψ : ℕ → Γ} (hψ : Function.Bijective fun v : Fin s ↦ ψ v)
    {X : DigitSampleSpace → ZMod r} {F : DigitSampleSpace → Γ} (hX : IsLocallyUniform X) (hF : IsLocallyUniform F)
    {I J : Finset RichIndex} (hI : DependsOn X ↑I) (hJ : DependsOn F ↑J) (hd : Disjoint I J) :
    IsLocallyUniform (uniformModCoupling s u ψ X F) ∧ DependsOn (uniformModCoupling s u ψ X F) ↑(I ∪ J) := by
  let C (x : ZMod r × Γ) := if x.1.val < s * u then ψ (x.1.val % s) else x.2
  have hloc := hX.1.commonRefinement hF.1
  have hs : Fintype.card Γ = s := by simpa using (Fintype.card_of_bijective hψ).symm
  refine ⟨⟨hloc.comp C, fun c ↦ ?_⟩,
    depends_on_of_determined_by (depends_on_pair_union hI hJ) (determined_by_of_comp _ C)⟩
  obtain ⟨v, rfl⟩ := hψ.2 c
  have hs0 := Nat.zero_lt_of_lt v.isLt
  have hB : Loc (fun ω ↦ s * u ≤ (X ω).val ∧ F ω = ψ v) :=
    hloc.comp (fun x ↦ s * u ≤ x.1.val ∧ x.2 = ψ v)
  rw [fin_prob_congr (B := fun ω ↦ ((X ω).val < s * u ∧ (X ω).val % s = v.val) ∨ s * u ≤ (X ω).val ∧ F ω = ψ v) fun ω ↦ ?_,
    uniform_event_prob_disjoint_union hB fun ω h h' ↦ by omega, modular_approximation_bound hX (fun z ↦ z < s * u ∧ z % s = v.val),
    show (Finset.range r).filter (fun z ↦ z < s * u ∧ z % s = v.val) =
      (Finset.range (s * u)).filter (fun z ↦ z % s = v.val) by ext v; simp; omega, card_range_mod_eq_of_mul v.isLt,
    event_prob_mul_of_indep (indep_of_disjoint_coordinate_support hI hJ hd) (fun x ↦ s * u ≤ x.val) (· = ψ v), uniform_prob_zmod_val_ge hX hru,
    hF.2 (ψ v), hs, Nat.cast_sub hru]
  · field_simp [NeZero.ne r, hs0.ne']
    push_cast
    ring
  simp only [uniformModCoupling]
  split_ifs with h
  · simp only [h, true_and, not_le.2 h, false_and, or_false]
    exact ⟨fun e ↦ congrArg Fin.val (hψ.1 (a₁ := ⟨_, Nat.mod_lt _ hs0⟩) e), congrArg ψ⟩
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
        uniformEventProb (fun ω ↦ E ω ≠ reduceIntVariable m (liftModularBasisVector L) ω) ≤ (m : ℝ) / q ∧
        uniformEventProb (fun ω ↦ E₀ ω ≠ reduceIntVariable m (liftModularBasisVector Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → uniformEventProb (fun ω ↦ E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          reduceIntVariable m (liftModularBasisVector (shiftBy X fun ω' => -(v : ℤ) * liftModularBasisVector Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q
  have hBaseSqLeSqrt : b ^ 2 ≤ Q := Nat.le_sqrt.2 (by nlinarith)
  have hBaseLeQ : b ≤ Q := by nlinarith
  have hSqrtLeQuot := hq' ▸ (Nat.le_div_iff_mul_le (by omega)).2 (Nat.sqrt_le q)
  have hSqrtMulQuotLe := hq' ▸ Nat.mul_div_le q Q
  have hQuotLeTwoSqrt : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    nlinarith [show q < (Q + 1) * (Q + 1) from Nat.lt_succ_sqrt q]
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, coordSetC, hScalarImageClosed, hCUniform, hCDepSupport⟩ := exists_fresh_uniform_block (ZMod b) I
  have hApproximationErrorLe := depends_on_of_realizes_base_block hCDepSupport
  obtain ⟨tagInvariantSpliceProduct, hWeightedVarianceTerm, hDerivedBoundOrVanishing, hFallbackABUnif, hFallbackABSupport⟩ := exists_fresh_uniform_block (ZMod Q × ZMod q') (I ∪ coordSetC)
  have hFallbackABDep := depends_on_of_realizes_base_block hFallbackABSupport
  have hReducedNodeDistLe := Finset.disjoint_union_left.1 hDerivedBoundOrVanishing
  let divModPairMap := fun v : ℕ ↦ ((v : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  let AB := uniformModCoupling (Q * q') 1 divModPairMap L tagInvariantSpliceProduct
  obtain ⟨hABUniform, hABDependsOn⟩ := uniform_mod_coupling_is_uniform (u := 1) (ψ := divModPairMap) (by simpa using hSqrtMulQuotLe) (by
      refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp [ZMod.card]⟩
      rintro ⟨a, d⟩
      refine ⟨⟨a.val + Q * d.val, by nlinarith [a.val_lt, Nat.mul_le_mul_left Q d.val_lt]⟩, ?_⟩
      simp [divModPairMap, Nat.add_mul_div_left _ _ (NeZero.pos Q), Nat.div_eq_of_lt a.val_lt]) hL hFallbackABUnif hI hFallbackABDep hReducedNodeDistLe.1
  let A := fun ω ↦ (AB ω).1
  let B := fun ω ↦ (AB ω).2
  let X := fun ω ↦ (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y := fun ω ↦ B ω - (((C ω).val : ℕ) : ZMod q')
  have hABCPairUnif := locally_uniform_pair_iff.2 ⟨hABUniform, hCUniform, indep_of_disjoint_coordinate_support hABDependsOn hApproximationErrorLe (Finset.disjoint_union_left.2 ⟨hScalarImageClosed, hReducedNodeDistLe.2.symm⟩)⟩
  have hlt (a : ZMod Q) (c : ZMod b) : a.val + Q * c.val < q₀ := by
    rw [hq₀]
    nlinarith [a.val_lt, Nat.mul_le_mul_left Q c.val_lt]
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
  have hmcast : Function.Bijective (fun v : Fin m ↦ (v.val : ZMod m)) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z ↦ ⟨⟨z.val, z.val_lt⟩, z.natCast_zmod_val⟩, by simp [ZMod.card]⟩
  let E := uniformModCoupling m (q / m) Nat.cast L PositiveSubspaceTerm
  let coupledCMod := uniformModCoupling m (b / m) Nat.cast C FC
  let E0 := fun ω => (((B ω).val : ℕ) : ZMod m) - coupledCMod ω
  obtain ⟨hCoupledCModUnif, hCoupledCModDep⟩ := uniform_mod_coupling_is_uniform (ψ := Nat.cast) (Nat.mul_div_le b m) hmcast
    hCUniform hFallbackCUnif hApproximationErrorLe hFallbackCDep
    (Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) hSeparatingWitness)
  obtain ⟨hEUniform, hEDependsOn⟩ := uniform_mod_coupling_is_uniform (ψ := Nat.cast) (Nat.mul_div_le q m) hmcast
    hL hFallbackEUnif hI hFallbackEDepends
    (Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) hLowerDigitsReconstruct)
  let Z := fun ω => ((liftModularBasisVector L ω, E ω), B ω)
  have hSlopeRegularity : DependsOn Z ↑(I ∪ coordSetFE ∪ hWeightedVarianceTerm) := by
    intro x y h
    simp only [Z, E, AB, liftModularBasisVector, B, hI fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)),
      hEDependsOn fun i hi => h i (Finset.mem_union_left _ hi), hABDependsOn fun i hi => h i (by simp at hi ⊢; tauto)]
  have hSubgradBound := Indep.shearTransform hCoupledCModUnif (indep_of_disjoint_coordinate_support hCoupledCModDep hSlopeRegularity (by
    simp only [Finset.disjoint_union_right, disjoint_comm] at *
    tauto)) fun z => Equiv.subLeft (z.2.val : ZMod m)
  refine ⟨E, E0, locally_uniform_pair_iff.2 ⟨hEUniform, hSubgradBound.1,
    (Indep.mono hSubgradBound.2 (determined_by_refl E0) fun ω w h => congrArg (fun z => z.1.2) h).symm⟩,
    Indep.mono hSubgradBound.2 (determined_by_refl E0) fun ω w h => congrArg Prod.fst h, ?_⟩
  have hmod {r u : ℕ} {X : DigitSampleSpace → ZMod r} {F : DigitSampleSpace → ZMod m} {o}
      (h : (X o).val < m * u) :
      uniformModCoupling m u Nat.cast X F o = ((X o).val : ZMod m) := by
    simp [uniformModCoupling, h, ZMod.natCast_mod]
  have hY ω (h : (C ω).val ≤ (B ω).val) :
      liftModularBasisVector Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    have hc : ((C ω).val : ZMod q').val = (C ω).val :=
      ZMod.val_cast_of_lt (h.trans_lt (B ω).val_lt)
    simp only [liftModularBasisVector, Y, ZMod.val_sub (hc.symm ▸ h), hc]
  have hb0 := NeZero.pos b
  have hTail {r t : ℕ} [NeZero r] [NeZero t] {V : DigitSampleSpace → ZMod r} (hV : IsLocallyUniform V) :
      uniformEventProb (fun ω ↦ t * (r / t) ≤ (V ω).val) ≤ (t : ℝ) / r := by
    rw [uniform_prob_zmod_val_ge hV (Nat.mul_div_le _ t), ← Nat.mod_eq_sub_mul_div]
    gcongr
    exact (Nat.mod_lt _ (NeZero.pos t)).le
  have hProbLTailSqrt : uniformEventProb (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [hq']
    refine (hTail (t := Q) hL).trans (cast_div_le_div_of_nat_cross_mul (NeZero.pos _) hb0 ?_)
    exact (Nat.mul_le_mul_left Q hBaseLeQ).trans ((Nat.sqrt_le q).trans (Nat.le_mul_of_pos_left q hm0))
  have hDivModLeDivBase : (m : ℝ) / q ≤ (m : ℝ) / b := by gcongr; nlinarith
  have hProbBLtC : uniformEventProb (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (uniform_event_prob_mono2 fun ω h => h.trans (ZMod.val_lt _)).trans ?_
    rw [uniform_prob_zmod_val_lt (locally_uniform_snd_of_pair (E := A) (E' := B) hABUniform) (hBaseLeQ.trans hSqrtLeQuot)]
    apply cast_div_le_div_of_nat_cross_mul (NeZero.pos _) hb0
    nlinarith [Nat.le_mul_of_pos_left q' hm0]
  have hProbCLtTwoK : uniformEventProb (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · simp [uniform_prob_zmod_val_lt hCUniform h]
    · refine (finite_entropy_formula _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast hb0)]
      norm_cast
      omega
  have hDivBaseNonneg : 0 ≤ (m : ℝ) / b := by positivity
  have hLtail := hTail (t := m) hL
  have hCtail := hTail (t := m) hCUniform
  let union := @DigitFiltrationStabilizerProjection.event_prob_or_le_add
  refine ⟨?_, ?_, fun v statusFlagWeight => ?_⟩
  · refine (uniform_event_prob_mono2 fun ω h => ?_).trans hLtail
    contrapose! h
    simp [E, hmod (F := PositiveSubspaceTerm) h, reduceIntVariable, liftModularBasisVector]
  · refine (uniform_event_prob_mono2 fun ω h => ?_).trans ((union hProbBLtC hCtail).trans ?_)
    · contrapose! h
      simp [E0, reduceIntVariable, coupledCMod, hmod (F := FC) h.2, hY _ h.1, Nat.cast_sub h.1]
    · simp only [mul_div_assoc]
      linarith
  refine (uniform_event_prob_mono2 fun ω h => ?_).trans
    ((union (union (union (union hProbLTailSqrt hLtail) hCtail) hProbBLtC) hProbCLtTwoK).trans ?_)
  · contrapose! h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hl : (L ω).val = (A ω).val + Q * (B ω).val := by
      simp only [A, B, AB, uniformModCoupling, mul_one, if_pos h1, Nat.mod_eq_of_lt h1, divModPairMap,
        ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h1), Nat.mod_add_div]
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
    simp only [E, E0, coupledCMod]
    rw [hSubgradBound, ZMod.val_cast_of_lt ((Nat.sub_le _ _).trans_lt (hlt (A ω) (C ω))), Int.cast_natCast, hmod (F := PositiveSubspaceTerm) h2]
    rw [hmod (F := FC) h3, hl, Nat.cast_sub hCoordinateErrorBound, Nat.cast_mul, Nat.cast_sub h4]
    push_cast
    ring
  · simp only [add_div, mul_div_assoc]
    linarith

open MeasureTheory

theorem trimmed_weight_indicator (k : ℕ) (s : Set ℝ) (f : ℝ → ℝ≥0) :
    dampedDigitWeight k (s.indicator f) = s.indicator (dampedDigitWeight k f) := by
  funext μ
  by_cases h : μ ∈ s <;> simp [dampedDigitWeight, h]

theorem restrict_digit_interval_div_eq_smul (p : ℕ) (γ : ℝ → ℝ≥0) (c : ℝ≥0) : restrictToDigitInterval p (fun μ ↦ γ μ / c) = c⁻¹ • restrictToDigitInterval p γ := by
  funext μ
  by_cases h : μ ∈ DigitFiltrationSynthesis.openDigitInterval p <;> simp [restrictToDigitInterval, h, div_eq_inv_mul]

theorem measurable_trimmed_weight (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (dampedDigitWeight k f) := by
  unfold dampedDigitWeight
  exact (hf.sub (measurable_real_toNNReal.div_const _)).max (hf.div_const _)

theorem trimmed_weight_le (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : dampedDigitWeight k f μ ≤ f μ :=
  max_le tsub_le_self (NNReal.half_le_self _)

theorem trimmed_weight_eq_zero_of_eq_zero {k : ℕ} {f : ℝ → ℝ≥0} {μ : ℝ} (h : f μ = 0) : dampedDigitWeight k f μ = 0 :=
  by simp [dampedDigitWeight, h]

theorem isDigitWeight_of_measurable_le {p : ℕ} {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    IsDigitWeight p γ :=
  ⟨hγ, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB μ⟩⟩

theorem measurable_piecewise_fst_threshold {p : ℕ} (hDigitIntervalMeasurable : DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0}
    (hγ : Measurable γ) : Measurable (restrictToDigitInterval p γ) := hγ.indicator (measurableSet_Ioo : MeasurableSet (Set.Ioo 1 (p : ℝ)))

open Set in
/-- Replaces the restricted trimmed-weight deficit integral on [1, p) by the full real-line difference. -/
theorem integral_trimmed_restricted_sub_eq {p : ℕ} (hDigitIntervalMeasurable : DigitFiltrationSynthesis.openDigitInterval p = Ioo 1 (p : ℝ)) (k : ℕ) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Icc 1 (2 * l))
    (hBarycenterTranslationEq : 2 * l < p) :
    ∫ μ in Ico (1 : ℝ) p, (2 * (dampedDigitWeight k (restrictToDigitInterval p f) μ : ℝ) - restrictToDigitInterval p f μ) =
      2 * (∫ μ, (dampedDigitWeight k f μ : ℝ)) - ∫ μ, (f μ : ℝ) := by
  have hInt : Integrable fun μ ↦ (f μ : ℝ) :=
    (Measure.integrableOn_of_bounded (M := l) (by simp) hf.coe_nnreal_real.aestronglyMeasurable
      (.of_forall fun μ ↦ by simpa using hfl μ) : IntegrableOn _ (Icc 1 (2 * l))).integrable_of_forall_notMem_eq_zero
      fun μ h ↦ by simpa using mt (hsupp μ) h
  have hTrim : Integrable fun μ ↦ (dampedDigitWeight k f μ : ℝ) :=
    hInt.mono' (measurable_trimmed_weight k hf).coe_nnreal_real.aestronglyMeasurable
      (.of_forall fun μ ↦ by simpa using NNReal.coe_le_coe.2 (trimmed_weight_le k f μ))
  rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
  calc _ = ∫ μ in Ioo (1 : ℝ) p, (2 * (dampedDigitWeight k f μ : ℝ) - f μ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun μ hx ↦ ?_
        simp only [restrictToDigitInterval, hDigitIntervalMeasurable, trimmed_weight_indicator, indicator_of_mem hx]
    _ = _ := by
        rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hx ↦ ?_,
          integral_sub (hTrim.const_mul 2) hInt, integral_const_mul]
        have h0 : f μ = 0 := by
          by_contra! h
          exact hx ⟨(hsupp μ h).1, (hsupp μ h).2.trans (by exact_mod_cast hBarycenterTranslationEq.le)⟩
        simp [h0, trimmed_weight_eq_zero_of_eq_zero h0]

open Set in
/-- Bounds the log-measure L2 norm squared of a restricted supported digit weight by 4 * l^2. -/
theorem integral_sq_restricted_weight_le {p : ℕ} (hDigitIntervalMeasurable : DigitFiltrationSynthesis.openDigitInterval p = Ioo 1 (p : ℝ)) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Icc 1 (2 * l)) :
    ∫ μ, (restrictToDigitInterval p f μ : ℝ) ^ 2 ∂logDigitMeasure p ≤ 4 * l ^ 2 := by
  have hF μ : (restrictToDigitInterval p f μ : ℝ) ≤ f μ :=
    NNReal.coe_le_coe.2 (indicator_le_self _ _ _)
  unfold logDigitMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hle : ∀ μ, (ENNReal.ofReal μ⁻¹).toReal • (restrictToDigitInterval p f μ : ℝ) ^ 2 ≤
      (Icc 1 (2 * l)).indicator (fun _ ↦ l) μ := by
    intro μ
    by_cases h0 : f μ = 0
    · have hz : restrictToDigitInterval p f μ = 0 := by simp [restrictToDigitInterval, h0]
      simpa [hz] using
        (indicator_nonneg (s := Icc 1 (2 * l)) (f := fun _ ↦ l) (fun _ _ ↦ by linarith) μ)
    have hx := hsupp μ h0
    have hx0 := zero_lt_one.trans_le hx.1
    rw [indicator_of_mem hx, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, inv_mul_le_iff₀ hx0, sq]
    exact mul_le_mul ((hF μ).trans (hfμ μ hx0.le)) ((hF μ).trans (hfl μ)) (by positivity) hx0.le
  refine (integral_mono_of_nonneg (.of_forall fun μ ↦ by positivity) ((integrable_const l).indicator measurableSet_Icc)
    (.of_forall hle)).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
  calc
    _ ≤ volume.real (Icc 1 (2 * l)) * l := by
      gcongr
      exact ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
    _ ≤ _ := by rw [Real.volume_real_Icc, max_eq_left (by linarith)]; nlinarith

end ShuktaAnalysis

namespace ShuktaAnalysis.DigitWeightTrim
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone ProjectiveDigit

variable {p : ℕ} [Fact p.Prime]

theorem is_digit_weight_trimmed (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) : IsDigitWeight p (dampedDigitWeight k f) := by
  rcases hf with ⟨hf, C, hC⟩
  exact ⟨measurable_trimmed_weight k hf, C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact (trimmed_weight_le k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

private theorem coe_damped (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hx : 0 ≤ μ) :
    (dampedDigitWeight k f μ : ℝ) = max ((f μ : ℝ) - μ / k) (f μ / 2) := by
  rw [dampedDigitWeight, NNReal.coe_max, NNReal.coe_sub_def]
  push_cast [Real.coe_toNNReal _ hx]
  rw [max_assoc, max_eq_right (show 0 ≤ (f μ : ℝ) / 2 by positivity)]

private theorem integrable_sq_log_digit_measure {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) :
    Integrable (fun μ ↦ (f μ : ℝ) ^ 2) (logDigitMeasure p) := by
  simpa [sq] using integrable_slope_product hf hf
    (DigitFiltrationSynthesis.ProjectorDecomposition.log_measure_compl_interval (p := p))

open Real in
/-- Expresses the quadratic pairing deficit of the trimmed digit weight as a Lebesgue integral over [1, p). -/
theorem trimmed_weight_pairing_deficit_eq (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * dampedDigitWeight k f μ ∂logDigitMeasure p) -
        (k : ℝ) ^ 2 * (∫ μ, (dampedDigitWeight k f μ : ℝ) ^ 2 ∂logDigitMeasure p + ∫ μ, ((f - dampedDigitWeight k f) μ : ℝ) ^ 2 ∂logDigitMeasure p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (dampedDigitWeight k f μ : ℝ) - f μ) := by
  have he := is_digit_weight_trimmed k hf
  have h0 := DigitFiltrationSynthesis.ProjectorDecomposition.log_measure_compl_interval (p := p)
  have ha := integrable_sq_log_digit_measure he
  have hb := integrable_sq_log_digit_measure (hf.subtractProfiles he.1)
  rw [← integral_add ha hb, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  erw [← integral_sub (((integrable_slope_product hf he h0).const_mul _).const_mul _) ((ha.add hb).const_mul _)]
  rw [integral_logDigitMeasure_eq_Ico, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hx ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub (trimmed_weight_le k f μ)]
  have hμ := zero_lt_one.trans_le hx.1
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [coe_damped k f hμ.le, max_def]
  split <;> field_simp [hμ.ne', Nat.cast_ne_zero.2 hk] <;> ring

section DigitFiltrationModel
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M)

theorem projective_line_vector_std_eq : projectiveLineVector p (e p 0) (e p 1) = projectiveDigitVector := by
  funext v
  cases v <;> rfl

open Real in
/-- Approximates the Fourier kernel of a digit weight by the scaled convolution of its trimmed and residual parts. -/
theorem dist_fourier_kernel_trimmed_split (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = log p) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f)
    (hfx : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hWeightZeroAboveHi : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (realPlaceFourierKernel p N (windowLogLinearForm B f) s) ((N.card : ℝ≥0) • (windowLogLinearForm B (dampedDigitWeight N.card f) s ⊞₂
      windowLogLinearForm B (f - dampedDigitWeight N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(log p) / p := by
  set k := N.card
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  set A := {μ | 2 * μ ≤ k * (f μ : ℝ)}
  have hs : MeasurableSet A := measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.1.coe_nnreal_real)
  set F1 := A.indicator f
  set f2 := Aᶜ.indicator f
  have h1 : IsDigitWeight p F1 := hf.nonneg_memLp_indicator hs
  have h2 := hf.nonneg_memLp_indicator hs.compl
  have hw μ : F1 μ * f2 μ = 0 := by
    by_cases h : μ ∈ A <;> simp [F1, f2, h]
  have hsum (g : ℝ → ℝ≥0) : A.indicator g + Aᶜ.indicator g = g := Set.indicator_self_add_compl _ _
  have hd : dampedDigitWeight k f = dampedDigitWeight k F1 + dampedDigitWeight k f2 := by
    simp only [F1, f2, trimmed_weight_indicator, hsum]
  have hr : f - dampedDigitWeight k f = (F1 - dampedDigitWeight k F1) + (f2 - dampedDigitWeight k f2) := by
    ext μ
    by_cases h : μ ∈ A <;> simp [F1, f2, trimmed_weight_indicator, h]
  have he1 := is_digit_weight_trimmed k h1
  have he2 := is_digit_weight_trimmed k h2
  have hr1 := h1.subtractProfiles he1.1
  have hr2 := h2.subtractProfiles he2.1
  have h := DigitFiltrationModel.fiber_projective_add_of_disjoint B SpecialFiberModel.linearIndependent_digit_basis_pair h1 h2 hw N s
  rw [hsum, projective_line_vector_std_eq] at h
  rw [h, hr, hd, ← box_four_lines_eq_box_add_weights B he1 hr1 he2 hr2 (OnePoint.coe_ne_infty s), smul_box_distrib]
  refine (dist_box_le_sum_dist _ _ _ _).trans ((add_le_add (dist_le_zero.2 ?_) ?_).trans_eq (zero_add _))
  · have hb μ (h : μ ∈ A) : F1 μ = f μ := Set.indicator_of_mem h f
    have h0 μ (h : μ ∉ A) : F1 μ = 0 := Set.indicator_of_notMem h f
    have hc := DigitFiltrationModel.fiber_eq_two_lines_of_weight_range B SpecialFiberModel.linearIndependent_digit_basis_pair h1 N
      (fun μ hx => (em (2 * μ ≤ k * (f μ : ℝ))).symm.imp (h0 μ) fun h => by rw [hb μ h]; exact ⟨h, hfx μ hx⟩)
      (OnePoint.coe_ne_infty s)
    rw [projective_line_vector_std_eq] at hc
    rw [hc, smul_box_distrib, ← DigitFiltrationModel.vector_smul_invariant B he1 _ (projective_vector_ne_zero _),
      ← DigitFiltrationModel.vector_smul_invariant B hr1 _ (projective_vector_ne_zero _)]
    have hk' : (k : ℝ≥0) ≠ 0 := by positivity
    have hpoint μ (hx : μ ∈ Set.Ico (1 : ℝ) p) :
        (k : ℝ≥0) * F1 μ - μ.toNNReal = (k : ℝ≥0) * dampedDigitWeight k F1 μ ∧
        ({μ | F1 μ ≠ 0}.indicator toNNReal) μ = (k : ℝ≥0) * (F1 μ - dampedDigitWeight k F1 μ) := by
      by_cases h : μ ∈ A
      · have hx0 := zero_lt_one.trans_le hx.1
        have ht : μ.toNNReal + (k : ℝ≥0) * F1 μ / 2 ≤ k * F1 μ := by
          rw [← NNReal.coe_le_coe, hb μ h]
          push_cast [coe_toNNReal _ hx0.le]
          change 2 * μ ≤ _ at h
          linarith
        have hl := (le_self_add (b := (k : ℝ≥0) * F1 μ / 2)).trans ht
        have hn := right_ne_zero_of_mul (ne_of_gt ((Real.toNNReal_pos.2 hx0).trans_le hl))
        have he : (k : ℝ≥0) * F1 μ - μ.toNNReal = (k : ℝ≥0) * dampedDigitWeight k F1 μ := by
          rw [dampedDigitWeight, mul_max_of_nonneg _ _ zero_le, mul_tsub, mul_div_cancel₀ _ hk',
            ← mul_div_assoc, max_eq_left (le_tsub_of_add_le_left ht)]
        exact ⟨he, by rw [Set.indicator_of_mem (show μ ∈ {μ | F1 μ ≠ 0} from hn), mul_tsub, ← he,
          tsub_tsub_cancel_of_le hl]⟩
      · simp [h0 μ h, dampedDigitWeight]
    congr 1 <;> refine F_congr_on_measure_support B ?_ ?_ (projective_vector_ne_zero _) (fun μ hx ↦ ?_)
    · exact (h1.smul _).subtractProfiles measurable_real_toNNReal
    · exact he1.smul _
    · exact (hpoint μ hx).1
    · exact IsDigitWeight.identityHom.nonneg_memLp_indicator (h1.1 (measurableSet_singleton 0)).compl
    · exact hr1.smul _
    · exact (hpoint μ hx).2
  · have hA := admissible_fiber_field N s h2
    let a := hom (baseTower N) f2
    let b t := hom (scaledMidpointDistance N s t) f2
    let h2'' μ := f2 μ / 2
    have hh2' : IsDigitWeight p h2'' := by
      convert h2.smul (2⁻¹) using 1
      funext μ
      exact div_eq_inv_mul ..
    let g2 := (k : ℝ≥0) • h2''
    have hg2' : IsDigitWeight p g2 := hh2'.smul _
    let D μ := uniformLimitScore N (f2 μ / toNNReal μ)
    let X : ℝ := hi * (k / p)
    have hX : 0 ≤ X := by positivity
    have hM μ : f2 μ = 0 ∨ (f2 μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
      classical
      by_cases h : μ ∈ A <;> simp_all [f2, A, not_le]
    have hR : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
      intro μ hx
      have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
      by_cases hz : f2 μ = 0
      · simp [D, hz, residual_zero_weight, hX]
      obtain ⟨hfe, hlt⟩ := (hM μ).resolve_left hz
      refine mul_le_mul (not_lt.1 fun hc => hz (hfe.trans (hWeightZeroAboveHi μ hx hc)))
        (ProjectiveNodeScores.uniform_limit_score_le_card_div_prime N hk ?_) (D μ).2 hhi
      rw [coe_div_toNNReal_of_nonneg hx0.le, hfe, ← mul_div_assoc, div_le_iff₀ hx0]
      linarith
    have ha' (μ : ℝ) (hx : 0 < μ) : (a μ : ℝ) = (k * f2 μ - μ * D μ) / 2 := by
      dsimp only [a, D]
      rw [coe_hom_of_nonneg hx.le, coe_base_coefficient, coe_div_toNNReal_of_nonneg hx.le]
      field_simp <;> ring
    have hAB : IsAdmissiblePartitionPair (fiberDirection N s f2) 0 b :=
      ⟨IsDigitWeight.const 0, hA.scaledMidpointDistance, hA.supp⟩
    have hV0 : V B 0 = 0 := by
      change V B (fun _ ↦ 0) = _
      have hz i : B.F (fun _ ↦ 0) (e p i) = 0 :=
        F_eq_zero_of_eq_zero_on_interval B (IsDigitWeight.const 0) (by simp [e]) (fun _ _ ↦ rfl)
      simp [V, hz]
    have hbase : dist (V B a) (V B g2) ≤ X * √(log p) := by
      have hd := dist_spans_le_twice_dist_first B hA.base hg2' (by positivity : 0 ≤ X / 2) fun μ hx ↦ ?_
      · rw [hm] at hd
        linarith
      · have hx0 := zero_lt_one.trans_le hx.1
        rw [ha' μ hx0, abs_le]
        norm_num [g2, h2'']
        constructor <;> nlinarith [mul_nonneg hx0.le (D μ).2, hR μ hx]
    have hHalf : dampedDigitWeight k f2 = h2'' := by
      funext μ
      rcases hM μ with h0 | ⟨hfe, hlt⟩
      · simp [dampedDigitWeight, h0, h2'']
      have hx0 : 0 ≤ μ := by nlinarith [mul_nonneg hk0.le (f μ).2]
      have hle : (f2 μ : ℝ) / 2 ≤ μ / k :=
        (div_le_div_iff₀ two_pos hk0).2 (by rw [hfe]; nlinarith)
      apply NNReal.eq
      rw [coe_damped k f2 hx0, max_eq_right (by linarith)]
      simp [h2'']
    have hRes : f2 - dampedDigitWeight k f2 = h2'' := by
      rw [hHalf]
      exact funext fun μ ↦ tsub_eq_of_eq_add (add_halves (f2 μ)).symm
    have hT : (k : ℝ≥0) • (windowLogLinearForm B (dampedDigitWeight k f2) s ⊞₂ windowLogLinearForm B (f2 - dampedDigitWeight k f2) OnePoint.infty) = V B g2 := by
      rw [hRes, hHalf,
        smul_box_distrib, ← DigitFiltrationModel.vector_smul_invariant B hh2' _ (projective_vector_ne_zero _),
        ← DigitFiltrationModel.vector_smul_invariant B hh2' _ (projective_vector_ne_zero _)]
      exact (plane_pair_eq_box_of_ne B hg2' (OnePoint.coe_ne_infty s)).1.symm
    rw [fiber_projective_lines_eq_field B N _ h2, hT]
    show dist (field B a b) (V B g2) ≤ _
    have hdir : dist (field B 0 b) 0 ≤ X * √(log p) := by
      have hsq := IsAdmissiblePartitionPair.norm_sq_field_eq_integral B hAB
      unfold radialNorm at hsq
      rw [← sqrt_sq dist_nonneg, ← sqrt_sq hX, ← sqrt_mul (sq_nonneg X), hsq, ← hm]
      apply sqrt_le_sqrt
      have hb μ (hx : μ ∈ Set.Ico (1 : ℝ) p) : fieldNormDensity 0 (fun t ↦ b t μ) ≤ X ^ 2 := by
        classical
        have hx0 : 0 < μ := zero_lt_one.trans_le hx.1
        simpa [fieldNormDensity, b, hom, scaledMidpointDistance, D, apply_ite NNReal.toReal, mul_ite, ite_mul,
          Finset.sum_ite_eq, coe_toNNReal _ hx0.le, mul_pow, sq, mul_assoc, mul_left_comm] using
          pow_le_pow_left₀ (mul_nonneg hx0.le (D μ).2) (hR μ hx) 2
      simpa [integral_const, mul_comm] using
        integral_mono_of_nonneg (.of_forall fun μ ↦ by unfold fieldNormDensity; positivity) (integrable_const (X ^ 2))
          ((ae_mem_fundamental_interval (DigitFiltrationModel.measure_compl_digit_interval B)).mono hb)
    have hd := add_le_add hbase hdir
    rw [field, ← box_zero_right (V B g2)]
    rw [field, hV0, MetricCone.box_zero_left] at hd
    refine ((dist_box_le_sum_dist (V B a) _ (V B g2) 0).trans hd).trans_eq ?_
    dsimp [X]
    ring

end DigitFiltrationModel

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

open Finsupp in
/-- Constructs a projective digit filtration model matching a uniform pair of ZMod p variables. -/
theorem exists_digit_model_for_pair {e1x e2x : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e1x e2x)) :
    ∃ B : DigitFiltrationModel p W.M, B.m = D.m ∧
      ∀ γ, IsDigitWeight p γ → (∀ c : ZMod p, windowLogLinearForm B γ c = D.specialFiberSingleDigitFiltration γ fun ω ↦ e1x ω + c * e2x ω) ∧
        windowLogLinearForm B γ OnePoint.infty = D.specialFiberSingleDigitFiltration γ e2x := by
  have := uniform_pair_of_uniform_frame.2 he
  obtain ⟨B, hm, hF, -⟩ := D.exists_digitModel_of_uniform_frame this this.exists_block_of_uniform.choose_spec
  have hs (v) : HasInitialDigitSupport p 2 (projectiveDigitVector v) := by
    intro i hi
    rw [Finset.mem_range]
    by_contra! h
    have h0 : 0 ≠ i := by omega
    have h1 : 1 ≠ i := by omega
    cases v <;> simp [projectiveDigitVector, e, mem_support_iff, h0, h1] at hi
    omega
  refine ⟨B, hm, fun γ hg ↦ ⟨fun c ↦ ?_, ?_⟩⟩
  all_goals
    rw [ProjectiveDigit.windowLogLinearForm, hF γ _ hg (projective_vector_ne_zero _) (hs _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, projectiveDigitVector, e, Finsupp.single_apply]

end ShuktaAnalysis.DigitWeightTrim

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime]

variable {W : PrimeFiberFilteredSystem p}

end ShuktaAnalysis


namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

open ZMod in
/-- Equivalence identifying ZMod (p ^ 1) with ZMod p via the zeroth base-p digit. -/
def zmodPowOneEquiv (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p :=
  Equiv.ofBijective (zmodBaseDigit p 0) (by
    convert (ringEquivCongr (pow_one p)).bijective using 1
    funext x
    apply val_injective p
    simp only [zmodBaseDigit, pow_zero, Nat.div_one, ringEquivCongr_val]
    exact val_cast_of_lt (by simpa using val_lt x))

variable {p : ℕ} [NeZero p]

open ZMod in
theorem zero_digit_sub_nat_mul (a b : ZMod (p ^ 1)) (c : ℕ) :
    zmodBaseDigit p 0 (a - (c : ZMod (p ^ 1)) * b) = zmodBaseDigit p 0 a - (c : ZMod p) * zmodBaseDigit p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  simp [zmodBaseDigit, natCast_val, cast_sub hd, cast_mul hd, cast_natCast hd]

theorem uniform_digit_of_lt_length {E : DigitSampleSpace → ZMod (p ^ 1)} (h : IsLocallyUniform E) : IsLocallyUniform (zmodBaseDigit p 0 ∘ E) :=
  locally_uniform_comp_equiv h (zmodPowOneEquiv p)

theorem joint_uniform_digit_pair {E E₀ : DigitSampleSpace → ZMod (p ^ 1)} (h : IsLocallyUniform (commonRefinement E E₀)) :
    IsLocallyUniform (commonRefinement (zmodBaseDigit p 0 ∘ E) (zmodBaseDigit p 0 ∘ E₀)) :=
  locally_uniform_comp_equiv h ((zmodPowOneEquiv p).prodCongr (zmodPowOneEquiv p))

theorem joint_uniform_add_left {a b : DigitSampleSpace → ZMod p} (h : IsLocallyUniform (commonRefinement a b)) (c : ZMod p) :
    IsLocallyUniform (commonRefinement (fun ω ↦ a ω - c * b ω) b) := by
  simpa [sub_eq_add_neg] using h.joint_uniform_add_fiberwise (fun z ↦ -(c * z))

end ShuktaAnalysis

namespace ShuktaAnalysis.SingleDigitPairing
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

end ShuktaAnalysis.SingleDigitPairing

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

open Finset in
/-- Bounds the approximate shear-node evaluations and their pairing-minus-norm deficit at a prime fiber. -/
theorem local_shear_pairing_sub_norm_sq_le {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W) (D : SingleDigitFiltrationSystem c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂logDigitMeasure p ≤ 4 * l ^ 2)
    (hScaledPairingBound : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e₁ e₂))
    (z : Fin k → W.M.F) (E' : PolynomialFiltrations.DivisorFiltrationData W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = castIntMatrix _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (hExtensionAtNodes : ∀ v : Fin k, dist (z v) (c.levelSliceRel (D.specialFiberSingleDigitFiltration f fun ω ↦ e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).evaluationFiber ((Q : PrimeFieldClosure p), 1)) ≤ 1)
    (statusFlagWeight : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).evaluationFiber (((-((v : ℕ) : ℤ) : ℤ) : PrimeFieldClosure p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((univ : Finset (Fin k)).image fun v : Fin k ↦ -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.levelSliceRel (D.specialFiberSingleDigitFiltration (dampedDigitWeight k f) (fun ω ↦ e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.specialFiberSingleDigitFiltration (f - dampedDigitWeight k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, conePairing (z v) (h (-((v : ℕ) : ℤ))) - radialNorm (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (dampedDigitWeight k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by norm_cast; omega
  have hl0 : (0 : ℝ) ≤ l := by linarith
  let f' := dampedDigitWeight k f
  let f'' := f - f'
  have hf' : IsDigitWeight p f' := DigitWeightTrim.is_digit_weight_trimmed k hf
  have hr : IsDigitWeight p f'' := hf.subtractProfiles hf'.1
  have hm := D.digit_measure_eq_logDigitMeasure (hk.trans hkp)
  obtain ⟨B, hmB, hF⟩ := DigitWeightTrim.exists_digit_model_for_pair D he
  let L := ProjectiveDigit.windowLogLinearForm B
  let T (s : ℤ) := L f' (s : ZMod p) ⊞₂ L f'' OnePoint.infty
  let a (v : Fin k) : ℤ := -(v : ℕ)
  let A (v : Fin k) : OnePoint (ZMod p) := (a v : ZMod p)
  let R (v : Fin k) := D.specialFiberSingleDigitFiltration f fun ω ↦ e₁ ω - (v.val : ZMod p) * e₂ ω
  let X := fun v ↦ c.levelSliceRel (R v)
  let Y := fun s ↦ (k : ℝ≥0) • c.levelSliceRel (T s)
  have hV v : L f (A v) = R v := by
    simpa [A, a, R, L, sub_eq_add_neg] using (hF f hf).1 (a v : ZMod p)
  let eval (s : ℤ) := (E'.h W.mass).evaluationFiber ((s : PrimeFieldClosure p), 1)
  have hL (s : ℤ) : dist (eval s) (Y s) ≤ k * δ + 1 := by
    have hi := DigitWindowLifts.interpolation_node_injective (PrimeFieldClosure p) p hkp
    have heval := integer_node_conv_eq_frame_eval p hi W.mass E'
      (fun v ↦ (hg v).trans (DigitWindowLifts.cast_shear_matrix_eq_node_matrix _ v)) s
    have hmap := map_integer_node_projective_conv p hi c.φ (c.subspaceRank Unit) R s
    have hd := integer_node_conv_dist_le_sum p hi E'.z
      (fun v ↦ RankedSubspaceSystem.mapFiltration c.φ (c.subspaceRank Unit) (R v)) s
    rw [heval, hmap] at hd
    refine (dist_triangle _ _ _).trans (add_le_add (hd.trans ?_) ?_)
    · rw [hz]
      exact (sum_le_sum fun v _ ↦ hExtensionAtNodes v).trans_eq (by simp)
    · have hN := InvariantSplitWitness.standard_triple_card (DigitWindowLifts.interpolation_node_injective (ZMod p) p hkp)
      change dist (c.levelSliceRel (integerNodeProjectiveConv p _ R s)) (Y s) ≤ _
      dsimp only [Y]
      rw [← c.core_map_smul, c.isometry_core_filtration_map.dist_eq,
        InvariantSplitWitness.node_conv_eq_fourier_kernel (w := L f) fun v ↦ ?_]
      · have h := DigitWeightTrim.dist_fourier_kernel_trimmed_split B
          (InvariantSplitWitness.standardTriple p (DigitWindowLifts.chartTransformedFamily k)) (by omega) (s : ZMod p)
          (hmB ▸ D.digit_measure_finite_support_mass.2.2) hf (fun μ hx ↦ hfμ μ (by linarith [hx.1]))
          (by positivity : 0 ≤ 2 * l) (fun μ _ hx ↦ not_not.1 fun h0 ↦ not_lt_of_ge (hsupp μ h0).2 hx)
        rw [hN] at h
        exact (h.trans_eq (by ring)).trans hScaledPairingBound
      simpa [A, a, InvariantSplitWitness.chartTransformedFamily, DigitWindowLifts.chartTransformedFamily] using hV v
  have hD s (hs : dist (h s) (eval s) ≤ 1) :
      dist (h s) (Y s) ≤ k * δ + 2 := by
    linarith [(dist_triangle _ _ _).trans (add_le_add hs (hL s))]
  have hdv v := hD _ (statusFlagWeight v)
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hY : dist (h s) (Y s) ≤ k * δ + 2 := by
      rcases mem_insert.1 hs with rfl | hs
      · exact hD _ hQ
      obtain ⟨v, -, rfl⟩ := mem_image.1 hs
      exact hdv v
    simpa only [Y, T, L, (hF _ hf').1, (hF _ hr).2] using hY
  have hp g g' (hg : IsDigitWeight p g) (hg' : IsDigitWeight p g') (u v : OnePoint (ZMod p)) :
      conePairing (L g u) (L g' v) = if u = v then ∫ μ, ((g μ : ℝ) * g' μ) ∂logDigitMeasure p else 0 := by
    simpa only [hmB, hm] using ProjectiveDigit.pairing_line_line_eq_integral_ite B hg hg' u v
  have hnorm g (hg : IsDigitWeight p g) v :
      radialNorm (L g v) ^ 2 = ∫ μ, (g μ : ℝ) ^ 2 ∂logDigitMeasure p := by
    simpa [cone_pairing_self, sq] using hp _ _ hg hg v v
  have hN (s) : radialNorm (T s) ^ 2 =
      ∫ μ, (f' μ : ℝ) ^ 2 ∂logDigitMeasure p + ∫ μ, (f'' μ : ℝ) ^ 2 ∂logDigitMeasure p := by
    dsimp only [T]
    rw [radial_norm_sq_box, hnorm _ hf', hnorm _ hr, hp _ _ hf' hr]
    simp [f', f'']
  have hsq : (∫ μ, (f' μ : ℝ) ^ 2 ∂logDigitMeasure p) + ∫ μ, (f'' μ : ℝ) ^ 2 ∂logDigitMeasure p ≤ 4 * l ^ 2 := by
    let J := @DigitWeightTrim.integrable_sq_log_digit_measure p _
    rw [← integral_add (J hf') (J hr)]
    refine (integral_mono ((J hf').add (J hr)) (J hf) fun μ ↦ ?_).trans hf2
    have h1 := trimmed_weight_le k f μ
    change (f' μ : ℝ) ^ 2 + (↑(f μ - f' μ) : ℝ) ^ 2 ≤ _
    rw [NNReal.coe_sub h1]
    nlinarith [(f' μ).2, NNReal.coe_le_coe.2 h1]
  have hYn s : radialNorm (Y s) = k * radialNorm (T s) := by
    simp only [Y, radial_norm_smul, (c.core_map_preserves_pairing_norm _ 0).2, NNReal.coe_natCast]
  have hNorm (x : c.W'.M.F) (hx : radialNorm x ^ 2 ≤ 4 * l ^ 2) : radialNorm x ≤ 2 * l := by
    nlinarith [radial_norm_nonneg x]
  have hYle s : radialNorm (Y s) ≤ k * (2 * l) := by
    rw [hYn]
    exact mul_le_mul_of_nonneg_left (hNorm _ ((hN s).trans_le hsq)) (by positivity)
  have hX v : radialNorm (X v) ≤ 2 * l := by
    dsimp only [X]
    rw [(c.core_map_preserves_pairing_norm _ 0).2, ← hV]
    exact hNorm _ ((hnorm _ hf _).trans_le hf2)
  let I := ∫ μ, ((f μ : ℝ) * f' μ) ∂logDigitMeasure p
  have hXY v : conePairing (X v) (Y (a v)) = k * I := by
    have hs : A v ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    obtain ⟨K, hK, hmem⟩ := ProjectiveDigit.exists_flat_cone_two_lines B hs
    dsimp only [X, Y]
    rw [cone_pairing_smul_right, (c.core_map_preserves_pairing_norm _ _).1, ← hV]
    change _ * conePairing (L f (A v)) (L f' (A v) ⊞₂ L f'' OnePoint.infty) = _
    rw [hK.add _ (hmem _ hf').1 _ (hmem _ hr).2 _ (hmem _ hf).1, hp _ _ hf hf', hp _ _ hf hr]
    simp [hs, I, f']
  have hTerm v : conePairing (z v) (h (a v)) ≤
      k * I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    have h1 : dist (z v) (X v) ≤ δ := hExtensionAtNodes v
    have h2 : radialNorm (z v) ≤ 2 * l + δ := by
      linarith [IsGridStep.radial_norm_le_add_dist (z v) (X v), hX v]
    have e1 := cone_pairing_sub_le_norm_mul_dist (z v) (h (a v)) (Y (a v))
    have e2 := cone_pairing_sub_le_norm_mul_dist (Y (a v)) (z v) (X v)
    rw [cone_pairing_comm (Y _) (z v), cone_pairing_comm (Y _) (X v), hXY] at e2
    linarith [mul_le_mul h2 (hdv v) dist_nonneg (by positivity), mul_le_mul (hYle (a v)) h1 dist_nonneg (by positivity)]
  have hSum := sum_le_sum (s := univ) fun v _ ↦ hTerm v
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  have hQn := (le_abs_self _).trans ((DigitWindowLifts.abs_sub_radial_norm_le_dist (Y Q) (h Q)).trans
    ((dist_comm _ _).le.trans (hD Q hQ)))
  have hDef := DigitWeightTrim.trimmed_weight_pairing_deficit_eq k hf
  rw [← hN Q, ← mul_pow, ← hYn] at hDef
  change _ * (_ * I) - _ = _ at hDef
  have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by linarith
  have hU : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
    nlinarith [mul_nonneg hl0 hδ, sq_nonneg δ]
  change (∑ v : Fin k, conePairing (z v) (h (a v))) - _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ k * (2 * l + δ)),
    mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 2 * (k * (2 * l))),
    mul_le_mul_of_nonneg_left hU (sq_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_left (hYle Q) (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2)),
    mul_le_mul_of_nonneg_left hQn (radial_norm_nonneg (Y Q)),
    sq_nonneg (radialNorm (Y Q) - radialNorm (h Q))]

open Shukta.DigitFiltrations.ProjectiveDigit

variable {p : ℕ} [Fact p.Prime]

/-- Bounds the averaged limit score below l * (2 - eta/2) outside the truncation window. -/
theorem window_score_le_off_truncation (hp : 7 ≤ p) {η l μ : ℝ} (hEtaPos : 0 < η) (het : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ l * (1 - η / 4)) (hhi : l * (1 + η / 2) ≤ p) (hmu1x : 1 ≤ μ) (hmupx : μ < p) (hmuxx : μ ∉ truncateAtLevel η l) {ω : ℝ≥0}
    (hMuMulOmegaBound : μ * ω ≤ l) : μ * ((3 * ω + uniformLimitScore (projectiveTestNodes p) ω) / 2) ≤ l * (2 - η / 2) := by
  have hmu0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h1x, h2x⟩ := hw
    have hb : (uniformLimitScore (projectiveTestNodes p) ω : ℝ) ≤ min (3 * ω - 2 * (p : ℝ) ^ i) (4 * (p : ℝ) ^ i - 3 * ω) := by
      have hp0 : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      set N := projectiveTestNodes p
      have hc := NNReal.coe_pos.2 (zpow_pos hp0 i)
      obtain ⟨om', rfl⟩ := mul_left_surjective₀ (zpow_pos hp0 i).ne' ω
      have H (n : ℕ) : ∀ w, uniformLimitScore N ((p : ℝ≥0) ^ n * w) = (p : ℝ≥0) ^ n * uniformLimitScore N w := by
        induction n with
        | zero => simp
        | succ n ih =>
          intro w
          rw [pow_succ', mul_assoc, mul_assoc, ← ih]
          exact (limit_score_and_map_prime_mul N fun _ ↦ (p : ℝ≥0) ^ n * w).1
      have hZ : uniformLimitScore N ((p : ℝ≥0) ^ i * om') = (p : ℝ≥0) ^ i * uniformLimitScore N om' := by
        rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
        · simpa using H n om'
        · have hn := pow_ne_zero n hp0.ne'
          rw [zpow_neg, zpow_natCast, eq_inv_mul_iff_mul_eq₀ hn, ← H, mul_inv_cancel_left₀ hn]
      rw [hZ]
      push_cast at *
      have h3 : 2 < 3 * (om' : ℝ) := by nlinarith
      have h4 : 3 * (om' : ℝ) < 4 := by nlinarith
      rw [show (uniformLimitScore N om' : ℝ) = _ from (middle_regime_residual hp h3 h4 OnePoint.infty).1]
      rw [le_min_iff]
      constructor <;> nlinarith [min_le_left (3 * (om' : ℝ) - 2) (4 - 3 * om'), min_le_right (3 * (om' : ℝ) - 2) (4 - 3 * om')]
    obtain ⟨d1, d2⟩ := le_min_iff.1 hb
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
      exact_mod_cast five_mul_three_limit_le_three_mul _ ω (three_point_card hp) fun i h ↦ hw ⟨i, h⟩
    nlinarith [mul_le_mul_of_nonneg_left h5 hmu0, mul_le_mul_of_nonneg_left het hl.le]



end ShuktaAnalysis

namespace ShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

namespace ShiftedLatticeFiltration
/-- Rescales a normalized profile e to scale l via mu -> l * e(mu / l). -/
def rescaleWeight (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ ↦ l.toNNReal * e (μ / l)

open Real in
theorem trimmed_weight_rescale {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    dampedDigitWeight k (rescaleWeight l e) = rescaleWeight l (dampedDigitWeight k e) := by
  funext μ
  simp only [dampedDigitWeight, rescaleWeight]
  have h1 : toNNReal μ = l.toNNReal * toNNReal (μ / l) := by
    rw [← toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem rescale_weight_div_self {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : rescaleWeight l e μ / l.toNNReal = e (μ / l) := by
  unfold rescaleWeight
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem integral_rescale_weight {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (rescaleWeight l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  simp_rw [rescaleWeight, NNReal.coe_mul, Real.coe_toNNReal _ hl.le, integral_const_mul]
  rw [Measure.integral_comp_div (fun x ↦ (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem trimmed_weight_le (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : dampedDigitWeight k e x ≤ e x :=
  ShuktaAnalysis.trimmed_weight_le k e x

theorem measurable_trimmed_weight (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (dampedDigitWeight k e) :=
  ShuktaAnalysis.measurable_trimmed_weight k he
end ShiftedLatticeFiltration

private theorem window_bump_eq_zero_of_notMem {η l μ : ℝ} (h : μ ∉ truncateAtLevel η l) : windowBump η l μ = 0 := by
  apply Real.toNNReal_of_nonpos
  simp only [truncateAtLevel, Set.mem_Ioo, not_and_or, not_lt] at h
  exact min_le_iff.2 (h.symm.imp (by intro h; linarith) (by intro h; linarith))

open ProjectiveDigit in
/-- Decomposes the three-node convolution of a plateau weight into a window-bump filtration and a residual filtration. -/
theorem exists_window_bump_conv_split {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W) (hp : 7 ≤ p)
    {η l : ℝ} (hEtaPos : 0 < η) (het : η ≤ 1 / 5) (hl2 : 2 ≤ l) (hlp : 2 * l ≤ p)
    {U : ℝ → ℝ≥0} (hU : IsDigitWeight p U) (hSecondDigitUniform : ∀ μ, U μ ≤ 1) (hLimitTruncationCompatibility : ∀ μ ∈ truncateAtLevel η l, U μ = 1) :
    ∃ gammaMain ga2 : ℝ → ℝ≥0, Measurable gammaMain ∧ Measurable ga2 ∧ (∀ μ, (gammaMain μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (ga2 μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), gammaMain μ - thetaSeries η l = windowBump η l μ) ∧
      ∀ e1x e2x : DigitSampleSpace → ZMod p, IsLocallyUniform (commonRefinement e1x e2x) →
        integerNodeProjectiveConv p (fun i ↦ ((standardTripleLabels i : ℕ) : ℤ)) (fun v ↦ D.specialFiberSingleDigitFiltration (l.toNNReal • U) fun ω ↦ e1x ω + ((standardTripleLabels v : ℕ) : ZMod p) * e2x ω) 6 =
          D.specialFiberSingleDigitFiltration gammaMain (fun ω ↦ e1x ω + 6 * e2x ω) ⊞₂ D.specialFiberSingleDigitFiltration ga2 (fun ω ↦ e1x ω + 2 * e2x ω) := by
  classical
  have hl : 0 < l := by linarith
  let N := projectiveTestNodes p
  let s : OnePoint (ZMod p) := (6 : ZMod p)
  let t : OnePoint (ZMod p) := (2 : ZMod p)
  let γ : ℝ → ℝ≥0 := l.toNNReal • U
  have hg : IsDigitWeight p γ := hU.smul _
  let a := hom (baseTower N) γ
  let b := fun u ↦ hom (scaledMidpointDistance N s u) γ
  have hA : IsAdmissiblePartitionPair (fiberDirection N s γ) a b := admissible_fiber_field N s hg
  have hW u := hA.base.add (hA.scaledMidpointDistance u)
  let O := fun μ ↦ γ μ / μ.toNNReal
  let E := fun μ ↦ μ * (uniformLimitScore N (O μ) : ℝ)
  have hmul μ (hμ : 0 < μ) : μ * (O μ : ℝ) = γ μ := by
    dsimp only [O]
    rw [coe_div_toNNReal_of_nonneg hμ.le, mul_div_cancel₀ _ hμ.ne']
  have hγ μ : (γ μ : ℝ) ≤ l := by
    change (↑(l.toNNReal * U μ) : ℝ) ≤ l
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    exact mul_le_of_le_one_right hl.le (NNReal.coe_le_coe.2 (hSecondDigitUniform μ))
  have hc : N.card = 3 := three_point_card hp
  have hab μ (hμ : 0 < μ) u : ((a + b u) μ : ℝ) =
      (3 * γ μ - E μ) / 2 + if uniformLimitMap N (O μ) s = u then E μ else 0 := by
    simp only [Pi.add_apply, NNReal.coe_add, a, b, coe_hom_of_nonneg hμ.le, coe_base_coefficient, hc]
    change μ * ((3 * (O μ : ℝ) - uniformLimitScore N (O μ)) / 2) +
      μ * (scaledMidpointDistance N s u (O μ) : ℝ) = _
    unfold scaledMidpointDistance
    split_ifs <;> simp only [NNReal.coe_zero, mul_zero, add_zero, E] <;> nlinarith [hmul μ hμ]
  have hE0 μ (hμ : 0 < μ) : 0 ≤ E μ := by dsimp [E]; positivity
  have hbound u μ : ((a + b u) μ : ℝ) ≤ 3 * l := by
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [a, b, hom, Real.toNNReal_of_nonpos hμ, hl.le]
    have he : E μ ≤ 3 * γ μ := by
      have hR := residual_le_card_mul_weight N (O μ)
      rw [hc] at hR
      have hr : (uniformLimitScore N (O μ) : ℝ) ≤ 3 * O μ := by exact_mod_cast hR
      dsimp [E]
      nlinarith [mul_le_mul_of_nonneg_left hr hμ.le, hmul μ hμ]
    have := hE0 μ hμ
    rw [hab μ hμ u]
    split_ifs <;> linarith [hγ μ]
  refine ⟨a + b s, a + b t, (hW s).1, (hW t).1, hbound s, hbound t, ?_, ?_⟩
  · rintro μ ⟨hμ1, hμp⟩
    have hμ := zero_lt_one.trans_le hμ1
    have hθ : (thetaSeries η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ truncateAtLevel η l
    · have hγl : (γ μ : ℝ) = l := by simp [γ, hLimitTruncationCompatibility μ hw, Real.coe_toNNReal _ hl.le]
      have hEq := (hmul μ hμ).trans hγl
      obtain ⟨h1, h2⟩ : l * (1 - η / 4) < μ ∧ μ < l * (1 + η / 2) := hw
      have hm := mul_le_mul_of_nonneg_left het hl.le
      have h3 : 2 < 3 * (O μ : ℝ) := by nlinarith
      have h4 : 3 * (O μ : ℝ) < 4 := by nlinarith
      have hr := middle_regime_residual hp h3 h4 s
      have hval : ((a + b s) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [hab μ hμ, ite_eq_left hr.2, hγl,
          show (3 * l - E μ) / 2 + E μ = (3 * l + E μ) / 2 by ring]
        dsimp only [E]
        rw [hr.1, mul_min_of_nonneg _ _ hμ.le, ← min_add_add_left,
          ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1 <;> nlinarith
      have hle : thetaSeries η l ≤ (a + b s) μ := by
        rw [← NNReal.coe_le_coe, hθ, hval]
        apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub hle, hθ, hval, windowBump, lo, windowUpperEndpoint,
        Real.coe_toNNReal _ (le_min (by nlinarith) (by nlinarith)), ← min_sub_sub_right]
      congr 1 <;> ring
    · have he := window_score_le_off_truncation hp hEtaPos het hl (by nlinarith) (by nlinarith) hμ1 hμp hw
        (ω := O μ) ((hmul μ hμ).trans_le (hγ μ))
      have he0 := hE0 μ hμ
      rw [window_bump_eq_zero_of_notMem hw, tsub_eq_zero_iff_le, ← NNReal.coe_le_coe, hθ, hab μ hμ]
      dsimp [E] at he0 ⊢
      split_ifs <;> nlinarith [hmul μ hμ]
  · intro e₁ e₂ he
    obtain ⟨B, -, hF⟩ := DigitWeightTrim.exists_digit_model_for_pair D he
    have hz u (hu : u ≠ s) (hv : u ≠ t) : ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro μ _
      change μ.toNNReal * scaledMidpointDistance N s u (O μ) = 0
      rw [(three_point_split_directions hp (O μ)).2 u hu hv, mul_zero]
    calc _ = realPlaceFourierKernel p
            (InvariantSplitWitness.standardTriple p fun i => ((standardTripleLabels i : ℕ) : ℤ))
            (windowLogLinearForm B γ) (InvariantSplitWitness.chartTransformedFamily p 6) :=
          InvariantSplitWitness.node_conv_eq_fourier_kernel (fun i => by
            simpa only [InvariantSplitWitness.chartTransformedFamily, Int.cast_natCast] using
              (hF γ hg).1 ((standardTripleLabels i : ℕ) : ZMod p)) 6
      _ = realPlaceFourierKernel p N (windowLogLinearForm B γ) s := by
          rw [InvariantSplitWitness.standard_triple_eq_test_nodes]
          simp only [InvariantSplitWitness.chartTransformedFamily, Int.cast_ofNat]
          rfl
      _ = field B a b := fiber_projective_lines_eq_field _ N s hg
      _ = _ := (hA.field_eq_two_lines_of_support _ (six_ne_two_projective hp) hz).trans
          (congrArg₂ (· ⊞₂ ·) ((hF _ (hW s)).1 6) ((hF _ (hW t)).1 2))


/-- Defines the normalized asymmetric tent function supported on [1 - eta/4, 1 + eta/2]. -/
def normalizedWindowTent (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem normalized_window_tent_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ normalizedWindowTent η x :=
  div_nonneg (le_max_right _ _) hη.le

theorem normalized_window_tent_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : normalizedWindowTent η x ≤ 1 / 2 := by
  rw [normalizedWindowTent, div_le_iff₀ hη]
  refine max_le ?_ (by positivity)
  by_cases h : x ≤ 1
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

open DigitFiltrations in
theorem window_bump_eq_scaled_tent {η l : ℝ} (het : 0 < η) (hl : 0 < l) (μ : ℝ) :
    (windowBump η l μ : ℝ) = η * l * normalizedWindowTent η (μ / l) := by
  unfold windowBump normalizedWindowTent windowUpperEndpoint lo
  rw [Real.coe_toNNReal']
  have e1 : l * (1 + η / 2) - μ = l * (1 + η / 2 - μ / l) := by field_simp
  have e2 : 2 * μ - 2 * (l * (1 - η / 4)) = l * (2 * (μ / l) - 2 + η / 2) := by field_simp; ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ hl.le]
  conv_lhs => rw [← mul_zero l, ← mul_max_of_nonneg _ _ hl.le]
  field_simp

open Set in
theorem restricted_div_sub_threshold_eq {p : ℕ} (hDigitIntervalMeasurable : DigitFiltrationSynthesis.openDigitInterval p = Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (hEtaLeFifth : η ≤ 1 / 5) (hl : 2 ≤ l) (hBarycenterTranslationEq : 2 * l ≤ p) {gammaMain : ℝ → ℝ≥0}
    (hTerminalRelation : ∀ μ ∈ Ico 1 (p : ℝ), gammaMain μ - DigitFiltrations.thetaSeries η l = DigitFiltrations.windowBump η l μ) (μ : ℝ) :
    restrictToDigitInterval p gammaMain μ / l.toNNReal - (2 - η / 2).toNNReal = (η * normalizedWindowTent η (μ / l)).toNNReal := by
  have hl0 : 0 < l := by linarith
  have ht : DigitFiltrations.thetaSeries η l / l.toNNReal = (2 - η / 2).toNNReal := by
    rw [DigitFiltrations.thetaSeries, Real.toNNReal_mul hl0.le, mul_div_cancel_left₀ _ (Real.toNNReal_pos.2 hl0).ne']
  have hw : DigitFiltrations.windowBump η l μ / l.toNNReal = (η * normalizedWindowTent η (μ / l)).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_div, window_bump_eq_scaled_tent hη hl0, Real.coe_toNNReal _ hl0.le,
      Real.coe_toNNReal _ (mul_nonneg hη.le (normalized_window_tent_nonneg hη _))]
    field_simp
  rw [restrictToDigitInterval, hDigitIntervalMeasurable, ← hw]
  by_cases hmu : μ ∈ Ioo 1 (p : ℝ)
  · rw [indicator_of_mem hmu, ← ht, ← tsub_div, hTerminalRelation μ ⟨hmu.1.le, hmu.2⟩]
  rw [indicator_of_notMem hmu, zero_div, zero_tsub]
  have hz : DigitFiltrations.windowBump η l μ = 0 := window_bump_eq_zero_of_notMem (by
    rintro ⟨h1, h2⟩
    exact hmu ⟨by dsimp [lo] at h1; nlinarith, by dsimp [windowUpperEndpoint] at h2; nlinarith⟩)
  simp [hz]

open Set in
/-- Produces the window-bump and residual weights realizing the three-node convolution at a prime fiber. -/
theorem ShuktaAnalyticData.exists_analytic_window_bump_split (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hDigitIntervalMeasurable : DigitFiltrationSynthesis.openDigitInterval (P : ℕ) = Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (hEtaPos : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (hPrimeLowerByL : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (hMeasurableCells : Measurable U) (hSecondDigitUniform : ∀ μ, U μ ≤ 1)
    (hLimitTruncationCompatibility : ∀ μ ∈ Icc (l / 2) (2 * l), U μ = 1) :
    ∃ gammaMain γ₂ : ℝ → ℝ≥0, Measurable gammaMain ∧ Measurable γ₂ ∧ (∀ μ, (gammaMain μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Ico 1 ((P : ℕ) : ℝ), gammaMain μ - DigitFiltrations.thetaSeries η l = DigitFiltrations.windowBump η l μ) ∧
      ∀ e₁ e₂ : DigitSampleSpace → ZMod (P : ℕ), IsLocallyUniform (commonRefinement e₁ e₂) →
        integerNodeProjectiveConv (P : ℕ) (fun i ↦ ((standardTripleLabels i : ℕ) : ℤ))
                 (fun v ↦ l.toNNReal • w.specialFiberSingleDigitFiltration P U fun ω ↦ e₁ ω + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.singleDigitFiberSlice P gammaMain (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂ w.singleDigitFiberSlice P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set U' : ℝ → ℝ≥0 := restrictToDigitInterval (P : ℕ) U with hU'
  have hRestrictedULeOne : ∀ μ, U' μ ≤ 1 := fun μ ↦ indicator_apply_le' (fun _ ↦ hSecondDigitUniform μ) fun _ ↦ zero_le_one
  have hRestrictedUWeight : IsDigitWeight (P : ℕ) U' :=
    isDigitWeight_of_measurable_le (measurable_piecewise_fst_threshold hDigitIntervalMeasurable hMeasurableCells) hRestrictedULeOne
  have hRestrictedUEqOne : ∀ μ ∈ DigitFiltrations.truncateAtLevel η l, U' μ = 1 := fun μ hmu => by
    obtain ⟨h1, h2⟩ : l * (1 - η / 4) < μ ∧ μ < l * (1 + η / 2) := hmu
    rw [hU', restrictToDigitInterval, hDigitIntervalMeasurable, indicator_of_mem (show μ ∈ Ioo 1 ((P : ℕ) : ℝ) from ⟨by nlinarith, by nlinarith⟩)]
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

open Set in
theorem ShuktaAnalyticData.smul_special_fiber_div_eq_scaled (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hDigitIntervalMeasurable : DigitFiltrationSynthesis.openDigitInterval (P : ℕ) = Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : IsDigitWeight (P : ℕ) γ) (hSecondSubtractedDigitWeights : IsDigitWeight (P : ℕ) (restrictToDigitInterval (P : ℕ) γ)) {e : DigitSampleSpace → ZMod (P : ℕ)} (he : IsLocallyUniform e) :
    l.toNNReal • w.specialFiberSingleDigitFiltration P (fun μ ↦ restrictToDigitInterval (P : ℕ) γ μ / l.toNNReal) e = w.singleDigitFiberSlice P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcc : restrictToDigitInterval (P : ℕ) (fun μ ↦ restrictToDigitInterval (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • restrictToDigitInterval (P : ℕ) γ := by
    rw [restrict_digit_interval_div_eq_smul]
    simp [restrictToDigitInterval, indicator_indicator]
  unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration ShuktaAnalyticData.singleDigitFiberSlice
  rw [hcc, (w.digits P).smul hSecondSubtractedDigitWeights he, (w.core P).core_map_smul, smul_smul, mul_inv_cancel₀ (by simpa using hl), one_smul]
  refine congrArg _ ((w.digits P).congr hSecondSubtractedDigitWeights hγ he ?_)
  haveI : NullSingletonClass (w.digits P).m := by
    rw [(w.digits P).digit_measure_eq_logDigitMeasure (by omega), logDigitMeasure]
    infer_instance
  filter_upwards [ProjectiveDigit.ae_mem_fundamental_interval (w.digits P).digit_measure_finite_support_mass.2.1,
    Ioo_ae_eq_Ico (μ := (w.digits P).m) (a := 1) (b := (P : ℕ))] with μ hμ hI
  simp [restrictToDigitInterval, hDigitIntervalMeasurable, hI.mpr hμ]

def binomialLayer (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem min_dyadic_slice_double_eq_even (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (binomialLayer (2 * θ) j x) θ = binomialLayer θ (2 * j) x := by
  simp only [binomialLayer, min_right_comm (2 * θ), min_eq_right (show θ ≤ 2 * θ by linarith), Nat.cast_mul]
  congr 2
  push_cast
  ring

theorem sub_dyadic_slice_double_eq_odd (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : binomialLayer (2 * θ) j x - θ = binomialLayer θ (2 * j + 1) x := by
  apply NNReal.eq
  push_cast [binomialLayer, NNReal.coe_sub_def]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith [θ.2]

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

theorem IsBoundedDecreasingDigitProfile.min_threshold {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun m μ ↦ min (a m μ) θ := bounded_decreasing_profile_min_const ha θ

theorem IsBoundedDecreasingDigitProfile.sub_threshold {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun m μ ↦ a m μ - θ := bounded_decreasing_profile_tsub ha θ

theorem IsBoundedDecreasingDigitProfile.binomialLayer {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (j : ℕ) :
    IsBoundedDecreasingDigitProfile n fun m μ ↦ binomialLayer t j (a m μ) := by simpa [ShuktaAnalysis.binomialLayer, min_comm] using (ha.sub_threshold (j * t)).min_threshold t

theorem IsBoundedDecreasingDigitProfile.const_mul_of_profile_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (c : ℝ≥0) :
    IsBoundedDecreasingDigitProfile n fun m μ ↦ c * a m μ := Cone.bounded_decreasing_profile_smul ha c

namespace SmoothedDigitProfiles
theorem log_digit_measure_Icc_le (p : ℕ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    logDigitMeasure p (Set.Icc A B) ≤ ENNReal.ofReal (Real.log (B / A)) := by
  rw [logDigitMeasure, withDensity_apply _ measurableSet_Icc]
  calc _ ≤ ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ := lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
    _ = ENNReal.ofReal (∫ x in Set.Icc A B, x⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le hA hx.1).ne').integrableOn_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact inv_nonneg.mpr (hA.le.trans hx.1)
    _ = ENNReal.ofReal (Real.log (B / A)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB,
          integral_inv_of_pos hA (hA.trans_le hAB)]

open Set in
theorem digit_error_le_log_integral {p : ℕ} [Fact p.Prime] {f g : ℝ → ℝ≥0} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hfg : ∀ μ, |(f μ : ℝ) - g μ| ≤ δ) (hsupp : ∀ μ, f μ ≠ g μ → μ ∈ Icc A B) :
    DigitFiltrationSynthesis.digitWeightDistSq p (restrictToDigitInterval p f) (restrictToDigitInterval p g) ≤ δ ^ 2 * Real.log (B / A) := by
  unfold DigitFiltrationSynthesis.digitWeightDistSq
  have hPointwiseRewrite : ∀ μ, (((restrictToDigitInterval p f μ : ℝ≥0) : ℝ) - (restrictToDigitInterval p g μ : ℝ≥0)) ^ 2 ≤
      (Icc A B).indicator (fun _ ↦ δ ^ 2) μ := by
    intro μ
    have h0 : 0 ≤ (Icc A B).indicator (fun _ ↦ δ ^ 2) μ := indicator_nonneg (fun _ _ ↦ sq_nonneg δ) μ
    unfold restrictToDigitInterval
    by_cases hI : μ ∈ DigitFiltrationSynthesis.openDigitInterval p
    · simp only [indicator_of_mem hI]
      by_cases hfg' : f μ = g μ
      · simpa [hfg'] using h0
      · rw [indicator_of_mem (hsupp μ hfg'), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg μ) 2
    · simpa [hI] using h0
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) ((integrable_indicator_iff measurableSet_Icc).2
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

open Real in
/-- Identifies the zero-level step profile on an index range with the indicator of the corresponding exponential interval. -/
theorem step_profile_zero_eq_indicator_Ioc (g : IsScaledIntegral) {i₀ i₁ : ℕ} :
    g.intervalBlockDigitProfile i₀ i₁ 0 =
      (Set.Ioc (g.β * exp (i₀ * g.η)) (g.β * exp (i₁ * g.η))).indicator 1 := by
  funext μ
  let x (i : ℕ) := g.β * exp (i * g.η)
  have hm : Monotone x := fun i j hij ↦ by
    have := g.base_scale_pos
    have := g.log_step_pos
    dsimp [x]
    gcongr
  have hs i : g.encodedInput i = Set.Ioc (x i) (x (Order.succ i)) := by
    simp [x, IsScaledIntegral.encodedInput, Nat.succ_eq_add_one]
  simp only [IsScaledIntegral.intervalBlockDigitProfile, ite_true, hs]
  rw [← Finset.indicator_biUnion_apply _ _ (fun _ _ _ _ h ↦ hm.pairwise_disjoint_on_Ioc_succ h)]
  change (⋃ i ∈ (↑(Finset.Ico i₀ i₁) : Set ℕ), Set.Ioc (x i) (x (Order.succ i))).indicator 1 μ = _
  rw [Finset.coe_Ico, hm.biUnion_Ico_Ioc_map_succ]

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

open Real in
theorem le_floor_log_div_iff {betaP h μ : ℝ} (hbe : 0 < betaP) (hh : 0 < h) (hmuxx : 0 < μ) (s : ℤ) :
    s ≤ ⌊log (μ / betaP) / h⌋ ↔ betaP * exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, le_log_iff_exp_le (div_pos hmuxx hbe), le_div_iff₀ hbe,
    mul_comm (exp _)]

open Real in
theorem exp_le_ten_ninths_of_le {x : ℝ} (hx : x ≤ 1 / 10) : exp x ≤ 10 / 9 := (exp_le_exp.2 hx).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).trans_eq (by norm_num))

variable {e : ℝ → ℝ} {stepH betaP : ℝ}

/-- Characterizes each split-level superlevel set of a tiled window as a half-open exponential interval with bounded integer endpoints. -/
theorem exists_level_endpoints_tiled_window (he : IsTiledWindowKernel kTW e) (hh : 0 < stepH) (hh' : stepH ≤ 1 / 40000) (hbe'x : 0 < betaP)
    {jA jB : ℤ} (profile_gap_bounds : jA + kernelSupportRadius kTW stepH < jB - kernelSupportRadius kTW stepH) {A α : ℕ}
    (halx : α < A) :
    ∃ p q : ℤ, jA - kernelSupportRadius kTW stepH ≤ p ∧ p ≤ jA + kernelSupportRadius kTW stepH ∧
      jB - kernelSupportRadius kTW stepH ≤ q ∧ q ≤ jB + kernelSupportRadius kTW stepH ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * tiledWindowProfile e kTW stepH betaP jA jB μ ↔
        betaP * Real.exp (p * stepH) ≤ μ ∧ μ < betaP * Real.exp (q * stepH)) := by
  have hA : (0 : ℝ) < A := Nat.cast_pos.2 (Nat.zero_lt_of_lt halx)
  let hz := @TiledWindowSupport.tiled_window_eq_zero_of_outside _ _ _ he (by norm_num) (by norm_num) hh
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := exists_level_set_interval_of_plateau (F := discreteTiledWindow e kTW stepH jA jB)
    (lo := jA - kernelSupportRadius kTW stepH) (hi := jB + kernelSupportRadius kTW stepH) profile_gap_bounds (by omega)
    (fun _ ht ↦ hz (.inl ht)) (fun _ ht ↦ hz (.inr ht))
    (fun t h h' ↦ discrete_window_eq_one_on_core he (by norm_num) (by norm_num) hh (by norm_num; linarith) ⟨h, h'⟩)
    (discrete_window_monotoneOn he (by norm_num) (by norm_num) hh jA jB)
    (discrete_window_antitoneOn he (by norm_num) (by norm_num) hh jA jB)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast halx)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hmux ↦ ?_⟩
  rw [tiledWindowProfile, if_pos hmux, ← le_floor_log_div_iff hbe'x hh hmux p, ← (lt_iff_lt_of_le_iff_le (le_floor_log_div_iff hbe'x hh hmux q)), ← h5,
    div_le_iff₀' hA]

open Real in
/-- Shows that strictly fractional values of a tiled window occur only inside its left or right transition band. -/
theorem mem_transition_bands_tiled_window (he : IsTiledWindowKernel kTW e) (hh : 0 < stepH) (hh' : stepH ≤ 1 / 40000) (hbe'x : 0 < betaP)
    (jA jB : ℤ) {μ : ℝ} (hmuxx : 0 < μ) (h0 : 0 < tiledWindowProfile e kTW stepH betaP jA jB μ)
    (h1 : tiledWindowProfile e kTW stepH betaP jA jB μ < 1) :
    (betaP * exp (((jA - kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH) ≤ μ ∧
        μ < betaP * exp (((jA + kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH)) ∨
      (betaP * exp (((jB - kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH) ≤ μ ∧
        μ < betaP * exp (((jB + kernelSupportRadius kTW stepH : ℤ) : ℝ) * stepH)) := by
  rw [tiledWindowProfile, if_pos hmuxx] at h0 h1
  simp only [← le_floor_log_div_iff hbe'x hh hmuxx, ← (lt_iff_lt_of_le_iff_le (le_floor_log_div_iff hbe'x hh hmuxx _))]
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
  rw [← (lt_iff_lt_of_le_iff_le (le_floor_log_div_iff hbe'x hh hmuxx _))] at hhi
  simp only [tiledWindowProfile, if_pos hmuxx]
  rw [eq_sub_iff_add_eq, discrete_window_add_adjacent hj2x hj23]
  exact discrete_window_eq_one_on_core he (by norm_num) (by norm_num) hh (by norm_num; linarith) ⟨by omega, by omega⟩


open Real in
theorem log_sub_le_log_of_le_mul {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y < x * exp η) :
    log y - log x ≤ η := by
  have := log_lt_log hy h
  rw [log_mul hx.ne' (exp_pos η).ne', log_exp] at this
  linarith


variable {A : ℕ} {φ : ℝ → ℝ} {pA qA pB qB : ℝ}

open Finset in
theorem sum_l2_band_le {S : Set ℝ} (hS : MeasurableSet S) (hS0 : ∀ μ ∈ S, 0 < μ) {F : ℕ → ℝ → ℝ}
    (hF : ∀ α, Measurable (F α)) (hF0 : ∀ α μ, 0 ≤ F α μ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (hc : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (pA ≤ μ ∧ μ ≤ qA) ∨ (pB ≤ μ ∧ μ ≤ qB))
    (hP1 : 0 < pA) (hP2 : 0 < pB) (h1xx : pA ≤ qA) (h2xx : pB ≤ qB) {u U v V : ℕ → ℝ} {θ : ℝ}
    (hu : ∀ α < A, 0 < u α ∧ u α ≤ U α) (hv : ∀ α < A, 0 < v α ∧ v α ≤ V α)
    (hthx : ∀ α < A, Real.log (U α) - Real.log (u α) + (Real.log (V α) - Real.log (v α)) ≤ θ)
    (hpt : ∀ α < A, ∀ μ ∈ S, F α μ ≤ (basePoint A α (φ μ) - if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) +
      ((if u α ≤ μ ∧ μ ≤ U α then 1 else 0) + if v α ≤ μ ∧ μ ≤ V α then 1 else 0)) :
    ∑ α ∈ range A, ∫ μ in S, F α μ / μ ≤
      (Real.log qA - Real.log pA) + (Real.log qB - Real.log pB) + A * θ := by
  let I P Q := (Set.Icc P Q).indicator (fun μ : ℝ ↦ 1 / μ)
  have hI {P Q : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) :
      0 ≤ I P Q ∧ Integrable (I P Q) ∧ ∫ μ, I P Q μ = Real.log Q - Real.log P :=
    ⟨Set.indicator_nonneg fun _ hx ↦ one_div_nonneg.2 (hP.le.trans hx.1),
      (continuousOn_const.div continuousOn_id fun _ hx ↦ (hP.trans_le hx.1).ne').integrableOn_Icc.integrable_indicator
        measurableSet_Icc, by
      simp only [I, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hPQ, integral_one_div_of_pos hP (hP.trans_le hPQ),
        Real.log_div (hP.trans_le hPQ).ne' hP.ne']⟩
  obtain ⟨a0, a1, a2⟩ := hI hP1 h1xx
  obtain ⟨b0, b1, b2⟩ := hI hP2 h2xx
  have hJ := fun α (hal : α ∈ range A) ↦ And.intro ((hu α (mem_range.1 hal)).elim hI)
    ((hv α (mem_range.1 hal)).elim hI)
  have hK := fun α (hal : α ∈ range A) ↦ (hJ α hal).1.2.1.add (hJ α hal).2.2.1
  have hG := (a1.add b1).add (integrable_finset_sum _ hK)
  have h2 μ (hmux : μ ∈ S) : ∑ α ∈ range A, F α μ / μ ≤
      I pA qA μ + I pB qB μ + ∑ α ∈ range A, (I (u α) (U α) μ + I (v α) (V α) μ) := by
    simp only [I, single_digit_eq_moved_base_F, ← add_div, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ (hS0 μ hmux).le
    have := sum_le_sum fun α hal ↦ hpt α (mem_range.1 hal) μ hmux
    rw [sum_add_distrib] at this
    linarith [(sum_ramp_slice_sub_step_le_interior A (hx μ)).trans (show _ ≤ (if pA ≤ μ ∧ μ ≤ qA then (1 : ℝ) else 0) +
      if pB ≤ μ ∧ μ ≤ qB then 1 else 0 by have := hc μ (hS0 μ hmux); split_ifs <;> grind)]
  have hq := fun α μ hmux ↦ div_nonneg (hF0 α μ) (hS0 μ hmux).le
  have hfi : ∀ α ∈ range A, IntegrableOn (fun μ ↦ F α μ / μ) S := fun α hal ↦
    hG.integrableOn.mono' ((hF α).div measurable_id).aestronglyMeasurable ((ae_restrict_iff' hS).2 (.of_forall fun μ hmux ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq α μ hmux)]
      exact (single_le_sum (fun β _ ↦ hq β μ hmux) hal).trans (h2 μ hmux)))
  rw [← integral_finset_sum _ hfi]
  refine (setIntegral_mono_on (integrable_finset_sum _ hfi) hG.integrableOn hS h2).trans ((setIntegral_le_integral hG
    (.of_forall fun μ ↦ add_nonneg (add_nonneg (a0 μ) (b0 μ))
      (sum_nonneg fun α hal ↦ add_nonneg ((hJ α hal).1.1 μ) ((hJ α hal).2.1 μ)))).trans ?_)
  rw [integral_add' (a1.add b1) (integrable_finset_sum _ hK), integral_add' a1 b1, integral_finset_sum _ hK, a2, b2]
  gcongr
  refine (sum_le_card_nsmul _ _ θ fun α hal ↦ ?_).trans_eq (by simp)
  rw [integral_add' (hJ α hal).1.2.1 (hJ α hal).2.2.1, (hJ α hal).1.2.2, (hJ α hal).2.2.2]
  exact hthx α (mem_range.1 hal)

open Finset in
/-- Bounds A times the integral of a bounded function by the sum of its snapped grid upper endpoints plus support width. -/
theorem mul_integral_le_sum_grid_upper (g : IsScaledIntegral) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1) (h0 : ∀ μ, μ ≤ 0 → φ μ = 0)
    {W : ℝ} (hPowLeAvailableWidth : 0 ≤ W) (hW : ∀ μ, 0 < μ → 0 < φ μ → μ ≤ W) (u v : ℕ → ℝ) (tileEnd : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (tileEnd α * g.η)) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ range A, g.β * Real.exp (tileEnd α * g.η) + W := by
  have hb := g.base_scale_pos
  let I V := (Set.Icc 0 V).indicator (fun _ : ℝ ↦ (1 : ℝ))
  have hD V (hV : 0 ≤ V) : Integrable (I V) ∧ ∫ μ, I V μ = V :=
    ⟨continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc, by
      simp [I, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hV]⟩
  have hi := fun α (_ : α ∈ range A) ↦ (hD (g.β * Real.exp (tileEnd α * g.η)) (by positivity)).1
  have hG := (integrable_finset_sum _ hi).add (hD W hPowLeAvailableWidth).1
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun μ ↦ mul_nonneg A.cast_nonneg (hx μ).1) hG.integrableOn
    (.of_forall fun μ ↦ ?_)).trans ((setIntegral_le_integral hG (.of_forall fun μ ↦ ?_)).trans_eq ?_)
  · simp only [I, Pi.add_apply, Set.indicator_apply, Set.mem_Icc]
    by_cases hmux : 0 < μ
    · have hs := sum_ramp_slice_sub_step_le_interior A (hx μ)
      rw [sum_sub_distrib, sum_ramp_slice_eq_mul A (hx μ)] at hs
      have := sum_le_sum fun α (hal : α ∈ range A) ↦
        show (if (α : ℝ) + 1 ≤ A * φ μ then (1 : ℝ) else 0) ≤
          if 0 ≤ μ ∧ μ ≤ g.β * Real.exp (tileEnd α * g.η) then 1 else 0 by
        have := hV α (mem_range.1 hal)
        have := hI α (mem_range.1 hal) μ hmux
        grind
      have : (if 0 < φ μ ∧ φ μ < 1 then (1 : ℝ) else 0) ≤ if 0 ≤ μ ∧ μ ≤ W then 1 else 0 := by
        have := hW μ hmux
        grind
      linarith
    · rw [h0 μ (not_lt.1 hmux), mul_zero]
      positivity
  · simp only [I, Pi.zero_apply, Pi.add_apply, Set.indicator_apply]
    positivity
  · rw [integral_add' (integrable_finset_sum _ hi) (hD W hPowLeAvailableWidth).1, integral_finset_sum _ hi,
      (hD W hPowLeAvailableWidth).2]
    exact congrArg (· + W) (sum_congr rfl fun α _ ↦ (hD _ (by positivity)).2)



end TiledWindowApprox

open TiledWindowApprox Real in
/-- Constructs complementary tiled window profiles and snapped exponential grid endpoints with controlled logarithmic L2 approximation errors. -/
theorem exists_snapped_tiled_window_approx {e : ℝ → ℝ} (he : IsTiledWindowKernel (1 / 20) e) (g : IsScaledIntegral) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (hBeyondThreshold : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let be' : ℝ := j₀ / 2
    let j2x : ℤ := ⌊log (M / be') / h₀⌋
    let j3x : ℤ := ⌊log (a / be') / h₀⌋
    let prefixWindow : ℝ → ℝ := tiledWindowProfile e (1 / 20) h₀ be' 0 j2x
    let mainWindow : ℝ → ℝ := tiledWindowProfile e (1 / 20) h₀ be' j2x j3x
    ∃ (iA tileEnd : ℕ → ℕ),
      (∀ α < A, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K ∧
        0.8 * M ≤ g.β * exp (iA α * g.η) ∧ g.β * exp (iA α * g.η) ≤ 1.3 * M * exp g.η ∧
        0.8 * a ≤ g.β * exp (tileEnd α * g.η) ∧ g.β * exp (tileEnd α * g.η) ≤ 1.3 * a * exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (basePoint A α (mainWindow μ) - g.intervalBlockDigitProfile (iA α) (tileEnd α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), mainWindow μ ≤ ∑ α ∈ Finset.range A, g.β * exp (tileEnd α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (basePoint A (A - 1 - α) (prefixWindow μ) - if μ ≤ g.β * exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → prefixWindow μ = 0 := by
  intro step be' j2x j3x prefixWindow mainWindow
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < step := inv_pos.2 (by positivity)
  have hh' : step ≤ 1 / 40000 := (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hm' 40)).trans (by norm_num)
  have hbe' : 0 < be' := half_pos hBeyondThreshold
  have hJ : j₀ = 2 * be' := by dsimp [be']; ring
  have hM0 : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have hb := g.base_scale_pos
  have het0 := g.log_step_pos
  have hrh := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (by norm_num : 0 ≤ kTW) hh.le)) hh).le
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hrh
  change (kernelSupportRadius kTW step : ℝ) * step ≤ _ at hrh
  let J (x : ℝ) : ℤ := ⌊log (x / be') / step⌋
  have hfloor x : (J x : ℝ) * step ≤ log (x / be') ∧ log (x / be') < (J x + 1 : ℝ) * step :=
    ⟨(le_div_iff₀ hh).1 (Int.floor_le _), (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)⟩
  have hj2 : (j2x : ℝ) * step ≤ _ := (hfloor M).1
  have hj3' : _ < (j3x + 1 : ℝ) * step := (hfloor a).2
  have profile_gap_bounds : j2x + (kernelSupportRadius kTW step : ℤ) < j3x - kernelSupportRadius kTW step := by
    have := one_sub_inv_le_log_of_pos (div_pos ha0 hM0)
    have : (a / M)⁻¹ ≤ 1 / 8 := by rw [inv_div, div_le_iff₀ ha0]; linarith
    rw [show a / be' = a / M * (M / be') by field_simp, log_mul (by positivity) (by positivity)] at hj3'
    by_contra! hc
    have := mul_le_mul_of_nonneg_right ((Int.cast_le (R := ℝ)).2 hc) hh.le
    push_cast at this
    linarith
  have hB X (hX : 0 < X) (s : ℤ) (h3 : J X - kernelSupportRadius kTW step ≤ s)
      (h4 : s ≤ J X + kernelSupportRadius kTW step) :
      9 / 10 * X ≤ be' * exp (s * step) ∧ be' * exp (s * step) ≤ 10 / 9 * X := by
    obtain ⟨h1, h2⟩ := hfloor X
    have := mul_le_mul_of_nonneg_right (show (J X : ℝ) - kernelSupportRadius kTW step ≤ s by exact_mod_cast h3) hh.le
    have := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ J X + kernelSupportRadius kTW step by exact_mod_cast h4) hh.le
    let d := (s : ℝ) * step - log (X / be')
    have hd₁ : -(1 / 10) ≤ d := by dsimp [d]; linarith
    have hd₂ : d ≤ 1 / 10 := by dsimp [d]; linarith
    rw [show (s : ℝ) * step = log (X / be') + d by dsimp [d]; ring, exp_add, ← mul_assoc, exp_log (div_pos hX hbe')]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hbe'.ne']
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (show 9 / 10 ≤ exp d by linarith [add_one_le_exp d]) hX.le],
      by linarith [mul_le_mul_of_nonneg_left (exp_le_ten_ninths_of_le hd₂) hX.le]⟩
  have hmono : Monotone fun s : ℤ ↦ be' * exp (s * step) := by
    intro s t hst
    dsimp only
    gcongr
  choose! p q hpq using fun α (hal : α < A) => exists_level_endpoints_tiled_window he hh hh' hbe' profile_gap_bounds hal
  have hu := fun α (hal : α < A) => hB M hM0 _ (hpq α hal).1 (hpq α hal).2.1
  have hv := fun α (hal : α < A) => hB a ha0 _ (hpq α hal).2.2.1 (hpq α hal).2.2.2.1
  have hU := fun α (hal : α < A) => exp_ceil_log_grid_bounds hb (le_trans (by linarith) (hu α hal).1) het0
  have hV := fun α (hal : α < A) => exp_ceil_log_grid_bounds hb (le_trans (by linarith) (hv α hal).1) het0
  have hE := fun α (hal : α < A) => ceil_log_div_mono hb (lt_of_lt_of_le (by linarith) (hu α hal).1)
    ((hu α hal).2.trans (le_trans (by linarith) (hv α hal).1)) het0
  have hI α (hal : α < A) := (hpq α hal).2.2.2.2
  have hUL α (hal : α < A) := And.intro (mul_pos hbe' (exp_pos (p α * step))) (hU α hal).1
  have hUlog α (hal : α < A) := log_sub_le_log_of_le_mul (hUL α hal).1 (by positivity) (hU α hal).2
  let hzero := @TiledWindowSupport.tiled_window_eq_zero_of_outside _ _ _ he (by norm_num) (by norm_num) hh
  have hx : ∀ μ, tiledWindowProfile e kTW step be' j2x j3x μ ∈ Set.Icc 0 1 := fun μ => by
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
      linarith [mul_le_mul_of_nonneg_right h2 (exp_pos g.η).le, mul_le_mul_of_nonneg_right h4 (exp_pos g.η).le,
        mul_pos hM0 (exp_pos g.η), mul_pos ha0 (exp_pos g.η)]
  · refine (sum_l2_band_le measurableSet_Ioi (fun μ h => h) (fun α => (((continuous_ramp_slice A α).measurable.comp
      (measurable_tiled_window _ _ _ _ _ _)).sub (by
        exact (show Measurable (g.intervalBlockDigitProfile _ _ 0) from by
          rw [step_profile_zero_eq_indicator_Ioc]
          exact measurable_one.indicator measurableSet_Ioc).coe_nnreal_real)).pow_const 2) (fun α μ => sq_nonneg _)
      hx hF (by positivity) (by positivity) (hmono (by omega)) (hmono (by omega))
      hUL (fun α hal => ⟨by linarith [(hv α hal).1], (hV α hal).1⟩) (θ := 2 * g.η)
      (fun α hal => by linarith [hUlog α hal,
        log_sub_le_log_of_le_mul (by linarith [(hv α hal).1]) (by positivity) (hV α hal).2]) fun α hal μ hmux => ?_).trans ?_
    · simp only [Pi.sub_apply, Function.comp_apply, step_profile_zero_eq_indicator_Ioc, Set.indicator_apply,
        Set.mem_Ioc, apply_ite NNReal.toReal, Pi.one_apply, NNReal.coe_one, NNReal.coe_zero]
      refine (sq_sub_le_sub_add_abs_sub (ramp_slice_le_one A α _) ?_ ?_ (step_indicator_le_ramp_slice A α _)).trans ?_
      · split_ifs <;> simp
      · split_ifs <;> simp
      linarith [abs_sub_interval_indicator_le (hU α hal).1 (hV α hal).1 (hI α hal μ hmux)]
    simp only [log_mul hbe'.ne' (exp_pos _).ne', log_exp]
    push_cast
    linarith
  · exact mul_integral_le_sum_grid_upper g hx (fun μ hmux => if_neg (not_lt.2 hmux)) (by linarith)
      (fun μ hmux h0 => not_lt.1 fun hc => h0.ne' <| (if_pos hmux).trans <| hzero <| .inr <| (le_floor_log_div_iff hbe' hh hmux _).2 <| by
          linarith [(hB a ha0 _ (by omega) le_rfl).2]) _ _ _ hI fun α hal => (hV α hal).1
  · refine (sum_l2_band_le measurableSet_Ioi (fun μ h => hBeyondThreshold.trans h) (fun α => (((continuous_ramp_slice A (A - 1 - α)).measurable.comp
      (measurable_tiled_window _ _ _ _ _ _)).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2)
      (fun α μ => sq_nonneg _) hx hF (by positivity) (by positivity) (hmono (by omega)) (hmono (by omega))
      hUL (fun _ _ => ⟨one_pos, le_rfl⟩) (θ := g.η)
      (fun α hal => by simpa using hUlog α hal)
      fun α hal μ (hmux : j₀ < μ) => ?_).trans ?_
    · have hmu0x : 0 < μ := hBeyondThreshold.trans hmux
      have h5 := hI α hal μ hmu0x
      have h6 := step_indicator_le_ramp_slice A α (tiledWindowProfile e kTW step be' j2x j3x μ)
      have h7 := mul_le_of_le_one_left (h6.trans' (by positivity))
        (ramp_slice_le_one A α (tiledWindowProfile e kTW step be' j2x j3x μ))
      simp only [Pi.sub_apply, Function.comp_apply]
      by_cases hR : μ < 9 / 10 * a
      · rw [tiled_window_zero_eq_one_sub he hh hh' hbe' (jA := j2x) (jB := j3x) (Int.floor_nonneg.2 (div_nonneg (log_nonneg
          ((one_le_div hbe').2 (by linarith))) hh.le)) (by omega) hmu0x
          ((mul_le_mul_of_nonneg_left (exp_le_ten_ninths_of_le (by push_cast; linarith)) hbe'.le).trans (by linarith))
          (by linarith [(hB a ha0 _ le_rfl (by omega)).1]), eq_sub_of_add_eq' (ramp_slice_add_complement hal _)]
        simp only [h5, hR.trans_le (hv α hal).1, and_true] at h6 ⊢
        split_ifs at h6 ⊢ <;> first | linarith [(hU α hal).1] | tauto
      · have := (hU α hal).2.trans_le (show _ ≤ μ by linarith [mul_le_mul (hu α hal).2 (exp_le_ten_ninths_of_le (x := g.η)
          (by linarith [g.log_step_le_one_fiftieth])) (exp_pos _).le (by linarith)])
        rw [show tiledWindowProfile e kTW step be' 0 j2x μ = 0 from (if_pos hmu0x).trans <|
          hzero <| .inr <|
          (le_floor_log_div_iff hbe' hh hmu0x _).2 <| by linarith [(hB M hM0 _ (by omega) le_rfl).2],
          ramp_slice_zero, if_neg (not_le.2 this), sub_zero, sq, zero_mul]
        split_ifs at h6 ⊢ <;> linarith
    · simp only [log_mul hbe'.ne' (exp_pos _).ne', log_exp]
      push_cast
      linarith
  · by_cases h : 0 < μ
    · have hL : 9 / 10 ≤ exp (-(kernelSupportRadius kTW step : ℝ) * step) := by
        linarith [add_one_le_exp (-(kernelSupportRadius kTW step : ℝ) * step)]
      refine (if_pos h).trans (hzero (.inl ((lt_iff_lt_of_le_iff_le (le_floor_log_div_iff hbe' hh h _)).2 ?_)))
      push_cast
      simp only [zero_sub]
      linarith [mul_le_mul_of_nonneg_left hL hbe'.le]
    · exact if_neg h

end ShuktaAnalysis

end
end
end
end
