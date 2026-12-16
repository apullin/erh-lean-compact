module

public import Shukta.DigitFiltration.Fourier.PairedComparison
public import ERH.Amplification.Theta.ProfileInterlacing
public import ERH.Amplification.Theta.QuadraticContraction
public import ERH.Amplification.Windows.InterpolationScales
public import ERH.PrimeEstimate.QuarticSmoothing
public import ERH.PrimeEstimate.StepBoxEntropy
public import ERH.PrimeEstimate.TiledWindowSums

/-! Uses a profile parallelogram identity to bound summed node pairings by scaled gap energy and comparison errors. -/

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
