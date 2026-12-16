module

public import DigitFiltration.Fourier.PairedComparison
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import DigitFiltration.Profiles.LogarithmicPairings
public import PrimeEstimate.QuarticSmoothing
public import DigitFiltration.Assembly.TruncationAndStability

/-! Identifies the restriction of a node box with error-adjusted midpoint assemblies and combines the support and square-root error terms. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

private theorem dist_box_left_le (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := dist_box_le_sum_dist x y x y'
  simpa using h

private theorem finite_node_box_eq_shear_assembly {n} a c firstDigitInput secondDigitInput (s : ZMod p) :
    projectiveDigitPair exteriorLabel n a c firstDigitInput secondDigitInput (s : OnePoint (ZMod p)) =
      assemblePrimePowerDigitFiltration exteriorLabel n a (fun o ↦ firstDigitInput o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c secondDigitInput := by
  simp only [Int.cast_natCast]
  rfl

private theorem finite_node_box_near_support {n : ℕ} {I₀} {firstDigitInput secondDigitInput} {stabilityMargin ϱ : ℝ}
    (hH : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hScaleProductGeOne : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (hSecondProfileLeRadius : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    IsDigitSupportApproximation I₀ stabilityMargin (projectiveDigitPair exteriorLabel n a c firstDigitInput secondDigitInput (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc hScaleProductGeOne hSecondProfileLeRadius ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [finite_node_box_eq_shear_assembly]
  exact h

open ShiftedProfileRecurrence in
private theorem midpoint_profiles_sub_const_eq {t lam e S : ℝ} {k i₀ n : ℕ} {om} (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (fun i μ ↦ upperInterlacedDigitProfile t lam e om n i μ - e.toNNReal) = upperEnvelopeDigitProfile t lam e om n ∧
      (fun i μ ↦ lowerInterlacedDigitProfile t lam e om n i μ - e.toNNReal) = lowerEnvelopeDigitProfile t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨-, -, hx1, hx2⟩ := shift_envelopes_bounded_decreasing h
  have he := Real.coe_toNNReal _ h.entropy_drop_pos.le
  refine ⟨funext fun i ↦ funext fun μ ↦ ?_, funext fun i ↦ funext fun μ ↦ ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := coe_shift_digit_profiles_eq_pointwise h hμ i
        obtain ⟨hMemLocalSubspaceImage, -, huX, -, -⟩ := hc hi
        have hpp := (interlaced_sub_error_eq_envelopes (pointwise_shift_conditions_of_profile h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, hMemLocalSubspaceImage, he, ← hpp]
        simp only [halfPlusError]
        congr 1
        ring
      · have h1 : upperInterlacedDigitProfile t lam e om n i μ = 0 := by simp [upperInterlacedDigitProfile, integerStep, hμ]
        have h2 : upperEnvelopeDigitProfile t lam e om n i μ = 0 := by simp [upperEnvelopeDigitProfile, integerStep, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := coe_shift_digit_profiles_eq_pointwise h hμ i
        obtain ⟨-, hLowerInterlacedEnvelopeEq, -, hProfileEvaluationRewrite, -⟩ := hc hi
        have hpp := (interlaced_sub_error_eq_envelopes (pointwise_shift_conditions_of_profile h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, hProfileEvaluationRewrite, hLowerInterlacedEnvelopeEq, he, ← hpp]
        simp only [halfPlusError]
        congr 1
        ring
      · have h1 : lowerInterlacedDigitProfile t lam e om n i μ = 0 := by simp [lowerInterlacedDigitProfile, integerStep, hμ]
        have h2 : lowerEnvelopeDigitProfile t lam e om n i μ = 0 := by simp [lowerEnvelopeDigitProfile, integerStep, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

/-- Restricting a node box to the error interval is equivalent to assembling both error-adjusted midpoint profiles. -/
private theorem restrict_node_box_eq_adjusted_profiles {t lam e S : ℝ} {k i₀ n : ℕ} {om} (h : HasShiftProfileConditions t lam e S k i₀ n om)
    {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) s :
    DigitFiltrations.restrictToDigitInterval W e.toNNReal (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput s) =
      projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput s := by
  obtain ⟨hu1, hu2, -, -⟩ := interlaced_digit_profiles_bounded h
  have hc := cut_rank_paired_splice_le exteriorLabel hu1 hu2 e.toNNReal (projective_pair_uniform_and_equivalent hDualEntire s).1
  obtain ⟨hX, hY⟩ := midpoint_profiles_sub_const_eq h
  rw [hX, hY] at hc
  exact hc

open Real in
/-- The square-root and linear support errors are bounded by a single square-root term with the stated constant. -/
private theorem sqrt_and_support_errors_le {M x η stabilityMargin} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (support_error_nonneg : 0 ≤ stabilityMargin) (hxd : stabilityMargin + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * stabilityMargin + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 := sqrt_nonneg x
  have hs1 := sqrt_le_one.mpr hx1
  have hss := mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have hNormNonzeroOrSign : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * stabilityMargin + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

open Real in
theorem adapted_jet_le_of_proportional_rows (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η stabilityMargin ϱ : ℝ} (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset RichIndex} {L L' : DigitSampleSpace → ℤ}
    (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hη : 0 ≤ η) (support_error_nonneg : 0 ≤ stabilityMargin) (hErrorScaleLe : stabilityMargin + 2 * η + ε₁ ≤ 1)
    (hH : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin ϱ) (hShiftNonneg : S + n + 2 ≤ ϱ)
    {G : Subgroup DigitRenamingGroup} [Fintype G] (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) w
    (support_partition_norm_add_one_le : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + 1 ≤ M)
    (hpr : dist (Lift.projectSubgroupFixedPoints G (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀))
        (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀)) ≤ stabilityMargin) :
    (supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ kernelPartitionFiltration W L) +
      supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂
          kernelPartitionFiltration W L')) / 2 ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * conePairing T.β.η w + t * radialNorm w * (100 * M ^ 2 * √(stabilityMargin + 2 * η + ε₁)) := by
  have hPositiveOrNonneg : (t.toNNReal : ℝ) = t := coe_toNNReal _ (by linarith)
  have he0 := coe_toNNReal _ h.entropy_drop_pos.le
  have hε₁ := le_trans dist_nonneg (T.β.prime_point_eval_dist_le OnePoint.infty)
  have hw0 := radial_norm_nonneg w
  have hScaledKernelNormNonneg : 0 ≤ t * radialNorm w := mul_nonneg (by linarith) hw0
  have hLogarithmicWidthBound : η ≤ 1 := by linarith
  have hCutoffLeDigitCount : i₀ ≤ n := by
    have hNormalizedParameterBound : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.entropy_drop_pos])
    have : (i₀ : ℝ) ≤ n := by linarith [h.depth_ge_cutoff_add_error_margin]
    exact_mod_cast this
  have hom : IsBoundedDecreasingDigitProfile n om :=
    ⟨h.prefixAggregate.1, h.prefixAggregate.2.1, h.prefixAggregate.2.2.1, fun m hm ↦ h.prefixAggregate.2.2.2 m (le_trans hCutoffLeDigitCount hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.error_le_scale_bound]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have hShiftNonnegAlt : S + n ≤ ϱ := by linarith
  have hProfileCapLeRadius := hShiftNonneg
  obtain ⟨hu1, hu2, -, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨-, -, hx1, hx2⟩ := shift_envelopes_bounded_decreasing h
  obtain ⟨hA, hA', hCardAgreement, hShearedEndpointNearSupport⟩ := shearEdge.edge_endpoints_near_support exteriorLabel hH hw h hShiftNonnegAlt hDualEntire
  obtain ⟨hB, hB'⟩ := shearEdge.endpoint_boxes_split_top_digit exteriorLabel hw hom hDualEntire
  obtain ⟨hl, hl'⟩ := shearEdge.exists_smul_subset_copy_eq exteriorLabel hw h hDualEntire
  obtain ⟨integerNodeProjectiveConv, hZ'⟩ := shearEdge.uniform_pair_with_endpoint_top_labels
  obtain ⟨hN, hN'⟩ := shearEdge.top_digit_label_norms_le
  have hProfilePairingLower := shearEdge.edge_support_pairing_lower exteriorLabel hw h hDualEntire hM hn hnp hSM hη
  have hTerminalRelation : 6 * η * M ^ 2 ≤ 6 * (stabilityMargin + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have hUniformNodePairingLower : ∀ s' : OnePoint (ZMod p), totalValuation p n (pS t lam e om n) + totalValuation p n (lowerShiftDigitProfile t lam e om n) -
      6 * (stabilityMargin + 2 * η) * M ^ 2 ≤ conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput s') :=
    fun s' ↦ le_trans (by linarith) (hProfilePairingLower s')
  have hModifiedTermAtOne := integer_shear_is_node_frame firstDigitInput secondDigitInput v
  have hNodeFrameOrNormIdentity : IsProjectiveAdaptedBasis firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p))
      (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) secondDigitInput := by
    have := integer_shear_is_node_frame firstDigitInput secondDigitInput (v + p)
    rwa [hcast] at this
  have hFirstTopLabelNormBound : radialNorm (kernelPartitionFiltration W shearEdge.topDigitLabel) ≤ M := by linarith
  have hShearedTopLabelNormLe : radialNorm (kernelPartitionFiltration W shearEdge.shearedTopDigitLabel) ≤ M := by linarith
  have hSupportPartitionNormLe : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ M := by linarith
  have hCombinedSupportErrorNonneg : 0 ≤ stabilityMargin + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := sheared_profile_score_le exteriorLabel hw h T hδ hM hn hnp hSM ht hCombinedSupportErrorNonneg hErrorScaleLe hs hModifiedTermAtOne (Z := shearEdge.topDigitLabel) integerNodeProjectiveConv hG w hA hSupportPartitionNormLe hFirstTopLabelNormBound
    hUniformNodePairingLower hθ
  have r2 := sheared_profile_score_le exteriorLabel hw h T hδ hM hn hnp hSM ht hCombinedSupportErrorNonneg hErrorScaleLe hs hNodeFrameOrNormIdentity (Z := shearEdge.shearedTopDigitLabel) hZ' hG w hA' hSupportPartitionNormLe
    hShearedTopLabelNormLe hUniformNodePairingLower hθ
  rw [hl] at r1
  rw [hl'] at r2
  have nonexpansive : ∀ (θ : ℝ≥0) (u u' : W.M.F), supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * radialNorm w * dist u u' := by
    intro θ u u'
    have := support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [hPositiveOrNonneg] at this
    linarith
  have e1 := nonexpansive (1 / 2 + e.toNNReal)
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ kernelPartitionFiltration W L)
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂
      kernelPartitionFiltration W (commonRefinement shearEdge.E₁ shearEdge.R))
  have d1 := (dist_box_left_le (assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) _ _).trans shearEdge.tendsto_of_approximation
  rw [hB] at e1 d1
  have e2 := nonexpansive (1 / 2 + e.toNNReal)
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ kernelPartitionFiltration W L')
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂
      kernelPartitionFiltration W (commonRefinement (fun o ↦ shearEdge.E₁ o + (p : ZMod (p ^ (n + 1))) * shearEdge.E₂ o) shearEdge.R'))
  have d2 := (dist_box_left_le (assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) _ _).trans shearEdge.opposite_approx_dist_le
  rw [hB'] at e2 d2
  have m := mean_support_score_le_mid_score (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hCardAgreement hShearedEndpointNearSupport
    (1 / 2 + e.toNNReal)
  rw [shearEdge.mid_endpoint_filtrations_eq exteriorLabel hw h hDualEntire, hPositiveOrNonneg] at m
  have f := nonexpansive (1 / 2 + e.toNNReal)
    (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (fun o ↦ (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)))
    (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀))
  have hAugmentedMidpointDistLe : dist (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (fun o ↦ (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)))
      (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ η := by
    refine (dist_box_left_le _ _ _).trans ?_
    rw [dist_scale_cone_points, dist_comm]
    have := shearEdge.joint_partition_dist_le
    push_cast
    linarith [dist_nonneg (x := kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (y := kernelPartitionFiltration W (fun o ↦ (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)))]
  have hu0 := finite_node_box_near_support exteriorLabel hH hu1 hu2 (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.2.2.1.trans hProfileCapLeRadius)
    (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.2.2.2.1.trans hProfileCapLeRadius) (v : ZMod p)
  have hx0 := finite_node_box_near_support exteriorLabel hH hx1 hx2 (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.1.trans hProfileCapLeRadius)
    (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.2.1.trans hProfileCapLeRadius) (v : ZMod p)
  have hf := support_score_half_step_le (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [hPositiveOrNonneg] at hf
  have hIP : IsFixedOverFiniteDigits (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p))) :=
    (FiniteGradedFamilyFiltration.projective_assembly_replication_fixed exteriorLabel hu1 hu2 hDualEntire _).2.fixed_over_finite_digits_of_local hDualEntire.1
  have c := support_score_le_fourier_pairing (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [restrict_node_box_eq_adjusted_profiles exteriorLabel h hDualEntire]; exact hx0) hpr
  rw [restrict_node_box_eq_adjusted_profiles exteriorLabel h hDualEntire, hPositiveOrNonneg] at c
  have hRequiredEstimate := sqrt_and_support_errors_le hM (by linarith : 0 ≤ stabilityMargin + 2 * η + ε₁) hErrorScaleLe hη support_error_nonneg (by linarith)
  have key : t * radialNorm w * √(200 * M ^ 2 * (stabilityMargin + 2 * η + ε₁)) + 9 * (t * radialNorm w * stabilityMargin) + 6 * (t * radialNorm w * η) ≤
      t * radialNorm w * (100 * M ^ 2 * √(stabilityMargin + 2 * η + ε₁)) := by
    calc _ = t * radialNorm w * (√(200 * M ^ 2 * (stabilityMargin + 2 * η + ε₁)) + 9 * stabilityMargin + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRequiredEstimate hScaledKernelNormNonneg
  have hFirstWeightedDistBound := mul_le_mul_of_nonneg_left d1 hScaledKernelNormNonneg
  have hSecondWeightedDistBound := mul_le_mul_of_nonneg_left d2 hScaledKernelNormNonneg
  have df' := mul_le_mul_of_nonneg_left hAugmentedMidpointDistLe hScaledKernelNormNonneg
  linarith

end ShuktaAnalysis
