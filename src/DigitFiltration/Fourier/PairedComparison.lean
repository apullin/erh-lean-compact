module

public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Fourier.FiniteApproximation
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Assembly.AdaptedOverlapPairings
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Fourier.PartitionedKernels
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2

/-! Packages paired Fourier approximations and bounds sheared profile scores using support pairings and quadratic comparison budgets. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta DigitFiltrations DigitFiltrationSynthesis MetricCone PolynomialFiltrations
  Cone ShiftDigitProfiles ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

/-- Packages a finite Fourier kernel approximating a projective profile assembly with stabilizer invariance, pairing bounds, and a defect bound. -/
structure FourierProfileApproximation (n : ℕ) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : FrobeniusFamilyFiltration p W.M
  has_finite_degree : η.HasFiniteFiltrationDegree
  fibers_fixed_by_input_pair : ∀ s : OnePoint (PrimeFieldClosure p), IsFixedOverVariable (commonRefinement E₁ E₂) (η.evaluationFiber s)
  prime_point_eval_dist_le : ∀ s : OnePoint (ZMod p), dist (η.evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s)) (projectiveDigitPair exteriorLabel n A C E₁ E₂ s) ≤ ε
  adapted_lift_pairing_lower_bound : ∀ (a c : ℕ → ℝ → ℝ≥0), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)),
    IsProjectiveAdaptedBasis E₁ E₂ v L L' →
    limitTowerPairing p n (a + c) C + ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a m ⊓ c m)) (ShuktaAnalysis.restrictToDigitInterval p (A m - C m)) -
        δ * (√(limitTowerPairing p n a a) + √(limitTowerPairing p n c c)) ≤
      conePairing (CompletedFamilyFiltration.constantLift _ (assemblePrimePowerDigitFiltration exteriorLabel n a L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c L')) η
  pos : ∀ u : W.M.F, IsFixedOverFiniteDigits u → 0 ≤ conePairing (CompletedFamilyFiltration.constantLift _ u) η
  neg : ∀ B : DigitBlock, -totalValuation p n A - totalValuation p n C - δ ≤ conePairing (CompletedFamilyFiltration.constantLift _ (B.negateInput W)) η
  defect_le_digit_gap_moment : η.degreeDefect ≤ ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p

/-- Packages two Fourier kernel approximations with lower bounds on their slope pairings over adapted inputs away from the node set. -/
structure PairedFourierApproximations (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : FourierProfileApproximation exteriorLabel n firstDigitInput secondDigitInput (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) ε₁ δ
  b : FourierProfileApproximation exteriorLabel n firstDigitInput secondDigitInput (backwardShiftDigitAverage t lam e om) (forwardShiftDigitAverage e om) ε₁ δ
  upperRayWithBot : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : DigitSampleSpace → ZMod (p ^ n), IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s L L' →
    t * shiftWeightedProfilePairing p t lam e om n (truncatedUpperRawProfile t lam e om n) (lowerRawDigitProfile t lam e om n) - t * ε₁ ≤
      CompletedFamilyFiltration.divisorDegree {primePointEmbedding (K := PrimeFieldClosure p) p s}
        (fun _ => t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) L')) β.η
  upper_kernel_slope_lower_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n), (∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) →
    lam * (limitTowerPairing p n (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ) (pS t lam e om n) +
        limitTowerPairing p n (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ) (lowerShiftDigitProfile t lam e om n) - ε₁) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (L (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          assemblePrimePowerDigitFiltration exteriorLabel n (lowerEnvelopeDigitProfile t lam e om n) (L' (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))) β.η
  base_kernel_slope_lower_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n), (∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) →
    lam * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) +
        ShiftedProfileRecurrence.halfPlusError e * (totalValuation p n (backwardShiftDigitAverage t lam e om) + totalValuation p n (forwardShiftDigitAverage e om)) - ε₁) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          assemblePrimePowerDigitFiltration exteriorLabel n om (L' (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))) b.η

/-- The sheared profile score admits an upper bound from the comparison family, norm bounds, and support approximation. -/
theorem sheared_profile_score_le (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (hErrorScaleLe : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s L L')
    {Δ : Type} [Fintype Δ] {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsLocallyUniform (commonRefinement (commonRefinement firstDigitInput secondDigitInput) Z))
    {I₀ : Finset RichIndex} {G : Subgroup DigitRenamingGroup} [Fintype G] (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) (w : FrobeniusFamilyFiltration p W.M)
    (hz : IsDigitSupportApproximation I₀ η ((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om L') ⊞₂ kernelPartitionFiltration W Z))
    (support_partition_norm_add_one_le : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ M) (hFullFiltrationConvolution : radialNorm (kernelPartitionFiltration W Z) ≤ M)
    (hProfilePairingLower : ∀ s' : OnePoint (ZMod p), totalValuation p n (pS t lam e om n) + totalValuation p n (lowerShiftDigitProfile t lam e om n) - 6 * η * M ^ 2 ≤
      conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    supportComplementSlopeAverage I₀ G s t.toNNReal w θ ((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om L') ⊞₂ kernelPartitionFiltration W Z) ≤
      supportComplementSlopeAverage I₀ G s t.toNNReal w θ
          ((assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) L') ⊞₂ kernelPartitionFiltration W Z) -
        t * conePairing T.β.η w + t * radialNorm w * √(200 * M ^ 2 * (η + ε₁)) :=
  open CompletedFamilyFiltration FiniteGradedFamilyFiltration Finset in by
    let augmented := augmentedDigitProfile om n
    let upperShift := pS t lam e om n
    let lowerShift := lowerShiftDigitProfile t lam e om n
    let assemble := assemblePrimePowerDigitFiltration exteriorLabel n
    let box a c := assemble a L ⊞₂ assemble c L'
    let augmentedBox := box augmented om
    let rawBox := box (truncatedUpperRawProfile t lam e om n) (lowerRawDigitProfile t lam e om n)
    let partition := kernelPartitionFiltration W Z
    let supportPartition := kernelPartitionFiltration W (restrictDigitCoordinates I₀)
    let augmentedWithPartition := augmentedBox ⊞₂ partition
    let rawWithPartition := rawBox ⊞₂ partition
    let complement (g : G) := (g : DigitRenamingGroup) • digitSupportComplement W I₀
    let movedComplement g := θ • complement g
    let point := primePointEmbedding (K := PrimeFieldClosure p) p
    let scale (x : W.M.F) := t.toNNReal • x
    let jet (y : FrobeniusFamilyFiltration p W.M) x := y.asymptoticJetPairing (point s) (scale x)
    let β := T.β.η
    let lift : W.M.F → FrobeniusFamilyFiltration p W.M := constantLift _
    let profileValuation := totalValuation p n upperShift + totalValuation p n lowerShift
    let augmentedPairing := shiftWeightedProfilePairing p t lam e om n augmented om
    obtain ⟨hE, ⟨hLoc, -⟩, hind⟩ := locally_uniform_pair_iff.1 integerNodeProjectiveConv
    have hJointUniform := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE
    have ht0 := zero_le_one.trans ht
    have htc := Real.coe_toNNReal t ht0
    have hom := DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate
      (DigitProfileIntegration.cutoff_le_total_depth h)
    obtain ⟨-, -, hAugmented, hUpperRaw⟩ := scaled_and_augmented_profiles_bounded h
    have hLowerRaw := (interlaced_digit_profiles_bounded h).2.2.1
    obtain ⟨hUpperShift, hLowerShift, -, -⟩ := shift_envelopes_bounded_decreasing h
    have hca m : om m ≤ augmented m := fun μ => by
      unfold augmented augmentedDigitProfile
      split_ifs with hm
      · simp
      · simp [hom.2.2.2 m (not_lt.mp hm)]
    have nbox := @box_assemblies_norm_le_six_mul_sq p _ W _ D exteriorLabel hw n M hM hn hnp
    have hAugmentedNorm := nbox hAugmented hom (fun i μ => by
      unfold augmentedDigitProfile
      split_ifs <;> push_cast <;> linarith [h.profile_height_le_scale i μ])
      (fun i μ => by linarith [h.profile_height_le_scale i μ]) hJointUniform
    obtain ⟨hPairingEstimate, hUpperEnergy, hLowerEnergy⟩ := ShiftProfilePairing.upperRayWithBot (p := p) hw h
    obtain ⟨s', hs'⟩ := (nontrivial_iff_exists_ne s).1 ⟨⟨_, _, OnePoint.coe_ne_infty (0 : ZMod p)⟩⟩
    let reference := projectiveDigitPair exteriorLabel n upperShift lowerShift firstDigitInput secondDigitInput s'
    let radius := radialNorm reference
    have hEnergy : radius ^ 2 = _ :=
      projective_assembly_norm_sq exteriorLabel hUpperShift hLowerShift hE s'
    -- The projective coordinates at infinity swap the two inputs.
    have hDistSq : dist augmentedBox rawBox ^ 2 = radius ^ 2 := by
      rw [dist_comm, hEnergy, hUpperEnergy, hLowerEnergy, add_comm]
      exact projective_assembly_dist_sq exteriorLabel hUpperRaw hLowerRaw hAugmented hom hJointUniform.swap OnePoint.infty
    let fiber := β.evaluationFiber (point s')
    have hfX : dist fiber reference ≤ ε₁ := T.β.prime_point_eval_dist_le s'
    have hε0 := dist_nonneg.trans hfX
    have hEval : radialNorm fiber ≤ radius + ε₁ := by
      dsimp [radius, radialNorm]
      linarith only [dist_triangle fiber reference 0, hfX]
    have hR : radius ≤ 6 * M ^ 2 := by
      have hBudget := shift_digit_profiles_le_budget h
      have hHeight : S + n + 2 ≤ 4 * M := by linarith
      exact nbox hUpperShift hLowerShift (fun i μ => (hBudget i μ).1.trans hHeight)
        (fun i μ => (hBudget i μ).2.1.trans hHeight) (projective_pair_uniform_and_equivalent hE s').1
    have hReferencePairing : conePairing augmentedBox reference = augmentedPairing := by
      have hUpper i := inf_eq_right.2 (hca i)
      dsimp only [augmented] at hUpper
      simpa only [hUpper] using!
        pairing_eq_of_distinct_adapted_points exteriorLabel hAugmented hom hUpperShift hLowerShift
          (fun m μ _ => hca m μ)
          (fun m μ hm => (digit_profile_pairs_interlace h m (ScaledDiagonalScores.digit_parameter_pos_of_mem hm)).1)
          hE hF hs'
    obtain ⟨hL, hL'⟩ := ShiftedStepKernelBounds.adapted_basis_coords_factor hF
    have hzFixed := partitionFiltration_fixed_by_stabilizer (W := W) hLoc
    have hFiberPairing : conePairing augmentedWithPartition fiber = conePairing augmentedBox fiber := by
      dsimp only [augmentedWithPartition]
      rw [cone_box_comm augmentedBox]
      exact DigitCombination.pairing_box_right_of_indep hind.symm (partitionFiltration_replication_bound hLoc) hzFixed
        ((projective_assembly_replication_fixed exteriorLabel hAugmented hom hJointUniform.swap OnePoint.infty).2.mono
          fun x y e => Prod.ext (hL' x y e) (hL x y e))
        (T.β.fibers_fixed_by_input_pair (point s'))
    have hApprox a {B : ℝ} (ha : radialNorm a ≤ B) :=
      (abs_pairing_sub_le_norm_mul_dist a fiber reference).trans
        (mul_le_mul ha hfX dist_nonneg ((radial_norm_nonneg a).trans ha))
    let supportError := 6 * η * M ^ 2 + M * ε₁
    have hSupportPairing : profileValuation - supportError ≤ conePairing supportPartition fiber := by
      linarith only [hProfilePairingLower s', (abs_le.1 (hApprox _ support_partition_norm_add_one_le)).1]
    let comparisonError := ε₁ + 6 * M ^ 2 * ε₁ + θ * (δ + supportError) + 2 * η * (radius + ε₁)
    let budget := 200 * M ^ 2 * (η + ε₁)
    have hBound : (radius + ε₁) ^ 2 - radius ^ 2 + 2 * comparisonError ≤ budget := by
      have hSupport := mul_le_of_le_one_left (show 0 ≤ ε₁ + supportError by positivity)
        (show (θ : ℝ) ≤ 1 by exact_mod_cast hθ)
      have hCoeff : (2 * radius + ε₁ + 4 + 12 * M ^ 2 + 2 * M + 4 * η) * ε₁ ≤ 200 * M ^ 2 * ε₁ := by
        gcongr
        nlinarith only [hR, hM, hε0, hErrorScaleLe, sq_nonneg (M - 1)]
      linear_combination hCoeff + 2 * hSupport + 2 * (θ : ℝ) * hδ +
        4 * η * hR + 164 * mul_nonneg hη (sq_nonneg M)
    have hAdd (u v : W.M.F) := β.slope_pairing_add_le_box (point s) (scale u) (scale v)
    simp only [scale, const_filtration_smul, cone_pairing_smul_left, htc, ← smul_box_distrib] at hAdd
    let slopeError := t * radialNorm w * √budget - t * conePairing β w
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_le_iff_le_add']
    unfold supportComplementSlopeAverage
    change _ ≤ slopeError
    rw [← expect_sub_distrib, ← Fintype.expect_const (ι := G) slopeError]
    refine expect_le_expect fun g _ => ?_
    let x := augmentedWithPartition ⊞₂ movedComplement g
    let y := rawWithPartition ⊞₂ movedComplement g
    have hPair : t * (radius ^ 2 - comparisonError) ≤ jet β y - jet β x := by
      have hTwoPoints := two_pairings_sub_degree_le_inner p (point.injective.ne hs'.symm) (scale x) 0 T.β.has_finite_degree
      simp only [completed_filtration_pairing_zero, box_zero_right] at hTwoPoints
      have hEvalLift := β.inner_le_eval_inner (lift (scale x)) (point s')
      simp only [scale, lift, eval_const_filtration, cone_pairing_comm (β.evaluationFiber _),
        cone_pairing_smul_left, htc] at hEvalLift
      have hShift := approx_support_shift_pairing_le (hG g g.2) hz θ (y := fiber)
      have hRawSlope := T.upperRayWithBot s hs L L' hF
      simp [divisorDegree] at hRawSlope
      have hAddComplement := hAdd rawWithPartition (movedComplement g)
      simp only [movedComplement, const_filtration_smul, cone_pairing_smul_left] at hAddComplement
      have hComplement : -profileValuation - δ ≤ conePairing (lift (complement g)) β := by
        obtain ⟨B, u, -, hu, hg⟩ :=
          exists_translated_support_decomposition (W := W) (I₀ := I₀) (g := (g : DigitRenamingGroup)) hLoc
        have hLift x y : lift (x ⊞₂ y) = lift x ⊞₂ lift y :=
          ValuedFiltration.map_box_of_pairing_eq _ _ _ x y (inner_const_filtration_eq ..)
        dsimp only [complement]
        rw [hg, hLift]
        have hb := pairing_sum_le_pairing_box β (lift u) (lift (B.negateInput W))
        simp only [cone_pairing_comm β] at hb
        linarith only [hb, T.β.pos u hu, T.β.neg B]
      linear_combination hTwoPoints + hEvalLift + hRawSlope + hAdd rawBox partition + hAddComplement +
        t * (hShift + hFiberPairing + (abs_le.1 (hApprox _ hAugmentedNorm)).2 + hReferencePairing +
          (θ : ℝ) * (hSupportPairing + hComplement) + 2 * η * hEval +
          T.β.pos partition (hzFixed.fixed_over_finite_digits_of_local hLoc) -
          hPairingEstimate.trans hEnergy.symm)
    have hDS : dist x y ^ 2 ≤ radius ^ 2 := by
      dsimp only [x, y, augmentedWithPartition, rawWithPartition]
      grw [dist_box_le_sum_dist, dist_box_le_sum_dist]
      simp [hDistSq]
    have hNS := pow_le_pow_left₀ (radial_norm_nonneg β) (β.norm_completed_filtration_eval (point s') ▸ hEval) 2
    have hQ : (t * dist x y) ^ 2 + (t * radialNorm β) ^ 2 -
        2 * (t * jet β y - t * jet β x) ≤ t ^ 2 * budget := by
      linear_combination t ^ 2 * (hDS + hNS + hBound) + 2 * t * hPair
    have hS := Real.sqrt_le_sqrt hQ
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0] at hS
    have h := (t.toNNReal • β).pairing_sub_ge_inner_sub_error w (point s) (scale x) (scale y)
    simp only [scale, completed_filtration_pairing_smul, cone_pairing_smul_left,
      radial_norm_smul, dist_smul_eq_mul_dist, htc] at h
    linarith only [h, mul_le_mul_of_nonneg_right hS (radial_norm_nonneg w)]

end ShuktaAnalysis
end
end
end
