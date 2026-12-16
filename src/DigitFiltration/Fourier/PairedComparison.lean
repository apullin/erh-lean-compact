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
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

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

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

theorem frobenius_constant_lift_box (x y : W.M.F) :
    CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) (x ⊞₂ y) = CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) x ⊞₂ CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) y := by
  refine CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s => ?_
  simp [CompletedFamilyFiltration.eval_box_of_inner_le, CompletedFamilyFiltration.eval_const_filtration,
    CompletedFamilyFiltration.inner_const_filtration_eq]


/-- Under the stated size conditions the quadratic comparison error is at most two hundred times the squared scale times the combined errors. -/
theorem quadratic_comparison_budget_le {R P ε₁ η θ δ M : ℝ} (hRescaledBudget : R ^ 2 = P) (hZeroCondition : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (hErrorScaleLe : η + ε₁ ≤ 1) (hParameterPositive : 0 ≤ θ) (hParameterAtMostOne : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have h1 := mul_le_mul_of_nonneg_left hδ hParameterPositive
  have h2 := mul_le_of_le_one_left (show 0 ≤ ε₁ + 6 * η * M ^ 2 + M * ε₁ by positivity) hParameterAtMostOne
  have h3 : (2 * R + ε₁ + 4 + 12 * M ^ 2 + 4 * M + 4 * η) * ε₁ ≤ 200 * M ^ 2 * ε₁ := by
    gcongr
    nlinarith
  have h4 : (4 * R + 12 * M ^ 2) * η ≤ 200 * M ^ 2 * η := by
    gcongr
    linarith [sq_nonneg M]
  linarith

/-- A norm and pairing defect bound scales quadratically when all filtration terms are rescaled. -/
theorem scaled_quadratic_defect_le {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t), mul_le_mul_of_nonneg_left h2 (sq_nonneg t),
    mul_le_mul_of_nonneg_left h3 ht, mul_le_mul_of_nonneg_left h4 (sq_nonneg t)]

/-- The Frobenius lift of a moved support complement pairs with the comparison kernel at least as large as the negative valuation and error bound. -/
theorem support_complement_pairing_lower {n : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : FourierProfileApproximation exteriorLabel n E₁ E₂ A C ε δ) (I₀ : Finset RichIndex) (g : DigitRenamingGroup) {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    -totalValuation p n A - totalValuation p n C - δ ≤ conePairing (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) (g • digitSupportComplement W I₀)) β.η := by
  obtain ⟨B, u, -, hu, e⟩ := @exists_translated_support_decomposition _ _ W _ I₀ g _ _ integerNodeProjectiveConv
  rw [e, frobenius_constant_lift_box, cone_pairing_comm]
  refine le_trans ?_ (pairing_sum_le_pairing_box β.η _ _)
  rw [cone_pairing_comm β.η, cone_pairing_comm β.η]
  linarith [β.pos u hu, β.neg B]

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
        t * conePairing T.β.η w + t * radialNorm w * √(200 * M ^ 2 * (η + ε₁)) := by
  let augmented := augmentedDigitProfile om n
  let upperRaw := truncatedUpperRawProfile t lam e om n
  let lowerRaw := lowerRawDigitProfile t lam e om n
  let upperShift := pS t lam e om n
  let lowerShift := lowerShiftDigitProfile t lam e om n
  let assemble := assemblePrimePowerDigitFiltration exteriorLabel n
  let augmentedBox := assemble augmented L ⊞₂ assemble om L'
  let rawBox := assemble upperRaw L ⊞₂ assemble lowerRaw L'
  let partition := kernelPartitionFiltration W Z
  let supportPartition := kernelPartitionFiltration W (restrictDigitCoordinates I₀)
  let augmentedWithPartition := augmentedBox ⊞₂ partition
  let rawWithPartition := rawBox ⊞₂ partition
  let movedComplement (g : G) := θ • ((g : DigitRenamingGroup) • digitSupportComplement W I₀)
  let point := primePointEmbedding (K := PrimeFieldClosure p) p
  let s0 := point s
  let jet (y : FrobeniusFamilyFiltration p W.M) := y.asymptoticJetPairing s0
  let scale (x : W.M.F) := t.toNNReal • x
  let β := T.β.η
  let profileEnergy := limitTowerPairing p n upperShift upperShift + limitTowerPairing p n lowerShift lowerShift
  let profileValuation := totalValuation p n upperShift + totalValuation p n lowerShift
  let augmentedPairing := shiftWeightedProfilePairing p t lam e om n augmented om
  let inputPair := commonRefinement firstDigitInput secondDigitInput
  obtain ⟨hE, ⟨hLoc, -⟩, hind⟩ := locally_uniform_pair_iff.1 integerNodeProjectiveConv
  have hJointUniform := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE
  have hθ0 := NNReal.coe_nonneg θ
  have ht0 := zero_le_one.trans ht
  have htc := Real.coe_toNNReal t ht0
  have hM0 := zero_le_one.trans hM
  have hom : IsBoundedDecreasingDigitProfile n om := by
    obtain ⟨hMeas, hBounded, hDecreasing, hTail⟩ := h.prefixAggregate
    exact ⟨hMeas, hBounded, hDecreasing, fun m hm => hTail m ((DigitProfileIntegration.cutoff_le_total_depth h).trans hm)⟩
  obtain ⟨-, -, hAugmented, hUpperRaw⟩ := scaled_and_augmented_profiles_bounded h
  have hLowerRaw := (interlaced_digit_profiles_bounded h).2.2.1
  obtain ⟨hUpperShift, hLowerShift, -, -⟩ := shift_envelopes_bounded_decreasing h
  have hqp m μ (hμ : μ ∈ openDigitInterval p) :=
    (digit_profile_pairs_interlace h m (ScaledDiagonalScores.digit_parameter_pos_of_mem hμ)).1
  have hca m : om m ≤ augmented m := fun μ => by
    unfold augmented augmentedDigitProfile
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.mp hm)]
  have ha4 i μ : (augmented i μ : ℝ) ≤ 4 * M := by
    have := h.profile_height_le_scale i μ
    unfold augmented augmentedDigitProfile
    split_ifs <;> push_cast <;> linarith
  have nbox := @box_assemblies_norm_le_six_mul_sq p _ W _ D exteriorLabel hw n M hM hn hnp
  have hAugmentedNorm := nbox hAugmented hom ha4 (fun i μ => (h.profile_height_le_scale i μ).trans (by linarith)) hJointUniform
  obtain ⟨hPairingEstimate, hUpperEnergy, hLowerEnergy⟩ := ShiftProfilePairing.upperRayWithBot (p := p) hw h
  -- The projective coordinates at infinity swap the two inputs.
  have hDistSq : dist augmentedBox rawBox ^ 2 = profileEnergy := by
    simpa [dist_comm augmentedBox rawBox, profileEnergy, upperShift, lowerShift, hUpperEnergy, hLowerEnergy, add_comm] using!
      FiniteGradedFamilyFiltration.projective_assembly_dist_sq exteriorLabel hUpperRaw hLowerRaw
        hAugmented hom hJointUniform.swap OnePoint.infty
  obtain ⟨s', hs'⟩ := (nontrivial_iff_exists_ne s).1 ⟨⟨_, _, OnePoint.coe_ne_infty (0 : ZMod p)⟩⟩
  let s1 := point s'
  let reference := projectiveDigitPair exteriorLabel n upperShift lowerShift firstDigitInput secondDigitInput s'
  let radius := radialNorm reference
  let fiber := β.evaluationFiber s1
  have hfX := T.β.prime_point_eval_dist_le s'
  have hε0 := dist_nonneg.trans hfX
  have hEval : radialNorm fiber ≤ radius + ε₁ :=
    (dist_triangle fiber reference 0).trans ((add_le_add_left hfX radius).trans_eq (add_comm _ _))
  have hR : radius ≤ 12 * M ^ 2 := by
    have hBudget := shift_digit_profiles_le_budget h
    have hHeight : S + n + 2 ≤ 4 * M := by linarith
    exact (nbox hUpperShift hLowerShift (fun i μ => (hBudget i μ).1.trans hHeight)
      (fun i μ => (hBudget i μ).2.1.trans hHeight) (projective_pair_uniform_and_equivalent hE s').1).trans
      (by gcongr; norm_num)
  have hReferencePairing : conePairing augmentedBox reference = augmentedPairing := by
    have hUpper i := inf_eq_right.2 (hca i)
    dsimp only [augmented] at hUpper
    simpa only [hUpper] using!
      pairing_eq_of_distinct_adapted_points exteriorLabel hAugmented hom hUpperShift hLowerShift
        (fun m μ _ => hca m μ) hqp hE hF hs'
  have hdC : IsDeterminedBy (commonRefinement L' L) inputPair := by
    rcases hF with ⟨g, -, rfl, rfl, -⟩
    intro x y hxy
    obtain ⟨hFirst, hSecond⟩ := Prod.mk.inj hxy
    simp [commonRefinement, windowLogLinearForm, Fin.sum_univ_two, hFirst, hSecond]
  have hBoxFixedByPair :=
    (FiniteGradedFamilyFiltration.projective_assembly_replication_fixed exteriorLabel
      hAugmented hom hJointUniform.swap OnePoint.infty).2.mono hdC
  have hzFixed := partitionFiltration_fixed_by_stabilizer (W := W) hLoc
  have hFiberPairing : conePairing augmentedWithPartition fiber = conePairing augmentedBox fiber := by
    change conePairing (augmentedBox ⊞₂ partition) fiber = _
    rw [cone_box_comm augmentedBox]
    exact DigitCombination.pairing_box_right_of_indep hind.symm (partitionFiltration_replication_bound hLoc) hzFixed
      hBoxFixedByPair (T.β.fibers_fixed_by_input_pair s1)
  let comparisonError := ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (radius + ε₁)
  let slopeError := t * radialNorm w * √(200 * M ^ 2 * (η + ε₁)) - t * conePairing β w
  have hBound := quadratic_comparison_budget_le
    (FiniteGradedFamilyFiltration.projective_assembly_norm_sq exteriorLabel hUpperShift hLowerShift hE s')
    (radial_norm_nonneg reference) hR hε0 hη hErrorScaleLe hθ0 (by exact_mod_cast hθ) hδ hM
  unfold supportComplementSlopeAverage
  refine (Finset.expect_le_expect (g := fun g : G => jet w (scale (rawWithPartition ⊞₂ movedComplement g)) + slopeError) ?_).trans_eq ?_
  · intro g _
    let x := augmentedWithPartition ⊞₂ movedComplement g
    let y := rawWithPartition ⊞₂ movedComplement g
    have hPair : t * (profileEnergy - comparisonError) ≤ jet β (scale y) - jet β (scale x) := by
      have hTwoPoints := two_pairings_sub_degree_le_inner p (point.injective.ne hs'.symm) (scale x) 0 T.β.has_finite_degree
      simp only [CompletedFamilyFiltration.completed_filtration_pairing_zero, box_zero_right, add_zero] at hTwoPoints
      have hEvalLift := β.inner_le_eval_inner (CompletedFamilyFiltration.constantLift _ (scale x)) s1
      simp only [scale, CompletedFamilyFiltration.eval_const_filtration, cone_pairing_comm (β.evaluationFiber _),
        cone_pairing_smul_left, htc] at hEvalLift
      have hShift := approx_support_shift_pairing_le (hG g g.2) hz θ (y := fiber)
      have hPairingError := cone_pairing_sub_le_norm_mul_dist augmentedBox fiber reference
      rw [hReferencePairing] at hPairingError
      rw [hFiberPairing] at hShift
      have hSupportPairing : profileValuation - 6 * η * M ^ 2 - M * ε₁ ≤ conePairing supportPartition fiber := by
        linarith [hProfilePairingLower s', (abs_le.1 (abs_pairing_sub_le_norm_mul_dist supportPartition fiber reference)).1,
          mul_le_mul support_partition_norm_add_one_le hfX dist_nonneg hM0]
      have hUpper : conePairing x fiber ≤ augmentedPairing + comparisonError - ε₁ - θ * (profileValuation + δ) := by
        linarith [mul_le_mul hAugmentedNorm hfX dist_nonneg (by positivity), mul_nonneg hM0 hε0,
          mul_le_mul_of_nonneg_left hSupportPairing hθ0, mul_le_mul_of_nonneg_left hEval (show 0 ≤ 2 * η by positivity)]
      have hRawSlope := T.upperRayWithBot s hs L L' hF
      simp only [CompletedFamilyFiltration.divisorDegree, Finset.sum_singleton] at hRawSlope
      have hAddComplement := β.slope_pairing_add_le_box s0 (scale rawBox ⊞₂ scale partition) (scale (movedComplement g))
      have hAddPartition := β.slope_pairing_add_le_box s0 (scale rawBox) (scale partition)
      simp only [scale, movedComplement, CompletedFamilyFiltration.const_filtration_smul, cone_pairing_smul_left,
        htc, ← smul_box_distrib] at hAddComplement hAddPartition
      linarith [mul_le_mul_of_nonneg_left hUpper ht0,
        mul_nonneg ht0 (T.β.pos partition (hzFixed.fixed_over_finite_digits_of_local hLoc)),
        mul_le_mul_of_nonneg_left (support_complement_pairing_lower exteriorLabel T.β I₀ g hLoc)
          (mul_nonneg ht0 hθ0), congrArg (t * ·) hPairingEstimate]
    have hShiftDist := dist_box_le_sum_dist augmentedWithPartition (movedComplement g) rawWithPartition (movedComplement g)
    have hPartitionDist := dist_box_le_sum_dist augmentedBox partition rawBox partition
    simp only [dist_self, add_zero] at hShiftDist hPartitionDist
    have hQ := scaled_quadratic_defect_le ht0 (hDistSq ▸ pow_le_pow_left₀ dist_nonneg (hShiftDist.trans hPartitionDist) 2)
      (pow_le_pow_left₀ (radial_norm_nonneg β) (β.norm_completed_filtration_eval s1 ▸ hEval) 2) hPair hBound
    have hS := Real.sqrt_le_sqrt hQ
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0] at hS
    have h := (t.toNNReal • β).pairing_sub_ge_inner_sub_error w s0 (scale x) (scale y)
    simp only [scale, CompletedFamilyFiltration.completed_filtration_pairing_smul, cone_pairing_smul_left,
      radial_norm_smul, dist_smul_eq_mul_dist, htc] at h
    change jet w (scale x) ≤ jet w (scale y) + slopeError
    linarith [mul_le_mul_of_nonneg_right hS (radial_norm_nonneg w)]
  · simp only [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, slopeError]
    ring

end ShuktaAnalysis
end
end
end
