module

public import Amplification.Projective.IntervalShearData
public import Amplification.Projective.NodeEnergyBounds
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Fourier.PairedComparison
public import Amplification.Theta.ProfileInterlacing

/-! Bounds the gain from inserting a coupled projective node and controls excess gap integrals and exceptional prime weights. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η stabilityMargin ζ : ℝ}








theorem prime_point_embedding_at_zero :
    primePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  show OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp only [OnePoint.map]
  exact congrArg Option.some (map_zero _)

omit [W.IsDense] in
theorem node_box_zero_eq_pair_assembly a c E₁ E₂ :
    projectiveDigitPair exteriorLabel n a c E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = assemblePrimePowerDigitFiltration exteriorLabel n a E₁ ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c E₂ := by
  have h : projectiveLinearDigit (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω
    show E₁ ω + (((0 : ZMod p).val : ℕ) : ZMod (p ^ n)) * E₂ ω = E₁ ω
    simp
  show assemblePrimePowerDigitFiltration exteriorLabel n a (projectiveLinearDigit E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n c (projectiveComplementDigit E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) = _
  rw [h]
  rfl



theorem exists_sum_complement_block g : (⟨g, I₀⟩ : DigitBlock).negateInput W = g • digitSupportComplement W I₀ := rfl

open ShiftedProfileRecurrence in
theorem to_nnreal_half_add_error (he : 0 ≤ e) : (halfPlusError e).toNNReal = 1 / 2 + e.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by unfold halfPlusError; positivity)]
  simp [halfPlusError, Real.coe_toNNReal _ he]



end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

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
  classical
  set R := primePointEmbedding (K := PrimeFieldClosure p) p with hR
  set G := limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) with hG
  set hMatchedBarycenterFamily := totalValuation p n (backwardShiftDigitAverage t lam e om) + totalValuation p n (forwardShiftDigitAverage e om) with hmb
  set halfPlusError := ShiftedProfileRecurrence.halfPlusError e with hReplicationSlope
  have ht := h.interval_scale_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have hConstructionWitness : 0 < lam := by rw [h.long_scale_eq_count_mul_short]; positivity
  have hHalfOffsetNonneg : 0 ≤ halfPlusError := by rw [hReplicationSlope, ShiftedProfileRecurrence.halfPlusError]; linarith [h.entropy_drop_pos]
  have hHalfOffsetLeOne : halfPlusError ≤ 1 := by rw [hReplicationSlope, ShiftedProfileRecurrence.halfPlusError]; linarith [h.error_le_scale_bound]
  have hT := coe_toNNReal _ ht.le
  have hL := coe_toNNReal _ hConstructionWitness.le
  have hHalfOffsetNNRealCast := coe_toNNReal _ hHalfOffsetNonneg
  obtain ⟨hFirstEvalTargetProfileBounded, hsY⟩ := shift_averages_bounded_decreasing h
  set x0 := projectiveDigitPair exteriorLabel n (backwardShiftDigitAverage t lam e om) (forwardShiftDigitAverage e om) firstDigitInput secondDigitInput ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : radialNorm x0 ^ 2 = G := Cone.FiniteGradedFamilyFiltration.projective_assembly_norm_sq exteriorLabel hFirstEvalTargetProfileBounded hsY hDualEntire _
  have hRequiredSideCondition := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hsG := sq_sqrt hRequiredSideCondition
  have hnx : radialNorm x0 = s := by
    rw [hs, ← hnb, sqrt_sq (radial_norm_nonneg _)]
  have hReferenceNormLeScale : s ≤ M := by
    have h1 := sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv := fun u ↦ leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [card_map, hN]
  have transportSlotNode : ∀ u ∈ N, ∀ v : OnePoint (PrimeFieldClosure p),
      asymptoticJetPairing v (t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' u))) T.b.η -
          t * halfPlusError * (hMatchedBarycenterFamily + δ) ≤
        asymptoticJetPairing v (t.toNNReal • (((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' u)) ⊞₂ y u) ⊞₂
          halfPlusError.toNNReal • (B u).negateInput W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [smul_box_distrib t.toNNReal ((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' u)) ⊞₂ y u),
      smul_box_distrib t.toNNReal (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' u)) (y u)]
    have e1 := slope_pairing_add_le_box T.b.η v
      (t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • halfPlusError.toNNReal • (B u).negateInput W)
    have e2 := slope_pairing_add_le_box T.b.η v
      (t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om (L' u))) (t.toNNReal • y u)
    rw [const_filtration_smul, cone_pairing_smul_left, hT] at e2
    rw [const_filtration_smul, const_filtration_smul, cone_pairing_smul_left, cone_pairing_smul_left, hT, hHalfOffsetNNRealCast] at e1
    have h1 := mul_nonneg ht.le hpos
    have h2 :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le hHalfOffsetNonneg)
    rw [hmb]
    linarith
  set indexedStep : OnePoint (ZMod p) → W.M.F := fun u ↦ t.toNNReal • (((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L u) ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n om (L' u)) ⊞₂ y u) ⊞₂ halfPlusError.toNNReal • (B u).negateInput W) with node_prime_approx
  have transportPosition := T.base_kernel_slope_lower_bound N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, asymptoticJetPairing v (t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L (invFun R v)) ⊞₂
        assemblePrimePowerDigitFiltration exteriorLabel n om (L' (invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * halfPlusError * (hMatchedBarycenterFamily + δ) ≤
      ∑ v ∈ N.map R, asymptoticJetPairing v (indexedStep (invFun R v)) T.b.η := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun v statusFlagWeight ↦ ?_
    obtain ⟨u, hu, rfl⟩ := mem_map.1 statusFlagWeight
    rw [hinv]
    exact transportSlotNode u hu _
  rw [sum_const, hcard, nsmul_eq_mul] at hsum
  have node_count_mul_scale_le_prime : (k : ℝ) * (t * halfPlusError * (hMatchedBarycenterFamily + δ)) = lam * halfPlusError * (hMatchedBarycenterFamily + δ) := by rw [h.long_scale_eq_count_mul_short]; ring
  have hWitnessQuantitativeBound : lam * (G - ε₁ - halfPlusError * δ) ≤ divisorDegree (N.map R) (fun v ↦ indexedStep (invFun R v)) T.b.η := by
    unfold divisorDegree at transportPosition ⊢
    rw [← hReplicationSlope, ← hmb] at transportPosition
    linarith
  set ξ := lam.toNNReal • T.b.η with normalizedKernelDef
  have hξ : ξ.HasFiniteFiltrationDegree := T.b.has_finite_degree.smul _
  have hfb : dist (T.b.η.evaluationFiber (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.prime_point_eval_dist_le _
  have hWitnessNormComparison : radialNorm T.b.η ≤ s + ε₁ := by
    rw [← norm_completed_filtration_eval T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [radialNorm]
    linarith [dist_triangle (T.b.η.evaluationFiber (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have hComparisonKernelNormBound : radialNorm ξ ≤ lam * (s + ε₁) := by
    rw [normalizedKernelDef, radial_norm_smul, hL]
    exact mul_le_mul_of_nonneg_left hWitnessNormComparison hConstructionWitness.le
  have hx : dist (ξ.evaluationFiber (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [normalizedKernelDef, evaluation_fiber_smul_of_ne_zero, dist_scale_cone_points, hL]
    exact mul_le_mul_of_nonneg_left hfb hConstructionWitness.le
  have hD : lam ^ 2 * (G - ε₁ - halfPlusError * δ) ≤ divisorDegree (N.map R) (fun v ↦ indexedStep (invFun R v)) ξ := by
    rw [normalizedKernelDef, filtration_objective_smul, hL]
    have := mul_le_mul_of_nonneg_left hWitnessQuantitativeBound hConstructionWitness.le
    calc lam ^ 2 * (G - ε₁ - halfPlusError * δ) = lam * (lam * (G - ε₁ - halfPlusError * δ)) := by ring
      _ ≤ _ := this
  have hn : radialNorm ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - halfPlusError * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + halfPlusError * δ) := by
    have h1 := pow_le_pow_left₀ (radial_norm_nonneg _) hComparisonKernelNormBound 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - halfPlusError * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + halfPlusError * δ) := by
      rw [← hsG]; ring
    linarith
  have hZeroInnerProd : ∀ v ∈ N.map R, dist (z (invFun R v)) (indexedStep (invFun R v)) ≤ t * η := by
    intro v statusFlagWeight
    obtain ⟨u, hu, rfl⟩ := mem_map.1 statusFlagWeight
    rw [hinv]
    exact hz u hu
  have key := projective_conv_dist_sq_le_pairing_gap p (N.map R) (fun v ↦ z (invFun R v)) (fun v ↦ indexedStep (invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn hZeroInnerProd hx
  rw [Cone.primePointComplexFourierKernel, ← hR, eval_projective_support_eq_section]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * radialNorm ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.long_scale_eq_count_mul_short]; ring]
    exact mul_le_mul_of_nonneg_left hComparisonKernelNormBound (mul_nonneg hConstructionWitness.le hη)
  have hb1 : halfPlusError * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right hHalfOffsetLeOne hδ₀
    linarith
  have hb2 := mul_le_mul_of_nonneg_left hReferenceNormLeScale hε₀
  have hBetaCubeAtLeastOne : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have hSourceControl := mul_le_mul_of_nonneg_left hReferenceNormLeScale hη
  have hTargetRowBound := mul_le_of_le_one_right hη hε₁
  have hTargetComparison := le_mul_of_one_le_left hε₀ hM
  have hRowComparison := le_mul_of_one_le_left hη hM
  have hExpandedErrorBudgetLe : 4 * ε₁ + 4 * (halfPlusError * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left hExpandedErrorBudgetLe (sq_nonneg lam)
  linarith

open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η stabilityMargin ζ : ℝ}




end ShuktaAnalysis
end
end
end
