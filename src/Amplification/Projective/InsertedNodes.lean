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
end
end
end
