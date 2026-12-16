module

public import Shukta.DigitFiltration.Fourier.ShearedFamilyEstimates
public import Shukta.DigitFiltration.Analysis.CenteredComparisons
public import Shukta.DigitFiltration.Analysis.ResidueTowerPairings
public import Shukta.DigitFiltration.Analysis.ShiftedStepProfiles
public import Shukta.DigitFiltration.Analysis.PairedProfileSymmetry
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticTiles
public import Shukta.DigitFiltration.Analysis.TrimmedWeights
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Transfers energy and distance estimates to projective pairing and derivative lower bounds with explicit interpolation and entropy errors. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations





end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveDerivativeLowerBound
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}

open PartitionedFourierApproximation FourierProfileStability in
theorem dist_pair_le {a₁ c₁ a₂ c₂ : ℕ → ℝ → ℝ≥0} (ha₁ : IsBoundedDecreasingDigitProfile n a₁) (hc₁ : IsBoundedDecreasingDigitProfile n c₁)
    (ha₂ : IsBoundedDecreasingDigitProfile n a₂) (hc₂ : IsBoundedDecreasingDigitProfile n c₂) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (s : OnePoint (ZMod p)) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ ∧ |(c₁ m μ : ℝ) - c₂ m μ| ≤ δ) :
    dist (projectiveDigitPair S n a₁ c₁ E₁ E₂ s) (projectiveDigitPair S n a₂ c₂ E₁ E₂ s) ≤ √(2 * n * (logDigitMeasure p).real Set.univ) * δ := by
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul' _ (sq_nonneg δ)]
  apply Real.le_sqrt_of_sq_le
  rw [projective_assembly_dist_sq S ha₁ hc₁ ha₂ hc₂ hE s]
  have hg {f g : ℕ → ℝ → ℝ≥0} (hfg : ∀ m, ∀ μ ∈ openDigitInterval p, |(f m μ : ℝ) - g m μ| ≤ δ) :=
    profile_dist_sq_le_of_pointwise_bound (n := n) (k := δ / 2) one_pos le_rfl fun m μ hμ => by simpa using hfg m μ hμ
  linarith [hg fun m μ hμ => (h m μ hμ).1, hg fun m μ hμ => (h m μ hμ).2]

theorem sum_dist_pairDigit_conv_le {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w))
    (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w)) (ha' : ∀ w, IsBoundedDecreasingDigitProfile n (a' w)) (hc' : ∀ w, IsBoundedDecreasingDigitProfile n (c' w))
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hExtensionProperty : ∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (projectiveDigitPair S n (a w) (c w) E₁ E₂ w ⊞₂ y) (projectiveDigitPair S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (logDigitMeasure p).real Set.univ) * δ) := by
  simpa using Finset.sum_le_sum (s := N) fun w _ => (dist_box_same_right_le _ _ y).trans
    (dist_pair_le S (ha w) (hc w) (ha' w) (hc' w) hE w hδ (hExtensionProperty w))

open FourierProfileStability in
theorem combined_abs_sub_le {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p)
    (h : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(scaledDiagonalScore N (a₁ - c₁) m μ : ℝ) - scaledDiagonalScore N (a₂ - c₂) m μ| ≤ 2 * N.card * δ ∧
      |(upperFourierDigitProfile N a₁ c₁ m μ : ℝ) - upperFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ ∧
      |(lowerFourierDigitProfile N a₁ c₁ m μ : ℝ) - lowerFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ := by
  have hg : |(scaledDiagonalScore N (a₁ - c₁) m μ : ℝ) - scaledDiagonalScore N (a₂ - c₂) m μ| ≤ 2 * N.card * δ := by
    refine (abs_scaled_diagonal_sub_le_sum_abs _ _ m μ).trans ((Finset.sum_le_card_nsmul _ _ (2 * δ) fun v _ => ?_).trans_eq (by ring))
    simpa [two_mul] using
      (abs_nnreal_tsub_sub_le (a₂ v m μ) (c₂ v m μ) (a₁ v m μ) (c₁ v m μ)).trans (add_le_add (h v).1 (h v).2)
  have hS : |(∑ v ∈ N, ((a₁ v m μ : ℝ) + c₁ v m μ)) - ∑ v ∈ N, ((a₂ v m μ : ℝ) + c₂ v m μ)| ≤ 2 * N.card * δ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * δ) fun v _ => ?_).trans_eq (by ring))
    grind
  simp only [coe_upper_fourier_profile_of_mem m hμ, coe_lower_fourier_profile_of_mem m hμ]
  exact ⟨hg, by grind, by grind⟩

/-- Bounds the distance between combined-profile pair digit filtrations from pointwise profile perturbations. -/
theorem dist_combinedPairDigit_le_of_pointwise (hW : HasExplicitDigitIntervalCriteria) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w)) (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ openDigitInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, IsBoundedDecreasingDigitProfile n (a' w)) (hc' : ∀ w, IsBoundedDecreasingDigitProfile n (c' w))
    (hRatBezout : ∀ w m, ∀ μ ∈ openDigitInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hExtensionProperty : ∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s) (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s) ≤
      √(2 * n * (logDigitMeasure p).real Set.univ) * (2 * N.card * δ) :=
  dist_pair_le S (upper_fourier_profile_bounded_decreasing hW ha hc hac) (lower_fourier_profile_bounded_decreasing hW ha hc hac)
    (upper_fourier_profile_bounded_decreasing hW ha' hc' hRatBezout) (lower_fourier_profile_bounded_decreasing hW ha' hc' hRatBezout) hE s
    (by positivity) fun m μ hμ => (combined_abs_sub_le m hμ fun w => hExtensionProperty w m μ hμ).2



theorem mul_totalValuation_le_conePairing_diag {φ : ℕ → ℝ → ℝ≥0} (hφ : IsBoundedDecreasingDigitProfile n φ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') :
    t * totalValuation p n φ ≤ conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [cone_pairing_smul_left, ← projective_digit_pair_diag_eq_zero_index S hφ hE v,
    paired_assembly_eq_box_of_adapted_basis S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  apply mul_le_mul_of_nonneg_left _ t.2
  have hU := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE
  have hZ := Loc.commonRefinement hZ'.1 hZ'.2.1
  grw [← pairing_sum_le_pairing_box, pairing_joint_partition_eq_valuation S hφ hU.joint_uniform_fst hZ']
  rw [cone_pairing_comm]
  exact le_add_of_nonneg_right (assembled_pairing_nonneg S hφ hU.snd ((partitionFiltration_fixed_by_stabilizer hZ).fixed_over_finite_digits_of_local hZ))

/-- Proves the projective pairing lower bound for an elementary step profile supported on a narrow interval [lo, hi]. -/
theorem projPairing_elementaryStep_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    m * (t * digitWeightMass p (restrictedIdentityWeight U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  have hL := (ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE).joint_uniform_fst
  have hScale := assemble_prime_power_smul S PrimePowerMidpoints.bounded_unit_prefix_profile t hL
  rw [PrimePowerMidpoints.unit_prefix_partition S hW hL,
    show t • buildLocalModel n 1 = buildLocalModel n (fun _ => t) by
      ext i μ
      by_cases hi : i < n <;> simp [buildLocalModel, hi]] at hScale
  rw [(partition_joint_eq_box_of_indep hZ').1, smul_box_distrib, ← hScale]
  have hb := CompletedFamilyFiltration.slope_pairing_add_le_box (normalizedStepFourierKernel S n N U m E₁ E₂) (primePointEmbedding (K := PrimeFieldClosure p) p v)
    (assemblePrimePowerDigitFiltration S n (buildLocalModel n fun _ => t) L) (t • kernelPartitionFiltration W Z')
  have hpos := (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
    ShiftedStepKernelBounds.partition_pairing_projective_nonneg S hZ'.2.1 t
      (ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile hU hUI (by omega))
      (ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile hU hUI hm.le) hE w)).trans
    (mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (t • kernelPartitionFiltration W Z'))
  have hpb := slope_ge_band_weight_lower_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by simp_all) (fun _ _ => min_le_left _ _)
  have hmass : digitWeightPairing p (restrictToDigitInterval p fun _ => t) (restrictedIdentityWeight U) =
      t * digitWeightMass p (restrictedIdentityWeight U) := by
    rw [digitWeightPairing, digitWeightMass, ← integral_const_mul]
    congr 1 with μ
    by_cases hμ : μ ∈ U
    · simp [restrictToDigitInterval, Set.indicator_of_mem (hUI hμ)]
    · simp [restrictedIdentityWeight, hμ]
  rw [hmass] at hpb
  linarith


private theorem integrable_scaledDiagonalScore {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Integrable (fun μ => (restrictToDigitInterval p (scaledDiagonalScore N d m) μ : ℝ)) (logDigitMeasure p) := by
  simp only [restrictToDigitInterval, NNReal.coe_indicator]
  refine (integrable_indicator_iff measurable_set_digit_interval).2
    (FourierProfileStability.integrable_weighted_tail_of_eventually_le (p := p) ?_ (N.card * p) ?_)
  · unfold scaledDiagonalScore
    fun_prop
  intro μ hμ
  rw [NNReal.abs_eq]
  rw [scaledDiagonalScore, Real.coe_toNNReal', ← nsmul_eq_mul, ← Finset.sum_const]
  refine max_le ((sub_le_self _ (by linarith [hμ.1])).trans (Finset.sum_le_sum fun w _ => ?_)) (by positivity)
  linarith [min_le_left (d w m μ : ℝ) μ, min_le_right (d w m μ : ℝ) μ, hμ.2]

private theorem sum_pairing_le_of_pointwise {f g : ℕ → ℝ → ℝ≥0} {w : ℝ → ℝ≥0}
    (hg : ∀ m, Integrable (fun μ => (ShuktaAnalysis.restrictToDigitInterval p (g m) μ : ℝ)) (logDigitMeasure p))
    (hw : Measurable w) {B D : ℝ} (hB : ∀ μ, (w μ : ℝ) ≤ B) (hD : 0 ≤ D)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, (f m μ : ℝ) ≤ g m μ + D) :
    ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f m)) w ≤
      (∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (g m)) w) +
        n * (D * B * (logDigitMeasure p).real Set.univ) := by
  conv =>
    rhs
    arg 2
    rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hi := (hg m).mul_bdd hw.coe_nnreal_real.aestronglyMeasurable (.of_forall fun μ => by simpa using hB μ)
  unfold digitWeightPairing
  rw [mul_comm (D * B), ← smul_eq_mul, ← integral_const, ← integral_add hi (integrable_const _)]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity) (hi.add (integrable_const _)) (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]
    calc _ ≤ ((g m μ : ℝ) + D) * w μ := mul_le_mul_of_nonneg_right (h m μ hμ) (w μ).2
      _ ≤ _ := by rw [add_mul]; gcongr; exact hB μ
  · simp [ShuktaAnalysis.restrictToDigitInterval, hμ, mul_nonneg hD ((w μ).2.trans (hB μ))]

section PiecewiseExcessIntegrals

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

private theorem restrict_eq_of_eqOn {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, f μ = g μ)
    (hg : ∀ μ ∉ openDigitInterval p, g μ = 0) :
    ShuktaAnalysis.restrictToDigitInterval p f = g :=
  (Set.indicator_congr h).trans (Set.indicator_eq_self.2 fun μ hμ => by_contra fun h => hμ (hg μ h))

private theorem restrict_eq_smul_cell (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ openDigitInterval p, c * cellWeightedDigitProfile U γ m μ = g μ) :
    ShuktaAnalysis.restrictToDigitInterval p g = c • cellWeightedDigitProfile U γ m :=
  restrict_eq_of_eqOn (fun μ hμ => (hg μ hμ).symm) fun μ hμ => by
    simp [PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ m (fun i h => hμ (hUI i h))]

open ProjectiveProfileDecomposition in
private theorem pairing_cellWeighted (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i))) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {w : ℝ → ℝ≥0} (hw : IsDigitWeight p w) :
    digitWeightPairing p (c • cellWeightedDigitProfile U γ m) w =
      c * ∑ i, (γ m i : ℝ) * digitWeightPairing p (restrictedIdentityWeight (U i)) w := by
  rw [digit_weight_pairing_symm, digit_weight_pairing_smul_right,
    show cellWeightedDigitProfile U γ m = ∑ i, γ m i • restrictedIdentityWeight (U i) by ext μ; simp [cellWeightedDigitProfile]]
  rw [digitWeightPairing_sum_smul _ _ _ (fun i _ => hU i) hw]
  simp only [digit_weight_pairing_symm w]

/-- Expresses the total valuation of a reconstructed profile as the residual valuation plus weighted excess integrals. -/
theorem totalValuation_eq_residual_add_weighted (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i))) (hUI : ∀ i, U i ⊆ openDigitInterval p)
    (γ : ℕ → ι → ℝ≥0) {φ : ℕ → ℝ → ℝ≥0} (hφ : IsBoundedDecreasingDigitProfile n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ openDigitInterval p, profileWithDigitWeightTail n U γ φ m μ + e * cellWeightedDigitProfile U γ m μ = C m μ) :
    totalValuation p n C = totalValuation p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
  have hI m : Integrable (fun μ => (cellWeightedDigitProfile U γ m μ : ℝ)) (logDigitMeasure p) :=
    by simpa only [cellWeightedDigitProfile, NNReal.coe_sum, NNReal.coe_mul] using
      integrable_finsetSum Finset.univ fun i _ => (integrable_digit_weight (hU i)).const_mul (γ m i : ℝ)
  have hj (j : ℕ) : digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (C j)) = digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), digitWeightMass p (cellWeightedDigitProfile U γ m) + e * digitWeightMass p (cellWeightedDigitProfile U γ j) := by
    have he : ShuktaAnalysis.restrictToDigitInterval p (C j) = ShuktaAnalysis.restrictToDigitInterval p (φ j) +
        ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U γ m + e • cellWeightedDigitProfile U γ j := by
      apply restrict_eq_of_eqOn
      · intro μ hμ
        simpa [ShuktaAnalysis.restrictToDigitInterval, hμ, profileWithDigitWeightTail, Finset.sum_apply] using (hC j μ hμ).symm
      · intro μ hμ
        simp [ShuktaAnalysis.restrictToDigitInterval, hμ, Finset.sum_apply,
          PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ _ (fun i h => hμ (hUI i h))]
    have hφI := integrable_digit_weight (is_small_bias_of_profile_slice (p := p) hφ j).1
    have hTail := integrable_finsetSum ((Finset.range n).filter (j < ·)) fun m _ => hI m
    simp only [he, digitWeightMass, Pi.add_apply, Finset.sum_apply, NNReal.coe_add, NNReal.coe_sum,
      Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    erw [integral_add (hφI.add hTail) ((hI j).const_mul _), integral_add' hφI hTail,
      integral_finsetSum _ fun m _ => hI m, integral_const_mul]
  simp only [Cone.totalValuation, hj, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := Finset.range)]
  · simp
    ring
  grind

end PiecewiseExcessIntegrals
def restrictedProfileDiffSum (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N (a - c) m))

/-- Proves a uniform O(δ) projective pairing lower bound across all narrow piecewise approximations of a digit-profile family. -/
theorem exists_const_projPairing_approx_lower (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w)) (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ openDigitInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = openDigitInterval p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, IsBoundedDecreasingDigitProfile n (a' w) ∧ IsBoundedDecreasingDigitProfile n (c' w)) →
      (∀ w m, ∀ μ ∈ openDigitInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → IsBoundedDecreasingDigitProfile n φ →
      (∀ m, ∀ μ ∈ openDigitInterval p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U γ m μ = scaledDiagonalScore N (a' - c') m μ ∧
        profileWithDigitWeightTail n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ m μ = lowerFourierDigitProfile N a' c' m μ) →
      t * totalValuation p n (lowerFourierDigitProfile N a c) +
          ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N (a - c) m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) +
          N.card * t * conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ - 3 * t * restrictedProfileDiffSum p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂) +
          conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with hkDef
  set Λ : ℝ := (logDigitMeasure p).real Set.univ
  set G : ℝ := restrictedProfileDiffSum p n N a c with hG
  have hk3 : (3 : ℝ) ≤ k := by simp_all
  have hΛ : 0 ≤ Λ := measureReal_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.2
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), fun δ hδ hδ1 ι _ U a' c' γ φ hMeasurableCells _ hUc hNarrowParts hst hRatBezout hExtensionProperty _ hφ hrel => ?_⟩
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => hUc ▸ Set.subset_iUnion U i
  have hU i := DigitProfileExtraction.is_digit_weight_of_measurable_subset (hMeasurableCells i) (hUI i)
  choose lo hlo0 hlo using hNarrowParts
  have ha' := fun w => (hst w).1
  have hc' := fun w => (hst w).2
  set e : ℝ := k⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hek : e * k = 1 := by grind
  have h3e : 3 * e ≤ 1 := by nlinarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp_all
  have h2e : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    simp_all
  set hi : ι → ℝ := fun i => (1 + δ) * lo i
  set ℓ : ι → ℝ := fun i => digitWeightMass p (restrictedIdentityWeight (U i)) with hℓ
  set sp : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with hsp
  have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ sp i ∧ sp i ≤ t := by simp_all
  have hhi0 : ∀ i, 0 ≤ hi i := fun i => by nlinarith [hlo0 i]
  have hρ i : 1 - lo i / hi i ≤ δ := by
    have h := hlo0 i
    rw [sub_le_comm, le_div_iff₀ (by dsimp [hi]; positivity)]
    dsimp [hi]
    nlinarith [mul_nonneg (sq_nonneg δ) (hlo0 i).le]
  set x : W.M.F := t • kernelPartitionFiltration W (commonRefinement L Z') with hx
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  let b (q : ℕ × ι) : ℝ := (γ q.1 q.2 : ℝ) * ℓ q.2
  have hb0 q : 0 ≤ b q := mul_nonneg (γ q.1 q.2).2 (hℓ0 q.2)
  have hStepSumLower := Finset.sum_le_sum fun q (hq : q ∈ Q) => show
      t * (q.1 * b q) + (1 - 3 * e) * (sp q.2 * b q) - t * (2 * n + 1) * δ * b q ≤
        (γ q.1 q.2 : ℝ) * CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) x (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂) by
    have hm : q.1 < n := by simp_all
    have hm' : (q.1 : ℝ) ≤ n := by exact_mod_cast hm.le
    obtain ⟨hsp0, hspt⟩ := hti q.2
    have hmass := hℓ0 q.2
    have hb : sp q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := by
      calc _ ≤ sp q.2 * ℓ q.2 * ((2 * q.1 + 1) * δ) := by gcongr; exact hρ q.2
        _ ≤ _ := by gcongr
    dsimp [b]
    linarith [mul_le_mul_of_nonneg_left (projPairing_elementaryStep_lower_bound S (N := N) hW (hMeasurableCells q.2) (hUI q.2) (hlo0 q.2) (hhi0 q.2) (hlo q.2) hm hk hE statusFlagWeight hF t hZ') (NNReal.coe_nonneg (γ q.1 q.2)), mul_le_mul_of_nonneg_left hb (NNReal.coe_nonneg (γ q.1 q.2))]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hStepSumLower
  set St : ℝ := ∑ q ∈ Q, sp q.2 * b q with hSt
  have hWeightedSum (f : ℕ → ℝ) :
      (∑ q ∈ Q, f q.1 * b q) = ∑ m ∈ Finset.range n, f m * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
    rw [hQ, Finset.sum_product]
    simp only [b, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => congrArg (f m * ·) ?_
    simpa [digitWeightPairing, digitWeightMass, hℓ] using (pairing_cellWeighted hU γ m 1 (w := 1) (IsDigitWeight.const 1)).symm
  have hSum := hWeightedSum fun _ => 1
  simp only [one_mul] at hSum
  rw [hWeightedSum Nat.cast, hSum] at hStepSumLower
  set H : ℝ := ∑ m ∈ Finset.range n, (m : ℝ) * digitWeightMass p (cellWeightedDigitProfile U γ m)
  set S0 : ℝ := ∑ m ∈ Finset.range n, digitWeightMass p (cellWeightedDigitProfile U γ m) with hS0
  have hS00 : 0 ≤ S0 := by
    rw [← hSum]
    exact Finset.sum_nonneg fun q _ => hb0 q
  have hStS0 : St ≤ t * S0 := by
    rw [hSt, ← hSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hti q.2).2 (hb0 q)
  have hLowerTotalValEq : totalValuation p n (lowerFourierDigitProfile N a' c') = totalValuation p n φ + H + e * S0 := by
    rw [totalValuation_eq_residual_add_weighted hU hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := lowerFourierDigitProfile N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, H, hS0]
    ring
  have hG' : restrictedProfileDiffSum p n N a' c' = (1 - 2 * e) * S0 := by
    rw [hS0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [restrict_eq_smul_cell hUI γ m _ fun μ hμ => (hrel m μ hμ).1, ← hcR]
    simp [digitWeightMass, integral_const_mul, NNReal.coe_mul]
  set w := restrictToDigitInterval p fun μ => min t μ.toNNReal
  have hwm : Measurable w := (measurable_const.min measurable_real_toNNReal).indicator measurable_set_digit_interval
  have hwt μ : (w μ : ℝ) ≤ t := NNReal.coe_le_coe.2 ((Set.indicator_le_self (openDigitInterval p) _ μ).trans (min_le_left _ _))
  have hw : IsDigitWeight p w := ⟨hwm, ⟨t, by rintro _ ⟨μ, -, rfl⟩; exact_mod_cast hwt μ⟩⟩
  have hCell (i : ι) : digitWeightPairing p (restrictedIdentityWeight (U i)) w ≤ sp i * ℓ i := by
    rw [hℓ]
    unfold digitWeightPairing digitWeightMass
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun μ => by positivity) ((integrable_digit_weight (hU i)).const_mul _)
      (.of_forall fun μ => ?_)
    by_cases hμ : μ ∈ U i
    · have hm : (w μ : ℝ) ≤ sp i := by
        simpa only [w, sp, restrictToDigitInterval, Set.indicator_of_mem (hUI i hμ), NNReal.coe_le_coe] using
          min_le_min_left t (Real.toNNReal_le_toNNReal (hlo i hμ).2)
      change (restrictedIdentityWeight (U i) μ : ℝ) * (w μ : ℝ) ≤ sp i * (restrictedIdentityWeight (U i) μ : ℝ)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hm (restrictedIdentityWeight (U i) μ).2
    · simp [restrictedIdentityWeight, hμ]
  have hPairingSumUpper : ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N (a' - c') m)) w ≤
      (1 - 2 * e) * St := by
    rw [hSt, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [restrict_eq_smul_cell hUI γ m _ fun μ hμ => (hrel m μ hμ).1, pairing_cellWeighted hU γ m _ hw, hcR]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by linarith)
    change _ ≤ sp i * ((γ m i : ℝ) * ℓ i)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hCell i) (γ m i).2
  set D := 2 * k * δ
  set D' := n * (D * Λ) with hD'
  have hD : 0 ≤ D := by positivity
  have hgm {a₁ c₁} (ha₁ : ∀ w, IsBoundedDecreasingDigitProfile n (a₁ w))
      (hc₁ : ∀ w, IsBoundedDecreasingDigitProfile n (c₁ w)) m :=
    integrable_scaledDiagonalScore (N := N) (d := a₁ - c₁) m fun v => ((ha₁ v).1 m).sub ((hc₁ v).1 m)
  have hAbs m μ (hμ : μ ∈ openDigitInterval p) :=
    combined_abs_sub_le (N := N) m hμ fun v => hExtensionProperty v m μ hμ
  have hLowerProfileValLe : totalValuation p n (lowerFourierDigitProfile N a c) ≤ totalValuation p n (lowerFourierDigitProfile N a' c') + D' := by
    simpa [Cone.totalValuation, digitWeightMass, digitWeightPairing, hD'] using
      sum_pairing_le_of_pointwise (n := n) (w := 1) (f := lowerFourierDigitProfile N a c)
        (fun m => integrable_digit_weight (is_small_bias_of_profile_slice (p := p) (lower_fourier_profile_bounded_decreasing hW ha' hc' hRatBezout) m).1)
        measurable_const (B := 1) (fun _ => le_rfl) hD fun m μ hμ =>
          sub_le_iff_le_add'.mp (abs_le.mp (hAbs m μ hμ).2.2).2
  have hDiffMinPairingLe := sum_pairing_le_of_pointwise (n := n) (w := w) (f := scaledDiagonalScore N (a - c))
    (hgm ha' hc') hwm hwt hD fun m μ hμ => sub_le_iff_le_add'.mp (abs_le.mp (hAbs m μ hμ).1).2
  have hApproxGapLe : restrictedProfileDiffSum p n N a' c' ≤ G + D' := by
    simpa [restrictedProfileDiffSum, hG, digitWeightPairing, digitWeightMass, hD'] using
      sum_pairing_le_of_pointwise (n := n) (w := 1) (f := scaledDiagonalScore N (a' - c'))
        (hgm ha hc) measurable_const (B := 1) (fun _ => le_rfl) hD fun m μ hμ => by
          have := (abs_le.mp (hAbs m μ hμ).1).1
          linarith only [this]
  have hPhiPairingLower := mul_totalValuation_le_conePairing_diag S hφ hE hF t hZ'
  have hy : conePairing x ((N.card : ℝ≥0) • y₀) = k * t * conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ := by
    simp [hx, cone_pairing_smul_smul, hkDef, mul_comm]
  have hMargin : e * S0 ≤ G / (k - 2) + D' := by
    rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]
    linarith [congrArg (· * S0) hek, mul_nonneg (by positivity : 0 ≤ D') (show 0 ≤ k - 3 by linarith)]
  have hS0Upper : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have : D' ≤ 2 * k * n * Λ := by
      rw [hD']
      linarith [mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 2 * k * n * Λ)]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * e) hS00]
  have hError := mul_le_mul_of_nonneg_left hS0Upper (by positivity : (0 : ℝ) ≤ t * (2 * n + 1) * δ)
  have hA1 := mul_le_mul_of_nonneg_left hLowerProfileValLe ht0
  rw [hLowerTotalValEq] at hA1
  rw [div_eq_mul_inv] at hMargin ⊢
  linarith [mul_le_mul_of_nonneg_left hMargin (show (0 : ℝ) ≤ 3 * t by positivity),
    mul_le_mul_of_nonneg_left hStS0 he0, mul_nonneg (mul_nonneg ht0 he0) hS00]


end ShuktaAnalysis.ProjectiveDerivativeLowerBound
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]



namespace ScaleParamBounds


end ScaleParamBounds



end ShuktaAnalysis
end
end
end
