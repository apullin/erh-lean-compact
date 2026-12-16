module

public import Amplification.Lifts.ShiftedStepProfiles
public import DigitFiltration.Fourier.ShiftEnergy
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Probability.StabilizerGeometry
public import ShuktaDegree.Nodes.FiniteJetProfilesPart4
public import DigitFiltration.Fourier.ShearedFamilyEstimates
import Amplification.Windows.InterpolationScales
import DigitFiltration.Profiles.LogarithmicPairings
import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Fourier.PartitionedKernels
public import DigitFiltration.Fourier.PiecewiseDecomposition
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Fourier.StepRemoval
public import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Lifts.FiniteComparisonFrames
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Assembly.FlatDigitBoxes

/-! Transfers energy and distance estimates to projective pairing and derivative lower bounds with explicit interpolation and entropy errors. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations


/-- Accumulates the total error budget for global projective convolution lower bounds across k nodes. -/
def globalProjectiveErrorTerm (exclSet T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  projectiveFanoErrorTerm exclSet T τ card k + 100 * k ^ 2 * (e₁ + 3) * exclSet * T + 10 * exclSet ^ 2 * T + 1

/-- Computes the integer rank-cutoff parameter ⌈M² T²⌉₊ for finitely generated filtration approximations. -/
def filtrationRankCutoff (exclSet T : ℝ) : ℕ := ⌈exclSet ^ 2 * T ^ 2⌉₊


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

theorem profileL2Sq_le_univ_of_pointwise {a₁ a₂ : ℕ → ℝ → ℝ≥0} {δ : ℝ} (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    submoduleDimensionGap p n a₁ a₂ ≤ n * δ ^ 2 * (logDigitMeasure p).real Set.univ := by
  have := ProjectorDecomposition.log_digit_measure_finite (p := p)
  unfold submoduleDimensionGap digitWeightDistSq
  refine (Finset.sum_le_sum fun i _ => integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_const (δ ^ 2)) (.of_forall fun μ => ?_)).trans_eq ?_
  · by_cases hμ : μ ∈ openDigitInterval p
    · simpa [ShuktaAnalysis.restrictToDigitInterval, hμ, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
    · simp [ShuktaAnalysis.restrictToDigitInterval, hμ, sq_nonneg]
  · rw [Finset.sum_const, Finset.card_range, integral_const, smul_eq_mul, nsmul_eq_mul]; ring

open ShuktaAnalysis.Cone.PartitionedFourierApproximation in
theorem dist_pair_le {a₁ c₁ a₂ c₂ : ℕ → ℝ → ℝ≥0} (ha₁ : IsBoundedDecreasingDigitProfile n a₁) (hc₁ : IsBoundedDecreasingDigitProfile n c₁)
    (ha₂ : IsBoundedDecreasingDigitProfile n a₂) (hc₂ : IsBoundedDecreasingDigitProfile n c₂) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (s : OnePoint (ZMod p)) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ ∧ |(c₁ m μ : ℝ) - c₂ m μ| ≤ δ) :
    dist (projectiveDigitPair S n a₁ c₁ E₁ E₂ s) (projectiveDigitPair S n a₂ c₂ E₁ E₂ s) ≤ √(2 * n * (logDigitMeasure p).real Set.univ) * δ := by
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul' _ (sq_nonneg δ)]
  apply Real.le_sqrt_of_sq_le
  rw [projective_assembly_dist_sq S ha₁ hc₁ ha₂ hc₂ hE s]
  linarith [profileL2Sq_le_univ_of_pointwise (n := n) fun m μ hμ => (h m μ hμ).1, profileL2Sq_le_univ_of_pointwise (n := n) fun m μ hμ => (h m μ hμ).2]

theorem sum_dist_pairDigit_conv_le {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w))
    (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w)) (ha' : ∀ w, IsBoundedDecreasingDigitProfile n (a' w)) (hc' : ∀ w, IsBoundedDecreasingDigitProfile n (c' w))
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hExtensionProperty : ∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (projectiveDigitPair S n (a w) (c w) E₁ E₂ w ⊞₂ y) (projectiveDigitPair S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (logDigitMeasure p).real Set.univ) * δ) := by
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (logDigitMeasure p).real Set.univ) * δ := Finset.sum_le_sum fun w _ => (MetricCone.dist_box_le_sum_dist _ _ _ _).trans
        (by rw [dist_self, add_zero]; exact dist_pair_le S (ha w) (hc w) (ha' w) (hc' w) hE w hδ (hExtensionProperty w))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem abs_coe_tsub_sub_coe_tsub_le (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [sub_sub_sub_comm]; exact abs_sub _ _)

theorem combined_abs_sub_le {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (h : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(scaledDiagonalScore N (a₁ - c₁) m μ : ℝ) - scaledDiagonalScore N (a₂ - c₂) m μ| ≤ 2 * N.card * δ ∧
      |(upperFourierDigitProfile N a₁ c₁ m μ : ℝ) - upperFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ ∧
      |(lowerFourierDigitProfile N a₁ c₁ m μ : ℝ) - lowerFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h OnePoint.infty).1
  have hg : |(scaledDiagonalScore N (a₁ - c₁) m μ : ℝ) - scaledDiagonalScore N (a₂ - c₂) m μ| ≤ 2 * N.card * δ := by
    refine (abs_scaled_diagonal_sub_le_sum_abs _ _ m μ).trans ((Finset.sum_le_card_nsmul _ _ (2 * δ) fun v _ => ?_).trans_eq (by rw [nsmul_eq_mul]; ring))
    simp only [Pi.sub_apply]
    linarith [abs_coe_tsub_sub_coe_tsub_le (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ), (h v).1, (h v).2]
  have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤ 2 * N.card * δ := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * δ) fun v _ => ?_).trans_eq (by rw [nsmul_eq_mul]; ring))
    rw [add_sub_add_comm]; exact (abs_add_le _ _).trans (by linarith [(h v).1, (h v).2])
  refine ⟨hg, ?_⟩
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [upperFourierDigitProfile, lowerFourierDigitProfile, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_add,
      NNReal.coe_ofNat]
    have := abs_coe_tsub_sub_coe_tsub_le (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (scaledDiagonalScore N (a₁ - c₁) m μ) (∑ v ∈ N, (a₂ v m μ + c₂ v m μ))
      (scaledDiagonalScore N (a₂ - c₂) m μ)
    obtain ⟨h1, h2⟩ := abs_le.1 hS
    obtain ⟨h3, h4⟩ := abs_le.1 hg
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [upperFourierDigitProfile, lowerFourierDigitProfile, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_self,
      abs_zero]
    constructor <;> positivity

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
    (by positivity) fun m μ hμ => (combined_abs_sub_le m μ fun w => hExtensionProperty w m μ hμ).2



theorem integrable_logDigitMeasure_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (logDigitMeasure p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem integrable_restrictToDigitInterval {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (ShuktaAnalysis.restrictToDigitInterval p f μ : ℝ)) (logDigitMeasure p) := by
  refine integrable_logDigitMeasure_of_abs_le (p := p) (measurable_coe_nnreal_real.comp (hf.indicator measurable_set_digit_interval)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ]

theorem measurable_linearStepWeight {U : Set ℝ} (hU : MeasurableSet U) : Measurable (restrictedIdentityWeight U) :=
  measurable_real_toNNReal.indicator hU

theorem set_digit_weight_le_prime (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) (μ : ℝ) : (restrictedIdentityWeight U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [(hUI hμ).1] : (0 : ℝ) ≤ μ)]
    exact (hUI hμ).2.le
  · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]

theorem integrable_linearStepWeight (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    Integrable (fun μ => (restrictedIdentityWeight U μ : ℝ)) (logDigitMeasure p) :=
  integrable_logDigitMeasure_of_abs_le (p := p) (measurable_coe_nnreal_real.comp (measurable_linearStepWeight hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact set_digit_weight_le_prime hW hUI μ

omit [Fact p.Prime] in
theorem linearStepWeight_eq_zero_of_not_mem {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) {μ : ℝ} (hμ : μ ∉ openDigitInterval p) : restrictedIdentityWeight U μ = 0 :=
  Set.indicator_of_notMem (fun h => hμ (hUI h)) _


theorem uniform_node_frame_of_uniform_pair {L₁ L₂ : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L₁ L₂) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    IsLocallyUniform (commonRefinement L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem bounded_decreasing_step_profile {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩ <;> unfold buildLocalModel <;> split_ifs <;>
    first | omega | exact measurable_const | simp_all

/-- The pairing estimate gives a lower bound for the projective derivative. -/
theorem projective_deriv_lower_of_pairing_bound {L₁ : DigitSampleSpace → ZMod (p ^ n)} (hW : HasExplicitDigitIntervalCriteria) (hL : IsLocallyUniform L₁) (t : ℝ≥0) :
    t • kernelPartitionFiltration W L₁ = assemblePrimePowerDigitFiltration S n (buildLocalModel n fun _ => t) L₁ := by
  have h1 := assemble_unit_prefix_eq_partition S hW (le_refl n) hL
  rw [show reducedSubspaceHom p n ∘ L₁ = L₁ by funext ω; simp [reducedSubspaceHom]] at h1
  have hs := assemble_prime_power_smul S (bounded_decreasing_step_profile (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • buildLocalModel n (fun _ => (1 : ℝ≥0)) = buildLocalModel n (fun _ => t) := by
    funext i μ
    simp only [buildLocalModel, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem mul_totalValuation_le_conePairing_diag {φ : ℕ → ℝ → ℝ≥0} (hφ : IsBoundedDecreasingDigitProfile n φ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') :
    t * totalValuation p n φ ≤ conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← projective_digit_pair_diag_eq_zero_index S hφ hE v, paired_assembly_eq_box_of_adapted_basis S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have hJointUniform := uniform_node_frame_of_uniform_pair hF hE
  have h1 := pairing_sum_le_pairing_box (t • kernelPartitionFiltration W (commonRefinement L Z')) (assemblePrimePowerDigitFiltration S n φ L) (assemblePrimePowerDigitFiltration S n φ L')
  rw [cone_pairing_smul_left, cone_pairing_smul_left, pairing_joint_partition_eq_valuation S hφ hJointUniform.joint_uniform_fst hZ'] at h1
  have h2 := assembled_pairing_nonneg S hφ hJointUniform.snd ((partitionFiltration_fixed_by_stabilizer (Loc.commonRefinement hZ'.1 hZ'.2.1)).fixed_over_finite_digits_of_local (Loc.commonRefinement hZ'.1 hZ'.2.1))
  rw [cone_pairing_comm] at h2
  linarith [mul_nonneg (NNReal.coe_nonneg t) h2]

theorem digitWeightPairing_const_linearStep {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) (t : ℝ≥0) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun _ => t) (restrictedIdentityWeight U) = t * digitWeightMass p (restrictedIdentityWeight U) := by
  unfold digitWeightPairing digitWeightMass
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [ShuktaAnalysis.restrictToDigitInterval, restrictedIdentityWeight, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]

theorem conePairing_smul_part_pairDigit_nonneg {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ conePairing (t • kernelPartitionFiltration W Z') (projectiveDigitPair S n b e E₁ E₂ w) := by
  have hl := (Shukta.DigitFiltrations.projective_pair_uniform_and_equivalent (p := p) hE w).1
  have hu : IsFixedOverFiniteDigits (kernelPartitionFiltration W Z') := (partitionFiltration_fixed_by_stabilizer hZ').fixed_over_finite_digits_of_local hZ'
  have h1 := pairing_sum_le_pairing_box (t • kernelPartitionFiltration W Z') (assemblePrimePowerDigitFiltration S n b (projectiveLinearDigit E₁ E₂ w)) (assemblePrimePowerDigitFiltration S n e (projectiveComplementDigit E₁ E₂ w))
  have h2 := assembled_pairing_nonneg S hb hl.joint_uniform_fst hu
  have h3 := assembled_pairing_nonneg S he hl.snd hu
  rw [cone_pairing_comm] at h2 h3
  rw [cone_pairing_smul_left, cone_pairing_smul_left] at h1
  exact (add_nonneg (mul_nonneg t.2 h2) (mul_nonneg t.2 h3)).trans h1

/-- Proves the projective pairing lower bound for an elementary step profile supported on a narrow interval [lo, hi]. -/
theorem projPairing_elementaryStep_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    m * (t * digitWeightMass p (restrictedIdentityWeight U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  have hJointUniform := uniform_node_frame_of_uniform_pair hF hE
  rw [(partition_joint_eq_box_of_indep hZ').1, smul_box_distrib, projective_deriv_lower_of_pairing_bound S hW hJointUniform.joint_uniform_fst t]
  have hb := CompletedFamilyFiltration.slope_pairing_add_le_box (normalizedStepFourierKernel S n N U m E₁ E₂) (primePointEmbedding (K := PrimeFieldClosure p) p v)
    (assemblePrimePowerDigitFiltration S n (buildLocalModel n fun _ => t) L) (t • kernelPartitionFiltration W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, restrictedIdentityWeight U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hSetContainedInBand hμ).2
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]⟩
  have hg := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (t • kernelPartitionFiltration W Z')
  have hpos := (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => conePairing_smul_part_pairDigit_nonneg S hZ'.2.1 t
    (bounded_decreasing_step_profile (measurable_linearStepWeight hU) hgb (by omega)) (bounded_decreasing_step_profile (measurable_linearStepWeight hU) hgb (by omega)) hE w)).trans hg
  have hpb := slope_ge_band_weight_lower_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [digitWeightPairing_const_linearStep hUI] at hpb
  linarith


theorem measurable_excessProfile {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (scaledDiagonalScore N d m) := by
  unfold scaledDiagonalScore
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

theorem excessProfile_le_card_mul_prime (hW : HasExplicitDigitIntervalCriteria) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ openDigitInterval p) : (scaledDiagonalScore N d m μ : ℝ) ≤ N.card * p := by
  unfold scaledDiagonalScore
  rw [Real.coe_toNNReal', ← nsmul_eq_mul, ← Finset.sum_const]
  refine max_le ((sub_le_self _ (by linarith [hμ.1])).trans (Finset.sum_le_sum fun w _ => ?_)) (by positivity)
  linarith [min_le_left (d w m μ : ℝ) μ, min_le_right (d w m μ : ℝ) μ, hμ.2]

theorem digitWeightIntegral_le_add_of_pointwise {f g : ℝ → ℝ≥0} (hg : Measurable g) {gBound D : ℝ}
    (hGBound : ∀ μ ∈ openDigitInterval p, (g μ : ℝ) ≤ gBound) (hD : 0 ≤ D)
    (h : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) ≤ g μ + D) :
    digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p f) ≤ digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p g) + D * (logDigitMeasure p).real Set.univ := by
  unfold digitWeightMass
  have hi := (integrable_restrictToDigitInterval hg hGBound).add (integrable_const D)
  calc ∫ μ, (ShuktaAnalysis.restrictToDigitInterval p f μ : ℝ) ∂logDigitMeasure p ≤ ∫ μ, ((ShuktaAnalysis.restrictToDigitInterval p g μ : ℝ) + D) ∂logDigitMeasure p := by
        refine integral_mono_of_nonneg (.of_forall fun μ => NNReal.coe_nonneg _) hi (.of_forall fun μ => ?_)
        by_cases hμ : μ ∈ openDigitInterval p
        · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (ShuktaAnalysis.restrictToDigitInterval p g μ : ℝ) ∂logDigitMeasure p + D * (logDigitMeasure p).real Set.univ := by
        rw [integral_add (integrable_restrictToDigitInterval hg hGBound) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem digit_pairing_le_bound_mul_log {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {FourCycleReductionLabel gBound D : ℝ}
    (hCf : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) ≤ FourCycleReductionLabel) (hGBound : ∀ μ ∈ openDigitInterval p, (g μ : ℝ) ≤ gBound) (hD : 0 ≤ D)
    (h : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) ≤
      digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p g) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) + D * t * (logDigitMeasure p).real Set.univ := by
  unfold digitWeightPairing
  have hwb : ∀ μ, (ShuktaAnalysis.restrictToDigitInterval p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, hμ]
  have hCombinedMembership : Measurable fun μ => (ShuktaAnalysis.restrictToDigitInterval p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator measurable_set_digit_interval)
  have hProductEstimate : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ openDigitInterval p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((ShuktaAnalysis.restrictToDigitInterval p F μ * ShuktaAnalysis.restrictToDigitInterval p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (logDigitMeasure p) := by
    intro F hF C hC
    refine integrable_logDigitMeasure_of_abs_le (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator measurable_set_digit_interval)).mul hCombinedMembership
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ]
  have hi := (hProductEstimate hg hGBound).add (integrable_const (D * t))
  calc _ ≤ ∫ μ, (((ShuktaAnalysis.restrictToDigitInterval p g μ * ShuktaAnalysis.restrictToDigitInterval p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂logDigitMeasure p := by
        refine integral_mono (hProductEstimate hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ ShuktaAnalysis.restrictToDigitInterval p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ openDigitInterval p
        · have := hwb μ
          simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ] at this hw0 ⊢
          nlinarith [h μ hμ]
        · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (hProductEstimate hg hGBound) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring

section PiecewiseExcessIntegrals

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem excessStepProfile_eq_zero_of_not_mem (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ openDigitInterval p) :
    cellWeightedDigitProfile U γ m μ = 0 := by
  simp [cellWeightedDigitProfile, linearStepWeight_eq_zero_of_not_mem (hUI _) hμ]

theorem excessStepProfile_int_and_eq_sum (hW : HasExplicitDigitIntervalCriteria) (hMeasurableCells : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (cellWeightedDigitProfile U γ m μ : ℝ)) (logDigitMeasure p) ∧
      digitWeightMass p (cellWeightedDigitProfile U γ m) = ∑ i, (γ m i : ℝ) * digitWeightMass p (restrictedIdentityWeight (U i)) := by
  have he : (fun μ => (cellWeightedDigitProfile U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ) := by
    funext μ; simp [cellWeightedDigitProfile]
  have hI := fun i => (integrable_linearStepWeight hW (hMeasurableCells i) (hUI i)).const_mul (γ m i : ℝ)
  unfold digitWeightMass
  rw [he, integral_finsetSum _ fun i _ => hI i]
  exact ⟨integrable_finsetSum _ fun i _ => hI i, Finset.sum_congr rfl fun i _ => integral_const_mul _ _⟩

theorem sum_tail_sums_eq_weighted_sum (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · simp
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor <;> omega

/-- Expresses the total valuation of a reconstructed profile as the residual valuation plus weighted excess integrals. -/
theorem totalValuation_eq_residual_add_weighted (hW : HasExplicitDigitIntervalCriteria) (hMeasurableCells : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : IsBoundedDecreasingDigitProfile n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ openDigitInterval p, profileWithDigitWeightTail n U γ φ m μ + e * cellWeightedDigitProfile U γ m μ = C m μ) :
    totalValuation p n C = totalValuation p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
  obtain ⟨hReindexingMeasurability, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (C j)) = digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), digitWeightMass p (cellWeightedDigitProfile U γ m) + e * digitWeightMass p (cellWeightedDigitProfile U γ j) := by
    intro j
    have hf : (fun μ => (ShuktaAnalysis.restrictToDigitInterval p (C j) μ : ℝ)) = fun μ => ((ShuktaAnalysis.restrictToDigitInterval p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (cellWeightedDigitProfile U γ m μ : ℝ)) + e * (cellWeightedDigitProfile U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [profileWithDigitWeightTail]
      · simp [ShuktaAnalysis.restrictToDigitInterval, hμ, excessStepProfile_eq_zero_of_not_mem hUI γ _ hμ]
    have hi1 := integrable_restrictToDigitInterval (p := p) (hReindexingMeasurability j) (C := B) fun μ _ => hB j μ
    have hSecondIndexCondition := integrable_finsetSum ((Finset.range n).filter (j < ·)) fun m _ => (excessStepProfile_int_and_eq_sum hW hMeasurableCells hUI γ m).1
    have h3 := (excessStepProfile_int_and_eq_sum hW hMeasurableCells hUI γ j).1.const_mul (e : ℝ)
    unfold digitWeightMass
    rw [hf]
    erw [integral_add (hi1.add hSecondIndexCondition) h3, integral_add' hi1 hSecondIndexCondition,
      integral_finsetSum _ fun m _ => (excessStepProfile_int_and_eq_sum hW hMeasurableCells hUI γ m).1, integral_const_mul]
  unfold ShuktaAnalysis.Cone.totalValuation
  simp only [hj, add_mul, Finset.sum_add_distrib, sum_tail_sums_eq_weighted_sum, ← Finset.mul_sum]
  ring

theorem digitWeightIntegral_eq_mul_excessStep (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ openDigitInterval p, c * cellWeightedDigitProfile U γ m μ = g μ) :
    digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p g) = c * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
  have hf : (fun μ => (ShuktaAnalysis.restrictToDigitInterval p g μ : ℝ)) = fun μ => (c : ℝ) * (cellWeightedDigitProfile U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [ShuktaAnalysis.restrictToDigitInterval, hμ, excessStepProfile_eq_zero_of_not_mem hUI γ _ hμ]
  unfold digitWeightMass
  rw [hf, integral_const_mul]

theorem digitWeightPairing_min_le_piecewise_sum (hW : HasExplicitDigitIntervalCriteria) (hMeasurableCells : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ openDigitInterval p, c * cellWeightedDigitProfile U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (hPartsUpperBound : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p g) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U i)) := by
  set w : ℝ → ℝ := fun μ => (ShuktaAnalysis.restrictToDigitInterval p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have hCombinedMembership : Measurable w :=
    ((measurable_const.min measurable_real_toNNReal).indicator measurable_set_digit_interval).coe_nnreal_real
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => ⟨NNReal.coe_nonneg _, by by_cases hμ : μ ∈ openDigitInterval p <;> simp [hw, ShuktaAnalysis.restrictToDigitInterval, hμ]⟩
  have hf : (fun μ => (ShuktaAnalysis.restrictToDigitInterval p g μ : ℝ) * (ShuktaAnalysis.restrictToDigitInterval p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((restrictedIdentityWeight (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp only [hw, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, ← hg μ hμ, cellWeightedDigitProfile, NNReal.coe_mul, NNReal.coe_sum,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, ShuktaAnalysis.restrictToDigitInterval, hμ, linearStepWeight_eq_zero_of_not_mem (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (restrictedIdentityWeight (U i) μ : ℝ) * w μ) (logDigitMeasure p) := fun i =>
    integrable_logDigitMeasure_of_abs_le (p := p) ((measurable_linearStepWeight (hMeasurableCells i)).coe_nnreal_real.mul hCombinedMembership) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (set_digit_weight_le_prime hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold digitWeightPairing
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold digitWeightMass
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((integrable_linearStepWeight hW (hMeasurableCells i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have hInDigitInterval := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [hInDigitInterval.1]
    simp only [hw, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hInDigitInterval, restrictedIdentityWeight, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    nlinarith [min_le_min_left (t : ℝ) ((hPartsUpperBound i μ hμ).trans (Real.le_coe_toNNReal _))]
  · simp [restrictedIdentityWeight, hμ]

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
  have hk3 : (3 : ℝ) ≤ k := by rw [hkDef]; exact_mod_cast hk
  have hΛ : 0 ≤ Λ := measureReal_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.2
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), fun δ hδ hδ1 ι _ U a' c' γ φ hMeasurableCells _ hUc hNarrowParts hst hRatBezout hExtensionProperty _ hφ hrel => ?_⟩
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo hlo0 hlo using hNarrowParts
  have ha' : ∀ w, IsBoundedDecreasingDigitProfile n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, IsBoundedDecreasingDigitProfile n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hek : e * k = 1 := by rw [he]; field_simp
  have h3e : 3 * e ≤ 1 := by nlinarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [he, hkDef]
  have h2e : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; rw [← hkDef, ← he]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub h2e]; push_cast; rw [← hkDef, ← he]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with hHiDef
  set ℓ : ι → ℝ := fun i => digitWeightMass p (restrictedIdentityWeight (U i)) with hℓ
  set sp : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with hsp
  have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ sp i ∧ sp i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by simp only [hsp, NNReal.coe_min]; exact min_le_left _ _⟩
  have hhi0 : ∀ i, 0 ≤ hi i := fun i => by simp only [hHiDef]; nlinarith [hlo0 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := hlo0 i
    have hq : lo i / hi i = 1 / (1 + δ) := by simp only [hHiDef]; field_simp
    rw [hq, sub_nonneg, div_le_one (by linarith)]
    exact ⟨by linarith, by linarith [show 1 - δ ≤ 1 / (1 + δ) by rw [le_div_iff₀ (by linarith)]; nlinarith]⟩
  set x : W.M.F := t • kernelPartitionFiltration W (commonRefinement L Z') with hx
  have hStepSumLower := Finset.sum_le_sum fun (q : ℕ × ι) (hq : q ∈ Finset.range n ×ˢ Finset.univ) => show
      t * ((γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2)) + (1 - 3 * e) * ((γ q.1 q.2 : ℝ) * sp q.2 * ℓ q.2) - t * (2 * n + 1) * δ * ((γ q.1 q.2 : ℝ) * ℓ q.2) ≤
        (γ q.1 q.2 : ℝ) * CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) x (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂) by
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := projPairing_elementaryStep_lower_bound S (N := N) hW (hMeasurableCells q.2) (hUI q.2) (hlo0 q.2) (hhi0 q.2) (hlo q.2) hm hk hE statusFlagWeight hF t hZ'
    rw [← hkDef, ← he] at h
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : sp q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * ((2 * n + 1) * δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hti q.2).2 (hℓ0 q.2)) (mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith))
        (mul_nonneg (by positivity) (hρ q.2).1) (mul_nonneg ht0 (hℓ0 q.2))
    simp only [hℓ, hsp] at h hb ⊢
    linarith [mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg (γ q.1 q.2)), mul_le_mul_of_nonneg_left hb (NNReal.coe_nonneg (γ q.1 q.2))]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hStepSumLower
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set H : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with hH
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with hS0
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * sp q.2 * ℓ q.2 with hSt
  have hS00 : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (hℓ0 q.2)
  have hStS0 : St ≤ t * S0 := by
    rw [hSt, hS0, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by linarith [mul_le_mul_of_nonneg_right (hti q.2).2 (mul_nonneg (NNReal.coe_nonneg (γ q.1 q.2)) (hℓ0 q.2))]
  have hτ : ∀ m, digitWeightMass p (cellWeightedDigitProfile U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (excessStepProfile_int_and_eq_sum hW hMeasurableCells hUI γ m).2
  have hH' : ∑ m ∈ Finset.range n, (m : ℝ) * digitWeightMass p (cellWeightedDigitProfile U γ m) = H := by
    rw [hH, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS0' : ∑ m ∈ Finset.range n, digitWeightMass p (cellWeightedDigitProfile U γ m) = S0 := by
    rw [hS0, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have hLowerTotalValEq : totalValuation p n (lowerFourierDigitProfile N a' c') = totalValuation p n φ + H + e * S0 := by
    rw [totalValuation_eq_residual_add_weighted hW hMeasurableCells hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := lowerFourierDigitProfile N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hH', hS0']
    ring
  have hG' : restrictedProfileDiffSum p n N a' c' = (1 - 2 * e) * S0 := by
    unfold restrictedProfileDiffSum
    rw [← hS0', Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [digitWeightIntegral_eq_mul_excessStep hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have hPairingSumUpper : ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N (a' - c') m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [hSt, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := digitWeightPairing_min_le_piecewise_sum hW hMeasurableCells hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t fun i μ hμ => (hlo i hμ).2
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with hD'
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have hCP : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hD']; ring
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, IsBoundedDecreasingDigitProfile n (a₁ w)) → (∀ w, IsBoundedDecreasingDigitProfile n (c₁ w)) →
      ∀ m, Measurable (scaledDiagonalScore N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    measurable_excessProfile m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have hLowerProfileValLe : totalValuation p n (lowerFourierDigitProfile N a c) ≤ totalValuation p n (lowerFourierDigitProfile N a' c') + D' := by
    unfold ShuktaAnalysis.Cone.totalValuation
    rw [← hCP, ← Finset.sum_add_distrib]
    obtain ⟨hm2, ⟨B2, hB2⟩, -⟩ := lower_fourier_profile_bounded_decreasing (N := N) hW ha' hc' hRatBezout
    refine Finset.sum_le_sum fun j _ => digitWeightIntegral_le_add_of_pointwise (hm2 j) (fun μ _ => NNReal.coe_le_coe.2 (hB2 j μ)) hD0 fun μ hμ => ?_
    have := (combined_abs_sub_le (N := N) j μ fun w => hExtensionProperty w j μ hμ).2.2
    rw [← hkDef] at this
    linarith [le_abs_self ((lowerFourierDigitProfile N a c j μ : ℝ) - lowerFourierDigitProfile N a' c' j μ)]
  have hDiffMinPairingLe : ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N (a - c) m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N (a' - c') m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) +
        D' * t := by
    rw [← hCP, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := digit_pairing_le_bound_mul_log (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => excessProfile_le_card_mul_prime (N := N) hW _ m hμ)
      (fun μ hμ => excessProfile_le_card_mul_prime (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := (combined_abs_sub_le (N := N) m μ fun w => hExtensionProperty w m μ hμ).1
        rw [← hkDef] at this
        linarith [le_abs_self ((scaledDiagonalScore N (a - c) m μ : ℝ) - scaledDiagonalScore N (a' - c') m μ)]) t
    linarith
  have hApproxGapLe : restrictedProfileDiffSum p n N a' c' ≤ G + D' := by
    rw [hG]
    unfold restrictedProfileDiffSum
    rw [← hCP, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine digitWeightIntegral_le_add_of_pointwise (hgm a c ha hc m) (fun μ hμ => excessProfile_le_card_mul_prime (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := (combined_abs_sub_le (N := N) m μ fun w => hExtensionProperty w m μ hμ).1
    rw [← hkDef] at this
    linarith [neg_abs_le ((scaledDiagonalScore N (a - c) m μ : ℝ) - scaledDiagonalScore N (a' - c') m μ)]
  have hPhiPairingLower := mul_totalValuation_le_conePairing_diag S hφ hE hF t hZ'
  have hy : conePairing x ((N.card : ℝ≥0) • y₀) = k * t * conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ := by
    rw [hx, cone_pairing_smul_smul, NNReal.coe_natCast, ← hkDef]; ring
  have hk2 : 1 ≤ k - 2 := by linarith
  have hPositiveMargin : 3 * t * restrictedProfileDiffSum p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', show 1 - 2 * e = e * (k - 2) by linarith]; field_simp
  have hLocalDivisibility : 3 * t * restrictedProfileDiffSum p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    rw [div_add' _ _ _ (by linarith), div_le_div_iff_of_pos_right (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hApproxGapLe (by positivity : (0 : ℝ) ≤ 3 * t), mul_nonneg (mul_nonneg ht0 (by rw [hD']; positivity : (0 : ℝ) ≤ D')) (by linarith : (0 : ℝ) ≤ k - 3)]
  have hS0Upper : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have : D' ≤ 2 * k * n * Λ := by rw [hD']; linarith [mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 2 * k * n * Λ)]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * e) hS00]
  have hCombinedErrorEstimate : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    linarith [mul_le_mul_of_nonneg_left hS0Upper (by positivity : 0 ≤ t * (2 * n + 1) * δ)]
  have hA1 : t * totalValuation p n (lowerFourierDigitProfile N a c) ≤ t * (totalValuation p n φ + H + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [hLowerProfileValLe, hLowerTotalValEq]) ht0
  rw [← hx] at hPhiPairingLower
  have : t * D' + D' * t + 3 * t * D' = 10 * t * n * k * Λ * δ := by rw [hD']; ring
  linarith [mul_le_mul_of_nonneg_left hStS0 he0, mul_nonneg (mul_nonneg ht0 he0) hS00]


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

/-- Shows that pairwise rebalancing preserves the bounded decreasing digit profile condition on all coordinates. -/
theorem rebalanced_profile_family_is_bounded (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, IsBoundedDecreasingDigitProfile n ((Function.update (Function.update A α (A α - Cone.uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + Cone.uniformDigitTransfer k (A α) (A γ))) β) := by
  set t := Cone.uniformDigitTransfer k (A α) (A γ)
  have G : ∀ m μ, A γ m μ + t m μ + t m μ ≤ A α m μ ∧ A α (m + 1) μ ≤ A γ m μ := by
    intro m μ
    by_cases hμ : 1 < μ ∧ μ < p
    · refine ⟨?_, (hac m μ hμ).2⟩
      simp only [t, Cone.uniformDigitTransfer]
      split_ifs with h
      · simp [h]
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ (zero_le_one.trans hμ.1.le)]
      linarith [((hd m μ hμ).resolve_left h).1, mul_div_assoc (2 : ℝ) μ k]
    · simp [t, Cone.uniformDigitTransfer, not_imp_comm.1 (hsupp _ _ μ) hμ]
  have M : ∀ m, Measurable (t m) := fun m =>
    Measurable.ite (measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)) measurable_const (by fun_prop)
  intro β
  simp only [Function.update_apply]
  obtain ⟨B, hB⟩ := (hA α).2.1
  split_ifs
  · obtain ⟨C, hC⟩ := (hA γ).2.1
    exact ⟨fun m => ((hA γ).1 m).add (M m), ⟨C + B, fun m μ => add_le_add (hC m μ) ((le_add_self.trans (G m μ).1).trans (hB m μ))⟩,
      fun m μ => (le_self_add.trans (G (m + 1) μ).1).trans ((G m μ).2.trans le_self_add),
      fun m hm => by ext; simp [t, Cone.uniformDigitTransfer, (hA _).2.2.2 m hm]⟩
  · exact ⟨fun m => ((hA α).1 m).sub (M m), ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
      fun m μ => tsub_le_self.trans (le_tsub_of_add_le_right ((add_le_add (G m μ).2 le_rfl).trans (le_self_add.trans (G m μ).1))),
      fun m hm => by ext; simp [t, Cone.uniformDigitTransfer, (hA _).2.2.2 m hm]⟩
  · exact hA β

/-- Bounds the scaled L2 distance after transferring mass between two interlaced digit profiles. -/
theorem rebalanced_profile_family_l2_le (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {T exclSet lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ exclSet)
    (hac : ∀ i, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (profile_gap_bounds : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.submoduleDimensionGap p n ((Function.update (Function.update A α (A α - Cone.uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + Cone.uniformDigitTransfer k (A α) (A γ))) β) (A β)) ≤ 2 * exclSet * T := by
  set s := Cone.uniformDigitTransfer k (A α) (A γ)
  have hk : (0 : ℝ) < k := by positivity
  have hE : 0 < exclSet := (hlo.trans_le hlh).trans_le hhi
  open MeasureTheory in
  have hg : ∀ c d, (∀ i μ, |(c i μ : ℝ) - d i μ| ≤ s i μ) → Cone.submoduleDimensionGap p n c d ≤ n * (exclSet ^ 2 / k ^ 2) := by
    intro c d h
    refine (Finset.sum_le_card_nsmul _ _ (exclSet ^ 2 / k ^ 2) fun i _ => ?_).trans (by simp)
    rw [DigitFiltrationSynthesis.digitWeightDistSq, integral_logDigitMeasure_eq_setIntegral]
    refine le_trans (integral_mono_of_nonneg ?_ ((integrable_const (exclSet / k ^ 2)).indicator (s := .Icc lo hi) measurableSet_Icc) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
      exact mul_nonneg (inv_nonneg.2 (zero_le_one.trans hμ.1)) (sq_nonneg _)
    · filter_upwards with μ
      have hx : |(restrictToDigitInterval p (c i) μ : ℝ) - restrictToDigitInterval p (d i) μ| ≤ s i μ := by
        by_cases h' : μ ∈ DigitFiltrationSynthesis.openDigitInterval p <;> simp [restrictToDigitInterval, h', h i μ]
      simp only [s, Cone.uniformDigitTransfer] at hx
      rw [← sq_abs]
      split_ifs at hx with h
      · simp at hx
        simp [hx]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
      obtain ⟨⟨h1, h2⟩, -⟩ := profile_gap_bounds i μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨h1, h2⟩)]
      push_cast [Real.coe_toNNReal _ (hlo.le.trans h1)] at hx
      have hμ : 0 < μ := hlo.trans_le h1
      calc μ⁻¹ * |_| ^ 2 ≤ μ⁻¹ * (μ / k) ^ 2 := by gcongr
        _ = μ / k ^ 2 := by field_simp
        _ ≤ exclSet / k ^ 2 := by gcongr; linarith
    · rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, measureReal_restrict_apply measurableSet_Icc, pow_two exclSet, mul_div_assoc]
      gcongr
      exact (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans (by rw [Real.volume_real_Icc_of_le hlh]; linarith)
  have hn2 : (n : ℝ) ≤ 2 * T ^ 2 := by
    nlinarith [Real.log_two_gt_d9, Real.log_le_log two_pos (by exact_mod_cast Nat.Prime.two_le Fact.out : (2 : ℝ) ≤ p)]
  rw [← le_div_iff₀' hk, Real.sqrt_le_left (by positivity), Fintype.sum_eq_add α γ hαγ fun β h => by
    simp [h, Cone.submoduleDimensionGap, DigitFiltrationSynthesis.digitWeightDistSq],
    Function.update_self, Function.update_of_ne hαγ, Function.update_self]
  linarith [hg (A α - s) (A α) fun i μ => abs_sub_le_iff.2 ⟨(sub_nonpos.2 (NNReal.coe_le_coe.2 tsub_le_self)).trans (NNReal.coe_nonneg _),
    sub_le_iff_le_add'.2 (by exact_mod_cast le_tsub_add)⟩, hg (A γ + s) (A γ) fun i μ => by simp,
    mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ exclSet ^ 2 / k ^ 2),
    (by ring : (2 * exclSet * T / k) ^ 2 = 2 * (2 * T ^ 2) * (exclSet ^ 2 / k ^ 2))]

namespace ScaleParamBounds

/-- The interpolation error is bounded by beta squared times T to the thirtieth, and eight times the cardinality times the input error is at most one half. -/
theorem interpolation_and_entropy_error_bounds {T β tauCap : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (hTauCapNonneg : 0 ≤ tauCap) (tau_le_tau_cap : tauCap ≤ (T ^ 900)⁻¹) :
    globalProjectiveErrorTerm (β * T ^ 2) T tauCap (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * tauCap ≤ 1 / 2 := by
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have p : ∀ n, 100 ≤ T * T ^ n := fun n => by nlinarith [one_le_pow₀ h1 (n := n)]
  have hb : 100 ≤ β := by linarith [p 999]
  have hx : 8 * card * tauCap * T ^ 899 ≤ 8 := by
    linarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ tauCap * T ^ 899),
      mul_le_mul_of_nonneg_right tau_le_tau_cap (pow_nonneg h0 900), inv_mul_cancel₀ (by positivity : T ^ 900 ≠ 0)]
  have hk2 := pow_le_pow_left₀ (by positivity) hk 2
  have hF : ∀ x, 0 ≤ x → x * T ^ 899 ≤ 8 → k ^ 2 * fanoBound x (3 * T ^ 2) ≤ 1 := by
    intro x hx0 hx
    have hs : √x * T ^ 300 ≤ 1 := by
      rw [← Real.sqrt_sq (pow_nonneg h0 300), ← Real.sqrt_mul hx0, Real.sqrt_le_one]
      nlinarith [p 298]
    have hH := BinEntropyHelpers.binEntropy_le_two_sqrt_add hx0 (by nlinarith [p 898])
    refine (mul_le_mul_of_nonneg_right hk2 (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_sq (sq_nonneg (T ^ 61)), ← Real.sqrt_mul (by positivity), Real.sqrt_le_one]
    linarith [mul_le_mul_of_nonneg_left hH (sq_nonneg ((T ^ 61) ^ 2)),
      mul_le_mul_of_nonneg_left (p 55) (by positivity : 0 ≤ √x * T ^ 244),
      mul_le_mul_of_nonneg_left (p 652) (by positivity : 0 ≤ x * T ^ 246),
      mul_le_mul_of_nonneg_left (p 654) (by positivity : 0 ≤ x * T ^ 244)]
  refine ⟨?_, by nlinarith [p 898]⟩
  have hc := mul_le_mul_of_nonneg_right hk2 (pow_nonneg h0 3)
  have hw : k ^ 2 * T ^ 3 * (T ^ 190)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]; linarith [pow_le_pow_right₀ h1 (by norm_num : 125 ≤ 190)]
  have hS : 0 ≤ β ^ 2 * T ^ 8 := by positivity
  unfold globalProjectiveErrorTerm projectiveFanoErrorTerm
  linarith [mul_le_mul_of_nonneg_left (hF _ (by positivity) hx) hS, mul_le_mul_of_nonneg_left hw (sq_nonneg β),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ β),
    mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 (by norm_num : 125 ≤ 1000)).trans hβ) (by positivity : 0 ≤ β),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hT 22) hS,
    mul_le_mul_of_nonneg_left (p 2) (by positivity : 0 ≤ β ^ 2 * T ^ 5),
    mul_le_mul_of_nonneg_left (p 7) (sq_nonneg β), pow_le_pow_left₀ (by norm_num) hb 2]

end ScaleParamBounds

open Classical in
theorem node_conv_eq_fourier_kernel {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    integerNodeProjectiveConv p c z u = realPlaceFourierKernel p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (extendFamilyToOnePoint x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have hcast : ∀ n : ℤ, primePointEmbedding p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    simp [primePointEmbedding]
  unfold integerNodeProjectiveConv realPlaceFourierKernel
  simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, hcast]
  apply projective_conv_congr_nodes
  simp only [Finset.mem_image]
  rintro _ ⟨i, -, rfl⟩
  split_ifs with h
  rw [show h.choose = i from hc ((algebraMap _ (PrimeFieldClosure p)).injective (by simpa using OnePoint.coe_injective h.choose_spec)), hz i, ← hcast (c i), Function.leftInverse_invFun (primePointEmbedding p).injective _]
  apply hx
  simp [← ZMod.intCast_eq_intCast_iff]
  exact absurd ⟨i, rfl⟩ h


end ShuktaAnalysis
end
end
end
