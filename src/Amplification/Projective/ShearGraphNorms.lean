module

public import NumberFieldTransfer.Nodes.SampledShearGraphs
public import Amplification.Projective.IntervalShearData
public import DigitFiltration.Fourier.MidpointErrorRestriction
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Profiles.WeightedLines
public import ShuktaDegree.DivisorObjectives
public import PolynomialFiltration.CompletedActions

/-! Develops norm bounds for the shear graph used in Galois digit filtration comparisons. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → DigitSampleSpace → ℤ} {ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ}

namespace ShearGraphNormBounds

open Finset in
theorem expect_le_of_pointwise_le {ι} [Fintype ι] [Nonempty ι] (f : ι → ℝ) B (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := sum_le_sum fun i _ ↦ h i
    _ = B * (univ : Finset ι).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem abs_expect_le_of_pointwise_abs_le {ι} [Fintype ι] [Nonempty ι] (f : ι → ℝ) B (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, expect_le_of_pointwise_le f B fun i ↦ (abs_le.1 (h i)).2⟩
  have := expect_le_of_pointwise_le (fun i ↦ -f i) B fun i ↦ by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

open CompletedFamilyFiltration in
theorem abs_fourier_pairing_le_norm_mul (s : OnePoint (PrimeFieldClosure p)) (z : W.M.F) (w : FrobeniusFamilyFiltration p W.M) : |asymptoticJetPairing s z w| ≤ radialNorm z * radialNorm w := by
  have a := slope_pairing_sub_le_dist_mul_norm w s z 0
  have b := slope_pairing_sub_le_dist_mul_norm w s 0 z
  have hz : dist z (0 : W.M.F) = radialNorm z := by
    rw [dist_comm]; simpa using dist_left_box_eq_radial_norm (0 : W.M.F) z
  rw [completed_filtration_pairing_zero, sub_zero, hz] at a
  rw [completed_filtration_pairing_zero, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

variable (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ)
include F

theorem bounded_base_digit_profile : IsBoundedDecreasingDigitProfile n om :=
  DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth F.hyps.prefixAggregate (by
    have h1 := F.hyps.depth_ge_cutoff_add_error_margin
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.entropy_drop_pos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem node_box_norm_le_of_profile_caps {b c : ℕ → ℝ → ℝ≥0} (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c)
    (hSourceControl : ∀ i μ, (b i μ : ℝ) ≤ 4 * M) (hProfileCoeffUpperBound : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) s :
    radialNorm (projectiveDigitPair exteriorLabel n b c firstDigitInput secondDigitInput s) ≤ 6 * M ^ 2 :=
  box_assemblies_norm_le_six_mul_sq exteriorLabel F.hw F.hM F.hn F.hnp hb hc hSourceControl hProfileCoeffUpperBound
    (_root_.Shukta.DigitFiltrations.projective_pair_uniform_and_equivalent F.unitIntervalMeasure s).1

theorem comparison_profile_values_le_four_scale i μ :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (lowerShiftDigitProfile t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (upperEnvelopeDigitProfile t lam e om n i μ : ℝ) ≤ 4 * M ∧ (lowerEnvelopeDigitProfile t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := shift_digit_profiles_le_budget F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem equal_profile_pair_norm_le : radialNorm (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ ↦ by
    have := F.hyps.profile_height_le_scale i μ; linarith [F.hSM, F.hM]
  exact box_assemblies_norm_le_six_mul_sq exteriorLabel F.hw F.hM F.hn F.hnp (bounded_base_digit_profile F) (bounded_base_digit_profile F) hb hb F.unitIntervalMeasure

theorem support_compl_norm_eq_partition_norm : radialNorm (digitSupportComplement W I₀) = radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) := by
  have h1 := (digit_complement_moments_norm_sq (W := W) I₀).2
  have h2 := norm_sq_partitionFiltration (W := W) (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀)
  exact (sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1 (h1.trans h2.symm)

theorem augmented_pair_step_norm_le (L : DigitSampleSpace → ℤ) (hL : radialNorm (kernelPartitionFiltration W L) ≤ M) (g : DigitRenamingGroup) :
    radialNorm (t.toNNReal • ((equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • digitSupportComplement W I₀))) ≤ 8 * t * M ^ 2 := by
  have hPositiveOrNonneg := F.hyps.interval_scale_pos.le
  rw [radial_norm_smul, Real.coe_toNNReal _ hPositiveOrNonneg]
  have h1 := IsGridStep.projection_comparison_le (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W L)
    ((1 / 2 + e.toNNReal) • (g • digitSupportComplement W I₀))
  have h2 := IsGridStep.projection_comparison_le (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput) (kernelPartitionFiltration W L)
  rw [radial_norm_smul, ProjectiveLiftEstimates.renaming_preserves_filtration_norm, support_compl_norm_eq_partition_norm F] at h1
  have h3 := equal_profile_pair_norm_le F
  have h5 := F.support_partition_norm_add_one_le
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.error_le_scale_bound
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have hParameterPositive : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) := radial_norm_nonneg _
  have hProductEstimate : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ M := by
    nlinarith
  have hScaleLeSq : M ≤ M ^ 2 := by nlinarith
  have : radialNorm ((equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • digitSupportComplement W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem comparison_kernel_norm_le : radialNorm F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.prime_point_eval_dist_le ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := CompletedFamilyFiltration.norm_completed_filtration_eval F.T.β.η (primePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := IsGridStep.radial_norm_le_add_dist
    (F.T.β.η.evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := shift_envelopes_bounded_decreasing F.hyps
  have h3 := node_box_norm_le_of_profile_caps F hst.1 hst.2.1 (fun i μ ↦ (comparison_profile_values_le_four_scale F i μ).1) (fun i μ ↦ (comparison_profile_values_le_four_scale F i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.combined_error_le_total_sq; have := F.hδ1; have := F.hη; have := F.support_error_nonneg; linarith
  have hM := F.hM
  have hScaleLeSq : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem scaled_adjusted_node_norm_le s :
    radialNorm (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput s) ≤ 6 * t * M ^ 2 := by
  have hPositiveOrNonneg := F.hyps.interval_scale_pos.le
  have hst := shift_envelopes_bounded_decreasing F.hyps
  have h := node_box_norm_le_of_profile_caps F hst.2.2.1 hst.2.2.2 (fun i μ ↦ (comparison_profile_values_le_four_scale F i μ).2.2.1)
    (fun i μ ↦ (comparison_profile_values_le_four_scale F i μ).2.2.2) s
  rw [radial_norm_smul, Real.coe_toNNReal _ hPositiveOrNonneg]
  nlinarith

open Function in
theorem abs_node_fourier_score_le s (w : FrobeniusFamilyFiltration p W.M) :
    |nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * radialNorm w := by
  have hPositiveOrNonneg := F.hyps.interval_scale_pos.le
  unfold nodeFourierScore
  have h1 := abs_fourier_pairing_le_norm_mul s (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput
    (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s)) w
  have h2 := scaled_adjusted_node_norm_le F (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s)
  have h3 := abs_cone_pairing_le_mul_norm F.T.β.η w
  have h4 := comparison_kernel_norm_le F
  have hw := radial_norm_nonneg w
  have h5 :=
    mul_le_mul_of_nonneg_right h2 hw
  have hTerminalRelation : |t * conePairing F.T.β.η w| ≤ 7 * t * M ^ 2 * radialNorm w := by
    rw [abs_mul, abs_of_nonneg hPositiveOrNonneg]
    calc t * |conePairing F.T.β.η w| ≤ t * (radialNorm F.T.β.η * radialNorm w) := mul_le_mul_of_nonneg_left h3 hPositiveOrNonneg
      _ ≤ t * (7 * M ^ 2 * radialNorm w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) hPositiveOrNonneg
      _ = 7 * t * M ^ 2 * radialNorm w := by ring
  calc _ ≤ |CompletedFamilyFiltration.asymptoticJetPairing s (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput
        (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s)) w| + |t * conePairing F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * radialNorm w := by linarith

end ShearGraphNormBounds

open ShearGraphNormBounds

theorem sample_step_norm_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (θ : Θ × G) : radialNorm (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ) ≤ 8 * t * M ^ 2 := by
  unfold sampleStepFiltration
  exact augmented_pair_step_norm_le F _ (F.lifts.label_partition_norm_le (ν θ.1)) _

theorem node_fourier_score_sub_le_dist (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) s w w' :
    nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η s w - nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold nodeFourierScore
  have hPositiveOrNonneg := F.hyps.interval_scale_pos.le
  have h1 := CompletedFamilyFiltration.completed_pairing_sub_le_family_dist w w' s (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput
    (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s))
  have h2 := scaled_adjusted_node_norm_le F (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s)
  have h3 := cone_pairing_sub_le_norm_mul_dist F.T.β.η w' w
  have h4 := comparison_kernel_norm_le F
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have hTerminalRelation :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) hPositiveOrNonneg
  have h7 :=
    mul_le_mul_of_nonneg_left h3 hPositiveOrNonneg
  nlinarith

open Classical Finset CompletedFamilyFiltration Real in
theorem expect_node_pairing_sub_score_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (w : FrobeniusFamilyFiltration p W.M) (hw : radialNorm w ≤ k * (8 * t * M ^ 2)) A'
    (hA' : A' ⊆ admissibleResidueClasses p N') :
    (𝔼 θ : Θ × G, if residueClassAtSample p (sl ∘ ν) G θ ∈ A' then
        asymptoticJetPairing (residueClassAtSample p (sl ∘ ν) G θ) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ) w -
          nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (residueClassAtSample p (sl ∘ ν) G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have hPositiveOrNonneg := F.hyps.interval_scale_pos.le
  have hM := F.hM
  have hwn := radial_norm_nonneg w
  haveI := F.lifts.edge_family_nonempty
  set f : Λ → ℝ := fun l ↦ if primePointEmbedding (K := PrimeFieldClosure p) p ((((sl l : ℤ) : ZMod p)) : OnePoint (ZMod p)) ∈ A' then
      supportComplementSlopeAverage I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W (Lv l)) -
        nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (primePointEmbedding (K := PrimeFieldClosure p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have hIntegratedFormula : (𝔼 θ : Θ × G, if residueClassAtSample p (sl ∘ ν) G θ ∈ A' then
        asymptoticJetPairing (residueClassAtSample p (sl ∘ ν) G θ) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ) w -
          nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (residueClassAtSample p (sl ∘ ν) G θ) w else 0) =
      𝔼 x : Θ, f (ν x) := by
    rw [← univ_product_univ, expect_product]
    refine expect_congr rfl fun x _ ↦ ?_
    simp only [hf, residueClassAtSample, sampleStepFiltration, supportComplementSlopeAverage, Function.comp]
    by_cases h : primePointEmbedding (K := PrimeFieldClosure p) p ((((sl (ν x) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [expect_sub_distrib, expect_const univ_nonempty]
    · simp [h]
  have hComparisonUpperBound : ∀ l, |f l| ≤ 21 * t * M ^ 2 * radialNorm w := by
    intro l
    simp only [hf]
    split_ifs
    · have h1 : |supportComplementSlopeAverage I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W (Lv l))| ≤ 8 * t * M ^ 2 * radialNorm w := by
        unfold supportComplementSlopeAverage
        refine abs_expect_le_of_pointwise_abs_le _ _ fun g ↦ (abs_fourier_pairing_le_norm_mul _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (augmented_pair_step_norm_le F _ (F.lifts.label_partition_norm_le l) _) hwn
      have h2 := abs_node_fourier_score_le F (primePointEmbedding (K := PrimeFieldClosure p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * radialNorm w := by linarith
    · simp only [abs_zero]; positivity
  have hMeasureSliceBounds := F.lifts.law f _ hComparisonUpperBound
  have hsq : √(stabilityMargin + 2 * η + ε₁) ≤ δ := by
    calc √(stabilityMargin + 2 * η + ε₁) ≤ √(δ ^ 2) := sqrt_le_sqrt F.combined_error_le_total_sq
      _ = δ := sqrt_sq F.total_error_nonneg
  have hSlopeFamilyProperties : ∀ j : J, (f (a j) + f (a' j)) / 2 ≤ t * radialNorm w * (100 * M ^ 2 * δ) := by
    intro j
    have hExtensionProperty : ((((sl (a' j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) =
        ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) := by
      rw [F.lifts.eq_of_matching_invariants j]
    simp only [hf, hExtensionProperty]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((sl (a j) : ℤ)) : ZMod p) = c := by
        have := (primePointEmbedding (K := PrimeFieldClosure p) p).injective hc
        exact_mod_cast this
      have hs : ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∉ finiteResidueNodes N' := by
        intro hm
        simp only [finiteResidueNodes, mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((sl (a j) : ℤ)) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have shearEdge := (F.lifts.edge j).some
      have hnl := adapted_jet_le_of_proportional_rows exteriorLabel F.hw F.hyps F.unitIntervalMeasure F.T F.base_error_le_comparison_error F.hM F.hn F.hnp F.hSM F.ht hs shearEdge F.hη F.support_error_nonneg
        (by linarith [F.combined_error_le_total_sq, F.hδ1]) F.hH le_rfl F.hG w F.support_partition_norm_add_one_le (F.hpr _)
      rw [equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure (bounded_base_digit_profile F), equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure (bounded_base_digit_profile F)] at hnl
      have hb : t * radialNorm w * (100 * M ^ 2 * √(stabilityMargin + 2 * η + ε₁)) ≤ t * radialNorm w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [nodeFourierScore, ProjectiveDigit.invFun_prime_field_point_apply]
      simp only [equalProfilePairFiltration] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.total_error_nonneg
      positivity
  have hj := expect_le_of_pointwise_le _ _ hSlopeFamilyProperties
  have hX : t * radialNorm w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.long_scale_eq_count_mul_short]
    calc t * radialNorm w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw hPositiveOrNonneg
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have hConstructionWitness : 0 ≤ lam := by rw [F.hyps.long_scale_eq_count_mul_short]; positivity
  have total_error_nonneg := F.total_error_nonneg
  have window_error_nonneg := F.window_error_nonneg
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * radialNorm w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * radialNorm w * ζ = t * radialNorm w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [hIntegratedFormula]
  nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
