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
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing CompletedFamilyFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → DigitSampleSpace → ℤ} {ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ}

namespace ShearGraphNormBounds

theorem abs_fourier_pairing_le_norm_mul s z (w : FrobeniusFamilyFiltration p W.M) :
    |asymptoticJetPairing s z w| ≤ radialNorm z * radialNorm w := by
  simpa only [completed_filtration_pairing_zero, radialNorm, sub_zero] using
    (abs_sub_le_iff.2 ⟨slope_pairing_sub_le_dist_mul_norm w s z 0,
      dist_comm 0 z ▸ slope_pairing_sub_le_dist_mul_norm w s 0 z⟩)

variable (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ)
include F

theorem bounded_base_digit_profile : IsBoundedDecreasingDigitProfile n om :=
  DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth F.hyps.prefixAggregate (by
    have := F.hyps.entropy_drop_pos
    have h : 0 ≤ 1 / (2 * e) := by positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith [F.hyps.depth_ge_cutoff_add_error_margin]))

theorem node_box_norm_le_of_profile_caps {b c X Y}
    (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c)
    (h₁ : ∀ i μ, (b i μ : ℝ) ≤ S + n + 2) (h₂ : ∀ i μ, (c i μ : ℝ) ≤ S + n + 2)
    (hU : IsLocallyUniform (commonRefinement X Y)) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n b X ⊞₂
      assemblePrimePowerDigitFiltration exteriorLabel n c Y) ≤ 6 * M ^ 2 := by
  have hcap : S + n + 2 ≤ 4 * M := by linarith [F.hSM, F.hn, F.hM]
  exact box_assemblies_norm_le_six_mul_sq exteriorLabel F.hw F.hM F.hn F.hnp hb hc
    (fun i μ ↦ (h₁ i μ).trans hcap) (fun i μ ↦ (h₂ i μ).trans hcap) hU

theorem augmented_pair_step_norm_le (x : Λ × G) :
    radialNorm (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G Lv x) ≤ 8 * t * M ^ 2 := by
  unfold sampleStepFiltration
  set u := equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput
  set v := kernelPartitionFiltration W (Lv x.1)
  set z := (1 / 2 + e.toNNReal) • ((x.2 : DigitRenamingGroup) • digitSupportComplement W I₀)
  have ht := F.hyps.interval_scale_pos.le
  rw [radial_norm_smul, Real.coe_toNNReal _ ht, mul_comm 8 t, mul_assoc]
  gcongr
  have hv : radialNorm v ≤ M := F.lifts.label_partition_norm_le x.1
  have h := bounded_base_digit_profile F
  have hb (i μ) : (om i μ : ℝ) ≤ S + n + 2 := by
    linarith [F.hyps.profile_height_le_scale i μ, Nat.cast_nonneg (α := ℝ) n]
  have hu : radialNorm u ≤ 6 * M ^ 2 := node_box_norm_le_of_profile_caps F h h hb hb F.unitIntervalMeasure
  have hz : radialNorm z ≤ M := by
    have hnorm := (sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1
      ((digit_complement_moments_norm_sq (W := W) I₀).2.trans
        (norm_sq_partitionFiltration (W := W) (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀)).symm)
    dsimp [z]
    rw [radial_norm_smul, ProjectiveLiftEstimates.renaming_preserves_filtration_norm, hnorm]
    refine (mul_le_of_le_one_left (radial_norm_nonneg _) ?_).trans ?_
    · push_cast
      rw [Real.coe_toNNReal _ F.hyps.entropy_drop_pos.le]
      linarith [F.hyps.error_le_scale_bound]
    · linarith [F.support_partition_norm_add_one_le]
  nlinarith [IsGridStep.projection_comparison_le (u ⊞₂ v) z,
    IsGridStep.projection_comparison_le u v, F.hM]

theorem comparison_kernel_norm_le : radialNorm F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.prime_point_eval_dist_le .infty
  have hb := shift_envelopes_bounded_decreasing F.hyps
  have hbox := node_box_norm_le_of_profile_caps F hb.1 hb.2.1
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).1)
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).2.1)
    (Shukta.DigitFiltrations.projective_pair_uniform_and_equivalent F.unitIntervalMeasure (.infty : OnePoint (ZMod p))).1
  have h := (IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add hbox hs)
  rw [norm_completed_filtration_eval] at h
  nlinarith [F.combined_error_le_total_sq, F.hδ1, F.hη, F.support_error_nonneg, F.hM]

end ShearGraphNormBounds

open ShearGraphNormBounds

theorem sample_step_norm_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (θ : Θ × G) : radialNorm (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ) ≤ 8 * t * M ^ 2 := augmented_pair_step_norm_le F (ν θ.1, θ.2)

theorem node_fourier_score_sub_le_dist (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) s w w' :
    nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η s w - nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold nodeFourierScore
  have hb := (shift_envelopes_bounded_decreasing F.hyps).2.2
  have hz := node_box_norm_le_of_profile_caps F hb.1 hb.2
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).2.2.1)
    (fun i μ ↦ (shift_digit_profiles_le_budget F.hyps i μ).2.2.2.1)
    (Shukta.DigitFiltrations.projective_pair_uniform_and_equivalent F.unitIntervalMeasure
      (Function.invFun (primePointEmbedding p) s)).1
  have ht := F.hyps.interval_scale_pos.le
  have hz' := (radial_norm_smul t.toNNReal _).le.trans (mul_le_mul_of_nonneg_left hz t.toNNReal.2)
  rw [Real.coe_toNNReal _ ht] at hz'
  have hjet := (completed_pairing_sub_le_family_dist w w' s _).trans
    (mul_le_mul_of_nonneg_right hz' dist_nonneg)
  have hcone := MetricCone.cone_pairing_sub_le_norm_mul_dist F.T.β.η w' w
  rw [dist_comm w' w] at hcone
  simp only [projectiveDigitPair, indexedStep]
  linarith [mul_le_mul_of_nonneg_left
    (hcone.trans (mul_le_mul_of_nonneg_right (comparison_kernel_norm_le F) dist_nonneg)) ht]

open Classical Finset CompletedFamilyFiltration Real in
theorem expect_node_pairing_sub_score_le (F : ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η stabilityMargin ζ ρ) (w : FrobeniusFamilyFiltration p W.M) (hw : radialNorm w ≤ k * (8 * t * M ^ 2)) A'
    (hA' : A' ⊆ admissibleResidueClasses p N') :
    (𝔼 θ : Θ × G, if residueClassAtSample p (sl ∘ ν) G θ ∈ A' then
        asymptoticJetPairing (residueClassAtSample p (sl ∘ ν) G θ) (sampleStepFiltration exteriorLabel n om firstDigitInput secondDigitInput t e I₀ G (Lv ∘ ν) θ) w -
          nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (residueClassAtSample p (sl ∘ ν) G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have ht := F.hyps.interval_scale_pos.le
  have hwn := radial_norm_nonneg w
  have := F.lifts.edge_family_nonempty
  have hδ := F.total_error_nonneg
  let s (l : Λ) : OnePoint (ZMod p) := ((sl l : ℤ) : ZMod p)
  let emb := primePointEmbedding (K := PrimeFieldClosure p) p
  let score (l : Λ) := nodeFourierScore exteriorLabel n firstDigitInput secondDigitInput t lam e om F.T.β.η (emb (s l))
  let avg (l : Λ) := supportComplementSlopeAverage I₀ G (s l) t.toNNReal w (1 / 2 + e.toNNReal)
    (equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W (Lv l))
  let f (l : Λ) := if emb (s l) ∈ A' then avg l - score l w else 0
  refine le_trans (b := 𝔼 x, f (ν x)) (le_of_eq ?_) ?_
  · rw [← univ_product_univ, expect_product]
    refine expect_congr rfl fun x _ ↦ ?_
    simp only [f, emb, s, residueClassAtSample, Function.comp_apply]
    split_ifs with h <;> simp [h, expect_sub_distrib] <;> rfl
  have hBound (l) : |f l| ≤ 21 * t * M ^ 2 * radialNorm w := by
    have ha : |avg l| ≤ 8 * t * M ^ 2 * radialNorm w := by
      unfold avg supportComplementSlopeAverage
      refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun g _ ↦ ?_)
      exact (abs_fourier_pairing_le_norm_mul _ _ _).trans
        (mul_le_mul_of_nonneg_right (augmented_pair_step_norm_le F (l, g)) hwn)
    have zero_score : score l 0 = 0 := by
      dsimp [score, nodeFourierScore]
      rw [← zero_smul_cone_point w, completed_filtration_pairing_smul, cone_pairing_smul_right]
      simp
    have hs : |score l w| ≤ 13 * t * M ^ 2 * radialNorm w := by
      change _ ≤ _ * dist w 0
      rw [← sub_zero (score l w), ← zero_score]
      exact abs_sub_le_iff.2 ⟨node_fourier_score_sub_le_dist F _ w 0,
        dist_comm 0 w ▸ node_fourier_score_sub_le_dist F _ 0 w⟩
    grind
  have hlaw := F.lifts.law f _ hBound
  have hsq := (sqrt_le_sqrt F.combined_error_le_total_sq).trans_eq (sqrt_sq hδ)
  have hj : (𝔼 j : J, (f (a j) + f (a' j)) / 2) ≤ t * radialNorm w * (100 * M ^ 2 * δ) := by
    refine expect_le univ_nonempty fun j _ ↦ ?_
    have hs : s (a' j) = s (a j) := congrArg OnePoint.some (F.lifts.eq_of_matching_invariants j)
    simp only [f, hs]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hnl := adapted_jet_le_of_proportional_rows exteriorLabel F.hw F.hyps F.unitIntervalMeasure F.T F.base_error_le_comparison_error F.hM F.hn F.hnp F.hSM F.ht (by
        change s (a j) ∉ _
        rw [emb.injective hc]
        simpa [finiteResidueNodes] using hcb) (F.lifts.edge j).some F.hη F.support_error_nonneg
        (by linarith [F.combined_error_le_total_sq, F.hδ1]) F.hH le_rfl F.hG w F.support_partition_norm_add_one_le (F.hpr _)
      simp only [equal_profile_box_shear_invariant exteriorLabel F.unitIntervalMeasure (bounded_base_digit_profile F)] at hnl
      have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ t * radialNorm w * (100 * M ^ 2) by positivity)
      simp only [avg, score, hs, s, emb, nodeFourierScore, ProjectiveDigit.invFun_prime_field_point_apply,
        equalProfilePairFiltration]
      linarith
    · simp only [add_zero, zero_div]
      positivity
  rw [F.hyps.long_scale_eq_count_mul_short]
  have hζ := F.window_error_nonneg
  have h := mul_le_mul hw (show 100 * δ + 21 * ζ ≤ 1250 * (δ + ζ) by linarith)
    (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ t * M ^ 2 by positivity)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
