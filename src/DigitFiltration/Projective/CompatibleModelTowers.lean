module

public import DigitFiltration.Projective.PlaneNormLimits
public import DigitFiltration.Projective.ApproximateFunctionals
import DigitFiltration.Projective.LineCoordinates
import DigitFiltration.Projective.StarNormBounds
import DigitFiltration.Projective.TernaryJetEstimates
public import DigitFiltration.Projective.DualKernelLimits
public import DigitFiltration.Projective.FlatConfigurationOrder
public import DigitFiltration.Profiles.RoundingRepresentation
public import DigitFiltration.Projective.SplitComponentBounds
import DigitFiltration.Profiles.ExactEnergySplitting

/-! Builds direct limits closed under combinations and adjoints and constructs complete valuation tables with exact split witnesses. -/

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ApproximationReductions
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization ProjectivePlaneEnergy EquivariantFiltrationGeometry

section CoordinatePairs
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : ProjectiveDigitRealization a}
theorem first_two_pairs_compatible (X : ProjectiveDigitRealization a) : AreCompatibleOppositePairs (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.opposite_pairs, is_opposite_basis_filtrations X 1, first_basis_vector_compatible X 1, first_basis_dual_compatible X 1⟩
theorem all_coords_compatible_of_configuration (h : AreCompatibleRealizations G X) i : X.IsParallelToDigitBasis 0 (G.f i) ∧ X.IsParallelToDigitBasis 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (digit_basis_vector_ne_zero i) (.inl (by simp; omega)),
    h.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (coordinate_covector_is_finite i) (.inl (by simp; omega))⟩
theorem span_pair_compatible_of_configuration (h : AreCompatibleRealizations G X) : X.IsParallelToDigitBasis 0 G.V ∧ X.IsParallelToDigitBasis 0 G.V' :=
  ⟨X.opposite_pairs.is_split_along_box (all_coords_compatible_of_configuration h 0).1 (all_coords_compatible_of_configuration h 1).1,
    X.opposite_pairs.is_split_along_box (all_coords_compatible_of_configuration h 0).2 (all_coords_compatible_of_configuration h 1).2⟩
theorem second_pair_defect_le_first_add_span (G : ProjectiveDigitRealization a) y :
    integratedDegreeDefect (G.f 1) (G.h 1) y ≤ integratedDegreeDefect (G.f 0) (G.h 0) y + integratedDegreeDefect G.V G.V' y := by
  rw [integratedDegreeDefect, integratedDegreeDefect, integratedDegreeDefect, second_basis_eq_first_dual_box_direction, second_dual_eq_first_box_opp_direction]
  linarith [pairing_sum_le_pairing_box y (G.h 0) G.V, pairing_sum_le_pairing_box y (G.f 0) G.V']
theorem map_span_pair_eq_of_configuration_map {d : EquivariantRankMorphism a b} {X'} (h : d.RelatesRealizations X X') :
    d.actOnFiltration2 X.V = X'.V ∧ d.actOnFiltration2 X.V' = X'.V' := by
  have hf i : d.toRankPreservingSubspaceMorphism.actOnFiltration2 (X.f i) = X'.f i := (h.F (digit_basis_vector_ne_zero i)).symm
  have hh i : d.toRankPreservingSubspaceMorphism.actOnFiltration2 (X.h i) = X'.h i := (h.H (coordinate_covector_is_finite i)).symm
  refine ⟨(map_box_eq_of_pairing_le _ ?_).trans ?_, (map_box_eq_of_pairing_le _ ?_).trans ?_⟩ <;>
    simp only [hf, hh, X.basis_vector_pairing_zero, X'.basis_vector_pairing_zero, X.basis_dual_pairing_zero, X'.basis_dual_pairing_zero, le_refl] <;> rfl

end CoordinatePairs

theorem projective_line_compatible_span_pair (X : ProjectiveDigitRealization a) t :
    ValuedFiltration.IsSplitAlongFiltration X.V X.V' ((primeFieldFiltrationSupport X.projectivePointFiltration).evaluationFiber t) := by
  rw [eval_prime_field_support_eq_section]
  exact compatible_projective_conv p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p X.projectivePointFiltration) t X.plane_filtrations_are_opposite
    (forall_prime_field_projective_points (P := fun v ↦ ValuedFiltration.IsSplitAlongFiltration X.V X.V' (extendPrimeFieldTests p X.projectivePointFiltration v)) fun s ↦ by
      rw [extend_prime_field_tests_apply]; exact (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).1)

variable {X G : ProjectiveDigitRealization a} {ε : ℝ} {Φ : ApproximateProjectiveFiltration X ε}
theorem positive_tolerance_mono {η η' : ℝ} {Z} (h : Φ.HasApproximatePairingLowerBound η Z) (le : η ≤ η') : Φ.HasApproximatePairingLowerBound η' Z := fun integerNodeProjectiveConv ↦
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (radial_norm_nonneg Z)) _).trans (h integerNodeProjectiveConv)
theorem stability_tolerance_mono {η η' : ℝ} (h : Φ.IsEndomorphismStable η) (le : η ≤ η') : Φ.IsEndomorphismStable η' :=
  fun N φ hφ n n' hn hk ↦
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (radial_norm_nonneg n)) _).trans (h N φ hφ n n' hn hk)
theorem norm_reference_line_le_add_error (Φ : ApproximateProjectiveFiltration X ε) : radialNorm Φ.H₀ ≤ radialNorm X.vectorLineSection + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem norm_base_le_norm_reference_line (Φ : ApproximateProjectiveFiltration X ε) : radialNorm Φ.b ≤ radialNorm Φ.H₀ := Φ.is_convergent_basis_average.sequence_center_norm_le
theorem norm_residual_le_reference_add_error (Φ : ApproximateProjectiveFiltration X ε) : radialNorm Φ.adjustedBasisAverage ≤ radialNorm X.vectorLineSection + ε + (p + 1) / 2 * radialNorm (X.f 0) := by
  have upperTriangularBound : radialNorm Φ.adjustedBasisAverage ≤ radialNorm Φ.b + radialNorm ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [radialNorm, ApproximateProjectiveFiltration.adjustedBasisAverage] using dist_box_le_sum_dist Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [radial_norm_smul, X.opposite_pairs.realization_norm_eq] at upperTriangularBound
  push_cast at upperTriangularBound
  linarith [norm_base_le_norm_reference_line Φ, norm_reference_line_le_add_error Φ]

section Pos
variable (hΦ : ∀ Z, Φ.HasApproximatePairingLowerBound 0 Z)
include hΦ
theorem pair_defect_nonpos_of_line_compatible {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (h : X.IsParallelToDigitBasis 0 n ∧ X.IsParallelToDigitBasis 0 n')
    (star : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (X.F (projectiveDigitVector s))) : integratedDegreeDefect n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (conePairing (X.F (projectiveDigitVector s)) n + conePairing (X.F (projectiveDigitVector s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ ↦ (hn.is_split_along_iff_pairing_sum_zero _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [integratedDegreeDefect]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem pairing_defect_third_nonpos (hc : AreCompatibleRealizations X G) : integratedDegreeDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  pair_defect_nonpos_of_line_compatible hΦ (is_opposite_basis_filtrations G 2) (all_coords_compatible_of_configuration hc.symm 2) fun s ↦
    hc.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 2) (by simp) (projective_vector_ne_zero s) (.inl (by cases s <;> simp [projectiveDigitVector]))
theorem span_pair_defect_nonpos (hc : AreCompatibleRealizations X G) : integratedDegreeDefect G.V G.V' Φ.H₀ ≤ 0 :=
  pair_defect_nonpos_of_line_compatible hΦ G.plane_filtrations_are_opposite (span_pair_compatible_of_configuration hc.symm) fun s ↦ (hc.plane_parallel_set_contains_point_data s).2.1

end Pos

theorem swapped_dual_residual_compatible {Ψ : ApproximateProjectiveFiltration X.dual_isDominated ε} (hΨ : ∀ Z, Ψ.HasApproximatePairingLowerBound 0 Z) (hc : AreCompatibleRealizations X G) :
    G.IsParallelToDigitBasis 0 (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage) := by
  have k := (Ψ.base_and_residual_compatible_succ hc.dual_isDominated (pairing_defect_third_nonpos hΨ hc.dual_isDominated) 0).2
  simp only [IsParallelToDigitBasis, zero_add, dual_realization_vector_basis, dual_realization_dual_basis] at k
  have k' := group_act_preserves_compatibility a (finitaryBasisSwap p 0 1) k
  rw [act_swap_dual_filtration, act_swap_vector_filtration, Equiv.swap_apply_right] at k'
  exact k'.symm

end Shukta.DigitFiltrations.ApproximationReductions
namespace Shukta.DigitFiltrations.ApproximationReductions
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization ProjectivePlaneEnergy EquivariantFiltrationGeometry
variable {ι : Type} (𝒢 : ι → ProjectiveDigitRealization a) {X : ProjectiveDigitRealization a}
structure OppositeStepProjectors {η ε : ℝ} (Φ : ApproximateProjectiveFiltration X η) (Φ' : ApproximateProjectiveFiltration X ε) (D : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M) : Prop where
  H₀ : Φ'.H₀ = D.actOnFiltration2 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).IsParallelToDigitBasis 0 x) → D.actOnFiltration2 x = x
  stable_of_generated_subspace : ∀ δ, Φ.IsEndomorphismStable δ → Φ'.IsEndomorphismStable δ
variable {𝒢}
namespace OppositeStepProjectors
variable {η η' ε : ℝ} {Φ : ApproximateProjectiveFiltration X η} {Φ₁ : ApproximateProjectiveFiltration X η'} {Φ' : ApproximateProjectiveFiltration X ε} {D D' : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M}
theorem reductionChain_refl (Φ : ApproximateProjectiveFiltration X η) : OppositeStepProjectors 𝒢 Φ Φ (EquivariantRankEmbedding.reductionChain_refl a).inducedRankedMorphism.toRankPreservingSubspaceMorphism :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ ↦ id⟩
theorem trans (h : OppositeStepProjectors 𝒢 Φ Φ₁ D) (h' : OppositeStepProjectors 𝒢 Φ₁ Φ' D') : OppositeStepProjectors 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_comp, h.fix x hx, h'.fix x hx]
  stable_of_generated_subspace δ hs := h'.stable_of_generated_subspace δ (h.stable_of_generated_subspace δ hs)
variable (h : OppositeStepProjectors 𝒢 Φ Φ' D)
include h
theorem pairing_opposite_add_nonpos {x} (hx : ∀ i, (𝒢 i).IsParallelToDigitBasis 0 x) y : conePairing y x ≤ conePairing (D.actOnFiltration2 y) x := by
  simpa only [h.fix x hx] using pairing_le_rank_morphism_pairing D y x
theorem pairing_defect_le_of_cell_compatible {x x'} (hx : ∀ i, (𝒢 i).IsParallelToDigitBasis 0 x ∧ (𝒢 i).IsParallelToDigitBasis 0 x') :
    integratedDegreeDefect x x' Φ'.H₀ ≤ integratedDegreeDefect x x' Φ.H₀ := by
  rw [integratedDegreeDefect, integratedDegreeDefect, h.H₀]
  linarith [h.pairing_opposite_add_nonpos (fun i ↦ (hx i).1) Φ.H₀, h.pairing_opposite_add_nonpos (fun i ↦ (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, AreCompatibleRealizations X (𝒢 i)) (hV : integratedDegreeDefect X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.actOnFiltration2 Φ.sig := by
  have hFixedDualSpan := h.fix _ fun i ↦ (span_pair_compatible_of_configuration (hc i)).2
  have h₁ := h.pairing_opposite_add_nonpos (fun i ↦ (span_pair_compatible_of_configuration (hc i)).1) Φ.H₀
  have h₂ := X.plane_filtrations_are_opposite.pairing_opposite_add_nonpos (D.actOnFiltration2 Φ.H₀)
  rw [ApproximateProjectiveFiltration.sig, ApproximateProjectiveFiltration.sig, h.H₀, map_box_eq_of_pairing_le D, rank_morphism_map_smul, hFixedDualSpan]
  rw [rank_morphism_map_smul, hFixedDualSpan, cone_pairing_smul_right, cone_pairing_smul_right]
  rw [integratedDegreeDefect] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end OppositeStepProjectors
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (hc : ∀ i, AreCompatibleRealizations X (𝒢 i))
include hM hc
/-- A reduction of an approximate projective filtration can make the defect at a specified family member arbitrarily small while preserving stability. -/
theorem exists_reduction_with_pair_defect_le i {ε δ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : ApproximateProjectiveFiltration X η,
    ∃ (Φ' : ApproximateProjectiveFiltration X ε) (D : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M),
      OppositeStepProjectors 𝒢 Φ Φ' D ∧ integratedDegreeDefect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := ApproximateProjectiveFiltration.exists_pushforward_proj_functional hM X hε
  have hB : 0 < radialNorm X.vectorLineSection + η + 1 := by linarith [radial_norm_nonneg X.vectorLineSection]
  have lim := (ValuedFiltration.tendsto_dist_truncate_nat ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have coordPartition := has_approx_projective_pair_prime_grid hM (𝒢 i) n (θ := 0) (by simp) n
  generalize primePowerGridCell p (𝒢 i).opposite_pairs n 0 n = c at coordPartition
  refine ⟨η, hη, fun Φ ↦ ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ coordPartition.inv fun k hk ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨coordPartition.pairwise_split _ (hc i).1, coordPartition.pairwise_split _ (hc i).2.1⟩,
      ⟨coordPartition.pairwise_split _ (hc i).2.2.1, coordPartition.pairwise_split _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx ↦ cell_retract_compatible_eq_self _ (coordPartition.pairwise_split x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show radialNorm Φ.H₀ ≤ radialNorm X.vectorLineSection + η + 1 by linarith [norm_reference_line_le_add_error Φ])
    (radial_norm_nonneg _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (coordPartition.pairing_defect_le_of_cell_compatible (y := c.inducedRankedMorphism.actOnFiltration2 Φ.H₀) fun _ ↦ c.associated_graded_compatible _).trans ?_
  rw [rank_morphism_filtration_norm]
  linarith
theorem exists_compatible_projection_family (h : ∀ i k, AreCompatibleRealizations (𝒢 i) (𝒢 k)) {δ} (hδ : 0 < δ) (s : Finset ι) {ε}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : ApproximateProjectiveFiltration X η, ∃ (Φ' : ApproximateProjectiveFiltration X ε) (D : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M), OppositeStepProjectors 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, integratedDegreeDefect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ ↦ ⟨Φ, _, OppositeStepProjectors.reductionChain_refl Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := exists_reduction_with_pair_defect_le hM hc i hε hδ
    obtain ⟨η, hη, nonneg_of_cut_nonneg_of_similarity⟩ := ih hη₁
    refine ⟨η, hη, fun Φ ↦ ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := nonneg_of_cut_nonneg_of_similarity Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk ↦ ?_⟩⟩
    exact (hD'.pairing_defect_le_of_cell_compatible fun m ↦ ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end Shukta.DigitFiltrations.ApproximationReductions
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization ProjectivePlaneEnergy EquivariantFiltrationGeometry ApproximationReductions
variable [IsAlgClosed K]
open ApproximateProjectiveFiltration Finset in
/-- Constructs primal and dual approximate projective filtrations with simultaneous compatibility and a comparison of their residual pairings. -/
theorem exists_primal_dual_approx_of_family (hM : M.totalValuation = 1) {ι : Type} [Fintype ι] (𝒢 : ι → ProjectiveDigitRealization a)
    (h : ∀ i k, AreCompatibleRealizations (𝒢 i) (𝒢 k)) (i₀ : ι) {ε} (hε : 0 < ε) :
    ∃ (Φ : ApproximateProjectiveFiltration (𝒢 i₀) ε) (Ψ : ApproximateProjectiveFiltration (𝒢 i₀).dual_isDominated ε), Φ.IsEndomorphismStable ε ∧ (∀ i, Φ.IsParallelCompatible (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.adjustedBasisAverage - ε ≤ conePairing Φ.sig (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage) := by
  set X := 𝒢 i₀
  have hc := h i₀
  have hβ := (is_opposite_basis_filtrations X 1).symm
  obtain ⟨η, hη, nonneg_of_cut_nonneg_of_similarity⟩ := exists_compatible_projection_family hM hc h hε univ hε
  obtain ⟨j₁, truncationThreshold, integrable_point_from_shifted_base⟩ := exists_approx_proj_functional hM X hη
  obtain ⟨j₂, dualRadiusThreshold, integrable_shifted_point_from_base⟩ := exists_approx_proj_functional hM X.dual_isDominated hε
  obtain ⟨B, hB, hUniformEstimate⟩ : ∃ B > 0, radialNorm X.dual_isDominated.vectorLineSection + ε + (p + 1) / 2 * radialNorm (X.dual_isDominated.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, hShiftNonneg, j, hj, j', hj', θ', hShiftUpper, tendsto_of_approximation⟩ := exists_shifted_digit_eval_dist_le hM (primeFieldProjectivePoints p K) (extendPrimeFieldTests p X.projectivePointFiltration) (first_two_pairs_compatible X)
    hβ (forall_prime_field_projective_points fun s ↦ by rw [extend_prime_field_tests_apply]; exact (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).1)
    (div_pos hε hB) (max j₁ j₂) (max truncationThreshold dualRadiusThreshold)
  obtain ⟨Φ₀, hReferenceEvaluation, hPrimalPositivity, -, hInitialStability⟩ := integrable_point_from_shifted_base j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hShiftNonneg) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, hDualPositivity, -⟩ := integrable_shifted_point_from_base j (le_of_max_le_right hj) ϱ (le_of_max_le_right hShiftNonneg) θ' hShiftUpper
  obtain ⟨Φ, D, cut, small⟩ := nonneg_of_cut_nonneg_of_similarity Φ₀
  refine ⟨Φ, Ψ, stability_tolerance_mono (cut.stable_of_generated_subspace 0 hInitialStability) hε.le, fun i n hn ↦ ?_, ?_⟩
  · interval_cases n
    · exact small i (mem_univ i)
    · linarith [second_pair_defect_le_first_add_span (𝒢 i) Φ.H₀, small i (mem_univ i),
        cut.pairing_defect_le_of_cell_compatible fun k ↦ span_pair_compatible_of_configuration (h i k), span_pair_defect_nonpos hPrimalPositivity (hc i)]
    · linarith [cut.pairing_defect_le_of_cell_compatible fun k ↦ all_coords_compatible_of_configuration (h i k) 2, pairing_defect_third_nonpos hPrimalPositivity (hc i)]
  have hd : dist ((primePowerGridCell p X.opposite_pairs j' 0 ϱ).inducedRankedMorphism.actOnFiltration2 (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, sig, H₀, hReferenceEvaluation, proj_functional_box_V_eq hM X, sig, H₀, hΨ, act_swap_proj_functional_box_eq hM X hβ]
    exact tendsto_of_approximation
  set c := primePowerGridCell p X.opposite_pairs j' 0 ϱ
  set u := a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage
  set w := a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig
  have hn : radialNorm u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_group_act_eq a (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage, norm_residual_le_reference_add_error Ψ]) hε.le
  rw [← inner_group_act_eq a (finitaryBasisSwap p 0 1), cut.sig hc (span_pair_defect_nonpos hPrimalPositivity X.realizations_compatible_self)]
  linarith [inner_prod_le_inner_prod_project c (compatible_with_prime_grid_of_pair X.opposite_pairs j' 0 ϱ (swapped_dual_residual_compatible hDualPositivity (hc i₀))) w, cone_pairing_comm u Φ₀.sig,
    cone_pairing_sub_le_norm_mul_dist u (c.inducedRankedMorphism.actOnFiltration2 w) Φ₀.sig, cone_pairing_comm u (c.inducedRankedMorphism.actOnFiltration2 w), mul_le_mul_of_nonneg_left hd
    (radial_norm_nonneg u), cut.pairing_opposite_add_nonpos (fun i ↦ swapped_dual_residual_compatible hDualPositivity (hc i)) Φ₀.sig]

open ApproximateProjectiveFiltration in
/-- Chooses primal and dual approximations so the image of the swapped dual sigma pairs with the test filtration within the desired tolerance. -/
theorem exists_primal_dual_approx_pairing_le (hM : M.totalValuation = 1) (d : EquivariantRankMorphism a b) {X : ProjectiveDigitRealization a} {X'}
    (hX : d.RelatesRealizations X X') (z : N.F) (hz : ValuedFiltration.IsSplitAlongFiltration X'.V X'.V' z) {ε} (hε : 0 < ε) :
    ∃ (Φ : ApproximateProjectiveFiltration X ε) (Ψ : ApproximateProjectiveFiltration X.dual_isDominated ε), (∀ Z, Φ.HasApproximatePairingLowerBound ε Z) ∧ (∀ Y, Φ.ConstraintTerm ε Y) ∧ (∀ Z, Ψ.HasApproximatePairingLowerBound ε Z) ∧
      (∀ Y, Ψ.ConstraintTerm ε Y) ∧ conePairing (d.actOnFiltration2 (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig)) z - ε ≤ conePairing (d.actOnFiltration2 Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := map_span_pair_eq_of_configuration_map hX
  have ho := X'.plane_filtrations_are_opposite
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨cutoffThreshold, off⟩ := exists_shifts_pairing_comparison hM (first_two_pairs_compatible X) (is_opposite_basis_filtrations X 1).symm _ (projective_line_compatible_span_pair X) (0 : K)
    d.toRankPreservingSubspaceMorphism ho z hz hε
  obtain ⟨j₁, truncationThreshold, integrable_point_from_shifted_base⟩ := exists_approx_proj_functional hM X hε
  obtain ⟨j₂, dualRadiusThreshold, integrable_shifted_point_from_base⟩ := exists_approx_proj_functional hM X.dual_isDominated hε
  obtain ⟨θ, hθ, θ', hShiftUpper, hle⟩ := off (max cutoffThreshold (max truncationThreshold dualRadiusThreshold)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := integrable_point_from_shifted_base _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, hDualPositivity, hDualComparison, -⟩ := integrable_shifted_point_from_base _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' hShiftUpper
  refine ⟨Φ, Ψ, fun Z ↦ positive_tolerance_mono (pos Z) hε.le, var, fun Z ↦ positive_tolerance_mono (hDualPositivity Z) hε.le, hDualComparison, ?_⟩
  rw [sig, sig, H₀, H₀, hΦ, hΨ, proj_functional_box_V_eq hM X, act_swap_proj_functional_box_eq hM X (is_opposite_basis_filtrations X 1).symm]
  exact hle

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ProjectiveDigitRealization
private theorem prod_coord_sq_add_le_two_norm_sq {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ u w : X}
    (hu : radialNorm u ^ 2 ≤ conePairing σ u) (hw : radialNorm w ^ 2 ≤ conePairing σ w) (h : conePairing u w ≤ 0) :
    radialNorm u ^ 2 + radialNorm w ^ 2 ≤ radialNorm σ ^ 2 := by
  nlinarith [pairing_sum_le_pairing_box σ u w, radial_norm_sq_box u w, (le_abs_self _).trans (abs_cone_pairing_le_mul_norm σ (u ⊞₂ w)),
    sq_nonneg (radialNorm σ - radialNorm (u ⊞₂ w)), radial_norm_nonneg σ, radial_norm_nonneg (u ⊞₂ w)]

open EquivariantEmbeddingLemmas ApproximateProjectiveFiltration Nat EquivariantFiltrationGeometry in
/-- Extends a compatible finite family to obtain an exact approximation with residual norm squared at most half the reference energy. -/
theorem exists_exact_approx_with_small_residual {generatedSystem O₁ : EquivariantRankedObject K (finitaryDigitAutomorphisms p)} (j : EquivariantRankEmbedding generatedSystem.a O₁.a) (hc : IsCentralComplementPair generatedSystem.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → ProjectiveDigitRealization generatedSystem.a) (h : ∀ i k, AreCompatibleRealizations (𝒢 i) (𝒢 k)) i₀ :
    ∃ (O₂ : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (i : EquivariantRankEmbedding O₁.a O₂.a) (Φ : ApproximateProjectiveFiltration (((𝒢 i₀).mapAlongEmbedding j).mapAlongEmbedding i) 0),
      (∀ k, Φ.IsParallelCompatible (((𝒢 k).mapAlongEmbedding j).mapAlongEmbedding i) 0) ∧
      radialNorm Φ.adjustedBasisAverage ^ 2 ≤ (((𝒢 i₀).mapAlongEmbedding j).mapAlongEmbedding i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) O₁.identityRankArrow
  choose Φ Ψ hst hApproximationCompatible hDecompositionEq using fun n : ℕ ↦
    exists_primal_dual_approx_of_family generatedSystem.one 𝒢 h i₀ (one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hyperfilter_le_atTop
  obtain ⟨Φ', ⟨hResidualLimitControl, hu⟩, ⟨hTightFamilySmul, hs⟩, hk, -⟩ :=
    exists_limit_of_valuation_cauchy E t0 fun n ↦ (Φ n).map generatedSystem.one j
  obtain ⟨auxiliaryApproximation, ⟨measureTotalVariation, statusFlagWeight⟩, ⟨rowPolynomialPreimage, hw⟩, -⟩ :=
    exists_limit_of_valuation_cauchy (E.transportData (matrixDefectLogSum p)) t0 fun n ↦ (Ψ n).map generatedSystem.one (j.transportData (matrixDefectLogSum p))
  refine ⟨T.src, E.i, Φ', fun k ↦ hk _ fun n ↦ (Φ n).approx_projective_pairing_bound_map generatedSystem.one j (hApproximationCompatible n k), ?_⟩
  set g := finitaryBasisSwap p 0 1
  have tg : CAT0SegmentEquality (hyperfilter ℕ) fun n ↦ O₁.a.actOnFiltration2 g ((Ψ n).map generatedSystem.one (j.transportData (matrixDefectLogSum p))).adjustedBasisAverage :=
    CAT0SegmentEquality.tight_of_eventually_eq_slope_measure measureTotalVariation fun n ↦ RankedSubspaceSystem.map_filtration_slope_measure _ _ _
  have hActResidualLimit := statusFlagWeight ▸ E.action_ultraproduct_filtration g measureTotalVariation
  have pr : ∀ n, conePairing ((Φ n).map generatedSystem.one j).adjustedBasisAverage (O₁.a.actOnFiltration2 g ((Ψ n).map generatedSystem.one (j.transportData (matrixDefectLogSum p))).adjustedBasisAverage) =
      conePairing (Φ n).adjustedBasisAverage (generatedSystem.a.actOnFiltration2 g (Ψ n).adjustedBasisAverage) := fun n ↦ by
    rw [adjusted_basis_average_map, adjusted_basis_average_map]
    exact (congrArg _ (j.filtration_map_commutes_with_action g _).symm).trans (inner_embedding_eq j _ _)
  have hip : conePairing Φ'.adjustedBasisAverage (T.src.a.actOnFiltration2 g auxiliaryApproximation.adjustedBasisAverage) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ hActResidualLimit ▸ E.U.ultralimit_extensionality (fun _ ↦ O₁.one) hResidualLimitControl tg)
      (by have := t0.mul (E.U.ultralimit_operation_compat (fun _ ↦ O₁.one) measureTotalVariation); rwa [zero_mul] at this) fun n ↦ ?_
    rw [pr, adjusted_basis_average_map, radial_norm_act_on_filtration_eq]
    exact (Φ n).residual_inner_prod_swapped_dual_le generatedSystem.one hc (hst n) (Ψ n)
  have hNormSqLePairing : radialNorm (T.src.a.actOnFiltration2 g auxiliaryApproximation.adjustedBasisAverage) ^ 2 ≤ conePairing Φ'.sig (T.src.a.actOnFiltration2 g auxiliaryApproximation.adjustedBasisAverage) := by
    rw [norm_group_act_eq, ← auxiliaryApproximation.sigma_inner_prod_residual_eq_norm_sq]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ statusFlagWeight ▸ E.U.ultralimit_extensionality (fun _ ↦ O₁.one) rowPolynomialPreimage measureTotalVariation).sub t0; rwa [sub_zero] at this)
      (hs ▸ hActResidualLimit ▸ E.U.ultralimit_extensionality (fun _ ↦ O₁.one) hTightFamilySmul tg) fun n ↦ ?_
    simp only [approx_projective_signature_map, adjusted_basis_average_map]
    change conePairing (j.actOnFiltration2 _) (j.actOnFiltration2 _) - _ ≤ conePairing (j.actOnFiltration2 _) (O₁.a.actOnFiltration2 g (j.actOnFiltration2 _))
    rw [← j.filtration_map_commutes_with_action, inner_embedding_eq, inner_embedding_eq]
    exact hDecompositionEq n
  have key := prod_coord_sq_add_le_two_norm_sq (le_of_eq (Φ'.sigma_inner_prod_residual_eq_norm_sq).symm) hNormSqLePairing hip
  have hΨ := auxiliaryApproximation.half_energy_le_residual_norm_sq T.src.one
  simp only [Φ'.sigma_norm_sq_eq_reference_energy T.src.one, norm_group_act_eq, star_norm_embedding_eq O₁.one, star_norm_embedding_eq generatedSystem.one,
    star_norm_dual_eq generatedSystem.one] at hΨ key ⊢
  linarith

open EquivariantRankMorphism in
/-- Constructs an extension carrying a projective step for the designated member of a compatible family. -/
theorem projectiveExtension (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) {ι : Type} [Fintype ι] (𝒢 : ι → ProjectiveDigitRealization O.a)
    (h : ∀ i k, AreCompatibleRealizations (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (𝒢' : ι → ProjectiveDigitRealization O'.a) (P : ProjectiveDigitRealization O'.a),
      (∀ i, d.RelatesRealizations (𝒢 i) (𝒢' i)) ∧ (∀ i, AreCompatibleRealizations (𝒢' i) P) ∧ HasSharpStarComparison (𝒢' i₀) P := by
  obtain ⟨O₁, generatedSystem, d, j, generatedFamily, hc, hd⟩ := exists_central_generated_extension O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := exists_exact_approx_with_small_residual j hc generatedFamily
    (fun i k ↦ (map_embedding_compatible_iff j).1 ((hd i).compat_of_isDominated (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := exists_reindexing_extension succIndexEmbedding O₂.identityRankArrow
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨shiftExtensionSystem, c, b', hg, hb'⟩ := exists_equivariant_opposite_extension (T.src.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) Φ₁.b Φ₁.shifted_action_fixes_basis_average
  obtain ⟨Q, hQ, eventually_preserved_condition, hs, hdist, hLiftedFamilyCompatibility⟩ :=
    Φ₁.exists_ext_lifted_lines T.src.one
      (by rw [hΦ₁, ApproximateProjectiveFiltration.adjusted_basis_average_map, EquivariantEmbeddingLemmas.radial_norm_act_on_filtration_eq, star_norm_embedding_eq O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, hExtensionCompatibility⟩ := PrimalDigitRealization.exists_extend_lines_to_projective_pair shiftExtensionSystem Q eventually_preserved_condition
  have step : ∀ k, ∃ G : ProjectiveDigitRealization O'.a,
      ((((d.trans i.inducedRankedMorphism).trans σ.E'.i.inducedRankedMorphism).trans c).trans d').RelatesRealizations (𝒢 k) G ∧ AreCompatibleRealizations G P ∧
      G.f 0 = d'.actOnFiltration2 (c.actOnFiltration2 (((((generatedFamily k).mapAlongEmbedding j).mapAlongEmbedding i).mapAlongEmbedding σ.E.i).f 1)) ∧
      ((((generatedFamily k).mapAlongEmbedding j).mapAlongEmbedding i).mapAlongEmbedding σ.E.i).S ≤ G.S := fun k ↦ by
    obtain ⟨G', hc', hQ'⟩ := hLiftedFamilyCompatibility _ (hΦ₁ ▸ Φ.approx_projective_pairing_bound_map O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := hExtensionCompatibility G' hQ'
    have hTransportedIdentity := ((((hd k).trans (embedding_relates_mapped_realization i _)).trans ((embedding_relates_mapped_realization σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.eqv_box_of_is_box _))).trans hc').trans hd'
    exact ⟨G, hTransportedIdentity, hP', by rw [hd'.1, hc'.1, reindex_realization_vector_basis, succ_index_embedding_apply],
      ((star_norm_reindex_eq T.src.one _ succIndexEmbedding).symm.le.trans (star_norm_le_of_reduction T.src.one hc')).trans
        (star_norm_le_of_reduction shiftExtensionSystem.one hd')⟩
  choose 𝒢' hConfigurationTransport hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, hConfigurationTransport, hcomp, is_projective_step_of_norm_and_dist O'.one (hcomp i₀)
    (x := ((((generatedFamily i₀).mapAlongEmbedding j).mapAlongEmbedding i).mapAlongEmbedding σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (radial_norm_nonneg _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have hLineImageFormula := fun s ↦ hP _ (projective_vector_ne_zero s)
    have hR := projective_line_norm_le_reduction shiftExtensionSystem.one d'.toRankPreservingSubspaceMorphism fun s ↦ Q.F (projectiveDigitVector s)
    change _ ≤ primeFieldSectionNorm (fun s ↦ P.F (projectiveDigitVector s)) ^ 2
    rw [funext hLineImageFormula, show P.f 0 = d'.actOnFiltration2 (Q.F (e p 0)) from hP _ (digit_basis_vector_ne_zero 0), actOnFiltration2,
      rank_morphism_filtration_norm]
    exact hs.trans (pow_le_pow_left₀ (radial_norm_nonneg _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.actOnFiltration2 (Q.F (e p 0)) from hP _ (digit_basis_vector_ne_zero 0), actOnFiltration2,
      actOnFiltration2, ← rank_morphism_map_smul, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (lipschitz_rank_morphism_filtration_map d'.toRankPreservingSubspaceMorphism).dist_le_mul _ _) 2

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.GradedConstraintSystems
open MetricCone CompleteCAT0Space ProjectiveDigitRealization

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
theorem comb_of_push_compat {d : EquivariantRankMorphism a b} {X Y Z : ProjectiveDigitRealization a} {X' Y' Z'} (h : IsRealizationBox X Y Z)
    (hX : d.RelatesRealizations X X') (hY : d.RelatesRealizations Y Y') (integerNodeProjectiveConv : d.RelatesRealizations Z Z') : IsRealizationBox X' Y' Z' := by
  have hc := (hX.compat_of_isDominated hY h.1).1
  have hs := hX.joinVal hY h (is_box_of_box_realization hc)
  exact ⟨hc, integerNodeProjectiveConv.1.trans hs.1.symm, integerNodeProjectiveConv.2.trans hs.2.symm⟩
open EquivariantRankMorphism in
theorem push_preserves_pair_of_neg_inner (d : EquivariantRankMorphism a b) X
    (h : conePairing (d.actOnFiltration2 (X.f 0)) (d.actOnFiltration2 (X.h 0)) = -radialNorm (X.f 0) ^ 2) : d.IsSplitAlongFiltration X :=
  box_eq_zero_of_eq_norm_pairing_le (by rw [actOnFiltration2, actOnFiltration2, rank_morphism_filtration_norm, rank_morphism_filtration_norm, (opposite_box_norm_pairing_dist X.opposite_pairs).1])
    (by rw [h, actOnFiltration2, rank_morphism_filtration_norm])
end Images

inductive ConstraintNode : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty ConstraintNode := ⟨.adj 0⟩
/-- Constructs a sequence visiting every combination and adjoint task infinitely often. -/
theorem exists_cofinal_task_schedule : ∃ τ : ℕ → ConstraintNode, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ConstraintNode
  refine ⟨fun n ↦ f n.unpair.1, fun t m ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

/-- Finite stage of pairwise compatible projective filtration families over an equivariant system. -/
structure CompatStage (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)
  G : ℕ → ProjectiveDigitRealization O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, AreCompatibleRealizations (G i) (G j)
section Snoc
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {G : ℕ → ProjectiveDigitRealization a} {n : ℕ} {W : ProjectiveDigitRealization a}
/-- Extends an indexed sequence of projective families by setting entries above n to W. -/
def snocFamily (G : ℕ → ProjectiveDigitRealization a) (n : ℕ) W i := if i ≤ n then G i else W
theorem snocFamily_of_le {i : ℕ} (h : i ≤ n) : snocFamily G n W i = G i := ite_eq_left h
theorem snocFamily_succ : snocFamily G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem snocFamily_compat (h : ∀ i ≤ n, ∀ j ≤ n, AreCompatibleRealizations (G i) (G j)) (hW : ∀ i ≤ n, AreCompatibleRealizations (G i) W)
    (i j : ℕ) : AreCompatibleRealizations (snocFamily G n W i) (snocFamily G n W j) := by
  unfold snocFamily; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.realizations_compatible_self]
private theorem compat_smul_left {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) (s : ℝ≥0) : AreCompatibleRealizations (s • X) Y :=
  ⟨Y.opposite_pairs.is_split_along_smul h.1 s, Y.opposite_pairs.is_split_along_smul h.2.1 s, Y.opposite_pairs.is_split_along_smul h.2.2.1 s,
    Y.opposite_pairs.is_split_along_smul h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- Predicate asserting that step n+1 of a sequence fulfills a combination or adjoint task. -/
def SatisfiesTask {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (G : ℕ → ProjectiveDigitRealization a) (n : ℕ) : ConstraintNode → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsRealizationBox ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → HasSharpStarComparison (G i) (G (n + 1))
private theorem exists_next_stage_of_compat_witness {n : ℕ} (S : CompatStage K p n) (W : ProjectiveDigitRealization S.O.a) (hW : ∀ i ≤ n, AreCompatibleRealizations (S.G i) W)
    t (h : SatisfiesTask (snocFamily S.G n W) n t) : ∃ (T : CompatStage K p (n + 1)) (d : EquivariantRankMorphism S.O.a T.O.a),
      (∀ i ≤ n, d.RelatesRealizations (S.G i) (T.G i)) ∧ SatisfiesTask T.G n t :=
  ⟨⟨S.O, snocFamily S.G n W, fun i _ j _ ↦ snocFamily_compat S.compat hW i j⟩, (EquivariantRankEmbedding.reductionChain_refl _).inducedRankedMorphism,
    fun i hi ↦ by dsimp only; rw [snocFamily_of_le hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
open Nat in
theorem CompatStage.add_degree_step {n : ℕ} (S : CompatStage K p n) (t : ConstraintNode) : ∃ (T : CompatStage K p (n + 1)) (d : EquivariantRankMorphism S.O.a T.O.a),
    (∀ i ≤ n, d.RelatesRealizations (S.G i) (T.G i)) ∧ SatisfiesTask T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine exists_next_stage_of_compat_witness S (box _ _ hc) (fun k hk ↦ ?_) _ fun _ _ ↦ ?_
      · exact ((is_box_of_box_realization hc).compat_of_isDominated (compat_smul_left (S.compat i hij.1 k hk) _)
          (compat_smul_left (S.compat j hij.2 k hk) _)).symm
      · rw [snocFamily_succ, snocFamily_of_le hij.1, snocFamily_of_le hij.2]; exact is_box_of_box_realization hc
    · exact exists_next_stage_of_compat_witness S (S.G 0) (fun k hk ↦ S.compat k hk 0 n.zero_le) _
        fun hi hj ↦ (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, hStageCompat⟩ := projectiveExtension S.O (fun k : Fin (n + 1) ↦ S.G k) (fun k l ↦
        S.compat k (le_of_lt_succ k.2) l (le_of_lt_succ l.2)) ⟨i, lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k ↦ if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ ↦ ?_⟩, d,
        fun k hk ↦ ?_, fun _ ↦ ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).compat_of_isDominated (hd ⟨l, hl⟩)
          (S.compat k (le_of_lt_succ hk) l (le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.realizations_compatible_self]
      · dsimp only; rw [dite_eq_left (lt_succ_of_le hk)]
        exact hd ⟨k, lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact hStageCompat
    · exact exists_next_stage_of_compat_witness S (S.G 0) (fun k hk ↦ S.compat k hk 0 n.zero_le) _ fun h ↦ (hi h).elim

end Shukta.DigitFiltrations.GradedConstraintSystems
namespace Shukta.DigitFiltrations.GradedConstraintSystems
open MetricCone CompleteCAT0Space ProjectiveDigitRealization

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem exists_from_compatible_truncations (S : ∀ n, CompatStage K p n) (d : ∀ n, EquivariantRankMorphism (S n).O.a (S (n + 1)).O.a)
    (modelTransfer : ∀ n, ∀ i ≤ n, (d n).RelatesRealizations ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (l : ∀ n, EquivariantRankMorphism (S n).O.a Ω.a) (Y : ℕ → ProjectiveDigitRealization Ω.a),
      ∀ n, ∀ i ≤ n, (l n).RelatesRealizations ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := degree_comparison_of_maximality (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → radialNorm (((S n).G i).f 0) = radialNorm (((S i).G i).f 0) ∧
      (l n).actOnFiltration2 (((S n).G i).f 0) = (l i).actOnFiltration2 (((S i).G i).f 0) ∧
      (l n).actOnFiltration2 (((S n).G i).h 0) = (l i).actOnFiltration2 (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(modelTransfer n i h).1, (modelTransfer n i h).2, hl, hl, EquivariantRankMorphism.actOnFiltration2, rank_morphism_filtration_norm]; exact ih
  have keep := fun i ↦ push_preserves_pair_of_neg_inner _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(modelTransfer m i hm).1,
      (modelTransfer m i hm).2, (opposite_box_norm_pairing_dist ((S m).G i).opposite_pairs).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem SatisfiesTask.preserves_extremality {n : ℕ} {S : CompatStage K p (n + 1)} {t} (h : SatisfiesTask S.G n t)
    {Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)} {l : EquivariantRankMorphism S.O.a Ω.a} {Y : ℕ → ProjectiveDigitRealization Ω.a}
    (hl : ∀ i ≤ n + 1, l.RelatesRealizations (S.G i) (Y i)) : SatisfiesTask Y n t := by
  cases t
  exacts [fun a b ↦ comb_of_push_compat (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).preserves_extremality S.O.one (hl _ a.step) (hl _ le_rfl)]

/-- Builds a direct limit family of compatible projective systems realizing a full task schedule. -/
theorem exists_direct_limit_task_family (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (X : ProjectiveDigitRealization O.a) (τ : ℕ → ConstraintNode) :
    ∃ (Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a Ω.a) (Y : ℕ → ProjectiveDigitRealization Ω.a), d.RelatesRealizations X (Y 0) ∧
      (∀ i j, AreCompatibleRealizations (Y i) (Y j)) ∧ ∀ n, SatisfiesTask Y n (τ n) := by
  choose T e modelTransfer done using fun n (S : CompatStage K p n) ↦ S.add_degree_step
  let S : ∀ n, CompatStage K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.realizations_compatible_self⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := exists_from_compatible_truncations S (fun n ↦ e n (S n) (τ n)) fun n ↦ modelTransfer n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).preserves_extremality (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).compat_of_isDominated (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end Shukta.DigitFiltrations.GradedConstraintSystems
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ProjectiveDigitRealization
open Set GradedConstraintSystems in
/-- Produces an extension containing a compatible family closed under rational combinations and adjoints. -/
theorem exists_closed_compat_family (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (X : ProjectiveDigitRealization O.a) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (X' : ProjectiveDigitRealization O'.a) (𝒟 : Set (ProjectiveDigitRealization O'.a)),
      d.RelatesRealizations X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, AreCompatibleRealizations Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        IsRealizationBox ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, HasSharpStarComparison Y P := by
  obtain ⟨τ, hτ⟩ := exists_cofinal_task_schedule
  obtain ⟨Ω, d, Y, hX, hY, hTaskSatisfied⟩ := exists_direct_limit_task_family O X τ
  have hEventuallyAboveIndex : ∀ t m, ∃ n ≥ m, SatisfiesTask Y n t := fun t m ↦ by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, hTaskSatisfied n⟩
  refine ⟨Ω, d, Y 0, range Y, hX, mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := hEventuallyAboveIndex (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := hEventuallyAboveIndex (.adj i) i
    exact ⟨Y (n + 1), mem_range_self _, h hn⟩
private theorem dense_range_nnrat_cast : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (hM : M.totalValuation = 1) {X Y P P' : ProjectiveDigitRealization a}
include hM
private theorem adjoint_of_eqv_left (h : HasSharpStarComparison X P) (e : Eqv X Y) : HasSharpStarComparison Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.conv_triple_eq_self, by rw [← e.S hM, h.eq, scaledMidpointDistance, scaledMidpointDistance, e.projectivePointFiltration]⟩
private theorem le_smul_of_adjoint_scale_eq {l l' c c' : ℝ≥0} (h : HasSharpStarComparison (l • X) P) (h' : HasSharpStarComparison (l' • X) P')
    (hc : AreCompatibleRealizations P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [digit_realization_smul_smul, digit_realization_smul_smul, mul_assoc c, e, ← digit_realization_smul_smul] at up
  exact up.trans down (hc.smul c c')
/-- Sandwiches adjoint projective families under a scale ratio bounded by the prime p. -/
private theorem adjoint_scale_order_sandwich {l l' : ℝ≥0} (h : HasSharpStarComparison (l • X) P) (h' : HasSharpStarComparison (l' • X) P')
    (hc : AreCompatibleRealizations P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : ProjectiveDigitRealization a, IsRealizationBox ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      HasSharpStarComparison Y Q ∧ AreCompatibleRealizations P Q ∧ AreCompatibleRealizations P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' := (h0.trans h₁).ne'
  have hPrimeScaledLevelCondition := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : ProjectiveDigitRealization a}, AreCompatibleRealizations P Q → AreCompatibleRealizations ((p : ℝ≥0) • P) Q := fun hQ ↦ by
    simpa only [digit_realization_one_smul] using hQ.smul p 1
  refine ⟨le_of_scaled_le_of_one_lt_prime_mul hM h'.conv_triple_eq_self h.conv_triple_eq_self hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [digit_realization_one_smul] using le_smul_of_adjoint_scale_eq hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ hPrimeScaledLevelCondition])
  refine le_of_scaled_le_of_one_lt_prime_mul hM ((is_sharp_star_prime_smul_iff hM).2 h.conv_triple_eq_self) h'.conv_triple_eq_self (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [digit_realization_smul_smul]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact le_smul_of_adjoint_scale_eq hM h' h hc.symm (by field_simp)
end Mono
/-- Constructs a dense scaled family from a compatible set closed under combinations and adjoints. -/
theorem nonempty_dense_family_of_closed {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (hM : M.totalValuation = 1) {X}
    {𝒟 : Set (ProjectiveDigitRealization a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, AreCompatibleRealizations Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      IsRealizationBox ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, HasSharpStarComparison Y P) : Nonempty (DenseProjectiveStepFamily X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → HasSharpStarComparison (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, hPickMem, hAdjointRel⟩ := hP W hW
      have e := is_box_of_scaled_copies X q 0; rw [add_zero] at e
      refine ⟨P, hPickMem, fun _ _ ↦ adjoint_of_eqv_left hM hAdjointRel ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq ↦ (hl ⟨q, hq⟩).elim⟩
  choose P hPickMem hPickAdjoint using pick
  have is_projective_step_at_scale : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), HasSharpStarComparison (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact hPickAdjoint _ q rfl
  refine ⟨⟨_, dense_range_nnrat_cast, P, is_projective_step_at_scale, fun l _ ↦ hc X hX _ (hPickMem l),
    fun l _ l' _ ↦ hc _ (hPickMem l) _ (hPickMem l'),
    fun l hl l' hl' ↦ adjoint_scale_order_sandwich hM (is_projective_step_at_scale l hl) (is_projective_step_at_scale l' hl') (hc _ (hPickMem l) _ (hPickMem l'))
      fun s t ↦ ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (hPickMem l) _ (hPickMem l') s t
  obtain ⟨Q, hQ, hWindowLePrimePower⟩ := hP W hW
  exact ⟨W, Q, hsum, hWindowLePrimePower, hc _ (hPickMem l) _ hQ, hc _ (hPickMem l') _ hQ⟩
/-- Constructs an extension carrying a complete valuation table over the pushed projective family. -/
theorem exists_extension_valuation_table (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (X : ProjectiveDigitRealization O.a) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (X' : ProjectiveDigitRealization O'.a),
      d.RelatesRealizations X X' ∧ Nonempty (ProfileRepresentation X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := exists_closed_compat_family O X
  exact ⟨O', d, X', hd, (nonempty_dense_family_of_closed O'.one hX hc hs hP).elim fun P ↦ P.profile_representation O'.one⟩
end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ProjectiveDigitRealization ProjectiveFiltrationSplitting EquivariantFiltrationGeometry
private theorem tendsto_inv_succ_hyperfilter : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
/-- Constructs an extension carrying primal and dual zero-error filtrations satisfying a pairing inequality. -/
theorem exists_ext_dual_sig_comparison (S : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) {X : ProjectiveDigitRealization S.src.a} {X' : ProjectiveDigitRealization S.tgt.a}
    (hX : S.d.RelatesRealizations X X')
    (z : S.tgt.M.F) (hz : ValuedFiltration.IsSplitAlongFiltration X'.V X'.V' z) :
    ∃ (T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) (E : Ext S T) (Φ : ApproximateProjectiveFiltration (X.mapAlongEmbedding E.i) 0) (Ψ : ApproximateProjectiveFiltration (X.mapAlongEmbedding E.i).dual_isDominated 0),
      Φ.IsDiscriminantCoprimePrime E.i ∧ conePairing (T.d.actOnFiltration2 (T.src.a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig)) (E.i'.actOnFiltration2 z) ≤
        conePairing (T.d.actOnFiltration2 Φ.sig) (E.i'.actOnFiltration2 z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ ↦
    exists_primal_dual_approx_pairing_le S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨hLimitFilt, hΦ⟩, -, hpos, hVarBound⟩ := ApproximateProjectiveFiltration.exists_limit_of_valuation_cauchy E tendsto_inv_succ_hyperfilter Φ
  obtain ⟨auxiliaryApproximation, -, ⟨hDualLimitFilt, hΨ⟩, -⟩ := ApproximateProjectiveFiltration.exists_limit_of_valuation_cauchy (E.transportData (matrixDefectLogSum p)) tendsto_inv_succ_hyperfilter Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← map_embedding_dual_realization]
  refine ⟨auxiliaryApproximation, ⟨fun Z ↦ hpos Z (pos · Z), fun Y ↦ hVarBound Y (var · Y)⟩, ?_⟩
  have rowPolynomialPreimage : CAT0SegmentEquality (hyperfilter ℕ) fun n ↦ S.src.a.actOnFiltration2 (finitaryBasisSwap p 0 1) (Ψ n).sig :=
    hDualLimitFilt.tight_of_eventually_eq_slope_measure fun n ↦ RankedSubspaceSystem.map_filtration_slope_measure _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, CAT0SegmentEquality (hyperfilter ℕ) x →
      Tendsto (fun n ↦ conePairing (S.d.actOnFiltration2 (x n)) z) (hyperfilter ℕ)
        (𝓝 (conePairing (T.d.actOnFiltration2 (E.U.lim x)) (E.i'.actOnFiltration2 z))) :=
    fun hx ↦ by
      rw [E.reduction_comm_ultralimit hx, E.target_embedding_eq_ultralimit]
      exact E.U'.ultralimit_extensionality (fun _ ↦ S.tgt.one) (hx.tight_of_eventually_eq_slope_measure fun n ↦ rank_morphism_filtration_distribution _ _) (CAT0SegmentEquality.const z)
  have L := (lim rowPolynomialPreimage).sub tendsto_inv_succ_hyperfilter
  rw [sub_zero, ← E.action_ultraproduct_filtration _ hDualLimitFilt] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim hLimitFilt) le
namespace ProjectiveFiltrationModel
variable (σ : ProjectiveFiltrationModel K p)
/-- The squared energy of any valuation table entry equals its weight functional on the table measure. -/
theorem valuation_table_energy_sq_eq {Y γ} (h : σ.HasValuationTableEntry Y γ) : Y.S ^ 2 = γ.profileRoundingEnergy σ.B.m := by
  have hc : ∀ i k, AreCompatibleRealizations (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, realizations_compatible_self]
  choose Φ _ _ pairCompatibility _ using fun n : ℕ ↦
    exists_primal_dual_approx_of_family σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := ApproximateProjectiveFiltration.exists_limit_of_valuation_cauchy E tendsto_inv_succ_hyperfilter Φ
  have sq := (σ.push E.toExt).energy_sq_eq_weight_integral (h.push E.toExt) Φ' (hK σ.X (pairCompatibility · 1) 2 le_rfl)
  rwa [star_norm_embedding_eq σ.S.src.one, ProfileRepresentation.mapped_profile_measure] at sq
open BoundedMeasurableProfile ProfileRepresentation in
/-- Forces the pushed split component to equal the table pair element from a dual pairing inequality. -/
private theorem push_split_eq_table_pair_of_dual_le {l} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0)
    (Ψ : ApproximateProjectiveFiltration (l • σ.dual_isDominated.X) 0)
    (h : conePairing (σ.S.d.actOnFiltration2 (σ.S.src.a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig))
        (σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0) ≤
      conePairing (σ.S.d.actOnFiltration2 Φ.sig) (σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0)) :
    σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage = σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0 := by
  obtain ⟨n1, -, -, hSigSplitEq, hSplitOrth⟩ := σ.exact_split_of_norm_sq_eq hl Φ
  obtain ⟨-, -, -, hDualSigSplitEq, hDualSplitOrth⟩ := σ.dual_isDominated.exact_split_of_norm_sq_eq (by simpa using hl) Ψ
  set γ := const (p := p) l
  have approx_tensor_pow := isTableOrthogonal_table_pair_of_ne σ.B γ.roundingShortfall γ.roundingExcess zero_ne_one
  have hDualPairEq : σ.dual_isDominated.B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 = σ.B.realizeFiltration γ.roundingShortfall γ.roundingExcess 1 := by
    simp only [realizeFiltration, dual_profile_apply, dual_realization_vector_basis, dual_realization_dual_basis]
    exact cone_box_comm _ _
  have e1 := (σ.B.mixed_profile_coords_are_opposite γ.roundingExcess γ.roundingShortfall 1).pairing_sum_le_pairing_box (IsTableOrthogonal.realizeFiltration (fun δ ↦ hSplitOrth δ 1 le_rfl) _ _).1
    (approx_tensor_pow.realizeFiltration _ _).1
  rw [← hSigSplitEq, (approx_tensor_pow.realizeFiltration _ _).2, add_zero] at e1
  rw [EquivariantRankMorphism.filtration_map_commutes_with_action] at h
  change conePairing (σ.S.tgt.a.actOnFiltration2 _ (σ.dual_isDominated.S.d.actOnFiltration2 Ψ.sig)) _ ≤ _ at h
  rw [hDualSigSplitEq, hDualPairEq, group_act_box, act_shift_table_pair_one_eq_zero] at h
  refine eq_of_norm_sq_sum_le_pairing (le_of_eq ?_) ?_
  · rw [EquivariantRankMorphism.actOnFiltration2, rank_morphism_filtration_norm, n1, σ.valuation_table_energy_sq_eq (σ.hasValuationTableEntry_const_smul l), ← σ.B.norm_sq_mixed_rounding_coords σ.S.tgt.one γ 0,
      norm_sq_mixed_coords_eq_integral, norm_sq_mixed_coords_eq_integral]
    congr 1
    ext
    ring
  · rw [cone_pairing_comm, ← e1, cone_pairing_comm]
    refine le_trans ?_ h
    rw [cone_pairing_comm]
    refine le_trans (le_of_eq ?_) (pairing_sum_le_pairing_box _ _ _)
    rw [cone_pairing_self, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← act_shift_table_pair_one_eq_zero, inner_group_act_eq, cone_pairing_comm, ← hDualPairEq]
    exact (IsTableOrthogonal.realizeFiltration (B := σ.dual_isDominated.B) (fun δ ↦ hDualSplitOrth δ 1 le_rfl) _ _).2
open ProfileRepresentation BoundedMeasurableProfile in
/-- Constructs an extension with a zero-error filtration whose pushed split equals the table pair element. -/
theorem exists_ext_exact_split_witness {l} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) (E : Ext σ.S T) (Φ : ApproximateProjectiveFiltration ((l • σ.X).mapAlongEmbedding E.i) 0), Φ.IsDiscriminantCoprimePrime E.i ∧
      T.d.actOnFiltration2 Φ.adjustedBasisAverage = (σ.push E).B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0 := by
  set γ := const (p := p) l
  have hc := fun δ ↦ (σ.B.compat_of_isDominated δ γ).congr ⟨rfl, rfl⟩ (σ.B.profile_image_const_eqv_smul l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := exists_ext_dual_sig_comparison σ.S (σ.modelTransfer.smul l) (σ.B.realizeFiltration γ.roundingShortfall γ.roundingExcess 0)
    ((l • σ.X').plane_filtrations_are_opposite.is_split_along_box
      (by simpa [projectiveDigitVector, f] using ((hc γ.roundingShortfall).plane_parallel_set_contains_point_data (0 : ZMod p)).2.1)
      ((hc γ.roundingExcess).plane_parallel_set_contains_point_data OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := exists_approx_filt_eq_sig_of_eq (map_embedding_smul E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    exists_approx_filt_eq_sig_of_eq ((congrArg ProjectiveDigitRealization.dual_isDominated (map_embedding_smul E.i l σ.X)).trans (dual_realization_smul l _)) Ψ
  have realizeFiltration : (σ.push E).B.realizeFiltration γ.roundingShortfall γ.roundingExcess 0 = E.i'.actOnFiltration2 (σ.B.realizeFiltration γ.roundingShortfall γ.roundingExcess 0) := by
    rw [realizeFiltration, realizeFiltration, profile_map_apply, profile_map_apply]
    exact (map_filtration_convolution _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).push_split_eq_table_pair_of_dual_le (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, realizeFiltration]; exact le)
private theorem valuation_limit_comparison {l} (hl : 0 < l) {G γ} (h : σ.HasValuationTableEntry G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, IsRealizationBox (l • σ.X) (ε • G) Y₁ ∧ IsRealizationBox (ε • G) Y₂ (l • σ.X) ∧
      σ.HasValuationTableEntry Y₁ ((BoundedMeasurableProfile.const l).add (γ.smul ε)) ∧ σ.HasValuationTableEntry Y₂ ((BoundedMeasurableProfile.const l).subNonnegativeProfile (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := ProfilePairingBounds.profileQuantile_bounded_on_Ioc γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 ↦ ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.hasValuationTableEntry_const_smul l).compat.symm
  have hG' : AreCompatibleRealizations (ε • G) σ.X := by simpa only [digit_realization_one_smul] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.RelatesRealizations (ε • G) (σ.B.filtrationEntropyProfile (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ ↦ rfl
    exact (h.modelTransfer.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have hEpsScaleLe := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, hSubEntry⟩ :=
    (hG.smul ε).trans (by rw [digit_realization_smul_smul]; exact scaled_realization_le_of_le σ.X hEpsScaleLe) hc.symm
  refine ⟨_, Y₂, is_box_of_box_realization hc, hSubEntry, ⟨((is_box_of_box_realization hc).compat_of_isDominated hX hG').symm, ?_⟩,
    ⟨(hSubEntry.compatible_complement_of_box hG' hX).symm, ?_⟩⟩
  · exact (σ.hasValuationTableEntry_const_smul l).modelTransfer.joinVal cG (is_box_of_box_realization hc) (σ.B.add _ _ _ fun _ ↦ rfl)
  · exact cG.box_complement_eq (σ.hasValuationTableEntry_const_smul l).modelTransfer hSubEntry (σ.B.is_profile_sum_of_eq_add_on fun μ hμ ↦ (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
/-- Every dominated projective family is compatible with an admissible zero-error projective filtration. -/
theorem dominated_compat_of_zero_proj_filt {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) {G γ} (h : σ.HasValuationTableEntry G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : RankedSubspaceSystem.{0} K} {a' : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (i : EquivariantRankEmbedding σ.S.src.a a')
    (Φ : ApproximateProjectiveFiltration ((l • σ.X).mapAlongEmbedding i) 0) (hΦ : Φ.IsDiscriminantCoprimePrime i) :
    Φ.IsParallelCompatible (G.mapAlongEmbedding i) 0 := by
  have hN := (ambient_rank_eq_of_rank_morphism i.inducedRankedMorphism.toRankPreservingSubspaceMorphism).trans σ.S.src.one
  have hc :=
    (map_embedding_compatible_iff i).2 (by simpa only [digit_realization_one_smul] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * integratedDegreeDefect ((G.mapAlongEmbedding i).f 0) ((G.mapAlongEmbedding i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_sublinear_upper_bound (D := 4 * ((p + 1) * radialNorm ((G.mapAlongEmbedding i).f 0)) ^ 2)
      (tendsto_integral_rounding_second_diff σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.valuation_limit_comparison hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := second_diff_energy_le_defect hN (push_comb_relation s₁ i) (push_comb_relation s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [star_norm_embedding_eq σ.S.src.one, star_norm_embedding_eq σ.S.src.one, star_norm_embedding_eq σ.S.src.one, σ.valuation_table_energy_sq_eq h₁, σ.valuation_table_energy_sq_eq h₂,
      σ.valuation_table_energy_sq_eq (σ.hasValuationTableEntry_const_smul l), map_embedding_smul i ε G, integratedDegreeDefect, f, ProjectiveDigitRealization.h, smul_realization_vector_apply, smul_realization_covector_apply,
      cone_pairing_smul_right, cone_pairing_smul_right, radial_norm_smul] at b
    rw [integratedDegreeDefect, f, ProjectiveDigitRealization.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := orth_level_two_H0_of_compat hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := span_pair_compatible_of_two_coords hc (by rw [(push_proj_family_V_V_prime G i).1]; exact hΦ.1 G.V)
    (by rw [(push_proj_family_V_V_prime G i).2]; exact hΦ.1 G.V')
  have o := is_opposite_basis_filtrations (G.mapAlongEmbedding i) 0
  have h1 :=
    orth_level_one_of_zero_and_V ((o.is_split_along_iff_pairing_sum_zero _).2 (le_antisymm (o.pairing_opposite_add_nonpos _) (by rw [integratedDegreeDefect] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact pairing_defect_nonpos_of_orth h1
  · exact pairing_defect_nonpos_of_orth h2
end ProjectiveFiltrationModel

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.LiftedLineExtension
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ProjectiveDigitRealization
theorem equivariant_hom_ext_app {G : Type} [Group G] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction G M} {b : SubspaceSystemAction G N}
    {i j : EquivariantRankEmbedding a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
/-- Produces a dense sequence of nonnegative scales admissible for a finite measure. -/
theorem exists_dense_admissible_scales (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, IsRegularRoundingLevel p m (l n) := by
  obtain ⟨t, scalarExtensionGaloisAction, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ ↦ isOpen_compl_singleton)
    (countable_nonregular_rounding_levels (p := p) m) fun x _ ↦ dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n ↦ not_not.1 fun h ↦ Set.mem_iInter₂.1 (scalarExtensionGaloisAction ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
/-- Lifts the adjoint relation from valuation table entries back to compatible projective families. -/
theorem adjoint_of_table_adjoint {σ : ProjectiveFiltrationModel K p} {Y P γ δ} (hY : σ.HasValuationTableEntry Y γ) (hP : σ.HasValuationTableEntry P δ) (hc : AreCompatibleRealizations Y P)
    (hu : P.IsSharpStar) (h : HasSharpStarComparison (σ.B.filtrationEntropyProfile γ) (σ.B.filtrationEntropyProfile δ)) : HasSharpStarComparison Y P := by
  have e := hY.modelTransfer.compat_of_isDominated hP.modelTransfer hc
  have n : ∀ {Z γ}, σ.HasValuationTableEntry Z γ → radialNorm ((σ.B.filtrationEntropyProfile γ).f 0) ^ 2 = radialNorm (Z.f 0) ^ 2 := fun h ↦
    (cone_pairing_self _).symm.trans ((h.modelTransfer.compat_of_isDominated h.modelTransfer (realizations_compatible_self _)).2.trans (cone_pairing_self _))
  have hS := (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1
    ((σ.valuation_table_energy_sq_eq hY).trans (σ.B.energy_sq_eq_profile_rounding_energy σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← scaledMidpointDistance, ← scaledMidpointDistance, scaled_midpoint_dist_sq_eq hc, scaled_midpoint_dist_sq_eq e.1, e.2, n hY, n hP]
structure Over (σ τ : ProjectiveFiltrationModel K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.mapAlongEmbedding E.i
  filtrationEntropyProfile : ∀ γ, τ.B.filtrationEntropyProfile γ = (σ.B.filtrationEntropyProfile γ).mapAlongEmbedding E.i'
theorem over_push_model (σ : ProjectiveFiltrationModel K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.profile_map_apply σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.hasValuationTableEntry_of_over {σ τ : ProjectiveFiltrationModel K p} {E} (h : Over σ τ E) {Y γ} (hY : σ.HasValuationTableEntry Y γ) :
    τ.HasValuationTableEntry (Y.mapAlongEmbedding E.i) γ :=
  ⟨by rw [h.X]; exact (map_embedding_compatible_iff E.i).2 hY.compat, by rw [h.filtrationEntropyProfile]; exact E.preserves_extremality hY.modelTransfer⟩
/-- Constructs a direct limit of a countable tower of projective filtration models. -/
theorem exists_direct_limit_model_chain (s : ℕ → ProjectiveFiltrationModel K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : ProjectiveFiltrationModel K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : ProjectiveDigitRealization (s n).S.src.a), (Y.mapAlongEmbedding (E n).i).mapAlongEmbedding (L (n + 1)).i = Y.mapAlongEmbedding (L n).i := by
  obtain ⟨T, L, hL⟩ := exists_compatible_extension_limit (fun n ↦ (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨equivariant_hom_ext_app (hL n).1, equivariant_hom_ext_app (hL n).2⟩
  have hX n : (s n).X.mapAlongEmbedding (L n).i = (s 0).X.mapAlongEmbedding (L 0).i ∧
      ∀ γ, ((s n).B.filtrationEntropyProfile γ).mapAlongEmbedding (L n).i' = ((s 0).B.filtrationEntropyProfile γ).mapAlongEmbedding (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ ↦ rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ ↦ by rw [(h n).filtrationEntropyProfile, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n ↦ ⟨(hX n).1.symm, fun γ ↦
    ((s 0).B.profile_map_apply (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y ↦ congrArg Y.mapAlongEmbedding (k n).1⟩

end Shukta.DigitFiltrations.LiftedLineExtension
end
end
end
