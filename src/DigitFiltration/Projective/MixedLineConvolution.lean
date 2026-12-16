module

public import DigitFiltration.Projective.OffDiagonalConvolution
import Filtration.Valued.OppositePairings

/-! Defines mixed primal-dual lines and identifies crossed convolutions through a common shift formed from the two spans. -/

@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveComparison
open MetricCone ProjectiveDigitRealization DigitRealizationLemmas
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {X Z : ProjectiveDigitRealization a}

theorem line_compatible_with_half_span_pair (h : AreCompatibleRealizations Z X) (s) {c : ℝ≥0} :
    FlatLocus (c • X.V) (c • X.V') (Z.projectivePointFiltration s) :=
  (X.plane_filtrations_are_opposite.to_param_constraints (h.plane_parallel_set_contains_point_data s).1).flat_locus_smul_directions _

theorem half_spans_compatible_with_half_pair (h : AreCompatibleRealizations Z X) (c : ℝ≥0) :
    FlatLocus (c • X.V') (c • X.V) (c • Z.V) ∧ FlatLocus (c • X.V') (c • X.V) (c • Z.V') := by
  have k := fun s ↦ (h.plane_parallel_set_contains_point_data s).2
  have k₀ := k (0 : ZMod p)
  rw [standard_line_zero_eq_basis, dual_projective_zero_eq_second] at k₀
  constructor <;> refine (((X.plane_filtrations_are_opposite.to_param_constraints (X.plane_filtrations_are_opposite.is_split_along_box ?_ ?_)).smul c).flat_locus_smul_directions c).symm
  exacts [k₀.1, (k OnePoint.infty).1, (k OnePoint.infty).2, k₀.2]

/-- Convolves half the primal span of the first configuration with half the dual span of the second. -/
abbrev mixedSpanShift (Z X : ProjectiveDigitRealization a) := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem primal_conv_dual_eq_line_conv_shift (h : AreCompatibleRealizations Z X) (s t) :
    Z.F (projectiveDigitVector s) ⊞₂ X.H (projectiveDigitCovector t) = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t ⊞₂ mixedSpanShift Z X := by
  rw [← (Z.point_box_half_plane_eq_components s).1, ← (X.point_box_half_plane_eq_components t).2, FlatLocus.box_translate_swap_middle (Z.plane_filtrations_are_opposite.smul _)
    (X.plane_filtrations_are_opposite.symm.smul _) (line_compatible_with_half_span_pair Z.realizations_compatible_self s) (line_compatible_with_half_span_pair h.symm t) (line_compatible_with_half_span_pair h s).symm
    (line_compatible_with_half_span_pair X.realizations_compatible_self t).symm (half_spans_compatible_with_half_pair h _).1]

/-- Convolves a primal filtration at the vector with a dual filtration chosen to pair nontrivially with that vector. -/
def mixedProjectiveLine (Z X : ProjectiveDigitRealization a) d := Z.F d ⊞₂ X.H (Classical.epsilon fun φ ↦ IsFiniteNonzeroCovector p φ ∧ φ d ≠ 0)

section
variable (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X)
include hf h
theorem IsOffDiagonalConvConstant.constraintProjection {d φ φ'}
    (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ') (hd : φ d = 1) (hd' : φ' d = 1) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rcases eq_or_ne φ φ' with rfl | ne
  · rfl
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 ne
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d, (φ v - φ' v)⁻¹ • (v - φ v • d)] ![φ, φ - φ'] (Fin.forall_fin_two.2 ⟨hφ, sub_ne_zero.2 ne, (ProjectivePlanePairs.finiteCovectorSubmodule p).sub_mem hφ.2 hφ'.2⟩)
    (by simp [Fin.forall_fin_two, hd, hd', sub_ne_zero.2 hv])
  have h₀ : g.1 (e p 0) = d := (hg 0).1
  have e₁ : X.H φ = _ := (congrArg X.H (hg 0).2.symm).trans (X.covector_equivariant g (projectiveDigitCovector OnePoint.infty) (projective_covector_is_finite _)).symm
  have e₂ : X.H φ' = a.actOnFiltration2 g (X.H (projectiveDigitCovector (1 : ZMod p))) := by
    rw [X.covector_equivariant g _ (projective_covector_is_finite _), projective_functional_one]
    simpa [LinearMap.sub_comp] using congrArg X.H (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).symm
  rw [e₁, e₂, ← h₀, ← Z.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← filtration_action_convolution, ← filtration_action_convolution, ← standard_line_zero_eq_basis,
    primal_conv_dual_eq_line_conv_shift h, primal_conv_dual_eq_line_conv_shift h, hf _ _ _ onePoint_zero_ne_infty zero_ne_one']

theorem IsOffDiagonalConvConstant.mixed_line_eq_of_functional_nonzero {d φ} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) :
    mixedProjectiveLine Z X d = Z.F d ⊞₂ X.H φ := by
  have k := Classical.epsilon_spec (p := fun φ ↦ IsFiniteNonzeroCovector p φ ∧ φ d ≠ 0) ⟨φ, hφ, hd⟩
  rw [mixedProjectiveLine, ← X.covector_smul_invariant _ φ (inv_ne_zero hd), ← X.covector_smul_invariant _ _ (inv_ne_zero k.2)]
  exact hf.constraintProjection h (k.1.smul (inv_ne_zero k.2)) (hφ.smul (inv_ne_zero hd)) (by simp [k.2]) (by simp [hd])

theorem IsOffDiagonalConvConstant.mixed_line_basis_eq (i) : mixedProjectiveLine Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.mixed_line_eq_of_functional_nonzero h (coordinate_covector_is_finite i) (by simp)
def IsOffDiagonalConvConstant.sumThresholdSup : PrimalDigitRealization a where
  F := mixedProjectiveLine Z X
  vector_equivariant g d hd := by
    obtain ⟨n, hn⟩ := exists_coord_ne_zero_of_vector_ne_zero hd
    rw [hf.mixed_line_eq_of_functional_nonzero h (coordinate_covector_is_finite n) hn, filtration_action_convolution, Z.vector_equivariant g d hd, X.covector_equivariant g _ (coordinate_covector_is_finite n),
      hf.mixed_line_eq_of_functional_nonzero h ((coordinate_covector_is_finite n).contragredientAction g) (by simpa using hn)]
  vector_smul_invariant c d hc := by simp [mixedProjectiveLine, hc, Z.vector_smul_invariant c d hc]
  mean := by simp [hf.mixed_line_basis_eq h, ValuedFiltration.slope_moment_box_add, Z.mean, X.dual_realization_mean_zero (coordinate_covector_is_finite 0)]
  basis_vector_pairing_zero := by
    simp only [hf.mixed_line_basis_eq h]
    exact pairing_box_box_eq_zero_of_cross_zero Z.opposite_pairs X.opposite_pairs.symm h.1.symm Z.realizations_compatible_self.2.2.1 h.symm.2.2.2 h.2.2.1.symm X.realizations_compatible_self.2.2.2.symm
      Z.basis_vector_pairing_zero (basis_mixed_pairing_eq_zero_of_ne h zero_ne_one) (by rw [cone_pairing_comm, basis_mixed_pairing_eq_zero_of_ne h one_ne_zero]) X.basis_dual_pairing_zero
  vector_basis_shear_box := by
    have B := box_opposite_pairs_in_common_flat (X.plane_filtrations_are_opposite.symm.smul (1 / 2)) (Z.plane_filtrations_are_opposite.smul _) (half_spans_compatible_with_half_pair h _).1 (half_spans_compatible_with_half_pair h _).2
    have k' := fun s t ↦ B.2 _ ((line_compatible_with_half_span_pair h s).box (X.plane_filtrations_are_opposite.smul _) (line_compatible_with_half_span_pair X.realizations_compatible_self t)).symm
      ((line_compatible_with_half_span_pair Z.realizations_compatible_self s).box (Z.plane_filtrations_are_opposite.smul _) (line_compatible_with_half_span_pair h.symm t))
    have k : ∀ s t, s ≠ t → mixedProjectiveLine Z X (projectiveDigitVector s) ⊞₂ mixedProjectiveLine Z X (projectiveDigitVector t) = _ :=
      fun s t hst ↦ by
        rw [hf.mixed_line_eq_of_functional_nonzero h (projective_covector_is_finite t) (mt projective_covector_eval_eq_zero_iff.1 hst.symm),
          hf.mixed_line_eq_of_functional_nonzero h (projective_covector_is_finite s) (mt projective_covector_eval_eq_zero_iff.1 hst), primal_conv_dual_eq_line_conv_shift h,
          primal_conv_dual_eq_line_conv_shift h, FlatLocus.box_translate_swap_middle B.1 B.1 (k' s t) (k' t s) (k' s t) (k' t s) (mem_flat_locus_of_box_eq_zero B.1),
          (box_opposite_pairs_in_common_flat (X.projective_point_filtrations_opposite hst.symm) (Z.projective_point_filtrations_opposite hst) (line_compatible_with_second_of_ne h hst.symm)
            (line_compatible_with_first_of_ne h hst.symm)).1, box_zero_left]
    rw [← projective_vector_one, ← standard_line_zero_eq_basis]
    exact (k _ _ onePoint_infty_ne_one.symm).trans (k _ _ onePoint_zero_ne_infty).symm
end

theorem IsOffDiagonalConvConstant.le (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X) : Le X Z := by
  have hQ : ∀ i, (hf.sumThresholdSup h).F (e p i) = _ := hf.mixed_line_basis_eq h
  have hQ' : ∀ i, (hf.dual_isDominated.sumThresholdSup h.dual_isDominated).F (e p i) = Z.h i ⊞₂ X.f i := fun i ↦ (hf.dual_isDominated.mixed_line_basis_eq h.dual_isDominated i).trans (by simp)
  have c := X.realizations_compatible_self
  obtain ⟨D, hF, hH⟩ := exists_realization_of_primal_and_dual (hf.sumThresholdSup h) (hf.dual_isDominated.sumThresholdSup h.dual_isDominated)
    (hQ 0 ▸ hQ' 0 ▸ X.opposite_pairs.symm.box Z.opposite_pairs h.1.symm h.2.1.symm)
    (hQ 0 ▸ hQ' 1 ▸ pairing_box_box_eq_zero_of_cross_zero Z.opposite_pairs X.opposite_pairs.symm h.1.symm Z.realizations_compatible_self.2.2.2 h.symm.2.2.1 h.2.2.2.symm
        c.2.2.1.symm Z.basis_vector_dual_pairing_zero (basis_vector_pairing_eq_zero_of_ne h zero_ne_one) (basis_dual_pairing_eq_zero_of_ne h.symm zero_ne_one)
        (by rw [cone_pairing_comm, basis_mixed_pairing_eq_zero_of_ne c one_ne_zero]))
  have hD : ∀ i, D.f i = _ := fun i ↦ (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = _ := fun i ↦ (hH _ (coordinate_covector_is_finite i)).trans (by rw [coeff_vector_coordinate_covector, hQ'])
  exact ⟨D, IsRealizationBox.symm ⟨⟨hD 0 ▸ X.opposite_pairs.is_split_along_box h.1 c.2.1, hD' 0 ▸ X.opposite_pairs.is_split_along_box h.2.1 c.1,
    hD 1 ▸ X.opposite_pairs.is_split_along_box h.2.2.1 c.2.2.2, hD' 1 ▸ X.opposite_pairs.is_split_along_box h.2.2.2 c.2.2.1⟩,
    by rw [hD, X.opposite_pairs.symm.box_box_opposite_cancel h.1.symm], by rw [hD', X.opposite_pairs.box_box_opposite_cancel h.2.1]⟩⟩

end Shukta.DigitFiltrations.ProjectiveComparison
