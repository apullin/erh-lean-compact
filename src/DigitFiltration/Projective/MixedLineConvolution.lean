module

public import DigitFiltration.Projective.OffDiagonalConvolution
import Filtration.Valued.OppositePairings

/-! Defines mixed primal-dual lines and identifies crossed convolutions through a common shift formed from the two spans. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveComparison
open MetricCone CompleteCAT0Space ProjectiveDigitRealization
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {X Y Z : ProjectiveDigitRealization a}

theorem line_compatible_with_half_span_pair (h : AreCompatibleRealizations Z X) (s) :
    FlatLocus ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.projectivePointFiltration s) :=
  (X.plane_filtrations_are_opposite.is_split_along_iff_flat_locus.1 (h.plane_parallel_set_contains_point_data s).1).flat_locus_smul_directions _

theorem half_spans_compatible_with_half_pair (h : AreCompatibleRealizations Z X) :
    FlatLocus ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    FlatLocus ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s ↦ (h.plane_parallel_set_contains_point_data s).2
  have eventually_base_compatible_with_extension := X.plane_filtrations_are_opposite.is_split_along_box (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have hDualPairCompatibility := X.plane_filtrations_are_opposite.is_split_along_box (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [standard_line_zero_eq_basis, dual_projective_zero_eq_second] at eventually_base_compatible_with_extension hDualPairCompatibility
  exact ⟨((X.plane_filtrations_are_opposite.is_split_along_iff_flat_locus.1 eventually_base_compatible_with_extension).smul _).flat_locus_smul_directions _,
    ((X.plane_filtrations_are_opposite.is_split_along_iff_flat_locus.1 hDualPairCompatibility).smul _).flat_locus_smul_directions _⟩

/-- Convolves half the primal span of the first configuration with half the dual span of the second. -/
def mixedSpanShift (Z X : ProjectiveDigitRealization a) := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem primal_conv_dual_eq_line_conv_shift (h : AreCompatibleRealizations Z X) (s t) :
    Z.F (projectiveDigitVector s) ⊞₂ X.H (projectiveDigitCovector t) = (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t) ⊞₂ mixedSpanShift Z X := by
  rw [← (Z.point_box_half_plane_eq_components s).1, ← (X.point_box_half_plane_eq_components t).2, FlatLocus.box_translate_swap_middle (Z.plane_filtrations_are_opposite.smul _)
    (X.plane_filtrations_are_opposite.symm.smul _) (line_compatible_with_half_span_pair Z.realizations_compatible_self s) (line_compatible_with_half_span_pair h.symm t) (line_compatible_with_half_span_pair h s).symm
    (line_compatible_with_half_span_pair X.realizations_compatible_self t).symm (half_spans_compatible_with_half_pair h).1.symm, mixedSpanShift]

open FlatLocus in
/-- The convolution of the two crossed primal and dual terms is the convolution of two copies of the mixed span shift. -/
theorem crossed_primal_dual_conv_eq_shift (h : AreCompatibleRealizations Z X) {s t} (hst : s ≠ t) :
    (Z.F (projectiveDigitVector s) ⊞₂ X.H (projectiveDigitCovector t)) ⊞₂ (Z.F (projectiveDigitVector t) ⊞₂ X.H (projectiveDigitCovector s)) =
      mixedSpanShift Z X ⊞₂ mixedSpanShift Z X := by
  have o : mixedSpanShift Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (box_opposite_pairs_in_common_flat (X.plane_filtrations_are_opposite.symm.smul _) (Z.plane_filtrations_are_opposite.smul _) (half_spans_compatible_with_half_pair h).1.symm (half_spans_compatible_with_half_pair h).2.symm).1
  have k := fun s t ↦
    (box_opposite_pairs_in_common_flat (X.plane_filtrations_are_opposite.symm.smul _) (Z.plane_filtrations_are_opposite.smul _) (half_spans_compatible_with_half_pair h).1.symm (half_spans_compatible_with_half_pair h).2.symm).2 _
      (box (X.plane_filtrations_are_opposite.smul _) (line_compatible_with_half_span_pair h s) (line_compatible_with_half_span_pair X.realizations_compatible_self t)).symm
      (box (Z.plane_filtrations_are_opposite.smul _) (line_compatible_with_half_span_pair Z.realizations_compatible_self s) (line_compatible_with_half_span_pair h.symm t))
  rw [primal_conv_dual_eq_line_conv_shift h, primal_conv_dual_eq_line_conv_shift h, box_translate_swap_middle o o (k s t) (k t s) (k s t) (k t s) (mem_flat_locus_of_box_eq_zero o),
    (box_opposite_pairs_in_common_flat (X.projective_point_filtrations_opposite hst.symm) (Z.projective_point_filtrations_opposite hst) (line_compatible_with_second_of_ne h hst.symm) (line_compatible_with_first_of_ne h hst.symm)).1,
    box_zero_left]

theorem IsOffDiagonalConvConstant.proj_plane_conv_norm_sq_le (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X) {s t u} (hst : s ≠ t) (hThirdDirectionNe : s ≠ u) :
    Z.F (projectiveDigitVector s) ⊞₂ X.H (projectiveDigitCovector t) = Z.F (projectiveDigitVector s) ⊞₂ X.H (projectiveDigitCovector u) := by
  rw [primal_conv_dual_eq_line_conv_shift h, primal_conv_dual_eq_line_conv_shift h, hf s t u hst hThirdDirectionNe]

/-- Simultaneously realizes a chosen vector and two distinct normalized functionals by a coordinate group action. -/
theorem exists_act_basis_and_two_functionals {d} {φ φ' : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = d ∧ contragredientAction g (coordinateCovector p 0) = φ ∧
      contragredientAction g (coordinateCovector p 0 - coordinateCovector p 1) = φ' := by
  obtain ⟨v, statusFlagWeight⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ statusFlagWeight]⟩
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d, w - φ w • d] ![φ, φ - φ'] (fun i ↦ by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn ↦ by simp [hn.1, hn.2]⟩])
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem IsOffDiagonalConvConstant.constraintProjection (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X) {d} {φ φ' : DigitCovector p}
    (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.covector_smul_invariant _ φ (inv_ne_zero hd), ← X.covector_smul_invariant _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_act_basis_and_two_functionals (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.proj_plane_conv_norm_sq_le h onePoint_zero_ne_infty (zero_ne_one' (p := p))
  have e₁ :=
    (congrArg X.H h₁.symm).trans (X.covector_equivariant g (projectiveDigitCovector OnePoint.infty) (projective_covector_is_finite _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.actOnFiltration2 g (X.H (projectiveDigitCovector ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.covector_equivariant g _ (projective_covector_is_finite _), projective_functional_one]; exact congrArg X.H h₂.symm
  rw [standard_line_zero_eq_basis] at key; rw [e₁, e₂, ← h₀, ← Z.vector_equivariant g _ (digit_basis_vector_ne_zero 0), ← filtration_action_convolution, ← filtration_action_convolution, key]

/-- Chooses an admissible coordinate functional taking a nonzero value on the given nonzero vector. -/
def chooseNonvanishingFunctional d := Classical.epsilon fun φ ↦ IsFiniteNonzeroCovector p φ ∧ φ d ≠ 0
theorem chosen_functional_valid_and_nonzero {d} (hd : d ≠ 0) : IsFiniteNonzeroCovector p (chooseNonvanishingFunctional d) ∧ chooseNonvanishingFunctional d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : DigitCovector p ↦ IsFiniteNonzeroCovector p φ ∧ φ d ≠ 0)
    ⟨coordinateCovector p n, coordinate_covector_is_finite n, hn⟩

/-- Convolves a primal filtration at the vector with a dual filtration chosen to pair nontrivially with that vector. -/
def mixedProjectiveLine (Z X : ProjectiveDigitRealization a) d := Z.F d ⊞₂ X.H (chooseNonvanishingFunctional d)

section PrimalDigitRealization
variable (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X)
include hf h
theorem IsOffDiagonalConvConstant.mixed_line_eq_of_functional_nonzero {d : DigitVector p} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) :
    mixedProjectiveLine Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.constraintProjection h (chosen_functional_valid_and_nonzero hd₀).1 hφ (chosen_functional_valid_and_nonzero hd₀).2 hd

theorem IsOffDiagonalConvConstant.mixed_line_basis_eq (i : ℕ) : mixedProjectiveLine Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.mixed_line_eq_of_functional_nonzero h (coordinate_covector_is_finite i) (by simp)

theorem IsOffDiagonalConvConstant.act_mixed_projective_line (g : finitaryDigitAutomorphisms p) (d) (hd : d ≠ 0) :
    a.actOnFiltration2 g (mixedProjectiveLine Z X d) = mixedProjectiveLine Z X (g.1 d) := by
  obtain ⟨hφ, hFunctionalValue⟩ := chosen_functional_valid_and_nonzero hd
  rw [mixedProjectiveLine, filtration_action_convolution, Z.vector_equivariant g d hd, X.covector_equivariant g _ hφ]
  exact (hf.mixed_line_eq_of_functional_nonzero h (hφ.contragredientAction g) (by simpa using hFunctionalValue)).symm

theorem IsOffDiagonalConvConstant.mixed_projective_line_smul (c : ZMod p) (d) (hc : c ≠ 0) : mixedProjectiveLine Z X (c • d) = mixedProjectiveLine Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, hFunctionalValue⟩ := chosen_functional_valid_and_nonzero hd
  rw [hf.mixed_line_eq_of_functional_nonzero h hφ (by simp [hFunctionalValue, hc]), Z.vector_smul_invariant c d hc, mixedProjectiveLine]

theorem IsOffDiagonalConvConstant.mixed_line_add_conv_eq : mixedProjectiveLine Z X (e p 0 + e p 1) ⊞₂ mixedProjectiveLine Z X (e p 1) =
    mixedProjectiveLine Z X (e p 0) ⊞₂ mixedProjectiveLine Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → mixedProjectiveLine Z X (projectiveDigitVector s) ⊞₂ mixedProjectiveLine Z X (projectiveDigitVector t) = mixedSpanShift Z X ⊞₂ mixedSpanShift Z X :=
    fun s t hst ↦ by
      rw [hf.mixed_line_eq_of_functional_nonzero h (projective_covector_is_finite t) (mt projective_covector_eval_eq_zero_iff.1 hst.symm),
        hf.mixed_line_eq_of_functional_nonzero h (projective_covector_is_finite s) (mt projective_covector_eval_eq_zero_iff.1 hst), crossed_primal_dual_conv_eq_shift h hst]
  rw [← projective_vector_one, ← standard_line_zero_eq_basis]
  exact (k _ _ onePoint_infty_ne_one.symm).trans (k _ _ onePoint_zero_ne_infty).symm

end PrimalDigitRealization

theorem is_opposite_basis_filtrations (X : ProjectiveDigitRealization a) i : ValuedFiltration.IsOppositeFiltration (X.f i) (X.h i) :=
  X.reversed_directions_are_opposite (coordinate_covector_is_finite i) (by simp)

theorem primal_coord_compatible_with_pair (h : AreCompatibleRealizations Z X) (i j : ℕ) : FlatLocus (X.f i) (X.h i) (Z.f j) := by
  refine (is_opposite_basis_filtrations X i).is_split_along_iff_flat_locus.1 (h.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (digit_basis_vector_ne_zero j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem dual_coord_compatible_with_pair (h : AreCompatibleRealizations Z X) (i j : ℕ) : FlatLocus (X.f i) (X.h i) (Z.h j) := by
  refine (is_opposite_basis_filtrations X i).is_split_along_iff_flat_locus.1 (h.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (coordinate_covector_is_finite j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem inner_prod_primal_dual_coords (h : AreCompatibleRealizations Z X) {i j} (ne : j ≠ i) : conePairing (Z.f i) (X.h j) = 0 := by
  rw [h.vector_dual_pairing_eq_if (coordinate_covector_is_finite j) (digit_basis_vector_ne_zero i)]; simp [ne]

theorem inner_prod_first_second_primal_zero (h : AreCompatibleRealizations Z X) : conePairing (Z.f 0) (X.f 1) = 0 :=
  h.vector_pairing_eq_zero_of_independent (LinearIndependent.pair_iff.2 fun s t hst ↦
    ⟨by simpa using congrArg (coordinateCovector p 0) hst, by simpa using congrArg (coordinateCovector p 1) hst⟩)

theorem inner_prod_first_second_dual_zero (h : AreCompatibleRealizations Z X) : conePairing (Z.h 0) (X.h 1) = 0 :=
  h.dual_pairing_eq_zero_of_independent (coordinate_covector_is_finite 0) (coordinate_covector_is_finite 1) (LinearIndependent.pair_iff.2 fun s t hst ↦
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def IsOffDiagonalConvConstant.sumThresholdSup (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X) : PrimalDigitRealization a where
  F := mixedProjectiveLine Z X
  vector_equivariant := hf.act_mixed_projective_line h
  vector_smul_invariant := hf.mixed_projective_line_smul h
  mean := by rw [hf.mixed_line_basis_eq h, ValuedFiltration.slope_moment_box_add, Z.mean, X.dual_realization_mean_zero (coordinate_covector_is_finite 0), add_zero]
  basis_vector_pairing_zero := by
    rw [hf.mixed_line_basis_eq h, hf.mixed_line_basis_eq h, FlatLocus.pairing_box_translate_expand (is_opposite_basis_filtrations X 0).symm (is_opposite_basis_filtrations X 1).symm
      (primal_coord_compatible_with_pair h 0 0).symm (primal_coord_compatible_with_pair h 0 1).symm (dual_coord_compatible_with_pair X.realizations_compatible_self 0 1).symm (primal_coord_compatible_with_pair h 1 0).symm
      (primal_coord_compatible_with_pair h 1 1).symm (dual_coord_compatible_with_pair X.realizations_compatible_self 1 0).symm, Z.basis_vector_pairing_zero, X.basis_dual_pairing_zero, cone_pairing_comm,
      inner_prod_primal_dual_coords h zero_ne_one, inner_prod_primal_dual_coords h one_ne_zero]; ring
  vector_basis_shear_box := hf.mixed_line_add_conv_eq h

open FlatLocus in
theorem IsOffDiagonalConvConstant.le (hf : IsOffDiagonalConvConstant Z X) (h : AreCompatibleRealizations Z X) : Le X Z := by
  have hQ : ∀ i, (hf.sumThresholdSup h).F (e p i) = Z.f i ⊞₂ X.h i := hf.mixed_line_basis_eq h
  have hQ' : ∀ i, (hf.dual_isDominated.sumThresholdSup h.dual_isDominated).F (e p i) = Z.h i ⊞₂ X.f i := fun i ↦
    (hf.dual_isDominated.mixed_line_basis_eq h.dual_isDominated i).trans (by rw [dual_realization_vector_basis, dual_realization_dual_basis])
  have o : ValuedFiltration.IsOppositeFiltration (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (box_opposite_pairs_in_common_flat (is_opposite_basis_filtrations X 0).symm Z.opposite_pairs (primal_coord_compatible_with_pair h 0 0).symm (dual_coord_compatible_with_pair h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := exists_realization_of_primal_and_dual (hf.sumThresholdSup h) (hf.dual_isDominated.sumThresholdSup h.dual_isDominated)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', pairing_box_translate_expand (is_opposite_basis_filtrations X 0).symm (is_opposite_basis_filtrations X 1) (primal_coord_compatible_with_pair h 0 0).symm
        (dual_coord_compatible_with_pair h 0 1).symm (primal_coord_compatible_with_pair X.realizations_compatible_self 0 1).symm (primal_coord_compatible_with_pair h 1 0) (dual_coord_compatible_with_pair h 1 1)
        (dual_coord_compatible_with_pair X.realizations_compatible_self 1 0), Z.basis_vector_dual_pairing_zero, inner_prod_first_second_dual_zero h.symm, inner_prod_first_second_primal_zero h, cone_pairing_comm (X.h 0),
        inner_prod_primal_dual_coords X.realizations_compatible_self zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i ↦ (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i ↦ by
    show D.H (coordinateCovector p i) = _; rw [hH _ (coordinate_covector_is_finite i), coeff_vector_coordinate_covector, hQ']
  have k := fun z hz hx ↦ by
    show ValuedFiltration.IsSplitAlongFiltration (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.is_split_along_iff_flat_locus.2
      ((box_opposite_pairs_in_common_flat (is_opposite_basis_filtrations X 0).symm Z.opposite_pairs (primal_coord_compatible_with_pair h 0 0).symm (dual_coord_compatible_with_pair h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (primal_coord_compatible_with_pair h.symm 0 0) (primal_coord_compatible_with_pair X.realizations_compatible_self 0 0).symm,
    k _ (dual_coord_compatible_with_pair h.symm 0 0) (dual_coord_compatible_with_pair X.realizations_compatible_self 0 0).symm, k _ (primal_coord_compatible_with_pair h.symm 0 1)
    (primal_coord_compatible_with_pair X.realizations_compatible_self 0 1).symm, k _ (dual_coord_compatible_with_pair h.symm 0 1) (dual_coord_compatible_with_pair X.realizations_compatible_self 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, cone_box_comm (X.f 0), box_cancel_opposite_translation (is_opposite_basis_filtrations X 0).symm (primal_coord_compatible_with_pair h 0 0).symm]
  · rw [hD', cone_box_comm (X.h 0), box_cancel_opposite_translation (is_opposite_basis_filtrations X 0) (dual_coord_compatible_with_pair h 0 0)]

end Shukta.DigitFiltrations.ProjectiveComparison
