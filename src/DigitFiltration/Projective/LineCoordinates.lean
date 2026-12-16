module

public import DigitFiltration.Projective.StarNormBounds

/-! Constructs projective line representatives and realizes coordinate scaling and inversion by finitary linear transformations. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
open ProjectiveDigitRealization
namespace ProjectivePlaneEnergy
/-- Represents a projective point by the first vector plus its coordinate times the second vector, using the second vector at infinity. -/
def projectiveLineRepresentative (u w : DigitVector p) (s : OnePoint (ZMod p)) := s.elim w fun t ↦ u + t • w
theorem projective_vector_eq_include_rep : projectiveDigitVector = projectiveLineRepresentative (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem shifted_line_first_basis_eq_standard : shiftedLineRepresentative (e p 0) = projectiveDigitVector := by funext s; cases s <;> simp [shiftedLineRepresentative, projectiveDigitVector]
theorem standard_line_zero_eq_basis : projectiveDigitVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveDigitVector]
theorem act_line_representative (g : finitaryDigitAutomorphisms p) (u w : DigitVector p) (s) :
    g.1 (projectiveLineRepresentative u w s) = projectiveLineRepresentative (g.1 u) (g.1 w) s := by
  cases s <;> simp [projectiveLineRepresentative]
open Finsupp in
theorem first_coord_shift_vector_eq_zero v : coordinateCovector p 0 (embedDigitVector succIndexEmbedding v) = 0 := by
  simp only [coordinateCovector, embedDigitVector, lapply_apply, lmapDomain_apply]
  exact mapDomain_of_notMem_range _ _ (by simp [succIndexEmbedding])
theorem shifted_line_representative_ne_zero {v : DigitVector p} (statusFlagWeight : v ≠ 0) (s) : shiftedLineRepresentative v s ≠ 0 := by
  cases s with
  | infty => exact fun h ↦ statusFlagWeight (embed_digit_vector_injective succIndexEmbedding (h.trans (map_zero _).symm))
  | coe t => exact fun h ↦ by simpa [shiftedLineRepresentative, first_coord_shift_vector_eq_zero] using congrArg (coordinateCovector p 0) h
theorem exists_act_basis_of_coord_eq_one {u} {i : ℕ} (h : coordinateCovector p i u = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 1) ![u] ![coordinateCovector p i]
    (fun j ↦ by fin_cases j; exact coordinate_covector_is_finite i)
    (fun j k ↦ by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem exists_act_first_basis_eq_point s : ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = projectiveDigitVector s := by
  cases s with
  | infty => exact exists_act_basis_of_coord_eq_one (i := 1) (by simp [projectiveDigitVector])
  | coe t => exact exists_act_basis_of_coord_eq_one (i := 0) (by simp [projectiveDigitVector])
/-- Two vectors with the stated coordinate identities extend to a group element sending the first two basis vectors to them. -/
theorem exists_act_basis_pair_of_coordinates {u w} {i k : ℕ} (h₁ : coordinateCovector p i u = 1) (h₂ : coordinateCovector p i w = 0)
    (h₃ : coordinateCovector p k u = 0) (h₄ : coordinateCovector p k w = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 2) ![u, w] ![coordinateCovector p i, coordinateCovector p k]
    (fun j ↦ by fin_cases j <;> exact coordinate_covector_is_finite _)
    (fun j l ↦ by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem zero_not_mem_basis_shift_range : (0 : ℕ) ∉ Set.range succIndexEmbedding := by
  rintro ⟨n, hn⟩; simp at hn
theorem act_shifted_line_representative g v (s) :
    (reindexFinitaryAutomorphism p succIndexEmbedding g).1 (shiftedLineRepresentative v s) = shiftedLineRepresentative (g.1 v) s := by
  cases s <;> simp [shiftedLineRepresentative, reindex_finitary_apply_embed, reindex_finitary_fixes_basis_off_range succIndexEmbedding g zero_not_mem_basis_shift_range]
theorem exists_distinct_points_away (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
open OnePoint in
/-- A nonzero scalar is realized by a projective linear transformation fixing infinity and multiplying each finite coordinate. -/
theorem exists_gl_projective_scaling {r} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (infty : OnePoint (ZMod p)) = infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s ↦ ?_⟩ <;> simp [smul_infty_eq_ite, smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
open OnePoint in
/-- A projective linear transformation swaps zero and infinity and acts by inversion on nonzero finite points. -/
theorem exists_gl_projective_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs ↦ ?_⟩ <;> simp [smul_infty_eq_ite, smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem exists_renaming_weightedCopies_move (s : OnePoint (ZMod p)) : ∃ (g : finitaryDigitAutomorphisms p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : ProjectiveDigitRealization a) c, a.actOnFiltration2 g (Y.F (projectiveDigitVector c)) = Y.F (projectiveDigitVector (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_distinct_points_away ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_distinct_points_away s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_projective_triple_map h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c ↦ ?_⟩
  obtain ⟨r, hr, hLevelRepresentationFormula⟩ := (hg c).1
  rw [Y.vector_equivariant g _ (projective_vector_ne_zero c), hLevelRepresentationFormula, Y.vector_smul_invariant r _ hr, hπ]
variable (X : ProjectiveDigitRealization a)
theorem shifted_action_preserves_first_basis g : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (X.f 0) = X.f 0 := by
  rw [X.vector_equivariant _ _ (digit_basis_vector_ne_zero 0), reindex_finitary_fixes_basis_off_range succIndexEmbedding g zero_not_mem_basis_shift_range]
theorem shifted_action_preserves_first_dual g : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (X.h 0) = X.h 0 :=
  (X.covector_equivariant _ _ (coordinate_covector_is_finite 0)).trans (congrArg X.H (reindex_finitary_fixes_covector_off_range succIndexEmbedding g zero_not_mem_basis_shift_range))
theorem act_swap_vector_filtration i k n : a.actOnFiltration2 (finitaryBasisSwap p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.vector_equivariant _ _ (digit_basis_vector_ne_zero n)).trans (congrArg X.F (finitary_permutation_apply_basis _ _ n))
theorem act_swap_dual_filtration i k n : a.actOnFiltration2 (finitaryBasisSwap p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.covector_equivariant _ _ (coordinate_covector_is_finite n)).trans (congrArg X.H (finitary_perm_action_coordinate_covector _ _ n))
theorem shifted_line_filtration_smul_eq_gl {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) v (s) :
    X.F (shiftedLineRepresentative (r • v) s) = X.F (shiftedLineRepresentative v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [shiftedLineRepresentative, map_smul] using X.vector_smul_invariant r _ hr
  | coe t => rw [h₂ t]; simp only [shiftedLineRepresentative, map_smul, _root_.smul_smul, mul_comm t r]
private theorem swap_dual_point_vector_eq_neg (s : ZMod p) :
    (finitaryBasisSwap p 0 1).1 (covectorCoefficientVector (projectiveDigitCovector (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • projectiveDigitVector ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : projectiveDigitCovector (s : OnePoint (ZMod p)) = coordinateDualCovector (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [coordinate_dual_add, coordinate_dual_smul, coordinate_dual_smul, coordinate_dual_basis, coordinate_dual_basis]
    simp only [projectiveDigitCovector, sub_eq_add_neg]
    exact congrArg (s • coordinateCovector p 0 + ·)
      (_root_.neg_one_smul (ZMod p) (coordinateCovector p 1)).symm
  have hSideCondition : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h ↦ by
    simpa [e] using congrArg (fun v : DigitVector p ↦ v 1) h
  rw [hw, coeff_vector_coordinate_dual hSideCondition]
  simp only [finitaryBasisSwap, map_add, map_smul, finitary_permutation_apply_basis, Equiv.swap_apply_left, Equiv.swap_apply_right,
    projectiveDigitVector]
  module
open Equiv in
private theorem swap_point_covector_eq_neg (s : ZMod p) :
    contragredientAction (finitaryBasisSwap p 0 1) (coordinateDualCovector (projectiveDigitVector (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • projectiveDigitCovector ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have statusFlagWeight : coordinateDualCovector (projectiveDigitVector (s : OnePoint (ZMod p))) = coordinateCovector p 0 + s • coordinateCovector p 1 := by
    simp only [projectiveDigitVector, coordinate_dual_add, coordinate_dual_smul, coordinate_dual_basis]
  rw [statusFlagWeight]
  simp only [contragredientAction, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := finitary_perm_action_coordinate_covector (p := p) (swap 0 1) (eventually_swap_apply_eq_self 0 1) 0
  have h1 := finitary_perm_action_coordinate_covector (p := p) (swap 0 1) (eventually_swap_apply_eq_self 0 1) 1
  simp only [contragredientAction, swap_apply_left, swap_apply_right] at h0 h1
  simp only [finitaryBasisSwap, h0, h1, projectiveDigitCovector]
  module
theorem swap_dual_midpoint_eq_neg_point {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.dual_isDominated.projectivePointFiltration s) = X.projectivePointFiltration (γ • s) := by
  have hFiltrationUltralimitSpec : ∀ (x y : M.F) (t : ℝ≥0), a.actOnFiltration2 (finitaryBasisSwap p 0 1) (t • (x ⊞₂ y)) =
      t • (a.actOnFiltration2 (finitaryBasisSwap p 0 1) x ⊞₂ a.actOnFiltration2 (finitaryBasisSwap p 0 1) y) := by
    intros; simp only [SubspaceSystemAction.actOnFiltration2, map_filtration_smul, map_filtration_convolution]
  have hCovectorTransformation : ∀ φ, IsFiniteNonzeroCovector p φ →
      a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.H φ) = X.H (contragredientAction (finitaryBasisSwap p 0 1) φ) := fun φ hφ ↦ X.covector_equivariant _ φ hφ
  simp only [projectivePointFiltration]
  rw [dual_realization_vector_apply X, dual_realization_covector_apply X (projective_covector_is_finite s), hFiltrationUltralimitSpec, hCovectorTransformation _ (coordinate_dual_is_finite_of_ne_zero (projective_vector_ne_zero s)),
    X.vector_equivariant _ _ (covector_coeff_vector_ne_zero (projective_covector_is_finite s)), cone_box_comm]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, projectiveDigitCovector, projectiveDigitVector, coeff_vector_coordinate_covector, coordinate_dual_basis, finitaryBasisSwap, finitary_permutation_apply_basis, finitary_perm_action_coordinate_covector,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, swap_dual_point_vector_eq_neg, swap_point_covector_eq_neg, X.vector_smul_invariant _ _ (by simp),
      X.covector_smul_invariant _ _ (by simp)]
theorem first_basis_vector_compatible i : X.IsParallelToDigitBasis 0 (X.f i) := by
  refine X.realizations_compatible_self.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (digit_basis_vector_ne_zero i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [coordinate_covector_apply_basis, Ne.symm hi])
theorem first_basis_dual_compatible i : X.IsParallelToDigitBasis 0 (X.h i) := by
  refine X.realizations_compatible_self.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (coordinate_covector_is_finite i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [coordinate_covector_apply_basis, hi])
theorem first_basis_direction_compatible : X.IsParallelToDigitBasis 0 X.V := X.opposite_pairs.is_split_along_box (first_basis_vector_compatible X 0) (first_basis_vector_compatible X 1)
theorem first_basis_opposite_direction_compat : X.IsParallelToDigitBasis 0 X.V' := X.opposite_pairs.is_split_along_box (first_basis_dual_compatible X 0) (first_basis_dual_compatible X 1)
theorem line_vector_direction_compatible (s) : ValuedFiltration.IsSplitAlongFiltration X.V X.V' (X.F (projectiveDigitVector s)) := (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).2.1
theorem first_vector_compatible_direction_pair : FlatLocus X.V X.V' (X.f 0) :=
  X.plane_filtrations_are_opposite.is_split_along_iff_flat_locus.1 (by simpa only [standard_line_zero_eq_basis] using line_vector_direction_compatible X (0 : ZMod p))
theorem first_dual_compatible_direction_pair : FlatLocus X.V X.V' (X.h 0) :=
  X.plane_filtrations_are_opposite.is_split_along_iff_flat_locus.1 (X.realizations_compatible_self.plane_parallel_set_contains_point_data OnePoint.infty).2.2
theorem second_basis_eq_first_dual_box_direction : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.opposite_pairs.box_box_opposite_cancel (first_basis_vector_compatible X 1)
  rw [cone_box_comm (X.f 1) (X.f 0), cone_box_comm (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem second_dual_eq_first_box_opp_direction : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.opposite_pairs.symm.box_box_opposite_cancel (first_basis_dual_compatible X 1).symm
  rw [cone_box_comm (X.h 1) (X.h 0), cone_box_comm (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem direction_norm_sq_eq_two_mul : radialNorm X.V ^ 2 = 2 * radialNorm (X.f 0) ^ 2 := by
  rw [V, radial_norm_sq_box, X.vector_realization_norm_eq (digit_basis_vector_ne_zero 1), X.basis_vector_pairing_zero]
  ring
theorem inner_direction_midpoint_eq_zero (s) : conePairing X.V (X.projectivePointFiltration s) = 0 := by
  classical
  have h := congrArg (fun x ↦ radialNorm x ^ 2) (X.point_box_half_plane_eq_components s).1
  have hl : conePairing (X.projectivePointFiltration s) (X.projectivePointFiltration s) = basisVectorPairing X X / 2 := by simpa using X.realizations_compatible_self.projective_pairing_eq_if s s
  simp only [radial_norm_sq_box, radial_norm_smul, X.vector_realization_norm_eq (projective_vector_ne_zero s), cone_pairing_smul_right, mul_pow,
    direction_norm_sq_eq_two_mul] at h
  rw [cone_pairing_self, basisVectorPairing, cone_pairing_self] at hl
  rw [cone_pairing_comm]
  push_cast at h
  linarith
theorem line_vector_inner_direction_eq_norm_sq (s) : conePairing (X.F (projectiveDigitVector s)) X.V = radialNorm (X.f 0) ^ 2 := by
  have hV := X.plane_filtrations_are_opposite.smul (1 / 2 : ℝ≥0)
  have hx := X.plane_filtrations_are_opposite.is_split_along_scale_pair (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).1 (1 / 2 : ℝ≥0)
  have hz := X.plane_filtrations_are_opposite.is_split_along_scale_pair X.plane_filtrations_are_opposite.is_split_along_opposite_left (1 / 2 : ℝ≥0)
  rw [← (X.point_box_half_plane_eq_components s).1, cone_pairing_comm, hV.pairing_sum_le_pairing_box hx hz, inner_direction_midpoint_eq_zero, cone_pairing_smul_right, cone_pairing_self, direction_norm_sq_eq_two_mul]
  push_cast
  ring
theorem line_vector_inner_second_basis_zero (s) : conePairing (X.F (projectiveDigitVector s)) (X.f 2) = 0 := by
  refine X.realizations_compatible_self.vector_pairing_eq_zero_of_independent (LinearIndependent.pair_iff.2 fun r t h ↦ ?_)
  have h2 : (r • projectiveDigitVector s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : projectiveDigitVector s 2 = 0 := by cases s <;> simp [projectiveDigitVector, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [projective_vector_ne_zero s] using h, rfl⟩
theorem line_vector_inner_second_dual_zero (s) : conePairing (X.F (projectiveDigitVector s)) (X.h 2) = 0 := by
  rw [X.realizations_compatible_self.vector_dual_pairing_eq_if (coordinate_covector_is_finite 2) (projective_vector_ne_zero s)]
  have hs : coordinateCovector p 2 (projectiveDigitVector s) = 0 := by cases s <;> simp [projectiveDigitVector, coordinate_covector_apply_basis]
  simp [hs]

end ProjectivePlaneEnergy
end Shukta.DigitFiltrations
