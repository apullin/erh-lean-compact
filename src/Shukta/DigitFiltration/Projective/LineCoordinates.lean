module

public import Shukta.DigitFiltration.Projective.StarNormBounds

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
open ProjectiveDigitRealization EquivariantFiltrationGeometry
namespace ProjectivePlaneEnergy
/-- Represents a projective point by the first vector plus its coordinate times the second vector, using the second vector at infinity. -/
def projectiveLineRepresentative (u w : DigitVector p) (s : OnePoint (ZMod p)) := s.elim w fun t ↦ u + t • w
theorem projective_vector_eq_include_rep : projectiveDigitVector = projectiveLineRepresentative (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem shifted_line_first_basis_eq_standard : shiftedLineRepresentative (e p 0) = projectiveDigitVector := by funext s; cases s <;> simp [shiftedLineRepresentative, projectiveDigitVector]
theorem standard_line_zero_eq_basis : projectiveDigitVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveDigitVector]
theorem act_line_representative (g : finitaryDigitAutomorphisms p) (u w : DigitVector p) (s) :
    g.1 (projectiveLineRepresentative u w s) = projectiveLineRepresentative (g.1 u) (g.1 w) s := by
  cases s <;> simp [projectiveLineRepresentative]
theorem first_coord_shift_vector_eq_zero v : coordinateCovector p 0 (embedDigitVector succIndexEmbedding v) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ zero_not_mem_shift_range
theorem shifted_line_representative_ne_zero {v : DigitVector p} (statusFlagWeight : v ≠ 0) (s) : shiftedLineRepresentative v s ≠ 0 := by
  cases s
  · exact (map_ne_zero_iff _ (embed_digit_vector_injective _)).2 statusFlagWeight
  exact ne_of_apply_ne (coordinateCovector p 0) (by simp [shiftedLineRepresentative, first_coord_shift_vector_eq_zero])
theorem exists_act_first_basis_eq_point s : ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = projectiveDigitVector s :=
  exists_renaming_weightedCopies_move (projective_vector_ne_zero s)
/-- Two vectors with the stated coordinate identities extend to a group element sending the first two basis vectors to them. -/
theorem exists_act_basis_pair_of_coordinates {u w} {i k : ℕ} (h₁ : coordinateCovector p i u = 1) (h₂ : coordinateCovector p i w = 0)
    (h₃ : coordinateCovector p k u = 0) (h₄ : coordinateCovector p k w = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w :=
  (exists_act_basis_pair_and_dual (fun h ↦ by simp [h] at h₁) (coordinate_covector_is_finite k) h₃ h₄).imp fun _ h ↦ ⟨h.1, h.2.1⟩
theorem act_shifted_line_representative g v (s) :
    (reindexFinitaryAutomorphism p succIndexEmbedding g).1 (shiftedLineRepresentative v s) = shiftedLineRepresentative (g.1 v) s := by
  cases s <;> simp [shiftedLineRepresentative, reindex_finitary_apply_embed, reindex_finitary_fixes_basis_off_range succIndexEmbedding g zero_not_mem_shift_range]
open OnePoint in
/-- A nonzero scalar is realized by a projective linear transformation fixing infinity and multiplying each finite coordinate. -/
theorem exists_gl_projective_scaling {r} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (infty : OnePoint (ZMod p)) = infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa), by simp [smul_infty_eq_ite, smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]⟩
open OnePoint in
/-- A projective linear transformation swaps zero and infinity and acts by inversion on nonzero finite points. -/
theorem exists_gl_projective_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp +contextual [smul_infty_eq_ite, smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]⟩
theorem exists_renaming_weightedCopies_move (s : OnePoint (ZMod p)) : ∃ (g : finitaryDigitAutomorphisms p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : ProjectiveDigitRealization a) c, a.actOnFiltration2 g (Y.F (projectiveDigitVector c)) = Y.F (projectiveDigitVector (γ • c)) := by
  have H (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u :=
    s.rec ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩ fun r ↦ ⟨OnePoint.infty, (r + 1 : ZMod p), by simp⟩
  obtain ⟨t, u, h₁, h₂, h₃⟩ := H (0 : ZMod p)
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := H s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_projective_triple_map h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, hπ _ ▸ hs, fun Y c ↦ ?_⟩
  obtain ⟨r, hr, h⟩ := (hg c).1
  rw [Y.vector_equivariant g _ (projective_vector_ne_zero c), h, Y.vector_smul_invariant r _ hr, hπ]
variable (X : ProjectiveDigitRealization a)
theorem shifted_action_preserves_first_basis g : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (X.f 0) = X.f 0 :=
  shifted_action_fixes_first_vector_step X g
theorem shifted_action_preserves_first_dual g : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (X.h 0) = X.h 0 :=
  shifted_action_fixes_first_dual_step X g
theorem act_swap_vector_filtration i k n : a.actOnFiltration2 (finitaryBasisSwap p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  simp [X.vector_equivariant _ _ (digit_basis_vector_ne_zero n)]
theorem act_swap_dual_filtration i k n : a.actOnFiltration2 (finitaryBasisSwap p i k) (X.h n) = X.h (Equiv.swap i k n) := by
  simp [X.covector_equivariant _ _ (coordinate_covector_is_finite n)]
theorem shifted_line_filtration_smul_eq_gl {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) v (s) :
    X.F (shiftedLineRepresentative (r • v) s) = X.F (shiftedLineRepresentative v (γ • s)) := by
  cases s <;> simp [*, shiftedLineRepresentative, _root_.smul_smul, mul_comm, X.vector_smul_invariant r _ hr]
theorem swap_dual_midpoint_eq_neg_point {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.dual_isDominated.projectivePointFiltration s) = X.projectivePointFiltration (γ • s) := by
  unfold projectivePointFiltration
  rw [EquivariantFiltrationGeometry.generated_subspace_action_smul_apply, group_act_box, dual_realization_vector_apply,
    dual_realization_covector_apply X (projective_covector_is_finite s), X.covector_equivariant _ _ (coordinate_dual_is_finite_of_ne_zero (projective_vector_ne_zero s)),
    X.vector_equivariant _ _ (covector_coeff_vector_ne_zero (projective_covector_is_finite s)), cone_box_comm]
  cases s
  · simp [h₁, projectiveDigitCovector, projectiveDigitVector]
  rename_i t
  have hw : projectiveDigitCovector (t : OnePoint (ZMod p)) = coordinateDualCovector (t • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [coordinate_dual_add, coordinate_dual_smul, coordinate_dual_smul, coordinate_dual_basis, coordinate_dual_basis]
    simp [projectiveDigitCovector, sub_eq_add_neg]
  rw [h₂, hw, coeff_vector_coordinate_dual, ← X.vector_smul_invariant (-1) (projectiveDigitVector _) (by simp),
    ← X.covector_smul_invariant (-1) (projectiveDigitCovector _) (by simp)]
  · congr 3 <;> simp [projectiveDigitVector, projectiveDigitCovector, coordinate_dual_add, coordinate_dual_smul, LinearMap.add_comp, LinearMap.smul_comp, add_comm]
  exact ne_of_apply_ne (coordinateCovector p 1) (by simp)
theorem first_basis_vector_compatible i : X.IsParallelToDigitBasis 0 (X.f i) := by
  rcases eq_or_ne 0 i with rfl | hi
  exacts [X.opposite_pairs.is_split_along_opposite_left, basis_filtration_compatible_off_index X hi]
theorem first_basis_dual_compatible i : X.IsParallelToDigitBasis 0 (X.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  exacts [X.opposite_pairs.is_split_along_opposite_right, X.realizations_compatible_self.dual_filtration_compatible_off_index X hi]
theorem first_basis_direction_compatible : X.IsParallelToDigitBasis 0 X.V := X.opposite_pairs.is_split_along_box (first_basis_vector_compatible X 0) (first_basis_vector_compatible X 1)
theorem first_basis_opposite_direction_compat : X.IsParallelToDigitBasis 0 X.V' := X.opposite_pairs.is_split_along_box (first_basis_dual_compatible X 0) (first_basis_dual_compatible X 1)
theorem line_vector_direction_compatible (s) : ValuedFiltration.IsSplitAlongFiltration X.V X.V' (X.F (projectiveDigitVector s)) := (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).2.1
theorem first_vector_compatible_direction_pair : FlatLocus X.V X.V' (X.f 0) :=
  X.plane_filtrations_are_opposite.to_param_constraints (by simpa only [standard_line_zero_eq_basis] using line_vector_direction_compatible X (0 : ZMod p))
theorem first_dual_compatible_direction_pair : FlatLocus X.V X.V' (X.h 0) :=
  X.plane_filtrations_are_opposite.to_param_constraints (X.realizations_compatible_self.plane_parallel_set_contains_point_data OnePoint.infty).2.2
theorem second_basis_eq_first_dual_box_direction : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [V, cone_box_comm, cone_box_comm (X.f 0), X.opposite_pairs.box_box_opposite_cancel (first_basis_vector_compatible X 1)]
theorem second_dual_eq_first_box_opp_direction : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [V', cone_box_comm, cone_box_comm (X.h 0), X.opposite_pairs.symm.box_box_opposite_cancel (first_basis_dual_compatible X 1).symm]
theorem line_vector_inner_direction_eq_norm_sq (s) : conePairing (X.F (projectiveDigitVector s)) X.V = radialNorm (X.f 0) ^ 2 := by
  classical
  have o := X.plane_filtrations_are_opposite
  have h := congrArg (radialNorm · ^ 2) (X.point_box_half_plane_eq_components s).1
  have hl := X.realizations_compatible_self.projective_pairing_eq_if s s
  have hV : radialNorm X.V ^ 2 = 2 * radialNorm (X.f 0) ^ 2 := by
    rw [V, radial_norm_sq_box, X.vector_realization_norm_eq (digit_basis_vector_ne_zero 1), X.basis_vector_pairing_zero]; ring
  rw [← (X.point_box_half_plane_eq_components s).1, cone_pairing_comm, (o.smul _).pairing_sum_le_pairing_box
    (o.is_split_along_scale_pair (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).1 _) (o.is_split_along_scale_pair o.is_split_along_opposite_left _),
    cone_pairing_smul_right, cone_pairing_self, hV, cone_pairing_comm]
  simp only [radial_norm_sq_box, radial_norm_smul, X.vector_realization_norm_eq (projective_vector_ne_zero s), cone_pairing_smul_right, mul_pow, hV] at h
  simp [cone_pairing_self, basisVectorPairing] at hl
  push_cast at h ⊢
  linarith
theorem line_vector_inner_second_basis_zero (s) : conePairing (X.F (projectiveDigitVector s)) (X.f 2) = 0 :=
  X.realizations_compatible_self.vector_pairing_eq_zero_of_independent (LinearIndependent.pair_iff.2 fun r t h ↦ by
    obtain rfl : t = 0 := by cases s <;> simpa [projectiveDigitVector] using congrArg (coordinateCovector p 2) h
    simp_all [projective_vector_ne_zero])
theorem line_vector_inner_second_dual_zero (s) : conePairing (X.F (projectiveDigitVector s)) (X.h 2) = 0 := by
  rw [X.realizations_compatible_self.vector_dual_pairing_eq_if (coordinate_covector_is_finite 2) (projective_vector_ne_zero s)]
  cases s <;> simp [projectiveDigitVector]

end ProjectivePlaneEnergy
end Shukta.DigitFiltrations
