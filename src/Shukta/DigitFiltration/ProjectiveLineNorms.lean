module

public import Shukta.DigitFiltration.ProjectiveKernelConvolutions

/-! Line coordinates and plane norm limits for projective digit filtrations. -/

section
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
    simp [projectiveDigitCovector, sub_eq_add_neg, _root_.neg_smul (M := DigitCovector p)]
  rw [h₂, hw, coeff_vector_coordinate_dual, ← X.vector_smul_invariant (-1) (projectiveDigitVector _) (by simp),
    ← X.covector_smul_invariant (-1) (projectiveDigitCovector _) (by simp)]
  · congr 3 <;> simp [projectiveDigitVector, projectiveDigitCovector, coordinate_dual_add, coordinate_dual_smul, LinearMap.add_comp, LinearMap.smul_comp, add_comm, _root_.neg_smul (M := DigitCovector p)]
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
end
end
end

section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
open ValuedFiltration hiding val_le_val_of_le val_le_total_valuation val_nonneg_of_normalized
variable {K : Type} [Field K]

namespace PlaneNormEstimates
section
variable {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

open ProjectivePlaneEnergy
theorem sum_onePoint_eq_infty_add_sum (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem sum_const_onePoint_real (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c :=
  sum_const_prime_field_projective_line c
theorem sum_const_except_eq_card_sub_one_mul (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ ↦ rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  simp [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card, sum_onePoint_eq_infty_add_sum (fun j ↦ ∑ a, g j a)]
  ring

variable [Infinite K]
theorem grid_eval_mean_eq_sum {y : OnePoint (ZMod p) → M.F} {R} (hy : ∀ t, IsBoundedIntegralFiltration (y t) R) s :
    (roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R s).slopeMoment = ∑ t, (y t).slopeMoment := by
  delta roundedConv
  rw [DivisorFiltrationData.generated_fiber_mean_eq_sum _ (projective_coordinates_ne_zero s)]
  delta nodeDivisorData
  rw [Fintype.sum_equiv (primeFieldProjectivePoints p K).equivFin.symm _ (fun v ↦ (truncateToIntegralFiltration R (extendPrimeFieldTests p y v.1)).slopeMoment)
      fun _ ↦ rfl, Finset.sum_coe_sort (primeFieldProjectivePoints p K) fun v ↦ (truncateToIntegralFiltration R (extendPrimeFieldTests p y v)).slopeMoment, sum_prime_field_image_eq]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [extend_prime_field_tests_apply, (hy t).truncateToIntegralFiltration]
theorem line_eval_mean_eq_direction_mean (b : FiniteGradedFamilyFiltration M) {g} hg c s :
    (b.gradedJetEvaluation g hg c).slopeMoment = (b.evaluationFiber (toRealCoordinates s)).slopeMoment := by
  rw [slope_moment_eq_integral_strict_center, slope_moment_eq_integral_strict_center]
  delta FiniteGradedFamilyFiltration.gradedJetEvaluation FiniteGradedFamilyFiltration.evaluationFiber
  simp [RankedSubspaceSystem.lattice_val_eq_subspace_rank, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ (projective_coordinates_ne_zero s), SaturatedGradedFamily.rank_cell_specialization hg]
variable (P : ProjectivePlaneFiltrationData p M)
private theorem bounded_line {R} {x : M.F} {y : ZMod p → M.F}
    (hx : IsBoundedIntegralFiltration x R) (hy : ∀ i, IsBoundedIntegralFiltration (y i) R)
    (t : OnePoint (ZMod p)) : IsBoundedIntegralFiltration (t.elim x y) R :=
  OnePoint.rec hx hy t
private theorem pencil_mean j :
    (P.directionSectionAtInfinity j).slopeMoment = P.c.z.slopeMoment + ∑ a, (P.z j a).slopeMoment :=
  (grid_eval_mean_eq_sum (bounded_line P.c.int (P.int j)) OnePoint.infty).trans (sum_onePoint_eq_infty_add_sum _)
theorem secant_mean_eq_sum (a b : ZMod p) :
    (P.affineIncidenceSection a b).slopeMoment = (P.z OnePoint.infty b).slopeMoment + ∑ s : ZMod p, (P.z s (a + s * b)).slopeMoment := by
  have hy (t : OnePoint (ZMod p)) : IsBoundedIntegralFiltration (t.elim (P.z OnePoint.infty b) fun s ↦ P.z s (a + s * b)) P.c.R :=
    bounded_line (y := fun s ↦ P.z s (a + s * b)) (P.int _ b) (fun s ↦ P.int s _) t
  exact (grid_eval_mean_eq_sum hy OnePoint.infty).trans (sum_onePoint_eq_infty_add_sum _)
theorem dual_realization_mean_zero (j : OnePoint (ZMod p)) : (P.H j).slopeMoment = P.c.z.slopeMoment + ∑ a, (P.z j a).slopeMoment :=
  (line_eval_mean_eq_direction_mean _ _ _ OnePoint.infty).trans (pencil_mean P j)
theorem mean_proj_plane_eq_sum (hH : ∀ j, IsBoundedIntegralFiltration (P.H j) ((p + 1) * P.c.R)) :
    P.assembledFiltration.slopeMoment = P.c.z.slopeMoment + ∑ j, ∑ a, (P.z j a).slopeMoment := by
  delta ProjectivePlaneFiltrationData.assembledFiltration
  rw [slope_moment_box_add, slope_moment_smul, grid_eval_mean_eq_sum hH, P.c.opposite_pairs.slopeMoment,
    Finset.sum_congr rfl fun j _ ↦ dual_realization_mean_zero P j, Finset.sum_add_distrib, sum_const_onePoint_real, NNReal.coe_natCast]
  ring
theorem sum_line_means_eq_mul_point_means : ∑ j, (P.directionSectionAtInfinity j).slopeMoment + ∑ a, ∑ b, (P.affineIncidenceSection a b).slopeMoment =
    (p + 1) * (P.c.z.slopeMoment + ∑ j, ∑ a, (P.z j a).slopeMoment) := by
  rw [Finset.sum_congr rfl fun j _ ↦ pencil_mean P j,
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ secant_mean_eq_sum P a b,
    sum_const_except_eq_card_sub_one_mul fun j a ↦ (P.z j a).slopeMoment, Finset.sum_add_distrib, sum_const_onePoint_real]
  ring

end
variable [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
open IndexedConvolution
local notation "Frob" => IsAdmissibleReindexing.frobeniusAction K p

/-- Pairing a grid evaluation with the opposite reference filtration gives the sum of the pairings of its inputs. -/
theorem inner_prod_grid_eval_eq_sum {N} {z : OnePoint K → M.F} {n n' : M.F} (hn : IsOppositeFiltration n n')
    (hk : ∀ v ∈ N, IsSplitAlongFiltration n n' (z v)) s : conePairing (projectiveConv p N z s) n' = ∑ v ∈ N, conePairing (z v) n' := by
  have hh := (hn.is_split_along_iff_pairing_sum_zero _).1 (compatible_projective_conv p N z s hn hk)
  have hsum : ∑ v ∈ N, conePairing (z v) n' = -∑ v ∈ N, conePairing (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v statusFlagWeight ↦ by linarith [(hn.is_split_along_iff_pairing_sum_zero _).1 (hk v statusFlagWeight)]
  linarith [sum_pairing_le_projective_conv p N z s n, sum_pairing_le_projective_conv p N z s n']
/-- The squared norm after convolution with a scaled opposite filtration is independent of the evaluation direction. -/
theorem norm_sq_conv_opposite_eq_of_direction {N} {z : OnePoint K → M.F} {n n' : M.F} (hn : IsOppositeFiltration n n')
    (hk : ∀ v ∈ N, IsSplitAlongFiltration n n' (z v)) (a : ℝ≥0) s s' :
    radialNorm (projectiveConv p N z s ⊞₂ a • n') ^ 2 = radialNorm (projectiveConv p N z s' ⊞₂ a • n') ^ 2 := by
  rw [radial_norm_sq_box, radial_norm_sq_box, cone_pairing_smul_right, cone_pairing_smul_right, inner_prod_grid_eval_eq_sum hn hk,
    inner_prod_grid_eval_eq_sum hn hk, norm_projective_conv_eq p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem continuous_of_dist_le_sum_dist {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z0 ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun z ↦ h z z0) ?_
  simpa using tendsto_finsetSum N fun v _ ↦
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X ↦ dist (z v) (z0 v)) z0
theorem continuous_filtration_norm_sq {X} [MetricSpace X] [MetricCone X] : Continuous fun x : X ↦ radialNorm x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem continuous_digit_grid_convolution (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F ↦ complexPlaceFourierKernel p N z :=
  continuous_of_dist_le_sum_dist N fun z z' ↦ (projective_limit_is_objective_support p N z).dist_le_of_near_minimizers (projective_limit_is_objective_support p N z')
theorem continuous_fixed_line_evaluation f s c : Continuous fun ξ : FrobeniusFamilyFiltration p M ↦ ξ.gradedJetEvaluation f s c :=
  LipschitzWith.continuous (K := 1) <| .of_dist_le_mul fun ξ η ↦ by
    simpa using CompletedFamilyFiltration.dist_cell_specialization_le ξ η f s c
theorem continuous_grid_direction_eval N s : Continuous fun z : OnePoint K → M.F ↦ projectiveConv p N z s :=
  continuous_of_dist_le_sum_dist N fun z z' ↦ dist_projective_conv_le p N z z' s
theorem continuous_extend_grid_inputs [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x ↦ extendPrimeFieldTests p (y x) := continuous_pi fun _ ↦ h _
end Continuity

variable [Algebra (ZMod p) K]
def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) :=
  ∑ j, radialNorm (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (directionLineTests z₀ z j)) ^ 2 + ∑ a, ∑ b, radialNorm (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (affineIncidenceTests z a b)) ^ 2 -
    p * (radialNorm z₀ ^ 2 + ∑ j, ∑ a, radialNorm (z j a) ^ 2)
/-- Forms a pencil convolution with the rescaled center and evaluates it at infinity using the opposite pair. -/
def scaledPencilEvaluation (f : ℕ) (c : IntegralOppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) j :=
  (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (directionLineTests (((Frob).Q f)⁻¹ • c.z) z j)).gradedJetEvaluation f OnePoint.infty c
def rhs (f : ℕ) (c : IntegralOppositePair M) (z : OnePoint (ZMod p) → ZMod p → M.F) s :=
  radialNorm (projectiveConv p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p (scaledPencilEvaluation f c z)) s ⊞₂ (p : ℝ≥0) • ((Frob).Q f)⁻¹ • c.z') ^ 2
theorem continuous_pencil_convolution (z0 : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z ↦ complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (directionLineTests z0 z j) :=
  (continuous_digit_grid_convolution (p := p) _).comp (continuous_extend_grid_inputs
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t ↦ t.elim z0 (z j)) fun t ↦ OnePoint.rec continuous_const (fun a ↦ (continuous_apply a).comp (continuous_apply j)) t)
theorem continuous_secant_convolution (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F ↦ complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (affineIncidenceTests z a b) :=
  (continuous_digit_grid_convolution (p := p) _).comp (continuous_extend_grid_inputs
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t ↦ t.elim (z OnePoint.infty b) fun s : ZMod p ↦ z s (a + s * b)) fun t ↦
      OnePoint.rec ((continuous_apply b).comp (continuous_apply _)) (fun s ↦ (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))) t)
theorem continuous_plane_norm_lhs (z0 : M.F) : Continuous (lhs (p := p) z0) :=
  ((continuous_finsetSum _ fun j _ ↦ continuous_filtration_norm_sq.comp (continuous_pencil_convolution z0 j)).add
    (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_filtration_norm_sq.comp (continuous_secant_convolution a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun a _ ↦ continuous_filtration_norm_sq.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem continuous_plane_norm_rhs (f : ℕ) (c : IntegralOppositePair M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z ↦ scaledPencilEvaluation (K := K) f c z j :=
    (continuous_fixed_line_evaluation f OnePoint.infty c).comp (continuous_pencil_convolution _ j)
  have hg : Continuous fun z ↦ projectiveConv p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p (scaledPencilEvaluation f c z)) s :=
    (continuous_grid_direction_eval _ s).comp (continuous_extend_grid_inputs (y := scaledPencilEvaluation f c) hj)
  have := (continuous_filtration_norm_sq (X := DigitFiltration M)).comp ((continuous_cone_box (X := DigitFiltration M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((Frob).Q f)⁻¹ • c.z'))))
  simpa
theorem plane_norm_rhs_eq_of_direction f c (z : OnePoint (ZMod p) → ZMod p → M.F) s s' :
    rhs f c z s = rhs f c z s' := norm_sq_conv_opposite_eq_of_direction (c.opposite_pairs.smul _) (fun _ _ ↦ c.opposite_pairs.is_split_along_scale_pair (CompletedFamilyFiltration.cell_specialization_compatible _ _ _ _) _) _ s s'

section IsBoundedGridFiltration
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsBoundedIntegralFiltration (y t) R) (e : ℕ)
include hy
theorem conv_inv_prime_pow_smul s : projectiveConv p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p fun t ↦ ((Frob).Q e)⁻¹ • y t) s =
    ((Frob).Q e)⁻¹ • roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R (inverseIterate p e s) := by
  have h := projective_conv_prime_nodes_smul p (extendPrimeFieldTests p fun t ↦ ((Frob).Q e)⁻¹ • y t) s Finset.univ e
  rw [← frobenius_scale_eq_prime_pow (K := K) p] at h
  simp [extendPrimeFieldTests, level_scale_smul_inv_smul] at h
  rw [← projective_conv_eq_rounded p _ (extendPrimeFieldTests p y) _ (fun v _ ↦ hy _), eq_inv_smul_iff₀ (level_scale_ne_zero _ _)]
  exact h.symm
theorem scaled_grid_conv_eq_digit_lift : complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p fun t ↦ ((Frob).Q e)⁻¹ • y t) =
    ((Frob).Q e)⁻¹ • (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R).divisorFiltration.toCompletedFiltration Frob e := by
  refine CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s ↦ ?_
  rw [eval_projective_support_eq_section, CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, FiniteGradedFamilyFiltration.eval_to_completed_filtration, conv_inv_prime_pow_smul hy e s]
  rfl
theorem norm_scaled_grid_conv_eq : radialNorm (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p fun t ↦ ((Frob).Q e)⁻¹ • y t)) =
    ((Frob).Q e)⁻¹ * radialNorm (roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R OnePoint.infty) := by
  rw [norm_projective_support_eq_section_norm p _ _ OnePoint.infty, conv_inv_prime_pow_smul hy e, radial_norm_smul]
  rfl
end IsBoundedGridFiltration
private theorem digit_scale_succ_smul (Λ : IsAdmissibleReindexing K) i (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [IsAdmissibleReindexing.Q, smul_smul, pow_succ, mul_comm]
/-- Shifting the evaluation index and scaling both members of the opposite pair by the matching power leaves the evaluation unchanged. -/
theorem eval_add_index_smul_pair {Λ : IsAdmissibleReindexing K} (ξ : CompletedFamilyFiltration Λ M) (f : ℕ) s c i c'
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.gradedJetEvaluation (f + i) s c' = ξ.gradedJetEvaluation f s c := by
  induction i generalizing c' with
  | zero =>
    refine ξ.cell_specialization_congr f s c c' 0 ?_ ?_ <;> simp [hz, hz', IsAdmissibleReindexing.Q, translate_levels_zero]
  | succ i ih =>
    rw [← add_assoc, ξ.cell_specialization_congr (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, digit_scale_succ_smul, Int.cast_zero, translate_levels_zero]
          rfl)
      (by rw [hz', digit_scale_succ_smul, Int.cast_zero, neg_zero, translate_levels_zero]
          rfl),
      ξ.cell_specialization_succ_scaled_cell, ih _ rfl rfl]
private theorem rescale (Λ : IsAdmissibleReindexing K) f i (x : M.F) :
    (Λ.Q f)⁻¹ • x = (Λ.Q (f + i))⁻¹ • Λ.Q i • x := by
  rw [smul_smul, level_scale_add, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (level_scale_ne_zero _ _), mul_one]

private theorem scale_tests (t : ℝ≥0) x (y : ZMod p → M.F) :
    (extendPrimeFieldTests p fun u ↦ u.elim (t • x) (fun s ↦ t • y s)) =
      extendPrimeFieldTests p fun u ↦ t • u.elim x y := by
  congr 1 with u
  cases u using OnePoint.rec <;> rfl
section ProjectivePlaneFiltrationData
variable {f i : ℕ} {c : IntegralOppositePair M} {P : ProjectivePlaneFiltrationData p M} (hz : P.c.z = (IsAdmissibleReindexing.frobeniusAction K p).Q i • c.z)
  (hz' : P.c.z' = (IsAdmissibleReindexing.frobeniusAction K p).Q i • c.z')
include hz in
/-- Expresses the left side for rescaled projective plane data as a squared scaling factor times the discrete moment difference. -/
theorem plane_norm_lhs_eq_scaled_moments : lhs (((Frob).Q f)⁻¹ • c.z) (fun j a ↦ ((Frob).Q (f + i))⁻¹ • P.z j a) =
    (((Frob).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, radialNorm (P.directionSectionAtInfinity j) ^ 2 + ∑ a, ∑ b, radialNorm (P.affineIncidenceSection a b) ^ 2 -
      p * (radialNorm P.c.z ^ 2 + ∑ j, ∑ a, radialNorm (P.z j a) ^ 2)) := by
  have hp j := norm_scaled_grid_conv_eq (bounded_line P.c.int (P.int j)) (f + i)
  have hs a b := norm_scaled_grid_conv_eq (bounded_line (y := fun s ↦ P.z s (a + s * b)) (P.int OnePoint.infty b) fun s ↦ P.int s (a + s * b)) (f + i)
  rw [rescale Frob f i c.z, ← hz]
  unfold lhs ProjectivePlaneFiltrationData.directionSectionAtInfinity ProjectivePlaneFiltrationData.affineIncidenceSection
  simp [directionLineTests, affineIncidenceTests, scale_tests, hp, hs, radial_norm_smul, mul_pow, ← Finset.mul_sum]
  linarith
include hz hz' in
theorem scaled_pencil_eval_eq_smul (j : OnePoint (ZMod p)) : scaledPencilEvaluation f c (fun j a ↦ ((Frob).Q (f + i))⁻¹ • P.z j a) j =
    ((Frob).Q (f + i))⁻¹ • P.H j := by
  unfold scaledPencilEvaluation directionLineTests
  rw [rescale Frob f i c.z, ← hz, scale_tests, scaled_grid_conv_eq_digit_lift (bounded_line P.c.int (P.int j)) (f + i),
    ← eval_add_index_smul_pair _ f OnePoint.infty c i P.c hz hz', CompletedFamilyFiltration.cell_specialization_smul_input, FiniteGradedFamilyFiltration.to_completed_filtration_specialization]
  rfl
include hz hz' in
theorem plane_norm_rhs_eq_scaled_total_sq (hH : ∀ j, IsBoundedIntegralFiltration (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a ↦ ((Frob).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((Frob).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * radialNorm P.assembledFiltration ^ 2 := by
  unfold rhs
  rw [funext (scaled_pencil_eval_eq_smul (f := f) hz hz'), conv_inv_prime_pow_smul hH (f + i),
    rescale Frob f i c.z', ← hz', smul_comm, ← smul_box_distrib, radial_norm_smul, mul_pow]
  rfl
end ProjectivePlaneFiltrationData

/-- Extends the discrete projective plane norm inequality to convolution evaluations by scaled approximations and continuity. -/
theorem plane_convolution_bound_of_discrete (count : ∀ P : ProjectivePlaneFiltrationData p M, ∑ j, radialNorm (P.directionSectionAtInfinity j) ^ 2 + ∑ a, ∑ b, radialNorm (P.affineIncidenceSection a b) ^ 2 -
      p * (radialNorm P.c.z ^ 2 + ∑ j, ∑ a, radialNorm (P.z j a) ^ 2) ≤ radialNorm P.assembledFiltration ^ 2)
    (hH : ∀ (P : ProjectivePlaneFiltrationData p M) j, IsBoundedIntegralFiltration (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) c (z : OnePoint (ZMod p) → ZMod p → M.F) s :
    lhs (((IsAdmissibleReindexing.frobeniusAction K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have hw :=
    tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun a ↦
      (tendsto_scaled_round p (z j a)).comp (tendsto_atTop_mono (fun i ↦ Nat.le_add_left i f) tendsto_id)
  rw [plane_norm_rhs_eq_of_direction f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto (((continuous_plane_norm_lhs _).tendsto z).comp hw)
    (((continuous_plane_norm_rhs f c OnePoint.infty).tendsto z).comp hw) ?_
  filter_upwards [eventually_ge_atTop c.R] with i hi
  let d := c.smul (p ^ i)
  let P : ProjectivePlaneFiltrationData p M :=
    { c := ⟨d.z, d.z', (f + i) * p ^ (f + i), d.opposite_pairs, d.int.mono (by
        rw [Nat.mul_comm (f + i)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
          (hi.trans (Nat.le_add_left i f)))⟩
      z := fun j a ↦ truncateToIntegralFiltration ((f + i) * p ^ (f + i)) ((Frob).Q (f + i) • z j a)
      int := fun _ _ ↦ truncate_to_integral_is_bounded _ _ }
  exact (plane_norm_lhs_eq_scaled_moments (f := f) (i := i) (P := P) (c := c) rfl).trans_le
    ((mul_le_mul_of_nonneg_left (count P) (by positivity)).trans_eq
      (plane_norm_rhs_eq_scaled_total_sq rfl rfl (hH P)).symm)
end PlaneNormEstimates

section
variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
open ProjectiveDigitRealization
namespace ProjectivePlaneEnergy
section RenamingActionSection
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- The squared convolution defect of a rank preserving map is at most twice the increase of the pairing. -/
theorem dist_sq_map_conv_le_inner_prod_gain (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) x y :
    dist (d.actOnFiltration2 (x ⊞₂ y)) (d.actOnFiltration2 x ⊞₂ d.actOnFiltration2 y) ^ 2 ≤ 2 * (conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) - conePairing x y) := by
  simp [dist_sq_eq_norm_sq_sub_pairing, RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_norm, radial_norm_sq_box]
  linarith [pairing_sum_le_pairing_box (d.actOnFiltration2 (x ⊞₂ y)) (d.actOnFiltration2 x) (d.actOnFiltration2 y), d.pairing_opposite_add_nonpos (x ⊞₂ y) x, d.pairing_opposite_add_nonpos (x ⊞₂ y) y,
    pairing_sum_le_pairing_box x x y, pairing_sum_le_pairing_box y x y, cone_pairing_self x, cone_pairing_self y, cone_pairing_comm x (x ⊞₂ y), cone_pairing_comm y (x ⊞₂ y),
    cone_pairing_comm x y]
variable (c : IntegralOppositePair M) {x x' : M.F} (hx : IsSplitAlongFiltration c.z c.z' x) (hx' : IsSplitAlongFiltration c.z c.z' x')
  (y : M.F)
include hx
theorem inner_prod_le_inner_prod_project : conePairing y x ≤ conePairing (c.inducedRankedMorphism.actOnFiltration2 y) x := by
  simpa only [cell_retract_compatible_eq_self c hx] using c.inducedRankedMorphism.pairing_opposite_add_nonpos y x
include hx'
omit hx in
/-- Bounds the pairing after projection by the original pairing plus the compatibility defect of the reference pair. -/
theorem inner_prod_project_le_add_defect (opposite_pairs : IsOppositeFiltration x x') : conePairing (c.inducedRankedMorphism.actOnFiltration2 y) x ≤ conePairing y x + integratedDegreeDefect x x' y := by
  unfold integratedDegreeDefect
  linarith [inner_prod_le_inner_prod_project c hx' y, pairing_sum_nonpos_of_box_eq_zero opposite_pairs (c.inducedRankedMorphism.actOnFiltration2 y)]
end RenamingActionSection
/-- The opposite pair is invariant under the embedded action and compatible with the first two primal and dual coordinate filtrations. -/
structure IsInvariantCompatiblePair (X : ProjectiveDigitRealization a) (c : IntegralOppositePair M) : Prop where
  inv : ∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z = c.z ∧ a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z' = c.z'
  pairwise_split : ∀ i ≤ 1, IsSplitAlongFiltration c.z c.z' (X.f i) ∧ IsSplitAlongFiltration c.z c.z' (X.h i)
namespace IsInvariantCompatiblePair
variable {X : ProjectiveDigitRealization a} {c : IntegralOppositePair M} (h : IsInvariantCompatiblePair X c) {η : ℝ} (Φ : ApproximateProjectiveFiltration X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem act_commutes_with_pair_projection g y :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (c.inducedRankedMorphism.actOnFiltration2 y) = c.inducedRankedMorphism.actOnFiltration2 (a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) y) :=
  cell_retraction_image_eq_of_compatible c (a.hom _) (a.subspaceRank _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
theorem coordinate_pair_compatible_of_le_two i (hi : i ≤ 2) :
    IsSplitAlongFiltration c.z c.z' (X.f i) ∧ IsSplitAlongFiltration c.z c.z' (X.h i) := by
  interval_cases i
  exact h.pairwise_split 0 zero_le_one
  exact h.pairwise_split 1 le_rfl
  have hz := h.inv (finitaryBasisSwap p 0 1)
  rw [reindex_finitary_swap, succ_index_embedding_apply, succ_index_embedding_apply] at hz
  have k := h.pairwise_split 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← act_swap_vector_filtration, ← act_swap_dual_filtration, ← hz.1, ← hz.2]
  exact ⟨(isometric_hom_preserves_convolution _ _).2 k.1, (isometric_hom_preserves_convolution _ _).2 k.2⟩
theorem pairCompatibility i (hi : i ≤ 2) : integratedDegreeDefect (X.f i) (X.h i) (c.inducedRankedMorphism.actOnFiltration2 Φ.H₀) ≤ η :=
  by
    obtain ⟨hx, hy⟩ := h.coordinate_pair_compatible_of_le_two i hi
    have := Φ.pairCompatibility i hi
    unfold integratedDegreeDefect at this ⊢
    linarith [inner_prod_le_inner_prod_project c hx Φ.H₀, inner_prod_le_inner_prod_project c hy Φ.H₀]
theorem abs_basis_pairing_sum_sub_le :
    |conePairing (c.inducedRankedMorphism.actOnFiltration2 Φ.H₀) (X.f 0) + conePairing (c.inducedRankedMorphism.actOnFiltration2 Φ.H₀) (X.f 1) - (p + 1) * radialNorm (X.f 0) ^ 2| ≤
      3 * η := by
  have h0 := h.pairwise_split 0 zero_le_one
  have h1 := h.pairwise_split 1 le_rfl
  have := abs_le.1 Φ.basis_pairing_sum_error_le
  rw [abs_le]
  constructor <;> linarith [inner_prod_le_inner_prod_project c h0.1 Φ.H₀, inner_prod_le_inner_prod_project c h1.1 Φ.H₀,
    inner_prod_project_le_add_defect c h0.2 Φ.H₀ X.opposite_pairs, inner_prod_project_le_add_defect c h1.2 Φ.H₀ (DigitRealizationLemmas.is_opposite_basis_filtrations X 1), Φ.pairCompatibility 0 zero_le_two,
    Φ.pairCompatibility 1 one_le_two, (abs_nonneg _).trans Φ.basis_pairing_sum_error_le]
omit h in
/-- Bounds the compatibility defect and norm of a line evaluation using its approximation error. -/
theorem line_defect_and_norm_le (s) :
    integratedDegreeDefect (X.f 0) (X.h 0) (Φ.H (projectiveDigitVector s)) ≤ η ∧ radialNorm (Φ.H (projectiveDigitVector s)) ≤ radialNorm X.vectorLineSection + η := by
  obtain ⟨g, hg⟩ := exists_act_first_basis_eq_point s
  rw [← hg, ← Φ.covector_equivariant g _ (digit_basis_vector_ne_zero 0)]
  constructor
  conv_lhs => rw [← shifted_action_preserves_first_basis X g, ← shifted_action_preserves_first_dual X g]
  simpa only [integratedDegreeDefect, SubspaceSystemAction.actOnFiltration2, isometric_hom_map_innerProd_eq] using
    Φ.pairCompatibility 0 zero_le_two
  rw [SubspaceSystemAction.actOnFiltration2, rank_hom_filtration_norm]
  linarith [(abs_le.1 Φ.norm).2]
/-- Bounds the distance between projecting a line convolution and convolving after projection by the square root of twice the error. -/
theorem dist_project_line_conv_le_sqrt {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.inducedRankedMorphism.actOnFiltration2 (Φ.H (projectiveDigitVector s) ⊞₂ t • X.h 0)) (c.inducedRankedMorphism.actOnFiltration2 (Φ.H (projectiveDigitVector s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have hZeroIndexInstance := h.pairwise_split 0 zero_le_one
  have key := dist_sq_map_conv_le_inner_prod_gain c.inducedRankedMorphism (Φ.H (projectiveDigitVector s)) (t • X.h 0)
  rw [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_morphism_smul, cell_retract_compatible_eq_self c hZeroIndexInstance.2, cone_pairing_smul_right, cone_pairing_smul_right] at key
  have up := inner_prod_project_le_add_defect c hZeroIndexInstance.1 (Φ.H (projectiveDigitVector s)) ((cone_box_comm _ _).trans X.opposite_pairs)
  have hd := (line_defect_and_norm_le Φ s).1
  unfold integratedDegreeDefect at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (inner_prod_le_inner_prod_project c hZeroIndexInstance.2 (Φ.H (projectiveDigitVector s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem proj_plane_conv_norm_sq_le (hM : M.totalValuation = 1) : (p ^ 2 + p + 1) * (X.thetaSeries - p * radialNorm (X.f 0) ^ 2) ≤
    primeFieldSectionNorm (fun s ↦ c.inducedRankedMorphism.actOnFiltration2 (Φ.H (projectiveDigitVector s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (radialNorm X.vectorLineSection + η + radialNorm (X.f 0)))) := by
  have hP := Φ.proj_plane_conv_norm_sq_le
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := by bound
  have box_mono_same_level_shift (u v : M.F) : radialNorm (u ⊞₂ v) ≤ radialNorm u + radialNorm v := by
    simpa only [radialNorm, box_zero_right] using dist_box_le_sum_dist u v 0 0
  have nb s : radialNorm (Φ.H (projectiveDigitVector s)) + radialNorm (t • X.h 0) ≤ radialNorm X.vectorLineSection + η + radialNorm (X.f 0) := by
    rw [radial_norm_smul, (opposite_box_norm_pairing_dist X.opposite_pairs).1]
    nlinarith [(line_defect_and_norm_le Φ s).2, radial_norm_nonneg (X.f 0)]
  set F := fun s ↦ Φ.H (projectiveDigitVector s) ⊞₂ t • X.h 0
  set G := fun s ↦ c.inducedRankedMorphism.actOnFiltration2 (Φ.H (projectiveDigitVector s)) ⊞₂ t • X.h 0
  have hA := (projective_line_norm_le_reduction hM c.inducedRankedMorphism F).trans ((section_norm_le_add_sum_test_dist _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ ↦ dist_project_line_conv_le_sqrt h Φ ht s).trans
      (sum_const_prime_field_projective_line _).le)))
  have bound (U : OnePoint (ZMod p) → M.F) (hU : ∀ s, radialNorm (U s) = radialNorm (Φ.H (projectiveDigitVector s))) :=
    (projective_line_norm_le_sum_norm (fun s ↦ U s ⊞₂ t • X.h 0)).trans
      ((Finset.sum_le_sum fun s _ ↦ (box_mono_same_level_shift _ _).trans
        (by aesop)).trans (sum_const_prime_field_projective_line _).le)
  have hAC := bound _ fun _ ↦ rfl
  have hBC := bound (fun s ↦ c.inducedRankedMorphism.actOnFiltration2 (Φ.H (projectiveDigitVector s)))
    fun _ ↦ c.inducedRankedMorphism.morphism_filtration_norm _
  have hSupportingCondition : 0 ≤ primeFieldSectionNorm F := radial_norm_nonneg _
  have hB0 : 0 ≤ primeFieldSectionNorm G := radial_norm_nonneg _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith
end IsInvariantCompatiblePair
/-- Relates the opposite pair projection to a homomorphism that preserves the ranks of unit subspaces. -/
theorem project_filtration_along_rank_map (c : IntegralOppositePair M) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) {n n' : N.F}
    (hn : IsOppositeFiltration n n')
    (hk : ∀ x, IsSplitAlongFiltration n n' (RankedSubspaceSystem.mapFiltration φ hφ x)) y :
    conePairing (RankedSubspaceSystem.mapFiltration φ hφ y) n ≤ conePairing (RankedSubspaceSystem.mapFiltration φ hφ (c.inducedRankedMorphism.actOnFiltration2 y)) n := by
  obtain ⟨c', hz, hz'⟩ := cell_retraction_map_compatible c φ hφ
  rw [cell_retraction_image_eq_of_compatible c φ hφ c' hz hz' y]
  exact inner_prod_le_inner_prod_project c' (mutual_filtration_parallelism c'.opposite_pairs hn (hz ▸ hk c.z) (hz' ▸ hk c.z')).1 _
theorem eventually_le_of_continuous_vanishes {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  nhdsWithin_le_nhds ((h0 ▸ hE.tendsto 0).eventually (eventually_le_nhds hε))
end ProjectivePlaneEnergy
end

namespace SplitFiltrationApproximation
open SubspaceSystem.Sub ContinuousValuedLattice NormalizedCompleteValuedLattice
variable {M : RankedSubspaceSystem.{0} K} {I : Type} [Fintype I]

theorem unit_submodule_finset_sup_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, unitSubmodule (A j) ≤ T) : unitSubmodule (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S ↦ unitSubmodule S ≤ T) (fun w hw ↦ mem_unit_bot_iff.1 hw ▸ T.zero_mem) ?_ h
  intro S hS S' hS' w hw
  obtain ⟨u, hu, v, statusFlagWeight, rfl⟩ := mem_unit_sup_iff_exists_add.1 hw
  aesop
open OppositeFiltrationGrading (exists_opposite_step_projectors opposite_steps_is_compl)
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
/-- A finite decomposition of the identity into pairwise orthogonal idempotent endomorphisms. -/
structure ProjectorDecomposition (M : RankedSubspaceSystem.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toSubspaceSystem.admissibleEndomorphismAlgebra
  idem : ∀ k, pr k * pr k = pr k
  mul_eq_zero_of_ne : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace ProjectorDecomposition
variable (F : ProjectorDecomposition M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := endomorphismImage (F.P A) ⊤
theorem sum_projectors_singleton (k : I) : F.P {k} = F.pr k := by
  classical
  simp [P]
theorem sum_projectors_mul (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by split_ifs <;> simp [F.mul_eq_zero_of_ne, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem sum_projectors_univ : F.P Set.univ = 1 := by simp [P, F.sum]
theorem sum_projectors_empty : F.P ∅ = 0 := by simp [P]
theorem sum_projectors_inter_add_diff (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  aesop
theorem sum_projectors_over_fibers {J : Type} (h : I → J) s A :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem project_project_eq_inter (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← sum_projectors_mul]
  rfl
theorem project_univ_apply (w : M.W) : F.p Set.univ w = w := by rw [p, sum_projectors_univ]
                                                                rfl
theorem project_empty_apply (w : M.W) : F.p ∅ w = 0 := by rw [p, sum_projectors_empty]
                                                          rfl
theorem project_inter_add_project_diff (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.sum_projectors_inter_add_diff A B]
  rfl
/-- Grouping the projection of a vector by the fibers of an index map leaves the original projection unchanged. -/
theorem sum_project_over_image_eq {J : Type} [DecidableEq J] (h : I → J) A w :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.sum_projectors_over_fibers h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by simp] at e
  simp [p, ← e, AddSubmonoidClass.coe_finsetSum]
theorem mem_iff_coordinate_constraints : w ∈ unitSubmodule (F.E A) ↔ F.p A w = w :=
  (mem_idempotent_image_iff_fixed (x := fun _ : Unit ↦ w)
    (show F.P A * F.P A = F.P A by rw [sum_projectors_mul, Set.inter_self])).trans
    ⟨(· ()), fun h _ ↦ h⟩
theorem project_mem_projector_image (A : Set I) (w : M.W) : F.p A w ∈ unitSubmodule (F.E A) :=
  F.mem_iff_coordinate_constraints.2 (by rw [project_project_eq_inter, Set.inter_self])
variable {F}
private theorem project_eq_project_inter_of_mem (hw : w ∈ unitSubmodule (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.project_project_eq_inter, F.mem_iff_coordinate_constraints.1 hw]
theorem project_eq_of_agree_on_support (hw : w ∈ unitSubmodule (F.E A)) {B B'} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [project_eq_project_inter_of_mem hw, project_eq_project_inter_of_mem (B := B') hw]
  exact congrArg (fun S ↦ F.p S w) (Set.ext fun k ↦ and_congr_left (h k))
theorem project_eq_zero_of_disjoint_support (hw : w ∈ unitSubmodule (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [project_eq_of_agree_on_support hw (B' := ∅) fun k hk ↦ iff_false_intro (h k hk), F.project_empty_apply]
theorem projector_image_mono (h : A ⊆ B) : F.E A ≤ F.E B :=
  (endomorphism_image_le_idempotent_iff (by rw [sum_projectors_mul, Set.inter_self])).2
    (by rw [sum_projectors_mul, Set.inter_eq_self_of_subset_right h])
theorem project_mem_image_of_inter_subset (hw : w ∈ unitSubmodule (F.E A)) {B C} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ unitSubmodule (F.E C) := by
  rw [F.mem_iff_coordinate_constraints, F.project_project_eq_inter]
  exact project_eq_of_agree_on_support hw fun k hk ↦ ⟨And.right, fun hb ↦ ⟨h k hk hb, hb⟩⟩
theorem mem_projector_image_of_project_eq_zero (hw : w ∈ unitSubmodule (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ unitSubmodule (F.E C) := by
  have e : F.p Bᶜ w = w := by
    simpa [h0, F.project_univ_apply] using F.project_inter_add_project_diff Set.univ B w
  rw [F.mem_iff_coordinate_constraints, ← e, F.project_project_eq_inter]
  exact project_eq_of_agree_on_support hw fun k hk ↦ ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h k hk h', h'⟩⟩
variable (F)
theorem projector_image_univ : F.E Set.univ = ⊤ := by rw [E, sum_projectors_univ, endomorphism_image_one]
theorem projector_image_empty : F.E ∅ = ⊥ := by rw [E, sum_projectors_empty, endomorphism_image_zero]
theorem projector_image_inter (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  unfold E
  rw [endomorphism_image_inf_of_commute (by rw [sum_projectors_mul, Set.inter_self])
    (by rw [sum_projectors_mul, Set.inter_self]) (by rw [sum_projectors_mul, sum_projectors_mul, Set.inter_comm]),
    sum_projectors_mul]
theorem projector_image_union (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (le_of_unit_submodule_le fun w hw ↦ mem_unit_sup_iff_exists_add.2 ⟨_, project_mem_image_of_inter_subset hw fun k _ h ↦ h.2, _,
    project_mem_image_of_inter_subset hw fun k hk h ↦ hk.resolve_left h.2, (F.project_inter_add_project_diff _ A w).trans (F.mem_iff_coordinate_constraints.1 hw)⟩)
    (sup_le (projector_image_mono Set.subset_union_left) (projector_image_mono Set.subset_union_right))
theorem projector_image_eq_top_of_forall_mem (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, projector_image_univ]
theorem projector_image_eq_bot_of_forall_not_mem (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, projector_image_empty]
theorem mem_compl_image_iff_project_eq_zero (A : Set I) (w : M.W) : w ∈ unitSubmodule (F.E Aᶜ) ↔ F.p A w = 0 :=
  ⟨fun hw ↦ project_eq_zero_of_disjoint_support hw fun _ hk ↦ hk,
    fun h0 ↦ mem_projector_image_of_project_eq_zero (A := Set.univ) (F.projector_image_univ ▸ mem_unit_top w) h0 fun _ _ hk ↦ hk⟩
theorem isCompl_projector_images (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← projector_image_inter, Set.inter_compl_self, projector_image_empty]),
    codisjoint_iff.2 (by rw [← projector_image_union, Set.union_compl_self, projector_image_univ])⟩
theorem projector_image_compatible_compl (A B : Set I) : IsSplitBy (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [IsSplitBy, ← projector_image_inter, ← projector_image_inter, ← projector_image_union, Set.inter_union_compl]
theorem val_projector_image_union_le (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [projector_image_union, ← val_sup_add_val_inf]
  linarith [val_nonneg_of_normalized (F.E A ⊓ F.E B)]
theorem val_projector_image_sdiff (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := val_sup_add_val_inf (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := by grind
  rw [← projector_image_union, ← projector_image_inter, F.projector_image_eq_bot_of_forall_not_mem (A := B ∩ (A ∩ Bᶜ)) fun k hk ↦ hk.2.2 hk.1,
    val_bot, u] at e
  linarith
theorem projector_image_le_of_singleton_le {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine endomorphism_image_sum_le_of_forall fun k _ ↦ ?_
  split_ifs with hk
  rw [← F.sum_projectors_singleton]
  exact h k hk
  simp [endomorphism_image_zero]
private theorem projector_image_eq_iSup_singletons (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.projector_image_le_of_singleton_le fun k hk ↦ le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ ↦ iSup_le fun hk ↦ projector_image_mono (Set.singleton_subset_iff.2 hk))

def IsDegreeRealization (c : IntegralOppositePair M) (f : I → ℤ) :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
/-- Builds a filtration from projector images supported on the upper level sets of bounded integer weights. -/
theorem is_filtration_of_projector_weights (f : I → ℤ) :
    IsValuedFiltration fun a : ℝ ↦ F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ ↦ F.E {k | a ≤ f k}) = _ from funext fun a ↦ F.projector_image_eq_iSup_singletons _]
  exact ValuedFiltration.is_filtration_finset_threshold_sup _ _ _ (by simpa [projector_image_univ] using (F.projector_image_eq_iSup_singletons Set.univ).symm)
theorem projector_filtration_is_bounded {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    IsBoundedIntegralFiltration (F.is_filtration_of_projector_weights f).actOnFiltration2 R := by
  refine ⟨fun a ↦ ?_, F.projector_image_eq_top_of_forall_mem fun k ↦ ?_, F.projector_image_eq_bot_of_forall_not_mem fun k ↦ ?_⟩
  simp [Int.cast_le, Int.ceil_le]
  exact_mod_cast (abs_le.1 (hf k)).1
  simp 
  exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem scalar_extension_comparison {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : IntegralOppositePair M, c.R = R ∧ F.IsDegreeRealization c f := by
  refine ⟨⟨(F.is_filtration_of_projector_weights f).actOnFiltration2, (F.is_filtration_of_projector_weights (-f)).actOnFiltration2, R, ?_, F.projector_filtration_is_bounded hf⟩, rfl,
    fun a ↦ ⟨rfl, by simp⟩⟩
  refine is_opposite_of_isCompl_on_dense ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha ↦ ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k ↦ by
    simp 
    grind
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]
  exact F.isCompl_projector_images _
/-- Every integer weighting of a finite projector decomposition yields a split opposite filtration pair. -/
theorem exists_pair_of_projector_weights (f : I → ℤ) : ∃ c, F.IsDegreeRealization c f :=
  (F.scalar_extension_comparison (f := f) (R := ∑ k, (f k).natAbs) fun k ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun k ↦ (f k).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).imp fun _ ↦ And.right
variable (F : ProjectorDecomposition M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def selectedGradedLayers (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def gradedTarget (f : I → ℤ) (Z : M.Sub Unit) := ⨆ n, F.selectedGradedLayers f Z n
/-- A subspace is stable under projection to each fiber of the integer weighting. -/
def IsWeightStable (h : I → ℤ) (Z : M.Sub Unit) := ∀ m, ∀ w ∈ unitSubmodule Z, F.p {k | h k = m} w ∈ unitSubmodule Z
variable {F}
theorem IsDegreeRealization.add_degree_step {c : IntegralOppositePair M} (hc : F.IsDegreeRealization c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  rw [(hc n).1]
  simp
theorem IsDegreeRealization.opposite_step_eq_lower_weight_image {c : IntegralOppositePair M} (hc : F.IsDegreeRealization c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]
  simp
theorem IsDegreeRealization.localAssociatedGradedSubspace {c : IntegralOppositePair M} (hc : F.IsDegreeRealization c f) (Z : M.Sub Unit) :
    c.localAssociatedGradedSubspace Unit Z = F.gradedTarget f Z := by
  refine iSup_congr fun m ↦ ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]
    congr 1
    ext k
    exact_mod_cast Int.add_one_le_iff
  simp [coordinate_product_unit_const, selectedGradedLayers, e, hc.add_degree_step, hc.opposite_step_eq_lower_weight_image]
theorem IsDegreeRealization.eq {c c' : IntegralOppositePair M} (hc : F.IsDegreeRealization c f) (hc' : F.IsDegreeRealization c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨ValuedFiltration.ext (funext fun a ↦ (hc' a).1.trans (hc a).1.symm),
    ValuedFiltration.ext (funext fun a ↦ (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem graded_target_monotone (f : I → ℤ) : Monotone (F.gradedTarget f) := fun _ _ h ↦
  iSup_mono fun _ ↦ inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem val_graded_eq (f : I → ℤ) (Z : M.Sub Unit) : val (F.gradedTarget f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exists_pair_of_projector_weights f
  rw [← hc.localAssociatedGradedSubspace]
  exact c.associated_graded_rank_eq Unit Z
theorem reduction_rank_dist_le (f : I → ℤ) (Y Z : M.Sub Unit) : valuationDistance (F.gradedTarget f Y) (F.gradedTarget f Z) ≤ valuationDistance Y Z :=
  valuation_distance_image_le (F.graded_target_monotone f) (F.val_graded_eq f) Y Z
theorem specialization_dist_le_four_mul_rank {c c' : IntegralOppositePair M} (hc : F.IsDegreeRealization c f) (hc' : F.IsDegreeRealization c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : SaturatedGradedFamily M) {γ} (hγ : γ.det ≠ 0) :
    valuationDistance (X.gradedJetEvaluation γ c) (X.gradedJetEvaluation γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P ↦ by
    rw [← projector_image_inter, ← projector_image_inter]
    congr 1
    aesop
  have := SaturatedGradedFamily.specialization_dist_le_four_mul_rank hγ X c c' (F.isCompl_projector_images Bᶜ)
    (fun a ↦ by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, projector_image_compatible_compl, and_self])
    fun a ↦ by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ ↦ a ≤ (n : ℝ), off fun n : ℤ ↦ a ≤ -(n : ℝ)⟩
  simpa
theorem dist_grade_le_of_eq_off_set (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    valuationDistance (F.gradedTarget f Z) (F.gradedTarget g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exists_pair_of_projector_weights f
  obtain ⟨c', hc'⟩ := F.exists_pair_of_projector_weights g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.specialization_dist_le_four_mul_rank hc hc' hB (SaturatedGradedFamily.const Z) h1
  rwa [SaturatedGradedFamily.cell_specialization_const h1, SaturatedGradedFamily.cell_specialization_const h1, hc.localAssociatedGradedSubspace, hc'.localAssociatedGradedSubspace] at this
variable {F}
/-- The projection to a weight is the unique lower representative modulo the strict upper step. -/
theorem project_weight_iff {n : ℤ} {z y} (hz : z ∈ unitSubmodule (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z = y ↔ y - z ∈ unitSubmodule (F.E {k | n < f k}) ∧
      y ∈ unitSubmodule (F.E {k | f k ≤ n}) := by
  rw [project_eq_of_agree_on_support hz (B' := {k | f k ≤ n}) (by tiles),
    show {k | n < f k} = {k | f k ≤ n}ᶜ from Set.ext fun _ ↦ by simp,
    F.mem_compl_image_iff_project_eq_zero, map_sub, sub_eq_zero]
  constructor
  rintro rfl
  exact ⟨by rw [project_project_eq_inter, Set.inter_self], F.project_mem_projector_image _ _⟩
  rintro ⟨h, hy⟩
  exact h.symm.trans (F.mem_iff_coordinate_constraints.1 hy)
theorem mem_int_graded_piece_iff {n : ℤ} {y : M.W} :
    y ∈ unitSubmodule (F.selectedGradedLayers f Z n) ↔ ∃ z ∈ unitSubmodule Z, z ∈ unitSubmodule (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  rw [selectedGradedLayers, mem_unit_inf_iff, mem_unit_sup_iff_exists_sub]
  exact ⟨fun ⟨⟨z, ⟨hz, hu⟩, hs⟩, hl⟩ ↦ ⟨z, hz, hu, (project_weight_iff hu).2 ⟨hs, hl⟩⟩,
    fun ⟨z, hz, hu, e⟩ ↦ by
      obtain ⟨hs, hl⟩ := (project_weight_iff hu).1 e
      tauto⟩
theorem mem_graded_target_iff_grade_mem {n : ℤ} {z} (hz : z ∈ unitSubmodule Z) (hz' : z ∈ unitSubmodule (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ unitSubmodule (F.gradedTarget f Z) :=
  unit_submodule_mono (le_iSup (F.selectedGradedLayers f Z) n) (mem_int_graded_piece_iff.2 ⟨z, hz, hz', rfl⟩)
theorem graded_eq_finset_sup {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.gradedTarget f Z = s.sup (F.selectedGradedLayers f Z) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (Finset.sup_le fun n _ ↦ le_iSup (F.selectedGradedLayers f Z) n)
  by_cases h : n ∈ s
  exact Finset.le_sup h
  refine le_of_unit_submodule_le fun y hy ↦ ?_
  obtain ⟨z, -, -, rfl⟩ := mem_int_graded_piece_iff.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k hk ↦ h (hk ▸ hs k), project_empty_apply]
  simp
theorem graded_submodule_le_of_steps_mem {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ unitSubmodule Z, z ∈ unitSubmodule (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    unitSubmodule (F.gradedTarget f Z) ≤ T := by
  rw [graded_eq_finset_sup (s := Finset.univ.image f) (by simp)]
  exact unit_submodule_finset_sup_le fun n _ y hy ↦ by
    obtain ⟨z, hz, hz', rfl⟩ := mem_int_graded_piece_iff.1 hy
    simp_all
theorem graded_le_of_projected_steps_le {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ unitSubmodule Z, z ∈ unitSubmodule (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ unitSubmodule T) : F.gradedTarget f Z ≤ T :=
  le_of_unit_submodule_le fun _ hw ↦ graded_submodule_le_of_steps_mem H hw
/-- Bounds the associated graded using projected steps from each stable weight fiber. -/
theorem graded_le_of_fiberwise_steps_le {T : M.Sub Unit} (integerNodeProjectiveConv : F.IsWeightStable h Z) (H : ∀ k0, ∀ z ∈ unitSubmodule Z,
    z ∈ unitSubmodule (F.E {k | f k0 ≤ f k ∧ h k = h k0}) → F.p {k | f k = f k0} z ∈ unitSubmodule T) : F.gradedTarget f Z ≤ T := by
  refine graded_le_of_projected_steps_le fun n z hz hz' ↦ ?_
  rw [← F.sum_project_over_image_eq h]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases e : ∃ k0, f k0 = n ∧ h k0 = m
  obtain ⟨k0, rfl, rfl⟩ := e
  rw [← F.project_project_eq_inter]
  exact H k0 _ (integerNodeProjectiveConv _ z hz) (project_mem_image_of_inter_subset hz' (by tiles))
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk ↦ e ⟨k, hk⟩,
    project_empty_apply]
  simp
theorem is_weight_stable_graded_neg (F : ProjectorDecomposition M I) f (Z : M.Sub Unit) : F.IsWeightStable f (F.gradedTarget (-f) Z) :=
    fun m _ hw ↦
  graded_submodule_le_of_steps_mem (T := (unitSubmodule (F.gradedTarget (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' ↦ by
    rw [Submodule.mem_comap, F.project_project_eq_inter]
    by_cases e : m = -n
    rw [project_eq_of_agree_on_support hz' (B' := {k | (-f) k = n}) (by tiles)]
    exact mem_graded_target_iff_grade_mem hz hz'
    rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), project_empty_apply]
    simp) hw
theorem graded_projector_image_eq (F : ProjectorDecomposition M I) f (A : Set I) : F.gradedTarget f (F.E A) = F.E A :=
  eq_of_le_of_val_le (graded_le_of_projected_steps_le fun _ _ hz _ ↦ project_mem_image_of_inter_subset hz fun _ hk _ ↦ hk) (F.val_graded_eq f _).ge
theorem val_graded_inf_upper_step (F : ProjectorDecomposition M I) (f : I → ℤ) Z n :
    val (F.gradedTarget f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  obtain ⟨c, hc⟩ := F.exists_pair_of_projector_weights f
  rw [← hc.localAssociatedGradedSubspace, ← hc.add_degree_step]
  exact (exists_opposite_step_projectors c.opposite_pairs c.int).choose_spec.rank_graded_target_inf_step Z n
theorem graded_eq_of_same_fiber_order (integerNodeProjectiveConv : F.IsWeightStable h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.gradedTarget f Z = F.gradedTarget g Z := by
  have key {f g : I → ℤ} (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.gradedTarget f Z ≤ F.gradedTarget g Z :=
    graded_le_of_fiberwise_steps_le integerNodeProjectiveConv fun k' z hz hz' ↦ by
      rw [project_eq_of_agree_on_support hz' (B' := {k | g k = g k'}) fun k hk ↦ by
        grind]
      exact mem_graded_target_iff_grade_mem hz (unit_submodule_mono (projector_image_mono fun k hk ↦
        (H k' k hk.2.symm).1 hk.1) hz')
  exact (key H).antisymm (key fun k l e ↦ (H k l e).symm)
theorem dist_grade_grade_le_of_order_off_set (hY : F.IsWeightStable h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    valuationDistance (F.gradedTarget g (F.gradedTarget f Y)) (F.gradedTarget g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k ↦ Finset.univ.filter fun l ↦ h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by aesop
  let f' : I → ℤ := fun k ↦ (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have H' (k l) (e : h k = h l) (e' : g k ≤ g l) : f' k ≤ f' l := Finset.sup'_le _ _ fun m hm ↦
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)
  rw [← show F.gradedTarget g (F.gradedTarget f' Y) = F.gradedTarget g Y by
    refine (eq_of_le_of_val_le (graded_le_of_fiberwise_steps_le hY fun k' z hz hz' ↦ ?_)
      (le_of_eq (by rw [val_graded_eq, val_graded_eq, val_graded_eq]))).symm
    have := mem_graded_target_iff_grade_mem (f := g) (mem_graded_target_iff_grade_mem (f := f') hz
      (unit_submodule_mono (projector_image_mono fun k hk ↦ H' k' k hk.2.symm hk.1) hz')) (project_mem_image_of_inter_subset hz' fun k hk _ ↦ hk.1)
    rwa [F.project_project_eq_inter, project_eq_of_agree_on_support hz' (B' := {k | g k = g k'}) fun k hk ↦ by
      aesop] at this]
  exact (F.reduction_rank_dist_le g _ _).trans (F.dist_grade_le_of_eq_off_set (fun k hk ↦
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl ↦ H k hk l (mem.1 hl).1 (mem.1 hl).2)) Y)
end ProjectorDecomposition
/-- Sums the ranks of intersections with a fixed subspace over the specified levels. -/
def sumIntersectionRanks (x : ℤ → M.Sub Unit) (s : Finset ℤ) Z := ∑ n ∈ s, val (Z ⊓ x n)
theorem sum_inf_val_le_card_mul_total_rank (x : ℤ → M.Sub Unit) s Z :
    sumIntersectionRanks x s Z ≤ s.card * M.totalValuation :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ ↦ val_le_total_valuation (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem sum_inf_val_sub_le_card_mul_dist (x : ℤ → M.Sub Unit) s Y Z :
    sumIntersectionRanks x s Y - sumIntersectionRanks x s Z ≤ s.card * valuationDistance Y Z := by
  rw [sumIntersectionRanks, sumIntersectionRanks, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ ↦ (le_abs_self _).trans
    ((abs_val_sub_val_le_valuation_distance _ _).trans (valuation_distance_inf_inf_le Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace ProjectorDecomposition
variable (F : ProjectorDecomposition M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem graded_inf_image_le_graded_inf (A : Set I) : F.gradedTarget g (Z ⊓ F.E A) ≤ F.gradedTarget g Z ⊓ F.E A :=
  le_inf (F.graded_target_monotone g inf_le_left) ((F.graded_target_monotone g inf_le_right).trans (F.graded_projector_image_eq g A).le)
theorem sum_inf_val_le_sum_graded_inf_val (A : ℤ → Set I) :
    sumIntersectionRanks (fun n ↦ F.E (A n)) s Z ≤ sumIntersectionRanks (fun n ↦ F.E (A n)) s (F.gradedTarget g Z) :=
  Finset.sum_le_sum fun n _ ↦
    (F.val_graded_eq g _).symm.le.trans (val_le_val_of_le (F.graded_inf_image_le_graded_inf g Z (A n)))
theorem sum_inf_val_graded_weights_eq :
    sumIntersectionRanks (fun n ↦ F.E {k | n ≤ f k}) s (F.gradedTarget f Z) = sumIntersectionRanks (fun n ↦ F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ ↦ F.val_graded_inf_upper_step f Z n
theorem graded_piece_mono_under_grading (n : ℤ) :
    (F.gradedTarget g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.gradedTarget g (F.selectedGradedLayers f Z n) := by
  refine le_of_unit_submodule_le fun w hw ↦ ?_
  obtain ⟨u, hu, v, statusFlagWeight, rfl⟩ := mem_unit_sup_iff_exists_add.1 (mem_unit_inf_iff.1 hw).1
  rw [← F.mem_iff_coordinate_constraints.1 (mem_unit_inf_iff.1 hw).2, map_add, project_eq_zero_of_disjoint_support statusFlagWeight (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (graded_submodule_le_of_steps_mem (T := (unitSubmodule (F.gradedTarget g (F.selectedGradedLayers f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' ↦ ?_) hu)
  rw [Submodule.mem_comap, F.project_project_eq_inter, Set.inter_comm, ← F.project_project_eq_inter]
  exact mem_graded_target_iff_grade_mem (mem_int_graded_piece_iff.2 ⟨z, (mem_unit_inf_iff.1 hz).1, (mem_unit_inf_iff.1 hz).2,
    (project_eq_of_agree_on_support (mem_unit_inf_iff.1 hz).2 (by tiles)).symm⟩) (project_mem_image_of_inter_subset hz' fun _ hk _ ↦ hk)
/-- Bounds the distance between opposite orders of grading by twice the gain in summed intersection ranks. -/
theorem dist_grade_commute_le_sum_rank_gain (hs : ∀ k, f k ∈ s) : valuationDistance (F.gradedTarget f (F.gradedTarget g Z)) (F.gradedTarget g (F.gradedTarget f Z)) ≤
    2 * (sumIntersectionRanks (fun n ↦ F.E {k | n ≤ f k}) s (F.gradedTarget g Z) -
      sumIntersectionRanks (fun n ↦ F.E {k | n ≤ f k}) s Z) := by
  have sub (t : Finset ℤ) : rel (t.sup (F.selectedGradedLayers f (F.gradedTarget g Z))) (F.gradedTarget g (F.gradedTarget f Z)) ≤
      ∑ n ∈ t, (val (F.gradedTarget g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := by
    refine Finset.induction_on t (by
        simp [rel])
      fun n t hn ih ↦ ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (rel_sup_left_le_add _ _ _).trans (add_le_add ?_ ih)
    refine (rel_le_rel_of_right_ge _ ((F.graded_piece_mono_under_grading f g Z n).trans (F.graded_target_monotone g (le_iSup (F.selectedGradedLayers f Z) n)))).trans ((rel_inf_inf_le _ _ _).trans
      ((rel_sup_sup_le _ _ _).trans_eq ?_))
    rw [rel, inf_eq_right.2 (F.graded_inf_image_le_graded_inf g Z _), F.val_graded_eq]
  have h1 := sub s
  rw [← graded_eq_finset_sup (F := F) (Z := F.gradedTarget g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := val_sub_eq_rel_sub_rel (F.gradedTarget f (F.gradedTarget g Z)) (F.gradedTarget g (F.gradedTarget f Z))
  simp [val_graded_eq] at h2
  simp [sumIntersectionRanks, valuation_distance_eq_rel_add_rel]
  linarith
end ProjectorDecomposition

theorem stable_transformed_bundle_of_stable (X : SaturatedGradedFamily M) {u : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (hX : ∀ e, (X.b e).IsEndomorphismStable u.1)
    γ q : (X.jetFiber γ q).IsEndomorphismStable u.1 := by
  have h : X.jetFiber γ q ≤ endomorphismPreimage u (X.jetFiber γ q) := by
    refine iSup_le fun e ↦ (endomorphism_image_preimage_gc u).le_iff_le.1 ?_
    rw [endomorphism_image_matrix_map_comm]
    refine le_trans (subspace_le_iff_coe_le.2 fun y hy ↦ ?_)
      (le_iSup (fun e ↦ ((X.b e).pullbackTensorValuation (homogeneousSubstitutionMatrix γ e)).map (trunc K q e)) e)
    obtain ⟨z, hz, rfl⟩ := mem_subspace_map.1 hy
    obtain ⟨w, hw, rfl⟩ := mem_endomorphism_image_iff.1 hz
    refine mem_subspace_map.2 ⟨fun i ↦ u.1 (w i), ?_, rfl⟩
    show generated_subspace_action M.W _ (fun i ↦ u.1 (w i)) ∈ (X.b e).1
    rw [SubspaceSystem.endomorphism_commutes_matrix_action]
    aesop
  simpa
/-- Extracting coordinates in a fixed residue class of a pulled bundle yields a member of the original transformed bundle. -/
theorem mem_bundle_of_pull_stride (X : SaturatedGradedFamily M) {γ} (hg : γ.det ≠ 0) {r ρ n m : ℕ} (hr : ρ
    < r)
    (hm : r * m + ρ < n + r) {s} (hs : s ∈ (GradedSubspaceFamily.pull r (X.jetFiber γ) n).1) (cycleRowOrdinal : Fin m →
        Fin n)
    (hix : ∀ b, (cycleRowOrdinal b : ℕ) = r * b + ρ) : (fun b ↦ s (cycleRowOrdinal b)) ∈ (X.jetFiber γ m).1 := by
  have hm' : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le (by omega)).2 (by
    grind)
  rw [← X.trunc_map_jet_fiber_eq hg hm']
  refine ⟨_, ((iInf_le (fun ρ' : Fin r ↦ (X.jetFiber γ _).pullbackTensorValuation (residueCoordinateMatrix K r ρ' n)) ⟨ρ, hr⟩) hs), funext fun b ↦ ?_⟩
  have hb := lt_of_lt_of_le b.2 hm'
  rw [generated_subspace_action_apply, Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hj ↦ by
      rw [show trunc K m _ b j = 0 from ite_eq_right fun h ↦ hj (Fin.ext h.symm), zero_smul]) (by
          simp),
    show trunc K m _ b ⟨b, hb⟩ = 1 from ite_eq_left rfl, one_smul, generated_subspace_action_apply,
    Finset.sum_eq_single (cycleRowOrdinal b) (fun i _ hi ↦ by
      rw [show residueCoordinateMatrix K r ρ n ⟨b, hb⟩ i = 0 from ite_eq_right fun h ↦ hi (Fin.ext (h.trans (hix
          b).symm)), zero_smul])
      (by simp),
    show residueCoordinateMatrix K r ρ n ⟨b, hb⟩ (cycleRowOrdinal b) = 1 from ite_eq_left (hix b), one_smul]
theorem mul_add_le_iff_index_lt_or_eq {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  have := mul_le_mul_of_nonneg_left (show a + 1 ≤ x by omega) (show 0 ≤ r by omega)
  rw [mul_add, mul_one] at this
  omega
  omega
  have := mul_le_mul_of_nonneg_left (show x + 1 ≤ a by omega) (show 0 ≤ r by omega)
  grind
namespace ProjectorDecomposition
variable {F : ProjectorDecomposition M I} {x : I → ℤ}
open GradedLeadingTerms

/-- The intrinsic leading fiber is the sum of the weight projections of constrained jets. -/
theorem IsDegreeRealization.mem_leading {c : IntegralOppositePair M} (hc : F.IsDegreeRealization c x)
    {X : SaturatedGradedFamily M} {γ} {y} :
    y ∈ unitSubmodule (leadingFiber X γ c) ↔
      ∃ s ∈ (X.jetFiber γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1), s i ∈ unitSubmodule (F.E {k | (c.R : ℤ) - (i : ℕ) ≤ x k})) ∧
        ∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i) = y := by
  rw [mem_filtered_image_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  simp only [integerStep, hc.add_degree_step]
  refine and_congr_right fun hi ↦ iff_of_eq (congrArg (· = y) (Finset.sum_congr rfl fun i _ ↦ ?_))
  refine ((project_weight_iff (hi i)).2 ?_).symm
  have hs := neg_mem (sub_component_mem_next_step (c := c) (m := c.R - (i : ℕ)) (w := s i) (by
    rw [integerStep, hc.add_degree_step]
    simp_all))
  have ho := grade_component_mem_opposite c ((c.R : ℤ) - (i : ℕ)) (s i)
  simp only [integerStep, hc.add_degree_step] at hs
  rw [integerStep, Int.cast_neg, hc.opposite_step_eq_lower_weight_image] at ho
  simp_all

theorem is_weight_stable_leading {c : IntegralOppositePair M} (hc : F.IsDegreeRealization c x)
    {X : SaturatedGradedFamily M} {γ : Matrix (Fin 2) (Fin 2) K} {h : I → ℤ}
    (stable : ∀ m, (X.jetFiber γ (2 * c.R + 1)).IsEndomorphismStable (F.p {k | h k = m})) :
    F.IsWeightStable h (leadingFiber X γ c) := by
  intro m w hw
  obtain ⟨s, hTupleMem, hs, rfl⟩ := hc.mem_leading.1 hw
  refine hc.mem_leading.2 ⟨fun i ↦ F.p {k | h k = m} (s i), stable m s hTupleMem, fun i ↦ F.project_mem_image_of_inter_subset (hs i) (by
      tiles), ?_⟩
  simp [F.project_project_eq_inter, Set.inter_comm]
theorem cell_specialization_pull {base : IntegralOppositePair M} (hbase : F.IsDegreeRealization base x) (hx : ∀ k, |x k| ≤ base.R) (X : SaturatedGradedFamily M) (Λ : IsAdmissibleReindexing K) s0
    {w : I → ℤ} (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c}
    (hc : F.IsDegreeRealization c fun k ↦ Λ.q * x k + w k) :
    (X.pull Λ).gradedJetEvaluation (projectiveChartMatrix s0) c =
      F.gradedTarget (-x) (F.gradedTarget w (leadingFiber X (projectiveChartMatrix (Λ.up 1 s0)) base)) := by
  have hq := Λ.q_pos
  have hMatrixDetNeZero (t : OnePoint K) : (projectiveChartMatrix t).det ≠ 0 := by simp [projective_chart_det_eq_one]
  have hy (k) : |Λ.q * x k + w k| ≤ ((Λ.q * base.R + (Λ.q - 1) : ℕ) : ℤ) := by
    have h1 := abs_le.1 (hx k)
    have h2 := hw k
    have h3 : (Λ.q : ℤ) * -base.R ≤ Λ.q * x k := by nlinarith
    have h4 : (Λ.q : ℤ) * x k ≤ Λ.q * base.R := by simp_all
    grind
  obtain ⟨c', hR', hc'⟩ := F.scalar_extension_comparison hy
  obtain ⟨hz, hz'⟩ := hc.eq hc'
  rw [← cell_specialization_eq_of_steps_eq (hMatrixDetNeZero s0) (X.pull Λ) hz hz']
  refine eq_of_le_of_val_le ?_ ?_
  swap
  rw [F.val_graded_eq, F.val_graded_eq, RankedSubspaceSystem.lattice_val_eq_subspace_rank, rank_leading_fiber X (hMatrixDetNeZero _),
    ← (X.frobenius_pull_degree_defect Λ).1]
  exact (rank_cell_specialization (hMatrixDetNeZero s0) (X.pull Λ) c').ge
  refine iSup_le fun j ↦ le_of_unit_submodule_le fun v statusFlagWeight ↦ ?_
  have hC : c'.z'.step ((j : ℕ) - (c'.R : ℝ)) = F.E {k | Λ.q * x k + w k ≤ (c'.R : ℤ) - (j : ℕ)} := by
    rw [← hc'.opposite_step_eq_lower_weight_image]
    congr 1
    push_cast
    ring
  simp only [mem_unit_inf_iff, GradedLeadingTerms.mem_graded_piece_iff, hC, GradedLeadingTerms.integerStep,
    hc'.add_degree_step, Fin.lt_def, Int.add_one_le_iff] at statusFlagWeight
  obtain ⟨⟨s, hTupleMem, hs, hd⟩, hl⟩ := statusFlagWeight
  obtain rfl := (project_weight_iff (by simpa using hs j)).2 ⟨hd, hl⟩
  rw [SaturatedGradedFamily.frobenius_pull_jet_fiber] at hTupleMem
  have hExpandedIndexBound : ((c'.R : ℕ) : ℤ) = Λ.q * base.R + Λ.q - 1 := by
    omega
  obtain ⟨d, r, hRemainderCondition, hj⟩ : ∃ d r, r < Λ.q ∧ (j : ℕ) = Λ.q * d + r :=
    ⟨_, _, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have e (y : ℕ) : (c'.R : ℤ) - ((Λ.q * y + r : ℕ) : ℤ) = Λ.q * ((base.R : ℤ) - y) + (Λ.q - 1 - r) := by
    grind
  have digit_eq (k) : (Λ.q : ℤ) * x k + w k = (c'.R : ℤ) - (j : ℕ) ↔
      x k = base.R - d ∧ w k = Λ.q - 1 - r := by
    rw [hj, e, le_antisymm_iff, mul_add_le_iff_index_lt_or_eq (hw k).1 (hw k).2.le (by omega) (by omega),
      mul_add_le_iff_index_lt_or_eq (by omega) (by omega) (hw k).1 (hw k).2]
    omega
  by_cases hb : d < 2 * base.R + 1
  swap
  rw [F.project_eq_zero_of_disjoint_support (F.mem_iff_coordinate_constraints.2 (F.project_univ_apply (s j))) fun k _ hk ↦ ?_]
  exact Submodule.zero_mem _
  have := (digit_eq k).1 hk
  have := abs_le.1 (hx k)
  omega
  let stride : Fin (2 * base.R + 1) → Fin (2 * c'.R + 1) := fun b ↦ ⟨Λ.q * b + r, by
    rw [hR']
    nlinarith [b.isLt, Nat.sub_add_cancel hq]⟩
  have hix (b) : (stride b : ℕ) = Λ.q * b + r := rfl
  have hlt (b : Fin (2 * base.R + 1)) : (stride b : ℕ) < (j : ℕ) ↔ (b : ℕ) < d := by
    simp_all
  have ht := mem_bundle_of_pull_stride X (hMatrixDetNeZero _) hRemainderCondition (m := 2 * base.R + 1) (by
    linarith) hTupleMem stride hix
  have encodedInput (b : Fin (2 * base.R + 1)) k (hk : k ∈ {k | (c'.R : ℤ) - ((stride b : ℕ) : ℤ) +
      (if (stride b : ℕ) < (j : ℕ) then 1 else 0) ≤ Λ.q * x k + w k}) :
      (base.R : ℤ) - (b : ℕ) ≤ x k ∧
        (x k = base.R - (b : ℕ) → (Λ.q - 1 - r : ℤ) + (if (b : ℕ) < d then 1 else 0) ≤ w k) := by
    simp only [Set.mem_ofPred_eq, hlt] at hk
    rw [hix, e, add_assoc, mul_add_le_iff_index_lt_or_eq (by omega)
      (by omega) (hw k).1 (hw k).2] at hk
    omega
  set u := ∑ b : Fin (2 * base.R + 1), F.p {k | x k = base.R - (b : ℕ)} (s (stride b)) with hNormParameterDef
  have hu : u ∈ unitSubmodule (leadingFiber X (projectiveChartMatrix (Λ.up 1 s0)) base) :=
    hbase.mem_leading.2 ⟨fun b ↦ s (stride b), ht, fun b ↦ unit_submodule_mono (F.projector_image_mono fun k hk ↦ (encodedInput b k hk).1)
      (hs (stride b)), rfl⟩
  convert mem_graded_target_iff_grade_mem (f := -x) (n := -((base.R : ℤ) - d))
    (mem_graded_target_iff_grade_mem (f := w) (n := Λ.q - 1 - r) hu (Submodule.sum_mem _ fun b _ ↦ F.project_mem_image_of_inter_subset (hs (stride b)) fun k hk hk' ↦ by
      have := (encodedInput b k hk).2 hk'
      simp only [Set.mem_ofPred_eq]
      split_ifs at this <;> omega)) (by
    rw [hNormParameterDef, map_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [F.project_project_eq_inter]
    refine F.project_mem_image_of_inter_subset (hs (stride b)) fun k hk ⟨h1, h2⟩ ↦ ?_
    have := (encodedInput b k hk).2 h2
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h2 ⊢
    split_ifs at this <;> omega) using 1
  rw [hNormParameterDef, map_sum, map_sum, Finset.sum_eq_single ⟨d, hb⟩ (fun b _ hb' ↦ ?_) (by simp)]
  rw [F.project_project_eq_inter, F.project_project_eq_inter, show stride ⟨d, hb⟩ = j from Fin.ext hj.symm]
  refine F.project_eq_of_agree_on_support (F.mem_iff_coordinate_constraints.2 (F.project_univ_apply _)) fun k _ ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply]
  rw [digit_eq k]
  constructor <;> intro h <;> omega
  rw [F.project_project_eq_inter, F.project_project_eq_inter, F.project_eq_zero_of_disjoint_support (F.mem_iff_coordinate_constraints.2 (F.project_univ_apply _)) fun k _ hk ↦ ?_]
  obtain ⟨⟨h1, -⟩, h3⟩ := hk
  simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h3
  grind
end ProjectorDecomposition

/-- Bounds the distance between two iterated gradings by exceptional ranks and the gain in coarse filtration intersection ranks. -/
theorem ProjectorDecomposition.dist_iterated_grade_le_rank_losses (F : ProjectorDecomposition M I) {x h w₀ w w' c' : I → ℤ} {Y}
    (hY : F.IsWeightStable h Y) {s}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B0}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B0, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    valuationDistance (F.gradedTarget (-x) (F.gradedTarget w' Y)) (F.gradedTarget c' (F.gradedTarget (-x) (F.gradedTarget w Y))) ≤ 4 * val (F.E B) +
      2 * (sumIntersectionRanks (fun n ↦ F.E {k | n ≤ (-x) k}) s (F.gradedTarget (-x) (F.gradedTarget w' Y)) -
        sumIntersectionRanks (fun n ↦ F.E {k | n ≤ (-x) k}) s (F.gradedTarget (-x) (F.gradedTarget w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B0))) := by
  rw [ProjectorDecomposition.graded_eq_of_same_fiber_order (F.is_weight_stable_graded_neg x _) hc',
    F.sum_inf_val_graded_weights_eq, F.sum_inf_val_graded_weights_eq]
  refine (valuation_distance_triangle _ (F.gradedTarget (-x) (F.gradedTarget w' (F.gradedTarget w Y))) _).trans ?_
  have tendsto_of_approximation := ProjectorDecomposition.dist_grade_grade_le_of_order_off_set hY H
  have r := sum_inf_val_sub_le_card_mul_dist (fun n ↦ F.E {k | n ≤ (-x) k}) s
  linarith [(F.reduction_rank_dist_le (-x) _ _).trans ((valuation_distance_comm _ _).trans_le tendsto_of_approximation),
    F.dist_grade_commute_le_sum_rank_gain _ w' (F.gradedTarget w Y) _ hs,
    r (F.gradedTarget w' (F.gradedTarget w Y)) (F.gradedTarget w' Y), r (F.gradedTarget w (F.gradedTarget w₀ Y)) (F.gradedTarget w Y),
    mul_le_mul_of_nonneg_left tendsto_of_approximation s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (ProjectorDecomposition.dist_grade_grade_le_of_order_off_set hY H₀) s.card.cast_nonneg,
    F.sum_inf_val_le_sum_graded_inf_val w (F.gradedTarget w₀ Y) s fun n ↦ {k | n ≤ (-x) k}]
section
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- Builds the digit map from the specified iterate of Frobenius with scale p raised to the iteration index. -/
def iteratedFrobeniusDigitMap (i : ℕ) : IsAdmissibleReindexing K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ ↦ rfl, fun s ↦ by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]
    rfl⟩
variable {K}
theorem iterated_frobenius_up_inv_direction f i (s : OnePoint K) :
    (iteratedFrobeniusDigitMap K p i).up 1 ((IsAdmissibleReindexing.frobeniusAction K p).inverseIterate (f + i) s) = (IsAdmissibleReindexing.frobeniusAction K p).inverseIterate f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem inverse_frobenius_direction_zero f : (IsAdmissibleReindexing.frobeniusAction K p).inverseIterate f (0 : K) = (0 : K) :=
  by simp [IsAdmissibleReindexing.inverseIterate]
theorem iterated_frobenius_up_zero (i : ℕ) : (iteratedFrobeniusDigitMap K p i).up 1 (0 : K) = (0 : K) :=
  by simp [IsAdmissibleReindexing.up]
variable [Infinite K]
/-- Identifies the generator evaluation at an increased index with the evaluation of the pullback along the iterated Frobenius digit map. -/
theorem gen_eval_add_eq_pull_iterate f i {X} hX (c : IntegralOppositePair M) :
    CompletedSubspaceFamily.cellSpecializationOrderMap (f + i) (0 : K) c (CompletedSubspaceFamily.gen (IsAdmissibleReindexing.frobeniusAction K p) f X hX) =
      (X.pull (iteratedFrobeniusDigitMap K p i)).gradedJetEvaluation (projectiveChartMatrix (0 : K)) c := by
  have hY := (X.frobenius_pull_degree_defect (iteratedFrobeniusDigitMap K p i)).2.1.2 hX
  have e : CompletedSubspaceFamily.gen (IsAdmissibleReindexing.frobeniusAction K p) f X hX = CompletedSubspaceFamily.gen _ (f + i) _ hY :=
    CompletedSubspaceFamily.ext fun s ↦ by
      show X.evaluationFiber (toRealCoordinates _) = (X.pull _).evaluationFiber (toRealCoordinates _)
      rw [SaturatedGradedFamily.frobenius_pull_evaluation_fiber _ _ _ (projective_coordinates_ne_zero _), ← IsAdmissibleReindexing.projective_coordinates_up_one, iterated_frobenius_up_inv_direction]
  have hc : c.smul ((IsAdmissibleReindexing.frobeniusAction K p).q ^ 0) = c := by
    simp [IntegralOppositePair.smul]
  have g := CompletedSubspaceFamily.cell_specialization_order_map_gen (Λ := IsAdmissibleReindexing.frobeniusAction K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, inverse_frobenius_direction_zero, hc] at g
  simp_all
/-- Expresses the digit generator evaluation as tuple grading followed by gradings for the remainder and negative coarse weight. -/
theorem ProjectorDecomposition.gen_eval_eq_iterated_digit_grading {F : ProjectorDecomposition M I} {x w : I → ℤ} {b : IntegralOppositePair M} (hb : F.IsDegreeRealization b x) (hx : ∀ k, |x k| ≤ b.R) f i
    {X} hX (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c}
    (hc : F.IsDegreeRealization c fun k ↦ (p ^ i : ℕ) * x k + w k) :
    CompletedSubspaceFamily.cellSpecializationOrderMap (f + i) (0 : K) c (CompletedSubspaceFamily.gen (IsAdmissibleReindexing.frobeniusAction K p) f X hX) =
      F.gradedTarget (-x) (F.gradedTarget w (GradedLeadingTerms.leadingFiber X (projectiveChartMatrix (0 : K)) b)) := by
  rw [gen_eval_add_eq_pull_iterate, ProjectorDecomposition.cell_specialization_pull hb hx X (iteratedFrobeniusDigitMap K p i) _ hw hc, iterated_frobenius_up_zero]
end

variable {J : Type} [Fintype J]

/-- An endomorphism preserving both summands commutes with their projection. -/
private theorem commute_of_stable_image_and_ker {q u : M.toSubspaceSystem.admissibleEndomorphismAlgebra}
    (hq : q * q = q) (h : Stab u (endomorphismImageTop q)) (h' : Stab u (endomorphismImageTop (1 - q))) :
    Commute u q := by
  rw [Stab, ← endomorphism_image_mul_eq, end_image_le_idem_image_iff hq] at h
  rw [Stab, ← endomorphism_image_mul_eq, end_image_le_idem_image_iff (IsIdempotentElem.one_sub hq),
    sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, sub_eq_zero] at h'
  exact h.symm.trans h'.symm
namespace ProjectorDecomposition
private theorem eq_compl_image_of_stable_compl (F : ProjectorDecomposition M I) {B} {S} (h : IsCompl (F.E B) S)
    (hS : ∀ A, Stab (F.P A) S) : S = F.E Bᶜ := by
  refine eq_of_le_of_val_le (le_of_unit_submodule_le fun w hw ↦ (F.mem_compl_image_iff_project_eq_zero B w).2 ?_) ?_
  have := mem_unit_inf_iff.2 ⟨F.project_mem_projector_image B w, endomorphism_image_le_iff.1 (hS B) _ hw⟩
  rw [h.inf_eq_bot] at this
  exact mem_unit_bot_iff.1 this
  have c := F.isCompl_projector_images B
  have eq := val_sup_add_val_inf (F.E B) S
  rw [h.inf_eq_bot, h.sup_eq_top, ← c.sup_eq_top, ← c.inf_eq_bot, val_sup_add_val_inf] at eq
  linarith
/-- Identifies both filtrations with the weighted projector decomposition from the first filtration formula and stability of the second. -/
theorem is_split_of_step_eq_of_stable (F : ProjectorDecomposition M I) {c} {f : I → ℤ}
    (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, Stab (F.P A) (c.z'.step a)) : F.IsDegreeRealization c f := by
  intro a
  refine ⟨by
    rw [c.int.1 a, hz]
    simp only [Int.ceil_le], ?_⟩
  have hc := (opposite_steps_is_compl c.opposite_pairs c.int a).symm
  rw [hz] at hc
  rw [eq_compl_image_of_stable_compl F hc (hz' _)]
  congr 1
  ext k
  simp [Set.mem_compl_iff, Set.mem_ofPred_eq, ← Int.cast_neg, ← Int.ceil_le]
  omega
/-- Fiberwise equality to projector images determines a weight stable subspace globally. -/
theorem eq_projector_image_of_fiber_eq (F : ProjectorDecomposition M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.IsWeightStable m S)
    {A : ℤ → Set I} (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) :
    S = F.E {k | k ∈ A (m k)} := by
  classical
  have e := F.sum_project_over_image_eq m Set.univ
  simp [project_univ_apply] at e
  refine le_antisymm (le_of_unit_submodule_le fun w hw ↦ ?_) (le_of_unit_submodule_le fun w hw ↦ ?_) <;> rw [← e w] <;>
    refine Submodule.sum_mem _ fun n hn ↦ ?_ <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
  have h1 := mem_unit_inf_iff.2 ⟨hS (m k) w hw, F.project_mem_projector_image _ w⟩
  rw [h k, ← projector_image_inter] at h1
  exact unit_submodule_mono (projector_image_mono fun l hl ↦ by
    simp_all) h1
  have h1 := project_mem_image_of_inter_subset (B := {l | m l = m k}) (C := A (m k) ∩ {l | m l = m k}) hw
    fun l hl hl' ↦ ⟨hl' ▸ hl, hl'⟩
  rw [projector_image_inter, ← h k] at h1
  exact (mem_unit_inf_iff.1 h1).1
theorem stable_sum_projectors_of_stable (F : ProjectorDecomposition M I) {S}
    (h : ∀ k, Stab (F.pr k) S) A : Stab (F.P A) S := by
  refine Stab.joinVal fun k _ ↦ ?_
  split_ifs
  exacts [h k, Stab.inducedConstruction _]
def finiteProduct (F : ProjectorDecomposition M I) (G : ProjectorDecomposition M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) :
    ProjectorDecomposition M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  mul_eq_zero_of_ne q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    rw [G.mul_eq_zero_of_ne _ _ fun e' ↦ hq (Prod.ext e e'), mul_zero]
    rw [F.mul_eq_zero_of_ne _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
variable (F : ProjectorDecomposition M I) (G : ProjectorDecomposition M J) (h : ∀ k l, Commute (F.pr k) (G.pr l))
theorem prod_projector_sum_fst_preimage (A : Set I) :
    (F.finiteProduct G h).P {q | q.1 ∈ A} = F.P A := by
  classical
  simp only [P, finiteProduct, Fintype.sum_prod_type, Set.mem_ofPred_eq, ← ite_zero_mul,
    ← Finset.mul_sum, G.sum, mul_one]
theorem prod_projector_image_snd_preimage (B : Set J) :
    (F.finiteProduct G h).E {q | q.2 ∈ B} = G.E B := by
  classical
  simp only [E, P, finiteProduct, Fintype.sum_prod_type_right, Set.mem_ofPred_eq, ← mul_ite_zero,
    ← Finset.sum_mul, F.sum, one_mul]
/-- Forms a projector decomposition by taking successive differences of a decreasing family of projectors. -/
def ofNestedProjectors (Q : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0)
    (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    ProjectorDecomposition M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  mul_eq_zero_of_ne i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]
    simp
    rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]
    simp
  sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn,
      sub_zero]
theorem nested_projectors_sum_upper (Q : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) n (h0 hn mul) k :
    (ofNestedProjectors Q n h0 hn mul).P {i | k ≤ i} = Q k := by
  rw [← mul_one (Q k), ← (ofNestedProjectors Q n h0 hn mul).sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ofNestedProjectors, Set.mem_ofPred_eq, Fin.le_def, mul_sub, mul]
  split_ifs with hi
  rw [max_eq_right hi, max_eq_right (by omega)]
  rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
end ProjectorDecomposition

/-- A projector decomposition refining an integer split pair and a truncated filtration at the prescribed real levels. -/
structure FiltrationSplitting (e : IntegralOppositePair M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I]
    extends ProjectorDecomposition M I where
  m : I → ℤ
  a : I → ℝ
  abs_weight_le_radius : ∀ k, |m k| ≤ e.R
  level_mem_truncation_interval : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  graded_slice_eq_projector_image : ∀ k, toProjectorDecomposition.E {l | m l = m k} = gradedSlice e (m k)
  pairwise_split : ∀ n S, IsSplitElement e.z e.z' S → S.endomorphismImage (toProjectorDecomposition.P {l | m l = n}) ≤ S
  le : ∀ s, toProjectorDecomposition.E {k | s ≤ a k} ≤ (α.truncateRange ϱ).step s
  good : ∀ t ∈ Γ, toProjectorDecomposition.E {k | t ≤ a k} = (α.truncateRange ϱ).step t
  stable_of_generated_subspace : ∀ x : M.F, IsSplitAlongFiltration e.z e.z' x → IsSplitAlongFiltration α α' x → ∀ t A,
    Stab (toProjectorDecomposition.P A) (x.step t)

section
variable (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : IsOppositeFiltration α α') (ϱ : ℕ) (e : IntegralOppositePair M)
    (h₁ : IsSplitAlongFiltration e.z e.z' α) (h₂ : IsSplitAlongFiltration e.z e.z' α')
include p h h₁ h₂

/-- The zero step of a shifted unit grid supplies the projection at every interior cut. -/
private theorem exists_cut_projection (t : ℝ) :
    ∃ q : M.toSubspaceSystem.admissibleEndomorphismAlgebra, endomorphismImageTop q = (α.truncateRange ϱ).step t ∧
      q * q = q ∧
      (∀ x, IsSplitAlongFiltration α α' x → ∀ b, Stab q (x.step b)) ∧
      ∀ u, (∀ x, IsSplitAlongFiltration α α' x → IsSplitAlongFiltration e.z e.z' x →
        ∀ b, Stab u (x.step b)) → Commute u q := by
  rw [step_truncate_range]
  split_ifs
  exact ⟨1, endomorphism_image_one _, one_mul _, fun _ _ _ ↦ Stab.trivialObject _, fun _ _ ↦ Commute.one_right _⟩
  let c := primePowerGridCell p h 0 (-t) 1
  obtain ⟨P, hP⟩ := exists_opposite_step_projectors c.opposite_pairs c.int
  refine ⟨P 0, ?_, hP.idem _, fun x hx b ↦ (hP.compatible_iff_step_projector_stable _).1
    (compatible_with_prime_grid_of_pair h 0 (-t) 1 hx b) _, fun u hu ↦ ?_⟩
  rw [endomorphismImageTop, hP.integerMatrixSubspaceImage, prime_power_grid_cell_forward_eq (p := p) h 0 (-t) 1]
  norm_num [truncateToIntegralFiltration, step_truncate_range]
  have ha := prime_grid_directions_compatible (p := p) h 0 (-t) 1
  have he := prime_grid_compatible_with_common_pair (p := p) h 0 (-t) 1 e.opposite_pairs h₁ h₂
  apply commute_of_stable_image_and_ker (hP.idem 0)
  rw [endomorphismImageTop, hP.integerMatrixSubspaceImage]
  exact hu _ ha.1 he.1 _
  rw [endomorphismImageTop, hP.ker]
  exact hu _ ha.2 he.2 _
  exact ⟨0, endomorphism_image_zero _, zero_mul _, fun _ _ _ ↦ Stab.inducedConstruction _, fun _ _ ↦ Commute.zero_right _⟩
/-- Jointly splits the integer filtration pair and a truncated filtration at prescribed levels while retaining compatibility with their common invariant steps. -/
theorem exists_common_filtration_splitting {Γ : Set ℝ}
    (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (FiltrationSplitting e α α' ϱ Γ I) := by
  classical
  obtain ⟨π, hP, ortho, total, hI, -, -, st⟩ := e.exists_idempotent_of_opposite_steps
  let F : ProjectorDecomposition M (cellGradeIndices e) :=
    ⟨fun k ↦ π k, fun k ↦ hP k, fun k l h ↦ ortho k l (h ∘ Subtype.ext), (Finset.sum_coe_sort _ π).trans total⟩
  have hF k : F.E {k} = gradedSlice e k := by
    rw [ProjectorDecomposition.E, F.sum_projectors_singleton]
    aesop
  choose q image idem stab comm using exists_cut_projection p h ϱ e h₁ h₂
  have nest {s t} (hst : s ≤ t) : q s * q t = q t := (end_image_le_idem_image_iff (idem s)).1
    (by
      rw [image, image]
      exact (α.truncateRange ϱ).anti hst)
  let T := insert (-(ϱ : ℝ)) hΓ.toFinset
  let t := T.orderEmbOfFin rfl
  have mem (s : ℝ) : s ∈ T ↔ s = -ϱ ∨ s ∈ Γ ∩ Set.Icc (-ϱ : ℝ) ϱ := by simp [T]
  have bounds (i) : t i ∈ Set.Icc (-ϱ : ℝ) ϱ := by
    rcases (mem _).1 (Finset.orderEmbOfFin_mem T rfl i) with hi | hi
    rw [hi]
    exact ⟨le_rfl, by linarith⟩
    exact hi.2
  let a (i : ℕ) := if hi : i < T.card then t ⟨i, hi⟩ else (ϱ : ℝ) + 1
  have mono : Monotone a := fun i j hij ↦ by
    unfold a
    split_ifs
    exacts [t.monotone hij, (bounds _).2.trans (by linarith), by omega, le_rfl]
  have atFin (i : Fin T.card) : a i = t i := by simp [a]
  have rg := (Finset.range_orderEmbOfFin T rfl).ge
  obtain ⟨i0, hi0⟩ := rg ((mem _).2 (.inl rfl))
  let Q i := q (a i)
  have mul (i j) : Q i * Q j = Q (max i j) := by
    rcases le_total i j with hij | hij
    rw [max_eq_right hij]
    exact nest (mono hij)
    rw [max_eq_left hij]
    exact (comm _ (q _) fun x hx _ ↦ stab _ x hx).eq.trans (nest (mono hij))
  let G := ProjectorDecomposition.ofNestedProjectors Q _ (by
    have := (end_image_le_idem_image_iff (f := 1) (idem (a 0))).1 (by
      rw [image, step_truncate_range, NNReal.coe_natCast, ite_eq_left ((mono (Nat.zero_le i0.val)).trans_eq ((atFin i0).trans hi0))]
      exact le_top)
    rwa [mul_one] at this) (endomorphism_image_eq_bot_iff.1 (by
    rw [show Q T.card = q (ϱ + 1) by simp [Q, a], image, step_truncate_range, NNReal.coe_natCast,
      ite_eq_right (by linarith), ite_eq_right (by linarith)])) mul
  have upper i : G.E {j | t i ≤ t j} = (α.truncateRange ϱ).step (t i) := by
    rw [show {j | t i ≤ t j} = {j | i ≤ j} from Set.ext fun j ↦ t.le_iff_le, ProjectorDecomposition.E,
      ProjectorDecomposition.nested_projectors_sum_upper, ← image, endomorphismImageTop]
    simp [Q, atFin]
  have hc : ∀ k l, Commute (F.pr k) (G.pr l) := fun k l ↦ by
    have hu s := comm s (F.pr k) fun x _ hx b ↦ (st _).1 (hx b) k
    exact (hu _).sub_right (hu _)
  have snd s := F.prod_projector_image_snd_preimage G hc {i | s ≤ t i}
  have hle (s) : G.E {i | s ≤ t i} ≤ (α.truncateRange ϱ).step s :=
    G.projector_image_le_of_singleton_le fun i hi ↦ (G.projector_image_mono (B := {j | t i ≤ t j})
      (Set.singleton_subset_iff.2 (le_refl (t i)))).trans ((upper i).trans_le ((α.truncateRange ϱ).anti hi))
  exact ⟨_, _, ⟨{
    toProjectorDecomposition := F.finiteProduct G hc
    m := fun k ↦ k.1
    a := fun k ↦ t k.2
    abs_weight_le_radius := fun k ↦ abs_le.2 (Finset.mem_Icc.1 k.1.2)
    level_mem_truncation_interval := fun k ↦ bounds k.2
    graded_slice_eq_projector_image := fun k ↦
      (congrArg (endomorphismImage · ⊤) (F.prod_projector_sum_fst_preimage G hc {x | (x : ℤ) = k.1})).trans
        ((congrArg F.E (Set.ext fun x ↦ Subtype.ext_iff.symm)).trans (hF k.1))
    pairwise_split := fun n S hS ↦
      (congrArg (fun q ↦ Stab q S) (F.prod_projector_sum_fst_preimage G hc {x | (x : ℤ) = n})).mpr
        (F.stable_sum_projectors_of_stable ((st S).1 hS ·) _)
    le := fun s ↦ (snd s).trans_le (hle s)
    good := fun s hs ↦ (snd s).trans ((hle s).antisymm (by
      rw [step_truncate_range, NNReal.coe_natCast]
      split_ifs with hlo hhi
      exact (G.projector_image_eq_top_of_forall_mem (A := {i | s ≤ t i}) fun i ↦ hlo.trans (bounds i).1).ge
      obtain ⟨i, rfl⟩ := rg ((mem _).2 (.inr ⟨hs, (not_le.1 hlo).le, hhi⟩))
      rw [upper, step_truncate_range, NNReal.coe_natCast, ite_eq_right hlo, ite_eq_left hhi]
      simp))
    stable_of_generated_subspace := fun x hx hx' s A ↦
      (F.finiteProduct G hc).stable_sum_projectors_of_stable (S := x.step s) (fun k ↦ Stab.mul ((st _).1 (hx s) k.1) ((stab _ x hx' s).subtractProfiles (stab _ x hx' s))) A }⟩⟩
end

def clippedFloor (Q θ : ℝ) := {t | ∃ v : ℤ, Q * t + θ = v}
theorem shifted_grid_inter_Icc_finite {Q} (hQ : 0 < Q) θ a b : (clippedFloor Q θ ∩ Set.Icc a b).Finite := by
  refine ((Finset.Icc ⌊Q * a + θ⌋ ⌈Q * b + θ⌉).finite_toSet.image
    fun v : ℤ ↦ ((v : ℝ) - θ) / Q).subset
    fun t ⟨⟨v, statusFlagWeight⟩, ha, hb⟩ ↦ ⟨v, ?_, by grind⟩
  simp [Finset.coe_Icc, Int.floor_le_iff, Int.le_ceil_iff]
  constructor <;> nlinarith

/-- Chooses a small positive shift for which the total rank change at finitely many steps is at most the given tolerance. -/
theorem exists_step_rank_drop_sum_le (y : M.F) G {η} (he : 0 < η) :
    ∃ δ, (0 < δ ∧ δ ≤ 1) ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have lim := tendsto_finsetSum G fun t _ ↦ ((tendsto_val_step_nhdsWithin_left y t).comp
    (tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_sub_left t).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun δ hd ↦
        show t - δ < t by simp_all⟩)).sub_const (val (y.step t))
  simp only [sub_self, Finset.sum_const_zero] at lim
  exact ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))).and
    (lim.eventually (ge_mem_nhds he))).exists

theorem ProjectorDecomposition.val_projector_image_biUnion_le (F : ProjectorDecomposition M I) {J : Type} G (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [F.projector_image_empty, val_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, show {k | ∃ t ∈ insert a s, k ∈ A t} = A a ∪ {k | ∃ t ∈ s, k ∈ A t} by
      aesop]
    exact (F.val_projector_image_union_le _ _).trans (add_le_add le_rfl ih)

def FiltrationSplitting.filteredCoefficientSubmodule {e : IntegralOppositePair M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : FiltrationSplitting e α α' ϱ Γ I)
    (Γ₀ : Set ℝ) δ := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
/-- Chooses one neighborhood width giving a uniform rank bound for the projector components just below the specified thresholds. -/
theorem exists_neighborhood_rank_le (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ}
    (h0 : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (e : IntegralOppositePair M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : FiltrationSplitting e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.filteredCoefficientSubmodule Γ₀ δ)) ≤ η := by
  obtain ⟨δ, ⟨hd, hd1⟩, hsum⟩ := exists_step_rank_drop_sum_le (α.truncateRange ϱ) h0.toFinset hη
  refine ⟨δ, hd, fun e Γ I _ C hG ↦ ?_⟩
  refine le_trans (val_le_val_of_le (ProjectorDecomposition.projector_image_mono ?_)) ((C.val_projector_image_biUnion_le h0.toFinset
    fun t ↦ {l | t - δ ≤ C.a l} ∩ {l | t ≤ C.a l}ᶜ).trans
      (le_trans (Finset.sum_le_sum fun t ht ↦ ?_) hsum))
  rintro k ⟨t, ht, h1, h2⟩
  have := C.level_mem_truncation_interval k
  exact ⟨t, h0.mem_toFinset.2 ⟨ht, by grind, by grind⟩, h1, not_le.2 h2⟩
  rw [C.val_projector_image_sdiff (A := {l | t - δ ≤ C.a l}) (B := {l | t ≤ C.a l}) fun l (hl : t ≤ C.a l) ↦
    show t - δ ≤ C.a l by linarith, C.good t (hG (h0.mem_toFinset.1 ht).1)]
  linarith [val_le_val_of_le (C.le (t - δ))]

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : IsOppositeFiltration α α')
theorem prime_pow_real_pos (p : ℕ) [Fact p.Prime] j : (0 : ℝ) < p ^ j :=
  pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j

namespace FiltrationSplitting
variable {e : IntegralOppositePair M} {ϱ : ℕ} {Γ : Set ℝ} (C : FiltrationSplitting e α α' ϱ Γ I)
theorem is_split_rounded_pair_of_grid_subset (h1 : IsSplitAlongFiltration e.z e.z' α) (h2 : IsSplitAlongFiltration e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : clippedFloor (p ^ j) θ ⊆ Γ) :
    C.IsDegreeRealization (primePowerGridCell p h j θ ϱ) fun k ↦ ⌊p ^ j * C.a k + θ⌋ := by
  have hp := prime_pow_real_pos p j
  refine C.is_split_of_step_eq_of_stable (fun n ↦ ?_) <|
    C.stable_of_generated_subspace _ (prime_grid_compatible_with_common_pair h j θ ϱ e.opposite_pairs h1 h2).2 (prime_grid_directions_compatible h j θ ϱ).2
  rw [show (primePowerGridCell p h j θ ϱ).z.step n = (α.truncateRange ϱ).step ((n - θ) / p ^ j) by
    have key (m : ℤ) : (n : ℝ) - θ ≤ m ↔ (n : ℝ) ≤ m := by rw [← Int.ceil_le, (Int.ceil_eq_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩), Int.cast_le]
    have c1 := key (-(ϱ * p ^ j : ℕ))
    have c2 := key (ϱ * p ^ j : ℕ)
    push_cast at c1 c2
    rw [prime_power_grid_cell_forward_eq, truncateToIntegralFiltration, step_discretize_levels, step_truncate_range, step_truncate_range, step_translate_levels,
      smul_filtration_step (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
    simp [zero_add, one_mul, sub_zero, div_one, Int.ceil_intCast, NNReal.coe_pow,
   NNReal.coe_natCast, NNReal.coe_mul, Nat.cast_mul, Nat.cast_pow, div_le_iff₀ hp, neg_mul, c1, c2], ← C.good _ (hΓ ⟨n, by grind⟩)]
  simp [Int.le_floor, div_le_iff₀ hp]
  grind

theorem pairCompatibility {S : M.Sub Unit} (hS : IsSplitElement e.z e.z' S) : C.IsWeightStable C.m S :=
  fun n _ hw ↦ endomorphism_image_le_iff.1 (C.pairwise_split n S hS) _ hw

theorem is_split_of_fiberwise_pair_gluing {c : IntegralOppositePair M} {cs : ℤ → IntegralOppositePair M} (hc : IsCellwiseAssembly e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.IsDegreeRealization (cs (C.m k)) (f (C.m k))) : C.IsDegreeRealization c fun k ↦ f (C.m k) k := fun a ↦ by
  constructor
  refine C.eq_projector_image_of_fiber_eq (C.pairCompatibility (hc.pairwise_split.1 a)) (A := fun n ↦ {k | a ≤ f n k}) fun k ↦ ?_
  rw [C.graded_slice_eq_projector_image k, (hc.eq (C.m k) a).1, ((hf k) a).1]
  refine C.eq_projector_image_of_fiber_eq (C.pairCompatibility (hc.pairwise_split.2 a)) (A := fun n ↦ {k | a ≤ -f n k}) fun k ↦ ?_
  rw [C.graded_slice_eq_projector_image k, (hc.eq (C.m k) a).2, ((hf k) a).2]

end FiltrationSplitting

/-- Takes the floor of the scaled fractional part with an offset and clips it at the largest digit. -/
def clippedFractionalDigit (r : ℕ) (θ b : ℝ) := min ⌊r * Int.fract b + θ⌋ (r - 1)

theorem clipped_fractional_digit_bounds {r : ℕ} (hr : 0 < r) {θ} (hθ : 0 ≤ θ) b :
    0 ≤ clippedFractionalDigit r θ b ∧ clippedFractionalDigit r θ b < r := by
  have := Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)
  unfold clippedFractionalDigit
  omega

theorem floor_eq_coarse_add_digit_of_lt {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) :
    ⌊r * b + θ⌋ = r * ⌊b⌋ + clippedFractionalDigit r θ b := by
  rw [show (r : ℝ) * b + θ = ((r * ⌊b⌋ : ℤ) : ℝ) + (r * Int.fract b + θ) by
      rw [← Int.self_sub_floor]
      push_cast
      ring,
    Int.floor_intCast_add, clippedFractionalDigit,
    min_eq_left (Int.le_sub_one_of_lt (Int.floor_lt.2 (by simp_all)))]

theorem floor_mul_eq_coarse_add_digit_zero {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + clippedFractionalDigit r 0 b :=
  floor_eq_coarse_add_digit_of_lt (by simpa using mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))

theorem exists_grid_between_of_digit_lt {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : clippedFractionalDigit r θ b < clippedFractionalDigit r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := by simp_all
  have h1 : clippedFractionalDigit r θ b = ⌊(r : ℝ) * Int.fract b + θ⌋ := by
    grind [clippedFractionalDigit]
  have h2 :=
    (Int.cast_le.2 (h.trans_le (min_le_left _ _))).trans (Int.floor_le _)
  refine ⟨(clippedFractionalDigit r θ b + 1 - θ) / r, ?_, ?_, clippedFractionalDigit r θ b + 1, ?_⟩
  rw [lt_div_iff₀ hr', h1]
  linarith [Int.lt_floor_add_one ((r : ℝ) * Int.fract b + θ)]
  rw [div_le_iff₀ hr']
  push_cast at h2
  linarith
  grind

/-- An ordering of clipped digits bounds how far their fractional parts can be ordered in the opposite direction. -/
theorem fract_sub_two_div_le_of_digit_le {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : clippedFractionalDigit r θ b' ≤ clippedFractionalDigit r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := by simp_all
  have h1 : (clippedFractionalDigit r θ b : ℝ) ≤ r * Int.fract b + θ :=
    (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
  have h2 : (r : ℝ) * Int.fract b' + θ - 2 < clippedFractionalDigit r θ b' := by
    rcases min_cases ⌊(r : ℝ) * Int.fract b' + θ⌋ ((r : ℤ) - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [clippedFractionalDigit, e]
    linarith [Int.sub_one_lt_floor ((r : ℝ) * Int.fract b' + θ)]
    push_cast
    linarith [mul_lt_mul_of_pos_left (Int.fract_lt_one b') hr', hθ.2]
  refine le_of_mul_le_mul_left ?_ hr'
  rw [mul_sub, mul_div_cancel₀ _ hr'.ne']
  linarith [(Int.cast_le (R := ℝ)).2 h]

namespace FiltrationSplitting
variable {e : IntegralOppositePair M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : FiltrationSplitting e α α' ϱ Γ I) {N δ : ℝ}
theorem mem_near_grid_of_fract_near (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k} {s : ℝ} (h1 : Int.fract (N * C.a k) < s)
    (h2 : s - δ ≤ Int.fract (N * C.a k)) (h3 : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.filteredCoefficientSubmodule Γ₀ δ := by
  have hN0 : (0 : ℝ) < N := by linarith
  have e := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h3, ?_, ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ hN0]
  nlinarith
  rw [lt_div_iff₀ hN0]
  linarith

/-- A sufficiently fine digit ordering refines the target digit ordering on each weight fiber outside the grid neighborhoods. -/
theorem digit_order_refines_off_grid (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (hShiftUpper : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, clippedFloor (N * r) (θ (C.m k)) ⊆ Γ₀)
    (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.filteredCoefficientSubmodule Γ₀ δ, ∀ l, C.m l = C.m k →
      clippedFractionalDigit r' (θ' (C.m l)) (N * C.a l) ≤ clippedFractionalDigit r' (θ' (C.m k)) (N * C.a k) →
      clippedFractionalDigit r (θ (C.m l)) (N * C.a l) ≤ clippedFractionalDigit r (θ (C.m k)) (N * C.a k) := by
  intro k hk l hl h'
  rw [hl] at h' ⊢
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hs1, hs2, v, statusFlagWeight⟩ := exists_grid_between_of_digit_lt hr hlt
  refine hk (C.mem_near_grid_of_fract_near hN (le_trans (by positivity) hδ) hs1
    (by linarith [fract_sub_two_div_le_of_digit_le hr' (hShiftUpper (C.m k)) h']) (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩))
  push_cast
  grind

theorem floor_eq_coarse_add_digit_off_grid (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hΓ : clippedFloor N 0 ⊆ Γ₀) (hδ : 2 / (r : ℝ) ≤ δ) {k} (hk : k ∉ C.filteredCoefficientSubmodule Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + clippedFractionalDigit r θ (N * C.a k) := by
  have hr0 : (0 : ℝ) < r := by simp_all
  refine floor_eq_coarse_add_digit_of_lt (not_le.1 fun h' ↦ hk (C.mem_near_grid_of_fract_near hN (le_trans (by positivity) hδ)
    (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)))
  nlinarith [hθ.2, mul_div_cancel₀ (2 : ℝ) hr0.ne']
  grind

theorem frobenius_split_weights_eq_digits (h1 : IsSplitAlongFiltration e.z e.z' α) (h2 : IsSplitAlongFiltration e.z e.z' α') (f i : ℕ)
    (hΓ : clippedFloor (p ^ (f + i)) 0 ⊆ Γ) : C.IsDegreeRealization (primePowerGridCell p h (f + i) 0 ϱ) fun k ↦
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + clippedFractionalDigit (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.is_split_rounded_pair_of_grid_subset h h1 h2 (f + i) (Set.left_mem_Ico.2 (one_pos (α := ℝ))) hΓ using 2 with k
  rw [← floor_mul_eq_coarse_add_digit_zero (pow_pos (Fact.out : p.Prime).pos i)]
  grind

end FiltrationSplitting
theorem exists_two_div_pow_le_eventually (p : ℕ) [Fact p.Prime] {δ} (hδ : 0 < δ) :
    ∃ i0, ∀ i ≥ i0, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  obtain ⟨i0, hi0⟩ := exists_nat_ge (2 / δ)
  refine ⟨i0, fun i hi ↦ ?_⟩
  have : (i0 : ℝ) < (p ^ i : ℕ) := by
    exact_mod_cast hi.trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [div_le_iff₀ hδ] at hi0
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem frobenius_grid_subset_add_index (p f i : ℕ) : clippedFloor (p ^ f) 0 ⊆ clippedFloor (p ^ (f + i)) 0 := by
  rintro t ⟨v, statusFlagWeight⟩
  exact ⟨p ^ i * v, by push_cast
                       grind⟩

section
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : IsOppositeFiltration α α') {ϱ : ℕ}

/-- Eventually, evaluating at any admissible fiberwise rounding and projecting to a sufficiently fine unshifted pair approximates the fine generator evaluation. -/
theorem eventually_dist_gen_eval_project_le (ϱ f : ℕ) {X : SaturatedGradedFamily M} (hX : X.HasBoundedDegreeDefect) {η} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : IntegralOppositePair M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubspaceSystem.admissibleEndomorphismAlgebra, (∀ S, IsSplitElement e.z e.z' S → S.endomorphismImage u ≤ S) →
        ∀ q, (X.b q).endomorphismImage u ≤ X.b q) →
      IsSplitAlongFiltration e.z e.z' α → IsSplitAlongFiltration e.z e.z' α' → IsCellwiseAssembly e c (fun m ↦ primePowerGridCell p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        valuationDistance (CompletedSubspaceFamily.cellSpecializationOrderMap j' (0 : K) (primePowerGridCell p h j' 0 ϱ) (CompletedSubspaceFamily.gen (IsAdmissibleReindexing.frobeniusAction K p) f X hX))
          ((primePowerGridCell p h j' 0 ϱ).localAssociatedGradedSubspace Unit (CompletedSubspaceFamily.cellSpecializationOrderMap j (0 : K) c (CompletedSubspaceFamily.gen (IsAdmissibleReindexing.frobeniusAction K p) f X hX))) ≤
            η := by
  have hPositiveMargin : 0 < η / 8 := by positivity
  set S := fun i ↦ sumIntersectionRanks (fun n ↦ (primePowerGridCell p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (CompletedSubspaceFamily.cellSpecializationOrderMap (f + i) (0 : K) (primePowerGridCell p h (f + i) 0 ϱ)
      (CompletedSubspaceFamily.gen (IsAdmissibleReindexing.frobeniusAction K p) f X hX)) with hS
  obtain ⟨i0, hi0⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (f := S) fun i ↦
    Finset.sum_nonneg fun n _ ↦ val_nonneg_of_normalized _) (sub_lt_self _ hPositiveMargin)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ hPositiveMargin)
    (isBoundedUnder_of (u := S) ⟨_, fun i ↦ sum_inf_val_le_card_mul_total_rank _ _ _⟩)
  obtain ⟨β, hβ, hDualPairingFormula⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have hCoarseGridFinite := shifted_grid_inter_Icc_finite (prime_pow_real_pos p (f + i0)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb0⟩ := exists_neighborhood_rank_le α α' ϱ hCoarseGridFinite hβ
  obtain ⟨i1, hi1⟩ := exists_two_div_pow_le_eventually p hδ₀
  filter_upwards [eventually_ge_atTop (f + i1)] with j hj e c τ hτ hXe h1 h2 hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, integrable_point_from_shifted_base, g1⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → clippedFloor ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, clippedFloor ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ ↦ shifted_grid_inter_Icc_finite (prime_pow_real_pos p _) _ _ _,
      fun m hm ↦ Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb1⟩ := exists_neighborhood_rank_le α α' ϱ integrable_point_from_shifted_base hβ
  obtain ⟨i2, hi2⟩ := exists_two_div_pow_le_eventually p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i2 i0), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := by grind
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := exists_common_filtration_splitting p h ϱ e h1 h2 (Γ := clippedFloor ((p : ℝ) ^ (f + i')) 0 ∪
    clippedFloor ((p : ℝ) ^ (f + i0)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((shifted_grid_inter_Icc_finite (prime_pow_real_pos p _) 0 _ _).union hCoarseGridFinite).union integrable_point_from_shifted_base)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp := fun n ↦ pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := by grind
  let x : I → ℤ := fun k ↦ ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k ↦ clippedFractionalDigit (p ^ i0) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k ↦ clippedFractionalDigit (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k ↦ clippedFractionalDigit (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := fun k ↦ by
    obtain ⟨m1, m2⟩ := C.level_mem_truncation_interval k
    refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast <;> nlinarith
  obtain ⟨b, hR, hb⟩ := C.scalar_extension_comparison hx
  have hxb : ∀ k, |x k| ≤ b.R := hR.symm ▸ hx
  have hY : C.IsWeightStable C.m (GradedLeadingTerms.leadingFiber X (projectiveChartMatrix (0 : K)) b) :=
    ProjectorDecomposition.is_weight_stable_leading hb fun n ↦ stable_transformed_bundle_of_stable X
      (fun q ↦ endomorphism_image_le_iff.1 (hXe _ (C.pairwise_split n) q)) _ _
  have r' := C.frobenius_split_weights_eq_digits h h1 h2 f i' fun _ ht ↦ .inl (.inl ht)
  obtain ⟨c2, hc2⟩ := C.exists_pair_of_projector_weights fun k ↦ (p ^ i : ℕ) * x k + w k
  have e0 := ProjectorDecomposition.gen_eval_eq_iterated_digit_grading p (w := w₀) hb hxb f i0 hX (fun k ↦ clipped_fractional_digit_bounds (hp i0) le_rfl _)
    (C.frobenius_split_weights_eq_digits h h1 h2 f i0 fun _ ht ↦ .inl (.inr ht))
  have e' := ProjectorDecomposition.gen_eval_eq_iterated_digit_grading p (w := w') hb hxb f i' hX (fun k ↦ clipped_fractional_digit_bounds (hp i') le_rfl _) r'
  have e2 := ProjectorDecomposition.gen_eval_eq_iterated_digit_grading p (w := w) hb hxb f i hX (fun k ↦ clipped_fractional_digit_bounds (hp i) (hτ _).1 _) hc2
  have hCardMulLoEq := C.is_split_of_fiberwise_pair_gluing (f := fun m k ↦ ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k ↦
      C.is_split_rounded_pair_of_grid_subset h h1 h2 (f + i) (hτ _) fun _ ht ↦ .inr (g1 _ (C.abs_weight_le_radius k) ht)
  have tendsto_of_approximation := C.specialization_dist_le_four_mul_rank hc2 hCardMulLoEq (fun k hk ↦
      (C.floor_eq_coarse_add_digit_off_grid hN (hp i) (hτ _) (frobenius_grid_subset_add_index p f i0) (hi1 i (by omega)) hk).symm.trans
        (by grind)) (X.pull (iteratedFrobeniusDigitMap K p i)) (γ := projectiveChartMatrix (0 : K))
    (by simp [projective_chart_det_eq_one])
  simp only [← gen_eval_add_eq_pull_iterate p f i hX, e2] at tendsto_of_approximation
  have hCoarseDualStep : ∀ n : ℤ, (primePowerGridCell p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n ↦ by
    simpa [le_neg (a := n)] using (C.is_split_rounded_pair_of_grid_subset h h1 h2 f (θ := 0) ⟨le_rfl, one_pos⟩
      fun _ ht ↦ .inl (.inl (frobenius_grid_subset_add_index p f i' ht))).opposite_step_eq_lower_weight_image (-n)
  have core := C.dist_iterated_grade_le_rank_losses (w₀ := w₀) (w := w) (w' := w') hY
    (fun k ↦ Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k ↦ (p ^ i' : ℕ) * x k + w' k)
    (fun k l e ↦ by simp_all)
    (C.digit_order_refines_off_grid hN (hp i) (hp i') (θ := τ) (θ' := fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, one_pos⟩)
      (fun k ↦ by rw [← cast i]
                  exact g1 _ (C.abs_weight_le_radius k)) (hi2 i' (by omega)))
    (C.digit_order_refines_off_grid hN (hp i0) (hp i) (Γ₀ := clippedFloor ((p : ℝ) ^ (f + i0)) 0) (θ := fun _ ↦ 0) (θ' := τ) hτ
      (fun _ ↦ Eq.subset (by simp_all)) (hi1 i (by omega)))
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]
    norm_cast
    omega
  simp only [hS, hCoarseDualStep, e', e0] at hu' hi0
  rw [r'.localAssociatedGradedSubspace, e']
  refine (valuation_distance_triangle _ _ _).trans
    ((add_le_add core ((C.reduction_rank_dist_le _ _ _).trans tendsto_of_approximation)).trans ?_)
  have b0 := hb0 e _ I C fun _ ht ↦ .inl (.inr ht)
  have b1 := hb1 e _ I C fun _ ht ↦ .inr ht
  nlinarith

theorem dist_truncate_eq_of_same_rank_profile {L L'} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] {x : ValuedFiltration L} {y : ValuedFiltration L'}
    (h : x.slopeMeasure = y.slopeMeasure) A :
    dist x (x.truncateRange A) = dist y (y.truncateRange A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_truncate_sq_eq_tail_integral, dist_truncate_sq_eq_tail_integral, h]

theorem stable_grid_bundle_of_inputs_stable T (z : OnePoint K → M.F) R
    u (hu : ∀ v ∈ T, ∀ a, ((z v).step a).endomorphismImage u ≤ (z v).step a) a
    q : (((nodeDivisorData T z R).divisorFiltration.step a).b q).endomorphismImage u ≤ ((nodeDivisorData T z R).divisorFiltration.step a).b q := by
  refine (stabilizes_generated_spaces_and_fibers _ u fun v b ↦ ?_).2.1 _ q
  simp [nodeDivisorData, truncateToIntegralFiltration, step_truncate_range]
  split_ifs
  exacts [le_top, hu _ (T.equivFin.symm v).2 _, (endomorphism_image_preimage_gc u).l_bot.le]

end
end SplitFiltrationApproximation

section
variable [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- Chooses arbitrarily large parameters and a shift so that the digit evaluation for one pair approximates a projected evaluation from the other pair. -/
theorem exists_shifted_digit_eval_dist_le (hM : M.totalValuation = 1) T (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : AreCompatibleOppositePairs α α' β β') (hβ : IsOppositeFiltration β' β)
    (hz : ∀ v ∈ T, IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε}
    (hε : 0 < ε) j₀ cutoffThreshold : ∃ ϱ ≥ cutoffThreshold, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((complexPlaceFourierKernel p T z).gradedJetEvaluation j' (0 : K) (primePowerGridCell p H.first_pair_opposite j' 0 ϱ))
        ((primePowerGridCell p H.first_pair_opposite j' 0 ϱ).inducedRankedMorphism.actOnFiltration2 ((complexPlaceFourierKernel p T z).gradedJetEvaluation j (0 : K) (primePowerGridCell p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨hV, hα, hα'⟩ := H.box_opposite_pairs_in_common_flat
  obtain ⟨truncationThreshold, J, shift_scale_tendsto_atTop, tendsto_of_approximation⟩ := exists_prime_grid_assembly_approx (p := p) hM H hβ (complexPlaceFourierKernel p T z)
    (fun t ↦ eval_projective_support_eq_section p T z t ▸ compatible_projective_conv p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨f, hf⟩ := ((tendsto_normalized_projective_support p T z).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 6))).exists
  set b := (scaledDivisorData (IsAdmissibleReindexing.frobeniusAction K p) T z f).divisorFiltration
  have ht := inv_ne_zero ((IsAdmissibleReindexing.frobeniusAction K p).frobenius_Q_pos f).ne'
  set ξ := ((IsAdmissibleReindexing.frobeniusAction K p).Q f)⁻¹ • b.toCompletedFiltration (IsAdmissibleReindexing.frobeniusAction K p) f
  obtain ⟨A, hA⟩ := ((tendsto_truncate_range_atTop ξ).eventually
    (Metric.closedBall_mem_nhds ξ (show 0 < ε / 6 / 4 by positivity))).exists
  have := b.fin.to_subtype
  obtain ⟨j2, hj0⟩ := eventually_atTop.1 (eventually_all.2 fun B : Set.range b.step ↦
    SplitFiltrationApproximation.eventually_dist_gen_eval_project_le H.first_pair_opposite (max cutoffThreshold truncationThreshold) f (X := B)
      (by obtain ⟨_, a, rfl⟩ := B
          exact b.deg a) (by positivity : 0 < (ε / 6 / (4 * (A + 1))) ^ 2))
  obtain ⟨e, c, he, -, hc, hsum⟩ := tendsto_of_approximation _ (le_max_right cutoffThreshold truncationThreshold) (max j₀ j2)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, shift_scale_tendsto_atTop⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j1, hj1⟩ := eventually_atTop.1 (eventually_all.2 fun B ↦ hj0 _ (le_max_right j₀ j2) B e (c i) _
    (fun m ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun u hu q ↦ by
      obtain ⟨_, a, rfl⟩ := B
      classical
      refine SplitFiltrationApproximation.stable_grid_bundle_of_inputs_stable _ _ _ u (fun v hv b ↦ ?_) a q
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      rw [smul_filtration_step (IsAdmissibleReindexing.frobenius_Q_pos _ f).ne', IsAdmissibleReindexing.up_apply_inverse_iterate]
      exact hu _ (he _ (hz s hs _)))
    (fun a ↦ he _ (hα a)) (fun a ↦ he _ (hα' a)) (hc i))
  refine ⟨_, le_max_left _ truncationThreshold, _, le_max_left _ j2, max j₀ j1, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by simpa)).2 (by simp)⟩, ?_⟩
  set P := primePowerGridCell p H.first_pair_opposite (max j₀ j1) 0 (max cutoffThreshold truncationThreshold)
  set Z := complexPlaceFourierKernel p T z
  have key : dist (ξ.gradedJetEvaluation (max j₀ j1) (0 : K) P) (P.inducedRankedMorphism.actOnFiltration2 (ξ.gradedJetEvaluation (max j₀ j2) (0 : K) (c i))) ≤ ε / 6 := by
    refine (dist_le_truncation_add_sqrt_step_dist hM (η := (ε / 6 / (4 * (A + 1))) ^ 2) (fun s ↦ ?_) A).trans ?_
    rw [CompletedFamilyFiltration.cell_specialization_smul_input, CompletedFamilyFiltration.cell_specialization_smul_input, RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_morphism_smul, smul_filtration_step ht, smul_filtration_step ht]
    exact hj1 _ (le_max_right _ _) ⟨_, _, rfl⟩
    rw [SplitFiltrationApproximation.dist_truncate_eq_of_same_rank_profile (CompletedFamilyFiltration.law_cell_specialization_eq _ _ _ _) A,
      SplitFiltrationApproximation.dist_truncate_eq_of_same_rank_profile ((RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_slope_measure _ _).trans
      (CompletedFamilyFiltration.law_cell_specialization_eq _ _ _ _)) A, Real.sqrt_sq (by positivity), dist_comm]
    have : 2 * (A : ℝ) * (ε / 6 / (4 * (A + 1))) ≤ ε / 6 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  have hl := (lipschitz_rank_morphism_filtration_map P.inducedRankedMorphism).dist_le_mul (ξ.gradedJetEvaluation (max j₀ j2) (0 : K) (c i))
    (Z.gradedJetEvaluation (max j₀ j2) (0 : K) (c i))
  simp at hl
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ (ξ.gradedJetEvaluation (max j₀ j1) (0 : K) P)
    (P.inducedRankedMorphism.actOnFiltration2 (ξ.gradedJetEvaluation (max j₀ j2) (0 : K) (c i))) _).trans ?_)
      (((lipschitz_rank_morphism_filtration_map _).dist_le_mul _ _).trans (by simpa)))).trans_eq (add_halves ε)
  linarith [CompletedFamilyFiltration.dist_cell_specialization_le Z ξ (max j₀ j1) (0 : K) P, CompletedFamilyFiltration.dist_cell_specialization_le ξ Z (max j₀ j2) (0 : K) (c i), dist_comm ξ Z]
end

section
open ProjectiveDigitRealization
variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
namespace EquivariantFiltrationGeometry
variable {X G : ProjectiveDigitRealization a} {ε : ℝ} (Φ : ApproximateProjectiveFiltration X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem compatible_of_pair_defect_nonpos {i} {z} (h : integratedDegreeDefect (G.f i) (G.h i) z ≤ 0) :
    G.IsParallelToDigitBasis i z := (is_opposite_basis_filtrations G i).mem_parallel_set_of_pairing_add_nonneg (by unfold integratedDegreeDefect at h
                                                                                                                   linarith)

theorem act_reference_line_eq_image_line {g} {j} (hg : g.1 (e p 0) = j) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.H₀ = Φ.H j := hg ▸ Φ.covector_equivariant g _ (digit_basis_vector_ne_zero 0)

theorem inner_prod_line_eq_of_fixed {z} (hz : ∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) z = z) {j} (hj : j ≠ 0) :
    conePairing (Φ.H j) z = conePairing Φ.H₀ z := by
  obtain ⟨g, hg⟩ := exists_renaming_weightedCopies_move hj
  simpa only [hz, act_reference_line_eq_image_line Φ hg] using inner_group_act_eq a (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.H₀ z

theorem covector_realization_norm_eq {j} (hj : j ≠ 0) : radialNorm (Φ.H j) = radialNorm Φ.H₀ := by
  obtain ⟨g, hg⟩ := exists_renaming_weightedCopies_move hj
  simpa only [act_reference_line_eq_image_line Φ hg] using norm_group_act_eq a (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.H₀

theorem inner_prod_line_base_eq_norm_sq {j} (hj : j ≠ 0) : conePairing (Φ.H j) Φ.b = radialNorm Φ.b ^ 2 :=
  (inner_prod_line_eq_of_fixed Φ Φ.shifted_action_fixes_basis_average hj).trans (Φ.is_convergent_basis_average.pairing_sequence_center_eq_norm_sq 0)

private theorem inner_prod_line_le_base_of_fixed {z} (hz : ∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) z = z) :
    conePairing Φ.H₀ z ≤ conePairing Φ.b z :=
  Φ.is_convergent_basis_average.le_pairing_sequence_center (.of_forall fun n ↦ (inner_prod_line_eq_of_fixed Φ hz (digit_basis_vector_ne_zero n)).ge)

theorem base_mean_eq_reference_line_mean : Φ.b.slopeMoment = Φ.H₀.slopeMoment := by
  have key (c : ℝ) : c * Φ.H₀.slopeMoment ≤ c * Φ.b.slopeMoment := by
    rw [← pairing_const_eq_mul_moment c Φ.b, cone_pairing_comm]
    refine Φ.is_convergent_basis_average.le_pairing_sequence_center (.of_forall fun n ↦ ?_)
    obtain ⟨g, hg⟩ := exists_renaming_weightedCopies_move (digit_basis_vector_ne_zero (p := p) n)
    rw [cone_pairing_comm, pairing_const_eq_mul_moment, ← act_reference_line_eq_image_line Φ hg, mean_group_act_eq]
  linarith [key 1, key (-1)]

theorem line_compatible_of_base_compatible (h : G.IsParallelToDigitBasis 0 Φ.H₀) {j} (hj : j ≠ 0) : G.IsParallelToDigitBasis 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := exists_renaming_weightedCopies_move hj
  simpa only [shifted_action_fixes_first_vector_step, shifted_action_fixes_first_dual_step, act_reference_line_eq_image_line Φ hg] using group_act_preserves_compatibility a (reindexFinitaryAutomorphism p succIndexEmbedding g) h

theorem base_compatible_of_line_compatible (h : G.IsParallelToDigitBasis 0 Φ.H₀) : G.IsParallelToDigitBasis 0 Φ.b :=
  Φ.is_convergent_basis_average.sequence_center_mem_of_eventually_mem (isNonemptyClosedGeodesicConvex_split (is_opposite_basis_filtrations G 0)) (.of_forall fun n ↦ line_compatible_of_base_compatible Φ h (digit_basis_vector_ne_zero n))

theorem base_inner_prod_first_coord_eq (h : G.IsParallelToDigitBasis 0 Φ.H₀) : conePairing Φ.b (G.f 0) = conePairing Φ.H₀ (G.f 0) :=
  by
    have o := is_opposite_basis_filtrations G 0
    linarith [inner_prod_line_le_base_of_fixed Φ (shifted_action_fixes_first_vector_step G),
      inner_prod_line_le_base_of_fixed Φ (shifted_action_fixes_first_dual_step G),
      o.pairing_opposite_add_nonpos Φ.b, (o.is_split_along_iff_pairing_sum_zero _).1 h]

section HasNonpositivePairingOnFixedTail
variable (h : G.IsParallelToDigitBasis 2 Φ.H₀)
include h

/-- Under the coordinate compatibility condition, a line evaluation is compatible with the incidence pair and has the specified dual pairing. -/
theorem line_compatible_and_pairing_eq {j v} {ψ : DigitCovector p} (hj : j ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ) (h0 : ψ j = 0)
    (statusFlagWeight : ψ v ≠ 0) :
    IsSplitAlongFiltration (G.F (embedDigitVector succIndexEmbedding v)) (G.H (embedDigitCovector succIndexEmbedding ψ)) (Φ.H j) ∧
      conePairing (Φ.H j) (G.H (embedDigitCovector succIndexEmbedding ψ)) = conePairing Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_act_basis_pair_and_dual (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp_all)
  have hk := group_act_preserves_compatibility a (reindexFinitaryAutomorphism p succIndexEmbedding g) h
  rw [act_shifted_basis_filtration G g 1, act_shifted_basis_dual_filtration G g 1, hg1, hg2, shifted_vector_filtration_normalize G statusFlagWeight, act_reference_line_eq_image_line Φ hg0] at hk
  exact ⟨hk, by rw [← inner_group_act_eq a (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.H₀ (G.h 2), act_shifted_basis_dual_filtration G g 1, hg2, act_reference_line_eq_image_line Φ hg0]⟩

theorem reference_line_inner_prod_third_zero : conePairing Φ.H₀ (G.h 2) = 0 := by
  have k (i : ℕ) := line_compatible_and_pairing_eq Φ h (v := e p (i + 1)) (digit_basis_vector_ne_zero 0) (coordinate_covector_is_finite (i + 1))
    (by simp) (by simp)
  simp at k
  exact pairing_eq_zero_of_const_on_subsequence G (succIndexEmbedding.trans succIndexEmbedding) (fun i ↦ (k i).1) fun i ↦ (k i).2

/-- Incidence gives compatibility of the line evaluation with the primal and dual filtrations and vanishing pairing with the dual filtration. -/
theorem line_compatible_and_pairing_zero {j v} {ψ : DigitCovector p} (hj : j ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ) (h0 : ψ j = 0)
    (statusFlagWeight : ψ v ≠ 0) :
    IsSplitAlongFiltration (G.F (embedDigitVector succIndexEmbedding v)) (G.H (embedDigitCovector succIndexEmbedding ψ)) (Φ.H j) ∧ conePairing (Φ.H j) (G.H (embedDigitCovector succIndexEmbedding ψ)) = 0 :=
  (line_compatible_and_pairing_eq Φ h hj hψ h0 statusFlagWeight).imp_right (·.trans (reference_line_inner_prod_third_zero Φ h))

/-- Eventual incidence bounds both center pairings from below. Oppositeness forces equality. -/
theorem base_incidence {v} {ψ : DigitCovector p} (hψ : IsFiniteNonzeroCovector p ψ) (hv : ψ v ≠ 0) :
    IsSplitAlongFiltration (G.F (embedDigitVector succIndexEmbedding v)) (G.H (embedDigitCovector succIndexEmbedding ψ)) Φ.b ∧
    conePairing Φ.b (G.F (embedDigitVector succIndexEmbedding v)) = 0 ∧ conePairing Φ.b (G.H (embedDigitCovector succIndexEmbedding ψ)) = 0 := by
  have o := shifted_filtrations_opposite_of_eval_ne G hψ hv
  have ev := hψ.2.mono fun n hn ↦ line_compatible_and_pairing_zero Φ h (digit_basis_vector_ne_zero n) hψ hn hv
  have center := Φ.is_convergent_basis_average
  have left := center.le_pairing_sequence_center (ev.mono fun _ k ↦ (show 0 ≤ _ by
    linarith [(o.is_split_along_iff_pairing_sum_zero _).1 k.1]) : ∀ᶠ n in atTop, 0 ≤ conePairing (Φ.H (e p n)) (G.F (embedDigitVector succIndexEmbedding v)))
  have right := center.le_pairing_sequence_center (ev.mono fun _ k ↦ k.2.ge)
  refine ⟨center.sequence_center_mem_of_eventually_mem (isNonemptyClosedGeodesicConvex_split o) (ev.mono fun _ k ↦ k.1), ?_⟩
  unfold ApproximateProjectiveFiltration.b
  constructor <;> linarith [o.pairing_opposite_add_nonpos (sequenceCenter fun n ↦ Φ.H (e p n))]

theorem base_succ (i : ℕ) : G.IsParallelToDigitBasis (i + 1) Φ.b ∧ conePairing Φ.b (G.f (i + 1)) = 0 := by
  simpa using (base_incidence Φ h (v := e p i) (coordinate_covector_is_finite i) (by simp)).imp_right And.left

end HasNonpositivePairingOnFixedTail

section
variable {a' : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (c : EquivariantRankMorphism (a.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) a') (b' : N.F)
local notation "cA" => c.toRankPreservingSubspaceMorphism.actOnFiltration2

/-- Forms a lifted line filtration by convolving its image with the chosen opposite filtration. -/
def LiftedFiltration v := cA (Φ.H v) ⊞₂ b'
variable {c b'}
theorem act_lifted_line (hb' : ∀ g, a'.actOnFiltration2 g b' = b') g {v} (statusFlagWeight : v ≠ 0) :
    a'.actOnFiltration2 g (LiftedFiltration Φ c b' v) = LiftedFiltration Φ c b' (g.1 v) := by
  unfold LiftedFiltration
  rw [group_act_box, hb', ← Φ.covector_equivariant g v statusFlagWeight]
  exact congrArg (· ⊞₂ b') (c.filtration_map_commutes_with_action g _).symm
theorem lifted_line_inner_prod_eq_basis_pair (hb' : ∀ g, a'.actOnFiltration2 g b' = b') {s t} (h : s ≠ t) :
    conePairing (LiftedFiltration Φ c b' (projectiveDigitVector s)) (LiftedFiltration Φ c b' (projectiveDigitVector t)) =
      conePairing (LiftedFiltration Φ c b' (e p 0)) (LiftedFiltration Φ c b' (e p 1)) := by
  obtain ⟨g, h0, h1⟩ := exists_act_basis_projective_pair h
  rw [← h0, ← h1, ← act_lifted_line Φ hb' g (digit_basis_vector_ne_zero 0), ← act_lifted_line Φ hb' g (digit_basis_vector_ne_zero 1), inner_group_act_eq]
variable (hc : RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism Φ.b b')
include hc
theorem lifted_line_conv_image_base_eq v : LiftedFiltration Φ c b' v ⊞₂ cA Φ.b = cA (Φ.H v) :=
  hc.opposite_pairs.symm.box_box_opposite_cancel (hc.pairwise_split _).symm
theorem lifted_line_compatible_with_shift v : IsSplitAlongFiltration (cA Φ.b) b' (LiftedFiltration Φ c b' v) :=
  hc.opposite_pairs.is_split_along_box (hc.pairwise_split _) hc.opposite_pairs.is_split_along_opposite_right
theorem inner_prod_map_lifted_line_eq_sub z v :
    conePairing (cA z) (LiftedFiltration Φ c b' v) =
      conePairing (cA z) (cA (Φ.H v)) - conePairing z Φ.b := by
  rw [LiftedFiltration, hc.opposite_pairs.symm.pairing_sum_le_pairing_box (hc.pairwise_split _).symm (hc.pairwise_split z).symm]
  linarith [(hc.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (hc.pairwise_split z), hc.cone_pairing_eq_joint_moment z]
theorem lifted_line_inner_prod_image_base_zero {v} (statusFlagWeight : v ≠ 0) : conePairing (LiftedFiltration Φ c b' v) (cA Φ.b) = 0 := by
  rw [cone_pairing_comm, inner_prod_map_lifted_line_eq_sub Φ hc, cone_pairing_comm (cA Φ.b), hc.cone_pairing_eq_joint_moment, inner_prod_line_base_eq_norm_sq Φ statusFlagWeight, cone_pairing_self, sub_self]
theorem lifted_line_norm_sq_eq_sub {v} (statusFlagWeight : v ≠ 0) :
    radialNorm (LiftedFiltration Φ c b' v) ^ 2 = radialNorm Φ.H₀ ^ 2 - radialNorm Φ.b ^ 2 := by
  rw [LiftedFiltration, radial_norm_sq_box, rank_morphism_filtration_norm, covector_realization_norm_eq Φ statusFlagWeight, (opposite_box_norm_pairing_dist hc.opposite_pairs).1, rank_morphism_filtration_norm]
  linarith [(hc.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (hc.pairwise_split (Φ.H v)), hc.cone_pairing_eq_joint_moment (Φ.H v), inner_prod_line_base_eq_norm_sq Φ statusFlagWeight]
theorem mean_lifted_basis_line_eq_zero : (LiftedFiltration Φ c b' (e p 0)).slopeMoment = 0 := by
  rw [LiftedFiltration, slope_moment_box_add, hc.opposite_pairs.slopeMoment, rank_morphism_filtration_mean, rank_morphism_filtration_mean, base_mean_eq_reference_line_mean]
  simp
/-- The lifted coordinate line pairs nonpositively with any filtration fixed by all sufficiently late coordinate swaps. -/
theorem lifted_line_inner_prod_le_of_fixed (hb' : ∀ g, a'.actOnFiltration2 g b' = b') {ξ}
    (hξ : ∀ᶠ n in atTop, a'.actOnFiltration2 (finitaryBasisSwap p 0 n) ξ = ξ) : conePairing (LiftedFiltration Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, hLimitUpperCondition⟩ := Φ.is_convergent_basis_average.sequence_center_comp_embedding ⟨(k + ·), add_right_injective k⟩
  refine pairing_lower_bound_nonpos_of_growth (ξ := ξ) (x := fun i ↦ LiftedFiltration Φ c b' (e p (k + i)))
    (fun n ↦ (hx.translated_filtration_sum_norm_sq_le (hLimitUpperCondition ▸ hc) n).trans_eq (mul_comm _ _)) fun i ↦ le_of_eq ?_
  rw [← inner_group_act_eq a' (finitaryBasisSwap p 0 (k + i)), act_lifted_line Φ hb' _ (digit_basis_vector_ne_zero 0), act_swap_basis_vector,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem lifted_basis_lines_inner_prod_nonpos (hb' : ∀ g, a'.actOnFiltration2 g b' = b') :
    conePairing (LiftedFiltration Φ c b' (e p 0)) (LiftedFiltration Φ c b' (e p 1)) ≤ 0 :=
  lifted_line_inner_prod_le_of_fixed Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn ↦ by
    rw [act_lifted_line Φ hb' _ (digit_basis_vector_ne_zero 1), act_swap_basis_vector, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
/-- Transfers compatibility with an opposite pair to a lifted line and subtracts the base pairing from its primal pairing. -/
theorem lifted_line_compatible_inner_prod {x x' : M.F} (ho : IsOppositeFiltration x x') (hb : IsSplitAlongFiltration x x' Φ.b) {v}
    (hH : IsSplitAlongFiltration x x' (Φ.H v)) : IsSplitAlongFiltration (cA x) (cA x') (LiftedFiltration Φ c b' v) ∧
      conePairing (LiftedFiltration Φ c b' v) (cA x) = conePairing (Φ.H v) x - conePairing Φ.b x := by
  obtain ⟨o, -, kb'⟩ := reduction_preserves_compatible_opposites hc ho hb
  obtain ⟨hDualComponentCompatibility, hEvaluationRewrite, -⟩ := map_parallel_and_pairing_eq _ o hH
  refine ⟨o.is_split_along_box hDualComponentCompatibility kb', ?_⟩
  rw [cone_pairing_comm, inner_prod_map_lifted_line_eq_sub Φ hc, cone_pairing_comm, hEvaluationRewrite, cone_pairing_comm Φ.b]
theorem lineNorm_pushed_box_le [IsAlgClosed K] (hM : M.totalValuation = 1) (hl : X.IsParallelToDigitBasis 0 Φ.H₀) (t : ℝ≥0) :
    primeFieldSectionNorm (fun s ↦ Φ.H (projectiveDigitVector s) ⊞₂ t • X.h 0) ^ 2 ≤ primeFieldSectionNorm (fun s ↦ LiftedFiltration Φ c b' (projectiveDigitVector s)) ^ 2 +
      (p + 1) ^ 2 * (radialNorm Φ.b ^ 2 + t ^ 2 * radialNorm (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0)) := by
  have hBasisOppositePair := is_opposite_basis_filtrations X 0
  have hScaledFiltrationFixed := base_compatible_of_line_compatible Φ hl
  obtain ⟨o, hMappedPairCompatibility, kb'⟩ := reduction_preserves_compatible_opposites hc hBasisOppositePair hScaledFiltrationFixed
  have o' := o.symm.smul t
  have par {z} (k : IsSplitAlongFiltration _ _ z) :=
    (o.symm.is_split_along_iff_flat_locus.1 k).flat_locus_smul_directions t
  have hLineCompatibilityAndPairing := fun s ↦ lifted_line_compatible_inner_prod Φ hc hBasisOppositePair.symm hScaledFiltrationFixed.symm (line_compatible_of_base_compatible Φ hl (projective_vector_ne_zero s)).symm
  obtain ⟨hShiftPairOpposite, hPairCompatibilityTransfer⟩ := box_opposite_pairs_in_common_flat o' hc.opposite_pairs (par hMappedPairCompatibility.symm) (par kb'.symm)
  have hRemainingWitnessProperty : conePairing Φ.b (X.h 0) = conePairing Φ.H₀ (X.h 0) := by
    rw [hBasisOppositePair.pairing_opposite_eq_neg hScaledFiltrationFixed, hBasisOppositePair.pairing_opposite_eq_neg hl,
      base_inner_prod_first_coord_eq Φ hl]
  have key : ∀ s, cA (Φ.H (projectiveDigitVector s) ⊞₂ t • X.h 0) =
      LiftedFiltration Φ c b' (projectiveDigitVector s) ⊞₂ (cA Φ.b ⊞₂ t • cA (X.h 0)) := fun s ↦ by
    rw [map_box_eq_of_pairing_le, rank_morphism_map_smul, ← lifted_line_conv_image_base_eq Φ hc (projectiveDigitVector s), FlatLocus.box_assoc_on_compatible_points o' (par (hLineCompatibilityAndPairing s).1) (par hMappedPairCompatibility.symm)]
    rw [rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right,
      (map_parallel_and_pairing_eq _ o (line_compatible_of_base_compatible Φ hl (projective_vector_ne_zero s))).2.2]
  have hn : radialNorm (cA Φ.b ⊞₂ t • cA (X.h 0)) ^ 2 =
      radialNorm Φ.b ^ 2 + t ^ 2 * radialNorm (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0) := by
    rw [radial_norm_sq_box, rank_morphism_filtration_norm, radial_norm_smul, rank_morphism_filtration_norm, cone_pairing_smul_right, cone_pairing_comm (cA Φ.b),
      hc.cone_pairing_eq_joint_moment, cone_pairing_comm (X.h 0), (opposite_box_norm_pairing_dist hBasisOppositePair).1]
    linear_combination 2 * (t : ℝ) * (hBasisOppositePair.is_split_along_iff_pairing_sum_zero _).1 hScaledFiltrationFixed
  have e1 := projective_norm_sq_box_common_shift ((ambient_rank_eq_of_rank_morphism c.toRankPreservingSubspaceMorphism).trans hM) (fun s ↦ LiftedFiltration Φ c b' (projectiveDigitVector s)) hShiftPairOpposite
    (fun s ↦ (IsOppositeFiltration.is_split_along_iff_flat_locus hShiftPairOpposite).2 (hPairCompatibilityTransfer _ (par (hLineCompatibilityAndPairing s).1)
      (hc.opposite_pairs.is_split_along_iff_flat_locus.1 (lifted_line_compatible_with_shift Φ hc _))))
    (Finset.sum_eq_zero fun s _ ↦ by
      rw [FlatLocus.pairing_sum_le_pairing_box o' (par hMappedPairCompatibility.symm) (par (hLineCompatibilityAndPairing s).1), lifted_line_inner_prod_image_base_zero Φ hc (projective_vector_ne_zero s),
        cone_pairing_smul_right, (hLineCompatibilityAndPairing s).2, inner_prod_line_eq_of_fixed Φ (shifted_action_fixes_first_dual_step X) (projective_vector_ne_zero s), hRemainingWitnessProperty]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (radial_norm_nonneg _) (projective_line_norm_le_reduction hM _ _) 2
end
open CompletedFamilyFiltration ProjectivePlaneEnergy
/-- The summed line norm defect for all points outside a distinguished pair is nonpositive. -/
theorem sum_erase_pair_line_norm_defect_le [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (primeFieldSectionNorm z ^ 2 - radialNorm ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2) ≤ 0 := by
  let h := primeFieldFiltrationSupport z
  have H := prime_field_support_is_objective_support z
  have hn := norm_prime_field_support_eq_section z
  have hS : primeFieldSectionNorm z ^ 2 = ∑ s, asymptoticJetPairing (primePointEmbedding p s) (z s) h - h.degreeDefect := by
    rw [← hn, ← H.eq, divisorDegree, sum_prime_field_image_eq]
    simp [extend_prime_field_tests_apply, h]
  set V := z a ⊞₂ z b
  have term (s) : 2 * (conePairing (constantLift _ V) h + c * asymptoticJetPairing (primePointEmbedding p s) (z s) h) ≤
      primeFieldSectionNorm z ^ 2 + radialNorm (V ⊞₂ c • z s) ^ 2 := by
    let t := primePointEmbedding (K := K) p s
    have hv := slope_pairing_add_le_box h t 0 V
    rw [completed_filtration_pairing_zero, zero_add, box_zero_left] at hv
    have hb := pairing_sum_le_pairing_box (h.evaluationFiber t) V (c • z s)
    rw [cone_pairing_comm _ V, cone_pairing_comm _ (c • z s), cone_pairing_smul_left] at hb
    have hd := sq_nonneg (dist (h.evaluationFiber t) (V ⊞₂ c • z s))
    rw [dist_sq_eq_norm_sq_sub_pairing, norm_completed_filtration_eval, hn] at hd
    linarith [slope_pairing_le_fiber_pairing h t V, mul_le_mul_of_nonneg_left (slope_pairing_le_fiber_pairing h t (z s)) c.coe_nonneg]
  have htwo := two_pairings_sub_degree_le_inner p ((primePointEmbedding (K := K) p).injective.ne hab) (z a) (z b) H.fin
  have hSecondMemErase : b ∈ Finset.univ.erase a := by aesop
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hSecondMemErase] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem hSecondMemErase, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, standard_triple_card, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) ↦ term s
  simp [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, nsmul_eq_mul, hcard] at hsum ⊢
  rw [cone_pairing_comm] at htwo
  nlinarith
/-- A sufficiently large line norm forces equal convolutions with any two other points for an equal norm, pairwise orthogonal family. -/
theorem conv_eq_of_line_norm_sq_ge (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, radialNorm (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → conePairing (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ primeFieldSectionNorm z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (hasValuationTableEntry_of_over : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := sum_erase_pair_line_norm_defect_le (K := K) z hab hc
  have norm (t) (ht : a ≠ t) : radialNorm (z a ⊞₂ z t) ^ 2 = 2 * n := by
    rw [radial_norm_sq_box, hn, hn, h0 _ _ ht]
    ring
  set V := z a ⊞₂ z b
  have hsq t : radialNorm (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * conePairing V (z t) := by
    rw [radial_norm_sq_box, norm b hab, radial_norm_smul, mul_pow, hn t, cone_pairing_smul_right, hc]
    ring
  have nonneg : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ primeFieldSectionNorm z ^ 2 - radialNorm (V ⊞₂ c • z t) ^ 2 := by
    intro t ht
    have ha := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have hu : conePairing V (z t) ≤ n := by
      have hu := cone_pairing_sub_le_norm_mul_dist (z t) V (z a)
      rw [dist_comm, dist_left_box_eq_radial_norm, cone_pairing_comm _ (z a), h0 _ _ ha, sub_zero] at hu
      rw [cone_pairing_comm]
      nlinarith [hn t, hn b]
    nlinarith [hsq t]
  have eq := (Finset.sum_eq_zero_iff_of_nonneg nonneg).1 (hsum.antisymm (Finset.sum_nonneg nonneg))
    s (by aesop)
  have lo : n ≤ conePairing V (z s) := by
    nlinarith [hsq s]
  apply eq_box_of_norm_and_pairing_bounds
  exact ((pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 ((norm b hab).trans (norm s hasValuationTableEntry_of_over).symm)).le
  rw [norm s hasValuationTableEntry_of_over, cone_pairing_comm _ (z a)]
  linarith [pairing_sum_le_pairing_box (z a) (z a) (z b), cone_pairing_self (z a), hn a, h0 a b hab]

end EquivariantFiltrationGeometry
open EquivariantFiltrationGeometry
variable {a₂ : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
namespace ApproximateProjectiveFiltration
variable {X G : ProjectiveDigitRealization a} (Φ : ApproximateProjectiveFiltration X 0)
theorem reference_line_norm_sq_eq_energy : radialNorm Φ.H₀ ^ 2 = X.thetaSeries := by
  rw [sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm), thetaSeries]

private theorem IsParallelCompatible.reference_line_compatible_of_le_two (h : Φ.IsParallelCompatible G 0) {i} (hi : i ≤ 2) : G.IsParallelToDigitBasis i Φ.H₀ :=
  compatible_of_pair_defect_nonpos (h i hi)

private theorem reference_line_compatible_of_le_two {i} (hi : i ≤ 2) : X.IsParallelToDigitBasis i Φ.H₀ :=
  compatible_of_pair_defect_nonpos (Φ.pairCompatibility i hi)

/-- Exact compatibility of the line gives compatibility of the base and orthogonality to the primal and dual filtrations of each incidence pair. -/
theorem IsParallelCompatible.base_compatible_and_orthogonal_of_exact (h : Φ.IsParallelCompatible G 0) :
    G.IsParallelToDigitBasis 0 Φ.b ∧ ∀ v ψ, IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 →
      IsSplitAlongFiltration (G.F (embedDigitVector succIndexEmbedding v)) (G.H (embedDigitCovector succIndexEmbedding ψ)) Φ.b ∧
      conePairing Φ.b (G.F (embedDigitVector succIndexEmbedding v)) = 0 ∧ conePairing Φ.b (G.H (embedDigitCovector succIndexEmbedding ψ)) = 0 :=
  ⟨base_compatible_of_line_compatible Φ (IsParallelCompatible.reference_line_compatible_of_le_two Φ h zero_le_two), fun _ _ ↦
    base_incidence Φ (IsParallelCompatible.reference_line_compatible_of_le_two Φ h le_rfl)⟩

theorem reference_line_compatible_incidence (h : integratedDegreeDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : IsFiniteNonzeroCovector p ψ) (h0 : ψ (e p 0) = 0)
    (statusFlagWeight : ψ v ≠ 0) :
    IsSplitAlongFiltration (G.F (embedDigitVector succIndexEmbedding v)) (G.H (embedDigitCovector succIndexEmbedding ψ)) Φ.H₀ ∧ conePairing Φ.H₀ (G.H (embedDigitCovector succIndexEmbedding ψ)) = 0 :=
  line_compatible_and_pairing_zero Φ (compatible_of_pair_defect_nonpos h) (digit_basis_vector_ne_zero 0) hψ h0 statusFlagWeight

/-- Compatibility at the third coordinate forces the base and residual filtrations to be compatible at all successor coordinates. -/
theorem base_and_residual_compatible_succ {ε} (Φ : ApproximateProjectiveFiltration X ε) (hc : AreCompatibleRealizations X G) (h : integratedDegreeDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    i :
    G.IsParallelToDigitBasis (i + 1) Φ.b ∧ G.IsParallelToDigitBasis (i + 1) Φ.adjustedBasisAverage := by
  have hb := (base_succ Φ (compatible_of_pair_defect_nonpos (G := G) (i := 2) h) i).1
  exact ⟨hb, (is_opposite_basis_filtrations G (i + 1)).is_split_along_box hb ((is_opposite_basis_filtrations G (i + 1)).is_split_along_smul
    (hc.dual_filtration_compatible_off_index G (i := i + 1) (j := 0) (by omega)) _)⟩

private theorem span_pair_compatible_of_two_coords {z} (h0 : X.IsParallelToDigitBasis 0 z) (h1 : X.IsParallelToDigitBasis 1 z) :
    IsSplitAlongFiltration X.V X.V' z ∧ conePairing z X.V = conePairing z (X.f 0) + conePairing z (X.f 1) := by
  have o1 := is_opposite_basis_filtrations X 1
  have k0 := basis_filtration_compatible_off_index X (i := 1) (j := 0) one_ne_zero
  have e := o1.pairing_box_smul_of_parallel k0 h1 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  exact ⟨o1.mem_parallel_set_box_opposites (is_opposite_basis_filtrations X 0) k0
    (X.realizations_compatible_self.dual_filtration_compatible_off_index X (i := 1) (j := 0) zero_ne_one) h1 h0, e⟩

private theorem sum_reference_line_basis_pairings : conePairing Φ.H₀ (X.f 0) + conePairing Φ.H₀ (X.f 1) = (p + 1) * radialNorm (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.basis_pairing_sum_error_le)

/-- The reference line is compatible with the span pair and its pairing with the primal span equals the specified multiple of the coordinate norm squared. -/
theorem reference_line_compatible_span_pair : IsSplitAlongFiltration X.V X.V' Φ.H₀ ∧ conePairing Φ.H₀ X.V = (p + 1) * radialNorm (X.f 0) ^ 2 :=
  (span_pair_compatible_of_two_coords (reference_line_compatible_of_le_two Φ (by norm_num))
    (reference_line_compatible_of_le_two Φ (by norm_num))).imp_right (·.trans (sum_reference_line_basis_pairings Φ))

theorem specialized_line_inner_second_eq_add : conePairing Φ.H₀ (X.f 1) = (p + 1) * radialNorm (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [sum_reference_line_basis_pairings Φ]

theorem base_inner_prod_first_eq_gap_add : conePairing Φ.b (X.f 0) = (p + 1) * radialNorm (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [base_inner_prod_first_coord_eq Φ (reference_line_compatible_of_le_two Φ zero_le_two), g]
  ring

private theorem base_first_coordinate_compatible : X.IsParallelToDigitBasis 0 Φ.b := base_compatible_of_line_compatible Φ (reference_line_compatible_of_le_two Φ zero_le_two)


/-- Decomposes the squared base norm into the coordinate norm contribution, the gap term, and the squared residual norm. -/
theorem base_norm_sq_eq_gap_add_residual :
    radialNorm Φ.b ^ 2 = (p + 1) ^ 2 * radialNorm (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + radialNorm Φ.adjustedBasisAverage ^ 2 := by
  rw [adjustedBasisAverage, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, (is_opposite_basis_filtrations X 0).pairing_opposite_eq_neg (base_first_coordinate_compatible Φ),
    base_inner_prod_first_eq_gap_add, (is_opposite_basis_filtrations X 0).realization_norm_eq]
  push_cast
  ring

theorem sigma_inner_prod_residual_eq_norm_sq : conePairing Φ.sig Φ.adjustedBasisAverage = radialNorm Φ.adjustedBasisAverage ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := is_opposite_basis_filtrations X 0
  have hZeroIndexInstance := reference_line_compatible_of_le_two Φ zero_le_two
  have hWitnessSideConditions := X.realizations_compatible_self.dual_filtration_compatible_off_index X (i := 1) (j := 0) zero_ne_one
  have hScaledFiltrationFixed := span_pair_compatible_of_two_coords (base_first_coordinate_compatible Φ) (base_succ Φ (reference_line_compatible_of_le_two Φ le_rfl) 0 |>.1)
  have hDualBasisParallel := span_pair_compatible_of_two_coords o.is_split_along_opposite_right hWitnessSideConditions
  have hSigmaCompatible : X.IsParallelToDigitBasis 0 Φ.sig := o.is_split_along_box hZeroIndexInstance (o.is_split_along_smul
    (o.is_split_along_box o.is_split_along_opposite_right (X.realizations_compatible_self.dual_filtration_compatible_off_index X (i := 0) (j := 1) one_ne_zero)) T)
  have A : conePairing Φ.sig Φ.adjustedBasisAverage = _ := o.symm.pairing_box_smul_of_parallel (base_first_coordinate_compatible Φ).symm hSigmaCompatible.symm T
  have B : conePairing Φ.b Φ.sig = _ := X.plane_filtrations_are_opposite.symm.pairing_box_smul_of_parallel (reference_line_compatible_span_pair Φ).1.symm hScaledFiltrationFixed.1.symm T
  have C : conePairing (X.h 0) Φ.sig = _ := X.plane_filtrations_are_opposite.symm.pairing_box_smul_of_parallel (reference_line_compatible_span_pair Φ).1.symm hDualBasisParallel.1.symm T
  have D := (is_opposite_basis_filtrations X 1).pairing_opposite_eq_neg hWitnessSideConditions
  have E := o.pairing_opposite_eq_neg o.is_split_along_opposite_right
  rw [X.basis_dual_pairing_zero] at D
  rw [cone_pairing_self, o.realization_norm_eq] at E
  have hg : conePairing Φ.H₀ (X.f 0) = Φ.g + (p + 1) * radialNorm (X.f 0) ^ 2 / 2 := by unfold g
                                                                                        ring
  rw [A, cone_pairing_comm Φ.sig, B, cone_pairing_comm Φ.sig, C, cone_pairing_comm Φ.b, inner_prod_line_base_eq_norm_sq Φ (digit_basis_vector_ne_zero 0),
    X.plane_filtrations_are_opposite.pairing_opposite_eq_neg hScaledFiltrationFixed.1, hScaledFiltrationFixed.2, X.plane_filtrations_are_opposite.pairing_opposite_eq_neg hDualBasisParallel.1, hDualBasisParallel.2, cone_pairing_comm (X.h 0), o.pairing_opposite_eq_neg hZeroIndexInstance,
    (base_succ Φ (reference_line_compatible_of_le_two Φ le_rfl) 0).2,
    base_inner_prod_first_eq_gap_add Φ, hg, base_norm_sq_eq_gap_add_residual Φ]
  simp [T]
  grind

variable [IsAlgClosed K] (hM : M.totalValuation = 1)
include hM
theorem sigma_norm_sq_eq_reference_energy : radialNorm Φ.sig ^ 2 = X.S ^ 2 := by
  rw [sig, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, X.plane_filtrations_are_opposite.pairing_opposite_eq_neg (reference_line_compatible_span_pair Φ).1, (reference_line_compatible_span_pair Φ).2, reference_line_norm_sq_eq_energy,
    vector_line_norm_sq_eq_star_add hM X, X.plane_filtrations_are_opposite.realization_norm_eq]
  have hV : radialNorm X.V ^ 2 = 2 * radialNorm (X.f 0) ^ 2 := by
    rw [V, radial_norm_sq_box, X.basis_vector_pairing_zero, X.vector_realization_norm_eq (digit_basis_vector_ne_zero 1)]
    ring
  push_cast
  nlinarith

section ArithmeticShuktaCompletion
variable {a' : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} {c : EquivariantRankMorphism (a.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) a'} {b' : N.F}
  (hc : RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism Φ.b b')
include hc
/-- Bounds the lifted pencil line norm from below using the lifted coordinate norm and the difference between the reference and residual energies. -/
private theorem lifted_line_norm_sq_lower_bound :
    (p ^ 2 + 1) * radialNorm (LiftedFiltration Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * radialNorm Φ.adjustedBasisAverage ^ 2) ≤
    primeFieldSectionNorm (fun s ↦ LiftedFiltration Φ c b' (projectiveDigitVector s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.proj_plane_conv_norm_sq_le
  have indexedStep := lineNorm_pushed_box_le Φ hc hM (reference_line_compatible_of_le_two Φ zero_le_two) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * radialNorm (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0)) =
      p ^ 2 * radialNorm (X.f 0) ^ 2 - 2 * p * (p + 1) * conePairing Φ.b (X.f 0) := by
    simp [t]
    field_simp
  rw [lifted_line_norm_sq_eq_sub Φ hc (digit_basis_vector_ne_zero 0), reference_line_norm_sq_eq_energy, vector_line_norm_sq_eq_star_add hM X, base_norm_sq_eq_gap_add_residual Φ]
  rw [vector_line_norm_sq_eq_star_add hM X, add_zero] at pl
  rw [base_norm_sq_eq_gap_add_residual Φ] at indexedStep
  rw [base_inner_prod_first_eq_gap_add Φ] at key indexedStep
  linarith

private theorem half_energy_le_residual_add_pairing (hb' : ∀ g, a'.actOnFiltration2 g b' = b') :
    X.S ^ 2 / 2 ≤ radialNorm Φ.adjustedBasisAverage ^ 2 + conePairing (LiftedFiltration Φ c b' (e p 0)) (LiftedFiltration Φ c b' (e p 1)) := by
  have st := lifted_line_norm_sq_lower_bound Φ hM hc
  have up := projective_norm_sq_le_constant_gram ((ambient_rank_eq_of_rank_morphism c.toRankPreservingSubspaceMorphism).trans hM) (fun s ↦ LiftedFiltration Φ c b' (projectiveDigitVector s))
    (n := radialNorm (LiftedFiltration Φ c b' (e p 0)) ^ 2) (t := conePairing (LiftedFiltration Φ c b' (e p 0)) (LiftedFiltration Φ c b' (e p 1)))
    (fun s ↦ by rw [lifted_line_norm_sq_eq_sub Φ hc (projective_vector_ne_zero s), lifted_line_norm_sq_eq_sub Φ hc (digit_basis_vector_ne_zero 0)])
    (fun s s' h ↦ lifted_line_inner_prod_eq_basis_pair Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end ArithmeticShuktaCompletion
theorem half_energy_le_residual_norm_sq : X.S ^ 2 / 2 ≤ radialNorm Φ.adjustedBasisAverage ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    exists_equivariant_opposite_extension (⟨M, a.comp (reindexFinitaryAutomorphism p succIndexEmbedding), hM⟩ : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) Φ.b Φ.shifted_action_fixes_basis_average
  linarith [half_energy_le_residual_add_pairing Φ hM hc hb', lifted_basis_lines_inner_prod_nonpos Φ hc hb']

theorem exists_ext_lifted_lines (hb : radialNorm Φ.adjustedBasisAverage ^ 2 ≤ X.S ^ 2 / 2) {a'}
    (c : EquivariantRankMorphism (a.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) a')
    {b' : N.F} (hc : RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism Φ.b b') (hb' : ∀ g, a'.actOnFiltration2 g b' = b') :
    ∃ Q : PrimalDigitRealization a', (∀ v, Q.F v = c.actOnFiltration2 (Φ.H v) ⊞₂ b') ∧ Q.HasNonpositivePairingOnFixedTail ∧
      (p ^ 2 + 1) * radialNorm (Q.F (e p 0)) ^ 2 ≤ primeFieldSectionNorm (fun s ↦ Q.F (projectiveDigitVector s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.actOnFiltration2 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : ProjectiveDigitRealization a, Φ.IsParallelCompatible G 0 →
        ∃ G' : ProjectiveDigitRealization a', c.RelatesRealizations (G.transportData succIndexEmbedding) G' ∧ Q.IsParallelCompatible G' := by
  have hbl := le_antisymm hb (half_energy_le_residual_norm_sq Φ hM)
  have hWitnessSideConditions :=
    le_antisymm (lifted_basis_lines_inner_prod_nonpos Φ hc hb') (by linarith [half_energy_le_residual_add_pairing Φ hM hc hb'])
  have star := lifted_line_norm_sq_lower_bound Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn s : radialNorm (LiftedFiltration Φ c b' (projectiveDigitVector s)) ^ 2 = radialNorm (LiftedFiltration Φ c b' (e p 0)) ^ 2 := by
    rw [lifted_line_norm_sq_eq_sub Φ hc (projective_vector_ne_zero s), lifted_line_norm_sq_eq_sub Φ hc (digit_basis_vector_ne_zero 0)]
  have flat := conv_eq_of_line_norm_sq_ge (fun s ↦ LiftedFiltration Φ c b' (projectiveDigitVector s)) hn
    (fun s s' h ↦ (lifted_line_inner_prod_eq_basis_pair Φ hb' h).trans hWitnessSideConditions) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp [projectiveDigitVector, zero_smul, add_zero] at flat
  let Q : PrimalDigitRealization a' :=
    { F := LiftedFiltration Φ c b'
      vector_equivariant := fun g d hd ↦ act_lifted_line Φ hb' g hd
      vector_smul_invariant := fun r d hr ↦ by simp [LiftedFiltration, Φ.covector_smul_invariant r d hr]
      mean := mean_lifted_basis_line_eq_zero Φ hc
      basis_vector_pairing_zero := hWitnessSideConditions
      vector_basis_shear_box := by rw [cone_box_comm, flat, cone_box_comm] }
  refine ⟨Q, fun v ↦ rfl, fun ξ hξ ↦ lifted_line_inner_prod_le_of_fixed Φ hc hb' hξ, star, ?_, ?_⟩
  obtain ⟨hIntersectionComparison, val_table_size_le_pow⟩ := base_succ Φ (reference_line_compatible_of_le_two Φ le_rfl) 0
  change dist (LiftedFiltration Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toRankPreservingSubspaceMorphism.actOnFiltration2 (X.f 1)) ^ 2 = _
  rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_right, rank_morphism_filtration_norm, X.vector_realization_norm_eq (digit_basis_vector_ne_zero 1), ((lifted_line_compatible_inner_prod Φ hc (is_opposite_basis_filtrations X 1) hIntersectionComparison (reference_line_compatible_of_le_two Φ (i := 1) one_le_two)).2), val_table_size_le_pow, specialized_line_inner_second_eq_add,
    lifted_line_norm_sq_eq_sub Φ hc (digit_basis_vector_ne_zero 0), reference_line_norm_sq_eq_energy, vector_line_norm_sq_eq_star_add hM X, base_norm_sq_eq_gap_add_residual Φ, hbl]
  push_cast
  ring
  intro G hG
  have ho := is_opposite_basis_filtrations (G.transportData succIndexEmbedding) 0
  have hBaseCompatibilityBound : (G.transportData succIndexEmbedding).IsParallelToDigitBasis 0 Φ.b := by
    simpa [IsParallelToDigitBasis] using
      ((IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ hG).2 (e p 0) (coordinateCovector p 0) (coordinate_covector_is_finite 0) (by simp)).1
  have hH : ∀ i ≤ 1, (G.transportData succIndexEmbedding).IsParallelToDigitBasis 0 (Φ.H (e p i)) := fun i hi ↦ by
    interval_cases i
    simpa [IsParallelToDigitBasis] using IsParallelCompatible.reference_line_compatible_of_le_two Φ hG (i := 1) one_le_two
    simpa [IsParallelToDigitBasis] using (line_compatible_and_pairing_zero Φ (IsParallelCompatible.reference_line_compatible_of_le_two Φ hG le_rfl) (digit_basis_vector_ne_zero 1)
      (coordinate_covector_is_finite 0) (v := e p 0) (by simp) (by simp)).1
  obtain ⟨o, -, -⟩ := reduction_preserves_compatible_opposites hc ho hBaseCompatibilityBound
  exact ⟨_, realization_map_relates c o, (lifted_line_compatible_inner_prod Φ hc ho hBaseCompatibilityBound (hH 0 (by norm_num))).1,
    (lifted_line_compatible_inner_prod Φ hc ho hBaseCompatibilityBound (hH 1 le_rfl)).1⟩
end ApproximateProjectiveFiltration
/-- Certifies a projective step from compatibility, a lower energy bound, and a distance bound to the scaled first coordinate. -/
theorem is_projective_step_of_norm_and_dist [IsAlgClosed K] (hM : M.totalValuation = 1) {X P : ProjectiveDigitRealization a} (hc : AreCompatibleRealizations X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * radialNorm (P.f 0) ^ 2 ≤ P.thetaSeries)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : HasSharpStarComparison X P := by
  classical
  have projectivePointFiltration : radialNorm (P.projectivePointFiltration OnePoint.infty) ^ 2 = radialNorm (P.f 0) ^ 2 / 2 := by
    rw [← cone_pairing_self, P.realizations_compatible_self.projective_pairing_eq_if, ite_eq_left rfl, basisVectorPairing, cone_pairing_self]
  have conv_triple_eq_self : P.IsSharpStar := by
    apply is_sharp_star_of_sq_le hM
    rw [vector_line_norm_sq_eq_star_add hM P] at hs
    nlinarith
  refine ⟨hc, conv_triple_eq_self, le_antisymm (star_norm_le_scaled_midpoint_dist hM X conv_triple_eq_self) ?_⟩
  have g2 := scaled_midpoint_dist_sq_eq hc
  have busemannDistanceIntegrand := dist_sq_eq_norm_sq_sub_pairing (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [radial_norm_smul, cone_pairing_smul_right, cone_pairing_comm] at busemannDistanceIntegrand
  push_cast at busemannDistanceIntegrand
  have s0 : 0 ≤ X.S := radial_norm_nonneg _
  nlinarith

section
variable {I : Type} {𝒰 : Ultrafilter I}
def UltralimitExtension.transportData {G G'} [Group G] [Group G'] {S T : EquivariantRankArrow K G} (E : UltralimitExtension 𝒰 S T) (ρ : G' →* G) :
    UltralimitExtension 𝒰 (S.transportData ρ) (T.transportData ρ) :=
  { toExt := E.toExt.transportData ρ, U := E.U, U' := E.U', source_embedding_eq_class := E.source_embedding_eq_class, target_embedding_eq_class := E.target_embedding_eq_class, gradedTarget := E.gradedTarget
    act := fun g ↦ E.act (ρ g), act' := fun g ↦ E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem RankedSystemUltralimit.ultralimit_operation_compat {N : I → RankedSubspaceSystem.{0} K} {Ω} (U : RankedSystemUltralimit 𝒰 N Ω) (h : ∀ i, (N i).totalValuation = 1) {x}
    (hx : CAT0SegmentEquality 𝒰 x) : Tendsto (fun i ↦ radialNorm (x i)) 𝒰 (𝓝 (radialNorm (U.lim x))) := by
  simpa only [cone_pairing_self, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), radialNorm] using ((U.ultralimit_extensionality h hx hx).sqrt)
namespace UltralimitExtension
variable {G : Type} [Group G] {S T : EquivariantRankArrow K G} (E : UltralimitExtension 𝒰 S T) {x : I → S.src.M.F}
  (hx : CAT0SegmentEquality 𝒰 x)
include hx
theorem tendsto_inner_prod_ultralimit y :
    Tendsto (fun n ↦ conePairing (x n) y) 𝒰 (𝓝 (conePairing (E.U.lim x) (E.i.actOnFiltration2 y))) := by
  rw [E.source_embedding_eq_ultralimit]
  exact E.U.ultralimit_extensionality (fun _ ↦ S.src.one) hx (CAT0SegmentEquality.const y)
/-- Convolution with a fixed filtration preserves admissibility and commutes with the ultralimit along the embedded constant filtration. -/
theorem ultralimit_conv_const y :
    CAT0SegmentEquality 𝒰 (fun n ↦ x n ⊞₂ y) ∧ E.U.lim (fun n ↦ x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.actOnFiltration2 y := by
  rw [E.source_embedding_eq_ultralimit]
  exact ⟨CAT0SegmentEquality.box (fun _ ↦ S.src.one) hx (CAT0SegmentEquality.const y),
    E.U.filtration_ultralimit_box (fun _ ↦ S.src.one) hx (CAT0SegmentEquality.const y)⟩
end UltralimitExtension
end Ultra
variable [IsAlgClosed K]
theorem tendsto_line_norm_ultralimit {N : I → RankedSubspaceSystem.{0} K} {Ω} (U : RankedSystemUltralimit 𝒰 N Ω) (h : ∀ i, (N i).totalValuation = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, CAT0SegmentEquality 𝒰 (z s)) :
    Tendsto (fun i ↦ primeFieldSectionNorm fun s ↦ z s i) 𝒰 (𝓝 (primeFieldSectionNorm fun s ↦ U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.exists_ultralimit_realization h
  have hy : ∀ v ∈ Finset.univ.map (primePointEmbedding (K := K) p), PolynomialFiltrations.IsUltrafilterTight 𝒰 (z (Function.invFun (primePointEmbedding p) v)) :=
    by aesop
  have ht := uniform_tails_projective_conv p _ OnePoint.infty (fun i ↦ (h i).le) _ hy
  have e := projective_conv_ultralimit p _ OnePoint.infty V (fun i ↦ (h i).le) _ hy
  simp [fun s ↦ hV _ (hz s), hV _ ht] at e
  simpa only [primeFieldSectionNorm, primeFieldSection, e] using U.ultralimit_operation_compat h ht
variable {S T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : UltralimitExtension 𝒰 S T) {X : ProjectiveDigitRealization S.src.a} {ε : I → ℝ}
open EquivariantEmbeddingLemmas
private theorem ApproximateProjectiveFiltration.line_rank_profile_eq_reference {η} (Φ : ApproximateProjectiveFiltration X η)
    {j} (hj : j ≠ 0) : (Φ.H j).slopeMeasure = Φ.H₀.slopeMeasure := by
  obtain ⟨g, rfl⟩ := exists_renaming_weightedCopies_move hj
  rw [← Φ.covector_equivariant g _ (digit_basis_vector_ne_zero 0)]
  exact RankedSubspaceSystem.map_filtration_slope_measure _ _ _
private theorem ultralimit_admissible_nonzero_line (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ApproximateProjectiveFiltration X (ε n)) {j} (hj : j ≠ 0) :
    CAT0SegmentEquality 𝒰 fun n ↦ (Φ n).H j := by
  refine CAT0SegmentEquality.tight_of_eventually_eq_slope_measure (x := fun n ↦ (Φ n).H₀) (fun δ hδ ↦ ?_) fun n ↦ (Φ n).line_rank_profile_eq_reference hj
  refine (CAT0SegmentEquality.const (𝒰 := 𝒰) X.vectorLineSection (δ / 2) (half_pos hδ)).imp fun A hA ↦ ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h1 h2
  linarith [(Φ n).tail A]
theorem ApproximateProjectiveFiltration.exists_limit_of_valuation_cauchy (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ApproximateProjectiveFiltration X (ε n)) :
    ∃ Φ' : ApproximateProjectiveFiltration (X.mapAlongEmbedding E.i) 0,
      (CAT0SegmentEquality 𝒰 (fun n ↦ (Φ n).adjustedBasisAverage) ∧ Φ'.adjustedBasisAverage = E.U.lim fun n ↦ (Φ n).adjustedBasisAverage) ∧
      (CAT0SegmentEquality 𝒰 (fun n ↦ (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n ↦ (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).IsParallelCompatible G (ε n)) → Φ'.IsParallelCompatible (G.mapAlongEmbedding E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).HasApproximatePairingLowerBound (ε n) Z) → Φ'.HasApproximatePairingLowerBound 0 (E.i.actOnFiltration2 Z)) ∧
      ∀ Y, (∀ n, (Φ n).ConstraintTerm (ε n) Y) → Φ'.ConstraintTerm 0 (Y.mapAlongEmbedding E.i) := by
  have one (_ : I) := S.src.one
  have t0 := ultralimit_admissible_nonzero_line hε Φ (digit_basis_vector_ne_zero (p := p) 0)
  have hz := fun s ↦
    E.ultralimit_conv_const (ultralimit_admissible_nonzero_line hε Φ (projective_vector_ne_zero s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  obtain ⟨Φ', hLineLimitFormula⟩ : ∃ Φ' : ApproximateProjectiveFiltration (X.mapAlongEmbedding E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n ↦ (Φ n).H j := ⟨{
    H j := E.U.lim fun n ↦ (Φ n).H j
    covector_equivariant g j hj := by
      rw [E.action_ultraproduct_filtration _ (ultralimit_admissible_nonzero_line hε Φ hj)]
      exact congrArg E.U.lim (funext fun n ↦ (Φ n).covector_equivariant g j hj)
    covector_smul_invariant c j hc := congrArg E.U.lim (funext fun n ↦ (Φ n).covector_smul_invariant c j hc)
    tail A := by
      have := E.U.ultralimit_map_compatibility one t0
        (FiltrationUltralimitTheory.IsUltrafilterTight.tight_of_eventually_bounded_support (.of_forall fun i ↦ bounded_support_truncate_range (Φ i).H₀ A))
      rw [E.U.filtration_ultralimit_truncate one A t0] at this
      rw [vector_line_section_embedding, dist_embedding_truncate_eq, add_zero]
      exact le_of_tendsto_of_tendsto' this (by simpa using tendsto_const_nhds.add hε) fun n ↦ (Φ n).tail A
    norm := by
      rw [vector_line_section_embedding, radial_norm_act_on_filtration_eq]
      exact le_of_tendsto_of_tendsto' (((E.U.ultralimit_operation_compat one t0).sub_const _).abs) hε
        fun n ↦ (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_slope_moment_ultralimit one t0).abs hε fun n ↦ (Φ n).mean
    pairCompatibility i hi := le_of_tendsto_of_tendsto' ((E.tendsto_inner_prod_ultralimit t0 (X.f i)).add (E.tendsto_inner_prod_ultralimit t0 (X.h i))).neg hε
      fun n ↦ (Φ n).pairCompatibility i hi
    basis_pairing_sum_error_le := by
      rw [show (X.mapAlongEmbedding E.i).f 0 = E.i.actOnFiltration2 (X.f 0) from rfl, radial_norm_act_on_filtration_eq]
      exact le_of_tendsto_of_tendsto' ((((E.tendsto_inner_prod_ultralimit t0 (X.f 0)).add (E.tendsto_inner_prod_ultralimit t0 (X.f 1))).sub_const
        ((p + 1) * radialNorm (X.f 0) ^ 2)).abs) hε fun n ↦ (Φ n).basis_pairing_sum_error_le
    proj_plane_conv_norm_sq_le := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((tendsto_line_norm_ultralimit E.U one _ fun s ↦ (hz s).1).pow 2).add hε) fun n ↦ (Φ n).proj_plane_conv_norm_sq_le
      simp only [fun s ↦ (hz s).2, embedding_filtration_smul] at key
      rw [vector_line_norm_sq_embedding]
      simpa only [map_embedding_vector_apply, map_embedding_covector_apply, radial_norm_act_on_filtration_eq] using key }, fun _ ↦ rfl⟩
  have hReferenceImageEq : Φ'.H₀ = E.U.lim fun n ↦ (Φ n).H₀ := hLineLimitFormula _
  have tb := E.U.ultralimit_comm_filtration_barycenter one (x := fun k n ↦ (Φ n).H (e p k)) t0
    (fun n ↦ (Φ n).is_convergent_basis_average)
    (fun k n ↦ (Φ n).line_rank_profile_eq_reference (digit_basis_vector_ne_zero k)) (by simp [← hLineLimitFormula]
                                                                                        exact Φ'.is_convergent_basis_average)
  have hb := E.ultralimit_conv_const tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.ultralimit_conv_const t0 ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi ↦ ?_, fun Z integerNodeProjectiveConv hk ↦ ?_, fun Y hY hk ↦ ?_⟩
  simp [← hLineLimitFormula] at tb
  simp only [ApproximateProjectiveFiltration.adjustedBasisAverage, ApproximateProjectiveFiltration.b]
  rw [hb.2, tb.2, embedding_filtration_smul]
  rfl
  simp [ApproximateProjectiveFiltration.sig, hs.2, embedding_filtration_smul, embedding_opposite_direction_eq, hReferenceImageEq]
  rw [hReferenceImageEq]
  exact le_of_tendsto_of_tendsto' ((E.tendsto_inner_prod_ultralimit t0 _).add (E.tendsto_inner_prod_ultralimit t0 _)).neg hε fun n ↦ hG n i hi
  simp only [map_embedding_vector_apply, inner_embedding_eq, radial_norm_act_on_filtration_eq, hReferenceImageEq]
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
    (E.tendsto_inner_prod_ultralimit t0 Z) fun n ↦ integerNodeProjectiveConv n ((isometric_hom_preserves_convolution E.i.hom (E.i.subspaceRank Unit)).1 hk)
  simp only [vector_line_norm_sq_embedding, map_embedding_vector_apply, map_embedding_covector_apply, ← embedding_filtration_box, radial_norm_act_on_filtration_eq, hReferenceImageEq]
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n ↦ hY n ((isometric_hom_preserves_convolution E.i.hom (E.i.subspaceRank Unit)).1 hk)
  exact ((tendsto_const_nhds.add ((E.tendsto_inner_prod_ultralimit t0 _).const_mul _)).add
    tendsto_const_nhds).add (hε.mul_const _)
end
end
open EquivariantFiltrationGeometry
section Central
variable {G : Type} [Group G] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction G M}

theorem SubspaceSystemAction.inner_prod_act_fixed {u} (hu : ∀ g, a.actOnFiltration2 g u = u) g x :
    conePairing (a.actOnFiltration2 g x) u = conePairing x u := by
  rw [← inner_group_act_eq a g x u, hu]

theorem IsCentralComplementPair.inner_prod_conv_le_add_of_fixed (hc : IsCentralComplementPair a) {u} (hu : ∀ g, a.actOnFiltration2 g u = u) x y :
    conePairing (x ⊞₂ y) u ≤ conePairing x u + conePairing y u := by
  obtain ⟨N, φ, h, v, o, split⟩ := hc u hu
  have eq := o.pairing_box_eq_add_of_flat_locus (split x) (split y)
  simp [← map_filtration_convolution, isometric_hom_map_innerProd_eq] at eq
  rw [cone_pairing_comm, eq, cone_pairing_comm u, cone_pairing_comm u]

end Central

section CoordinatePairs
variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}

variable {w : M.F} (hw : ∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) w = w)
include hw

theorem act_swap_image_eq_swap_target {g : finitaryDigitAutomorphisms p} {m n} (h : g.1 (e p m) = e p n)
    (h' : contragredientAction g (coordinateCovector p m) = coordinateCovector p n) :
    a.actOnFiltration2 g (a.actOnFiltration2 (finitaryBasisSwap p 0 m) w) = a.actOnFiltration2 (finitaryBasisSwap p 0 n) w := by
  let r := finitaryBasisSwap p 0 n
  have fix (k : finitaryDigitAutomorphisms p) (hk : k.1 (e p 0) = e p n)
      (hd : contragredientAction k (coordinateCovector p 0) = coordinateCovector p n) :
      a.actOnFiltration2 r (a.actOnFiltration2 k w) = w := by
    obtain ⟨u, hu⟩ := exists_reindex_succ_of_fixes_first (r * k)
      (by aesop)
      (by change contragredientAction r (contragredientAction k (coordinateCovector p 0)) = _
          aesop)
    rw [← SubspaceSystemAction.filtration_action_mul2, ← hu, hw]
  rw [← SubspaceSystemAction.filtration_action_mul2]
  exact (isometry_rank_hom_filtration_map (a.hom r) (a.subspaceRank r Unit)).injective
    ((fix _ (by simp_all)
      (by simpa)).trans (fix r (by aesop) rfl).symm)

theorem swap_orbit_is_admissible : IsSwapInvariantSequence fun n ↦ a.actOnFiltration2 (finitaryBasisSwap p 0 n) w := fun i j ↦
  ⟨a.actOnFiltration2 (finitaryBasisSwap p i j), isometry_rank_hom_filtration_map _ _, map_filtration_smul _ _,
    fun _ ↦ act_swap_image_eq_swap_target hw (by simp) (by simp)⟩

end CoordinatePairs

section Lift
variable {G : Type} [Group G] {M N P : RankedSubspaceSystem.{0} K}

/-- A homomorphism factors through an injective homomorphism when each component lands in its range. -/
theorem exists_hom_lift_of_app_range (j : N.toSubspaceSystem.Hom M.toSubspaceSystem) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toSubspaceSystem.Hom M.toSubspaceSystem) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toSubspaceSystem.Hom N.toSubspaceSystem, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose s hs using h
  refine ⟨{ app := fun ι _ ↦
              { toFun := s ι, map_sup' := fun A B ↦ hj ι ?_, map_inf' := fun A B ↦ hj ι ?_
                map_top' := hj ι ?_, map_bot' := hj ι ?_ }
            app_map_eq := fun t A ↦ hj _ ?_, app_pullback_eq := fun t B ↦ hj _ ?_ }, hs⟩
  iterate 4 open SubspaceSystem.Hom in simp only [hs, subspace_hom_app_sup, subspace_hom_app_inf, subspace_hom_app_top, subspace_hom_app_bot]
  exact (hs _ _).trans (by rw [φ.app_map_eq, j.app_map_eq]
                           simp_all)
  exact (hs _ _).trans (by rw [φ.app_pullback_eq, j.app_pullback_eq]
                           simp_all)

/-- Restricts a group action to a subsystem generated by a stable set and gives an equivariant inclusion. -/
theorem exists_action_on_generated_system (a : SubspaceSystemAction G M) (𝒰 : Set (M.Sub Unit))
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a0 : SubspaceSystemAction G (M.gen 𝒰)) (j : EquivariantRankEmbedding a0 a), j.hom = M.generatedSubsystemInclusion 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.generatedSubsystemInclusion 𝒰).app ι) :=
    fun ι _ ↦ RankedSubspaceSystem.isometric_hom_le_iff _ (RankedSubspaceSystem.gen_subspace_rank_eq M 𝒰)
  choose ψ e using fun g ↦ exists_hom_lift_of_app_range (M.generatedSubsystemInclusion 𝒰) inj ((a.hom g).comp (M.generatedSubsystemInclusion 𝒰))
    fun ι _ A ↦ (RankedSubspaceSystem.mem_range_gen_incl_iff M 𝒰).2
      (RankedSubspaceSystem.hom_app_mem_generated_closure (a.subspaceRank g ι) (h g) ((RankedSubspaceSystem.mem_range_gen_incl_iff M 𝒰).1 ⟨A, rfl⟩))
  simp at e
  refine ⟨{ hom := ψ, one := fun ι _ A ↦ inj ι ((e 1 ι A).trans (a.one ι _))
            mul := fun g g' ι _ A ↦ inj ι (by rw [e, a.mul, ← e g', ← e g])
            subspaceRank := fun g ι _ S ↦ by have := a.subspaceRank g ι ((M.generatedSubsystemInclusion 𝒰).app ι S)
                                             rwa [← e] at this },
    ⟨M.generatedSubsystemInclusion 𝒰, fun ι _ S ↦ RankedSubspaceSystem.gen_subspace_rank_eq M 𝒰 S, fun g ι _ S ↦ e g ι S⟩, rfl⟩

end Lift
section
variable {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization

theorem ProjectiveDigitRealization.nonempty_integral_realization (j : EquivariantRankEmbedding b a) (X : ProjectiveDigitRealization a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.actOnFiltration2)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → X.H φ ∈ Set.range j.actOnFiltration2) : ∃ Y : ProjectiveDigitRealization b, Eqv (Y.mapAlongEmbedding j) X := by
  have inj : Function.Injective j.actOnFiltration2 := (isometry_rank_hom_filtration_map j.hom (j.subspaceRank Unit)).injective
  have box : ∀ x y, j.actOnFiltration2 (x ⊞₂ y) = j.actOnFiltration2 x ⊞₂ j.actOnFiltration2 y := map_filtration_convolution j.hom (j.subspaceRank Unit)
  have hEmbeddingPairingEq : ∀ x y, conePairing (j.actOnFiltration2 x) (j.actOnFiltration2 y) = conePairing x y := isometric_hom_map_innerProd_eq j.hom (j.subspaceRank Unit)
  have opposite_pairs : ∀ {x y}, IsOppositeFiltration (j.actOnFiltration2 x) (j.actOnFiltration2 y) ↔ IsOppositeFiltration x y := opposite_map_filtration j.hom (j.subspaceRank Unit)
  let F v := Function.invFun j.actOnFiltration2 (X.F v)
  let H φ := Function.invFun j.actOnFiltration2 (X.H φ)
  have hVectorComponentCompatibility := fun v statusFlagWeight ↦ Function.invFun_eq (hF v statusFlagWeight)
  have hDualComponentCompatibility := fun φ hφ ↦ Function.invFun_eq (hH φ hφ)
  have hObjectiveNonneg := hVectorComponentCompatibility _ (digit_basis_vector_ne_zero 0)
  have f1 := hVectorComponentCompatibility _ (digit_basis_vector_ne_zero 1)
  have h0 := hDualComponentCompatibility _ (coordinate_covector_is_finite 0)
  have h1 := hDualComponentCompatibility _ (coordinate_covector_is_finite 1)
  have ne : e p 0 + e p 1 ≠ 0 := fun h ↦ by simpa using congrArg (coordinateCovector p 0) h
  refine ⟨{ F := F, H := H, vector_equivariant := fun g d hd ↦ inj ?_, covector_equivariant := fun g φ hφ ↦ inj ?_
            vector_smul_invariant := fun c d hc ↦ congrArg (Function.invFun j.actOnFiltration2) (X.vector_smul_invariant c d hc)
            covector_smul_invariant := fun c φ hc ↦ congrArg (Function.invFun j.actOnFiltration2) (X.covector_smul_invariant c φ hc)
            mean := ?_, opposite_pairs := opposite_pairs.1 (by rw [hObjectiveNonneg, h0]
                                                               exact X.opposite_pairs)
            basis_vector_pairing_zero := ?_, basis_vector_dual_pairing_zero := ?_, basis_dual_pairing_zero := ?_, vector_basis_shear_box := inj ?_, dual_basis_shear_box := inj ?_ }, hObjectiveNonneg, h0⟩
  rw [j.filtration_map_commutes_with_action, hVectorComponentCompatibility d hd, X.vector_equivariant g d hd, hVectorComponentCompatibility _ ((LinearEquiv.map_ne_zero_iff _).2 hd)]
  rw [j.filtration_map_commutes_with_action, hDualComponentCompatibility φ hφ, X.covector_equivariant g φ hφ]
  exact (hDualComponentCompatibility _ (hφ.contragredientAction g)).symm
  have := X.mean
  rw [← hObjectiveNonneg] at this
  exact (isometric_hom_map_mean_eq j.hom (j.subspaceRank Unit) _).symm.trans this
  rw [← hEmbeddingPairingEq, hObjectiveNonneg, f1]
  exact X.basis_vector_pairing_zero
  rw [← hEmbeddingPairingEq, hObjectiveNonneg, h1]
  exact X.basis_vector_dual_pairing_zero
  rw [← hEmbeddingPairingEq, h0, h1]
  exact X.basis_dual_pairing_zero
  rw [box, box, hVectorComponentCompatibility _ ne, hObjectiveNonneg, f1]
  exact X.vector_basis_shear_box
  rw [box, box, hDualComponentCompatibility _ (⟨fun h ↦ by simpa using congrArg (· (e p 0)) h,
    (eventually_ge_atTop 2).mono fun n hn ↦ by aesop⟩), h0, h1]
  exact X.dual_basis_shear_box

variable {ι : Type}
def generatingFiltrationSteps (𝒢 : ι → ProjectiveDigitRealization a) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, IsFiniteNonzeroCovector p φ ∧ S = ((𝒢 i).H φ).step t}

theorem act_mem_generating_filtration_steps (𝒢 : ι → ProjectiveDigitRealization a) g :
    ∀ U ∈ generatingFiltrationSteps 𝒢, (a.hom g).app Unit U ∈ generatingFiltrationSteps 𝒢 := by
  rintro _ ⟨i, t, ⟨v, statusFlagWeight, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  exact ⟨i, t, .inl ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 statusFlagWeight,
    congrArg (fun x ↦ x.step t) ((𝒢 i).vector_equivariant g v statusFlagWeight)⟩⟩
  exact ⟨i, t, .inr ⟨_, hφ.contragredientAction g, congrArg (fun x ↦ x.step t) ((𝒢 i).covector_equivariant g φ hφ)⟩⟩

/-- Realizes a family in a subsystem generated by its filtration steps and embeds that subsystem in the ambient system. -/
theorem exists_generated_configuration_system (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (𝒢 : ι → ProjectiveDigitRealization O.a) :
    ∃ (generatedSystem : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (j : EquivariantRankEmbedding generatedSystem.a O.a) (generatedFamily : ι → ProjectiveDigitRealization generatedSystem.a),
      (∀ i, Eqv ((generatedFamily i).mapAlongEmbedding j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.generatedSubspaceClosure (generatingFiltrationSteps 𝒢) Unit) ∧
      ∀ κ [Fintype κ], generatedSystem.M.generatedSubspaceClosure {S | j.hom.app Unit S ∈ generatingFiltrationSteps 𝒢} κ = Set.univ := by
  obtain ⟨a0, j, hj⟩ := exists_action_on_generated_system O.a (generatingFiltrationSteps 𝒢) (act_mem_generating_filtration_steps 𝒢)
  have range : Set.range (j.hom.app Unit) = O.M.generatedSubspaceClosure (generatingFiltrationSteps 𝒢) Unit :=
    hj ▸ RankedSubspaceSystem.range_generated_inclusion
  have lift : ∀ x : O.M.F, (∀ t, x.step t ∈ generatingFiltrationSteps 𝒢) → x ∈ Set.range j.actOnFiltration2 := fun x hx ↦
    RankedSubspaceSystem.exists_preimage_filtration_of_steps j.hom (j.subspaceRank Unit) fun t ↦ range ▸ RankedSubspaceSystem.generated_subspace_mem_closure (.gen (hx t))
  choose generatedFamily hLiftedConfigurationEqv using fun i ↦ nonempty_integral_realization j (𝒢 i)
    (fun v statusFlagWeight ↦ lift _ fun t ↦ ⟨i, t, .inl ⟨v, statusFlagWeight, rfl⟩⟩)
    fun φ hφ ↦ lift _ fun t ↦ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨O.M.gen (generatingFiltrationSteps 𝒢), a0, (ambient_rank_eq_of_rank_morphism j.inducedRankedMorphism.toRankPreservingSubspaceMorphism).symm.trans O.one⟩, j, generatedFamily, hLiftedConfigurationEqv,
    fun S ↦ range ▸ ⟨S, rfl⟩, fun κ _ ↦ ?_⟩
  rw [hj]
  exact RankedSubspaceSystem.generated_subsystem_closure_eq_univ

/-- If every generator is eventually present, any fixed subspace they generate is eventually generated by the approximating family. -/
theorem eventually_is_generated_subspace {α} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : SubspaceSystem.IsGeneratedSubspace 𝒰 κ B) :
    ∀ᶠ n in l, SubspaceSystem.IsGeneratedSubspace (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ ↦ .gen
  | bot => exact .of_forall fun _ ↦ .bot _
  | inf _ _ a b => exact (a.and b).mono fun n hn ↦ hn.1.inf hn.2
  | sup _ _ a b => exact (a.and b).mono fun n hn ↦ hn.1.sup hn.2
  | map t _ a => exact a.mono fun n hn ↦ hn.map t
  | comap t _ a => exact a.mono fun n hn ↦ hn.comap t

variable {𝒢 : ι → ProjectiveDigitRealization a} {Y : ProjectiveDigitRealization a} (h : ∀ i, AreCompatibleRealizations (𝒢 i) Y)
include h

theorem eventually_generating_steps_compatible : ∀ U ∈ generatingFiltrationSteps 𝒢, ∀ᶠ n in atTop, IsSplitElement (Y.f n) (Y.h n) U := by
  rintro _ ⟨i, t, ⟨v, statusFlagWeight, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine (h i).vector_parallel_of_kernel_or_line (coordinate_covector_is_finite n) (by simp) statusFlagWeight (.inl ?_) t
  by_contra hm
  exact hn.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hm))
  filter_upwards [hφ.2] with n hn
  exact (h i).dual_parallel_of_kernel_or_line (coordinate_covector_is_finite n) (by simp) hφ (.inl hn) t

/-- A group fixed unit subspace generated by the family steps is compatible with the zeroth pair of the comparison configuration. -/
theorem fixed_generated_step_compatible {S : M.Sub Unit} (hS : S ∈ M.generatedSubspaceClosure (generatingFiltrationSteps 𝒢) Unit)
    (fix : ∀ g, (a.hom g).app Unit S = S) :
    IsSplitElement (Y.f 0) (Y.h 0) S := by
  refine (isClosed_flat_locus (Y.f 0) (Y.h 0)).closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := (eventually_is_generated_subspace (𝒱 := fun n ↦ {U | IsSplitElement (Y.f n) (Y.h n) U})
    (eventually_generating_steps_compatible h) hB).exists
  set g := finitaryBasisSwap p 0 n
  have f : a.actOnFiltration2 g (Y.f n) = Y.f 0 := by rw [Y.vector_equivariant g _ (digit_basis_vector_ne_zero n)]
                                                      aesop
  have f' : a.actOnFiltration2 g (Y.h n) = Y.h 0 := by
    rw [Y.covector_equivariant g _ (coordinate_covector_is_finite n)]
    aesop
  have d := RankedSubspaceSystem.isometric_hom_rel_eq (a.hom g) (a.subspaceRank g Unit) S B
  rw [fix g] at d
  refine ⟨unitStep ((a.hom g).app Unit B), ?_, ?_⟩
  show conePairing _ (Y.f 0) + conePairing _ (Y.h 0) = 0
  rw [← f, ← f', ← rank_hom_map_const_filtration (a.hom g) (a.subspaceRank g Unit), SubspaceSystemAction.actOnFiltration2, isometric_hom_map_innerProd_eq, SubspaceSystemAction.actOnFiltration2, isometric_hom_map_innerProd_eq]
  exact RankedSubspaceSystem.compatible_of_mem_generated_closure (Y.reversed_directions_are_opposite (coordinate_covector_is_finite n) (by simp)) (Y.realization_mean_zero_and_norm (digit_basis_vector_ne_zero n))
    (fun U hU ↦ hU) (RankedSubspaceSystem.generated_subspace_mem_closure hn)
  rw [← d, ← dist_unit_step_sq_eq_valuation_dist] at hd
  nlinarith

end
section Sums
variable {M N P : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Joins the images of the unit subspaces under the respective columns of a matrix. -/
abbrev matrixColumnImageSup (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k ↦ t k i) (A i)

theorem rank_column_image_sup_map_le (c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (t : Matrix κ ι K) A :
    RankedSubspaceSystem.subspaceRank (matrixColumnImageSup t fun i ↦ c.gradedTarget Unit (A i)) ≤ RankedSubspaceSystem.subspaceRank (matrixColumnImageSup t A) := by
  rw [← c.preserves_subspace_rank κ (matrixColumnImageSup t A)]
  refine RankedSubspaceSystem.strictMono_subspace_rank.monotone (iSup_le fun i ↦ (c.map_le _ (A i)).trans ((c.gradedTarget κ).mono ?_))
  exact le_iSup (fun j ↦ SubspaceSystem.Sub.localFiltrationBoxDefect (fun k ↦ t k j) (A j)) i

theorem rank_column_image_sup_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    t (A : ι → M.Sub Unit) :
    RankedSubspaceSystem.subspaceRank (matrixColumnImageSup (t.submatrix r s) (A ∘ s)) = RankedSubspaceSystem.subspaceRank (matrixColumnImageSup t A) := by
  classical
  have hsum : matrixColumnImageSup (t.submatrix r s) (A ∘ s) = (matrixColumnImageSup t A).map (reindexMatrix K r) := by
    rw [matrixColumnImageSup, matrixColumnImageSup, RankedSubspaceSystem.matrix_map_iSup, ← s.surjective.iSup_comp]
    refine iSup_congr fun i ↦ ?_
    rw [SubspaceSystem.Sub.localFiltrationBoxDefect, SubspaceSystem.Sub.localFiltrationBoxDefect,
      SubspaceSystem.Sub.subspace_map_map_eq_mul, ScalarRestrictionCalculus.selector_mul_eq_row_reindex]
    rfl
  rw [hsum, ScalarRestrictionCalculus.rank_map_selector_equiv]

/-- Agreement of a homomorphism with the subspace map on generators extends to the generated subspaces under the rank conditions. -/
theorem app_eq_of_agree_on_generators (c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) φ
    (hφ : RankedSubspaceSystem.IsRankPreservingHom φ)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.gradedTarget Unit U) {A : M.Sub κ}
    (hA : SubspaceSystem.IsGeneratedSubspace 𝒰 κ A) : φ.app κ A = c.gradedTarget κ A := by
  induction hA with
  | gen hU => simp_all
  | bot ι => rw [SubspaceSystem.Hom.subspace_hom_app_bot, RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_image_bot]
  | inf _ _ hA hB =>
    refine (RankedSubspaceSystem.eq_of_le_of_rank_ge ?_ (by rw [hφ, c.preserves_subspace_rank])).symm
    rw [φ.subspace_hom_app_inf, hA, hB]
    exact le_inf ((c.gradedTarget _).mono inf_le_left) ((c.gradedTarget _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine RankedSubspaceSystem.eq_of_le_of_rank_ge ?_ (by rw [hφ, c.preserves_subspace_rank])
    rw [φ.subspace_hom_app_sup, hA, hB]
    exact sup_le ((c.gradedTarget _).mono le_sup_left) ((c.gradedTarget _).mono le_sup_right)
  | map t _ hA =>
    exact RankedSubspaceSystem.eq_of_le_of_rank_ge (by rw [φ.app_map_eq, hA]
                                                       exact c.map_le t _) (by rw [hφ, c.preserves_subspace_rank])
  | comap t _ hB =>
    exact (RankedSubspaceSystem.eq_of_le_of_rank_ge (by rw [φ.app_pullback_eq, hB]
                                                        exact c.le_comap t _) (by rw [hφ, c.preserves_subspace_rank])).symm

/-- A subspace map comes from a homomorphism if it preserves matrix column sum ranks on a generating family containing the top subspace. -/
theorem exists_hom_of_column_rank_eq (c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.generatedSubspaceClosure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      RankedSubspaceSystem.subspaceRank (matrixColumnImageSup t fun i ↦ c.gradedTarget Unit (A i)) = RankedSubspaceSystem.subspaceRank (matrixColumnImageSup t A)) :
    ∃ φ : M.toSubspaceSystem.Hom N.toSubspaceSystem, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.gradedTarget κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o ↦ o.elim ⊤ Subtype.val
  obtain ⟨φ, hMapOnGenerators, hφ⟩ := RankedSubspaceSystem.exists_rank_preserving_hom M N V (fun o ↦ c.gradedTarget Unit (V o)) rfl (c.image_top_eq_top Unit)
    (fun ι _ ↦ Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (RankedSubspaceSystem.generatedSubspaceClosure.mono fun u hu ↦
      RankedSubspaceSystem.generated_mem_generated_closure (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t ↦ by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i ↦ V (a (e i))) fun i ↦ by
        rcases a (e i) with _ | ⟨u, hu⟩
        exacts [top, hu]
      exact (rank_column_image_sup_reindex f e t fun i ↦ V (a i)).symm.trans
        (hl.symm.trans (rank_column_image_sup_reindex f e t fun i ↦ c.gradedTarget Unit (V (a i))))
  refine ⟨φ, fun κ _ A ↦ ContinuousValuedLattice.eq_of_eq_on_dense_nonexpansive (s := {B | SubspaceSystem.IsGeneratedSubspace 𝒰 κ B})
    (fun A ↦ (hgen κ).ge (Set.mem_univ A)) (fun A B ↦ (RankedSubspaceSystem.isometric_hom_rel_eq φ (hφ κ) A B).le)
    (ContinuousValuedLattice.dist_map_le_of_val_diff_le (c.gradedTarget κ).monotone fun A B _ ↦ by
      simp [RankedSubspaceSystem.lattice_val_eq_subspace_rank, c.preserves_subspace_rank])
    (fun B hB ↦ app_eq_of_agree_on_generators c φ hφ (fun U hU ↦ hMapOnGenerators (some ⟨U, hU⟩)) hB) A⟩

/-- Packages a finite matrix and one unit subspace for each of its columns. -/
abbrev ColumnImageRankInput (M : RankedSubspaceSystem.{0} K) := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
/-- Evaluates the rank of a matrix column image sum after applying the given subspace map. -/
def columnImageRank (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (q : ColumnImageRankInput M) :=
  RankedSubspaceSystem.subspaceRank (matrixColumnImageSup q.2.2.1 fun i ↦ d.gradedTarget Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → RankedSubspaceSystem.{0} K} {Ω} (U : RankedSystemUltralimit 𝒰 N' Ω)
theorem RankedSystemUltralimit.ultralimit_column_image_sup (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i ↦ matrixColumnImageSup t fun k ↦ A k i) = matrixColumnImageSup t fun k ↦ U.cls Unit (A k) := by
  classical
  have key (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι) :
      U.cls κ (fun i ↦ s.sup fun k ↦ B k i) = s.sup fun k ↦ U.cls κ (B k) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.cls_bot_eq_bot κ
    | insert k s _ ih => simp 
                         rw [U.ultraproduct_class_sup, ih]
  simp [← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k ↦ U.ultraproduct_class_matrix_map _ _)

end Sums

section
variable {G : Type} [Group G]

/-- A family of equivariant maps has an ultralimit realizing the limits of its rank evaluations and preserving the common opposite pairs. -/
theorem exists_equivariant_rank_ultralimit (O : EquivariantRankedObject K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → EquivariantRankedObject K G)
    (d : ∀ i, EquivariantRankMorphism O.a (O' i).a) : ∃ (Ω : EquivariantRankedObject K G) (D : EquivariantRankMorphism O.a Ω.a),
      (∀ x x', (∀ i, IsOppositeFiltration ((d i).actOnFiltration2 x) ((d i).actOnFiltration2 x')) → IsOppositeFiltration (D.actOnFiltration2 x) (D.actOnFiltration2 x')) ∧
      ∀ q, Tendsto (fun i ↦ columnImageRank (d i).toRankPreservingSubspaceMorphism q) 𝒰 (𝓝 (columnImageRank D.toRankPreservingSubspaceMorphism q)) := by
  have hBaseChangeRel := fun i ↦ (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_ranked_system_ultralimit 𝒰 (fun i ↦ (O' i).M) hBaseChangeRel
  obtain ⟨a, ha⟩ := U.exists_equivariant_group_action hBaseChangeRel (fun _ ↦ ⊤) (fun _ ↦ .of_forall fun _ ↦ Subgroup.mem_top _)
    fun i ↦ (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, hFiltrationUltralimitSpec⟩ := U.exists_ultraproduct_morphism hBaseChangeRel Set.univ univ_mem fun i _ ↦ (d i).toRankPreservingSubspaceMorphism
  have hD ι [Fintype ι] (S : O.M.Sub ι) :=
    hgr ι S _ fun _ _ ↦ rfl
  refine ⟨⟨Ω, a, U.totalValuation hBaseChangeRel⟩, ⟨D, fun g ι _ S ↦ ?_⟩, fun y y' hy ↦ ?_, fun q ↦ ?_⟩
  rw [hD, hD]
  exact ha g ι _ _ (.of_forall fun i ↦ ⟨Subgroup.mem_top g, (d i).commutes_with_action g ι S⟩)
  obtain ⟨ht, e⟩ := hFiltrationUltralimitSpec y _ fun _ _ ↦ rfl
  obtain ⟨ht', e'⟩ := hFiltrationUltralimitSpec y' _ fun _ _ ↦ rfl
  have hz := U.filtration_ultralimit_smul hBaseChangeRel 0 ht
  simp at hz
  show D.actOnFiltration2 y ⊞₂ D.actOnFiltration2 y' = 0
  rw [e, e', ← U.filtration_ultralimit_box hBaseChangeRel ht ht', ← hz]
  exact congrArg _ (funext hy)
  obtain ⟨m, n, t, A⟩ := q
  simp [columnImageRank, hD Unit]
  rw [← U.ultralimit_column_image_sup t fun k i ↦ (d i).gradedTarget Unit (A k), U.ultraproduct_class_rank]
  refine tendsto_real_ultralimit_of_bounded 𝒰 (C := m) (.of_forall fun i ↦ abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
    ENNReal.toReal_nonneg, (RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top).trans_eq ?_⟩)
  rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hBaseChangeRel]
  simp

/-- Constructs an equivariant map preserving the specified opposite pairs whose rank evaluations cannot decrease under further pair preserving maps. -/
theorem exists_rank_minimal_equivariant_map (O : EquivariantRankedObject K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, IsOppositeFiltration (x j) (x' j)) :
    ∃ (O1 : EquivariantRankedObject K G) (d : EquivariantRankMorphism O.a O1.a), (∀ j, IsOppositeFiltration (d.actOnFiltration2 (x j)) (d.actOnFiltration2 (x' j))) ∧
      ∀ (O2 : EquivariantRankedObject K G) (c : EquivariantRankMorphism O1.a O2.a),
        (∀ j, IsOppositeFiltration (c.actOnFiltration2 (d.actOnFiltration2 (x j))) (c.actOnFiltration2 (d.actOnFiltration2 (x' j)))) →
        columnImageRank (d.trans c).toRankPreservingSubspaceMorphism = columnImageRank d.toRankPreservingSubspaceMorphism := by
  let S : Set (ColumnImageRankInput O.M → ℝ) := {f | ∃ (O1 : EquivariantRankedObject K G) (d : EquivariantRankMorphism O.a O1.a),
    (∀ j, IsOppositeFiltration (d.actOnFiltration2 (x j)) (d.actOnFiltration2 (x' j))) ∧ columnImageRank d.toRankPreservingSubspaceMorphism = f}
  obtain ⟨_, -, ⟨O1, d, hd, rfl⟩, minimal⟩ := zorn_ge_nonempty₀ S (fun chain hchain hdir y hy ↦ by
    choose O' d hd eq using fun z : chain ↦ hchain z.2
    have : Nonempty chain := by aesop
    have : IsCodirectedOrder chain := ⟨hdir.directedOn.directed_val⟩
    obtain ⟨Ω, D, opp, lim⟩ := exists_equivariant_rank_ultralimit O (Ultrafilter.of atBot) O' d
    refine ⟨_, ⟨Ω, D, fun j ↦ opp _ _ fun z ↦ hd z j, rfl⟩, fun z hz q ↦ le_of_tendsto (lim q) ?_⟩
    exact mem_of_superset (Ultrafilter.of_le atBot (eventually_le_atBot (⟨z, hz⟩ : chain)))
      fun w hw ↦ (eq w).trans_le hw q)
    _ ⟨O, (EquivariantRankEmbedding.reductionChain_refl O.a).inducedRankedMorphism, h, rfl⟩
  refine ⟨O1, d, hd, fun O2 c hc ↦ ?_⟩
  have hle : columnImageRank (d.trans c).toRankPreservingSubspaceMorphism ≤ columnImageRank d.toRankPreservingSubspaceMorphism := fun q ↦
    rank_column_image_sup_map_le c.toRankPreservingSubspaceMorphism q.2.2.1 fun i ↦ d.gradedTarget Unit (q.2.2.2 i)
  exact hle.antisymm (minimal ⟨O2, d.trans c, hc, rfl⟩ hle)

end

section
open ProjectiveDigitRealization
variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {a₂ : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- Realizes a pairwise compatible family in a generated system with a central action after an equivariant extension. -/
theorem exists_central_generated_extension (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) {ι : Type} (𝒢 : ι → ProjectiveDigitRealization O.a)
    (h : ∀ i k, AreCompatibleRealizations (𝒢 i) (𝒢 k)) :
    ∃ (O₁ generatedSystem : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O₁.a) (j : EquivariantRankEmbedding generatedSystem.a O₁.a) (generatedFamily : ι → ProjectiveDigitRealization generatedSystem.a),
      IsCentralComplementPair generatedSystem.a ∧ ∀ i, d.RelatesRealizations (𝒢 i) ((generatedFamily i).mapAlongEmbedding j) := by
  obtain ⟨O₁, d, hd, hMinimizerCondition⟩ := exists_rank_minimal_equivariant_map O (fun i ↦ (𝒢 i).f 0) (fun i ↦ (𝒢 i).h 0)
    fun i ↦ (𝒢 i).opposite_pairs
  let mappedConfigurations := fun i ↦ (𝒢 i).map d (hd i)
  obtain ⟨generatedSystem, j, generatedFamily, heqv, hExtensionProperty, hgen⟩ := exists_generated_configuration_system O₁ mappedConfigurations
  refine ⟨O₁, generatedSystem, d, j, generatedFamily, fun u hu ↦ ?_, heqv⟩
  have hc k i : AreCompatibleRealizations (mappedConfigurations k) (mappedConfigurations i) := by
    obtain ⟨h1, h2, h3, h4⟩ := h k i
    exact ⟨(map_parallel_and_pairing_eq _ (hd i) h1).1, (map_parallel_and_pairing_eq _ (hd i) h2).1, (map_parallel_and_pairing_eq _ (hd i) h3).1,
      (map_parallel_and_pairing_eq _ (hd i) h4).1⟩
  have hV g : O₁.a.actOnFiltration2 g (j.actOnFiltration2 u) = j.actOnFiltration2 u := by rw [← j.filtration_map_commutes_with_action, hu]
  obtain ⟨O', c, V', hExtensionPairCondition, -⟩ := exists_equivariant_opposite_extension O₁ (j.actOnFiltration2 u) hV
  obtain ⟨φ, hφ⟩ := exists_hom_of_column_rank_eq (j.inducedRankedMorphism.trans c).toRankPreservingSubspaceMorphism
    (𝒰 := {S | ∃ B, d.gradedTarget Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.image_top_eq_top, SubspaceSystem.Hom.subspace_hom_app_top]⟩
    (fun κ _ ↦ Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (RankedSubspaceSystem.generated_subspace_closure_mono
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA ↦ by
      choose B hB using hA
      have e : RankedSubspaceSystem.subspaceRank (matrixColumnImageSup t fun i ↦ c.gradedTarget Unit (d.gradedTarget Unit (B i))) =
        RankedSubspaceSystem.subspaceRank (matrixColumnImageSup t fun i ↦ d.gradedTarget Unit (B i)) := congrFun (hMinimizerCondition O' c fun i ↦ (reduction_preserves_compatible_opposites hExtensionPairCondition (hd i) fun t ↦ fixed_generated_step_compatible
    (fun k ↦ hc k i) (hExtensionProperty (u.step t)) fun g ↦ congrArg (step · t) (hV g)).1) ⟨m, n, t, B⟩
      simp [hB] at e
      refine e.trans ?_
      rw [← j.subspaceRank, matrixColumnImageSup, RankedSubspaceSystem.IsRankPreservingHom.rank_preserving_hom_app_iSup j.subspaceRank]
      simp [SubspaceSystem.Hom.subspace_hom_app_vector_image]
  have hl : RankedSubspaceSystem.IsRankPreservingHom φ := fun ι _ A ↦ by rw [hφ]
                                                                         exact (j.inducedRankedMorphism.trans c).preserves_subspace_rank ι A
  have e x : RankedSubspaceSystem.mapFiltration φ (hl Unit) x = c.actOnFiltration2 (j.actOnFiltration2 x) := ValuedFiltration.ext (funext fun _ ↦ hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x ↦ ?_⟩ <;> simp only [e]
  exacts [hExtensionPairCondition.opposite_pairs, hExtensionPairCondition.pairwise_split _]

set_option linter.unusedVariables false in
theorem ApproximateProjectiveFiltration.residual_inner_prod_swapped_dual_le (hM : M.totalValuation = 1) (hc : IsCentralComplementPair a) {X : ProjectiveDigitRealization a} {ε ε' : ℝ} (Φ : ApproximateProjectiveFiltration X ε)
    (hΦ : Φ.IsEndomorphismStable ε) (Ψ : ApproximateProjectiveFiltration X.dual_isDominated ε') :
    conePairing Φ.adjustedBasisAverage (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage) ≤ ε * radialNorm Ψ.adjustedBasisAverage := by
  have hw g : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) Ψ.adjustedBasisAverage = Ψ.adjustedBasisAverage := by
    have hΨ := Ψ.shifted_action_fixes_adjusted_average (matrixDefectLogSum p g)
    rwa [SubspaceSystemAction.filtration_action_comp, transpose_reindex_finitary, contragredient_transpose_involutive] at hΨ
  have hε := (abs_nonneg _).trans Φ.norm
  have key (u : M.F) (hu : ∀ g, a.actOnFiltration2 g u = u) : conePairing Φ.adjustedBasisAverage u ≤ ε * radialNorm u := by
    obtain ⟨N, φ, h, v, o, split⟩ := hc u hu
    have hF : ∀ v ≠ 0, conePairing (X.F v) u = conePairing (X.f 0) u := fun v hv ↦ by
      obtain ⟨g, rfl⟩ := exists_renaming_weightedCopies_move hv
      rw [← X.vector_equivariant g _ (digit_basis_vector_ne_zero 0), SubspaceSystemAction.inner_prod_act_fixed hu]
    have hX := pairing_lower_bound_nonpos_of_growth (ξ := u)
      (fun n ↦ (X.reindexed_basis_sum_norm_sq (Function.Embedding.refl ℕ) n).2.le) fun i ↦ by
        change _ ≤ conePairing (X.h i) u
        rw [← Equiv.swap_apply_left 0 i, ← ProjectivePlaneEnergy.act_swap_dual_filtration, SubspaceSystemAction.inner_prod_act_fixed hu]
    have st := hΦ N φ h v _ o.symm (fun x ↦ (split x).symm)
    simp [fun x ↦ o.pairing_opposite_eq_neg (split x), (opposite_box_norm_pairing_dist o).1,
   rank_hom_filtration_norm, isometric_hom_map_innerProd_eq, Finset.sum_neg_distrib] at st
    have hsum : ∑ s, conePairing (X.F (projectiveDigitVector s)) u ≤ 0 :=
      Finset.sum_nonpos fun s _ ↦ (hF _ (projective_vector_ne_zero s)).trans_le (pairing_lower_bound_nonpos_of_growth (fun n ↦ (X.reindexed_basis_sum_norm_sq (Function.Embedding.refl ℕ) n).1.le)
      fun i ↦ (hF _ (digit_basis_vector_ne_zero _)).ge)
    have hm m : conePairing (Φ.H (e p m)) u ≤ ε * radialNorm u := by
      rw [inner_prod_line_eq_of_fixed Φ (fun g ↦ hu _) (digit_basis_vector_ne_zero m)]
      linarith
    have hb : conePairing Φ.b u ≤ ε * radialNorm u :=
      Φ.is_convergent_basis_average.sequence_center_mem_of_eventually_mem (C := {x | conePairing x u ≤ ε * radialNorm u})
        ⟨isClosed_le (by unfold conePairing radialNorm
                         fun_prop) continuous_const, fun x hx y hy s hs ↦ by
          rw [geodesic_interpolate_eq_box x y hs]
          refine (hc.inner_prod_conv_le_add_of_fixed hu _ _).trans ?_
          rw [cone_pairing_smul_left, cone_pairing_smul_left, Real.coe_toNNReal _ (by simp_all),
            Real.coe_toNNReal _ hs.1]
          nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1],
          ⟨0, by simpa using mul_nonneg hε (radial_norm_nonneg u)⟩⟩ (Eventually.of_forall hm)
    refine (hc.inner_prod_conv_le_add_of_fixed hu _ _).trans ?_
    rw [cone_pairing_smul_left]
    nlinarith
  refine le_trans ?_ ((key _ (by
      intro g
      refine (swap_orbit_is_admissible hw).sequence_center_fixed_of_tail_fixed (isometry_rank_hom_filtration_map _ _) ?_
      filter_upwards [g.2, finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors g] with n h1 h2
      exact act_swap_image_eq_swap_target hw h1 h2)).trans
      (mul_le_mul_of_nonneg_left ((swap_orbit_is_admissible hw).sequence_center_norm_le.trans
        (rank_hom_filtration_norm _ _ _).le) hε))
  rw [cone_pairing_comm, cone_pairing_comm Φ.adjustedBasisAverage]
  refine (swap_orbit_is_admissible hw).le_pairing_sequence_center (eventually_atTop.2 ⟨1, fun n hn ↦ le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let g := finitaryBasisSwap p 0 k
  let r := reindexFinitaryAutomorphism p succIndexEmbedding g
  rw [← inner_group_act_eq a r (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage) Φ.adjustedBasisAverage, Φ.shifted_action_fixes_adjusted_average g,
    act_swap_image_eq_swap_target hw (g := r) (n := k + 1) (by simp [r, g, reindex_finitary_swap])
      (by simp [r, g, reindex_finitary_swap])]

end
end Shukta.DigitFiltrations
end
end
end
