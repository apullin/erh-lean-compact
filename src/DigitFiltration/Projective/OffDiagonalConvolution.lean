module

public import Ultraproduct.EquivariantExtensions
public import PolynomialFiltration.GeneratedPairings

/-! Uses projective triple transitivity and negative pairing bounds to identify off-diagonal convolutions. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveComparison
open MetricCone CompleteCAT0Space ProjectiveDigitRealization
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {X Y Z : ProjectiveDigitRealization a}

theorem onePoint_zero_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) :=
  fun h ↦ zero_ne_one (OnePoint.coe_injective h)
theorem onePoint_infty_ne_one : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
  (OnePoint.coe_ne_infty _).symm
theorem standard_line_zero_eq_basis : projectiveDigitVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveDigitVector]
theorem projective_vector_one : projectiveDigitVector ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by simp [projectiveDigitVector]
theorem projective_functional_one : projectiveDigitCovector ((1 : ZMod p) : OnePoint (ZMod p)) = coordinateCovector p 0 - coordinateCovector p 1 := by
  simp [projectiveDigitCovector]
theorem dual_projective_zero_eq_second (X : ProjectiveDigitRealization a) :
    X.H (projectiveDigitCovector ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  have hzero : projectiveDigitCovector ((0 : ZMod p) : OnePoint (ZMod p)) =
      (-1 : ZMod p) • coordinateCovector p 1 := by
    apply LinearMap.ext
    intro v
    change (0 : ZMod p) * coordinateCovector p 0 v - coordinateCovector p 1 v =
      (-1 : ZMod p) * coordinateCovector p 1 v
    rw [zero_mul, zero_sub, neg_mul, one_mul]
  rw [hzero]
  exact X.covector_smul_invariant (-1) (coordinateCovector p 1) (neg_ne_zero.2 one_ne_zero)
/-- A single group element sends three distinct projective directions to any other three distinct directions in every configuration. -/
theorem exists_act_projective_triple {s t u s' t' u'} (h₁ : s ≠ t) (h₂ : s ≠ u)
    (h₃ : t ≠ u) (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : finitaryDigitAutomorphisms p, ∀ X : ProjectiveDigitRealization a,
      a.actOnFiltration2 g (X.projectivePointFiltration s) = X.projectivePointFiltration s' ∧ a.actOnFiltration2 g (X.projectivePointFiltration t) = X.projectivePointFiltration t' ∧
        a.actOnFiltration2 g (X.projectivePointFiltration u) = X.projectivePointFiltration u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_projective_triple_map h₁ h₂ h₃ h₁' h₂' h₃'
  have mv : ∀ (X : ProjectiveDigitRealization a) c, a.actOnFiltration2 g (X.projectivePointFiltration c) = X.projectivePointFiltration (π c) := fun X c ↦ by
    obtain ⟨⟨r, hr, statusFlagWeight⟩, r', hr', hφ⟩ := hg c
    rw [X.act_projective_midpoint_eq, statusFlagWeight, hφ, X.vector_smul_invariant r _ hr, X.covector_smul_invariant r' _ hr', projectivePointFiltration]
  exact ⟨g, fun X ↦ ⟨by rw [mv, hs], by rw [mv, ht], by rw [mv, hu]⟩⟩
theorem filtration_action_convolution g x y : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y :=
  map_filtration_convolution _ _ x y
theorem action_preserves_filtration_pairing g x y : conePairing (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = conePairing x y := isometric_hom_map_innerProd_eq _ _ x y

theorem inner_prod_projective_lines_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration t) = -basisVectorPairing X Y / 2 := by
  classical
  simp [h.projective_pairing_eq_if, hst]
theorem line_compatible_with_first_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : FlatLocus (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration s) :=
  (Y.projective_point_filtrations_opposite hst).is_split_along_iff_flat_locus.1 (h.point_filtrations_mem_parallel_set hst).1
theorem line_compatible_with_second_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : FlatLocus (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration t) :=
  (Y.projective_point_filtrations_opposite hst).is_split_along_iff_flat_locus.1 (h.point_filtrations_mem_parallel_set hst).2
theorem line_conv_other_conv_same_eq_self (h : AreCompatibleRealizations Z X) {s t} (hst : s ≠ t) :
    Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t ⊞₂ X.projectivePointFiltration s = Z.projectivePointFiltration s :=
  FlatLocus.box_cancel_opposite_translation (X.projective_point_filtrations_opposite hst.symm) (line_compatible_with_second_of_ne h hst.symm)
theorem inner_prod_off_diagonal_conv_same (h : AreCompatibleRealizations Z X) {s t} (hst : s ≠ t) :
    conePairing (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t) (X.projectivePointFiltration s) = (basisVectorPairing Z X - basisVectorPairing X X) / 2 := by
  rw [cone_pairing_comm, FlatLocus.pairing_sum_le_pairing_box (X.projective_point_filtrations_opposite hst.symm) (line_compatible_with_second_of_ne h hst.symm)
    (mem_flat_locus_of_box_eq_zero (X.projective_point_filtrations_opposite hst)).symm, cone_pairing_comm (X.projectivePointFiltration s) (Z.projectivePointFiltration s), h.inner_midpoint_eq_half_of_compatible,
    inner_prod_projective_lines_of_ne X.realizations_compatible_self hst]
  ring
/-- States that for each fixed first projective direction, the convolution is constant over the other directions. -/
def IsOffDiagonalConvConstant (Z X : ProjectiveDigitRealization a) :=
  ∀ s t u, s ≠ t → s ≠ u → Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration u
/-- A bound on the negative pairing with the third line forces equality of the corresponding off diagonal convolutions. -/
theorem off_diagonal_conv_eq_of_pairing_le (h : AreCompatibleRealizations Z X) {s t u} (hst : s ≠ t) (hThirdDirectionNe : s ≠ u)
    (hN : -conePairing (X.projectivePointFiltration u) (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t) ≤ (basisVectorPairing Z X - basisVectorPairing X X) / 2) :
    Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration u := by
  have hp : FlatLocus (X.projectivePointFiltration s) (X.projectivePointFiltration u) (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t) := show _ + _ = 0 by
    linarith [pairing_sum_nonpos_of_box_eq_zero (X.projective_point_filtrations_opposite hThirdDirectionNe) (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t), inner_prod_off_diagonal_conv_same h hst,
      cone_pairing_comm (X.projectivePointFiltration u) (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t)]
  rw [← FlatLocus.box_cancel_opposite_translation (X.projective_point_filtrations_opposite hThirdDirectionNe) hp, line_conv_other_conv_same_eq_self h hst]
theorem IsOffDiagonalConvConstant.dual_isDominated (h : IsOffDiagonalConvConstant Z X) : IsOffDiagonalConvConstant Z.dual_isDominated X.dual_isDominated := fun s t u hst hThirdDirectionNe ↦ by
  obtain ⟨γ, hγ⟩ := exists_gl_dual_projective_point (K := K) (p := p)
  simpa only [hγ] using h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne hThirdDirectionNe)
end Shukta.DigitFiltrations.ProjectiveComparison
