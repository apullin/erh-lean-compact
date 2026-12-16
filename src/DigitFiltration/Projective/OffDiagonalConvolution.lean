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
theorem onePoint_zero_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := nofun
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := by simp
theorem onePoint_infty_ne_one : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := nofun
theorem standard_line_zero_eq_basis : projectiveDigitVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveDigitVector]
theorem projective_vector_one : projectiveDigitVector ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by simp [projectiveDigitVector]
theorem projective_functional_one : projectiveDigitCovector ((1 : ZMod p) : OnePoint (ZMod p)) = coordinateCovector p 0 - coordinateCovector p 1 := by
  simp [projectiveDigitCovector]
theorem dual_projective_zero_eq_second (X : ProjectiveDigitRealization a) :
    X.H (projectiveDigitCovector ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  simpa [projectiveDigitCovector] using covector_smul_invariant X (-1) _
/-- A single group element sends three distinct projective directions to any other three distinct directions in every configuration. -/
theorem exists_act_projective_triple {s t u s' t' u'} (h₁ : s ≠ t) (h₂ : s ≠ u)
    (h₃ : t ≠ u) (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : finitaryDigitAutomorphisms p, ∀ X : ProjectiveDigitRealization a,
      a.actOnFiltration2 g (X.projectivePointFiltration s) = X.projectivePointFiltration s' ∧ a.actOnFiltration2 g (X.projectivePointFiltration t) = X.projectivePointFiltration t' ∧
        a.actOnFiltration2 g (X.projectivePointFiltration u) = X.projectivePointFiltration u' := by
  rcases finitaryDigitAutomorphisms.exists_finitary_projective_triple_map h₁ h₂ h₃ h₁' h₂' h₃' with ⟨g, -, π, rfl, rfl, rfl, -, -, hg⟩
  choose a q hq f using hg
  choose r hr e using a
  use g
  simp_all [↓act_projective_midpoint_eq, vector_smul_invariant, covector_smul_invariant, projectivePointFiltration]
theorem filtration_action_convolution g x y : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y := by
  apply map_filtration_convolution
theorem action_preserves_filtration_pairing g x y : conePairing (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = conePairing x y := by apply isometric_hom_map_innerProd_eq

theorem inner_prod_projective_lines_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration t) = -basisVectorPairing X Y / 2 := by
  classical simp [h.projective_pairing_eq_if, hst]
theorem line_compatible_with_first_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : FlatLocus (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration s) := by
  classical simp [FlatLocus, h.projective_pairing_eq_if, hst, neg_div]
theorem line_compatible_with_second_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : FlatLocus (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration t) :=
  (line_compatible_with_first_of_ne h hst.symm).symm
/-- States that for each fixed first projective direction, the convolution is constant over the other directions. -/
def IsOffDiagonalConvConstant (Z X : ProjectiveDigitRealization a) :=
  ∀ s t u, s ≠ t → s ≠ u → Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration u
/-- A bound on the negative pairing with the third line forces equality of the corresponding off diagonal convolutions. -/
theorem off_diagonal_conv_eq_of_pairing_le (h : AreCompatibleRealizations Z X) {s t u} (hst : s ≠ t) (hThirdDirectionNe : s ≠ u)
    (hN : -conePairing (X.projectivePointFiltration u) (Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t) ≤ (basisVectorPairing Z X - basisVectorPairing X X) / 2) :
    Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t = Z.projectivePointFiltration s ⊞₂ X.projectivePointFiltration u := by
  have o := projective_point_filtrations_opposite X hst.symm
  have l := (h.point_filtrations_mem_parallel_set hst.symm).2
  have k := projective_point_filtrations_opposite X hThirdDirectionNe
  nth_rw 2 [← o.box_box_opposite_cancel l]
  symm
  apply k.box_box_opposite_cancel
  apply k.mem_parallel_set_of_pairing_add_nonneg
  rw [cone_pairing_comm] at *
  rw [o.pairing_sum_le_pairing_box l o.is_split_along_opposite_right, cone_pairing_comm, h.inner_midpoint_eq_half_of_compatible, inner_prod_projective_lines_of_ne X.realizations_compatible_self hst]
  linarith
theorem IsOffDiagonalConvConstant.dual_isDominated (h : IsOffDiagonalConvConstant Z X) : IsOffDiagonalConvConstant Z.dual_isDominated X.dual_isDominated := fun s t u x y ↦ by
  cases @exists_gl_dual_projective_point K _ p _
  simp_all
  apply h
  simpa
  simpa
end Shukta.DigitFiltrations.ProjectiveComparison
