module

public import DigitFiltration.Probability.StabilizerGeometry
import Ultraproduct.RankedSystems
import PolynomialFiltration.GeneratedPairings
public import RankedSubspace.FilteredSymmetries
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Probability.FreshBlockSampling

/-! Develops common-ray distances and product geometry for orthogonal convolution cones and relates finite linear basis changes to digit renamings. -/

section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- The infimum of the distances obtained by convolving both filtrations with the same nonnegative multiple of a fixed direction. -/
def commonRayDistance (Ξ x y : M.F) := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)

def IsReductionCompatible (Ξ x y : M.F) := commonRayDistance Ξ x y = 0

/-- Pushes the joint slope law forward by subtraction of the second slope from the first. -/
def slopeGapLaw (x y : M.F) := (ValuedFiltration.jointSlopeMeasure x y).map fun q ↦ q.1 - q.2

private lemma pairing_box_smul_self (V x : M.F) (s : ℝ≥0) : conePairing V (x ⊞₂ s • V) = conePairing V x + s * radialNorm V ^ 2 := by
  have e := congrArg (fun z ↦ radialNorm z ^ 2) (ValuedFiltration.convolution_smul_same_add x V s 1)
  simp only [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, mul_pow] at e
  push_cast at e
  nlinarith [cone_pairing_comm V x, cone_pairing_comm V (x ⊞₂ s • V)]

private lemma pairing_box_smul_same_filtration (x x' : M.F) (a c : ℝ≥0) :
    conePairing x' (a • x ⊞₂ c • x) = conePairing x' (a • x) + conePairing x' (c • x) := by
  rw [smul_box_smul_same, cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_smul_right]; push_cast; ring

open ValuedFiltration in
private lemma transport_preserves_dist_and_pairing {Ξ oppositeFiltration : M.F} (hOppositeFiltrations : IsOppositeFiltration Ξ oppositeFiltration) {N} {d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N}
    {V : N.F} (gradedTarget : RankedSubspaceSystem.IsAsymptoticFiltrationModel d Ξ V) {y y' : M.F} (hy : IsSplitAlongFiltration Ξ oppositeFiltration y)
    (hy' : IsSplitAlongFiltration Ξ oppositeFiltration y') :
    dist (d.actOnFiltration2 y) (d.actOnFiltration2 y') = dist y y' ∧ conePairing (d.actOnFiltration2 y) (d.actOnFiltration2 y') = conePairing y y' := by
  have hr := gradedTarget.model_dist_eq_of_pairing_add (hOppositeFiltrations.pairing_box_eq_add_of_flat_locus hy hy')
  refine ⟨hr, ?_⟩
  have h1 := dist_sq_eq_norm_sq_sub_pairing (d.actOnFiltration2 y) (d.actOnFiltration2 y')
  have h2 := dist_sq_eq_norm_sq_sub_pairing y y'
  rw [d.morphism_filtration_norm, d.morphism_filtration_norm, hr] at h1
  linarith

private lemma pairing_right_ray_shift_of_additive {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    conePairing u (u' ⊞₂ t • V) = conePairing u u' + t * conePairing u V := by
  have ht : conePairing (t • V) (u ⊞₂ u') = conePairing (t • V) u + conePairing (t • V) u' := by simp [cone_pairing_smul_left, h]; ring
  have hd := OrthogonalFiltrationGeometry.quad_dist_sq_ge_of_midpoint_eq
    (by rw [OrthogonalFiltrationGeometry.mid_box_eq_of_pairing_additive ht]; exact dist_left_box_eq_radial_norm _ _)
    (by rw [dist_comm]; exact dist_left_box_eq_radial_norm u' (t • V)) (dist_left_box_eq_radial_norm u (t • V))
  rw [dist_sq_eq_norm_sq_sub_pairing u u', dist_sq_eq_norm_sq_sub_pairing u (u' ⊞₂ t • V), dist_sq_eq_norm_sq_sub_pairing u' (u ⊞₂ t • V),
    radial_norm_sq_box, radial_norm_sq_box] at hd
  linarith [pairing_sum_le_pairing_box u u' (t • V), pairing_sum_le_pairing_box u' u (t • V), cone_pairing_comm u' u, cone_pairing_smul_right t u V]

private lemma box_assoc_ray_shift_of_pairing_add {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : conePairing u (u' ⊞₂ t • V) = conePairing u u' + conePairing u (t • V) := by
    rw [pairing_right_ray_shift_of_additive h t, cone_pairing_smul_right]
  have hT : conePairing (u ⊞₂ u') (t • V) = conePairing u (t • V) + conePairing u' (t • V) := by
    rw [cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_comm _ V, h, cone_pairing_comm V u, cone_pairing_comm V u']
    ring
  have n1 := radial_norm_sq_box (u ⊞₂ u') (t • V)
  have hIntermediateEstimate := radial_norm_sq_box u (u' ⊞₂ t • V)
  have hw : radialNorm ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = radialNorm (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [radial_norm_sq_box u u', radial_norm_sq_box u' (t • V)]
  refine eq_box_of_norm_and_pairing_bounds ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [pairing_sum_le_pairing_box u (u ⊞₂ u') (t • V), pairing_sum_le_pairing_box u u u', pairing_sum_le_pairing_box (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    pairing_sum_le_pairing_box (u' ⊞₂ t • V) u u', pairing_sum_le_pairing_box u' u' (t • V), pairing_sum_le_pairing_box (t • V) u' (t • V), cone_pairing_self u,
    cone_pairing_comm ((u ⊞₂ u') ⊞₂ t • V) u, cone_pairing_comm ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    cone_pairing_comm (u' ⊞₂ t • V) u, cone_pairing_comm (u' ⊞₂ t • V) u', cone_pairing_comm (u' ⊞₂ t • V) (t • V),
    cone_pairing_comm (t • V) u', cone_pairing_self u', cone_pairing_self (t • V), radial_norm_sq_box u u', radial_norm_sq_box u' (t • V)]

private lemma pairing_additive_after_common_ray_shift {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    conePairing V (u ⊞₂ (u' ⊞₂ t • V)) = conePairing V u + conePairing V (u' ⊞₂ t • V) := by
  rw [← box_assoc_ray_shift_of_pairing_add h t, pairing_box_smul_self, pairing_box_smul_self, h]; ring

private lemma box_two_ray_shifts_eq {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : conePairing V (u' ⊞₂ u) = conePairing V u' + conePairing V u := by rw [cone_box_comm, h, add_comm]
  have h'' : conePairing V ((u ⊞₂ s • V) ⊞₂ u') = conePairing V (u ⊞₂ s • V) + conePairing V u' := by
    rw [cone_box_comm, add_comm]; exact pairing_additive_after_common_ray_shift h' s
  rw [← box_assoc_ray_shift_of_pairing_add h'' t, cone_box_comm (u ⊞₂ s • V) u', ← box_assoc_ray_shift_of_pairing_add h' s,
    cone_box_comm u' u, ValuedFiltration.convolution_smul_same_add]

private lemma pairing_two_ray_shifts_formula {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    conePairing (u ⊞₂ s • V) (u' ⊞₂ t • V) = conePairing u u' + t * conePairing u V + s * conePairing u' V + s * t * radialNorm V ^ 2 := by
  have hy : conePairing V ((u' ⊞₂ t • V) ⊞₂ u) = conePairing V (u' ⊞₂ t • V) + conePairing V u := by
    rw [cone_box_comm, add_comm, pairing_additive_after_common_ray_shift h]
  rw [cone_pairing_comm, pairing_right_ray_shift_of_additive hy s, cone_pairing_comm _ u, pairing_right_ray_shift_of_additive h t,
    cone_pairing_comm (u' ⊞₂ t • V) V, pairing_box_smul_self V u' t, cone_pairing_comm V u']
  ring

private lemma box_two_generator_combinations (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [box_two_ray_shifts_eq (pairing_box_smul_same_filtration x x' a c), smul_box_smul_same]

private lemma pairing_box_two_smul_formula (x x' : M.F) (a b c d : ℝ≥0) : conePairing (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * radialNorm x ^ 2 + (a * d + b * c) * conePairing x x' + b * d * radialNorm x' ^ 2 := by
  rw [pairing_two_ray_shifts_formula (pairing_box_smul_same_filtration x x' a c), cone_pairing_smul_smul, cone_pairing_smul_left, cone_pairing_smul_left, cone_pairing_self]; ring

theorem model_dist_eq_of_pairing_add (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add h t

theorem box_ray_shifts_of_pairing_additive (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := box_two_ray_shifts_eq h s t

open ValuedFiltration in
theorem slope_gap_law_box_of_pairing_additive (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    slopeGapLaw (u ⊞₂ V) (u' ⊞₂ V) = slopeGapLaw u u' := by
  obtain ⟨N, d, V', hg⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M V
  have key {x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
      jointSlopeMeasure (d.actOnFiltration2 x) (d.actOnFiltration2 y) = jointSlopeMeasure x y := by
    refine joint_slope_measure_map_of_pairing_le _ _ _ (le_of_eq ?_)
    change conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) = conePairing x y
    simp only [conePairing, RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_norm, hg.model_dist_eq_of_pairing_add e]
  have e2 : conePairing V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      conePairing V (u ⊞₂ (1 : ℝ≥0) • V) + conePairing V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [box_two_ray_shifts_eq h, pairing_box_smul_self, pairing_box_smul_self,
      pairing_box_smul_self, h]; push_cast; ring
  unfold slopeGapLaw
  rw [← one_smul ℝ≥0 V, ← key e2, hg.model_map_convolution_direction, hg.model_map_convolution_direction, one_smul,
    OrthogonalFiltrationGeometry.gap_law_box_common_summand hg.opposite_pairs (hg.pairwise_split u) (hg.pairwise_split u'), key h]

theorem box_ray_shift_add (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  ValuedFiltration.convolution_smul_same_add x V s t

open OrthogonalFiltrationGeometry in
/-- Convolution from orthogonal cones has the product squared distance and pairing, and respects componentwise convolution. -/
theorem orthogonal_cone_box_product_formulas {𝒦 otherCone : Set M.F} (hCone : IsBoxCone 𝒦) (hOtherCone : IsBoxCone otherCone)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ otherCone, conePairing x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨dist_sq_box_eq_of_orthogonal_cones hCone hOtherCone h hx hx' hy hy', pairing_box_eq_of_orthogonal_cones hCone hOtherCone h hx hx' hy hy',
    box_interchange_of_orthogonal_cones hCone hOtherCone h hx hx' hy hy'⟩

theorem two_generator_cone_is_additive (x x' : M.F) : IsFlatSubcone {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [box_zero_right]⟩,
    fun c _ ⟨a, b, h⟩ ↦ ⟨c * a, c * b, by rw [h, smul_box_distrib, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ ↦ ⟨a + c, b + d, by rw [h, h', box_two_generator_combinations]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [box_two_generator_combinations, pairing_box_two_smul_formula, pairing_box_two_smul_formula, pairing_box_two_smul_formula]; push_cast; ring

theorem pairing_zero_on_two_generator_cone {u x x' : M.F} (h : conePairing u x = 0) (h' : conePairing u x' = 0)
    (h'' : conePairing u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : conePairing u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ conePairing u (c • x ⊞₂ d • x') :=
    (by simp [cone_pairing_smul_right, h, h'] : (0 : ℝ) = _).trans_le (pairing_sum_le_pairing_box u _ _)
  have e := box_two_generator_combinations x x' a b b a
  rw [add_comm b a, ← smul_box_distrib] at e
  have up := pairing_sum_le_pairing_box u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, cone_pairing_smul_right] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem ray_dist_eq_transport_dist {N} {d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {Ξ : M.F} {oppositeFiltration}
    (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel d Ξ oppositeFiltration) x y : commonRayDistance Ξ x y = dist (d.actOnFiltration2 x) (d.actOnFiltration2 y) := by
  rw [h.model_dist_eq_iInf_convolution_dist]; rfl

private theorem ray_dist_le_common_shift_dist (Ξ x y : M.F) (t : ℝ≥0) :
    commonRayDistance Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

/-- The distance after convolving both filtrations along a common ray converges to its infimum. -/
theorem tendsto_common_ray_shift_dist (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 ↦ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (commonRayDistance Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_dist_box_smul_common Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem ray_dist_nonneg (Ξ x y : M.F) : 0 ≤ commonRayDistance Ξ x y := Real.iInf_nonneg fun _ ↦ dist_nonneg

theorem ray_dist_le_dist (Ξ x y : M.F) : commonRayDistance Ξ x y ≤ dist x y := by
  simpa [zero_smul', box_zero_right] using ray_dist_le_common_shift_dist Ξ x y 0

theorem ray_dist_comm (Ξ x y : M.F) : commonRayDistance Ξ x y = commonRayDistance Ξ y x := by simp only [commonRayDistance, dist_comm]

theorem ray_dist_triangle (Ξ x y z : M.F) : commonRayDistance Ξ x z ≤ commonRayDistance Ξ x y + commonRayDistance Ξ y z := by
  obtain ⟨_, _, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simpa only [ray_dist_eq_transport_dist g] using dist_triangle _ _ _

theorem ray_dist_smul (Ξ x y : M.F) (c : ℝ≥0) : commonRayDistance Ξ (c • x) (c • y) = c * commonRayDistance Ξ x y := by
  obtain ⟨_, d, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simp only [ray_dist_eq_transport_dist g, d.filtration_morphism_smul, dist_smul_eq_mul_dist]

theorem ray_equiv_of_common_shift_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : IsReductionCompatible Ξ x y :=
  le_antisymm (by simpa [h] using ray_dist_le_common_shift_dist Ξ x y t) (ray_dist_nonneg Ξ x y)

theorem IsReductionCompatible.slopeMeasure {Ξ x y : M.F} (h : IsReductionCompatible Ξ x y) :
    x.slopeMeasure = y.slopeMeasure ∧ radialNorm x = radialNorm y ∧ conePairing Ξ x = conePairing Ξ y := by
  obtain ⟨N, d, oppositeFiltration, hg⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  have hFiltrationUltralimitSpec := dist_eq_zero.mp ((ray_dist_eq_transport_dist hg x y).symm.trans h)
  refine ⟨by rw [← d.morphism_filtration_slope_measure x, ← d.morphism_filtration_slope_measure y, hFiltrationUltralimitSpec],
    by rw [← d.morphism_filtration_norm x, ← d.morphism_filtration_norm y, hFiltrationUltralimitSpec], ?_⟩
  rw [cone_pairing_comm, ← hg.cone_pairing_eq_joint_moment x, hFiltrationUltralimitSpec, hg.cone_pairing_eq_joint_moment y, cone_pairing_comm]

theorem ray_equiv_zero_iff_eq {x y : M.F} : IsReductionCompatible 0 x y ↔ x = y := by
  simp only [IsReductionCompatible, commonRayDistance, smul_cone_origin, box_zero_right, ciInf_const, dist_eq_zero]

section IsWeightStable

variable {Ξ oppositeFiltration : M.F} (hOppositeFiltrations : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration)

include hOppositeFiltrations

theorem ray_dist_eq_dist_of_compatible {y y' : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) (hy' : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y') :
    commonRayDistance Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, gradedTarget⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  exact (ray_dist_eq_transport_dist gradedTarget y y').trans (transport_preserves_dist_and_pairing hOppositeFiltrations gradedTarget hy hy').1

theorem pairing_le_of_ray_dist {x y u : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) (hu : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration u) :
    conePairing x u ≤ conePairing y u + commonRayDistance Ξ x y * radialNorm u := by
  obtain ⟨N, d, V, gradedTarget⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  have h := cone_pairing_sub_le_norm_mul_dist (d.actOnFiltration2 u) (d.actOnFiltration2 x) (d.actOnFiltration2 y)
  rw [cone_pairing_comm (d.actOnFiltration2 u), cone_pairing_comm (d.actOnFiltration2 u), d.morphism_filtration_norm, ← ray_dist_eq_transport_dist gradedTarget,
    (transport_preserves_dist_and_pairing hOppositeFiltrations gradedTarget hy hu).2] at h
  nlinarith [d.pairing_opposite_add_nonpos x u]

/-- Ray-equivalent compatible representatives bound the original pairing, and equality preserves ray equivalence under convolution. -/
theorem pairing_le_of_ray_equiv {x x' y y' : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) (hy' : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y')
    (h : IsReductionCompatible Ξ x y) (h' : IsReductionCompatible Ξ x' y') :
    conePairing x x' ≤ conePairing y y' ∧ (conePairing y y' ≤ conePairing x x' → IsReductionCompatible Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, gradedTarget⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  have ex := dist_eq_zero.1 ((ray_dist_eq_transport_dist gradedTarget x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((ray_dist_eq_transport_dist gradedTarget x' y').symm.trans h')
  have hk := (transport_preserves_dist_and_pairing hOppositeFiltrations gradedTarget hy hy').2
  have hp : conePairing x x' ≤ conePairing y y' := by simpa [ex, ex', hk] using d.pairing_opposite_add_nonpos x x'
  refine ⟨hp, fun hDepthLeOutside ↦ (ray_dist_eq_transport_dist gradedTarget _ _).trans ?_⟩
  rw [d.filtration_action_convolution (by rw [ex, ex', hk]; exact le_antisymm hDepthLeOutside hp), d.filtration_action_convolution hk, ex, ex', dist_self]

open Finset in
/-- The source barycenter squared norm plus its squared ray distance to the compatible target barycenter is bounded by the target squared norm. -/
theorem barycenter_norm_sq_add_ray_dist_sq_le {x y : ℕ → M.F} (hy : ∀ i, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (y i))
    (h : ∀ i, IsReductionCompatible Ξ (x i) (y i)) N :
    radialNorm (localSubspaceOrderHom x N) ^ 2 + commonRayDistance Ξ (localSubspaceOrderHom x N) (localSubspaceOrderHom y N) ^ 2 ≤ radialNorm (localSubspaceOrderHom y N) ^ 2 := by
  obtain ⟨N', d, V', gradedTarget⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  have e i : d.actOnFiltration2 (x i) = d.actOnFiltration2 (y i) := dist_eq_zero.1 ((ray_dist_eq_transport_dist gradedTarget _ _).symm.trans (h i))
  have hm :=
    map_uniform_barycenter_of_isometry hOppositeFiltrations.isNonemptyClosedGeodesicConvex_split
      (fun u hu u' hu' ↦ (ray_dist_eq_transport_dist gradedTarget u u').symm.trans (ray_dist_eq_dist_of_compatible hOppositeFiltrations hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := weighted_barycenter_variance (range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) (fun i ↦ d.actOnFiltration2 (y i))
    (fun _ _ ↦ by positivity) (by simp; field_simp) (d.actOnFiltration2 (localSubspaceOrderHom x N))
  have le : ∑ i ∈ range (N + 1), dist (d.actOnFiltration2 (localSubspaceOrderHom x N)) (d.actOnFiltration2 (y i)) ^ 2 ≤
      ∑ i ∈ range (N + 1), dist (localSubspaceOrderHom x N) (x i) ^ 2 := sum_le_sum fun i _ ↦ by
    rw [← e i, ← ray_dist_eq_transport_dist gradedTarget]
    exact pow_le_pow_left₀ (ray_dist_nonneg _ _ _) (ray_dist_le_dist _ _ _) 2
  have hSourceBarycenterCondition := (uniform_barycenter_properties x N).2.1
  have hTargetBarycenterCondition := (uniform_barycenter_properties (fun i ↦ d.actOnFiltration2 (y i)) N).2.1
  simp only [← e, d.morphism_filtration_norm] at hTargetBarycenterCondition
  simp only [e] at hTargetBarycenterCondition
  rw [← localSubspaceOrderHom, ← mul_sum, ← mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hTargetBarycenterCondition, ← hm,
    ← ray_dist_eq_transport_dist gradedTarget, d.morphism_filtration_norm] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end IsWeightStable

open ValuedFiltration in
/-- A common compatible pair of splittings permits adding a second direction to the ray while preserving equivalence. -/
theorem ray_equiv_box_direction {Ξ V V₁ V₂ x x' : M.F} (h : IsReductionCompatible Ξ x x') (o₁ : IsOppositeFiltration V V₁)
    (o₂ : IsOppositeFiltration V V₂) (k₁ : IsSplitAlongFiltration V V₁ x) (k₁' : IsSplitAlongFiltration V V₁ Ξ) (k₂ : IsSplitAlongFiltration V V₂ x')
    (k₂' : IsSplitAlongFiltration V V₂ Ξ) : IsReductionCompatible (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, IsOppositeFiltration V W → IsSplitAlongFiltration V W z → IsSplitAlongFiltration V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz hOppositeFiltrations t ↦ by
    rw [smul_box_distrib]
    exact ((o.smul t).box_assoc_of_split_along (o.is_split_along_scale_pair hz t) (o.is_split_along_scale_pair (o.is_split_along_smul hOppositeFiltrations t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t ↦ ?_).trans_eq
    (h : commonRayDistance Ξ x x' = 0)) (ray_dist_nonneg _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using dist_box_le_sum_dist (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

open ValuedFiltration SubspaceSystem in
theorem rank_comparison_of_common_split {a b b' : M.F} (h : IsOppositeFiltration a b) (h' : IsOppositeFiltration a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, IsSplitAlongFiltration a b (x i) ∧ IsSplitAlongFiltration a b' (x i))
    (hy : ∀ k, IsSplitAlongFiltration a b (y k) ∧ IsSplitAlongFiltration a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    RankedSubspaceSystem.subspaceRank (M := M) ((⨆ i, Sub.localFiltrationBoxDefect (fun r ↦ v r i) ((x i).step (α i))) ⊔
      (⨆ k, Sub.localFiltrationBoxDefect (fun r ↦ v' r k) ((y k ⊞₂ b).step (β k)))) =
    RankedSubspaceSystem.subspaceRank (M := M) ((⨆ i, Sub.localFiltrationBoxDefect (fun r ↦ v r i) ((x i).step (α i))) ⊔
      (⨆ k, Sub.localFiltrationBoxDefect (fun r ↦ v' r k) ((y k ⊞₂ b').step (β k)))) :=
  OrthogonalFiltrationGeometry.rank_comparison_of_common_split h h' x y hx hy (fun i r ↦ v r i) (fun k r ↦ v' r k) α β

end Shukta.DigitFiltrations
end
open Finsupp

noncomputable section

namespace Shukta.DigitFiltrations.LinearDigitRenamings

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem modular_digit_coordinate_size (hq : 2 ≤ q) l : AlphabetFamily.size (digitCoordinate q l) = q := by
  simp [digitCoordinate, AlphabetFamily.size]; omega

theorem digit_coordinate_eq_iff_copy_eq {l l'} : digitCoordinate q l = digitCoordinate q l' ↔ l = l' := ⟨congrArg Prod.snd, fun h ↦ h ▸ rfl⟩

theorem modular_digit_eq_iff_coordinate_eq (hq : 2 ≤ q) {l} {ω ω'} :
    tensorFunctional q l ω = tensorFunctional q l ω' ↔ ω (digitCoordinate q l) = ω' (digitCoordinate q l) := by
  have h (ω : DigitSampleSpace) : (ω (digitCoordinate q l) : ℕ) < q := (ω (digitCoordinate q l)).isLt.trans_eq (modular_digit_coordinate_size hq l)
  simp only [tensorFunctional, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev ω :=
  linearCombination (ZMod q) fun l ↦ tensorFunctional q (ι l) ω

theorem eval_finsupp_single_one ω l : ev q ι ω (single l 1) = tensorFunctional q (ι l) ω := by simp [ev]

theorem eval_eq_of_agree_on_coeff_support {ω ω' : DigitSampleSpace} {a}
    (h : ∀ l ∈ a.support, ω (digitCoordinate q (ι l)) = ω' (digitCoordinate q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl ↦ by simp only [tensorFunctional, h l hl]

open Classical in
/-- Replaces the selected modular digit coordinates by prescribed values and retains all other coordinates. -/
def replaceDigitValues (ω : DigitSampleSpace) (x : ℕ → ZMod q) : DigitSampleSpace := fun n ↦
  if h : ∃ l, digitCoordinate q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem replace_digit_values_apply_off (ω : DigitSampleSpace) (x : ℕ → ZMod q) {n} (h : ∀ l, digitCoordinate q (ι l) ≠ n) :
    replaceDigitValues ι ω x n = ω n := dite_eq_right (not_exists.2 h)

theorem modular_digit_replace_values (hq : 2 ≤ q) (ω : DigitSampleSpace) x l :
    tensorFunctional q (ι l) (replaceDigitValues ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩; have e : ∃ l', digitCoordinate q (ι l') = digitCoordinate q (ι l) := ⟨l, rfl⟩
  simp only [tensorFunctional, replaceDigitValues, dite_eq_left e, ι.injective (digit_coordinate_eq_iff_copy_eq.1 e.choose_spec), Fin.val_ofNat,
    modular_digit_coordinate_size hq, Nat.mod_eq_of_lt (ZMod.val_lt (x l)), ZMod.natCast_zmod_val]

theorem digit_assignment_ext_modular (hq : 2 ≤ q) {ω ω' : DigitSampleSpace} (h : ∀ l, tensorFunctional q (ι l) ω = tensorFunctional q (ι l) ω')
    (h' : ∀ n, (∀ l, digitCoordinate q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n ↦ by
  by_cases e : ∃ l, digitCoordinate q (ι l) = n
  exacts [e.choose_spec ▸ (modular_digit_eq_iff_coordinate_eq hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : DigitSampleSpace) : DigitSampleSpace :=
  replaceDigitValues ι ω fun l ↦ ev q ι ω (f (single l 1))

theorem eval_pull_endomorphism (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) ω a :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := LinearMap.congr_fun
  (lhom_ext' fun l ↦ LinearMap.ext_ring (by simp [ev, pull, modular_digit_replace_values ι hq]) :
    ev q ι (pull ι f ω) = (ev q ι ω).comp f) a

theorem pull_identity_endomorphism (hq : 2 ≤ q) (ω : DigitSampleSpace) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  digit_assignment_ext_modular ι hq (fun l ↦ by rw [← eval_finsupp_single_one, eval_pull_endomorphism ι hq, Module.End.one_apply, eval_finsupp_single_one])
    fun n hn ↦ replace_digit_values_apply_off ι ω _ hn

theorem pull_endomorphism_mul (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : DigitSampleSpace) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  digit_assignment_ext_modular ι hq (fun l ↦ by simp only [← eval_finsupp_single_one, eval_pull_endomorphism ι hq, Module.End.mul_apply])
    fun n hn ↦ by simp only [pull, replace_digit_values_apply_off ι _ _ hn]

open Equiv in
def generated_subspace_action (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Perm DigitSampleSpace where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← pull_endomorphism_mul ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_identity_endomorphism ι hq ω
      right_inv ω := by
        rw [← pull_endomorphism_mul ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_identity_endomorphism ι hq ω }
  map_one' := ext (pull_identity_endomorphism ι hq)
  map_mul' g h := ext (pull_endomorphism_mul ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem eval_linear_renaming_symm (hq : 2 ≤ q) g ω
    (a : ℕ →₀ ZMod q) : ev q ι ((generated_subspace_action ι hq g).symm ω) a = ev q ι ω (g a) := eval_pull_endomorphism ι hq _ ω a

theorem linear_renaming_symm_apply_off_coords (hq : 2 ≤ q) g ω {n}
    (h : ∀ l, digitCoordinate q (ι l) ≠ n) : (generated_subspace_action ι hq g).symm ω n = ω n :=
  show pull ι g.toLinearMap ω n = ω n from replace_digit_values_apply_off ι ω _ h

open Equiv Finset in
/-- A digit permutation induced by a basis map is supported on the selected finite block when the map fixes the complement and preserves the block. -/
theorem renaming_of_finsupp_basis_support (hq : 2 ≤ q) {π : Perm DigitSampleSpace} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (digitEvaluationFamily : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, digitCoordinate q (ι l) ≠ n) → π.symm ω n = ω n) {T}
    (eventually_preserved_condition : ∀ l ∉ T, g (single l 1) = single l 1)
    (tendsto_of_approximation : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l ↦ digitCoordinate q (ι l)) := by
  classical
  set I := T.image fun l ↦ digitCoordinate q (ι l)
  have hoff : ∀ μ, ∀ n ∉ I, π.symm μ n = μ n := fun μ n hn ↦ by
    by_cases hl : ∃ l, digitCoordinate q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      refine (modular_digit_eq_iff_coordinate_eq hq).1 ?_
      rw [← eval_finsupp_single_one, ← eval_finsupp_single_one, digitEvaluationFamily, eventually_preserved_condition l fun h ↦ hn (mem_image_of_mem _ h)]
    · exact other μ n fun l h ↦ hl ⟨l, h⟩
  refine ⟨fun ω ↦ Setoid.ker_def.2 (funext fun n ↦ by simpa using (hoff (π ω) n n.2).symm),
    fun ω ω' h ↦ ?_⟩
  rw [coordPartition, Setoid.ker_def] at h ⊢
  simp only [funext_iff, Subtype.forall] at h ⊢
  let gridContraction : DigitSampleSpace := fun n ↦ if n ∈ I then π ω' n else π ω n
  have hInvPermutationValue : π.symm gridContraction = ω := funext fun n ↦ by
    by_cases hn : n ∈ I
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hn
      refine (modular_digit_eq_iff_coordinate_eq hq).1 ?_
      rw [← eval_finsupp_single_one, digitEvaluationFamily, eval_eq_of_agree_on_coeff_support (ω' := π ω') ι fun k hk ↦ ?_, ← digitEvaluationFamily, eval_finsupp_single_one,
        symm_apply_apply]
      · unfold tensorFunctional; rw [h _ hn]
      · have hDigitIndexInImage : digitCoordinate q (ι k) ∈ I := mem_image_of_mem _ (tendsto_of_approximation l hl hk)
        simp only [gridContraction, hDigitIndexInImage, ↓reduceIte]
    · rw [hoff gridContraction n hn]; simpa [gridContraction, hn] using (hoff (π ω) n hn).symm
  intro m hm
  simpa [gridContraction, hm] using
    (congrFun (show gridContraction = π ω by rw [← hInvPermutationValue, apply_symm_apply]) m).symm

end Shukta.DigitFiltrations.LinearDigitRenamings
end
end
end
