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

open ConeCalculus (pairing_box_smul_self_rD)

private lemma pairing_box_smul_same_filtration {x x' : M.F} {a c : ℝ≥0} :
    conePairing x' (a • x ⊞₂ c • x) = conePairing x' (a • x) + conePairing x' (c • x) := by
  simp [smul_box_smul_same, cone_pairing_smul_right, add_mul]

private lemma transport_preserves_dist_and_pairing {Ξ : M.F} {N}
    {d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V : N.F}
    (g : RankedSubspaceSystem.IsAsymptoticFiltrationModel d Ξ V) {x y : M.F}
    (h : conePairing Ξ (x ⊞₂ y) = conePairing Ξ x + conePairing Ξ y) :
    conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) = conePairing x y := by
  simp [conePairing, d.morphism_filtration_norm, g.model_dist_eq_of_pairing_add h]

open OrthogonalFiltrationGeometry (pairing_box_translate_expand)

theorem box_ray_shift_add (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  ValuedFiltration.convolution_smul_same_add x V s t

private lemma pairing_two_ray_shifts_formula {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    conePairing (u ⊞₂ s • V) (u' ⊞₂ t • V) = conePairing u u' + t * conePairing u V + s * conePairing u' V + s * t * radialNorm V ^ 2 := by
  have lo := pairing_box_translate_expand u (s • V) u' (t • V)
  -- Complete both shifts to the common parameter s + t.
  have hi := pairing_box_translate_expand (u ⊞₂ s • V) (t • V) (u' ⊞₂ t • V) (s • V)
  have hd := dist_sq_eq_norm_sq_sub_pairing (u ⊞₂ (s + t) • V) (u' ⊞₂ (s + t) • V)
  simp only [box_ray_shift_add, add_comm t s, RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add h,
    radial_norm_sq_box, cone_pairing_smul_left, cone_pairing_smul_right, cone_pairing_comm V u,
    cone_pairing_comm V u', cone_pairing_self, cone_pairing_comm (u ⊞₂ s • V) V,
    pairing_box_smul_self_rD, NNReal.coe_add, radial_norm_smul] at lo hi hd
  apply le_antisymm
  · linear_combination hi + hd / 2 - dist_sq_eq_norm_sq_sub_pairing u u' / 2
  · linear_combination lo

theorem box_ray_shifts_of_pairing_additive (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  symm
  apply ConeCalculus.eq_of_norm_sq_sum_le_pairing
  grw [← pairing_sum_le_pairing_box, ← pairing_box_translate_expand, ← pairing_box_translate_expand]
  have hr := ConeCalculus.pairing_left_box u' u
  rw [← cone_box_comm u u', cone_pairing_comm u' u] at hr
  simp only [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_left, cone_pairing_smul_right,
    cone_pairing_comm (u ⊞₂ u') u, cone_pairing_comm (u ⊞₂ u') u', ConeCalculus.pairing_left_box, hr,
    cone_pairing_comm (u ⊞₂ u') V, h, cone_pairing_self, cone_pairing_comm V u, cone_pairing_comm V u',
    pairing_two_ray_shifts_formula h, NNReal.coe_add]
  apply le_of_eq
  ring

private lemma box_two_generator_combinations (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [box_ray_shifts_of_pairing_additive x' _ _ pairing_box_smul_same_filtration, smul_box_smul_same]

theorem model_dist_eq_of_pairing_add (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add h t

open ValuedFiltration in
theorem slope_gap_law_box_of_pairing_additive (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    slopeGapLaw (u ⊞₂ V) (u' ⊞₂ V) = slopeGapLaw u u' := by
  obtain ⟨N, d, V', hg⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M V
  have key {x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
      jointSlopeMeasure (d.actOnFiltration2 x) (d.actOnFiltration2 y) = jointSlopeMeasure x y :=
    joint_slope_measure_map_of_pairing_le _ _ _ (transport_preserves_dist_and_pairing hg e).le
  unfold slopeGapLaw
  rw [← one_smul ℝ≥0 V, ← key (by
    simp only [box_ray_shifts_of_pairing_additive V u u' h, pairing_box_smul_self_rD, h, NNReal.coe_add, NNReal.coe_one]
    ring), hg.model_map_convolution_direction, hg.model_map_convolution_direction, one_smul,
    OrthogonalFiltrationGeometry.gap_law_box_common_summand hg.opposite_pairs (hg.pairwise_split u) (hg.pairwise_split u'), key h]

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
  refine ⟨⟨0, 0, by simp⟩,
    fun c _ ⟨a, b, h⟩ ↦ ⟨c * a, c * b, by rw [h, smul_box_distrib, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ ↦ ⟨a + c, b + d, by rw [h, h', box_two_generator_combinations]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  simp only [box_two_generator_combinations, pairing_two_ray_shifts_formula pairing_box_smul_same_filtration,
    cone_pairing_smul_left, cone_pairing_smul_right, cone_pairing_self, NNReal.coe_add]
  ring

theorem pairing_zero_on_two_generator_cone {u x x' : M.F} (h : conePairing u x = 0) (h' : conePairing u x' = 0)
    (h'' : conePairing u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : conePairing u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ conePairing u (c • x ⊞₂ d • x') := by
    grw [← pairing_sum_le_pairing_box]
    simp [cone_pairing_smul_right, h, h']
  have up := pairing_sum_le_pairing_box u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [box_two_generator_combinations, add_comm b a, ← smul_box_distrib, cone_pairing_smul_right] at up
  nlinarith [lo a b, lo b a]

theorem ray_dist_eq_transport_dist {N} {d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {Ξ : M.F} {oppositeFiltration}
    (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel d Ξ oppositeFiltration) x y : commonRayDistance Ξ x y = dist (d.actOnFiltration2 x) (d.actOnFiltration2 y) :=
  (h.model_dist_eq_iInf_convolution_dist x y).symm

private theorem ray_dist_le_common_shift_dist (Ξ x y : M.F) (t : ℝ≥0) :
    commonRayDistance Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ t

/-- The distance after convolving both filtrations along a common ray converges to its infimum. -/
theorem tendsto_common_ray_shift_dist (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 ↦ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (commonRayDistance Ξ x y)) :=
  (RankedSubspaceSystem.tendsto_convolution_dist_iInf Ξ x y).congr fun _ ↦ by
    rw [cone_box_comm x, cone_box_comm y]

theorem ray_dist_nonneg (Ξ x y : M.F) : 0 ≤ commonRayDistance Ξ x y := Real.iInf_nonneg fun _ ↦ dist_nonneg

theorem ray_dist_le_dist (Ξ x y : M.F) : commonRayDistance Ξ x y ≤ dist x y := by
  simpa using ray_dist_le_common_shift_dist Ξ x y 0

theorem ray_dist_comm (Ξ x y : M.F) : commonRayDistance Ξ x y = commonRayDistance Ξ y x := by simp [commonRayDistance, dist_comm]

theorem ray_dist_triangle (Ξ x y z : M.F) : commonRayDistance Ξ x z ≤ commonRayDistance Ξ x y + commonRayDistance Ξ y z := by
  obtain ⟨_, _, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simpa only [ray_dist_eq_transport_dist g] using dist_triangle _ _ _

theorem ray_dist_smul (Ξ x y : M.F) (c : ℝ≥0) : commonRayDistance Ξ (c • x) (c • y) = c * commonRayDistance Ξ x y := by
  obtain ⟨_, d, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simp [ray_dist_eq_transport_dist g, d.filtration_morphism_smul, dist_smul_eq_mul_dist]

theorem ray_equiv_of_common_shift_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : IsReductionCompatible Ξ x y :=
  le_antisymm (by simpa [h] using ray_dist_le_common_shift_dist Ξ x y t) (ray_dist_nonneg ..)

theorem IsReductionCompatible.slopeMeasure {Ξ x y : M.F} (h : IsReductionCompatible Ξ x y) :
    x.slopeMeasure = y.slopeMeasure ∧ radialNorm x = radialNorm y ∧ conePairing Ξ x = conePairing Ξ y := by
  obtain ⟨_, d, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simp only [IsReductionCompatible, ray_dist_eq_transport_dist g, dist_eq_zero] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [d.morphism_filtration_slope_measure] using congrArg ValuedFiltration.slopeMeasure h
  · simpa only [d.morphism_filtration_norm] using congrArg radialNorm h
  · simpa only [g.cone_pairing_eq_joint_moment, cone_pairing_comm Ξ] using
      congrArg (conePairing · (d.actOnFiltration2 Ξ)) h

theorem ray_equiv_zero_iff_eq {x y : M.F} : IsReductionCompatible 0 x y ↔ x = y := by
  simp [IsReductionCompatible, commonRayDistance, smul_cone_origin, box_zero_right, dist_eq_zero]

section IsWeightStable

variable {Ξ oppositeFiltration : M.F} (hOppositeFiltrations : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration)

include hOppositeFiltrations

theorem ray_dist_eq_dist_of_compatible {y y' : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) (hy' : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y') :
    commonRayDistance Ξ y y' = dist y y' := by
  simp [commonRayDistance, RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add
    (hOppositeFiltrations.pairing_box_eq_add_of_flat_locus hy hy')]

theorem pairing_le_of_ray_dist {x y u : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) (hu : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration u) :
    conePairing x u ≤ conePairing y u + commonRayDistance Ξ x y * radialNorm u := by
  obtain ⟨N, d, V, gradedTarget⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  have h := cone_pairing_sub_le_norm_mul_dist (d.actOnFiltration2 u) (d.actOnFiltration2 x) (d.actOnFiltration2 y)
  simp only [cone_pairing_comm (d.actOnFiltration2 u), d.morphism_filtration_norm,
    ← ray_dist_eq_transport_dist gradedTarget, transport_preserves_dist_and_pairing gradedTarget
      (hOppositeFiltrations.pairing_box_eq_add_of_flat_locus hy hu)] at h
  linarith [d.pairing_opposite_add_nonpos x u]

/-- Ray-equivalent compatible representatives bound the original pairing, and equality preserves ray equivalence under convolution. -/
theorem pairing_le_of_ray_equiv {x x' y y' : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) (hy' : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y')
    (h : IsReductionCompatible Ξ x y) (h' : IsReductionCompatible Ξ x' y') :
    conePairing x x' ≤ conePairing y y' ∧ (conePairing y y' ≤ conePairing x x' → IsReductionCompatible Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨_, d, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simp only [IsReductionCompatible, ray_dist_eq_transport_dist g, dist_eq_zero] at h h' ⊢
  have hk := transport_preserves_dist_and_pairing g (hOppositeFiltrations.pairing_box_eq_add_of_flat_locus hy hy')
  refine ⟨by simpa [h, h', hk] using d.pairing_opposite_add_nonpos x x', fun hle ↦ ?_⟩
  rw [d.filtration_action_convolution (by grind [d.pairing_opposite_add_nonpos x x']), d.filtration_action_convolution hk, h, h']

open Finset in
/-- The source barycenter squared norm plus its squared ray distance to the compatible target barycenter is bounded by the target squared norm. -/
theorem barycenter_norm_sq_add_ray_dist_sq_le {x y : ℕ → M.F} (hy : ∀ i, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (y i))
    (h : ∀ i, IsReductionCompatible Ξ (x i) (y i)) N :
    radialNorm (localSubspaceOrderHom x N) ^ 2 + commonRayDistance Ξ (localSubspaceOrderHom x N) (localSubspaceOrderHom y N) ^ 2 ≤ radialNorm (localSubspaceOrderHom y N) ^ 2 := by
  obtain ⟨_, d, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simp only [IsReductionCompatible, ray_dist_eq_transport_dist g, dist_eq_zero] at h
  have hm := map_uniform_barycenter_of_isometry hOppositeFiltrations.isNonemptyClosedGeodesicConvex_split
    (fun _ hu _ hv ↦ g.model_dist_eq_of_pairing_add (hOppositeFiltrations.pairing_box_eq_add_of_flat_locus hu hv)) hy N
  let w : ℕ → ℝ := fun _ ↦ 1 / (N + 1 : ℝ)
  have h0 i (_ : i ∈ range (N + 1)) : 0 ≤ w i := by dsimp [w]; positivity
  have h1 : ∑ i ∈ range (N + 1), w i = 1 := by simp [w]; field_simp
  have hx := (weighted_barycenter_pairing_bounds _ _ x h0 h1).2
  have hy' := (weighted_barycenter_pairing_bounds _ _ (fun i ↦ d.actOnFiltration2 (y i)) h0 h1).1
    (d.actOnFiltration2 (localSubspaceOrderHom x N))
  have hb := sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (d.pairing_opposite_add_nonpos (x i) (localSubspaceOrderHom x N)) (h0 i hi)
  rw [← localSubspaceOrderHom] at hx hy'
  simp only [h] at hb
  rw [ray_dist_eq_transport_dist g, dist_sq_eq_norm_sq_sub_pairing, d.morphism_filtration_norm,
    d.morphism_filtration_norm, cone_pairing_comm, hm]
  linarith

end IsWeightStable

open ValuedFiltration in
/-- A common compatible pair of splittings permits adding a second direction to the ray while preserving equivalence. -/
theorem ray_equiv_box_direction {Ξ V V₁ V₂ x x' : M.F} (h : IsReductionCompatible Ξ x x') (o₁ : IsOppositeFiltration V V₁)
    (o₂ : IsOppositeFiltration V V₂) (k₁ : IsSplitAlongFiltration V V₁ x) (k₁' : IsSplitAlongFiltration V V₁ Ξ) (k₂ : IsSplitAlongFiltration V V₂ x')
    (k₂' : IsSplitAlongFiltration V V₂ Ξ) : IsReductionCompatible (Ξ ⊞₂ V) x x' := by
  have e {W z} (o : IsOppositeFiltration V W) (hz : IsSplitAlongFiltration V W z)
      (hΞ : IsSplitAlongFiltration V W Ξ) (t : ℝ≥0) :
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := by
    rw [smul_box_distrib]
    simpa using box_ray_shifts_of_pairing_additive V z (t • Ξ)
      (o.pairing_box_eq_add_of_flat_locus hz (o.is_split_along_smul hΞ t)) 0 t
  refine le_antisymm ((ciInf_mono ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ fun t ↦ ?_).trans_eq h)
    (ray_dist_nonneg ..)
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

open Finsupp

namespace Shukta.DigitFiltrations.LinearDigitRenamings

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem modular_digit_coordinate_size (hq : 2 ≤ q) l : AlphabetFamily.size (digitCoordinate q l) = q :=
  Nat.sub_add_cancel hq

theorem modular_digit_eq_iff_coordinate_eq (hq : 2 ≤ q) {l} {ω ω'} :
    tensorFunctional q l ω = tensorFunctional q l ω' ↔ ω (digitCoordinate q l) = ω' (digitCoordinate q l) := by
  have h (ω : DigitSampleSpace) := (ω (digitCoordinate q l)).isLt.trans_eq (modular_digit_coordinate_size hq l)
  simp [tensorFunctional, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev ω :=
  linearCombination (ZMod q) fun l ↦ tensorFunctional q (ι l) ω

theorem eval_finsupp_single_one ω l : ev q ι ω (single l 1) = tensorFunctional q (ι l) ω := by simp [ev]

theorem eval_eq_of_agree_on_coeff_support {ω ω' : DigitSampleSpace} {a}
    (h : ∀ l ∈ a.support, ω (digitCoordinate q (ι l)) = ω' (digitCoordinate q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl ↦ by simp [tensorFunctional, h l hl]

open Classical in
/-- Replaces the selected modular digit coordinates by prescribed values and retains all other coordinates. -/
def replaceDigitValues (ω : DigitSampleSpace) (x : ℕ → ZMod q) : DigitSampleSpace := fun n ↦
  if h : ∃ l, digitCoordinate q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem digit_assignment_ext_modular (hq : 2 ≤ q) {ω ω' : DigitSampleSpace} (h : ∀ l, tensorFunctional q (ι l) ω = tensorFunctional q (ι l) ω')
    (h' : ∀ n, (∀ l, digitCoordinate q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n ↦ by
  by_cases e : ∃ l, digitCoordinate q (ι l) = n
  exacts [e.choose_spec ▸ (modular_digit_eq_iff_coordinate_eq hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : DigitSampleSpace) : DigitSampleSpace :=
  replaceDigitValues ι ω fun l ↦ ev q ι ω (f (single l 1))

theorem eval_pull_endomorphism (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) ω a :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  change _ = ((ev q ι ω).comp f) a
  apply LinearMap.congr_fun
  ext l
  have : NeZero q := ⟨by omega⟩
  have e : ∃ k, digitCoordinate q (ι k) = digitCoordinate q (ι l) := ⟨l, rfl⟩
  simp [ev, pull, tensorFunctional, replaceDigitValues, ι.injective (congrArg Prod.snd e.choose_spec),
    modular_digit_coordinate_size hq]

theorem pull_identity_endomorphism (hq : 2 ≤ q) (ω : DigitSampleSpace) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  digit_assignment_ext_modular ι hq (fun l ↦ by simp [← eval_finsupp_single_one, eval_pull_endomorphism ι hq])
    fun n hn ↦ by simp [pull, replaceDigitValues, hn]

theorem pull_endomorphism_mul (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : DigitSampleSpace) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  digit_assignment_ext_modular ι hq (fun l ↦ by simp [← eval_finsupp_single_one, eval_pull_endomorphism ι hq])
    fun n hn ↦ by simp [pull, replaceDigitValues, hn]

open Equiv in
def generated_subspace_action (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Perm DigitSampleSpace where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← pull_endomorphism_mul ι hq, Module.End.mul_eq_comp, g.symm_comp]
        exact pull_identity_endomorphism ι hq ω
      right_inv ω := by
        rw [← pull_endomorphism_mul ι hq, Module.End.mul_eq_comp, g.comp_symm]
        exact pull_identity_endomorphism ι hq ω }
  map_one' := ext (pull_identity_endomorphism ι hq)
  map_mul' g h := ext (pull_endomorphism_mul ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem eval_linear_renaming_symm (hq : 2 ≤ q) g ω
    (a : ℕ →₀ ZMod q) : ev q ι ((generated_subspace_action ι hq g).symm ω) a = ev q ι ω (g a) := eval_pull_endomorphism ι hq _ ω a

theorem linear_renaming_symm_apply_off_coords (hq : 2 ≤ q) g ω {n}
    (h : ∀ l, digitCoordinate q (ι l) ≠ n) : (generated_subspace_action ι hq g).symm ω n = ω n := by
  simp [generated_subspace_action, pull, replaceDigitValues, h]

open HasSpliceSupportBounds RenamingPerm

open Equiv Finset in
/-- A digit permutation induced by a basis map is supported on the selected finite block when the map fixes the complement and preserves the block. -/
theorem renaming_of_finsupp_basis_support (hq : 2 ≤ q) {π : Perm DigitSampleSpace} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (digitEvaluationFamily : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, digitCoordinate q (ι l) ≠ n) → π.symm ω n = ω n) {T}
    (eventually_preserved_condition : ∀ l ∉ T, g (single l 1) = single l 1)
    (tendsto_of_approximation : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l ↦ digitCoordinate q (ι l)) := by
  classical
  have eval ω l : tensorFunctional q (ι l) (π.symm ω) = ev q ι ω (g (single l 1)) := by
    rw [← eval_finsupp_single_one, digitEvaluationFamily]
  rw [← π.symm_symm]
  apply renaming_symm
  refine ⟨fun ω ↦ complCoordPartition_iff.2 ?_, fun ω ω' h ↦ coordPartition_iff.2 ?_⟩
  · intro n hn
    by_cases hl : ∃ l, digitCoordinate q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      apply (modular_digit_eq_iff_coordinate_eq hq).1
      rw [eval, eventually_preserved_condition l (fun h ↦ hn (mem_image_of_mem _ h)), eval_finsupp_single_one]
    exact other ω n (not_exists.1 hl)
  · intro n hn
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hn
    apply (modular_digit_eq_iff_coordinate_eq hq).1
    rw [eval, eval]
    exact eval_eq_of_agree_on_coeff_support ι fun k hk ↦
      coordPartition_iff.1 h _ (mem_image_of_mem _ (tendsto_of_approximation l hl hk))

end Shukta.DigitFiltrations.LinearDigitRenamings
end
end
